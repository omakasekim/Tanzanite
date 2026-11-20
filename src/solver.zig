const std = @import("std");
pub const dimacs = @import("dimacs.zig");
pub const drup = @import("drup.zig");

pub const Lit = dimacs.Lit;

pub const SolverResult = enum {
    sat,
    unsat,
};

/// Result of a budgeted search: `unknown` when the conflict budget ran out.
pub const Outcome = enum {
    sat,
    unsat,
    unknown,
};

pub const Clause = struct {
    lits: []Lit,
    learnt: bool,
    lbd: u32 = 0,
    activity: f32 = 0,
    deleted: bool = false,
};

const Watcher = struct {
    cref: u32,
    /// A literal of the clause other than the watched one. If it is true the
    /// clause is satisfied and need not be visited.
    blocker: Lit,
};

pub const Stats = struct {
    decisions: u64 = 0,
    propagations: u64 = 0,
    conflicts: u64 = 0,
    restarts: u64 = 0,
    learned_clauses: u64 = 0,
    learned_units: u64 = 0,
    learned_literals: u64 = 0,
    minimized_literals: u64 = 0,
    deleted_clauses: u64 = 0,
    reductions: u64 = 0,
};

pub const Solver = struct {
    allocator: std.mem.Allocator,
    num_vars: u32,
    /// Clause arena. Indices are stable clause references; slots of deleted
    /// learned clauses are recycled through `free_slots`.
    clauses: std.ArrayList(Clause) = .empty,
    free_slots: std.ArrayList(u32) = .empty,
    num_original: usize = 0,
    num_learnts: usize = 0,

    // Per-variable state, indexed 1..num_vars (index 0 unused).
    assigns: []i8, // 0 = Undef, 1 = True, -1 = False
    levels: []u32,
    reasons: []?usize,
    activity: []f64,
    polarity: []bool, // saved phase: true = positive
    seen: []bool,
    heap_index: []i32, // position in `heap`, -1 when absent
    model: []i8,
    level_stamp: []u64,

    var_inc: f64 = 1.0,
    var_decay: f64 = 0.95,
    cla_inc: f64 = 1.0,
    cla_decay: f64 = 0.999,
    max_learnts: f64 = 0,
    stamp: u64 = 0,

    heap: std.ArrayList(u32) = .empty,
    trail: std.ArrayList(Lit) = .empty,
    trail_lim: std.ArrayList(usize) = .empty,
    qhead: usize = 0,

    // watches[toLitIdx(l)] lists the clauses currently watching literal l.
    watches: []std.ArrayList(Watcher),
    drup_emitter: drup.DrupEmitter,

    /// False once the clause set is known to be unsatisfiable at level 0.
    ok: bool = true,
    has_model: bool = false,
    stats: Stats = .{},
    restart_base: u64 = 100,

    learnt_buf: std.ArrayList(Lit) = .empty,
    add_buf: std.ArrayList(Lit) = .empty,
    analyze_stack: std.ArrayList(Lit) = .empty,
    analyze_toclear: std.ArrayList(Lit) = .empty,

    pub fn init(allocator: std.mem.Allocator, num_vars: u32) !Solver {
        if (num_vars > dimacs.max_vars) return error.VariableLimitExceeded;
        var s = Solver{
            .allocator = allocator,
            .num_vars = 0,
            .assigns = &.{},
            .levels = &.{},
            .reasons = &.{},
            .activity = &.{},
            .polarity = &.{},
            .seen = &.{},
            .heap_index = &.{},
            .model = &.{},
            .level_stamp = &.{},
            .watches = &.{},
            .drup_emitter = drup.DrupEmitter.init(allocator),
        };
        errdefer s.deinit();
        try s.ensureVars(num_vars);
        return s;
    }

    pub fn deinit(self: *Solver) void {
        const a = self.allocator;
        for (self.clauses.items) |c| {
            if (!c.deleted) a.free(c.lits);
        }
        self.clauses.deinit(a);
        self.free_slots.deinit(a);
        for (self.watches) |*w| w.deinit(a);
        a.free(self.watches);
        a.free(self.assigns);
        a.free(self.levels);
        a.free(self.reasons);
        a.free(self.activity);
        a.free(self.polarity);
        a.free(self.seen);
        a.free(self.heap_index);
        a.free(self.model);
        a.free(self.level_stamp);
        self.heap.deinit(a);
        self.trail.deinit(a);
        self.trail_lim.deinit(a);
        self.learnt_buf.deinit(a);
        self.add_buf.deinit(a);
        self.analyze_stack.deinit(a);
        self.analyze_toclear.deinit(a);
        self.drup_emitter.deinit();
    }

    fn growSlice(a: std.mem.Allocator, comptime T: type, old: []T, n: usize, fill: T) ![]T {
        const new = try a.realloc(old, n);
        if (new.len > old.len) @memset(new[old.len..], fill);
        return new;
    }

    /// Grow every per-variable structure so that variables 1..n are valid.
    pub fn ensureVars(self: *Solver, n: u32) !void {
        if (n <= self.num_vars and self.assigns.len != 0) return;
        if (n > dimacs.max_vars) return error.VariableLimitExceeded;
        const a = self.allocator;
        const total: usize = @as(usize, n) + 1;
        const old_total = self.assigns.len;
        if (total <= old_total) return;

        self.assigns = try growSlice(a, i8, self.assigns, total, 0);
        self.levels = try growSlice(a, u32, self.levels, total, 0);
        self.reasons = try growSlice(a, ?usize, self.reasons, total, null);
        self.activity = try growSlice(a, f64, self.activity, total, 0);
        self.polarity = try growSlice(a, bool, self.polarity, total, false);
        self.seen = try growSlice(a, bool, self.seen, total, false);
        self.heap_index = try growSlice(a, i32, self.heap_index, total, -1);
        self.model = try growSlice(a, i8, self.model, total, 0);
        self.level_stamp = try growSlice(a, u64, self.level_stamp, total, 0);

        const old_lits = self.watches.len;
        const new_watches = try a.realloc(self.watches, total * 2);
        for (new_watches[old_lits..]) |*w| w.* = .empty;
        self.watches = new_watches;

        // The trail never holds more than one entry per variable, so reserving
        // here lets assignLit append without a fallible allocation.
        try self.trail.ensureTotalCapacity(a, total);
        try self.trail_lim.ensureTotalCapacity(a, total);
        try self.heap.ensureTotalCapacity(a, total);

        const first_new: usize = if (old_total == 0) 1 else old_total;
        for (first_new..total) |v| self.heapInsert(@intCast(v));
        self.num_vars = n;
    }

    pub inline fn toLitIdx(lit: Lit) usize {
        const v: usize = @abs(lit);
        const sign: usize = if (lit > 0) 0 else 1;
        return (v * 2) + sign;
    }

    inline fn varOf(lit: Lit) usize {
        return @abs(lit);
    }

    pub inline fn litValue(self: *const Solver, lit: Lit) i8 {
        const val = self.assigns[varOf(lit)];
        return if (lit > 0) val else -val;
    }

    /// Value of variable `v` in the last model found (1 true, -1 false), or 0
    /// when no model is available or `v` is out of range.
    pub fn modelValue(self: *const Solver, v: u32) i8 {
        if (!self.has_model or v == 0 or v > self.num_vars) return 0;
        return self.model[v];
    }

    fn decisionLevel(self: *const Solver) u32 {
        return @intCast(self.trail_lim.items.len);
    }

    // ---------------------------------------------------------------- heap

    fn heapLess(self: *const Solver, a: u32, b: u32) bool {
        return self.activity[a] > self.activity[b];
    }

    fn heapUp(self: *Solver, start: usize) void {
        var i = start;
        const v = self.heap.items[i];
        while (i > 0) {
            const parent = (i - 1) / 2;
            const pv = self.heap.items[parent];
            if (!self.heapLess(v, pv)) break;
            self.heap.items[i] = pv;
            self.heap_index[pv] = @intCast(i);
            i = parent;
        }
        self.heap.items[i] = v;
        self.heap_index[v] = @intCast(i);
    }

    fn heapDown(self: *Solver, start: usize) void {
        var i = start;
        const v = self.heap.items[i];
        const n = self.heap.items.len;
        while (true) {
            const l = 2 * i + 1;
            if (l >= n) break;
            const r = l + 1;
            const child = if (r < n and self.heapLess(self.heap.items[r], self.heap.items[l])) r else l;
            const cv = self.heap.items[child];
            if (!self.heapLess(cv, v)) break;
            self.heap.items[i] = cv;
            self.heap_index[cv] = @intCast(i);
            i = child;
        }
        self.heap.items[i] = v;
        self.heap_index[v] = @intCast(i);
    }

    fn heapInsert(self: *Solver, v: u32) void {
        if (self.heap_index[v] >= 0) return;
        self.heap.appendAssumeCapacity(v);
        self.heapUp(self.heap.items.len - 1);
    }

    fn heapPop(self: *Solver) ?u32 {
        if (self.heap.items.len == 0) return null;
        const top = self.heap.items[0];
        const last = self.heap.pop().?;
        self.heap_index[top] = -1;
        if (self.heap.items.len > 0) {
            self.heap.items[0] = last;
            self.heap_index[last] = 0;
            self.heapDown(0);
        }
        return top;
    }

    fn varBump(self: *Solver, v: usize) void {
        self.activity[v] += self.var_inc;
        if (self.activity[v] > 1e100) {
            for (self.activity[1..]) |*act| act.* *= 1e-100;
            self.var_inc *= 1e-100;
        }
        const pos = self.heap_index[v];
        if (pos >= 0) self.heapUp(@intCast(pos));
    }

    fn claBump(self: *Solver, cref: usize) void {
        const c = &self.clauses.items[cref];
        c.activity += @floatCast(self.cla_inc);
        if (c.activity > 1e20) {
            for (self.clauses.items) |*cl| {
                if (cl.learnt and !cl.deleted) cl.activity *= 1e-20;
            }
            self.cla_inc *= 1e-20;
        }
    }

    // ------------------------------------------------------------- clauses

    fn allocClause(self: *Solver, lits: []const Lit, learnt: bool, lbd: u32) !u32 {
        const a = self.allocator;
        const copy = try a.dupe(Lit, lits);
        errdefer a.free(copy);
        const clause = Clause{ .lits = copy, .learnt = learnt, .lbd = lbd };
        var cref: u32 = undefined;
        if (self.free_slots.pop()) |slot| {
            cref = slot;
            self.clauses.items[slot] = clause;
        } else {
            if (self.clauses.items.len >= std.math.maxInt(u32)) return error.OutOfMemory;
            cref = @intCast(self.clauses.items.len);
            try self.clauses.append(a, clause);
        }
        errdefer {
            self.clauses.items[cref].deleted = true;
            self.free_slots.append(a, cref) catch {};
        }
        try self.watches[toLitIdx(copy[0])].append(a, .{ .cref = cref, .blocker = copy[1] });
        errdefer _ = self.watches[toLitIdx(copy[0])].pop();
        try self.watches[toLitIdx(copy[1])].append(a, .{ .cref = cref, .blocker = copy[0] });
        if (learnt) self.num_learnts += 1 else self.num_original += 1;
        return cref;
    }

    /// Add a clause. Returns false when the clause set became unsatisfiable
    /// at decision level 0 (for instance an empty clause or a contradicting
    /// unit). Variables above the current count are created on demand.
    /// Duplicate literals are merged and tautologies are dropped.
    pub fn addClause(self: *Solver, lits: []const Lit) !bool {
        if (!self.ok) return false;
        self.cancelUntil(0);
        self.has_model = false;

        var max_var: u32 = 0;
        for (lits) |l| {
            if (l == 0) return error.InvalidLiteral;
            if (l == std.math.minInt(Lit)) return error.VariableLimitExceeded;
            const v: u32 = @abs(l);
            if (v > dimacs.max_vars) return error.VariableLimitExceeded;
            max_var = @max(max_var, v);
        }
        try self.ensureVars(max_var);

        const buf = &self.add_buf;
        buf.clearRetainingCapacity();
        try buf.appendSlice(self.allocator, lits);
        std.mem.sortUnstable(Lit, buf.items, {}, litOrder);

        var j: usize = 0;
        var removed_false = false;
        var prev: Lit = 0;
        for (buf.items) |l| {
            if (l == prev) continue; // duplicate
            if (l == -prev) return true; // tautology (x and -x are adjacent)
            prev = l;
            const val = self.litValue(l);
            if (val == 1) return true; // satisfied at level 0
            if (val == -1) {
                removed_false = true;
                continue;
            }
            buf.items[j] = l;
            j += 1;
        }
        buf.shrinkRetainingCapacity(j);

        if (removed_false and buf.items.len > 0) try self.drup_emitter.emitLearnedClause(buf.items);

        switch (buf.items.len) {
            0 => {
                self.ok = false;
                try self.drup_emitter.emitEmptyClause();
                return false;
            },
            1 => {
                self.assignLit(buf.items[0], null);
                if (try self.propagate() != null) {
                    self.ok = false;
                    try self.drup_emitter.emitEmptyClause();
                    return false;
                }
                return true;
            },
            else => {
                _ = try self.allocClause(buf.items, false, 0);
                return true;
            },
        }
    }

    fn litOrder(_: void, a: Lit, b: Lit) bool {
        const va = @abs(a);
        const vb = @abs(b);
        if (va != vb) return va < vb;
        return a < b;
    }

    fn assignLit(self: *Solver, lit: Lit, reason: ?usize) void {
        const v = varOf(lit);
        self.assigns[v] = if (lit > 0) 1 else -1;
        self.levels[v] = self.decisionLevel();
        self.reasons[v] = reason;
        self.trail.appendAssumeCapacity(lit);
    }

    /// Unit propagation over the two-watched-literal scheme. Returns the index
    /// of a conflicting clause, or null when a fixpoint is reached.
    pub fn propagate(self: *Solver) !?usize {
        while (self.qhead < self.trail.items.len) {
            const p = self.trail.items[self.qhead];
            self.qhead += 1;
            self.stats.propagations += 1;
            const false_lit = -p;
            const ws = &self.watches[toLitIdx(false_lit)];

            var i: usize = 0;
            var j: usize = 0;
            while (i < ws.items.len) {
                const w = ws.items[i];
                if (self.litValue(w.blocker) == 1) {
                    ws.items[j] = w;
                    i += 1;
                    j += 1;
                    continue;
                }
                const lits = self.clauses.items[w.cref].lits;
                if (lits[0] == false_lit) {
                    lits[0] = lits[1];
                    lits[1] = false_lit;
                }
                i += 1;

                const first = lits[0];
                const nw = Watcher{ .cref = w.cref, .blocker = first };
                if (first != w.blocker and self.litValue(first) == 1) {
                    ws.items[j] = nw;
                    j += 1;
                    continue;
                }

                var found = false;
                for (lits[2..], 2..) |lk, k| {
                    if (self.litValue(lk) != -1) {
                        lits[1] = lk;
                        lits[k] = false_lit;
                        self.watches[toLitIdx(lk)].append(self.allocator, nw) catch |err| {
                            // Restore the clause and the watch list before failing.
                            lits[k] = lk;
                            lits[1] = false_lit;
                            ws.items[j] = nw;
                            j += 1;
                            std.mem.copyForwards(Watcher, ws.items[j..], ws.items[i..]);
                            ws.shrinkRetainingCapacity(j + ws.items.len - i);
                            return err;
                        };
                        found = true;
                        break;
                    }
                }
                if (found) continue;

                ws.items[j] = nw;
                j += 1;
                if (self.litValue(first) == -1) {
                    // Conflict: keep the remaining watchers and stop.
                    std.mem.copyForwards(Watcher, ws.items[j..], ws.items[i..]);
                    ws.shrinkRetainingCapacity(j + ws.items.len - i);
                    self.qhead = self.trail.items.len;
                    return w.cref;
                }
                self.assignLit(first, w.cref);
            }
            ws.shrinkRetainingCapacity(j);
        }
        return null;
    }

    fn cancelUntil(self: *Solver, level: u32) void {
        if (self.decisionLevel() <= level) return;
        const target = self.trail_lim.items[level];
        var idx = self.trail.items.len;
        while (idx > target) {
            idx -= 1;
            const lit = self.trail.items[idx];
            const v = varOf(lit);
            self.assigns[v] = 0;
            self.reasons[v] = null;
            self.polarity[v] = lit > 0;
            self.heapInsert(@intCast(v));
        }
        self.trail.shrinkRetainingCapacity(target);
        self.trail_lim.shrinkRetainingCapacity(level);
        self.qhead = target;
    }

    // ------------------------------------------------------------ analysis

    fn abstractLevel(self: *const Solver, v: usize) u32 {
        return @as(u32, 1) << @intCast(self.levels[v] & 31);
    }

    /// First-UIP conflict analysis. Leaves the asserting clause in
    /// `learnt_buf` (asserting literal first, highest remaining level second)
    /// and returns the backjump level.
    fn analyze(self: *Solver, conflict: usize) !u32 {
        const a = self.allocator;
        const out = &self.learnt_buf;
        out.clearRetainingCapacity();
        try out.append(a, 0); // placeholder for the asserting literal

        var path_count: usize = 0;
        var p: ?Lit = null;
        var index = self.trail.items.len;
        var cref: usize = conflict;
        const dl = self.decisionLevel();

        while (true) {
            const c = &self.clauses.items[cref];
            if (c.learnt) self.claBump(cref);
            const start: usize = if (p == null) 0 else 1;
            for (c.lits[start..]) |q| {
                const v = varOf(q);
                if (!self.seen[v] and self.levels[v] > 0) {
                    self.varBump(v);
                    self.seen[v] = true;
                    if (self.levels[v] >= dl) {
                        path_count += 1;
                    } else {
                        try out.append(a, q);
                    }
                }
            }
            // Walk back to the next marked literal on the trail.
            while (true) {
                index -= 1;
                if (self.seen[varOf(self.trail.items[index])]) break;
            }
            const lit = self.trail.items[index];
            p = lit;
            self.seen[varOf(lit)] = false;
            path_count -= 1;
            if (path_count == 0) break;
            cref = self.reasons[varOf(lit)].?;
        }
        out.items[0] = -p.?;

        // Recursive clause minimization: drop literals implied by the rest.
        const toclear = &self.analyze_toclear;
        toclear.clearRetainingCapacity();
        try toclear.appendSlice(a, out.items);
        var abstract: u32 = 0;
        for (out.items[1..]) |l| abstract |= self.abstractLevel(varOf(l));
        const before = out.items.len;
        var j: usize = 1;
        for (1..out.items.len) |i| {
            const l = out.items[i];
            if (self.reasons[varOf(l)] == null or !(try self.litRedundant(l, abstract))) {
                out.items[j] = l;
                j += 1;
            }
        }
        out.shrinkRetainingCapacity(j);
        self.stats.minimized_literals += before - j;
        for (toclear.items) |l| self.seen[varOf(l)] = false;

        if (out.items.len == 1) return 0;
        var max_i: usize = 1;
        for (2..out.items.len) |i| {
            if (self.levels[varOf(out.items[i])] > self.levels[varOf(out.items[max_i])]) max_i = i;
        }
        std.mem.swap(Lit, &out.items[1], &out.items[max_i]);
        return self.levels[varOf(out.items[1])];
    }

    fn litRedundant(self: *Solver, p: Lit, abstract: u32) !bool {
        const a = self.allocator;
        const stack = &self.analyze_stack;
        stack.clearRetainingCapacity();
        try stack.append(a, p);
        const top = self.analyze_toclear.items.len;
        while (stack.pop()) |q| {
            const c = self.clauses.items[self.reasons[varOf(q)].?].lits;
            for (c[1..]) |l| {
                const v = varOf(l);
                if (self.seen[v] or self.levels[v] == 0) continue;
                if (self.reasons[v] != null and (self.abstractLevel(v) & abstract) != 0) {
                    self.seen[v] = true;
                    try stack.append(a, l);
                    try self.analyze_toclear.append(a, l);
                } else {
                    for (self.analyze_toclear.items[top..]) |t| self.seen[varOf(t)] = false;
                    self.analyze_toclear.shrinkRetainingCapacity(top);
                    return false;
                }
            }
        }
        return true;
    }

    fn computeLbd(self: *Solver, lits: []const Lit) u32 {
        self.stamp += 1;
        var n: u32 = 0;
        for (lits) |l| {
            const lvl = self.levels[varOf(l)];
            if (self.level_stamp[lvl] != self.stamp) {
                self.level_stamp[lvl] = self.stamp;
                n += 1;
            }
        }
        return n;
    }

    fn isLocked(self: *const Solver, cref: usize) bool {
        const c = self.clauses.items[cref];
        const v = varOf(c.lits[0]);
        return self.reasons[v] == cref and self.litValue(c.lits[0]) == 1;
    }

    const ReduceCtx = struct {
        clauses: []const Clause,
        fn worse(ctx: ReduceCtx, a: u32, b: u32) bool {
            const ca = ctx.clauses[a];
            const cb = ctx.clauses[b];
            if (ca.lbd != cb.lbd) return ca.lbd > cb.lbd;
            return ca.activity < cb.activity;
        }
    };

    /// Delete roughly half of the learned clauses, worst LBD and lowest
    /// activity first. Binary clauses, glue clauses (LBD <= 2) and clauses
    /// that are currently reasons are kept. Deletions are logged to DRUP.
    fn reduceDb(self: *Solver) !void {
        const a = self.allocator;
        var cands: std.ArrayList(u32) = .empty;
        defer cands.deinit(a);
        for (self.clauses.items, 0..) |c, i| {
            if (c.learnt and !c.deleted) try cands.append(a, @intCast(i));
        }
        std.mem.sortUnstable(u32, cands.items, ReduceCtx{ .clauses = self.clauses.items }, ReduceCtx.worse);

        const limit = cands.items.len / 2;
        var removed: usize = 0;
        for (cands.items[0..limit]) |cref| {
            const c = &self.clauses.items[cref];
            if (c.lbd <= 2 or c.lits.len <= 2 or self.isLocked(cref)) continue;
            try self.drup_emitter.emitDeletion(c.lits);
            c.deleted = true;
            removed += 1;
        }
        if (removed == 0) return;

        for (self.watches) |*ws| {
            var j: usize = 0;
            for (ws.items) |w| {
                if (!self.clauses.items[w.cref].deleted) {
                    ws.items[j] = w;
                    j += 1;
                }
            }
            ws.shrinkRetainingCapacity(j);
        }
        try self.free_slots.ensureUnusedCapacity(a, removed);
        for (cands.items[0..limit]) |cref| {
            const c = &self.clauses.items[cref];
            if (!c.deleted or c.lits.len == 0) continue;
            a.free(c.lits);
            c.lits = &.{};
            self.free_slots.appendAssumeCapacity(cref);
        }
        self.num_learnts -= removed;
        self.stats.deleted_clauses += removed;
        self.stats.reductions += 1;
    }

    fn pickBranchLit(self: *Solver) ?Lit {
        while (self.heapPop()) |v| {
            if (self.assigns[v] == 0) {
                const lit: Lit = @intCast(v);
                return if (self.polarity[v]) lit else -lit;
            }
        }
        return null;
    }

    /// Luby restart sequence 1,1,2,1,1,2,4,... scaled by `y`.
    pub fn luby(y: f64, x_in: u64) f64 {
        var size: u64 = 1;
        var seq: u32 = 0;
        while (size < x_in + 1) {
            seq += 1;
            size = 2 * size + 1;
        }
        var x = x_in;
        while (size - 1 != x) {
            size = (size - 1) >> 1;
            seq -= 1;
            x = x % size;
        }
        return std.math.pow(f64, y, @floatFromInt(seq));
    }

    fn search(self: *Solver, nof_conflicts: u64, budget_end: ?u64) !Outcome {
        var conflicts_here: u64 = 0;
        while (true) {
            if (try self.propagate()) |confl| {
                self.stats.conflicts += 1;
                conflicts_here += 1;
                if (self.decisionLevel() == 0) {
                    self.ok = false;
                    try self.drup_emitter.emitEmptyClause();
                    return .unsat;
                }
                const bt = try self.analyze(confl);
                self.cancelUntil(bt);
                const learnt = self.learnt_buf.items;
                try self.drup_emitter.emitLearnedClause(learnt);
                self.stats.learned_literals += learnt.len;
                if (learnt.len == 1) {
                    self.stats.learned_units += 1;
                    self.assignLit(learnt[0], null);
                } else {
                    const lbd = self.computeLbd(learnt);
                    const cref = try self.allocClause(learnt, true, lbd);
                    self.stats.learned_clauses += 1;
                    self.claBump(cref);
                    self.assignLit(learnt[0], cref);
                }
                self.var_inc /= self.var_decay;
                self.cla_inc /= self.cla_decay;
                if (budget_end) |end| {
                    if (self.stats.conflicts >= end) {
                        self.cancelUntil(0);
                        return .unknown;
                    }
                }
            } else {
                if (conflicts_here >= nof_conflicts) {
                    self.cancelUntil(0);
                    return .unknown;
                }
                if (@as(f64, @floatFromInt(self.num_learnts)) >= self.max_learnts + @as(f64, @floatFromInt(self.trail.items.len))) {
                    try self.reduceDb();
                    self.max_learnts *= 1.1;
                }
                const next = self.pickBranchLit() orelse {
                    @memcpy(self.model, self.assigns);
                    self.has_model = true;
                    return .sat;
                };
                self.stats.decisions += 1;
                self.trail_lim.appendAssumeCapacity(self.trail.items.len);
                self.assignLit(next, null);
            }
        }
    }

    /// Solve with an optional conflict budget. Returns `.unknown` when the
    /// budget is exhausted before a verdict; the solver can be resumed.
    pub fn solveLimited(self: *Solver, max_conflicts: ?u64) !Outcome {
        self.has_model = false;
        if (!self.ok) return .unsat;
        self.cancelUntil(0);
        if (try self.propagate() != null) {
            self.ok = false;
            try self.drup_emitter.emitEmptyClause();
            return .unsat;
        }
        if (self.max_learnts == 0) {
            self.max_learnts = @max(@as(f64, @floatFromInt(self.num_original)) / 3.0, 2000.0);
        }
        const budget_end: ?u64 = if (max_conflicts) |m| self.stats.conflicts +| m else null;
        var round: u64 = 0;
        while (true) : (round += 1) {
            const limit_f = luby(2.0, round) * @as(f64, @floatFromInt(self.restart_base));
            const outcome = try self.search(@intFromFloat(limit_f), budget_end);
            switch (outcome) {
                .sat, .unsat => return outcome,
                .unknown => {
                    if (budget_end) |end| {
                        if (self.stats.conflicts >= end) return .unknown;
                    }
                    self.stats.restarts += 1;
                },
            }
        }
    }

    pub fn solve(self: *Solver) !SolverResult {
        return switch (try self.solveLimited(null)) {
            .sat => .sat,
            .unsat => .unsat,
            .unknown => unreachable,
        };
    }
};

// ------------------------------------------------------------------ tests

fn expectModelSatisfies(s: *const Solver, clauses: []const []const Lit) !void {
    for (clauses) |c| {
        var sat = false;
        for (c) |l| {
            const v: u32 = @abs(l);
            const val = s.modelValue(v);
            if ((l > 0 and val == 1) or (l < 0 and val == -1)) sat = true;
        }
        try std.testing.expect(sat);
    }
}

test "Tanzanite SAT instance" {
    var solver = try Solver.init(std.testing.allocator, 3);
    defer solver.deinit();

    // (1 or 2) and (-1 or 3) and (-2 or -3)
    const cls = [_][]const Lit{ &.{ 1, 2 }, &.{ -1, 3 }, &.{ -2, -3 } };
    for (cls) |c| _ = try solver.addClause(c);

    const res = try solver.solve();
    try std.testing.expectEqual(SolverResult.sat, res);
    try expectModelSatisfies(&solver, &cls);
}

test "Tanzanite UNSAT instance with DRUP Certificate" {
    var solver = try Solver.init(std.testing.allocator, 2);
    defer solver.deinit();

    // 2-variable contradiction: (1 or 2) and (1 or -2) and (-1 or 2) and (-1 or -2)
    _ = try solver.addClause(&[_]Lit{ 1, 2 });
    _ = try solver.addClause(&[_]Lit{ 1, -2 });
    _ = try solver.addClause(&[_]Lit{ -1, 2 });
    _ = try solver.addClause(&[_]Lit{ -1, -2 });

    const res = try solver.solve();
    try std.testing.expectEqual(SolverResult.unsat, res);

    const proof = solver.drup_emitter.getProofText();
    // Must end with 0 indicating empty clause derived
    try std.testing.expect(proof.len > 0);
    try std.testing.expect(std.mem.endsWith(u8, proof, "0\n"));
}

test "regression: learning the negated conflict clause made SAT formulas UNSAT" {
    // Random 3-SAT instance (20 vars, 91 clauses, seed 1) that the 0.1.0
    // solver wrongly reported as unsatisfiable.
    const text = @embedFile("testdata/r1_sat.cnf");
    var f = try dimacs.Formula.parseDimacs(std.testing.allocator, text);
    defer f.deinit();
    var s = try Solver.init(std.testing.allocator, f.num_vars);
    defer s.deinit();
    for (f.clauses.items) |c| _ = try s.addClause(c.items);
    try std.testing.expectEqual(SolverResult.sat, try s.solve());
    try std.testing.expect(f.isSatisfiedBy(s.model));
}

test "input normalization: duplicates, tautologies, empty clause, growth" {
    var s = try Solver.init(std.testing.allocator, 0);
    defer s.deinit();
    try std.testing.expect(try s.addClause(&.{ 5, 5, -7, 5 }));
    try std.testing.expect(try s.addClause(&.{ 3, -3 })); // tautology dropped
    try std.testing.expectEqual(@as(u32, 7), s.num_vars);
    try std.testing.expectEqual(@as(usize, 1), s.num_original);
    try std.testing.expectEqualSlices(Lit, &.{ 5, -7 }, s.clauses.items[0].lits);
    try std.testing.expectError(error.InvalidLiteral, s.addClause(&.{ 1, 0 }));
    try std.testing.expectError(error.VariableLimitExceeded, s.addClause(&.{std.math.minInt(Lit)}));
    try std.testing.expectEqual(SolverResult.sat, try s.solve());
    try std.testing.expect(!try s.addClause(&.{}));
    try std.testing.expectEqual(SolverResult.unsat, try s.solve());
}

test "incremental: clauses added after SAT are honoured" {
    var s = try Solver.init(std.testing.allocator, 3);
    defer s.deinit();
    _ = try s.addClause(&.{ 1, 2, 3 });
    try std.testing.expectEqual(SolverResult.sat, try s.solve());
    _ = try s.addClause(&.{-1});
    _ = try s.addClause(&.{-2});
    try std.testing.expectEqual(SolverResult.sat, try s.solve());
    try std.testing.expectEqual(@as(i8, 1), s.modelValue(3));
    try std.testing.expect(!try s.addClause(&.{-3}));
    try std.testing.expectEqual(SolverResult.unsat, try s.solve());
}

test "Luby sequence" {
    const expected = [_]f64{ 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8 };
    for (expected, 0..) |e, i| try std.testing.expectEqual(e, Solver.luby(2.0, i));
}
