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

/// Clause reference: offset of the clause header in `Solver.arena`.
pub const CRef = u32;
const no_reason: CRef = std.math.maxInt(CRef);

/// Clauses live back to back in one arena of 32-bit words:
/// `[header, lbd, activity, lit0, lit1, ...]`. The header holds the size in
/// its upper bits and the learnt/deleted flags in the low two bits.
const hdr_words = 3;
const flag_learnt: u32 = 1;
const flag_deleted: u32 = 2;
const max_clause_size: usize = (1 << 30) - 1;

const Watcher = struct {
    cref: CRef,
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
    /// Clause arena (see `CRef`). Deleted clauses stay in place until
    /// `collectGarbage` compacts the arena and rewrites every reference.
    arena: std.ArrayList(Lit) = .empty,
    wasted: usize = 0,
    /// Number of arena compactions so far.
    gc_runs: u64 = 0,
    num_original: usize = 0,
    num_learnts: usize = 0,

    // Per-variable state, indexed 1..num_vars (index 0 unused).
    assigns: []i8, // 0 = Undef, 1 = True, -1 = False
    levels: []u32,
    reasons: []CRef, // `no_reason` for decisions, units and unassigned variables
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
        self.arena.deinit(a);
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
        if (old.len >= n) return old;
        const new = try a.realloc(old, n);
        if (new.len > old.len) @memset(new[old.len..], fill);
        return new;
    }

    /// Grow every per-variable structure so that variables 1..n are valid.
    /// When memory runs out some arrays may already be longer; `num_vars`
    /// stays as it was and a later call completes the growth.
    pub fn ensureVars(self: *Solver, n: u32) !void {
        if (n <= self.num_vars and self.watches.len != 0) return;
        if (n > dimacs.max_vars) return error.VariableLimitExceeded;
        const a = self.allocator;
        // Grow by half at least, so that adding variables one at a time does
        // not copy every array each time.
        const needed = @as(usize, n) + 1;
        const total: usize = if (self.watches.len >= needed * 2)
            self.watches.len / 2 // the watch lists grow last
        else
            @max(needed, @min(needed + needed / 2, @as(usize, dimacs.max_vars) + 1) * @intFromBool(self.num_vars > 0));

        self.assigns = try growSlice(a, i8, self.assigns, total, 0);
        self.levels = try growSlice(a, u32, self.levels, total, 0);
        self.reasons = try growSlice(a, CRef, self.reasons, total, no_reason);
        self.activity = try growSlice(a, f64, self.activity, total, 0);
        self.polarity = try growSlice(a, bool, self.polarity, total, false);
        self.seen = try growSlice(a, bool, self.seen, total, false);
        self.heap_index = try growSlice(a, i32, self.heap_index, total, -1);
        self.model = try growSlice(a, i8, self.model, total, 0);
        self.level_stamp = try growSlice(a, u64, self.level_stamp, total, 0);

        const old_lits = self.watches.len;
        if (old_lits < total * 2) {
            const new_watches = try a.realloc(self.watches, total * 2);
            for (new_watches[old_lits..]) |*w| w.* = .empty;
            self.watches = new_watches;
        }

        // The trail never holds more than one entry per variable, so reserving
        // here lets assignLit append without a fallible allocation.
        try self.trail.ensureTotalCapacity(a, total);
        try self.trail_lim.ensureTotalCapacity(a, total);
        try self.heap.ensureTotalCapacity(a, total);

        for (self.num_vars + 1..@as(usize, n) + 1) |v| self.heapInsert(@intCast(v));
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

    // ------------------------------------------------------- clause arena

    inline fn header(self: *const Solver, cref: CRef) u32 {
        return @bitCast(self.arena.items[cref]);
    }

    inline fn clauseSize(self: *const Solver, cref: CRef) usize {
        return self.header(cref) >> 2;
    }

    inline fn isLearnt(self: *const Solver, cref: CRef) bool {
        return self.header(cref) & flag_learnt != 0;
    }

    inline fn isDeleted(self: *const Solver, cref: CRef) bool {
        return self.header(cref) & flag_deleted != 0;
    }

    /// Literals of a clause. Invalidated by anything that grows the arena.
    pub inline fn clauseLits(self: *const Solver, cref: CRef) []Lit {
        return self.arena.items[cref + hdr_words ..][0..self.clauseSize(cref)];
    }

    inline fn clauseLbd(self: *const Solver, cref: CRef) u32 {
        return @bitCast(self.arena.items[cref + 1]);
    }

    inline fn activityPtr(self: *Solver, cref: CRef) *f32 {
        return @ptrCast(&self.arena.items[cref + 2]);
    }

    /// Next clause after `cref` when walking the arena.
    inline fn nextClause(self: *const Solver, cref: CRef) CRef {
        return @intCast(cref + hdr_words + self.clauseSize(cref));
    }

    fn claBump(self: *Solver, cref: CRef) void {
        const act = self.activityPtr(cref);
        act.* += @floatCast(self.cla_inc);
        if (act.* > 1e20) {
            var c: CRef = 0;
            while (c < self.arena.items.len) : (c = self.nextClause(c)) {
                if (self.isLearnt(c) and !self.isDeleted(c)) self.activityPtr(c).* *= 1e-20;
            }
            self.cla_inc *= 1e-20;
        }
    }

    // ------------------------------------------------------------- clauses

    fn allocClause(self: *Solver, lits: []const Lit, learnt: bool, lbd: u32) !CRef {
        const a = self.allocator;
        if (lits.len > max_clause_size) return error.OutOfMemory;
        const words = hdr_words + lits.len;
        if (self.arena.items.len + words >= no_reason) return error.OutOfMemory;
        try self.watches[toLitIdx(lits[0])].ensureUnusedCapacity(a, 1);
        try self.watches[toLitIdx(lits[1])].ensureUnusedCapacity(a, 1);
        try self.arena.ensureUnusedCapacity(a, words);
        const cref: CRef = @intCast(self.arena.items.len);
        const hdr: u32 = (@as(u32, @intCast(lits.len)) << 2) | (if (learnt) flag_learnt else 0);
        self.arena.appendAssumeCapacity(@bitCast(hdr));
        self.arena.appendAssumeCapacity(@bitCast(lbd));
        self.arena.appendAssumeCapacity(@bitCast(@as(f32, 0)));
        self.arena.appendSliceAssumeCapacity(lits);
        self.watches[toLitIdx(lits[0])].appendAssumeCapacity(.{ .cref = cref, .blocker = lits[1] });
        self.watches[toLitIdx(lits[1])].appendAssumeCapacity(.{ .cref = cref, .blocker = lits[0] });
        if (learnt) self.num_learnts += 1 else self.num_original += 1;
        return cref;
    }

    /// Compacts the arena, dropping deleted clauses, and rewrites the clause
    /// references held by watch lists and reasons. Clause order is kept.
    fn collectGarbage(self: *Solver) !void {
        const a = self.allocator;
        var fresh: std.ArrayList(Lit) = .empty;
        try fresh.ensureTotalCapacity(a, self.arena.items.len - self.wasted);
        // Copy live clauses and leave the new reference in the old lbd word.
        var c: CRef = 0;
        while (c < self.arena.items.len) {
            const next = self.nextClause(c);
            if (!self.isDeleted(c)) {
                const to: CRef = @intCast(fresh.items.len);
                fresh.appendSliceAssumeCapacity(self.arena.items[c..next]);
                self.arena.items[c + 1] = @bitCast(to);
            }
            c = next;
        }
        for (self.watches) |*ws| {
            for (ws.items) |*w| w.cref = @bitCast(self.arena.items[w.cref + 1]);
        }
        for (self.trail.items) |lit| {
            const r = &self.reasons[varOf(lit)];
            if (r.* != no_reason) r.* = @bitCast(self.arena.items[r.* + 1]);
        }
        self.arena.deinit(a);
        self.arena = fresh;
        self.wasted = 0;
        self.gc_runs += 1;
    }

    /// Test helper: every watcher names a live clause whose first or second
    /// literal is the watched one, every live clause is watched twice, and
    /// every reason is a live clause starting with the implied literal.
    pub fn checkInvariants(self: *const Solver) !void {
        var live: usize = 0;
        var learnts: usize = 0;
        var wasted: usize = 0;
        var c: CRef = 0;
        while (c < self.arena.items.len) : (c = self.nextClause(c)) {
            if (self.isDeleted(c)) {
                wasted += hdr_words + self.clauseSize(c);
                continue;
            }
            live += 1;
            if (self.isLearnt(c)) learnts += 1;
        }
        if (c != self.arena.items.len or wasted != self.wasted) return error.ArenaCorrupt;
        if (learnts != self.num_learnts or live != self.num_learnts + self.num_original) return error.ArenaCorrupt;
        var watchers: usize = 0;
        for (self.watches, 0..) |ws, idx| {
            for (ws.items) |w| {
                if (w.cref >= self.arena.items.len or self.isDeleted(w.cref)) return error.ArenaCorrupt;
                const lits = self.clauseLits(w.cref);
                if (toLitIdx(lits[0]) != idx and toLitIdx(lits[1]) != idx) return error.ArenaCorrupt;
                watchers += 1;
            }
        }
        if (watchers != 2 * live) return error.ArenaCorrupt;
        for (self.trail.items) |lit| {
            const r = self.reasons[varOf(lit)];
            if (r == no_reason) continue;
            if (self.isDeleted(r) or self.clauseLits(r)[0] != lit) return error.ArenaCorrupt;
        }
    }

    /// Add a clause. Returns false when the clause set became unsatisfiable
    /// at decision level 0 (for instance an empty clause or a contradicting
    /// unit). Variables above the current count are created on demand.
    /// Duplicate literals are merged and tautologies are dropped.
    /// On an error the clause was not added and the solver can still be used.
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

        const proof_mark = self.drup_emitter.mark();
        errdefer self.drup_emitter.rewind(proof_mark);
        if (removed_false and buf.items.len > 0) try self.drup_emitter.emitLearnedClause(buf.items);

        switch (buf.items.len) {
            0 => {
                try self.drup_emitter.emitEmptyClause();
                self.ok = false;
                return false;
            },
            1 => {
                const trail_mark = self.trail.items.len;
                const qhead_mark = self.qhead;
                errdefer {
                    self.undoTrail(trail_mark);
                    self.qhead = qhead_mark;
                }
                self.assignLit(buf.items[0], no_reason);
                if (try self.propagate() != null) {
                    try self.drup_emitter.emitEmptyClause();
                    self.ok = false;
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

    fn assignLit(self: *Solver, lit: Lit, reason: CRef) void {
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
            // Out of memory half way through: visit this literal again.
            errdefer self.qhead -= 1;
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
                const lits = self.clauseLits(w.cref);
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
        self.undoTrail(target);
        self.trail_lim.shrinkRetainingCapacity(level);
        self.qhead = target;
    }

    fn undoTrail(self: *Solver, target: usize) void {
        var idx = self.trail.items.len;
        while (idx > target) {
            idx -= 1;
            const lit = self.trail.items[idx];
            const v = varOf(lit);
            self.assigns[v] = 0;
            self.reasons[v] = no_reason;
            self.polarity[v] = lit > 0;
            self.heapInsert(@intCast(v));
        }
        self.trail.shrinkRetainingCapacity(target);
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
        var cref: CRef = @intCast(conflict);
        const dl = self.decisionLevel();

        while (true) {
            if (self.isLearnt(cref)) self.claBump(cref);
            const start: usize = if (p == null) 0 else 1;
            for (self.clauseLits(cref)[start..]) |q| {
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
            cref = self.reasons[varOf(lit)];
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
            if (self.reasons[varOf(l)] == no_reason or !(try self.litRedundant(l, abstract))) {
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
            const c = self.clauseLits(self.reasons[varOf(q)]);
            for (c[1..]) |l| {
                const v = varOf(l);
                if (self.seen[v] or self.levels[v] == 0) continue;
                if (self.reasons[v] != no_reason and (self.abstractLevel(v) & abstract) != 0) {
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

    fn isLocked(self: *const Solver, cref: CRef) bool {
        const first = self.clauseLits(cref)[0];
        return self.reasons[varOf(first)] == cref and self.litValue(first) == 1;
    }

    const ReduceCtx = struct {
        solver: *Solver,
        fn worse(ctx: ReduceCtx, a: CRef, b: CRef) bool {
            const la = ctx.solver.clauseLbd(a);
            const lb = ctx.solver.clauseLbd(b);
            if (la != lb) return la > lb;
            return ctx.solver.activityPtr(a).* < ctx.solver.activityPtr(b).*;
        }
    };

    /// Delete roughly half of the learned clauses, worst LBD and lowest
    /// activity first. Binary clauses, glue clauses (LBD <= 2) and clauses
    /// that are currently reasons are kept. Deletions are logged to DRUP.
    fn reduceDb(self: *Solver) !void {
        const a = self.allocator;
        var cands: std.ArrayList(CRef) = .empty;
        defer cands.deinit(a);
        try cands.ensureTotalCapacity(a, self.num_learnts);
        var c: CRef = 0;
        while (c < self.arena.items.len) : (c = self.nextClause(c)) {
            if (self.isLearnt(c) and !self.isDeleted(c)) try cands.append(a, c);
        }
        std.mem.sortUnstable(CRef, cands.items, ReduceCtx{ .solver = self }, ReduceCtx.worse);

        const limit = cands.items.len / 2;
        var removed: usize = 0;
        const emit_error: ?anyerror = for (cands.items[0..limit]) |cref| {
            if (self.clauseLbd(cref) <= 2 or self.clauseSize(cref) <= 2 or self.isLocked(cref)) continue;
            self.drup_emitter.emitDeletion(self.clauseLits(cref)) catch |err| break err;
            self.arena.items[cref] = @bitCast(self.header(cref) | flag_deleted);
            self.wasted += hdr_words + self.clauseSize(cref);
            removed += 1;
        } else null;
        // Clauses marked so far must leave the watch lists in any case.
        if (removed == 0) return if (emit_error != null) error.OutOfMemory;

        for (self.watches) |*ws| {
            var j: usize = 0;
            for (ws.items) |w| {
                if (!self.isDeleted(w.cref)) {
                    ws.items[j] = w;
                    j += 1;
                }
            }
            ws.shrinkRetainingCapacity(j);
        }
        self.num_learnts -= removed;
        self.stats.deleted_clauses += removed;
        self.stats.reductions += 1;
        if (emit_error != null) return error.OutOfMemory;
        if (self.wasted * 2 > self.arena.items.len) try self.collectGarbage();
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
                    self.assignLit(learnt[0], no_reason);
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
                self.assignLit(next, no_reason);
            }
        }
    }

    /// Solve with an optional conflict budget. Returns `.unknown` when the
    /// budget is exhausted before a verdict; the solver can be resumed. It
    /// can also be resumed after `error.OutOfMemory`.
    pub fn solveLimited(self: *Solver, max_conflicts: ?u64) !Outcome {
        self.has_model = false;
        if (!self.ok) {
            // Memory may have run out just before the last line of the proof.
            if (!self.drup_emitter.complete) try self.drup_emitter.emitEmptyClause();
            return .unsat;
        }
        self.cancelUntil(0);
        errdefer {
            // An interrupted conflict analysis leaves marks behind that would
            // make the next learned clause too short, and so unsound.
            @memset(self.seen, false);
            self.cancelUntil(0);
        }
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
    try std.testing.expectEqualSlices(Lit, &.{ 5, -7 }, s.clauseLits(0));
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

test "adding variables one at a time grows the arrays geometrically" {
    var failing = std.testing.FailingAllocator.init(std.testing.allocator, .{});
    var s = try Solver.init(failing.allocator(), 0);
    defer s.deinit();
    for (1..20_001) |v| {
        const l: Lit = @intCast(v);
        _ = try s.addClause(&.{ l, -l });
    }
    try std.testing.expectEqual(@as(u32, 20_000), s.num_vars);
    try std.testing.expect(failing.allocated_bytes < 20_000 * 1000);
}
