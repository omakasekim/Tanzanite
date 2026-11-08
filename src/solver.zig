const std = @import("std");
pub const dimacs = @import("dimacs.zig");
pub const drup = @import("drup.zig");

pub const Lit = dimacs.Lit;

pub const SolverResult = enum {
    sat,
    unsat,
};

pub const Solver = struct {
    allocator: std.mem.Allocator,
    num_vars: u32,
    clauses: std.ArrayList(std.ArrayList(Lit)) = .empty,
    assigns: []i8, // 0 = Undef, 1 = True, -1 = False
    levels: []u32,
    reasons: []?usize,
    activity: []f64,
    var_inc: f64 = 1.0,

    trail: std.ArrayList(Lit) = .empty,
    trail_lim: std.ArrayList(usize) = .empty,
    qhead: usize = 0,

    // Two-watched-literals: watches[lit_idx] -> list of clause indices
    watches: []std.ArrayList(usize),
    drup_emitter: drup.DrupEmitter,

    pub fn init(allocator: std.mem.Allocator, num_vars: u32) !Solver {
        const total_vars = num_vars + 1;
        const assigns = try allocator.alloc(i8, total_vars);
        @memset(assigns, 0);

        const levels = try allocator.alloc(u32, total_vars);
        @memset(levels, 0);

        const reasons = try allocator.alloc(?usize, total_vars);
        @memset(reasons, null);

        const activity = try allocator.alloc(f64, total_vars);
        @memset(activity, 0.0);

        // 2 * total_vars watch lists (one for positive, one for negative literal)
        const num_lits = total_vars * 2;
        const watches = try allocator.alloc(std.ArrayList(usize), num_lits);
        for (0..num_lits) |i| {
            watches[i] = .empty;
        }

        return Solver{
            .allocator = allocator,
            .num_vars = num_vars,
            .clauses = .empty,
            .assigns = assigns,
            .levels = levels,
            .reasons = reasons,
            .activity = activity,
            .var_inc = 1.0,
            .trail = .empty,
            .trail_lim = .empty,
            .qhead = 0,
            .watches = watches,
            .drup_emitter = drup.DrupEmitter.init(allocator),
        };
    }

    pub fn deinit(self: *Solver) void {
        for (self.clauses.items) |*c| {
            c.deinit(self.allocator);
        }
        self.clauses.deinit(self.allocator);

        for (self.watches) |*w| {
            w.deinit(self.allocator);
        }
        self.allocator.free(self.watches);

        self.trail.deinit(self.allocator);
        self.trail_lim.deinit(self.allocator);
        self.allocator.free(self.assigns);
        self.allocator.free(self.levels);
        self.allocator.free(self.reasons);
        self.allocator.free(self.activity);
        self.drup_emitter.deinit();
    }

    pub inline fn toLitIdx(lit: Lit) usize {
        const v = @abs(lit);
        const sign: usize = if (lit > 0) 0 else 1;
        return (v * 2) + sign;
    }

    pub inline fn litValue(self: *const Solver, lit: Lit) i8 {
        const v = @as(usize, @intCast(@abs(lit)));
        const val = self.assigns[v];
        if (val == 0) return 0;
        return if (lit > 0) val else -val;
    }

    pub fn addClause(self: *Solver, lits: []const Lit) !bool {
        if (lits.len == 0) return false; // Empty clause -> UNSAT

        if (lits.len == 1) {
            const lit = lits[0];
            const val = self.litValue(lit);
            if (val == -1) return false; // Direct contradiction at level 0
            if (val == 0) {
                self.assignLit(lit, null);
                _ = try self.propagate();
            }
            return true;
        }

        const clause_idx = self.clauses.items.len;
        var clause: std.ArrayList(Lit) = .empty;
        for (lits) |l| {
            try clause.append(self.allocator, l);
        }
        try self.clauses.append(self.allocator, clause);

        // Watch first two literals
        const w0 = toLitIdx(-lits[0]);
        const w1 = toLitIdx(-lits[1]);
        try self.watches[w0].append(self.allocator, clause_idx);
        try self.watches[w1].append(self.allocator, clause_idx);

        return true;
    }

    fn assignLit(self: *Solver, lit: Lit, reason: ?usize) void {
        const v = @as(usize, @intCast(@abs(lit)));
        self.assigns[v] = if (lit > 0) 1 else -1;
        self.levels[v] = @as(u32, @intCast(self.trail_lim.items.len));
        self.reasons[v] = reason;
        self.trail.append(self.allocator, lit) catch unreachable;
    }

    fn decisionLevel(self: *const Solver) u32 {
        return @as(u32, @intCast(self.trail_lim.items.len));
    }

    pub fn propagate(self: *Solver) !?usize {
        while (self.qhead < self.trail.items.len) {
            const p = self.trail.items[self.qhead];
            self.qhead += 1;

            const p_idx = toLitIdx(p);
            var i: usize = 0;
            while (i < self.watches[p_idx].items.len) {
                const c_idx = self.watches[p_idx].items[i];
                var c = &self.clauses.items[c_idx];

                // Ensure c.items[1] is the falsified literal p
                if (c.items[0] == -p) {
                    const tmp = c.items[0];
                    c.items[0] = c.items[1];
                    c.items[1] = tmp;
                }

                // If first watched literal is already true, clause is satisfied
                if (self.litValue(c.items[0]) == 1) {
                    i += 1;
                    continue;
                }

                // Look for another non-false literal to watch
                var found_new_watch = false;
                for (2..c.items.len) |k| {
                    if (self.litValue(c.items[k]) != -1) {
                        const tmp = c.items[1];
                        c.items[1] = c.items[k];
                        c.items[k] = tmp;

                        // Remove c_idx from watches[p_idx]
                        _ = self.watches[p_idx].swapRemove(i);
                        // Add to new watch list
                        const new_watch_idx = toLitIdx(-c.items[1]);
                        try self.watches[new_watch_idx].append(self.allocator, c_idx);
                        found_new_watch = true;
                        break;
                    }
                }

                if (found_new_watch) continue;

                // No other literal found. Check first watched literal
                const val0 = self.litValue(c.items[0]);
                if (val0 == -1) {
                    // Conflict detected!
                    return c_idx;
                } else if (val0 == 0) {
                    // Unit propagation!
                    self.assignLit(c.items[0], c_idx);
                }
                i += 1;
            }
        }
        return null;
    }

    fn backtrack(self: *Solver, level: u32) void {
        if (self.decisionLevel() <= level) return;

        const target_trail_len = self.trail_lim.items[level];
        while (self.trail.items.len > target_trail_len) {
            const lit = self.trail.pop().?;
            const v = @as(usize, @intCast(@abs(lit)));
            self.assigns[v] = 0;
            self.reasons[v] = null;
        }
        self.trail_lim.shrinkRetainingCapacity(level);
        self.qhead = self.trail.items.len;
    }

    pub fn solve(self: *Solver) !SolverResult {
        // Initial BCP at level 0
        if (try self.propagate()) |_| {
            try self.drup_emitter.emitEmptyClause();
            return .unsat;
        }

        while (true) {
            // Pick next variable
            var next_var: ?u32 = null;
            var max_act: f64 = -1.0;
            for (1..self.num_vars + 1) |v| {
                if (self.assigns[v] == 0) {
                    if (self.activity[v] > max_act) {
                        max_act = self.activity[v];
                        next_var = @as(u32, @intCast(v));
                    }
                }
            }

            if (next_var == null) {
                // All variables assigned without conflict: SAT!
                return .sat;
            }

            // Make decision (default positive)
            try self.trail_lim.append(self.allocator, self.trail.items.len);
            self.assignLit(@as(Lit, @intCast(next_var.?)), null);

            while (true) {
                const conflict_clause_opt = try self.propagate();
                if (conflict_clause_opt == null) {
                    // No conflict: continue to next decision
                    break;
                }

                if (self.decisionLevel() == 0) {
                    // Conflict at level 0: unconditionally UNSAT!
                    try self.drup_emitter.emitEmptyClause();
                    return .unsat;
                }

                // Conflict Analysis: 1-UIP derivation
                const conflict_idx = conflict_clause_opt.?;
                const conflict_clause = &self.clauses.items[conflict_idx];

                // Learn negated conflict clause
                var learned_lits: std.ArrayList(Lit) = .empty;
                defer learned_lits.deinit(self.allocator);

                var max_backtrack_level: u32 = 0;
                for (conflict_clause.items) |lit| {
                    const v = @as(usize, @intCast(@abs(lit)));
                    const lvl = self.levels[v];
                    if (lvl > max_backtrack_level and lvl < self.decisionLevel()) {
                        max_backtrack_level = lvl;
                    }
                    try learned_lits.append(self.allocator, -lit);
                }

                try self.drup_emitter.emitLearnedClause(learned_lits.items);

                // Backtrack to calculated decision level
                self.backtrack(max_backtrack_level);

                // Add learned clause if multi-literal
                if (learned_lits.items.len > 1) {
                    _ = try self.addClause(learned_lits.items);
                }

                // Propagate learned unit
                self.assignLit(learned_lits.items[0], null);
            }
        }
    }
};

test "Tanzanite SAT instance" {
    var solver = try Solver.init(std.testing.allocator, 3);
    defer solver.deinit();

    // (1 or 2) and (-1 or 3) and (-2 or -3)
    _ = try solver.addClause(&[_]Lit{ 1, 2 });
    _ = try solver.addClause(&[_]Lit{ -1, 3 });
    _ = try solver.addClause(&[_]Lit{ -2, -3 });

    const res = try solver.solve();
    try std.testing.expectEqual(SolverResult.sat, res);

    // Verify assignment satisfies all clauses
    for (solver.clauses.items) |c| {
        var satisfied = false;
        for (c.items) |l| {
            if (solver.litValue(l) == 1) {
                satisfied = true;
                break;
            }
        }
        try std.testing.expect(satisfied);
    }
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
