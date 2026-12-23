//! Bounded Auth-Contract Verifier built on Tanzanite's CDCL SAT solver.
//!
//! Encodes an extracted authentication state machine (states + directed
//! transitions, each marked with whether it establishes explicit proof of
//! identity) over `max_steps` steps, then asks whether any terminal ALLOW
//! state is reachable while `verified == false`:
//!
//!   reach(ALLOW) /\ !verified
//!
//! Every path length from 0 to `max_steps` is checked in turn, so a bypass is
//! found however short it is and the trace returned is a shortest one.
//!
//! - `.unsat` at every length: the contract holds within `max_steps`.
//! - `.sat`: a concrete bypass trace `[s0, s1, ..., s_allow]` is returned.
//!
//! The result is about the state machine it is given. It does not extract that
//! machine from a program, and says nothing about paths longer than `max_steps`.

const std = @import("std");
const solver_mod = @import("solver.zig");
const dimacs = solver_mod.dimacs;
const Lit = solver_mod.Lit;
const Solver = solver_mod.Solver;

/// Limit on the encoding, about 2 GB of clauses.
const max_pair_clauses = 50_000_000;

pub const Transition = struct {
    from: u32,
    to: u32,
    /// True only if taking this edge establishes explicit, non-bypassable proof of identity.
    establishes_proof: bool = false,
};

pub const AuthMachine = struct {
    num_states: u32,
    initial_state: u32,
    allow_states: []const u32,
    transitions: []const Transition,
};

pub const ContractReport = struct {
    /// True when no bypass trace to ALLOW without proof exists within `max_steps`.
    holds: bool,
    /// Concrete state sequence reaching an ALLOW state with `verified == false`.
    /// Empty when `holds == true`.
    counterexample: []u32,

    pub fn deinit(self: *ContractReport, allocator: std.mem.Allocator) void {
        allocator.free(self.counterexample);
    }
};

fn pos(v: u32) Lit {
    return @intCast(v);
}

fn neg(v: u32) Lit {
    return -@as(Lit, @intCast(v));
}

/// Checks whether every path of length <= `max_steps` from `initial_state` to
/// any state in `allow_states` passes through at least one edge with
/// `establishes_proof == true`. A state number outside the machine, or a
/// machine without states, is an error rather than an answer.
pub fn verifyAuthContract(
    allocator: std.mem.Allocator,
    machine: AuthMachine,
    max_steps: u32,
) !ContractReport {
    if (machine.initial_state >= machine.num_states) return error.StateOutOfRange;
    for (machine.allow_states) |st| {
        if (st >= machine.num_states) return error.StateOutOfRange;
    }
    for (machine.transitions) |tr| {
        if (tr.from >= machine.num_states or tr.to >= machine.num_states) return error.StateOutOfRange;
    }
    // Without a cycle to revisit, a shortest bypass never needs more steps than there are states.
    const longest = @min(max_steps, machine.num_states - 1);
    var steps: u32 = 0;
    while (steps <= longest) : (steps += 1) {
        const report = try bypassOfLength(allocator, machine, steps);
        if (!report.holds) return report;
    }
    return .{ .holds = true, .counterexample = &[_]u32{} };
}

/// Looks for a path of exactly `max_steps` transitions that ends in ALLOW unverified.
fn bypassOfLength(
    allocator: std.mem.Allocator,
    machine: AuthMachine,
    max_steps: u32,
) !ContractReport {
    if (machine.allow_states.len == 0 or (max_steps > 0 and machine.transitions.len == 0)) {
        return .{ .holds = true, .counterexample = &[_]u32{} };
    }

    const steps = max_steps + 1;
    // Variable layout (1-based DIMACS):
    //   stateVar(t, s)    = 1 + t * num_states + s
    //   verifiedVar(t)    = 1 + steps * num_states + t
    //   edgeVar(t, e)     = 1 + steps * num_states + steps + t * num_edges + e
    const num_edges: u32 = @intCast(machine.transitions.len);
    const wide_vars = @as(u128, steps) * machine.num_states + steps + @as(u128, max_steps) * num_edges;
    if (wide_vars > dimacs.max_vars) return error.MachineTooLarge;
    // "At most one" takes a clause for every pair of states and of edges.
    const states: u128 = machine.num_states;
    const pairs = if (max_steps == 0) 0 else max_steps * (states * (states - 1) / 2 + @as(u128, num_edges) * (num_edges -| 1) / 2);
    if (pairs > max_pair_clauses) return error.MachineTooLarge;
    const total_vars: u32 = @intCast(wide_vars);

    var s = try Solver.init(allocator, total_vars);
    defer s.deinit();

    const stateVar = struct {
        fn id(t: u32, st: u32, n: u32) u32 {
            return 1 + t * n + st;
        }
    }.id;

    const verifiedVar = struct {
        fn id(t: u32, total_steps: u32, n: u32) u32 {
            return 1 + total_steps * n + t;
        }
    }.id;

    const edgeVar = struct {
        fn id(t: u32, e: u32, total_steps: u32, n: u32, ne: u32) u32 {
            return 1 + total_steps * n + total_steps + t * ne + e;
        }
    }.id;

    // Initial state at t = 0: only initial_state is true, verified is false.
    for (0..machine.num_states) |st| {
        const l = if (st == machine.initial_state)
            pos(stateVar(0, @intCast(st), machine.num_states))
        else
            neg(stateVar(0, @intCast(st), machine.num_states));
        _ = try s.addClause(&[_]Lit{l});
    }
    _ = try s.addClause(&[_]Lit{neg(verifiedVar(0, steps, machine.num_states))});

    // At each step t = 0..max_steps-1, enforce exact single-transition semantics.
    for (0..max_steps) |t_usize| {
        const t: u32 = @intCast(t_usize);
        const vt = verifiedVar(t, steps, machine.num_states);
        const vt1 = verifiedVar(t + 1, steps, machine.num_states);

        // At least one state active at t+1.
        var any_next: std.ArrayList(Lit) = .empty;
        defer any_next.deinit(allocator);
        for (0..machine.num_states) |st| {
            try any_next.append(allocator, pos(stateVar(t + 1, @intCast(st), machine.num_states)));
        }
        _ = try s.addClause(any_next.items);

        // At most one state active at t+1 (ensures a unique trace per step).
        for (0..machine.num_states) |si| {
            for (si + 1..machine.num_states) |sj| {
                const vi = stateVar(t + 1, @intCast(si), machine.num_states);
                const vj = stateVar(t + 1, @intCast(sj), machine.num_states);
                _ = try s.addClause(&[_]Lit{ neg(vi), neg(vj) });
            }
        }

        // At least one edge taken per step if edges exist.
        if (num_edges > 0) {
            var any_edge: std.ArrayList(Lit) = .empty;
            defer any_edge.deinit(allocator);
            for (0..num_edges) |e_usize| {
                const e: u32 = @intCast(e_usize);
                const ev = edgeVar(t, e, steps, machine.num_states, num_edges);
                try any_edge.append(allocator, pos(ev));

                const tr = machine.transitions[e_usize];
                // ev -> at(t, from) /\ at(t+1, to)
                _ = try s.addClause(&[_]Lit{ neg(ev), pos(stateVar(t, tr.from, machine.num_states)) });
                _ = try s.addClause(&[_]Lit{ neg(ev), pos(stateVar(t + 1, tr.to, machine.num_states)) });
                // If edge establishes proof, ev -> verified(t+1)
                if (tr.establishes_proof) {
                    _ = try s.addClause(&[_]Lit{ neg(ev), pos(vt1) });
                } else {
                    // Without proof on this edge, verified(t+1) stays equal to verified(t).
                    _ = try s.addClause(&[_]Lit{ neg(ev), neg(vt1), pos(vt) });
                }
            }
            _ = try s.addClause(any_edge.items);

            // At most one edge taken per step.
            for (0..num_edges) |i| {
                for (i + 1..num_edges) |j| {
                    const ei = edgeVar(t, @intCast(i), steps, machine.num_states, num_edges);
                    const ej = edgeVar(t, @intCast(j), steps, machine.num_states, num_edges);
                    _ = try s.addClause(&[_]Lit{ neg(ei), neg(ej) });
                }
            }
        }

        // Monotonicity: once verified(t) is true, verified(t+1) remains true.
        _ = try s.addClause(&[_]Lit{ neg(vt), pos(vt1) });
    }

    // Target negation of contract at t = max_steps:
    //   at(max_steps, allow) for some allow in allow_states AND !verified(max_steps).
    var allow_clause: std.ArrayList(Lit) = .empty;
    defer allow_clause.deinit(allocator);
    for (machine.allow_states) |allow| {
        try allow_clause.append(allocator, pos(stateVar(max_steps, allow, machine.num_states)));
    }
    _ = try s.addClause(allow_clause.items);
    _ = try s.addClause(&[_]Lit{neg(verifiedVar(max_steps, steps, machine.num_states))});

    const result = try s.solve();
    if (result == .unsat) {
        return .{ .holds = true, .counterexample = &[_]u32{} };
    }

    const trace = try allocator.alloc(u32, steps);
    for (0..steps) |t_usize| {
        const t: u32 = @intCast(t_usize);
        var chosen: u32 = 0;
        for (0..machine.num_states) |st| {
            if (s.modelValue(stateVar(t, @intCast(st), machine.num_states)) > 0) {
                chosen = @intCast(st);
                break;
            }
        }
        trace[t_usize] = chosen;
    }
    return .{ .holds = false, .counterexample = trace };
}

test "auth contract rejects fallthrough path to ALLOW without proof" {
    // States: 0=START, 1=EMPTY_AUTH, 2=VERIFIED, 3=ALLOW
    // Buggy edge: 1 (EMPTY_AUTH) -> 3 (ALLOW) without establishes_proof.
    const machine = AuthMachine{
        .num_states = 4,
        .initial_state = 0,
        .allow_states = &[_]u32{3},
        .transitions = &[_]Transition{
            .{ .from = 0, .to = 1, .establishes_proof = false },
            .{ .from = 0, .to = 2, .establishes_proof = true },
            .{ .from = 2, .to = 3, .establishes_proof = false },
            .{ .from = 1, .to = 3, .establishes_proof = false }, // silent fall-through bug
            .{ .from = 3, .to = 3, .establishes_proof = false },
        },
    };
    var report = try verifyAuthContract(std.testing.allocator, machine, 2);
    defer report.deinit(std.testing.allocator);

    try std.testing.expect(!report.holds);
    try std.testing.expectEqual(@as(usize, 3), report.counterexample.len);
    try std.testing.expectEqual(@as(u32, 0), report.counterexample[0]);
    try std.testing.expectEqual(@as(u32, 1), report.counterexample[1]);
    try std.testing.expectEqual(@as(u32, 3), report.counterexample[2]);
}

test "auth contract proves ALLOW unreachable without explicit proof" {
    // States: 0=START, 1=EMPTY_AUTH, 2=VERIFIED, 3=ALLOW, 4=REJECT
    // Every path to ALLOW passes through 0->2 (establishes_proof = true).
    const machine = AuthMachine{
        .num_states = 5,
        .initial_state = 0,
        .allow_states = &[_]u32{3},
        .transitions = &[_]Transition{
            .{ .from = 0, .to = 1, .establishes_proof = false },
            .{ .from = 1, .to = 4, .establishes_proof = false },
            .{ .from = 4, .to = 4, .establishes_proof = false },
            .{ .from = 0, .to = 2, .establishes_proof = true },
            .{ .from = 2, .to = 3, .establishes_proof = false },
            .{ .from = 3, .to = 3, .establishes_proof = false },
        },
    };
    var report = try verifyAuthContract(std.testing.allocator, machine, 3);
    defer report.deinit(std.testing.allocator);

    try std.testing.expect(report.holds);
    try std.testing.expectEqual(@as(usize, 0), report.counterexample.len);
}

test "a bypass shorter than the bound is found without a self-loop on ALLOW" {
    const machine = AuthMachine{
        .num_states = 2,
        .initial_state = 0,
        .allow_states = &[_]u32{1},
        .transitions = &[_]Transition{.{ .from = 0, .to = 1 }},
    };
    for ([_]u32{ 1, 2, 3, 8, 1000 }) |max_steps| {
        var report = try verifyAuthContract(std.testing.allocator, machine, max_steps);
        defer report.deinit(std.testing.allocator);
        try std.testing.expect(!report.holds);
        try std.testing.expectEqualSlices(u32, &[_]u32{ 0, 1 }, report.counterexample);
    }
    var none = try verifyAuthContract(std.testing.allocator, machine, 0);
    defer none.deinit(std.testing.allocator);
    try std.testing.expect(none.holds);
}

test "starting in ALLOW is a bypass and unknown states are errors" {
    const a = std.testing.allocator;
    var open = try verifyAuthContract(a, .{ .num_states = 2, .initial_state = 0, .allow_states = &.{0}, .transitions = &.{} }, 3);
    defer open.deinit(a);
    try std.testing.expect(!open.holds);
    try std.testing.expectEqualSlices(u32, &[_]u32{0}, open.counterexample);
    try std.testing.expectError(error.MachineTooLarge, verifyAuthContract(a, .{ .num_states = 60_000, .initial_state = 0, .allow_states = &.{1}, .transitions = &.{.{ .from = 0, .to = 2 }} }, 3));
    try std.testing.expectError(error.StateOutOfRange, verifyAuthContract(a, .{ .num_states = 0, .initial_state = 0, .allow_states = &.{}, .transitions = &.{} }, 3));
    try std.testing.expectError(error.StateOutOfRange, verifyAuthContract(a, .{ .num_states = 2, .initial_state = 0, .allow_states = &.{2}, .transitions = &.{} }, 3));
    try std.testing.expectError(error.StateOutOfRange, verifyAuthContract(a, .{ .num_states = 2, .initial_state = 0, .allow_states = &.{1}, .transitions = &.{.{ .from = 0, .to = 7 }} }, 3));
}

test "agrees with a plain graph search on random machines" {
    const a = std.testing.allocator;
    var prng = std.Random.DefaultPrng.init(0x7a);
    const r = prng.random();
    var bypasses: usize = 0;
    const rounds = 2000;
    for (0..rounds) |_| {
        const n = r.intRangeAtMost(u32, 1, 6);
        var edges: [10]Transition = undefined;
        const m = r.uintAtMost(usize, edges.len);
        for (edges[0..m]) |*e| e.* = .{ .from = r.uintLessThan(u32, n), .to = r.uintLessThan(u32, n), .establishes_proof = r.uintLessThan(u8, 3) == 0 };
        const allow = [_]u32{r.uintLessThan(u32, n)};
        const bound = r.uintAtMost(u32, 7);

        // Fewest unproven edges from state 0 to each state, by relaxation.
        var dist: [6]u32 = @splat(std.math.maxInt(u32));
        dist[0] = 0;
        for (0..n) |_| {
            for (edges[0..m]) |e| {
                if (!e.establishes_proof and dist[e.from] != std.math.maxInt(u32)) dist[e.to] = @min(dist[e.to], dist[e.from] + 1);
            }
        }
        var report = try verifyAuthContract(a, .{ .num_states = n, .initial_state = 0, .allow_states = &allow, .transitions = edges[0..m] }, bound);
        defer report.deinit(a);
        try std.testing.expectEqual(dist[allow[0]] > bound, report.holds);
        if (report.holds) continue;

        bypasses += 1;
        try std.testing.expectEqual(dist[allow[0]] + 1, @as(u32, @intCast(report.counterexample.len)));
        try std.testing.expectEqual(allow[0], report.counterexample[report.counterexample.len - 1]);
        for (report.counterexample[0 .. report.counterexample.len - 1], report.counterexample[1..]) |from, to| {
            const real = for (edges[0..m]) |e| {
                if (e.from == from and e.to == to and !e.establishes_proof) break true;
            } else false;
            try std.testing.expect(real);
        }
    }
    // Both answers must be well represented, or the comparison shows nothing.
    try std.testing.expect(bypasses > rounds / 10 and bypasses < rounds * 9 / 10);
}
