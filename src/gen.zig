//! Deterministic generators for classic benchmark families.

const std = @import("std");
const dimacs = @import("dimacs.zig");

pub const Lit = dimacs.Lit;
pub const Formula = dimacs.Formula;

/// Pigeonhole principle PHP(holes+1, holes): `holes + 1` pigeons must each sit
/// in one of `holes` holes with no two sharing a hole. Always unsatisfiable
/// for holes >= 1, and exponentially hard for resolution.
pub fn pigeonhole(allocator: std.mem.Allocator, holes: u32) !Formula {
    if (holes == 0 or holes > 200) return error.InvalidArgument;
    var f = Formula.init(allocator);
    errdefer f.deinit();
    const pigeons = holes + 1;
    f.num_vars = pigeons * holes;
    f.declared_vars = f.num_vars;
    var buf: std.ArrayList(Lit) = .empty;
    defer buf.deinit(allocator);
    for (0..pigeons) |p| {
        buf.clearRetainingCapacity();
        for (0..holes) |h| try buf.append(allocator, phpVar(holes, p, h));
        try f.addClause(buf.items);
    }
    for (0..holes) |h| {
        for (0..pigeons) |a| {
            for (a + 1..pigeons) |b| {
                try f.addClause(&.{ -phpVar(holes, a, h), -phpVar(holes, b, h) });
            }
        }
    }
    f.declared_clauses = f.clauses.items.len;
    return f;
}

fn phpVar(holes: u32, p: usize, h: usize) Lit {
    return @intCast(p * holes + h + 1);
}

/// Uniform random k-SAT: each clause picks `k` distinct variables with random
/// signs. The same seed always yields the same formula.
pub fn randomKSat(allocator: std.mem.Allocator, num_vars: u32, num_clauses: u32, k: u32, seed: u64) !Formula {
    if (k == 0 or k > num_vars or num_vars > dimacs.max_vars or k > 64) return error.InvalidArgument;
    var prng = std.Random.DefaultPrng.init(seed);
    const rand = prng.random();
    var f = Formula.init(allocator);
    errdefer f.deinit();
    f.num_vars = num_vars;
    f.declared_vars = num_vars;
    var buf: [64]Lit = undefined;
    for (0..num_clauses) |_| {
        var n: usize = 0;
        while (n < k) {
            const v: Lit = @intCast(rand.intRangeAtMost(u32, 1, num_vars));
            if (std.mem.indexOfScalar(Lit, buf[0..n], v) != null or
                std.mem.indexOfScalar(Lit, buf[0..n], -v) != null) continue;
            buf[n] = if (rand.boolean()) v else -v;
            n += 1;
        }
        try f.addClause(buf[0..n]);
    }
    f.declared_clauses = num_clauses;
    return f;
}

/// Parity chain x1 xor x2 xor ... xor xn = 1, encoded as a chain of 3-variable
/// XOR constraints over auxiliary variables. With `contradict` an additional
/// copy forces the parity to 0, making the formula unsatisfiable.
pub fn parity(allocator: std.mem.Allocator, n: u32, contradict: bool) !Formula {
    if (n < 2 or n > 100_000) return error.InvalidArgument;
    var f = Formula.init(allocator);
    errdefer f.deinit();
    // Variables 1..n are inputs; aux chains follow.
    var next: Lit = @intCast(n + 1);
    const copies: usize = if (contradict) 2 else 1;
    for (0..copies) |copy| {
        var acc: Lit = 1;
        for (2..n + 1) |i| {
            const out = next;
            next += 1;
            try xor3(&f, acc, @intCast(i), out);
            acc = out;
        }
        try f.addClause(&.{if (copy == 0) acc else -acc});
    }
    f.declared_vars = f.num_vars;
    f.declared_clauses = f.clauses.items.len;
    return f;
}

/// out <-> a xor b
fn xor3(f: *Formula, a: Lit, b: Lit, out: Lit) !void {
    try f.addClause(&.{ -a, -b, -out });
    try f.addClause(&.{ a, b, -out });
    try f.addClause(&.{ a, -b, out });
    try f.addClause(&.{ -a, b, out });
}

test "pigeonhole shape" {
    var f = try pigeonhole(std.testing.allocator, 3);
    defer f.deinit();
    try std.testing.expectEqual(@as(u32, 12), f.num_vars);
    // 4 pigeon clauses + 3 holes * C(4,2) exclusions
    try std.testing.expectEqual(@as(usize, 4 + 3 * 6), f.clauses.items.len);
}

test "random k-SAT is deterministic and well formed" {
    var a = try randomKSat(std.testing.allocator, 30, 100, 3, 42);
    defer a.deinit();
    var b = try randomKSat(std.testing.allocator, 30, 100, 3, 42);
    defer b.deinit();
    for (a.clauses.items, b.clauses.items) |x, y| {
        try std.testing.expectEqualSlices(Lit, x.items, y.items);
        try std.testing.expectEqual(@as(usize, 3), x.items.len);
        for (x.items) |l| try std.testing.expect(@abs(l) >= 1 and @abs(l) <= 30);
    }
    try std.testing.expectError(error.InvalidArgument, randomKSat(std.testing.allocator, 2, 1, 3, 0));
}
