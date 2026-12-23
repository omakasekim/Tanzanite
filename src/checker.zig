//! Forward DRUP proof checker.
//!
//! Every lemma of a textual DRUP proof must have the reverse unit propagation
//! (RUP) property with respect to the original formula plus all previously
//! accepted lemmas that have not been deleted: assigning the negation of each
//! lemma literal and running unit propagation must yield a conflict. The proof
//! is accepted once the empty clause is derived.
//!
//! Deletion of a clause that is currently the reason for a top-level
//! assignment is ignored (as drat-trim does by default); keeping an implied
//! clause can never make the check unsound.

const std = @import("std");
const dimacs = @import("dimacs.zig");

pub const Lit = dimacs.Lit;

pub const Failure = enum {
    none,
    /// A lemma does not have the RUP property.
    lemma_not_rup,
    /// The proof ended without deriving the empty clause.
    no_empty_clause,
    /// The proof text contains a token that is not a literal or `d`.
    malformed_proof,
};

pub const CheckResult = struct {
    verified: bool = false,
    failure: Failure = .none,
    /// 1-based proof line of the failing lemma or malformed token.
    failure_line: usize = 0,
    lemmas: u64 = 0,
    deletions: u64 = 0,
    ignored_deletions: u64 = 0,
    missing_deletions: u64 = 0,
    propagations: u64 = 0,
};

const CClause = struct {
    lits: []Lit,
    hash: u64,
    deleted: bool = false,
};

pub const Checker = struct {
    allocator: std.mem.Allocator,
    num_vars: u32 = 0,
    clauses: std.ArrayList(CClause) = .empty,
    watches: std.ArrayList(std.ArrayList(u32)) = .empty,
    assigns: std.ArrayList(i8) = .empty,
    reasons: std.ArrayList(?u32) = .empty,
    trail: std.ArrayList(Lit) = .empty,
    qhead: usize = 0,
    /// True once unit propagation over the accepted clauses conflicts at the
    /// top level, i.e. the empty clause is RUP.
    inconsistent: bool = false,
    index: std.AutoHashMapUnmanaged(u64, std.ArrayList(u32)) = .empty,
    scratch: std.ArrayList(Lit) = .empty,
    propagations: u64 = 0,

    pub fn init(allocator: std.mem.Allocator) Checker {
        return .{ .allocator = allocator };
    }

    pub fn deinit(self: *Checker) void {
        const a = self.allocator;
        for (self.clauses.items) |c| a.free(c.lits);
        self.clauses.deinit(a);
        for (self.watches.items) |*w| w.deinit(a);
        self.watches.deinit(a);
        self.assigns.deinit(a);
        self.reasons.deinit(a);
        self.trail.deinit(a);
        var it = self.index.valueIterator();
        while (it.next()) |v| v.deinit(a);
        self.index.deinit(a);
        self.scratch.deinit(a);
    }

    fn ensureVars(self: *Checker, n: u32) !void {
        if (n > dimacs.max_vars) return error.VariableLimitExceeded;
        if (self.assigns.items.len > n) return;
        const a = self.allocator;
        const total: usize = @as(usize, n) + 1;
        try self.assigns.appendNTimes(a, 0, total - self.assigns.items.len);
        try self.reasons.appendNTimes(a, null, total - self.reasons.items.len);
        try self.trail.ensureTotalCapacity(a, total);
        while (self.watches.items.len < total * 2) try self.watches.append(a, .empty);
        self.num_vars = @max(self.num_vars, n);
    }

    inline fn idx(lit: Lit) usize {
        const v: usize = @abs(lit);
        return v * 2 + @intFromBool(lit < 0);
    }

    inline fn value(self: *const Checker, lit: Lit) i8 {
        const val = self.assigns.items[@abs(lit)];
        return if (lit > 0) val else -val;
    }

    fn assign(self: *Checker, lit: Lit, reason: ?u32) void {
        const v: usize = @abs(lit);
        self.assigns.items[v] = if (lit > 0) 1 else -1;
        self.reasons.items[v] = reason;
        self.trail.appendAssumeCapacity(lit);
    }

    fn undo(self: *Checker, len: usize) void {
        while (self.trail.items.len > len) {
            const l = self.trail.pop().?;
            const v: usize = @abs(l);
            self.assigns.items[v] = 0;
            self.reasons.items[v] = null;
        }
        self.qhead = len;
    }

    /// Returns true on conflict.
    fn propagate(self: *Checker) !bool {
        while (self.qhead < self.trail.items.len) {
            const p = self.trail.items[self.qhead];
            self.qhead += 1;
            self.propagations += 1;
            const fl = -p;
            const ws = &self.watches.items[idx(fl)];
            var i: usize = 0;
            var j: usize = 0;
            while (i < ws.items.len) {
                const cref = ws.items[i];
                i += 1;
                const c = &self.clauses.items[cref];
                if (c.deleted) continue; // lazily drop watchers of deleted clauses
                const lits = c.lits;
                if (lits[0] == fl) {
                    lits[0] = lits[1];
                    lits[1] = fl;
                }
                if (self.value(lits[0]) == 1) {
                    ws.items[j] = cref;
                    j += 1;
                    continue;
                }
                var moved = false;
                for (lits[2..], 2..) |lk, k| {
                    if (self.value(lk) != -1) {
                        try self.watches.items[idx(lk)].append(self.allocator, cref);
                        lits[1] = lk;
                        lits[k] = fl;
                        moved = true;
                        break;
                    }
                }
                if (moved) continue;
                ws.items[j] = cref;
                j += 1;
                if (self.value(lits[0]) == -1) {
                    std.mem.copyForwards(u32, ws.items[j..], ws.items[i..]);
                    ws.shrinkRetainingCapacity(j + ws.items.len - i);
                    return true;
                }
                self.assign(lits[0], cref);
            }
            ws.shrinkRetainingCapacity(j);
        }
        return false;
    }

    fn litOrder(_: void, a: Lit, b: Lit) bool {
        return a < b;
    }

    /// Sort and deduplicate `lits` into `scratch`. Returns false for a
    /// tautology.
    fn canonical(self: *Checker, lits: []const Lit) !bool {
        const s = &self.scratch;
        s.clearRetainingCapacity();
        try s.appendSlice(self.allocator, lits);
        std.mem.sortUnstable(Lit, s.items, {}, litOrder);
        var j: usize = 0;
        for (s.items, 0..) |l, i| {
            if (i > 0 and l == s.items[j - 1]) continue;
            s.items[j] = l;
            j += 1;
        }
        s.shrinkRetainingCapacity(j);
        for (s.items) |l| {
            if (std.sort.binarySearch(Lit, s.items, -l, orderLit) != null) return false;
        }
        return true;
    }

    fn orderLit(key: Lit, item: Lit) std.math.Order {
        return std.math.order(key, item);
    }

    fn hashLits(lits: []const Lit) u64 {
        return std.hash.Wyhash.hash(0x74616e7a, std.mem.sliceAsBytes(lits));
    }

    /// Add a clause that is already known to be implied (original clause or
    /// verified lemma) and propagate at the top level.
    pub fn addClause(self: *Checker, lits: []const Lit) !void {
        for (lits) |l| {
            if (l == 0 or l == std.math.minInt(Lit)) return error.InvalidLiteral;
            try self.ensureVars(@abs(l));
        }
        if (!try self.canonical(lits)) return; // tautologies carry no information
        const a = self.allocator;
        const sorted = self.scratch.items;
        const h = hashLits(sorted);
        if (self.clauses.items.len >= std.math.maxInt(u32)) return error.OutOfMemory;
        try self.clauses.ensureUnusedCapacity(a, 1);
        const copy = try a.dupe(Lit, sorted);
        const cref: u32 = @intCast(self.clauses.items.len);
        self.clauses.appendAssumeCapacity(.{ .lits = copy, .hash = h }); // owns `copy` from here on
        const gop = try self.index.getOrPut(a, h);
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        try gop.value_ptr.append(a, cref);

        if (self.inconsistent) return;
        if (copy.len == 0) {
            self.inconsistent = true;
            return;
        }
        // Order: true literals, then unassigned, then false ones.
        var front: usize = 0;
        for (0..copy.len) |i| {
            if (self.value(copy[i]) == 1) {
                std.mem.swap(Lit, &copy[front], &copy[i]);
                front += 1;
            }
        }
        for (front..copy.len) |i| {
            if (self.value(copy[i]) == 0) {
                std.mem.swap(Lit, &copy[front], &copy[i]);
                front += 1;
            }
        }
        if (copy.len >= 2) {
            try self.watches.items[idx(copy[0])].append(a, cref);
            try self.watches.items[idx(copy[1])].append(a, cref);
        }
        const v0 = self.value(copy[0]);
        if (v0 == -1) {
            self.inconsistent = true;
        } else if (v0 == 0 and (copy.len == 1 or self.value(copy[1]) == -1)) {
            self.assign(copy[0], cref);
            if (try self.propagate()) self.inconsistent = true;
        }
    }

    pub const DeleteOutcome = enum { deleted, missing, ignored_reason };

    pub fn deleteClause(self: *Checker, lits: []const Lit) !DeleteOutcome {
        for (lits) |l| {
            if (l == 0 or l == std.math.minInt(Lit)) return error.InvalidLiteral;
            if (@abs(l) > self.num_vars) return .missing;
        }
        if (!try self.canonical(lits)) return .missing;
        const key = self.scratch.items;
        const bucket = self.index.getPtr(hashLits(key)) orelse return .missing;
        for (bucket.items, 0..) |cref, pos| {
            const c = &self.clauses.items[cref];
            if (c.deleted or c.lits.len != key.len) continue;
            // Propagation moves literals around, so compare sorted copies.
            const sorted = try self.allocator.dupe(Lit, c.lits);
            defer self.allocator.free(sorted);
            std.mem.sortUnstable(Lit, sorted, {}, litOrder);
            if (!std.mem.eql(Lit, sorted, key)) continue;
            if (c.lits.len > 0) {
                const v: usize = @abs(c.lits[0]);
                if (self.reasons.items[v] == cref and self.value(c.lits[0]) == 1) return .ignored_reason;
            }
            c.deleted = true;
            _ = bucket.swapRemove(pos);
            return .deleted;
        }
        return .missing;
    }

    /// Reverse unit propagation test for a lemma.
    pub fn isRup(self: *Checker, lits: []const Lit) !bool {
        if (self.inconsistent) return true;
        for (lits) |l| {
            if (l == 0 or l == std.math.minInt(Lit)) return error.InvalidLiteral;
            try self.ensureVars(@abs(l));
        }
        const saved = self.trail.items.len;
        defer self.undo(saved);
        for (lits) |l| {
            switch (self.value(l)) {
                1 => return true,
                0 => self.assign(-l, null),
                else => {},
            }
        }
        return try self.propagate();
    }
};

/// Check a textual DRUP proof against `formula`.
pub fn checkProof(allocator: std.mem.Allocator, formula: *const dimacs.Formula, proof: []const u8) !CheckResult {
    var ck = Checker.init(allocator);
    defer ck.deinit();
    try ck.ensureVars(formula.maxUsedVar());
    for (formula.clauses.items) |c| try ck.addClause(c.items);

    var result = CheckResult{};
    var lemma: std.ArrayList(Lit) = .empty;
    defer lemma.deinit(allocator);
    var is_delete = false;
    var in_clause = false;
    var start_line: usize = 0;
    var line_no: usize = 0;

    var lines = std.mem.splitScalar(u8, proof, '\n');
    outer: while (lines.next()) |line| {
        line_no += 1;
        const trimmed = std.mem.trim(u8, line, " \t\r");
        if (trimmed.len == 0 or trimmed[0] == 'c') continue;
        var tokens = std.mem.tokenizeAny(u8, trimmed, " \t\r");
        while (tokens.next()) |tok| {
            if (!in_clause) {
                in_clause = true;
                start_line = line_no;
                is_delete = false;
                lemma.clearRetainingCapacity();
                if (std.mem.eql(u8, tok, "d")) {
                    is_delete = true;
                    continue;
                }
            }
            const lit = dimacs.parseDecimal(Lit, tok) catch {
                result.failure = .malformed_proof;
                result.failure_line = line_no;
                break :outer;
            };
            if (lit == std.math.minInt(Lit) or @abs(lit) > dimacs.max_vars) {
                result.failure = .malformed_proof;
                result.failure_line = line_no;
                break :outer;
            }
            if (lit != 0) {
                try lemma.append(allocator, lit);
                continue;
            }
            in_clause = false;
            if (is_delete) {
                result.deletions += 1;
                switch (try ck.deleteClause(lemma.items)) {
                    .deleted => {},
                    .missing => result.missing_deletions += 1,
                    .ignored_reason => result.ignored_deletions += 1,
                }
                continue;
            }
            result.lemmas += 1;
            if (!try ck.isRup(lemma.items)) {
                result.failure = .lemma_not_rup;
                result.failure_line = start_line;
                break :outer;
            }
            try ck.addClause(lemma.items);
        }
    }
    if (result.failure == .none and in_clause) {
        result.failure = .malformed_proof;
        result.failure_line = start_line;
    }
    if (result.failure == .none) {
        if (ck.inconsistent) {
            result.verified = true;
        } else {
            result.failure = .no_empty_clause;
        }
    }
    result.propagations = ck.propagations;
    return result;
}

// ------------------------------------------------------------------ tests

fn parse(text: []const u8) !dimacs.Formula {
    return dimacs.Formula.parseDimacs(std.testing.allocator, text);
}

const xor2 = "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";

test "checker accepts a valid refutation and rejects a bogus lemma" {
    var f = try parse(xor2);
    defer f.deinit();
    const good = try checkProof(std.testing.allocator, &f, "1 0\n0\n");
    try std.testing.expect(good.verified);
    try std.testing.expectEqual(@as(u64, 2), good.lemmas);

    // `-2` is not implied: assigning 2 satisfies every clause.
    var g = try parse("p cnf 2 2\n1 2 0\n-1 2 0\n");
    defer g.deinit();
    const bad = try checkProof(std.testing.allocator, &g, "-2 0\n0\n");
    try std.testing.expect(!bad.verified);
    try std.testing.expectEqual(Failure.lemma_not_rup, bad.failure);
    try std.testing.expectEqual(@as(usize, 1), bad.failure_line);
}

test "checker reports incomplete and malformed proofs" {
    var f = try parse(xor2);
    defer f.deinit();
    const incomplete = try checkProof(std.testing.allocator, &f, "c only a comment\n");
    try std.testing.expectEqual(Failure.no_empty_clause, incomplete.failure);
    const malformed = try checkProof(std.testing.allocator, &f, "1 0\n1 q 0\n");
    try std.testing.expectEqual(Failure.malformed_proof, malformed.failure);
    try std.testing.expectEqual(@as(usize, 2), malformed.failure_line);
    const unterminated = try checkProof(std.testing.allocator, &f, "1");
    try std.testing.expectEqual(Failure.malformed_proof, unterminated.failure);
}

test "checker deletions: real, missing and reason clauses" {
    var f = try parse("p cnf 3 3\n1 0\n-1 2 0\n2 3 0\n");
    defer f.deinit();
    const r = try checkProof(std.testing.allocator, &f, "d 3 2 0\nd 2 -1 0\nd 1 2 3 0\n");
    try std.testing.expectEqual(@as(u64, 3), r.deletions);
    try std.testing.expectEqual(@as(u64, 1), r.ignored_deletions); // -1 2 is the reason for 2
    try std.testing.expectEqual(@as(u64, 1), r.missing_deletions);
    try std.testing.expectEqual(Failure.no_empty_clause, r.failure);
}

test "checker: deleting a needed clause makes a later lemma fail" {
    var f = try parse(xor2);
    defer f.deinit();
    const r = try checkProof(std.testing.allocator, &f, "d 1 2 0\n1 0\n0\n");
    try std.testing.expectEqual(Failure.lemma_not_rup, r.failure);
    try std.testing.expectEqual(@as(usize, 2), r.failure_line);
}

test "checker: formula with an empty clause needs only the empty lemma" {
    var f = try parse("p cnf 1 2\n1 0\n0\n");
    defer f.deinit();
    const r = try checkProof(std.testing.allocator, &f, "");
    try std.testing.expect(r.verified);
}

fn checkForLeaks(a: std.mem.Allocator, f: *const dimacs.Formula, proof: []const u8) !void {
    const r = try checkProof(a, f, proof);
    try std.testing.expect(r.verified);
}

test "checker frees everything when any allocation fails" {
    var f = try parse(xor2);
    defer f.deinit();
    try std.testing.checkAllAllocationFailures(std.testing.allocator, checkForLeaks, .{ &f, "3 1 0\nd 1 3 0\n1 0\n0\n" });
}
