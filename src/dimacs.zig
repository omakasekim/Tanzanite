const std = @import("std");

pub const Lit = i32;

/// Largest variable index accepted from a DIMACS header or literal. Keeps a
/// hostile header such as `p cnf 4000000000 1` from triggering a multi-gigabyte
/// allocation inside the solver.
pub const max_vars: u32 = (1 << 26) - 1;

/// Parses a decimal integer. Unlike `std.fmt.parseInt` it does not accept
/// digit separators, so `1_2` is an error and not the number 12.
pub fn parseDecimal(comptime T: type, text: []const u8) std.fmt.ParseIntError!T {
    if (std.mem.indexOfScalar(u8, text, '_') != null) return error.InvalidCharacter;
    return std.fmt.parseInt(T, text, 10);
}

pub const ParseError = error{
    InvalidFormat,
    InvalidHeader,
    DuplicateHeader,
    HeaderAfterClauses,
    MissingHeader,
    InvalidLiteral,
    VariableLimitExceeded,
    UndeclaredVariable,
    ClauseCountMismatch,
    UnterminatedClause,
    OutOfMemory,
};

pub const ParseOptions = struct {
    /// Strict mode turns every specification deviation into an error:
    /// missing header, literals above the declared variable count, a clause
    /// count that differs from the header, and a final clause without `0`.
    strict: bool = false,
};

/// Non-fatal deviations observed in lenient mode, and the line number of the
/// failure when parsing returns an error.
pub const Diagnostics = struct {
    line: usize = 0,
    missing_header: bool = false,
    undeclared_variables: bool = false,
    clause_count_mismatch: bool = false,
    unterminated_clause: bool = false,

    pub fn hasWarnings(self: Diagnostics) bool {
        return self.missing_header or self.undeclared_variables or
            self.clause_count_mismatch or self.unterminated_clause;
    }
};

pub const Formula = struct {
    num_vars: u32,
    clauses: std.ArrayList(std.ArrayList(Lit)) = .empty,
    allocator: std.mem.Allocator,
    /// Variable count from the `p cnf` header, if one was present.
    declared_vars: ?u32 = null,
    /// Clause count from the `p cnf` header, if one was present.
    declared_clauses: ?u64 = null,

    pub fn init(allocator: std.mem.Allocator) Formula {
        return .{
            .num_vars = 0,
            .clauses = .empty,
            .allocator = allocator,
        };
    }

    pub fn deinit(self: *Formula) void {
        for (self.clauses.items) |*c| {
            c.deinit(self.allocator);
        }
        self.clauses.deinit(self.allocator);
    }

    pub fn addClause(self: *Formula, lits: []const Lit) !void {
        var clause: std.ArrayList(Lit) = .empty;
        errdefer clause.deinit(self.allocator);
        try clause.ensureTotalCapacityPrecise(self.allocator, lits.len);
        for (lits) |l| {
            if (l == 0 or l == std.math.minInt(Lit)) return error.InvalidLiteral;
            const var_id: u32 = @abs(l);
            if (var_id > max_vars) return error.VariableLimitExceeded;
            clause.appendAssumeCapacity(l);
            if (var_id > self.num_vars) {
                self.num_vars = var_id;
            }
        }
        try self.clauses.append(self.allocator, clause);
    }

    /// Lenient DIMACS parsing (backward compatible entry point).
    pub fn parseDimacs(allocator: std.mem.Allocator, text: []const u8) !Formula {
        var diag: Diagnostics = .{};
        return parseDimacsOptions(allocator, text, .{}, &diag);
    }

    pub fn parseDimacsOptions(
        allocator: std.mem.Allocator,
        text: []const u8,
        options: ParseOptions,
        diag: *Diagnostics,
    ) ParseError!Formula {
        var formula = Formula.init(allocator);
        errdefer formula.deinit();

        var lines = std.mem.splitScalar(u8, text, '\n');
        var current_clause: std.ArrayList(Lit) = .empty;
        defer current_clause.deinit(allocator);
        var line_no: usize = 0;

        while (lines.next()) |line| {
            line_no += 1;
            diag.line = line_no;
            const trimmed = std.mem.trim(u8, line, " \t\r\x0b\x0c");
            if (trimmed.len == 0 or trimmed[0] == 'c') continue;
            // SATLIB benchmark files end with a `%` line followed by junk.
            if (trimmed[0] == '%') break;

            if (trimmed[0] == 'p') {
                if (formula.declared_vars != null) return error.DuplicateHeader;
                if (formula.clauses.items.len > 0 or current_clause.items.len > 0) return error.HeaderAfterClauses;
                var tokens = std.mem.tokenizeAny(u8, trimmed, " \t\r\x0b\x0c");
                const p = tokens.next().?;
                if (!std.mem.eql(u8, p, "p")) return error.InvalidHeader;
                const format = tokens.next() orelse return error.InvalidHeader;
                if (!std.mem.eql(u8, format, "cnf")) return error.InvalidFormat;
                const nvars_str = tokens.next() orelse return error.InvalidHeader;
                const ncls_str = tokens.next() orelse return error.InvalidHeader;
                if (tokens.next() != null) return error.InvalidHeader;
                if (nvars_str[0] == '-' or nvars_str[0] == '+') return error.InvalidHeader;
                const nvars = parseDecimal(u32, nvars_str) catch |e| switch (e) {
                    error.Overflow => return error.VariableLimitExceeded,
                    error.InvalidCharacter => return error.InvalidHeader,
                };
                if (nvars > max_vars) return error.VariableLimitExceeded;
                const ncls = parseDecimal(u64, ncls_str) catch return error.InvalidHeader;
                formula.declared_vars = nvars;
                formula.declared_clauses = ncls;
                formula.num_vars = nvars;
                continue;
            }

            if (formula.declared_vars == null) {
                if (options.strict) return error.MissingHeader;
                diag.missing_header = true;
            }

            var tokens = std.mem.tokenizeAny(u8, trimmed, " \t\r\x0b\x0c");
            while (tokens.next()) |tok| {
                const lit = parseDecimal(Lit, tok) catch |e| switch (e) {
                    error.Overflow => return error.VariableLimitExceeded,
                    error.InvalidCharacter => return error.InvalidLiteral,
                };
                if (lit == 0) {
                    try formula.addClause(current_clause.items);
                    current_clause.clearRetainingCapacity();
                    continue;
                }
                if (lit == std.math.minInt(Lit)) return error.VariableLimitExceeded;
                const v: u32 = @abs(lit);
                if (v > max_vars) return error.VariableLimitExceeded;
                if (formula.declared_vars) |dv| {
                    if (v > dv) {
                        if (options.strict) return error.UndeclaredVariable;
                        diag.undeclared_variables = true;
                    }
                }
                try current_clause.append(allocator, lit);
            }
        }

        if (current_clause.items.len > 0) {
            if (options.strict) return error.UnterminatedClause;
            diag.unterminated_clause = true;
            try formula.addClause(current_clause.items);
        }

        if (formula.declared_clauses) |dc| {
            if (dc != formula.clauses.items.len) {
                if (options.strict) return error.ClauseCountMismatch;
                diag.clause_count_mismatch = true;
            }
        }
        diag.line = 0;
        return formula;
    }

    /// Largest variable that occurs in a clause; 0 without literals.
    pub fn maxUsedVar(self: *const Formula) u32 {
        var max: u32 = 0;
        for (self.clauses.items) |c| {
            for (c.items) |l| max = @max(max, @abs(l));
        }
        return max;
    }

    /// Serialize as DIMACS CNF with a header matching the stored clauses.
    pub fn writeDimacs(self: *const Formula, w: *std.Io.Writer) std.Io.Writer.Error!void {
        try w.print("p cnf {d} {d}\n", .{ self.num_vars, self.clauses.items.len });
        for (self.clauses.items) |c| {
            for (c.items) |l| try w.print("{d} ", .{l});
            try w.writeAll("0\n");
        }
    }

    /// True when `model[v]` (indexed by variable, 1-based; >0 true, <0 false)
    /// satisfies every clause. Unassigned (0) entries never satisfy a literal.
    pub fn isSatisfiedBy(self: *const Formula, model: []const i8) bool {
        for (self.clauses.items) |c| {
            var sat = false;
            for (c.items) |l| {
                const v: usize = @abs(l);
                if (v >= model.len) continue;
                const val = model[v];
                if ((l > 0 and val > 0) or (l < 0 and val < 0)) {
                    sat = true;
                    break;
                }
            }
            if (!sat) return false;
        }
        return true;
    }
};

test "DIMACS parser basic" {
    const cnf_text =
        \\c A simple 3-clause CNF formula
        \\p cnf 3 3
        \\1 -2 0
        \\2 3 0
        \\-1 -3 0
    ;

    var formula = try Formula.parseDimacs(std.testing.allocator, cnf_text);
    defer formula.deinit();

    try std.testing.expectEqual(@as(u32, 3), formula.num_vars);
    try std.testing.expectEqual(@as(usize, 3), formula.clauses.items.len);

    try std.testing.expectEqualSlices(Lit, &[_]Lit{ 1, -2 }, formula.clauses.items[0].items);
    try std.testing.expectEqualSlices(Lit, &[_]Lit{ 2, 3 }, formula.clauses.items[1].items);
    try std.testing.expectEqualSlices(Lit, &[_]Lit{ -1, -3 }, formula.clauses.items[2].items);
}

test "DIMACS clauses spanning lines, CRLF and SATLIB percent terminator" {
    const text = "c x\r\np cnf 4 2\r\n1 -2\r\n 3 0 -4\t0\r\n%\r\n0\r\n";
    var diag: Diagnostics = .{};
    var f = try Formula.parseDimacsOptions(std.testing.allocator, text, .{ .strict = true }, &diag);
    defer f.deinit();
    try std.testing.expectEqual(@as(usize, 2), f.clauses.items.len);
    try std.testing.expectEqualSlices(Lit, &[_]Lit{ 1, -2, 3 }, f.clauses.items[0].items);
    try std.testing.expectEqualSlices(Lit, &[_]Lit{-4}, f.clauses.items[1].items);
    try std.testing.expect(!diag.hasWarnings());
}

test "DIMACS rejects hostile input with line numbers" {
    const Case = struct { text: []const u8, err: ParseError, line: usize };
    const cases = [_]Case{
        .{ .text = "p cnf 2 1\n1 x 0\n", .err = error.InvalidLiteral, .line = 2 },
        .{ .text = "p cnf 12 1\n1_2 0\n", .err = error.InvalidLiteral, .line = 2 },
        .{ .text = "p cnf 1_2 1\n1 0\n", .err = error.InvalidHeader, .line = 1 },
        .{ .text = "p cnf 2 1\n-2147483648 0\n", .err = error.VariableLimitExceeded, .line = 2 },
        .{ .text = "p cnf 2 1\n99999999999 0\n", .err = error.VariableLimitExceeded, .line = 2 },
        .{ .text = "p cnf 4000000000 1\n1 0\n", .err = error.VariableLimitExceeded, .line = 1 },
        .{ .text = "p cnf 2 1\np cnf 2 1\n", .err = error.DuplicateHeader, .line = 2 },
        .{ .text = "1 0\np cnf 2 1\n", .err = error.HeaderAfterClauses, .line = 2 },
        .{ .text = "p dnf 2 1\n", .err = error.InvalidFormat, .line = 1 },
        .{ .text = "p cnf 2\n", .err = error.InvalidHeader, .line = 1 },
        .{ .text = "p cnf 2 1 7\n", .err = error.InvalidHeader, .line = 1 },
        .{ .text = "p cnf -2 1\n", .err = error.InvalidHeader, .line = 1 },
        .{ .text = "pcnf 2 1\n", .err = error.InvalidHeader, .line = 1 },
    };
    for (cases) |c| {
        var diag: Diagnostics = .{};
        try std.testing.expectError(c.err, Formula.parseDimacsOptions(std.testing.allocator, c.text, .{}, &diag));
        try std.testing.expectEqual(c.line, diag.line);
    }
}

test "DIMACS strict mode versus lenient warnings" {
    const Case = struct { text: []const u8, err: ParseError };
    const cases = [_]Case{
        .{ .text = "1 2 0\n", .err = error.MissingHeader },
        .{ .text = "p cnf 2 1\n1 3 0\n", .err = error.UndeclaredVariable },
        .{ .text = "p cnf 2 2\n1 2 0\n", .err = error.ClauseCountMismatch },
        .{ .text = "p cnf 2 1\n1 2\n", .err = error.UnterminatedClause },
    };
    for (cases) |c| {
        var diag: Diagnostics = .{};
        try std.testing.expectError(c.err, Formula.parseDimacsOptions(std.testing.allocator, c.text, .{ .strict = true }, &diag));
        var diag2: Diagnostics = .{};
        var f = try Formula.parseDimacsOptions(std.testing.allocator, c.text, .{}, &diag2);
        defer f.deinit();
        try std.testing.expect(diag2.hasWarnings());
    }
    // Undeclared variables widen the variable count in lenient mode.
    var diag: Diagnostics = .{};
    var f = try Formula.parseDimacsOptions(std.testing.allocator, "p cnf 2 1\n1 3 0\n", .{}, &diag);
    defer f.deinit();
    try std.testing.expectEqual(@as(u32, 3), f.num_vars);
    try std.testing.expect(diag.undeclared_variables);
}

test "DIMACS fuzz: arbitrary bytes never crash and successes round-trip" {
    var prng = std.Random.DefaultPrng.init(0x7a6e);
    const rand = prng.random();
    const alphabet = "0123456789-- \n\npc%xf\t\r";
    var buf: [96]u8 = undefined;
    var iter: usize = 0;
    while (iter < 4000) : (iter += 1) {
        const len = rand.uintLessThan(usize, buf.len);
        for (buf[0..len]) |*b| {
            b.* = if (rand.uintLessThan(u8, 10) == 0) rand.int(u8) else alphabet[rand.uintLessThan(usize, alphabet.len)];
        }
        var diag: Diagnostics = .{};
        var f = Formula.parseDimacsOptions(std.testing.allocator, buf[0..len], .{}, &diag) catch continue;
        defer f.deinit();

        var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
        defer out.deinit();
        try f.writeDimacs(&out.writer);
        var diag2: Diagnostics = .{};
        var g = try Formula.parseDimacsOptions(std.testing.allocator, out.written(), .{ .strict = true }, &diag2);
        defer g.deinit();
        try std.testing.expectEqual(f.clauses.items.len, g.clauses.items.len);
        for (f.clauses.items, g.clauses.items) |a, b| {
            try std.testing.expectEqualSlices(Lit, a.items, b.items);
        }
    }
}
