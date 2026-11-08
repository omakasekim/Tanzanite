const std = @import("std");

pub const Lit = i32;

pub const Formula = struct {
    num_vars: u32,
    clauses: std.ArrayList(std.ArrayList(Lit)) = .empty,
    allocator: std.mem.Allocator,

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
        for (lits) |l| {
            try clause.append(self.allocator, l);
            const var_id: u32 = @as(u32, @intCast(@abs(l)));
            if (var_id > self.num_vars) {
                self.num_vars = var_id;
            }
        }
        try self.clauses.append(self.allocator, clause);
    }

    pub fn parseDimacs(allocator: std.mem.Allocator, text: []const u8) !Formula {
        var formula = Formula.init(allocator);
        errdefer formula.deinit();

        var lines = std.mem.splitScalar(u8, text, '\n');
        var current_clause: std.ArrayList(Lit) = .empty;
        defer current_clause.deinit(allocator);

        while (lines.next()) |line| {
            const trimmed = std.mem.trim(u8, line, " \t\r");
            if (trimmed.len == 0 or trimmed[0] == 'c') continue;

            if (trimmed[0] == 'p') {
                var tokens = std.mem.tokenizeAny(u8, trimmed, " \t");
                _ = tokens.next(); // 'p'
                const format = tokens.next() orelse continue;
                if (!std.mem.eql(u8, format, "cnf")) return error.InvalidFormat;

                const nvars_str = tokens.next() orelse continue;
                formula.num_vars = try std.fmt.parseInt(u32, nvars_str, 10);
                continue;
            }

            var tokens = std.mem.tokenizeAny(u8, trimmed, " \t");
            while (tokens.next()) |tok| {
                const lit = try std.fmt.parseInt(Lit, tok, 10);
                if (lit == 0) {
                    try formula.addClause(current_clause.items);
                    current_clause.clearRetainingCapacity();
                } else {
                    try current_clause.append(allocator, lit);
                }
            }
        }

        if (current_clause.items.len > 0) {
            try formula.addClause(current_clause.items);
        }

        return formula;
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
