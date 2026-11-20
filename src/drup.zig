const std = @import("std");
pub const Lit = @import("dimacs.zig").Lit;

/// Accumulates a textual DRUP proof: one lemma per line terminated by `0`,
/// deletions prefixed with `d`, and a final empty clause `0` on refutation.
pub const DrupEmitter = struct {
    allocator: std.mem.Allocator,
    buffer: std.ArrayList(u8) = .empty,
    /// When false every emit call is a no-op, so solving without a proof
    /// request does not pay for proof logging.
    enabled: bool = true,
    lemmas: u64 = 0,
    deletions: u64 = 0,

    pub fn init(allocator: std.mem.Allocator) DrupEmitter {
        return .{
            .allocator = allocator,
            .buffer = .empty,
        };
    }

    pub fn deinit(self: *DrupEmitter) void {
        self.buffer.deinit(self.allocator);
    }

    fn appendLits(self: *DrupEmitter, lits: []const Lit) !void {
        for (lits) |lit| {
            var buf: [16]u8 = undefined;
            const str = std.fmt.bufPrint(&buf, "{d} ", .{lit}) catch unreachable;
            try self.buffer.appendSlice(self.allocator, str);
        }
        try self.buffer.appendSlice(self.allocator, "0\n");
    }

    pub fn emitLearnedClause(self: *DrupEmitter, lits: []const Lit) !void {
        if (!self.enabled) return;
        self.lemmas += 1;
        try self.appendLits(lits);
    }

    pub fn emitDeletion(self: *DrupEmitter, lits: []const Lit) !void {
        if (!self.enabled) return;
        self.deletions += 1;
        try self.buffer.appendSlice(self.allocator, "d ");
        try self.appendLits(lits);
    }

    pub fn emitEmptyClause(self: *DrupEmitter) !void {
        if (!self.enabled) return;
        self.lemmas += 1;
        try self.buffer.appendSlice(self.allocator, "0\n");
    }

    pub fn getProofText(self: *const DrupEmitter) []const u8 {
        return self.buffer.items;
    }
};

test "DRUP Emitter format" {
    var emitter = DrupEmitter.init(std.testing.allocator);
    defer emitter.deinit();

    try emitter.emitLearnedClause(&[_]Lit{ 1, -2, 3 });
    try emitter.emitLearnedClause(&[_]Lit{ -1, 4 });
    try emitter.emitDeletion(&[_]Lit{ 1, -2, 3 });
    try emitter.emitEmptyClause();

    const expected =
        \\1 -2 3 0
        \\-1 4 0
        \\d 1 -2 3 0
        \\0
        \\
    ;
    try std.testing.expectEqualStrings(expected, emitter.getProofText());
    try std.testing.expectEqual(@as(u64, 3), emitter.lemmas);
    try std.testing.expectEqual(@as(u64, 1), emitter.deletions);
}

test "DRUP Emitter disabled is a no-op" {
    var emitter = DrupEmitter.init(std.testing.allocator);
    defer emitter.deinit();
    emitter.enabled = false;
    try emitter.emitLearnedClause(&[_]Lit{ 1, 2 });
    try emitter.emitEmptyClause();
    try std.testing.expectEqual(@as(usize, 0), emitter.getProofText().len);
}
