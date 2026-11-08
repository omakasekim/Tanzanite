const std = @import("std");
pub const Lit = @import("dimacs.zig").Lit;

pub const DrupEmitter = struct {
    allocator: std.mem.Allocator,
    buffer: std.ArrayList(u8) = .empty,

    pub fn init(allocator: std.mem.Allocator) DrupEmitter {
        return .{
            .allocator = allocator,
            .buffer = .empty,
        };
    }

    pub fn deinit(self: *DrupEmitter) void {
        self.buffer.deinit(self.allocator);
    }

    pub fn emitLearnedClause(self: *DrupEmitter, lits: []const Lit) !void {
        for (lits) |lit| {
            var buf: [32]u8 = undefined;
            const str = std.fmt.bufPrint(&buf, "{d} ", .{lit}) catch unreachable;
            try self.buffer.appendSlice(self.allocator, str);
        }
        try self.buffer.appendSlice(self.allocator, "0\n");
    }

    pub fn emitEmptyClause(self: *DrupEmitter) !void {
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
    try emitter.emitEmptyClause();

    const expected =
        \\1 -2 3 0
        \\-1 4 0
        \\0
        \\
    ;
    try std.testing.expectEqualStrings(expected, emitter.getProofText());
}
