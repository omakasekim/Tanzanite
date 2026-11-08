const std = @import("std");
pub const dimacs = @import("dimacs.zig");
pub const drup = @import("drup.zig");
pub const solver = @import("solver.zig");

pub fn main(init: std.process.Init) !void {
    const allocator = init.arena.allocator();

    var args = init.minimal.args.iterate();
    _ = args.next(); // skip prog name

    var input_path: ?[]const u8 = null;
    var drup_path: ?[]const u8 = null;

    while (args.next()) |arg| {
        if (std.mem.eql(u8, arg, "--help") or std.mem.eql(u8, arg, "-h")) {
            printUsage();
            return;
        } else if (std.mem.eql(u8, arg, "--version") or std.mem.eql(u8, arg, "-v")) {
            std.debug.print("Tanzanite v0.1.0 (CDCL SAT Solver with Proof Certificate Emitter)\n", .{});
            return;
        } else if (std.mem.eql(u8, arg, "--drup")) {
            drup_path = args.next();
        } else if (input_path == null) {
            input_path = arg;
        }
    }

    if (input_path == null) {
        printUsage();
        return;
    }

    const cwd = std.Io.Dir.cwd();
    const content = cwd.readFileAlloc(init.io, input_path.?, allocator, @enumFromInt(64 * 1024 * 1024)) catch |err| {
        std.debug.print("Error reading file '{s}': {t}\n", .{ input_path.?, err });
        return;
    };

    var formula = dimacs.Formula.parseDimacs(allocator, content) catch |err| {
        std.debug.print("DIMACS parse error: {t}\n", .{err});
        return;
    };
    defer formula.deinit();

    var s = solver.Solver.init(allocator, formula.num_vars) catch |err| {
        std.debug.print("Solver init error: {t}\n", .{err});
        return;
    };
    defer s.deinit();

    for (formula.clauses.items) |c| {
        _ = s.addClause(c.items) catch |err| {
            std.debug.print("Error adding clause: {t}\n", .{err});
            return;
        };
    }

    const result = s.solve() catch |err| {
        std.debug.print("Solve error: {t}\n", .{err});
        return;
    };

    switch (result) {
        .sat => {
            std.debug.print("s SATISFIABLE\nv ", .{});
            for (1..s.num_vars + 1) |v| {
                const lit_val = s.assigns[v];
                const signed_lit: i32 = if (lit_val >= 0) @as(i32, @intCast(v)) else -@as(i32, @intCast(v));
                std.debug.print("{d} ", .{signed_lit});
            }
            std.debug.print("0\n", .{});
        },
        .unsat => {
            std.debug.print("s UNSATISFIABLE\n", .{});
            if (drup_path) |dp| {
                const proof = s.drup_emitter.getProofText();
                cwd.writeFile(init.io, .{ .sub_path = dp, .data = proof }) catch |err| {
                    std.debug.print("Error writing DRUP certificate to '{s}': {t}\n", .{ dp, err });
                    return;
                };
                std.debug.print("c DRUP proof certificate written to '{s}' ({d} bytes)\n", .{ dp, proof.len });
            }
        },
    }
}

fn printUsage() void {
    std.debug.print(
        \\Tanzanite: CDCL SAT Solver with Proof Certificate Emitter
        \\Usage: tanzanite <file.cnf> [options]
        \\
        \\Options:
        \\  --drup <file.drup>  Emit DRUP/DRAT UNSAT proof certificate to file
        \\  --version, -v       Print solver version
        \\  --help, -h          Print this help message
        \\
    , .{});
}

// C-ABI Export Symbols
pub export fn tanzanite_create(num_vars: u32) ?*anyopaque {
    const allocator = std.heap.c_allocator;
    const s_ptr = allocator.create(solver.Solver) catch return null;
    s_ptr.* = solver.Solver.init(allocator, num_vars) catch {
        allocator.destroy(s_ptr);
        return null;
    };
    return @ptrCast(s_ptr);
}

pub export fn tanzanite_destroy(handle: ?*anyopaque) void {
    if (handle == null) return;
    const s: *solver.Solver = @ptrCast(@alignCast(handle.?));
    const allocator = s.allocator;
    s.deinit();
    allocator.destroy(s);
}

pub export fn tanzanite_add_clause(handle: ?*anyopaque, lits: [*]const i32, count: usize) i32 {
    if (handle == null) return -1;
    const s: *solver.Solver = @ptrCast(@alignCast(handle.?));
    const slice = lits[0..count];
    const ok = s.addClause(slice) catch return -2;
    return if (ok) 0 else 1;
}

pub export fn tanzanite_solve(handle: ?*anyopaque) i32 {
    if (handle == null) return -1;
    const s: *solver.Solver = @ptrCast(@alignCast(handle.?));
    const res = s.solve() catch return -2;
    return switch (res) {
        .sat => 1,
        .unsat => 0,
    };
}

test {
    _ = @import("dimacs.zig");
    _ = @import("drup.zig");
    _ = @import("solver.zig");
}
