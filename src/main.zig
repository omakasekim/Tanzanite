const std = @import("std");
const builtin = @import("builtin");
pub const dimacs = @import("dimacs.zig");
pub const drup = @import("drup.zig");
pub const solver = @import("solver.zig");
pub const checker = @import("checker.zig");
pub const gen = @import("gen.zig");
pub const auth_contract = @import("auth_contract.zig");

pub const version = "0.4.1";

/// Exit codes follow the SAT competition convention for verdicts.
const exit_sat: u8 = 10;
const exit_unsat: u8 = 20;
const exit_unknown: u8 = 0;
const exit_rejected: u8 = 1;
const exit_usage: u8 = 2;

const max_input_bytes = 1 << 30;

const Cli = struct {
    io: std.Io,
    gpa: std.mem.Allocator,
    out: *std.Io.Writer,
    err: *std.Io.Writer,
};

pub fn main(init: std.process.Init) u8 {
    const io = init.io;

    var out_buf: [64 * 1024]u8 = undefined;
    var out_file = std.Io.File.stdout().writerStreaming(io, &out_buf);
    var err_buf: [4096]u8 = undefined;
    var err_file = std.Io.File.stderr().writerStreaming(io, &err_buf);
    const cli = Cli{ .io = io, .gpa = init.gpa, .out = &out_file.interface, .err = &err_file.interface };
    defer cli.err.flush() catch {};

    // Every failure ends with the code for errors: 1 would read as a rejected
    // proof, and a verdict nobody could read is not a verdict.
    const code = run(cli, init) catch |e| {
        cli.err.print("error: {s}\n", .{switch (e) {
            error.OutOfMemory => "out of memory",
            error.WriteFailed => "cannot write the output",
            else => @errorName(e),
        }}) catch {};
        return exit_usage;
    };
    cli.out.flush() catch {
        cli.err.writeAll("error: cannot write the output\n") catch {};
        return exit_usage;
    };
    return code;
}

fn run(cli: Cli, init: std.process.Init) !u8 {
    const gpa = cli.gpa;
    var args_list: std.ArrayList([]const u8) = .empty;
    defer args_list.deinit(gpa);
    var it = init.minimal.args.iterate();
    _ = it.next(); // program name
    while (it.next()) |a| try args_list.append(gpa, a);
    const args = args_list.items;

    if (args.len == 0) {
        try printUsage(cli.err);
        return exit_usage;
    }
    const first = args[0];
    if (eql(first, "--help") or eql(first, "-h") or eql(first, "help")) {
        try printUsage(cli.out);
        return 0;
    }
    if (eql(first, "--version") or eql(first, "-v") or eql(first, "version")) {
        try cli.out.print("Tanzanite v{s} (CDCL SAT Solver with Proof Certificate Emitter)\n", .{version});
        return 0;
    }
    if (eql(first, "solve")) return cmdSolve(cli, args[1..]);
    if (eql(first, "check")) return cmdCheck(cli, args[1..]);
    if (eql(first, "gen")) return cmdGen(cli, args[1..]);
    if (eql(first, "auth-check")) return cmdAuthCheck(cli, args[1..]);
    // Backward compatible form: `tanzanite <file.cnf> [options]`.
    return cmdSolve(cli, args);
}

fn eql(a: []const u8, b: []const u8) bool {
    return std.mem.eql(u8, a, b);
}

fn printUsage(w: *std.Io.Writer) !void {
    try w.writeAll(
        \\Tanzanite: CDCL SAT Solver with Proof Certificate Emitter
        \\
        \\Usage:
        \\  tanzanite [solve] <file.cnf|-> [options]   Solve a DIMACS CNF formula
        \\  tanzanite check <file.cnf|-> <proof.drup>  Verify a DRUP refutation
        \\  tanzanite gen php <holes>                  Pigeonhole PHP(holes+1, holes)
        \\  tanzanite gen random <vars> <clauses> [--k K] [--seed S]
        \\  tanzanite gen parity <n> [--unsat]         XOR chain (UNSAT with --unsat)
        \\  tanzanite auth-check <spec|-> [--steps N] [--json]
        \\                                             Verify ALLOW requires explicit proof
        \\
        \\Solve options:
        \\  --drup <file.drup>      Write the DRUP proof certificate on UNSAT
        \\  --verify                Check the UNSAT proof in-process before exiting
        \\  --max-conflicts <N>     Stop with s UNKNOWN after N conflicts
        \\  --strict                Reject DIMACS deviations instead of warning
        \\  --json                  Emit a single JSON object instead of text
        \\
        \\Check options: --strict, --json
        \\
        \\General:
        \\  --version, -v           Print solver version
        \\  --help, -h              Print this help message
        \\
        \\Exit codes: 10 SAT, 20 UNSAT, 0 UNKNOWN or proof verified,
        \\            1 proof rejected or model check failed, 2 usage or input error.
        \\
    );
}

fn readInput(cli: Cli, path: []const u8) ![]u8 {
    if (eql(path, "-")) {
        var buf: [64 * 1024]u8 = undefined;
        var r = std.Io.File.stdin().readerStreaming(cli.io, &buf);
        return r.interface.allocRemaining(cli.gpa, .limited(max_input_bytes));
    }
    return std.Io.Dir.cwd().readFileAlloc(cli.io, path, cli.gpa, .limited(max_input_bytes));
}

fn loadFormula(cli: Cli, path: []const u8, strict: bool, diag: *dimacs.Diagnostics) ?dimacs.Formula {
    const content = readInput(cli, path) catch |e| {
        cli.err.print("error: cannot read '{s}': {t}\n", .{ path, e }) catch {};
        return null;
    };
    defer cli.gpa.free(content);
    return dimacs.Formula.parseDimacsOptions(cli.gpa, content, .{ .strict = strict }, diag) catch |e| {
        cli.err.print("error: DIMACS parse error in '{s}' at line {d}: {t}\n", .{ path, diag.line, e }) catch {};
        return null;
    };
}

fn warnings(diag: dimacs.Diagnostics, buf: *[4][]const u8) [][]const u8 {
    var n: usize = 0;
    if (diag.missing_header) {
        buf[n] = "missing p cnf header";
        n += 1;
    }
    if (diag.undeclared_variables) {
        buf[n] = "literal exceeds declared variable count";
        n += 1;
    }
    if (diag.clause_count_mismatch) {
        buf[n] = "clause count differs from header";
        n += 1;
    }
    if (diag.unterminated_clause) {
        buf[n] = "last clause not terminated by 0";
        n += 1;
    }
    return buf[0..n];
}

fn writeJsonString(w: *std.Io.Writer, s: []const u8) !void {
    const is_text = std.unicode.utf8ValidateSlice(s);
    try w.writeByte('"');
    for (s) |c| {
        switch (c) {
            '"' => try w.writeAll("\\\""),
            '\\' => try w.writeAll("\\\\"),
            '\n' => try w.writeAll("\\n"),
            '\r' => try w.writeAll("\\r"),
            '\t' => try w.writeAll("\\t"),
            0...8, 11, 12, 14...0x1f, 0x7f => try w.print("\\u{x:0>4}", .{c}),
            else => if (c < 0x80 or is_text) try w.writeByte(c) else try w.print("\\u{x:0>4}", .{c}),
        }
    }
    try w.writeByte('"');
}

fn elapsedMs(io: std.Io, start: std.Io.Timestamp) f64 {
    const ns = start.durationTo(std.Io.Timestamp.now(io, .awake)).toNanoseconds();
    return @as(f64, @floatFromInt(ns)) / 1e6;
}

fn parseCount(cli: Cli, flag: []const u8, value: ?[]const u8) ?u64 {
    const v = value orelse {
        cli.err.print("error: {s} requires a value\n", .{flag}) catch {};
        return null;
    };
    return dimacs.parseDecimal(u64, v) catch {
        cli.err.print("error: invalid value for {s}: '{s}'\n", .{ flag, v }) catch {};
        return null;
    };
}

fn sameFile(cli: Cli, a: []const u8, b: []const u8) bool {
    if (eql(a, "-")) return false;
    const cwd = std.Io.Dir.cwd();
    const sa = cwd.statFile(cli.io, a, .{}) catch return false;
    const sb = cwd.statFile(cli.io, b, .{}) catch return false;
    if (sa.inode != sb.inode) return false;
    // Inode numbers are unique within one file system only.
    return sa.size == sb.size and sa.mtime.nanoseconds == sb.mtime.nanoseconds;
}

/// Variables the header declares but no clause uses are not in the solver;
/// any value will do for them.
fn modelLiteral(s: *const solver.Solver, v: usize) i64 {
    const lit: i64 = @intCast(v);
    return if (v < s.model.len and s.model[v] > 0) lit else -lit;
}

fn cmdSolve(cli: Cli, args: []const []const u8) !u8 {
    var input: ?[]const u8 = null;
    var drup_path: ?[]const u8 = null;
    var verify = false;
    var json = false;
    var strict = false;
    var max_conflicts: ?u64 = null;

    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const a = args[i];
        if (eql(a, "--drup")) {
            i += 1;
            if (i >= args.len) {
                try cli.err.writeAll("error: --drup requires a file path\n");
                return exit_usage;
            }
            if (std.mem.startsWith(u8, args[i], "-")) {
                try cli.err.print("error: --drup requires a file path, not '{s}'\n", .{args[i]});
                return exit_usage;
            }
            drup_path = args[i];
        } else if (eql(a, "--verify")) {
            verify = true;
        } else if (eql(a, "--json")) {
            json = true;
        } else if (eql(a, "--strict")) {
            strict = true;
        } else if (eql(a, "--max-conflicts")) {
            i += 1;
            max_conflicts = parseCount(cli, a, if (i < args.len) args[i] else null) orelse return exit_usage;
        } else if (a.len > 1 and a[0] == '-') {
            try cli.err.print("error: unknown option '{s}'\n", .{a});
            return exit_usage;
        } else if (input == null) {
            input = a;
        } else {
            try cli.err.print("error: unexpected argument '{s}'\n", .{a});
            return exit_usage;
        }
    }
    const path = input orelse {
        try printUsage(cli.err);
        return exit_usage;
    };

    if (drup_path) |dp| {
        if (sameFile(cli, path, dp)) {
            try cli.err.print("error: the proof would overwrite the formula '{s}'\n", .{path});
            return exit_usage;
        }
    }

    const start = std.Io.Timestamp.now(cli.io, .awake);
    var diag: dimacs.Diagnostics = .{};
    var formula = loadFormula(cli, path, strict, &diag) orelse return exit_usage;
    defer formula.deinit();
    var warn_buf: [4][]const u8 = undefined;
    const warns = warnings(diag, &warn_buf);
    if (!json) for (warns) |w| try cli.err.print("c warning: {s}\n", .{w});

    var s = try solver.Solver.init(cli.gpa, formula.maxUsedVar());
    defer s.deinit();
    s.drup_emitter.enabled = drup_path != null or verify;
    for (formula.clauses.items) |c| {
        if (!try s.addClause(c.items)) break;
    }
    const outcome = try s.solveLimited(max_conflicts);
    const solve_ms = elapsedMs(cli.io, start);

    var model_ok = true;
    if (outcome == .sat) model_ok = formula.isSatisfiedBy(s.model);

    var proof_written = false;
    var proof_error: ?anyerror = null;
    if (outcome == .unsat) {
        if (drup_path) |dp| {
            std.Io.Dir.cwd().writeFile(cli.io, .{ .sub_path = dp, .data = s.drup_emitter.getProofText() }) catch |e| {
                proof_error = e;
            };
            proof_written = proof_error == null;
        }
    }
    var check: ?checker.CheckResult = null;
    var check_ms: f64 = 0;
    if (outcome == .unsat and verify) {
        const t0 = std.Io.Timestamp.now(cli.io, .awake);
        check = try checker.checkProof(cli.gpa, &formula, s.drup_emitter.getProofText());
        check_ms = elapsedMs(cli.io, t0);
    }

    const w = cli.out;
    const st = s.stats;
    if (json) {
        try w.writeAll("{\"version\":\"" ++ version ++ "\",\"file\":");
        try writeJsonString(w, path);
        try w.print(",\"result\":\"{s}\",\"variables\":{d},\"clauses\":{d}", .{
            switch (outcome) {
                .sat => "SAT",
                .unsat => "UNSAT",
                .unknown => "UNKNOWN",
            },
            formula.num_vars,
            formula.clauses.items.len,
        });
        try w.writeAll(",\"warnings\":[");
        for (warns, 0..) |wn, k| {
            if (k > 0) try w.writeByte(',');
            try writeJsonString(w, wn);
        }
        try w.writeByte(']');
        if (outcome == .sat) {
            try w.print(",\"model_verified\":{},\"model\":[", .{model_ok});
            for (1..formula.num_vars + 1) |v| {
                if (v > 1) try w.writeByte(',');
                const lit = modelLiteral(&s, v);
                try w.print("{d}", .{lit});
            }
            try w.writeByte(']');
        }
        if (outcome == .unsat and (drup_path != null or verify)) {
            try w.print(",\"proof\":{{\"bytes\":{d},\"lemmas\":{d},\"deletions\":{d},\"path\":", .{
                s.drup_emitter.getProofText().len, s.drup_emitter.lemmas, s.drup_emitter.deletions,
            });
            if (proof_written) try writeJsonString(w, drup_path.?) else try w.writeAll("null");
            if (check) |c| {
                try w.print(",\"verified\":{},\"failure\":\"{t}\",\"check_ms\":{d:.3}", .{ c.verified, c.failure, check_ms });
            }
            try w.writeByte('}');
        }
        try w.print(",\"stats\":{{\"decisions\":{d},\"propagations\":{d},\"conflicts\":{d},\"restarts\":{d},\"learned_clauses\":{d},\"learned_units\":{d},\"minimized_literals\":{d},\"deleted_clauses\":{d},\"reductions\":{d}}},\"time_ms\":{d:.3}}}\n", .{
            st.decisions,          st.propagations,    st.conflicts,
            st.restarts,           st.learned_clauses, st.learned_units,
            st.minimized_literals, st.deleted_clauses, st.reductions,
            solve_ms,
        });
    } else {
        try w.print("c Tanzanite v{s}\nc variables {d} clauses {d}\n", .{ version, formula.num_vars, formula.clauses.items.len });
        try w.print("c decisions {d} propagations {d} conflicts {d} restarts {d}\n", .{ st.decisions, st.propagations, st.conflicts, st.restarts });
        try w.print("c learned {d} (units {d}) minimized-literals {d} deleted {d}\n", .{ st.learned_clauses, st.learned_units, st.minimized_literals, st.deleted_clauses });
        try w.print("c time {d:.3} ms\n", .{solve_ms});
        switch (outcome) {
            .sat => {
                try w.writeAll("s SATISFIABLE\nv");
                for (1..formula.num_vars + 1) |v| {
                    const lit = modelLiteral(&s, v);
                    try w.print(" {d}", .{lit});
                }
                try w.writeAll(" 0\n");
            },
            .unsat => {
                try w.writeAll("s UNSATISFIABLE\n");
                if (proof_written) {
                    try w.print("c DRUP proof certificate written to '{s}' ({d} bytes)\n", .{ drup_path.?, s.drup_emitter.getProofText().len });
                }
                if (check) |c| {
                    if (c.verified) {
                        try w.print("c DRUP proof verified ({d} lemmas, {d} deletions, {d:.3} ms)\n", .{ c.lemmas, c.deletions, check_ms });
                    } else {
                        try w.print("c DRUP proof REJECTED: {t} at proof line {d}\n", .{ c.failure, c.failure_line });
                    }
                }
            },
            .unknown => try w.writeAll("s UNKNOWN\n"),
        }
    }

    if (proof_error) |e| {
        try cli.err.print("error: cannot write DRUP certificate to '{s}': {t}\n", .{ drup_path.?, e });
        return exit_usage;
    }
    if (!model_ok) {
        try cli.err.writeAll("error: model does not satisfy the input formula\n");
        return exit_rejected;
    }
    if (check) |c| {
        if (!c.verified) return exit_rejected;
    }
    return switch (outcome) {
        .sat => exit_sat,
        .unsat => exit_unsat,
        .unknown => exit_unknown,
    };
}

fn cmdCheck(cli: Cli, args: []const []const u8) !u8 {
    var paths: [2][]const u8 = undefined;
    var n: usize = 0;
    var json = false;
    var strict = false;
    for (args) |a| {
        if (eql(a, "--json")) {
            json = true;
        } else if (eql(a, "--strict")) {
            strict = true;
        } else if (a.len > 1 and a[0] == '-') {
            try cli.err.print("error: unknown option '{s}'\n", .{a});
            return exit_usage;
        } else if (n < 2) {
            paths[n] = a;
            n += 1;
        } else {
            try cli.err.print("error: unexpected argument '{s}'\n", .{a});
            return exit_usage;
        }
    }
    if (n != 2) {
        try cli.err.writeAll("usage: tanzanite check <file.cnf|-> <proof.drup> [--json] [--strict]\n");
        return exit_usage;
    }
    if (eql(paths[0], "-") and eql(paths[1], "-")) {
        try cli.err.writeAll("error: formula and proof cannot both be read from stdin\n");
        return exit_usage;
    }
    const start = std.Io.Timestamp.now(cli.io, .awake);
    var diag: dimacs.Diagnostics = .{};
    var formula = loadFormula(cli, paths[0], strict, &diag) orelse return exit_usage;
    defer formula.deinit();
    var warn_buf: [4][]const u8 = undefined;
    for (warnings(diag, &warn_buf)) |w| try cli.err.print("c warning: {s}\n", .{w});
    const proof = readInput(cli, paths[1]) catch |e| {
        try cli.err.print("error: cannot read '{s}': {t}\n", .{ paths[1], e });
        return exit_usage;
    };
    defer cli.gpa.free(proof);

    const r = try checker.checkProof(cli.gpa, &formula, proof);
    const ms = elapsedMs(cli.io, start);
    const w = cli.out;
    if (json) {
        try w.writeAll("{\"version\":\"" ++ version ++ "\",\"formula\":");
        try writeJsonString(w, paths[0]);
        try w.writeAll(",\"proof\":");
        try writeJsonString(w, paths[1]);
        try w.print(",\"verified\":{},\"failure\":\"{t}\",\"failure_line\":{d},\"lemmas\":{d},\"deletions\":{d},\"ignored_deletions\":{d},\"missing_deletions\":{d},\"propagations\":{d},\"time_ms\":{d:.3}}}\n", .{
            r.verified,          r.failure,      r.failure_line,
            r.lemmas,            r.deletions,    r.ignored_deletions,
            r.missing_deletions, r.propagations, ms,
        });
    } else {
        try w.print("c lemmas {d} deletions {d} (ignored {d}, missing {d}) propagations {d}\n", .{
            r.lemmas, r.deletions, r.ignored_deletions, r.missing_deletions, r.propagations,
        });
        try w.print("c time {d:.3} ms\n", .{ms});
        if (r.verified) {
            try w.writeAll("s VERIFIED\n");
        } else {
            if (r.failure_line > 0) {
                try w.print("c failure: {t} at proof line {d}\n", .{ r.failure, r.failure_line });
            } else {
                try w.print("c failure: {t}\n", .{r.failure});
            }
            try w.writeAll("s NOT VERIFIED\n");
        }
    }
    return if (r.verified) 0 else exit_rejected;
}

fn cmdGen(cli: Cli, args: []const []const u8) !u8 {
    const usage = "usage: tanzanite gen php <holes> | gen random <vars> <clauses> [--k K] [--seed S] | gen parity <n> [--unsat]\n";
    if (args.len < 2) {
        try cli.err.writeAll(usage);
        return exit_usage;
    }
    var formula: dimacs.Formula = undefined;
    var comment_buf: [160]u8 = undefined;
    var comment: []const u8 = undefined;
    const family = args[0];
    if (eql(family, "php")) {
        if (args.len != 2) {
            try cli.err.writeAll(usage);
            return exit_usage;
        }
        const holes = parseCount(cli, "holes", args[1]) orelse return exit_usage;
        formula = gen.pigeonhole(cli.gpa, std.math.cast(u32, holes) orelse std.math.maxInt(u32)) catch |e| {
            try cli.err.print("error: {t} (holes must be 1..200)\n", .{e});
            return exit_usage;
        };
        comment = try std.fmt.bufPrint(&comment_buf, "pigeonhole PHP({d},{d}), unsatisfiable", .{ holes + 1, holes });
    } else if (eql(family, "random")) {
        if (args.len < 3) {
            try cli.err.writeAll(usage);
            return exit_usage;
        }
        const nv = parseCount(cli, "vars", args[1]) orelse return exit_usage;
        const nc = parseCount(cli, "clauses", args[2]) orelse return exit_usage;
        var k: u64 = 3;
        var seed: u64 = 1;
        var i: usize = 3;
        while (i < args.len) : (i += 1) {
            if (eql(args[i], "--k")) {
                i += 1;
                k = parseCount(cli, "--k", if (i < args.len) args[i] else null) orelse return exit_usage;
            } else if (eql(args[i], "--seed")) {
                i += 1;
                seed = parseCount(cli, "--seed", if (i < args.len) args[i] else null) orelse return exit_usage;
            } else {
                try cli.err.print("error: unexpected argument '{s}'\n", .{args[i]});
                return exit_usage;
            }
        }
        const nv32 = std.math.cast(u32, nv) orelse std.math.maxInt(u32);
        const nc32 = std.math.cast(u32, @min(nc, 50_000_000)) orelse 0;
        const k32 = std.math.cast(u32, k) orelse std.math.maxInt(u32);
        if (nc > 50_000_000) {
            try cli.err.writeAll("error: at most 50000000 clauses\n");
            return exit_usage;
        }
        formula = gen.randomKSat(cli.gpa, nv32, nc32, k32, seed) catch |e| {
            try cli.err.print("error: {t} (need 1 <= k <= min(vars, 64))\n", .{e});
            return exit_usage;
        };
        comment = try std.fmt.bufPrint(&comment_buf, "random {d}-SAT, {d} vars, {d} clauses, seed {d}", .{ k, nv, nc, seed });
    } else if (eql(family, "parity")) {
        const n = parseCount(cli, "n", args[1]) orelse return exit_usage;
        var unsat = false;
        for (args[2..]) |a| {
            if (eql(a, "--unsat")) unsat = true else {
                try cli.err.print("error: unexpected argument '{s}'\n", .{a});
                return exit_usage;
            }
        }
        formula = gen.parity(cli.gpa, std.math.cast(u32, n) orelse 0, unsat) catch |e| {
            try cli.err.print("error: {t} (n must be 2..100000)\n", .{e});
            return exit_usage;
        };
        comment = try std.fmt.bufPrint(&comment_buf, "parity chain over {d} inputs, {s}", .{ n, if (unsat) "unsatisfiable" else "satisfiable" });
    } else {
        try cli.err.writeAll(usage);
        return exit_usage;
    }
    defer formula.deinit();
    try cli.out.print("c {s}\n", .{comment});
    try formula.writeDimacs(cli.out);
    return 0;
}

// ------------------------------------------------------------ C-ABI exports

const c_abi_allocator: std.mem.Allocator = if (builtin.link_libc)
    std.heap.c_allocator
else if (builtin.single_threaded)
    std.heap.page_allocator
else
    std.heap.smp_allocator;

fn handleToSolver(handle: ?*anyopaque) ?*solver.Solver {
    const h = handle orelse return null;
    return @ptrCast(@alignCast(h));
}

/// Create a solver for `num_vars` variables (more are created on demand).
/// Returns null on allocation failure or when `num_vars` exceeds the limit.
pub export fn tanzanite_create(num_vars: u32) ?*anyopaque {
    const allocator = c_abi_allocator;
    const s_ptr = allocator.create(solver.Solver) catch return null;
    s_ptr.* = solver.Solver.init(allocator, num_vars) catch {
        allocator.destroy(s_ptr);
        return null;
    };
    s_ptr.drup_emitter.enabled = false;
    return @ptrCast(s_ptr);
}

pub export fn tanzanite_destroy(handle: ?*anyopaque) void {
    const s = handleToSolver(handle) orelse return;
    const allocator = s.allocator;
    s.deinit();
    allocator.destroy(s);
}

/// Returns 0 on success, 1 when the clause set became trivially UNSAT,
/// -1 for a null handle or null literal array, -2 for an invalid literal
/// (0 or out of range) or allocation failure.
pub export fn tanzanite_add_clause(handle: ?*anyopaque, lits: ?[*]const i32, count: usize) i32 {
    const s = handleToSolver(handle) orelse return -1;
    if (lits == null and count > 0) return -1;
    const slice: []const i32 = if (count == 0) &.{} else lits.?[0..count];
    const ok = s.addClause(slice) catch return -2;
    return if (ok) 0 else 1;
}

/// Returns 1 (SAT), 0 (UNSAT), -1 for a null handle, -2 on allocation failure.
pub export fn tanzanite_solve(handle: ?*anyopaque) i32 {
    const s = handleToSolver(handle) orelse return -1;
    const res = s.solve() catch return -2;
    return switch (res) {
        .sat => 1,
        .unsat => 0,
    };
}

/// Like tanzanite_solve with a conflict budget; returns 2 when the budget is
/// exhausted (UNKNOWN). The search may be resumed by calling again.
pub export fn tanzanite_solve_limited(handle: ?*anyopaque, max_conflicts: u64) i32 {
    const s = handleToSolver(handle) orelse return -1;
    const res = s.solveLimited(max_conflicts) catch return -2;
    return switch (res) {
        .sat => 1,
        .unsat => 0,
        .unknown => 2,
    };
}

/// Model value of variable `v` after a SAT answer: 1 true, -1 false, 0 when
/// no model is available or `v` is out of range.
pub export fn tanzanite_value(handle: ?*anyopaque, v: u32) i32 {
    const s = handleToSolver(handle) orelse return 0;
    return s.modelValue(v);
}

/// Current number of variables (grows when clauses mention new ones).
pub export fn tanzanite_num_vars(handle: ?*anyopaque) u32 {
    const s = handleToSolver(handle) orelse return 0;
    return s.num_vars;
}

/// Enable (non-zero) or disable DRUP proof logging. Logging is off by default
/// for C callers and should be enabled before the first clause is added.
pub export fn tanzanite_set_proof_logging(handle: ?*anyopaque, enabled: i32) void {
    const s = handleToSolver(handle) orelse return;
    s.drup_emitter.enabled = enabled != 0;
}

/// Pointer to the DRUP proof text (not NUL terminated); its length is stored
/// in `out_len`. Valid until the next call that modifies the solver.
pub export fn tanzanite_proof(handle: ?*anyopaque, out_len: ?*usize) ?[*]const u8 {
    const s = handleToSolver(handle) orelse return null;
    const text = s.drup_emitter.getProofText();
    if (out_len) |p| p.* = text.len;
    return text.ptr;
}

pub export fn tanzanite_version() [*:0]const u8 {
    return version;
}

// ------------------------------------------------------------------ tests

test {
    _ = @import("dimacs.zig");
    _ = @import("drup.zig");
    _ = @import("solver.zig");
    _ = @import("checker.zig");
    _ = @import("gen.zig");
}

fn bruteForceSat(f: *const dimacs.Formula) bool {
    const n = f.num_vars;
    var bits: u64 = 0;
    while (bits < (@as(u64, 1) << @intCast(n))) : (bits += 1) {
        var all = true;
        for (f.clauses.items) |c| {
            var sat = false;
            for (c.items) |l| {
                const v: u6 = @intCast(@abs(l) - 1);
                const val = (bits >> v) & 1 == 1;
                if (val == (l > 0)) {
                    sat = true;
                    break;
                }
            }
            if (!sat) {
                all = false;
                break;
            }
        }
        if (all) return true;
    }
    return false;
}

fn solveWithProof(f: *const dimacs.Formula, restart_base: u64) !struct { outcome: solver.Outcome, verified: bool, model_ok: bool } {
    var s = try solver.Solver.init(std.testing.allocator, f.num_vars);
    defer s.deinit();
    s.restart_base = restart_base;
    for (f.clauses.items) |c| {
        if (!try s.addClause(c.items)) break;
    }
    const outcome = try s.solveLimited(null);
    var verified = false;
    var model_ok = false;
    switch (outcome) {
        .sat => model_ok = f.isSatisfiedBy(s.model),
        .unsat => {
            const r = try checker.checkProof(std.testing.allocator, f, s.drup_emitter.getProofText());
            verified = r.verified;
        },
        .unknown => {},
    }
    return .{ .outcome = outcome, .verified = verified, .model_ok = model_ok };
}

test "differential: CDCL agrees with brute force; every model and proof checks" {
    var prng = std.Random.DefaultPrng.init(0x5a7);
    const rand = prng.random();
    var sat_count: usize = 0;
    var unsat_count: usize = 0;
    var iter: usize = 0;
    while (iter < 600) : (iter += 1) {
        const nv = rand.intRangeAtMost(u32, 1, 12);
        const k = rand.intRangeAtMost(u32, 1, @min(nv, 4));
        const ratio = 2.0 + rand.float(f64) * 4.0;
        const nc: u32 = @intFromFloat(@as(f64, @floatFromInt(nv)) * ratio);
        var f = try gen.randomKSat(std.testing.allocator, nv, nc, k, rand.int(u64));
        defer f.deinit();
        // Sprinkle duplicate literals and tautologies to exercise normalization.
        if (iter % 7 == 0 and f.clauses.items.len > 0) {
            const c = &f.clauses.items[0];
            try c.append(std.testing.allocator, c.items[0]);
            try f.addClause(&.{ 1, -1 });
        }
        const expected = bruteForceSat(&f);
        // A small restart base forces many restarts and clause reductions paths.
        const r = try solveWithProof(&f, if (iter % 2 == 0) 100 else 2);
        if (expected) {
            sat_count += 1;
            try std.testing.expectEqual(solver.Outcome.sat, r.outcome);
            try std.testing.expect(r.model_ok);
        } else {
            unsat_count += 1;
            try std.testing.expectEqual(solver.Outcome.unsat, r.outcome);
            try std.testing.expect(r.verified);
        }
    }
    try std.testing.expect(sat_count > 50 and unsat_count > 50);
}

test "pigeonhole and parity refutations produce verified proofs" {
    for ([_]u32{ 2, 3, 4, 5, 6 }) |holes| {
        var f = try gen.pigeonhole(std.testing.allocator, holes);
        defer f.deinit();
        const r = try solveWithProof(&f, 100);
        try std.testing.expectEqual(solver.Outcome.unsat, r.outcome);
        try std.testing.expect(r.verified);
    }
    var p = try gen.parity(std.testing.allocator, 40, true);
    defer p.deinit();
    const r = try solveWithProof(&p, 100);
    try std.testing.expectEqual(solver.Outcome.unsat, r.outcome);
    try std.testing.expect(r.verified);
    var q = try gen.parity(std.testing.allocator, 40, false);
    defer q.deinit();
    const r2 = try solveWithProof(&q, 100);
    try std.testing.expectEqual(solver.Outcome.sat, r2.outcome);
    try std.testing.expect(r2.model_ok);
}

test "learned-clause deletion is exercised and logged as DRUP deletions" {
    var f = try gen.pigeonhole(std.testing.allocator, 7);
    defer f.deinit();
    var s = try solver.Solver.init(std.testing.allocator, f.num_vars);
    defer s.deinit();
    for (f.clauses.items) |c| _ = try s.addClause(c.items);
    s.max_learnts = 50; // force frequent reductions
    try std.testing.expectEqual(solver.SolverResult.unsat, try s.solve());
    try std.testing.expect(s.stats.reductions > 0);
    // Reductions compacted the clause arena and rewrote every reference.
    try std.testing.expect(s.gc_runs > 0);
    try s.checkInvariants();
    try std.testing.expect(s.drup_emitter.deletions > 0);
    const r = try checker.checkProof(std.testing.allocator, &f, s.drup_emitter.getProofText());
    try std.testing.expect(r.verified);
}

test "corrupted solver proofs are rejected" {
    var f = try gen.pigeonhole(std.testing.allocator, 4);
    defer f.deinit();
    var s = try solver.Solver.init(std.testing.allocator, f.num_vars);
    defer s.deinit();
    for (f.clauses.items) |c| _ = try s.addClause(c.items);
    try std.testing.expectEqual(solver.SolverResult.unsat, try s.solve());
    const proof = s.drup_emitter.getProofText();

    // Keeping only the first lemma leaves the refutation incomplete.
    const first_line = std.mem.indexOfScalar(u8, proof, '\n').?;
    const truncated = try checker.checkProof(std.testing.allocator, &f, proof[0 .. first_line + 1]);
    try std.testing.expectEqual(checker.Failure.no_empty_clause, truncated.failure);

    // A lemma that is not implied is rejected.
    var bogus: std.ArrayList(u8) = .empty;
    defer bogus.deinit(std.testing.allocator);
    try bogus.appendSlice(std.testing.allocator, "1 0\n");
    try bogus.appendSlice(std.testing.allocator, proof);
    const rejected = try checker.checkProof(std.testing.allocator, &f, bogus.items);
    try std.testing.expectEqual(checker.Failure.lemma_not_rup, rejected.failure);
    try std.testing.expectEqual(@as(usize, 1), rejected.failure_line);
}

test "budgeted solve returns unknown and can resume" {
    var f = try gen.pigeonhole(std.testing.allocator, 7);
    defer f.deinit();
    var s = try solver.Solver.init(std.testing.allocator, f.num_vars);
    defer s.deinit();
    for (f.clauses.items) |c| _ = try s.addClause(c.items);
    try std.testing.expectEqual(solver.Outcome.unknown, try s.solveLimited(10));
    try std.testing.expectEqual(@as(u64, 10), s.stats.conflicts);
    try s.checkInvariants();
    try std.testing.expectEqual(solver.Outcome.unsat, try s.solveLimited(null));
}

test "C-ABI round trip" {
    const h = tanzanite_create(3) orelse return error.TestUnexpectedResult;
    defer tanzanite_destroy(h);
    tanzanite_set_proof_logging(h, 1);
    try std.testing.expectEqual(@as(i32, 0), tanzanite_add_clause(h, &[_]i32{ 1, 2 }, 2));
    try std.testing.expectEqual(@as(i32, 0), tanzanite_add_clause(h, &[_]i32{ -1, 3 }, 2));
    try std.testing.expectEqual(@as(i32, 0), tanzanite_add_clause(h, &[_]i32{ -2, -3 }, 2));
    try std.testing.expectEqual(@as(i32, -2), tanzanite_add_clause(h, &[_]i32{ 1, 0 }, 2));
    try std.testing.expectEqual(@as(i32, -1), tanzanite_add_clause(h, null, 1));
    try std.testing.expectEqual(@as(i32, 1), tanzanite_solve(h));
    const v1 = tanzanite_value(h, 1);
    const v2 = tanzanite_value(h, 2);
    const v3 = tanzanite_value(h, 3);
    try std.testing.expect(v1 == 1 or v2 == 1);
    try std.testing.expect(v1 == -1 or v3 == 1);
    try std.testing.expect(v2 == -1 or v3 == -1);
    try std.testing.expectEqual(@as(i32, 0), tanzanite_value(h, 99));
    // Variable 5 is created on demand.
    try std.testing.expectEqual(@as(i32, 0), tanzanite_add_clause(h, &[_]i32{5}, 1));
    try std.testing.expectEqual(@as(u32, 5), tanzanite_num_vars(h));
    try std.testing.expectEqual(@as(i32, 1), tanzanite_add_clause(h, &[_]i32{-5}, 1));
    try std.testing.expectEqual(@as(i32, 0), tanzanite_solve(h));
    var len: usize = 0;
    const p = tanzanite_proof(h, &len) orelse return error.TestUnexpectedResult;
    try std.testing.expect(std.mem.endsWith(u8, p[0..len], "0\n"));
    try std.testing.expectEqual(@as(i32, -1), tanzanite_solve(null));
    try std.testing.expectEqualStrings(version, std.mem.span(tanzanite_version()));
}

/// Reads the lines of an auth-check spec and reports errors with their line.
const SpecReader = struct {
    cli: Cli,
    lines: std.mem.SplitIterator(u8, .scalar),
    tokens: std.mem.TokenIterator(u8, .any) = undefined,
    line: usize = 0,

    /// First word of the next line that is neither empty nor a comment.
    fn next(self: *SpecReader) ?[]const u8 {
        while (self.lines.next()) |raw_line| {
            self.line += 1;
            self.tokens = std.mem.tokenizeAny(u8, raw_line, " \t\r");
            const word = self.tokens.next() orelse continue;
            if (word[0] != '#') return word;
        }
        return null;
    }

    fn number(self: *SpecReader) !?u32 {
        const word = self.tokens.next() orelse {
            _ = try self.fail("a state number is missing", .{});
            return null;
        };
        return dimacs.parseDecimal(u32, word) catch {
            _ = try self.fail("invalid number '{s}'", .{word});
            return null;
        };
    }

    fn fail(self: *SpecReader, comptime fmt: []const u8, args: anytype) !u8 {
        try self.cli.err.print("auth-check: line {d}: " ++ fmt ++ "\n", .{self.line} ++ args);
        return exit_usage;
    }
};

fn cmdAuthCheck(cli: Cli, args: []const []const u8) !u8 {
    var path: ?[]const u8 = null;
    var max_steps: u32 = 8;
    var json_mode = false;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const a = args[i];
        if (eql(a, "--json")) {
            json_mode = true;
        } else if (eql(a, "--steps")) {
            i += 1;
            if (i >= args.len) {
                try cli.err.writeAll("auth-check: --steps requires an integer\n");
                return exit_usage;
            }
            max_steps = dimacs.parseDecimal(u32, args[i]) catch {
                try cli.err.writeAll("auth-check: invalid --steps value\n");
                return exit_usage;
            };
        } else if (a.len > 1 and a[0] == '-') {
            try cli.err.print("auth-check: unknown option '{s}'\n", .{a});
            return exit_usage;
        } else if (path == null) {
            path = a;
        } else {
            try cli.err.print("auth-check: unexpected argument '{s}'\n", .{a});
            return exit_usage;
        }
    }
    const spec_path = path orelse {
        try cli.err.writeAll("usage: tanzanite auth-check <spec|-> [--steps N] [--json]\n");
        return exit_usage;
    };

    const raw = readInput(cli, spec_path) catch |err| {
        try cli.err.print("auth-check: cannot read '{s}': {s}\n", .{ spec_path, @errorName(err) });
        return exit_usage;
    };
    defer cli.gpa.free(raw);

    var num_states: u32 = 0;
    var init_state: u32 = 0;
    var allow: std.ArrayList(u32) = .empty;
    defer allow.deinit(cli.gpa);
    var transitions: std.ArrayList(auth_contract.Transition) = .empty;
    defer transitions.deinit(cli.gpa);

    var spec = SpecReader{ .cli = cli, .lines = std.mem.splitScalar(u8, raw, '\n') };
    var has_init = false;
    while (spec.next()) |kw| {
        if (eql(kw, "states")) {
            if (num_states != 0) return spec.fail("'states' is given twice", .{});
            num_states = try spec.number() orelse return exit_usage;
            if (num_states == 0) return spec.fail("a machine needs at least one state", .{});
        } else if (eql(kw, "init")) {
            if (has_init) return spec.fail("'init' is given twice", .{});
            has_init = true;
            init_state = try spec.number() orelse return exit_usage;
        } else if (eql(kw, "allow")) {
            try allow.append(cli.gpa, try spec.number() orelse return exit_usage);
            while (spec.tokens.peek() != null) {
                try allow.append(cli.gpa, try spec.number() orelse return exit_usage);
            }
        } else if (eql(kw, "edge")) {
            const from = try spec.number() orelse return exit_usage;
            const to = try spec.number() orelse return exit_usage;
            var proof = false;
            if (spec.tokens.next()) |flag| {
                if (!eql(flag, "proof")) return spec.fail("unknown edge flag '{s}' (only 'proof' is allowed)", .{flag});
                proof = true;
            }
            try transitions.append(cli.gpa, .{ .from = from, .to = to, .establishes_proof = proof });
        } else {
            return spec.fail("unknown directive '{s}'", .{kw});
        }
        if (spec.tokens.next()) |extra| return spec.fail("unexpected '{s}'", .{extra});
    }

    if (num_states == 0) {
        try cli.err.writeAll("auth-check: spec must define 'states <N>'\n");
        return exit_usage;
    }
    // Without a goal every machine would "hold".
    if (allow.items.len == 0) {
        try cli.err.writeAll("auth-check: spec must name at least one 'allow' state\n");
        return exit_usage;
    }

    var report = auth_contract.verifyAuthContract(cli.gpa, .{
        .num_states = num_states,
        .initial_state = init_state,
        .allow_states = allow.items,
        .transitions = transitions.items,
    }, max_steps) catch |err| switch (err) {
        error.StateOutOfRange => {
            try cli.err.print("auth-check: a state number is outside 0..{d}\n", .{num_states - 1});
            return exit_usage;
        },
        error.MachineTooLarge => {
            try cli.err.writeAll("auth-check: the state machine is too large for this check\n");
            return exit_usage;
        },
        else => return err,
    };
    defer report.deinit(cli.gpa);

    if (json_mode) {
        try cli.out.print("{{\"holds\":{},\"max_steps\":{d},\"counterexample\":[", .{ report.holds, max_steps });
        for (report.counterexample, 0..) |st, idx| {
            if (idx > 0) try cli.out.writeByte(',');
            try cli.out.print("{d}", .{st});
        }
        try cli.out.writeAll("]}\n");
    } else if (report.holds) {
        try cli.out.print("HOLDS (no unverified path to ALLOW within {d} steps)\n", .{max_steps});
    } else {
        try cli.out.writeAll("BYPASS trace: ");
        for (report.counterexample, 0..) |st, idx| {
            if (idx > 0) try cli.out.writeAll(" -> ");
            try cli.out.print("{d}", .{st});
        }
        try cli.out.writeByte('\n');
    }
    return if (report.holds) 0 else exit_sat;
}

test "clause arena stays consistent across reductions, compactions and resumes" {
    var prng = std.Random.DefaultPrng.init(0xa7e4a);
    const rand = prng.random();
    var compactions: u64 = 0;
    for (0..6) |_| {
        var f = try gen.randomKSat(std.testing.allocator, 100, 426, 3, rand.int(u64));
        defer f.deinit();
        var s = try solver.Solver.init(std.testing.allocator, f.num_vars);
        defer s.deinit();
        for (f.clauses.items) |c| _ = try s.addClause(c.items);
        s.max_learnts = 30;
        s.restart_base = 4;
        var outcome: solver.Outcome = .unknown;
        while (outcome == .unknown) {
            outcome = try s.solveLimited(25);
            try s.checkInvariants();
        }
        compactions += s.gc_runs;
        switch (outcome) {
            .sat => try std.testing.expect(f.isSatisfiedBy(s.model)),
            .unsat => {
                const r = try checker.checkProof(std.testing.allocator, &f, s.drup_emitter.getProofText());
                try std.testing.expect(r.verified);
            },
            .unknown => unreachable,
        }
    }
    try std.testing.expect(compactions > 0);
}

test "running out of memory anywhere leaves a solver that still answers correctly" {
    const gpa = std.testing.allocator;
    var prng = std.Random.DefaultPrng.init(0x00f);
    const rand = prng.random();
    var failures: usize = 0;
    var unsat: usize = 0;
    for (0..60) |_| {
        var f = try gen.randomKSat(gpa, 12, 56, 3, rand.int(u64));
        defer f.deinit();
        const expected = bruteForceSat(&f);
        if (!expected) unsat += 1;

        // Fail an allocation, repeat the call that reported it, and go on
        // until the next failure.
        var failing = std.testing.FailingAllocator.init(gpa, .{ .fail_index = rand.uintLessThan(usize, 60) });
        const never = std.math.maxInt(usize);
        var s = while (true) {
            break solver.Solver.init(failing.allocator(), 0) catch {
                failing.fail_index = never;
                continue;
            };
        } else unreachable;
        defer s.deinit();
        s.restart_base = 3;
        s.max_learnts = 5;
        for (f.clauses.items) |c| {
            const ok = s.addClause(c.items) catch retry: {
                failures += 1;
                failing.fail_index = never;
                const again = try s.addClause(c.items);
                failing.fail_index = failing.alloc_index + rand.uintLessThan(usize, 30);
                break :retry again;
            };
            if (!ok) break;
        }
        const outcome = while (true) {
            failing.fail_index = failing.alloc_index + rand.uintLessThan(usize, 12);
            break s.solveLimited(null) catch {
                failures += 1;
                failing.fail_index = never;
                try s.checkInvariants();
                // Some progress without failures, so that the loop ends.
                const o = try s.solveLimited(1);
                if (o != .unknown) break o;
                continue;
            };
        } else unreachable;
        failing.fail_index = never;
        try s.checkInvariants();
        try std.testing.expectEqual(expected, outcome == .sat);
        if (expected) {
            try std.testing.expect(f.isSatisfiedBy(s.model));
        } else {
            const r = try checker.checkProof(gpa, &f, s.drup_emitter.getProofText());
            try std.testing.expect(r.verified);
        }
    }
    try std.testing.expect(failures > 100 and unsat > 10 and unsat < 50);
}

test "a repeated solve after running out of memory still ends the proof with the empty clause" {
    const gpa = std.testing.allocator;
    var unsat_after_failure: usize = 0;
    for (0..40) |fail_index| {
        // With different sizes to start from, the log has to grow at different
        // lines, the last one among them.
        for (1..20) |padding| {
            var failing = std.testing.FailingAllocator.init(gpa, .{});
            var s = try solver.Solver.init(failing.allocator(), 2);
            defer s.deinit();
            for ([_][2]i32{ .{ 1, 2 }, .{ 1, -2 }, .{ -1, 2 }, .{ -1, -2 } }) |c| _ = try s.addClause(&c);
            s.drup_emitter.buffer.shrinkAndFree(failing.allocator(), 0);
            try s.drup_emitter.buffer.ensureTotalCapacityPrecise(failing.allocator(), padding);
            failing.fail_index = failing.alloc_index + fail_index;
            failing.resize_fail_index = failing.resize_index;
            const first = s.solveLimited(null) catch null;
            failing.fail_index = std.math.maxInt(usize);
            failing.resize_fail_index = std.math.maxInt(usize);
            try std.testing.expectEqual(solver.Outcome.unsat, try s.solveLimited(null));
            if (first == null) unsat_after_failure += 1;
            const proof = s.drup_emitter.getProofText();
            try std.testing.expect(std.mem.endsWith(u8, proof, "\n0\n"));
            try std.testing.expectEqual(1, std.mem.count(u8, proof, "\n0\n"));
        }
    }
    try std.testing.expect(unsat_after_failure > 0);
}
