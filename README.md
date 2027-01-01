# Tanzanite

CDCL SAT Solver with Proof Certificate Emitter

A Conflict-Driven Clause Learning (CDCL) Boolean satisfiability solver with Two-Watched-Literals propagation, first-UIP learning, VSIDS branching, Luby restarts and DRUP proof certificates, plus a built-in DRUP proof checker, written in Zig.

## Architecture

- Conflict-Driven Clause Learning (CDCL): first-UIP (First Unique Implication Point) conflict analysis over the implication graph derives an asserting clause, followed by recursive clause minimization and non-chronological backjumping to the second-highest decision level in the learned clause.
- Two-Watched-Literals (2WL): boolean constraint propagation watches two literals per clause and keeps a blocker literal in each watcher, so satisfied clauses are skipped without touching clause memory. Backtracking never touches the watch lists.
- Clause arena: all clauses live back to back in one array of 32-bit words (header, LBD, activity, literals), and a clause reference is an offset into it, so propagation reads a clause's literals with one load and no pointer chase. Deleted learned clauses are compacted away once they make up half of the arena, and watchers and reasons are rewritten to the new offsets.
- VSIDS branching: variable activities live in a binary max-heap with multiplicative decay and rescaling; the saved phase of each variable is reused on the next decision (phase saving).
- Luby restarts with a base interval of 100 conflicts.
- Learned clause management: each learned clause stores its LBD (number of distinct decision levels). When the learned database outgrows its limit, roughly half of the learned clauses are deleted, worst LBD and lowest activity first; binary clauses, glue clauses (LBD <= 2) and clauses that are currently reasons are kept.
- DRUP proof certificates: every learned clause is logged, every deleted clause is logged as a `d` line, and a refutation ends with the empty clause `0`.
- DRUP proof checker: a forward RUP checker verifies proofs produced by Tanzanite or any other DRUP emitter.

## Performance

`tanzanite gen php 9` (PHP(10,9), 90 variables, 415 clauses, UNSAT) on an Apple Silicon Mac, ReleaseFast, `--drup` to a file: 148,803 conflicts and about 5 s of CPU time with 0.4.0 or later on an idle machine. On a loaded machine, side by side, 0.4.0 took about 10 s against 15-17 s for 0.3.0 (identical search: same conflicts, same learned clauses, same proof apart from the order of `d` lines within a reduction). Unit propagation is most of that time.

## DIMACS Standard Compliance

Tanzanite reads the SAT Competition DIMACS CNF format:

```
c Sample DIMACS CNF
p cnf 3 3
1 2 0
-1 3 0
-2 -3 0
```

Clauses may span lines, CRLF line endings are accepted, and a SATLIB style `%` line ends the input. Parse errors report the line number. In the default lenient mode a missing header, literals above the declared variable count, a clause count that differs from the header and a final clause without `0` are accepted with a `c warning:` line on stderr; `--strict` turns each of them into an error. Variable indices above 67108863 (including a header that declares more) and the literal -2147483648 are always rejected. Memory follows the largest variable that occurs in a clause (about 80 bytes per variable, so at most about 5.4 GB), not the header. Digit separators (`1_2`) are errors.

Output format:
```
s SATISFIABLE
v -1 2 -3 0
```
or
```
s UNSATISFIABLE
c DRUP proof certificate written to 'proof.drup' (26000 bytes)
```

## CLI Usage

```bash
# Solve a DIMACS CNF formula (the `solve` subcommand is optional)
tanzanite formula.cnf

# Solve and emit DRUP certificate on UNSAT
tanzanite formula.cnf --drup proof.drup
```

Exit codes follow the SAT competition convention: 10 for SAT, 20 for UNSAT, 0 for UNKNOWN (and for a verified proof in `check`), 1 when a proof is rejected or a model fails its self-check, 2 for every error: usage, input, memory or output that could not be written. `--drup` refuses to overwrite the formula.

## 0.2.0 Capabilities

### Sound CDCL core

The 0.1.0 conflict analysis learned the negation of the conflict clause, which is not implied by the formula, so satisfiable formulas could be reported as UNSAT. The 0.2.0 core implements genuine first-UIP learning, and the CLI checks every model against the parsed formula (a failing model exits with status 1). The differential test suite compares the solver with brute-force enumeration on 600 random formulas and checks every model and every proof. Outside the suite, 2,981 random formulas with 8 to 90 variables were also compared with Z3: every verdict agreed, every model satisfied its formula and every proof was accepted by the built-in checker.

### Proof checking

```bash
tanzanite gen php 6 > php6.cnf
tanzanite solve php6.cnf --drup proof.drup --verify
```

```
c Tanzanite v0.4.2
c variables 42 clauses 133
c decisions 926 propagations 10415 conflicts 788 restarts 5
c learned 784 (units 3) minimized-literals 1563 deleted 0
c time 3.827 ms
s UNSATISFIABLE
c DRUP proof certificate written to 'proof.drup' (26000 bytes)
c DRUP proof verified (788 lemmas, 0 deletions, 4.260 ms)
```

`--verify` checks the proof in-process; `check` verifies any textual DRUP proof file against a formula:

```bash
tanzanite check php6.cnf proof.drup
```

```
c lemmas 788 deletions 0 (ignored 0, missing 0) propagations 21469
c time 3.550 ms
s VERIFIED
```

Each lemma must be derivable by reverse unit propagation from the formula and the lemmas accepted before it, minus deleted clauses. Deleting a clause that is currently the reason for a top-level assignment is ignored, and deleting a clause that does not exist is counted as missing; neither can make the check unsound. A rejected proof reports the failure kind (`lemma_not_rup`, `no_empty_clause` or `malformed_proof`) and the proof line, and exits with 1.

### JSON output

```bash
tanzanite check php6.cnf proof.drup --json
```

```json
{"version":"0.4.2","formula":"php6.cnf","proof":"proof.drup","verified":true,"failure":"none","failure_line":0,"lemmas":788,"deletions":0,"ignored_deletions":0,"missing_deletions":0,"propagations":21469,"time_ms":4.652}
```

`solve --json` prints one object with `result`, `variables`, `clauses`, `warnings`, the `model` and `model_verified` on SAT, a `proof` object on UNSAT when `--drup` or `--verify` is given, `stats` (decisions, propagations, conflicts, restarts, learned clauses and units, minimized literals, deleted clauses, reductions) and `time_ms`.

### Conflict budget and stdin

`-` reads the formula from stdin, and `--max-conflicts N` stops with `s UNKNOWN` (exit 0) once N conflicts have been analysed:

```bash
tanzanite gen random 100 426 --seed 7 | tanzanite solve - --json --max-conflicts 50
```

```json
{"version":"0.4.2","file":"-","result":"UNKNOWN","variables":100,"clauses":426,"warnings":[],"stats":{"decisions":62,"propagations":1173,"conflicts":50,"restarts":0,"learned_clauses":50,"learned_units":0,"minimized_literals":70,"deleted_clauses":0,"reductions":0},"time_ms":0.580}
```

### Benchmark generators

`gen` writes deterministic DIMACS instances to stdout:

```bash
tanzanite gen php 6                        # pigeonhole PHP(7,6), UNSAT
tanzanite gen random 100 426 --seed 7      # uniform random 3-SAT (--k sets the clause width)
tanzanite gen parity 32 --unsat | tanzanite - --verify
```

### Login state machines

`auth-check` asks whether ALLOW can be reached without proving identity:

```bash
cat > login.txt <<'EOF'
# 0 start, 1 password checked, 2 empty password, 3 session granted
states 4
init 0
allow 3
edge 0 1 proof
edge 1 3
edge 0 2
edge 2 3
EOF
tanzanite auth-check login.txt --steps 8   # BYPASS trace: 0 -> 2 -> 3
```

`states` and at least one `allow` state are required; `init` defaults to 0. Errors name the line. Machines whose encoding would need more than 50 million clauses are refused.

You write the state machine yourself, so the answer is only as good as that description. `HOLDS` covers paths of up to `--steps` transitions (default 8). Exit codes: 10 bypass, 0 none within the bound, 2 bad spec.

## C-ABI Export Symbols

```c
void* tanzanite_create(uint32_t num_vars);
void tanzanite_destroy(void* solver);
int32_t tanzanite_add_clause(void* solver, const int32_t* lits, size_t count); // 0 ok, 1 trivially UNSAT, -1 null argument, -2 invalid literal or out of memory
int32_t tanzanite_solve(void* solver); // Returns 1 (SAT), 0 (UNSAT)

// Added in 0.2.0
int32_t tanzanite_solve_limited(void* solver, uint64_t max_conflicts); // 1 SAT, 0 UNSAT, 2 UNKNOWN
int32_t tanzanite_value(void* solver, uint32_t var); // 1 true, -1 false, 0 no model
uint32_t tanzanite_num_vars(void* solver);
void tanzanite_set_proof_logging(void* solver, int32_t enabled);
const uint8_t* tanzanite_proof(void* solver, size_t* out_len);
const char* tanzanite_version(void);
```

Clauses that mention variables above the count given to `tanzanite_create` grow the solver automatically, clauses may be added after a solve call (incremental use), and proof logging is off by default for C callers.

## Building and Testing

```bash
# Run unit, differential and fuzz-style tests
zig build test

# Compile release binary and shared library
zig build -Doptimize=ReleaseFast
```

A return value of -2 for lack of memory leaves the solver usable: the clause was not added, and a solve can be repeated.

The shared library builds without linking libc; when libc is linked it uses the C allocator.

## License

MIT License - Copyright (c) 2026 Jeong Hoon Kim
