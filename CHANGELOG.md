# Changelog

All notable changes to this project will be documented in this file.

## [0.4.2] - 2027-01-02

### Fixed
- When memory ran out just as the last line of a proof was written (`-2` from the C functions), a repeated solve answered
  UNSAT but the proof stayed without its final empty clause `0`.

## [0.4.1] - 2026-12-24

### Fixed
- After running out of memory during conflict analysis (`-2` from the C functions), a repeated solve could learn clauses that do not follow and answer UNSAT for a satisfiable formula. Marks are now cleared, unit propagation continues where it stopped, half-written proof lines are removed, and a failed `addClause` adds nothing.
- Growing the variables could fail half way and leave arrays of different lengths, which the next clause indexed past their end.
- The proof checker freed a clause twice when an allocation failed.
- `--drup` with the path of the formula replaced the formula by its proof. `--drup --verify` wrote a file named `--verify`.
- `1_2` in a formula or proof was read as 12.
- `auth-check` reported HOLDS for a spec without any `allow` state, exited without a message for most malformed lines, ignored surplus words, and ran out of memory for machines with very many states.
- Running out of memory, a machine that is too large and failed output exited with 1, the code of a rejected proof, or with the verdict although nothing was written. They exit with 2.
- `check` did not show the warnings about the formula that `solve` shows.

### Changed
- Adding variables one at a time no longer copies every array each time, and variables that only the header declares take no memory in the solver (`p cnf 67108863 1` with one used variable: 970 MB -> 2 MB).
- The search is unchanged: `gen php 9` gives the same proof, byte for byte.

### Added
- Tests that fail allocations at random points and compare the final answer with brute force, and one that fails every allocation of the checker.

## [0.4.0] - 2026-12-22

### Changed
- Clause storage moved from one heap allocation per clause (plus a separate clause table) to a single contiguous arena of 32-bit words: `[header, lbd, activity, literals...]`, with clause references being arena offsets. Propagation now reaches a clause's literals with one load instead of two dependent ones. Reasons are 32-bit references instead of `?usize`. Watchers keep their blocker literals (present since 0.2.0).
- Learned-clause deletion marks clauses in place; the arena is compacted once deleted clauses fill half of it, rewriting watch lists and reasons.
- `gen php 9` (ReleaseFast, Apple Silicon, proof written to a file): CPU time about 15.2-16.8 s -> 9.6-10.0 s. The search is identical: 148,803 conflicts in both, the same learned clauses in the same order, and the same deletion sets (only the order of `d` lines inside one reduction can differ). The proof still checks.

### Added
- `Solver.checkInvariants` (arena walk, watcher and reason consistency) and tests that run it across reductions, compactions and budgeted resumes.

## [0.3.0] - 2026-12-20

### Added
- `tanzanite auth-check <spec|-> [--steps N] [--json]`: asks whether a login state machine can reach an ALLOW state within N steps without a step that proves identity, and prints a shortest such path. Exit code 10 for a bypass, 0 when none exists within the bound, 2 for a bad spec. The state machine is written by hand; it is not extracted from a program.
- Tests: comparison with a plain graph search on 2,000 random machines.

## [0.2.0] - 2026-11-20

### Fixed
- Conflict analysis learned the negation of the conflict clause, which is not implied by the formula; satisfiable formulas (for example a 20-variable random 3-SAT instance now kept as a regression fixture) were reported as UNSAT and the emitted DRUP proofs were invalid.
- The shared library used the C allocator without linking libc and failed to build on Linux.
- Results and errors were printed to stderr and the process always exited with status 0.
- `--drup` without a path, unknown options and unreadable files are now reported as usage errors.

### Added
- Sound CDCL core: first-UIP learning with recursive clause minimization, blocker literals in the watch lists, heap-based VSIDS with decay and rescaling, phase saving, Luby restarts, LBD-ranked learned clause deletion logged as DRUP `d` lines, duplicate-literal and tautology normalization, on-demand variable growth and incremental clause addition after a solve.
- Forward DRUP proof checker: `tanzanite check <cnf> <proof>` and `solve --verify`, reporting the failing proof line.
- `--json` output for `solve` and `check`, `--max-conflicts` budget (`s UNKNOWN`), stdin input via `-`, SAT competition exit codes (10 SAT, 20 UNSAT).
- `gen` subcommand for pigeonhole, uniform random k-SAT and parity chain instances.
- Hardened DIMACS reader: line-numbered errors, header validation, `%` terminator, variable limit, rejection of -2147483648, and a `--strict` mode for undeclared variables, clause count mismatch, missing header and unterminated clauses.
- C-ABI exports `tanzanite_solve_limited`, `tanzanite_value`, `tanzanite_num_vars`, `tanzanite_set_proof_logging`, `tanzanite_proof` and `tanzanite_version`; the four existing exports keep their names and signatures.
- Tests: brute-force differential testing on 600 random formulas with model and proof checks, pigeonhole and parity refutations, corrupted-proof rejection, DIMACS fuzzing with round trips, and a C-ABI round trip.
- CI: replaced the non-existent setup-zig pin and added an end-to-end solve and proof-check step.

## 0.1.0 - 2026-11-08

### Added
- Initial release of Tanzanite CDCL SAT solver and proof certificate emitter.
- Two-Watched-Literals (2WL) boolean constraint propagation (BCP) engine.
- 1-UIP (First Unique Implication Point) conflict analysis and learned clause derivation.
- Non-chronological backjumping and VSIDS variable branching heuristics.
- Mechanical DRUP (Delete Reverse Unit Propagation) UNSAT proof certificate emission.
- Standard DIMACS CNF file format reader and CLI model solver output.
