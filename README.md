# Tanzanite

CDCL SAT Solver with Proof Certificate Emitter

A high-performance Conflict-Driven Clause Learning (CDCL) Boolean satisfiability solver featuring Two-Watched-Literals (2WL), VSIDS branching, non-chronological backjumping, and mechanical DRUP/DRAT UNSAT proof certificate emission, written in Zig.

## Architecture

- Conflict-Driven Clause Learning (CDCL): Employs modern 1-UIP (First Unique Implication Point) conflict graph traversal to derive strong asserting clauses.
- Two-Watched-Literals (2WL): Efficient boolean constraint propagation (BCP) that watches two non-false literals per clause, eliminating unneeded clause inspections during backtracking.
- DRUP Proof Certificates: Emits mechanical Delete Reverse Unit Propagation proof logs for independently verifiable refutations on unsatisfiable formulas.
- VSIDS Branching Heuristics: Variable State Independent Decaying Sum tracks conflict involvement to prioritize active search spaces.
- Flat Contiguous Layout: Memory-efficient vectors ensure L1 data cache locality during inner propagation loops.

## DIMACS Standard Compliance

Tanzanite conforms to the international SAT Competition DIMACS CNF specification:

```
c Sample DIMACS CNF
p cnf 3 3
1 2 0
-1 3 0
-2 -3 0
```

Output format:
```
s SATISFIABLE
v 1 -2 3 0
```
or
```
s UNSATISFIABLE
c DRUP proof certificate written to 'proof.drup'
```

## CLI Usage

```bash
# Solve a DIMACS CNF formula
tanzanite formula.cnf

# Solve and emit DRUP certificate on UNSAT
tanzanite formula.cnf --drup proof.drup
```

## C-ABI Export Symbols

```c
void* tanzanite_create(uint32_t num_vars);
void tanzanite_destroy(void* solver);
int32_t tanzanite_add_clause(void* solver, const int32_t* lits, size_t count);
int32_t tanzanite_solve(void* solver); // Returns 1 (SAT), 0 (UNSAT)
```

## Building and Testing

```bash
# Run unit tests
zig build test

# Compile release binary and shared library
zig build -Doptimize=ReleaseFast
```

## License

MIT License - Copyright (c) 2026 Jeong Hoon Kim
