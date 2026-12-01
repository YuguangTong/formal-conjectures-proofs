# Formal Conjectures Proofs

Independent Lean 4 proof repository for substantial / research-level proofs of theorems formalized in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Standards

Every proof in this repository satisfies:

1. **Exact statement equivalence**: Each module imports the corresponding upstream file from `formal_conjectures` and proves the exact target statement.
2. **Zero warnings**: Compiles cleanly with `lake --wfail build`.
3. **Standard axioms only**: `#print axioms` reports at most `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool` / `native_decide`, no custom axioms).
4. **Stable permalinks**: Linked back to `google-deepmind/formal-conjectures` via `@[formal_proof using lean4 at "<commit-permalink>"]`.

## Build

```bash
lake exe cache get
lake --wfail build
```

## Proven Theorems

| Problem | Upstream File | Proof Module | Status |
| --- | --- | --- | --- |
| Erdős 376 (`Erdos376.erdos_376.variants.prime`) | `FormalConjectures/ErdosProblems/376.lean` | `FormalConjecturesProofs/Erdos376.lean` | Proved |
