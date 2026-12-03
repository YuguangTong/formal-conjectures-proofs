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
| Erdős 372 (`_root_.Erdos372.erdos_372`) | `FormalConjectures/ErdosProblems/372.lean` | `FormalConjecturesProofs/Erdos372.lean` | Proved |
| Ben Green's Open Problem 3 (`_root_.Green3.green_3`) | `FormalConjectures/GreensOpenProblems/3.lean` | `FormalConjecturesProofs/Green3.lean` | Proved |
| Erdős 800 (`_root_.Erdos800.erdos_800`) | `FormalConjectures/ErdosProblems/800.lean` | `FormalConjecturesProofs/Erdos800.lean` | Proved |
| Hall Ratio Conjecture (`_root_.HallRatioConjecture.hall_ratio_conjecture`, `...variants.unbounded`) | `FormalConjectures/Paper/HallRatioConjecture.lean` | `FormalConjecturesProofs/HallRatio.lean` | Disproved |
| Euclidean Ramsey ≤ 5 Circle Points (`_root_.EuclideanRamseyCircle.at_most_five_circle_points_ramsey`) | `FormalConjectures/Paper/EuclideanRamseyCircle.lean` | `FormalConjecturesProofs/EuclideanRamseyCircle.lean` | Proved |
| Kaplansky / Promislow Group (`_root_.Kaplansky.promislow_group_is_torsionfree`) | `FormalConjectures/Wikipedia/Kaplansky.lean` | `FormalConjecturesProofs/Kaplansky/PromislowTorsionFree.lean` | Proved |
| Degree Sequences in Triangle-Free Graphs (`SimpleGraph.lemma3`) | `FormalConjectures/Paper/DegreeSequencesTriangleFree.lean` | `FormalConjecturesProofs/DegreeSeqTriangleFree/Lemma3.lean` | Proved |
| arXiv:2604.08040 (`Arxiv.«2604.08040».cyc_alternatingGroup_five`) | `FormalConjectures/Arxiv/2604.08040/Conjecture5_5.lean` | `FormalConjecturesProofs/Arxiv2604_08040/CycA5.lean` | Proved |
| Erdős 23 (`Erdos23.erdos_23.variants.n1`, `Erdos23.blowupC5_tight`) | `FormalConjectures/ErdosProblems/23.lean` | `FormalConjecturesProofs/Erdos23/SmallCases.lean` | Proved |
