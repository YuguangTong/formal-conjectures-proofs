/-
Copyright 2026 Yuguang Tong.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesProofs.Arxiv2604_08040.CycA5
public import FormalConjecturesProofs.DegreeSeqTriangleFree.Lemma3
public import FormalConjecturesProofs.Erdos23.SmallCases
public import FormalConjecturesProofs.Erdos372
public import FormalConjecturesProofs.Erdos376
public import FormalConjecturesProofs.Erdos800
public import FormalConjecturesProofs.EuclideanRamseyCircle
public import FormalConjecturesProofs.Green3
public import FormalConjecturesProofs.HallRatio
public import FormalConjecturesProofs.Kaplansky.PromislowTorsionFree

/-!
# Formal Conjectures Proofs

Independent Lean 4 proof repository for challenging and long proofs of theorems formalized in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

Each proof module imports the corresponding upstream statement directly from `formal_conjectures`
to guarantee exact statement equivalence, compiles cleanly under `lake --wfail build`, and uses
only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`
and zero `native_decide`.
-/
