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

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic

/-!
# Erdős Problem 800 (Alon's Theorem, 1994)

Statement of Erdős Problem 800 (posed by Burr and Erdős, proved by Noga Alon (1994),
*Subdivided graphs have linear Ramsey numbers*, J. Graph Theory 18(4):343–347), matching
`_root_.Erdos800.erdos_800` in `google-deepmind/formal-conjectures`:

There exists an absolute constant $C > 0$ such that every finite graph $G$ on $n$ vertices with
no two adjacent vertices of degree $\ge 3$ satisfies $R(G, G) \le C n$.
-/

@[expose] public section

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n` such that
every 2-coloring of the edges of the complete graph on `n` vertices (represented by a graph `C`
and its complement `Cᶜ`) contains a copy of `G` in `C` or a copy of `H` in `Cᶜ`.
Matches `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey`.
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The diagonal graph Ramsey number `R(G, G)`. -/
noncomputable def diagonalGraphRamsey {α : Type*} [Fintype α] (G : SimpleGraph α) : ℕ :=
  graphRamsey G G

end SimpleGraph

namespace Erdos800

/--
Alon (1994): there is an absolute constant `C > 0` such that every finite graph `G` on `n`
vertices with no two adjacent vertices of degree `≥ 3` satisfies
`SimpleGraph.diagonalGraphRamsey G ≤ C * n`.
-/
theorem erdos_800 :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      (SimpleGraph.diagonalGraphRamsey G : ℝ) ≤ C * n := by
  sorry

end Erdos800
