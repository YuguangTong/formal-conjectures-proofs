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

public import FormalConjectures.ErdosProblems.«800»
public import FormalConjecturesProofs.Erdos800.Lemmas
public import FormalConjecturesProofs.Erdos800.Proof

/-!
# Erdős Problem 800

This file proves Erdős Problem 800 (`_root_.Erdos800.erdos_800` from `formal_conjectures`),
originally posed by Burr and Erdős and proved by Noga Alon (1994), *Subdivided graphs have
linear Ramsey numbers*, J. Graph Theory 18 (1994), 343–347:

If `G` is a graph on `n` vertices with no two adjacent vertices of degree `≥ 3`, then
`R(G, G) ≤ C * n` for an absolute constant `C > 0` (here `C = 12`).

## Proof summary

1. **Structural & packing lemmas (`FormalConjecturesProofs.Erdos800.Lemmas`)**: decomposes `G`
   into a maximal independent set `A` containing all vertices of degree `≥ 3` and outside
   vertices of degree `≤ 2` (`exists_maximal_indep_decomp`), bounds the edge count of the
   auxiliary graph `auxGraph G A` by `n` (`auxGraph_card_edges_le_card`), extracts a majority
   high-degree color in any 2-coloring of `K_{12n}` (`exists_majority_degree_color`), proves
   triangle-freeness of `badPairGraph` (`badPairGraph_triangleFree`), and packs any `n`-edge
   graph into the complement of a triangle-free graph on `≥ 3n` vertices
   (`pack_into_compl_triangleFree`).
2. **Greedy Ramsey embedding (`FormalConjecturesProofs.Erdos800.Proof`)**: extends the packed
   embedding of `A` to a full monochromatic copy of `G` in `K_{12n}`, establishing
   `SimpleGraph.diagonalGraphRamsey G ≤ 12 * n` (`ramsey_le_twelve_mul`).
-/

@[expose] public section

namespace FormalConjecturesProofs.Erdos800

/-- Alon (1994): every graph `G` on `n` vertices with no two adjacent vertices of degree `≥ 3`
has diagonal Ramsey number `R(G, G) ≤ 12 * n`. -/
theorem erdos_800 :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (V : Type) [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      (∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) →
      (SimpleGraph.diagonalGraphRamsey G : ℝ) ≤ C * n := by
  refine ⟨12, by norm_num, fun n V _ G _ hcard hG => ?_⟩
  exact_mod_cast ramsey_le_twelve_mul G hcard hG

/-- Explicit type-equivalence check verifying that `erdos_800` has the exact same statement as
upstream `_root_.Erdos800.erdos_800`. -/
example : @erdos_800 = @_root_.Erdos800.erdos_800 := rfl

end FormalConjecturesProofs.Erdos800
