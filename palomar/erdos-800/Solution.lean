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
public import Mathlib.Basic.Real.Basic
public import Erdos800.Ramsey
import Erdos800.Lemmas
import Erdos800.Proof

/-!
# Solution: Erdős Problem 800 (Alon's Theorem, 1994)

Proves `Erdos800.erdos_800` with explicit constant `C = 12`:
1. `Erdos800.Lemmas` decomposes `G` into a maximal independent set `A` containing all vertices
   of degree `≥ 3`, bounds the edge count of `auxGraph G A` by `n`, extracts a majority
   high-degree color in any 2-coloring of `K_{12n}`, proves triangle-freeness of `badPairGraph`,
   and packs `auxGraph G A` into the complement of `badPairGraph`.
2. `Erdos800.Proof` greedily extends the packed embedding of `A` to a monochromatic copy of `G`
   in `K_{12n}`, proving `SimpleGraph.diagonalGraphRamsey G ≤ 12 * n`.
-/

public section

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
  refine ⟨12, by norm_num, fun n V _ G _ hcard hG => ?_⟩
  exact_mod_cast ramsey_le_twelve_mul G hcard hG

end Erdos800
