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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Powerset
public import HallRatio.Defs
import HallRatio.Lemmas
import HallRatio.Proof

/-!
# Solution: The Hall Ratio Conjecture (Harris 2019) — Disproved

Proves `HallRatioConjecture.hall_ratio_conjecture.variants.unbounded` and
`HallRatioConjecture.hall_ratio_conjecture` via a self-contained elementary graph-join and
finite Erdős–Rényi deletion construction.
-/

public section

open SimpleGraph

namespace HallRatioConjecture

/-- For every `C : ℝ`, there exists a finite graph `G` with `C * ρ(G) < χ_f(G)`. -/
theorem hall_ratio_conjecture.variants.unbounded (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      C * hallRatio G < G.fractionalChromaticNumber :=
  HallRatio.hall_ratio_unbounded C

/-- Disproof of Harris's Hall ratio conjecture: there is no constant `C : ℝ` with
`χ_f(G) ≤ C * ρ(G)` for all finite graphs `G`. -/
theorem hall_ratio_conjecture : ¬
    ∃ C : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.fractionalChromaticNumber ≤ C * hallRatio G := by
  rintro ⟨C, hC⟩
  obtain ⟨V, _, _, G, hG⟩ := hall_ratio_conjecture.variants.unbounded C
  exact not_lt_of_ge (hC G) hG

end HallRatioConjecture
