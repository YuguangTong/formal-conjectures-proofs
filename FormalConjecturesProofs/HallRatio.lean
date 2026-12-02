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

public import FormalConjectures.Paper.HallRatioConjecture
public import FormalConjecturesProofs.HallRatio.Lemmas
public import FormalConjecturesProofs.HallRatio.Proof

/-!
# The Hall Ratio Conjecture (Harris 2019) — Disproved

This file proves the disproof of Harris's Hall ratio conjecture (`_root_.HallRatioConjecture.
hall_ratio_conjecture` and `_root_.HallRatioConjecture.hall_ratio_conjecture.variants.unbounded`
from `formal_conjectures`): for every real `C`, there exists a finite graph `G` such that
`C * ρ(G) < χ_f(G)`, where `ρ(G)` is the Hall ratio and `χ_f(G)` is the fractional chromatic
number.

## Proof summary

1. **High-girth bounded-degree graphs (`FormalConjecturesProofs.HallRatio.Lemmas`)**:
   via the finite Erdős–Rényi product space and vertex deletion, proves
   `exists_high_girth_bounded_deg_graph`: for every `K ≥ 2`, there is `Δ ≥ 1` such that for
   every `T ≥ 2` there exists a nonempty graph `H` on `Fin m` with `α(H) * K < m`, maximum
   degree `< Δ`, and no simple cycle of length in `[3, T]`. Also proves greedy independence
   lower bounds `indep_of_no_short_cycle` (on subsets of size `≤ T`) and `indep_of_max_deg`.
2. **Graph join and main theorem (`FormalConjecturesProofs.HallRatio.Proof`)**:
   takes the join `sigmaJoin G` of `Δ` recursively constructed high-girth bounded-degree graphs
   `G i` with `T i ≥ ∑_{j < i} |V(G j)|`. Proves
   `χ_f(sigmaJoin G) ≥ ∑ i, |V(G i)| / α(G i) > Δ * K`
   and `ρ(sigmaJoin G) ≤ 4 * Δ`, yielding `C * ρ(G) < χ_f(G)` for `K > 4 * C`.
-/

@[expose] public section

open SimpleGraph

namespace FormalConjecturesProofs.HallRatio

/-- For every `C : ℝ`, there exists a finite graph `G` with
`C * hallRatio G < G.fractionalChromaticNumber`. -/
theorem hall_ratio_conjecture_variants_unbounded (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      C * HallRatioConjecture.hallRatio G < G.fractionalChromaticNumber :=
  hall_ratio_unbounded C

/-- Disproof of Harris's Hall ratio conjecture: there is no constant `C : ℝ` such that
`χ_f(G) ≤ C * ρ(G)` for all finite graphs `G`. -/
theorem hall_ratio_conjecture : ¬
    ∃ C : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.fractionalChromaticNumber ≤ C * HallRatioConjecture.hallRatio G := by
  rintro ⟨C, hC⟩
  obtain ⟨V, _, _, G, hG⟩ := hall_ratio_conjecture_variants_unbounded C
  exact not_lt_of_ge (hC G) hG

/-- Exact statement-equivalence check against upstream
`_root_.HallRatioConjecture.hall_ratio_conjecture.variants.unbounded`. -/
example :
    @hall_ratio_conjecture_variants_unbounded =
      @_root_.HallRatioConjecture.hall_ratio_conjecture.variants.unbounded := rfl

/-- Exact statement-equivalence check against upstream
`_root_.HallRatioConjecture.hall_ratio_conjecture`. -/
example :
    @hall_ratio_conjecture = @_root_.HallRatioConjecture.hall_ratio_conjecture := rfl

end FormalConjecturesProofs.HallRatio
