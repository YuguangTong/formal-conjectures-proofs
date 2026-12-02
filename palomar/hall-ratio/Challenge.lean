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

/-!
# The Hall Ratio Conjecture (Harris 2019) — Disproved

Statement of the disproof of Harris's Hall ratio conjecture (Dvořák–Ossona de Mendez–Wu 2020,
arXiv:1812.07327; Blumenthal–Lidický–Martin–Norin–Pfender–Volec 2022, arXiv:1811.11116),
matching `HallRatioConjecture.hall_ratio_conjecture` and
`HallRatioConjecture.hall_ratio_conjecture.variants.unbounded` in
`google-deepmind/formal-conjectures`:

For every real $C$, there exists a finite simple graph $G$ such that $C \cdot \rho(G) < \chi_f(G)$,
where $\rho(G)$ is the Hall ratio and $\chi_f(G)$ is the fractional chromatic number.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- `w` is a **fractional colouring** of `G`: nonnegative weights supported on independent sets,
covering every vertex with total weight at least `1`. -/
structure IsFractionalColoring (w : Finset V → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ w S
  indep : ∀ S, w S ≠ 0 → G.IsIndepSet (S : Set V)
  cover : ∀ v, 1 ≤ ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∈ S), w S

/-- The set of total weights of fractional colourings of `G`. -/
def fractionalColoringWeights : Set ℝ :=
  {t | ∃ w : Finset V → ℝ, G.IsFractionalColoring w ∧ ∑ S, w S = t}

/-- The **fractional chromatic number** `χ_f(G)`. -/
noncomputable def fractionalChromaticNumber : ℝ :=
  sInf (fractionalColoringWeights G)

end SimpleGraph

open SimpleGraph

namespace HallRatioConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Hall ratio** `ρ(G)`: the maximum of `|V(H)| / α(H)` over nonempty induced subgraphs
`H` of `G` (`α` the independence number). -/
noncomputable def hallRatio (G : SimpleGraph V) : ℝ :=
  sSup {r | ∃ S : Finset V, S.Nonempty ∧
    r = (S.card : ℝ) / ((G.induce (S : Set V)).indepNum : ℝ)}

/-- Disproof of Harris's Hall ratio conjecture: there is no constant `C : ℝ` with
`χ_f(G) ≤ C * ρ(G)` for all finite graphs `G`. -/
theorem hall_ratio_conjecture : ¬
    ∃ C : ℝ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.fractionalChromaticNumber ≤ C * hallRatio G := by
  sorry

/-- For every `C : ℝ`, there exists a finite graph `G` with `C * ρ(G) < χ_f(G)`. -/
theorem hall_ratio_conjecture.variants.unbounded (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      C * hallRatio G < G.fractionalChromaticNumber := by
  sorry

end HallRatioConjecture
