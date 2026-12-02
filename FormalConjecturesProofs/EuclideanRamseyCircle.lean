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

public import FormalConjectures.Paper.EuclideanRamseyCircle
public import FormalConjecturesProofs.EuclideanRamseyCircle.Lemmas
public import FormalConjecturesProofs.EuclideanRamseyCircle.Proof

/-!
# Euclidean Ramsey Configurations on a Circle (At Most Five Points)

This file proves `_root_.EuclideanRamseyCircle.at_most_five_circle_points_ramsey` from
`formal_conjectures`: every nonempty configuration of at most five distinct points on a
circle in `ℝ²` is Euclidean Ramsey.

## Proof summary

1. **Circle extension and two-scale permutation configs
   (`FormalConjecturesProofs.EuclideanRamseyCircle.Lemmas`)**:
   - `extend_circle_points_to_five`: extends any injective configuration of `2 ≤ s ≤ 5` points
     on a positive-radius circle to five distinct points on the same circle.
   - `exists_two_scale_perm_configs`: constructs, via quadratic interpolation on the circle,
     tensor certificates over `ℝ ⊗[ℚ] ℝ`, flat `m`-adic completion of Laurent polynomials,
     simultaneous diagonalization of Gaussian smoothing, and 2×2 Cholesky completion, two
     coordinate-wise permutation-equivalent embeddings `f, g : Fin 5 → (Fin ℓ → ℝ)` at
     squared distance scales `1` and `η / (1 + η)` for any `η > 0`.
2. **Path criterion and coordinate-permutation averaging
   (`FormalConjecturesProofs.EuclideanRamseyCircle.Proof`)**:
   - **Section 5**: compactness reduction from `EInf = ℕ →₀ ℝ` to `E (Fin D)`,
     harmonic weight splitting on `[0, 1]`, Ellis–Numakura corner group in `β(List EInf)`,
     simultaneous realization, and Hales–Jewett path criterion (`path_criterion_ramsey`).
   - **Section 6**: pair-projection surjectivity onto equal-degree pairs (`unitMonoid_pair_surj`),
     right-fraction subgroups `L_i` containing `N^{(s-2)}` (`derivedN_le_inLi`), orbit-by-orbit
     coordinate-permutation averaging (`perm_averaging_phaseA`, `perm_averaging_phaseB`),
     and equal-endpoint paths with arbitrarily small weight ratio (`two_scale_perm_to_equal_paths`).
-/

@[expose] public section

namespace FormalConjecturesProofs.EuclideanRamseyCircle

local notation "E" => EuclideanSpace ℝ

/-- Every nonempty configuration of at most five distinct points on a circle is Euclidean
Ramsey: every finite colouring of a suitable Euclidean space has a monochromatic copy with
the same pairwise distances. Singletons and radius-zero circles are included. -/
theorem at_most_five_circle_points_ramsey {s : ℕ} (a : Fin s → E (Fin 2))
    (hs : 0 < s) (hs5 : s ≤ 5) (ha : Function.Injective a)
    (hsphere : ∃ c : E (Fin 2), ∃ r : ℝ, ∀ i, dist (a i) c = r) :
    ∀ colors : ℕ, 2 ≤ colors → ∃ D : ℕ, 1 ≤ D ∧
      ∀ c : E (Fin D) → Fin colors, ∃ b : Fin s → E (Fin D),
        (∀ i j, dist (b i) (b j) = dist (a i) (a j)) ∧
          ∃ k : Fin colors, ∀ i, c (b i) = k :=
  at_most_five_circle_points_ramsey_proof a hs hs5 ha hsphere

/-- Exact statement-equivalence check against upstream
`_root_.EuclideanRamseyCircle.at_most_five_circle_points_ramsey`. -/
example :
    @at_most_five_circle_points_ramsey =
      @_root_.EuclideanRamseyCircle.at_most_five_circle_points_ramsey := rfl

end FormalConjecturesProofs.EuclideanRamseyCircle
