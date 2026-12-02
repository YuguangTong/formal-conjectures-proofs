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

public import Mathlib.Analysis.InnerProductSpace.PiL2
import EuclideanRamseyCircle.Lemmas
import EuclideanRamseyCircle.Proof

/-!
# Solution: Euclidean Ramsey Configurations on a Circle (At Most Five Points)

Proves `EuclideanRamseyCircle.at_most_five_circle_points_ramsey` by combining:
1. `EuclideanRamseyCircle.Lemmas`: circle extension to five points, quadratic interpolation,
   tensor certificates over `ℝ ⊗[ℚ] ℝ`, flat `m`-adic completion of Laurent polynomials,
   simultaneous diagonalization of Gaussian smoothing, and 2×2 Cholesky completion producing
   two-scale coordinate-permutation-equivalent embeddings `f, g : Fin 5 → (Fin ℓ → ℝ)`.
2. `EuclideanRamseyCircle.Proof`: compactness reduction to finite dimension, Ellis–Numakura
   idempotent corner group in `β(List EInf)`, Hales–Jewett path criterion, right-fraction
   subgroups containing `N^{(s-2)}`, and orbit-by-orbit coordinate-permutation averaging.
-/

public section

namespace EuclideanRamseyCircle

local notation "E" => EuclideanSpace ℝ

/--
Every nonempty configuration of at most five distinct points on a circle is Euclidean Ramsey:
every finite colouring of a suitable Euclidean space has a monochromatic copy with the same
pairwise distances. Singletons and radius-zero circles are included.
-/
theorem at_most_five_circle_points_ramsey {s : ℕ} (a : Fin s → E (Fin 2))
    (hs : 0 < s) (hs5 : s ≤ 5) (ha : Function.Injective a)
    (hsphere : ∃ c : E (Fin 2), ∃ r : ℝ, ∀ i, dist (a i) c = r) :
    ∀ colors : ℕ, 2 ≤ colors → ∃ D : ℕ, 1 ≤ D ∧
      ∀ c : E (Fin D) → Fin colors, ∃ b : Fin s → E (Fin D),
        (∀ i j, dist (b i) (b j) = dist (a i) (a j)) ∧
          ∃ k : Fin colors, ∀ i, c (b i) = k :=
  at_most_five_circle_points_ramsey_proof a hs hs5 ha hsphere

end EuclideanRamseyCircle
