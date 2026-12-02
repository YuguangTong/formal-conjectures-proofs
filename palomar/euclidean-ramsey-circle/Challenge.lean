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

/-!
# Euclidean Ramsey Configurations on a Circle (At Most Five Points)

Statement of `EuclideanRamseyCircle.at_most_five_circle_points_ramsey` from
`google-deepmind/formal-conjectures` (following OpenAI, *A classification of finite Euclidean
Ramsey configurations*, September 2026, Corollary 7.4):

Every nonempty configuration of at most five distinct points lying on a circle in $\mathbb{R}^2$
is Euclidean Ramsey: for every number of colors $r \ge 2$, there exists a dimension $D \ge 1$
such that every $r$-coloring of $\mathbb{R}^D$ contains a monochromatic congruent copy of the
configuration.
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
          ∃ k : Fin colors, ∀ i, c (b i) = k := by
  sorry

end EuclideanRamseyCircle
