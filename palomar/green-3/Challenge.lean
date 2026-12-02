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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ben Green's Open Problem 3 (Franchi–Gowers–Yip, 2026)

Statement of Ben Green's Open Problem 3, proved by Leonardo Franchi, W. T. Gowers, and Fredy Yip
(2026), *Product-free subsets of $(0, 1)$*, [arXiv:2607.06073](https://arxiv.org/abs/2607.06073),
Theorem 1.1, matching `_root_.Green3.green_3` in `google-deepmind/formal-conjectures`:

If $A \subseteq [0, 1]$ is open and has Lebesgue measure strictly greater than $1/3$, then there
exist $x, y, z \in A$ such that $x y = z$.
-/

public section

open Set MeasureTheory

namespace Green3

/--
Franchi–Gowers–Yip (2026, Theorem 1.1): every open subset `A ⊆ [0, 1]` of Lebesgue measure
strictly greater than `1 / 3` contains elements `x, y, z ∈ A` with `x * y = z`.
-/
theorem green_3 :
    ∀ A : Set ℝ,
      IsOpen A → A ⊆ Icc 0 1 → volume A > 1 / 3 →
        ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x * y = z := by
  sorry

end Green3
