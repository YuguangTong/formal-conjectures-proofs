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
import Green3.Lemmas
import Green3.Proof

/-!
# Solution: Ben Green's Open Problem 3 (Franchi–Gowers–Yip, 2026)

Proves `Green3.green_3` following Franchi, Gowers, and Yip (2026, arXiv:2607.06073):
1. `Green3.Lemmas` proves the discrepancy and balanced-interval sumset lower bound
   (`offdiagonal_main2`), self-difference lower bound (`diff_self_lower_bound`), 1D
   Brunn–Minkowski (`brunn_minkowski_1d`), and the logarithmic reduction `green3_of_key_lemma`
   from open product-free subsets of `(0, 1)` to sum-free finite unions of closed intervals
   `A ⊆ [1, ∞)` with `1 ∈ A`.
2. `Green3.Proof` proves `key_lemma`: `F_A(u - 1) + F_A(u) + F_A(u + 1) ≤ u` for all `u ≥ 1`,
   by contradiction via rigidity of the discrepancy-maximizing interval and gaps around `y - 1`,
   `x`, and `2`.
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
        ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x * y = z :=
  green3_of_key_lemma key_lemma

end Green3
