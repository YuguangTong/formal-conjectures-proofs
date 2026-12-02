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

public import FormalConjectures.GreensOpenProblems.«3»
public import FormalConjecturesProofs.Green3.Lemmas
public import FormalConjecturesProofs.Green3.Proof

/-!
# Ben Green's Open Problem 3

This file proves Ben Green's Open Problem 3 (`_root_.Green3.green_3` from `formal_conjectures`),
proved by Leonardo Franchi, W. T. Gowers, and Fredy Yip (2026), *Product-free subsets of `(0, 1)`*,
[arXiv:2607.06073](https://arxiv.org/abs/2607.06073), Theorem 1.1:

If `A ⊆ [0, 1]` is open and has Lebesgue measure strictly greater than `1 / 3`, then there exist
`x, y, z ∈ A` with `x * y = z`.

## Proof summary

1. **Discrepancy and balanced intervals (`FormalConjecturesProofs.Green3.Lemmas`)**: for finite
   unions of closed intervals, establishes the off-diagonal sumset lower bound
   `|A + B| ≥ 2|A| + 2|B| - d(A) - d(B)` when `d(A) = d(B)` (`offdiagonal_main2`), the
   self-difference corollary (`diff_self_lower_bound`), one-dimensional Brunn–Minkowski
   (`brunn_minkowski_1d`), the preparatory lemmas for `m_A^-` and `minterv`, and the logarithmic
   reduction `green3_of_key_lemma` from open product-free subsets of `(0, 1)` to sum-free finite
   unions of closed intervals `A ⊆ [1, ∞)` with `1 ∈ A`.
2. **Key sum-free distribution inequality (`FormalConjecturesProofs.Green3.Proof`)**: proves
   `key_lemma`, i.e. `F_A(u - 1) + F_A(u) + F_A(u + 1) ≤ u` for all `u ≥ 1`, by contradiction
   via a rigidity analysis of the discrepancy-maximizing interval `[a, b] ⊆ [0, x + 1]` and the
   gaps around `y - 1`, `x`, and `2`.
-/

@[expose] public section

open Set MeasureTheory

namespace FormalConjecturesProofs.Green3

/-- Franchi–Gowers–Yip (2026): every open subset `A ⊆ [0, 1]` of Lebesgue measure `> 1 / 3`
contains a solution to `x * y = z`. -/
theorem green_3 :
    ∀ A : Set ℝ,
      IsOpen A → A ⊆ Icc 0 1 → volume A > 1 / 3 →
        ∃ x y z, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x * y = z :=
  green3_of_key_lemma key_lemma

/-- Explicit type-equivalence check verifying that `green_3` has the exact same statement as
upstream `_root_.Green3.green_3`. -/
example : @green_3 = @_root_.Green3.green_3 := rfl

end FormalConjecturesProofs.Green3
