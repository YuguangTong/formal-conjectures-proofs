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

public import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Helper Lemmas for `Nat.maxPrimeFac` (Erdős Problem 372)

This file provides reusable lemmas about `Nat.maxPrimeFac` (defined in
`FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac`), extending the upstream API with
upper-bound characterizations, divisibility monotonicity, product/power bounds, coprimality
distinctness, and smoothness helpers.
-/


@[expose] public section

namespace FormalConjecturesProofs.Erdos372

/-! ### Prime-divisor bounds and characterizations -/

/-- If `1 < n` and every prime divisor of `n` is at most `B`, then `n.maxPrimeFac ≤ B`. -/
theorem maxPrimeFac_le_of_forall_prime_dvd {n B : ℕ} (hn : 1 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) : Nat.maxPrimeFac n ≤ B :=
  h (Nat.maxPrimeFac n) (Nat.prime_maxPrimeFac_of_one_lt n hn) Nat.maxPrimeFac_dvd

/-- If `1 < n` and every prime divisor of `n` is strictly less than `B`, then
`n.maxPrimeFac < B`. -/
theorem maxPrimeFac_lt_of_forall_prime_dvd {n B : ℕ} (hn : 1 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p < B) : Nat.maxPrimeFac n < B :=
  h (Nat.maxPrimeFac n) (Nat.prime_maxPrimeFac_of_one_lt n hn) Nat.maxPrimeFac_dvd

/-- For `1 < n`, `n.maxPrimeFac ≤ B` iff every prime divisor of `n` is at most `B`. -/
theorem maxPrimeFac_le_iff {n B : ℕ} (hn : 1 < n) :
    Nat.maxPrimeFac n ≤ B ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B :=
  ⟨fun hB p hp hdvd => (Nat.le_maxPrimeFac (by omega) hp hdvd).trans hB,
    maxPrimeFac_le_of_forall_prime_dvd hn⟩

/-- For `1 < n`, `n.maxPrimeFac < B` iff every prime divisor of `n` is strictly less than `B`. -/
theorem maxPrimeFac_lt_iff {n B : ℕ} (hn : 1 < n) :
    Nat.maxPrimeFac n < B ↔ ∀ p : ℕ, p.Prime → p ∣ n → p < B :=
  ⟨fun hB p hp hdvd => lt_of_le_of_lt (Nat.le_maxPrimeFac (by omega) hp hdvd) hB,
    maxPrimeFac_lt_of_forall_prime_dvd hn⟩

/-- If `B < p` for some prime divisor `p` of a nonzero `n`, then `B < n.maxPrimeFac`. -/
theorem lt_maxPrimeFac_of_prime_dvd {n p B : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hdvd : p ∣ n) (hB : B < p) : B < Nat.maxPrimeFac n :=
  lt_of_lt_of_le hB (Nat.le_maxPrimeFac hn hp hdvd)

/-! ### Divisibility, products, and powers -/

/-- `Nat.maxPrimeFac` is monotone with respect to divisibility on positive naturals. -/
theorem maxPrimeFac_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    Nat.maxPrimeFac m ≤ Nat.maxPrimeFac n := by
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hn h
  rcases Nat.lt_or_ge 1 m with hm1 | hm1
  · exact Nat.le_maxPrimeFac hn (Nat.prime_maxPrimeFac_of_one_lt m hm1)
      (dvd_trans Nat.maxPrimeFac_dvd h)
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    rw [Nat.maxPrimeFac_one]
    rcases Nat.lt_or_ge 1 n with hn1 | hn1
    · exact (Nat.prime_maxPrimeFac_of_one_lt n hn1).one_lt.le
    · have hn_eq : n = 1 := by omega
      simp [hn_eq]

/-- Dividing out a divisor does not increase `Nat.maxPrimeFac`. -/
theorem maxPrimeFac_div_le {a b : ℕ} (ha : a ≠ 0) (h : b ∣ a) :
    Nat.maxPrimeFac (a / b) ≤ Nat.maxPrimeFac a :=
  maxPrimeFac_le_of_dvd ha (Nat.div_dvd_of_dvd h)

/-- Factoring out a nonzero divisor expresses `maxPrimeFac a` as a maximum. -/
theorem maxPrimeFac_eq_max_of_dvd {a b : ℕ} (ha : a ≠ 0) (h : b ∣ a) :
    Nat.maxPrimeFac a = max (Nat.maxPrimeFac b) (Nat.maxPrimeFac (a / b)) := by
  have hb : b ≠ 0 := ne_zero_of_dvd_ne_zero ha h
  have hab : a / b ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' h
    rw [h0, mul_zero] at this
    exact ha this.symm
  conv_lhs => rw [← Nat.mul_div_cancel' h]
  exact Nat.maxPrimeFac_mul hb hab

/-- Upper bound for the greatest prime factor of a product (holds for all `a, b : ℕ`). -/
theorem maxPrimeFac_mul_le {a b B : ℕ} (ha : Nat.maxPrimeFac a ≤ B)
    (hb : Nat.maxPrimeFac b ≤ B) : Nat.maxPrimeFac (a * b) ≤ B := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  rw [Nat.maxPrimeFac_mul ha0 hb0]
  exact max_le ha hb

/-- Strict upper bound for the greatest prime factor of a product (holds for all `a, b : ℕ`). -/
theorem maxPrimeFac_mul_lt {a b B : ℕ} (ha : Nat.maxPrimeFac a < B)
    (hb : Nat.maxPrimeFac b < B) : Nat.maxPrimeFac (a * b) < B := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using ha
  rcases eq_or_ne b 0 with rfl | hb0
  · simpa using hb
  rw [Nat.maxPrimeFac_mul ha0 hb0]
  exact max_lt ha hb

/-- The greatest prime factor of a positive prime power `p ^ k` is `p`. -/
theorem maxPrimeFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    Nat.maxPrimeFac (p ^ k) = p := by
  rw [Nat.maxPrimeFac_pow hk, hp.maxPrimeFac_eq_self]

/-- Upper bound for the greatest prime factor of a power `n ^ k` (including `k = 0`). -/
theorem maxPrimeFac_pow_le {n k B : ℕ} (hB : 1 ≤ B) (hn : Nat.maxPrimeFac n ≤ B) :
    Nat.maxPrimeFac (n ^ k) ≤ B := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hB
  · rwa [Nat.maxPrimeFac_pow hk]

/-- Strict upper bound for the greatest prime factor of a power `n ^ k` (including `k = 0`). -/
theorem maxPrimeFac_pow_lt {n k B : ℕ} (hB : 1 < B) (hn : Nat.maxPrimeFac n < B) :
    Nat.maxPrimeFac (n ^ k) < B := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hB
  · rwa [Nat.maxPrimeFac_pow hk]

/-- Upper bound for the greatest prime factor of a `Finset` product. -/
theorem maxPrimeFac_finset_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    {B : ℕ} (hB : 1 ≤ B) (hf : ∀ i ∈ s, Nat.maxPrimeFac (f i) ≤ B) :
    Nat.maxPrimeFac (∏ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact maxPrimeFac_mul_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Strict upper bound for the greatest prime factor of a `Finset` product. -/
theorem maxPrimeFac_finset_prod_lt {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    {B : ℕ} (hB : 1 < B) (hf : ∀ i ∈ s, Nat.maxPrimeFac (f i) < B) :
    Nat.maxPrimeFac (∏ i ∈ s, f i) < B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact maxPrimeFac_mul_lt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Coprimality and special values -/

/-- Coprime integers greater than `1` have distinct greatest prime factors. -/
theorem maxPrimeFac_ne_of_coprime {a b : ℕ} (ha : 1 < a) (hcop : a.Coprime b) :
    Nat.maxPrimeFac a ≠ Nat.maxPrimeFac b := by
  intro heq
  have hp : (Nat.maxPrimeFac a).Prime := Nat.prime_maxPrimeFac_of_one_lt a ha
  have hdvd_a : Nat.maxPrimeFac a ∣ a := Nat.maxPrimeFac_dvd
  have hdvd_b : Nat.maxPrimeFac a ∣ b := heq ▸ Nat.maxPrimeFac_dvd
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_a hdvd_b)

/-- Consecutive integers greater than `1` have distinct greatest prime factors. -/
theorem maxPrimeFac_ne_succ {n : ℕ} (hn : 1 < n) :
    Nat.maxPrimeFac n ≠ Nat.maxPrimeFac (n + 1) :=
  maxPrimeFac_ne_of_coprime hn (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))

/-- The greatest prime factor of `2 ^ k` (for `k ≠ 0`) is `2`. -/
theorem maxPrimeFac_two_pow {k : ℕ} (hk : k ≠ 0) : Nat.maxPrimeFac (2 ^ k) = 2 :=
  maxPrimeFac_prime_pow Nat.prime_two hk

/-- The greatest prime factor of `n!` is at most `n` for `1 ≤ n`. -/
theorem maxPrimeFac_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    Nat.maxPrimeFac n.factorial ≤ n := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp
  · apply maxPrimeFac_le_of_forall_prime_dvd
    · exact Nat.one_lt_factorial.mpr hn1
    · intro p hp hdvd
      exact (hp.dvd_factorial.mp hdvd)

/-! ### Part A: `m ^ 2 - 1` and `NotPeak` density -/

/-- For `2 ≤ m`, the greatest prime factor of `m ^ 2 - 1` is `max P(m - 1) P(m + 1)`. -/
theorem maxPrimeFac_sq_sub_one {m : ℕ} (hm : 2 ≤ m) :
    Nat.maxPrimeFac (m ^ 2 - 1) = max (Nat.maxPrimeFac (m - 1)) (Nat.maxPrimeFac (m + 1)) := by
  have hfac : m ^ 2 - 1 = (m - 1) * (m + 1) := by
    zify [show 1 ≤ m by omega, show 1 ≤ m ^ 2 by nlinarith]
    ring
  rw [hfac, Nat.maxPrimeFac_mul (by omega) (by omega)]

/-- For `2 ≤ m`, the greatest prime factor of `m ^ 2 - 1` is at most `m + 1`. -/
theorem maxPrimeFac_sq_sub_one_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.maxPrimeFac (m ^ 2 - 1) ≤ m + 1 := by
  rw [maxPrimeFac_sq_sub_one hm]
  exact max_le (Nat.maxPrimeFac_le.trans (by omega)) Nat.maxPrimeFac_le

/-- `m` is not a local peak of `Nat.maxPrimeFac`. -/
def NotPeak (m : ℕ) : Prop :=
  Nat.maxPrimeFac m < max (Nat.maxPrimeFac (m - 1)) (Nat.maxPrimeFac (m + 1))

instance : DecidablePred NotPeak := fun _ => inferInstanceAs (Decidable (_ < _))

/-- Among any two consecutive integers `m, m + 1` with `2 ≤ m`, at least one is `NotPeak`. -/
theorem notPeak_or_notPeak_succ {m : ℕ} (hm : 2 ≤ m) : NotPeak m ∨ NotPeak (m + 1) := by
  have hne : Nat.maxPrimeFac m ≠ Nat.maxPrimeFac (m + 1) := maxPrimeFac_ne_succ (by omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (lt_of_lt_of_le hlt (le_max_right _ _))
  · exact Or.inr (lt_of_lt_of_le hgt (by
      have : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
      rw [this]
      exact le_max_left _ _))

/-- At least `(X - 1) / 2` integers in `Finset.Icc 2 X` satisfy `NotPeak`. -/
theorem card_notPeak_ge (X : ℕ) :
    (X - 1) / 2 ≤ ((Finset.Icc 2 X).filter NotPeak).card := by
  let f : ℕ → ℕ := fun j => if NotPeak (2 * j + 2) then 2 * j + 2 else 2 * j + 3
  have hf_mem : ∀ j ∈ Finset.range ((X - 1) / 2), f j ∈ (Finset.Icc 2 X).filter NotPeak := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    by_cases h : NotPeak (2 * j + 2)
    · simp only [f, if_pos h]
      exact ⟨⟨by omega, by omega⟩, h⟩
    · simp only [f, if_neg h]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases notPeak_or_notPeak_succ (m := 2 * j + 2) (by omega) with h' | h'
      · exact absurd h' h
      · exact h'
  have hf_inj : Set.InjOn f (Finset.range ((X - 1) / 2)) := by
    intro i _ j _ hij
    dsimp only [f] at hij
    split_ifs at hij <;> omega
  simpa using Finset.card_le_card_of_injOn f hf_mem hf_inj

/-- If `2 ≤ m ≤ X`, `X + 1 < P(m ^ 2 - 2)`, and `NotPeak m`, then `n = m ^ 2 - 2` satisfies
`P(n) > P(n + 1) > P(n + 2)`. -/
theorem descending_of_bigQuad_of_notPeak {m X : ℕ} (hm : 2 ≤ m) (hmX : m ≤ X)
    (hbig : X + 1 < Nat.maxPrimeFac (m ^ 2 - 2)) (hnp : NotPeak m) :
    Nat.maxPrimeFac (m ^ 2 - 2) > Nat.maxPrimeFac (m ^ 2 - 2 + 1) ∧
      Nat.maxPrimeFac (m ^ 2 - 2 + 1) > Nat.maxPrimeFac (m ^ 2 - 2 + 2) := by
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have h1 : m ^ 2 - 2 + 1 = m ^ 2 - 1 := by omega
  have h2 : m ^ 2 - 2 + 2 = m ^ 2 := by omega
  rw [h1, h2]
  constructor
  · exact lt_of_le_of_lt ((maxPrimeFac_sq_sub_one_le hm).trans (by omega)) hbig
  · rw [Nat.maxPrimeFac_pow (by omega), maxPrimeFac_sq_sub_one hm]
    exact hnp

/-! ### Part B: The Dirichlet character `chi8` and elementary Mertens for `p ≡ ±1 (mod 8)` -/

/-- The quadratic Dirichlet character modulo `8`: `1` on `1, 7 (mod 8)`, `-1` on `3, 5 (mod 8)`,
and `0` on even integers. -/
def chi8 (n : ℕ) : ℝ :=
  match n % 8 with
  | 1 | 7 => 1
  | 3 | 5 => -1
  | _ => 0

theorem chi8_mod (n : ℕ) : chi8 (n % 8) = chi8 n := by
  simp [chi8]

theorem abs_chi8_le_one (n : ℕ) : |chi8 n| ≤ 1 := by
  rw [← chi8_mod]
  have h : n % 8 < 8 := Nat.mod_lt n (by omega)
  interval_cases (n % 8) <;> norm_num [chi8]

theorem chi8_mul (a b : ℕ) : chi8 (a * b) = chi8 a * chi8 b := by
  have hmod : (a * b) % 8 = ((a % 8) * (b % 8)) % 8 := Nat.mul_mod a b 8
  have h1 : chi8 (a * b) = chi8 ((a % 8) * (b % 8)) := by
    rw [← chi8_mod (a * b), hmod, chi8_mod]
  rw [h1, ← chi8_mod a, ← chi8_mod b]
  have ha : a % 8 < 8 := Nat.mod_lt a (by omega)
  have hb : b % 8 < 8 := Nat.mod_lt b (by omega)
  interval_cases (a % 8) <;> interval_cases (b % 8) <;> norm_num [chi8]

private theorem chi8_block_sum_zero (m : ℕ) :
    chi8 (m + 1) + chi8 (m + 2) + chi8 (m + 3) + chi8 (m + 4) +
      chi8 (m + 5) + chi8 (m + 6) + chi8 (m + 7) + chi8 (m + 8) = 0 := by
  have hmod : ∀ j : ℕ, chi8 (m + j) = chi8 (m % 8 + j) := fun j => by
    rw [← chi8_mod (m + j), ← chi8_mod (m % 8 + j)]
    congr 1
    omega
  simp only [hmod]
  have hm : m % 8 < 8 := Nat.mod_lt m (by omega)
  interval_cases (m % 8) <;> norm_num [chi8]

private theorem sum_chi8_add_eight (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 8), chi8 k = ∑ k ∈ Finset.Icc 1 m, chi8 k := by
  have h0 := chi8_block_sum_zero m
  have h1 : ∑ k ∈ Finset.Icc 1 (m + 1), chi8 k =
      (∑ k ∈ Finset.Icc 1 m, chi8 k) + chi8 (m + 1) :=
    Finset.sum_Icc_succ_top (by omega) chi8
  have h2 : ∑ k ∈ Finset.Icc 1 (m + 2), chi8 k =
      (∑ k ∈ Finset.Icc 1 (m + 1), chi8 k) + chi8 (m + 2) :=
    Finset.sum_Icc_succ_top (by omega) chi8
  have h3 : ∑ k ∈ Finset.Icc 1 (m + 3), chi8 k =
      (∑ k ∈ Finset.Icc 1 (m + 2), chi8 k) + chi8 (m + 3) :=
    Finset.sum_Icc_succ_top (by omega) chi8
  have h4 : ∑ k ∈ Finset.Icc 1 (m + 4), chi8 k =
      (∑ k ∈ Finset.Icc 1 (m + 3), chi8 k) + chi8 (m + 4) :=
    Finset.sum_Icc_succ_top (by omega) chi8
  have h5 : ∑ k ∈ Finset.Icc 1 (m + 5), chi8 k =
      (∑ k ∈ Finset.Icc 1 (m + 4), chi8 k) + chi8 (m + 5) :=
    Finset.sum_Icc_succ_top (by omega) chi8
  have h6 : ∑ k ∈ Finset.Icc 1 (m + 6), chi8 k =
      (∑ k ∈ Finset.Icc 1 (m + 5), chi8 k) + chi8 (m + 6) :=
    Finset.sum_Icc_succ_top (by omega) chi8
  have h7 : ∑ k ∈ Finset.Icc 1 (m + 7), chi8 k =
      (∑ k ∈ Finset.Icc 1 (m + 6), chi8 k) + chi8 (m + 7) :=
    Finset.sum_Icc_succ_top (by omega) chi8
  have h8 : ∑ k ∈ Finset.Icc 1 (m + 8), chi8 k =
      (∑ k ∈ Finset.Icc 1 (m + 7), chi8 k) + chi8 (m + 8) :=
    Finset.sum_Icc_succ_top (by omega) chi8
  linarith

private theorem sum_chi8_eq_mod (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, chi8 k = ∑ k ∈ Finset.Icc 1 (N % 8), chi8 k := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h : N < 8
    · rw [Nat.mod_eq_of_lt h]
    · have hN : N = (N - 8) + 8 := by omega
      have hmod : (N - 8) % 8 = N % 8 := by omega
      conv_lhs => rw [hN]
      rw [sum_chi8_add_eight, ih (N - 8) (by omega), hmod]

/-- The partial sums of `chi8` over `Finset.Icc 1 N` have absolute value at most `1`. -/
theorem abs_sum_chi8_le_one (N : ℕ) : |∑ k ∈ Finset.Icc 1 N, chi8 k| ≤ 1 := by
  rw [sum_chi8_eq_mod]
  have h : N % 8 < 8 := Nat.mod_lt N (by omega)
  interval_cases (N % 8) <;> simp [Finset.sum_Icc_succ_top, chi8]

private theorem abs_sum_chi8_Icc_le_two {a b : ℕ} (ha : 1 ≤ a) :
    |∑ k ∈ Finset.Icc a b, chi8 k| ≤ 2 := by
  rcases lt_or_ge b a with hba | hab
  · have : Finset.Icc a b = ∅ := Finset.Icc_eq_empty_of_lt hba
    simp [this]
  · have hsplit : ∑ k ∈ Finset.Icc 1 b, chi8 k =
        (∑ k ∈ Finset.Icc 1 (a - 1), chi8 k) + ∑ k ∈ Finset.Icc a b, chi8 k := by
      have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : Finset.Icc 1 (a - 1) ∪ Finset.Icc a b = Finset.Icc 1 b := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    have hsub : ∑ k ∈ Finset.Icc a b, chi8 k =
        (∑ k ∈ Finset.Icc 1 b, chi8 k) - ∑ k ∈ Finset.Icc 1 (a - 1), chi8 k := by linarith
    rw [hsub]
    calc |(∑ k ∈ Finset.Icc 1 b, chi8 k) - ∑ k ∈ Finset.Icc 1 (a - 1), chi8 k|
        ≤ |∑ k ∈ Finset.Icc 1 b, chi8 k| + |∑ k ∈ Finset.Icc 1 (a - 1), chi8 k| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_sum_chi8_le_one b) (abs_sum_chi8_le_one (a - 1))
      _ = 2 := by norm_num

private theorem sum_chi8_mul_abel {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a b, chi8 k * f k =
      (∑ j ∈ Finset.Icc a b, chi8 j) * f b +
        ∑ k ∈ Finset.Ico a b, (∑ j ∈ Finset.Icc a k, chi8 j) * (f k - f (k + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hab]
    have hS : ∑ j ∈ Finset.Icc a (b + 1), chi8 j =
        (∑ j ∈ Finset.Icc a b, chi8 j) + chi8 (b + 1) :=
      Finset.sum_Icc_succ_top (by omega) chi8
    rw [hS]
    ring

private theorem sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

/-- Finite Abel summation bound for `chi8` weighted by a nonnegative decreasing function `f`. -/
theorem abs_sum_chi8_mul_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (f : ℕ → ℝ)
    (hf_nonneg : ∀ k ∈ Finset.Icc a b, 0 ≤ f k)
    (hf_anti : ∀ k, a ≤ k → k + 1 ≤ b → f (k + 1) ≤ f k) :
    |∑ k ∈ Finset.Icc a b, chi8 k * f k| ≤ 2 * f a := by
  rw [sum_chi8_mul_abel hab f]
  have hfb : 0 ≤ f b := hf_nonneg b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
  calc |(∑ j ∈ Finset.Icc a b, chi8 j) * f b +
          ∑ k ∈ Finset.Ico a b, (∑ j ∈ Finset.Icc a k, chi8 j) * (f k - f (k + 1))|
      ≤ |(∑ j ∈ Finset.Icc a b, chi8 j) * f b| +
          |∑ k ∈ Finset.Ico a b, (∑ j ∈ Finset.Icc a k, chi8 j) * (f k - f (k + 1))| :=
        abs_add_le _ _
    _ ≤ 2 * f b +
          ∑ k ∈ Finset.Ico a b, |(∑ j ∈ Finset.Icc a k, chi8 j) * (f k - f (k + 1))| := by
        gcongr
        · rw [abs_mul, abs_of_nonneg hfb]
          exact mul_le_mul_of_nonneg_right (abs_sum_chi8_Icc_le_two ha) hfb
        · exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 2 * f b + ∑ k ∈ Finset.Ico a b, 2 * (f k - f (k + 1)) := by
        gcongr with k hk
        rw [Finset.mem_Ico] at hk
        have hdiff : 0 ≤ f k - f (k + 1) := sub_nonneg.mpr (hf_anti k hk.1 (by omega))
        rw [abs_mul, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_right (abs_sum_chi8_Icc_le_two ha) hdiff
    _ = 2 * f b + 2 * ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) := by
        rw [Finset.mul_sum]
    _ = 2 * f a := by
        rw [sum_Ico_sub_succ hab f]
        ring

/-- Every partial sum `∑_{k=1}^N chi8 k / k` for `N ≥ 1` is at least `1 / 3`. -/
theorem sum_chi8_div_ge_one_third {N : ℕ} (hN : 1 ≤ N) :
    (1 : ℝ) / 3 ≤ ∑ k ∈ Finset.Icc 1 N, chi8 k / (k : ℝ) := by
  by_cases h7 : N ≤ 7
  · interval_cases N <;> simp [Finset.sum_Icc_succ_top, chi8] <;> norm_num
  · have h8 : 8 ≤ N := by omega
    have hsplit : ∑ k ∈ Finset.Icc 1 N, chi8 k / (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 7, chi8 k / (k : ℝ)) +
          ∑ k ∈ Finset.Icc 8 N, chi8 k / (k : ℝ) := by
      have hdisj : Disjoint (Finset.Icc 1 7) (Finset.Icc 8 N) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : Finset.Icc 1 7 ∪ Finset.Icc 8 N = Finset.Icc 1 N := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← Finset.sum_union hdisj, hunion]
    have hhead : ∑ k ∈ Finset.Icc 1 7, chi8 k / (k : ℝ) = 64 / 105 := by
      simp [Finset.sum_Icc_succ_top, chi8]; norm_num
    have htail : |∑ k ∈ Finset.Icc 8 N, chi8 k / (k : ℝ)| ≤ 1 / 4 := by
      have hmul : ∑ k ∈ Finset.Icc 8 N, chi8 k / (k : ℝ) =
          ∑ k ∈ Finset.Icc 8 N, chi8 k * ((k : ℝ)⁻¹) := by
        simp [div_eq_mul_inv]
      rw [hmul]
      have hle := abs_sum_chi8_mul_le (a := 8) (b := N) (by omega) h8 (fun k => (k : ℝ)⁻¹)
        (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg k))
        (fun k hk _ => inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ k))
      calc |∑ k ∈ Finset.Icc 8 N, chi8 k * (k : ℝ)⁻¹|
          ≤ 2 * (8 : ℝ)⁻¹ := hle
        _ = 1 / 4 := by norm_num
    have htail_ge : -(1 / 4 : ℝ) ≤ ∑ k ∈ Finset.Icc 8 N, chi8 k / (k : ℝ) :=
      neg_le_of_abs_le htail
    linarith

/-- Every partial sum `∑_{k=1}^N chi8 k / k` has absolute value at most `2`. -/
theorem abs_sum_chi8_div_le_two (N : ℕ) :
    |∑ k ∈ Finset.Icc 1 N, chi8 k / (k : ℝ)| ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hmul : ∑ k ∈ Finset.Icc 1 N, chi8 k / (k : ℝ) =
        ∑ k ∈ Finset.Icc 1 N, chi8 k * ((k : ℝ)⁻¹) := by
      simp [div_eq_mul_inv]
    rw [hmul]
    have hle := abs_sum_chi8_mul_le (a := 1) (b := N) le_rfl (by omega) (fun k => (k : ℝ)⁻¹)
      (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg k))
      (fun k hk _ => inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ k))
    simpa using hle

/-- Double-sum swap for Dirichlet hyperbola `d * k ≤ X`. -/
private theorem sum_Icc_sum_Icc_div_eq_sum_divisors (X : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / d), g d k =
      ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, g d (n / d) := by
  have hL : ∑ d ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / d), g d k =
      ∑ p ∈ (Finset.Icc 1 X).sigma (fun d => Finset.Icc 1 (X / d)), g p.1 p.2 :=
    (Finset.sum_sigma (Finset.Icc 1 X) (fun d => Finset.Icc 1 (X / d)) (fun p => g p.1 p.2)).symm
  have hR : ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, g d (n / d) =
      ∑ q ∈ (Finset.Icc 1 X).sigma (fun n => n.divisors), g q.2 (q.1 / q.2) :=
    (Finset.sum_sigma (Finset.Icc 1 X) (fun n => n.divisors) (fun q => g q.2 (q.1 / q.2))).symm
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun q => ⟨q.2, q.1 / q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, k⟩ hdk
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hdk
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    have hdk_pos : 1 ≤ d * k := Nat.mul_pos (by omega) (by omega)
    have hdk_le : d * k ≤ X := (Nat.mul_le_mul_left d hdk.2.2).trans (Nat.mul_div_le X d)
    exact ⟨⟨hdk_pos, hdk_le⟩, dvd_mul_right d k, by omega⟩
  · rintro ⟨n, d⟩ hnd
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hnd
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hnd.2.1 (by omega)
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hnd.2.1
    have hq_pos : 1 ≤ n / d := Nat.div_pos hd_le hd_pos
    have hq_le : n / d ≤ X / d := Nat.div_le_div_right hnd.1.2
    exact ⟨⟨hd_pos, hd_le.trans hnd.1.2⟩, hq_pos, hq_le⟩
  · rintro ⟨d, k⟩ hdk
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hdk
    simp [Nat.mul_div_cancel_left k (by omega : 0 < d)]
  · rintro ⟨n, d⟩ hnd
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hnd
    ext
    · exact Nat.mul_div_cancel' hnd.2.1
    · rfl
  · rintro ⟨d, k⟩ hdk
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hdk
    rw [Nat.mul_div_cancel_left k (by omega : 0 < d)]

/-- Elementary Mertens upper bound for `∑_{d=1}^X Λ(d) / d`. -/
theorem sum_vonMangoldt_div_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
      Real.log X + (Real.log 4 + 4) := by
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hswap : ∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d * ((X / d : ℕ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, Real.log n := by
    have h1 := sum_Icc_sum_Icc_div_eq_sum_divisors X (fun d _ => ArithmeticFunction.vonMangoldt d)
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      ArithmeticFunction.vonMangoldt_sum] at h1
    simpa [mul_comm] using h1
  have hlog_le : ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ) ≤ (X : ℝ) * Real.log X := by
    calc ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ)
        ≤ ∑ _n ∈ Finset.Icc 1 X, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hn.2)
      _ = (X : ℝ) * Real.log X := by simp
  have hfloor :
      (X : ℝ) * (∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      ∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d ≤
      ∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d * ((X / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hL : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    have hdiv : (X : ℝ) / d - 1 ≤ ((X / d : ℕ) : ℝ) := by
      have hlt : X < d * (X / d + 1) := by
        have := Nat.lt_div_mul_add (a := X) (b := d) (by omega)
        linarith [Nat.mul_comm d (X / d + 1)]
      have hltR : (X : ℝ) < (d : ℝ) * (((X / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
      linarith
    calc (X : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
            ArithmeticFunction.vonMangoldt d
        = ArithmeticFunction.vonMangoldt d * ((X : ℝ) / d - 1) := by ring
      _ ≤ ArithmeticFunction.vonMangoldt d * ((X / d : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hdiv hL
  have hpsi : ∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d ≤
      (Real.log 4 + 4) * (X : ℝ) := by
    have hpsi_eq : Chebyshev.psi (X : ℝ) =
        ∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      rfl
    rw [← hpsi_eq]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
  have hmain :
      (X : ℝ) * (∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
      (X : ℝ) * (Real.log X + (Real.log 4 + 4)) := by
    linarith
  exact le_of_mul_le_mul_left hmain hXpos

private theorem log_div_self_anti {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hbase : (1 + 1 / (n : ℝ)) ^ n ≤ (n : ℝ) := by
    have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    have h3 : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h5 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow : ((n + 1 : ℕ) : ℝ) ^ n ≤ (n : ℝ) ^ (n + 1) := by
    have heq : 1 + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      push_cast
      field_simp
    rw [heq, div_pow, div_le_iff₀ (pow_pos hnpos n)] at hbase
    simpa [pow_succ'] using hbase
  have hlog : Real.log (((n + 1 : ℕ) : ℝ) ^ n) ≤ Real.log ((n : ℝ) ^ (n + 1)) :=
    Real.log_le_log (pow_pos hn1pos n) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_le_div_iff₀ hn1pos hnpos]
  push_cast at hlog ⊢
  linarith

/-- Uniform bound on `|∑_{d=1}^X chi8 d * Λ(d) / d|`. -/
theorem abs_sum_chi8_vonMangoldt_div_le (X : ℕ) (hX : 1 ≤ X) :
    |∑ d ∈ Finset.Icc 1 X, chi8 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)| ≤
      3 * (2 + 2 * (Real.log 4 + 4)) := by
  set L : ℝ := ∑ k ∈ Finset.Icc 1 X, chi8 k / (k : ℝ)
  set S : ℝ := ∑ d ∈ Finset.Icc 1 X, chi8 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)
  have hL : (1 : ℝ) / 3 ≤ L := sum_chi8_div_ge_one_third hX
  have hLpos : 0 < L := by linarith
  -- Expand S * L by splitting the inner sum at X / d
  set T₁ : ℝ := ∑ d ∈ Finset.Icc 1 X,
    ∑ k ∈ Finset.Icc 1 (X / d), (chi8 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
      (chi8 k / (k : ℝ))
  set T₂ : ℝ := ∑ d ∈ Finset.Icc 1 X,
    (chi8 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
      ∑ k ∈ Finset.Icc (X / d + 1) X, chi8 k / (k : ℝ)
  have hSL : S * L = T₁ + T₂ := by
    simp only [S, L, T₁, T₂, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [← Finset.mul_sum, ← mul_add]
    congr 1
    have hdisj : Disjoint (Finset.Icc 1 (X / d)) (Finset.Icc (X / d + 1) X) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc 1 (X / d) ∪ Finset.Icc (X / d + 1) X = Finset.Icc 1 X := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      have hdiv_le : X / d ≤ X := Nat.div_le_self X d
      have hdiv_pos : 1 ≤ X / d := Nat.div_pos hd.2 (by omega)
      omega
    rw [← Finset.sum_union hdisj, hunion]
  -- Bound |T₁| ≤ 2
  have hT₁_eq : T₁ = ∑ n ∈ Finset.Icc 1 X, chi8 n * (Real.log (n : ℝ) / (n : ℝ)) := by
    have hswap := sum_Icc_sum_Icc_div_eq_sum_divisors X
      (fun d k => (chi8 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (chi8 k / (k : ℝ)))
    dsimp only [T₁]
    rw [hswap]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hinner : ∑ d ∈ n.divisors,
        (chi8 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
          (chi8 (n / d) / ((n / d : ℕ) : ℝ)) =
        chi8 n / (n : ℝ) * ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Nat.mem_divisors] at hd
      have hmul_nat : d * (n / d) = n := Nat.mul_div_cancel' hd.1
      have hmul_real : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul_nat
      have hchi : chi8 d * chi8 (n / d) = chi8 n := by rw [← chi8_mul, hmul_nat]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero hd.2 hd.1)
      have hq0 : ((n / d : ℕ) : ℝ) ≠ 0 := by
        intro hq
        rw [hq, mul_zero] at hmul_real
        exact Nat.cast_ne_zero.mpr hd.2 hmul_real.symm
      rw [← hmul_real, ← hchi]
      field_simp
    rw [hinner, ArithmeticFunction.vonMangoldt_sum]
    ring
  have hT₁ : |T₁| ≤ 2 := by
    rw [hT₁_eq]
    by_cases hX3 : X < 3
    · interval_cases X <;> simp [Finset.sum_Icc_succ_top, chi8]
    · have hsplit : ∑ n ∈ Finset.Icc 1 X, chi8 n * (Real.log (n : ℝ) / (n : ℝ)) =
          ∑ n ∈ Finset.Icc 3 X, chi8 n * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hdisj : Disjoint (Finset.Icc 1 2) (Finset.Icc 3 X) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_Icc] at hx1 hx2
          omega
        have hunion : Finset.Icc 1 2 ∪ Finset.Icc 3 X = Finset.Icc 1 X := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [← hunion, Finset.sum_union hdisj]
        have h12 : ∑ n ∈ Finset.Icc 1 2, chi8 n * (Real.log (n : ℝ) / (n : ℝ)) = 0 := by
          simp [Finset.sum_Icc_succ_top, chi8]
        rw [h12, zero_add]
      rw [hsplit]
      have habel := abs_sum_chi8_mul_le (a := 3) (b := X) (by omega) (by omega)
        (fun n => Real.log (n : ℝ) / (n : ℝ))
        (fun n hn => by
          rw [Finset.mem_Icc] at hn
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
            (Nat.cast_nonneg n))
        (fun n hn _ => log_div_self_anti hn)
      have hlog3 : Real.log (3 : ℝ) / 3 ≤ 1 := by
        rw [div_le_one (by norm_num : (0 : ℝ) < 3)]
        have : Real.log (3 : ℝ) ≤ (3 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        linarith
      calc |∑ n ∈ Finset.Icc 3 X, chi8 n * (Real.log (n : ℝ) / (n : ℝ))|
          ≤ 2 * (Real.log (3 : ℝ) / (3 : ℝ)) := by simpa using habel
        _ ≤ 2 * 1 := by linarith
        _ = 2 := by norm_num
  -- Bound |T₂| ≤ 2 * (Real.log 4 + 4)
  have hT₂ : |T₂| ≤ 2 * (Real.log 4 + 4) := by
    have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
    calc |T₂|
        ≤ ∑ d ∈ Finset.Icc 1 X,
            |(chi8 d * ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
              ∑ k ∈ Finset.Icc (X / d + 1) X, chi8 k / (k : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 X,
            (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (2 * (d : ℝ) / (X : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
          have hL_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt d :=
            ArithmeticFunction.vonMangoldt_nonneg
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hL_nonneg, abs_of_pos hdpos]
          have h1 : |chi8 d| * ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
              ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
            gcongr
            calc |chi8 d| * ArithmeticFunction.vonMangoldt d
                ≤ 1 * ArithmeticFunction.vonMangoldt d :=
                  mul_le_mul_of_nonneg_right (abs_chi8_le_one d) hL_nonneg
              _ = ArithmeticFunction.vonMangoldt d := one_mul _
          have h2 : |∑ k ∈ Finset.Icc (X / d + 1) X, chi8 k / (k : ℝ)| ≤
              2 * (d : ℝ) / (X : ℝ) := by
            rcases lt_or_ge X (X / d + 1) with hlt | hle
            · rw [Finset.Icc_eq_empty_of_lt hlt]
              simp only [Finset.sum_empty, abs_zero]
              positivity
            · have hmul : ∑ k ∈ Finset.Icc (X / d + 1) X, chi8 k / (k : ℝ) =
                  ∑ k ∈ Finset.Icc (X / d + 1) X, chi8 k * (k : ℝ)⁻¹ := by
                simp [div_eq_mul_inv]
              rw [hmul]
              have habel := abs_sum_chi8_mul_le (a := X / d + 1) (b := X) (Nat.succ_pos _) hle
                (fun k => (k : ℝ)⁻¹)
                (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg k))
                (fun k hk _ => inv_anti₀
                  (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) hk))
                  (by exact_mod_cast Nat.le_succ k))
              have hlt_nat : X < d * (X / d + 1) := by
                have := Nat.lt_div_mul_add (a := X) (b := d) (by omega)
                linarith [Nat.mul_comm d (X / d + 1)]
              have hlt_real : (X : ℝ) < (d : ℝ) * ((X / d + 1 : ℕ) : ℝ) := by
                exact_mod_cast hlt_nat
              have hpos_q : (0 : ℝ) < ((X / d + 1 : ℕ) : ℝ) :=
                Nat.cast_pos.mpr (Nat.succ_pos _)
              calc |∑ k ∈ Finset.Icc (X / d + 1) X, chi8 k * (k : ℝ)⁻¹|
                  ≤ 2 * ((X / d + 1 : ℕ) : ℝ)⁻¹ := habel
                _ ≤ 2 * (d : ℝ) / (X : ℝ) := by
                    rw [mul_inv_le_iff₀ hpos_q, div_mul_eq_mul_div, le_div_iff₀ hXpos]
                    linarith
          exact mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg hL_nonneg hdpos.le)
      _ = (2 / (X : ℝ)) * ∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
      _ ≤ (2 / (X : ℝ)) * ((Real.log 4 + 4) * (X : ℝ)) := by
          gcongr
          have hpsi_eq : Chebyshev.psi (X : ℝ) =
              ∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d := by
            rw [Chebyshev.psi, Nat.floor_natCast]; rfl
          rw [← hpsi_eq]
          exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
      _ = 2 * (Real.log 4 + 4) := by field_simp
  -- Combine |S * L| ≤ |T₁| + |T₂| with L ≥ 1/3
  have hprod : |S| * L ≤ 2 + 2 * (Real.log 4 + 4) := by
    calc |S| * L = |S * L| := by rw [abs_mul, abs_of_pos hLpos]
      _ = |T₁ + T₂| := by rw [hSL]
      _ ≤ |T₁| + |T₂| := abs_add_le T₁ T₂
      _ ≤ 2 + 2 * (Real.log 4 + 4) := add_le_add hT₁ hT₂
  have h13 : |S| * (1 / 3 : ℝ) ≤ |S| * L := mul_le_mul_of_nonneg_left hL (abs_nonneg S)
  linarith

/-- Elementary Mertens upper bound for primes `p ≡ ±1 (mod 8)`. -/
theorem mertens_chi8_upper (X : ℕ) (hX : 2 ≤ X) :
    ∑ p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 7)),
      2 * Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log X + (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4))) := by
  have hsub : ∑ p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 7)),
      2 * Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 X, (1 + chi8 d) * ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    calc ∑ p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 7)),
            2 * Real.log (p : ℝ) / (p : ℝ)
        = ∑ p ∈ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 7)),
            (1 + chi8 p) * ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_filter] at hp
          have hchi : chi8 p = 1 := by
            rcases hp.2.2 with h | h <;> simp [chi8, h]
          rw [hchi, ArithmeticFunction.vonMangoldt_apply_prime hp.2.1]
          norm_num
      _ ≤ ∑ d ∈ Finset.Icc 1 X,
            (1 + chi8 d) * ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => ?_
          have h1 : 0 ≤ 1 + chi8 d := by linarith [neg_le_of_abs_le (abs_chi8_le_one d)]
          exact div_nonneg (mul_nonneg h1 ArithmeticFunction.vonMangoldt_nonneg)
            (Nat.cast_nonneg d)
  have hsplit :
      ∑ d ∈ Finset.Icc 1 X, (1 + chi8 d) * ArithmeticFunction.vonMangoldt d / (d : ℝ) =
      (∑ d ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt d / (d : ℝ)) +
        ∑ d ∈ Finset.Icc 1 X, chi8 d * ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have h1 := sum_vonMangoldt_div_le X (by omega)
  have h2 := le_of_abs_le (abs_sum_chi8_vonMangoldt_div_le X (by omega))
  linarith

/-! ### Part C: Roots of `m ^ 2 ≡ 2 (mod n)` (`nu2`) and residue-class counting -/

/-- Number of solutions `r ∈ {0, ..., n - 1}` to `r ^ 2 ≡ 2 (mod n)`. -/
def nu2 (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun r : ℕ => (r : ZMod n) ^ 2 = 2)).card

theorem nu2_zero : nu2 0 = 0 := by simp [nu2]
theorem nu2_one : nu2 1 = 1 := by decide
theorem nu2_two : nu2 2 = 1 := by decide
theorem nu2_four : nu2 4 = 0 := by decide

private theorem nu2_eq_card_filter_zmod {n : ℕ} [NeZero n] :
    nu2 n = (Finset.univ.filter (fun x : ZMod n => x ^ 2 = 2)).card := by
  unfold nu2
  refine Finset.card_nbij' (fun r : ℕ => (r : ZMod n)) (fun x : ZMod n => x.val) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    simp [hr.2]
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, ZMod.natCast_zmod_val]
    exact ⟨ZMod.val_lt x, hx⟩
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    exact ZMod.val_natCast_of_lt hr.1
  · intro x _
    exact ZMod.natCast_zmod_val x

private theorem nu2_eq_card_subtype {n : ℕ} [NeZero n] :
    nu2 n = Fintype.card {x : ZMod n // x ^ 2 = 2} := by
  rw [nu2_eq_card_filter_zmod, Fintype.card_subtype]

/-- `nu2` is multiplicative on coprime moduli (by the Chinese Remainder Theorem). -/
theorem nu2_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    nu2 (a * b) = nu2 a * nu2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [nu2_zero]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [nu2_zero]
  have : NeZero a := ⟨ha⟩
  have : NeZero b := ⟨hb⟩
  have : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  rw [nu2_eq_card_subtype, nu2_eq_card_subtype, nu2_eq_card_subtype, ← Fintype.card_prod]
  let e := ZMod.chineseRemainder hab
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ =>
        (⟨(e x).1, by
            have h := congr_arg (fun z : ZMod a × ZMod b => z.1) (map_pow e x 2)
            simpa [hx, map_ofNat] using h.symm⟩,
         ⟨(e x).2, by
            have h := congr_arg (fun z : ZMod a × ZMod b => z.2) (map_pow e x 2)
            simpa [hx, map_ofNat] using h.symm⟩)
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ =>
        ⟨e.symm (x, y), by
          apply e.injective
          rw [map_pow, e.apply_symm_apply, map_ofNat]
          ext <;> simp [hx, hy]⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨⟨x, _⟩, ⟨y, _⟩⟩ => by ext <;> simp }

/-- For an odd prime `p` and `k ≥ 1`, there are at most `2` roots of `x ^ 2 ≡ 2 (mod p ^ k)`. -/
theorem nu2_prime_pow_le_two {p k : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hk : 1 ≤ k) :
    nu2 (p ^ k) ≤ 2 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [nu2_eq_card_filter_zmod]
  set s : Finset (ZMod (p ^ k)) := Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 = 2)
  rcases s.eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · simp [hempty]
  · have hx₀_sq : x₀ ^ 2 = 2 := (Finset.mem_filter.mp hx₀).2
    have hsub : s ⊆ {x₀, -x₀} := by
      intro x hx
      have hx_sq : x ^ 2 = 2 := (Finset.mem_filter.mp hx).2
      have hdiff_zero :
          ((((x.val : ℤ) - (x₀.val : ℤ)) * ((x.val : ℤ) + (x₀.val : ℤ)) : ℤ) :
          ZMod (p ^ k)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        calc (x - x₀) * (x + x₀) = x ^ 2 - x₀ ^ 2 := by ring
          _ = 2 - 2 := by rw [hx_sq, hx₀_sq]
          _ = 0 := sub_self 2
      have hdvd_prod : ((p ^ k : ℕ) : ℤ) ∣
          ((x.val : ℤ) - (x₀.val : ℤ)) * ((x.val : ℤ) + (x₀.val : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiff_zero
      have hx₀_dvd : ((p ^ k : ℕ) : ℤ) ∣ (x₀.val : ℤ) ^ 2 - 2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hx₀_sq, sub_self]
      have hp_dvd_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
        push_cast
        exact dvd_pow_self (p : ℤ) (by omega)
      have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hnot_both : ¬ ((p : ℤ) ∣ (x.val : ℤ) - (x₀.val : ℤ) ∧
          (p : ℤ) ∣ (x.val : ℤ) + (x₀.val : ℤ)) := by
        rintro ⟨h1, h2⟩
        have h2x₀ : (p : ℤ) ∣ 2 * (x₀.val : ℤ) := by
          have : 2 * (x₀.val : ℤ) =
              ((x.val : ℤ) + (x₀.val : ℤ)) - ((x.val : ℤ) - (x₀.val : ℤ)) := by
            ring
          rw [this]
          exact dvd_sub h2 h1
        have hp_not_dvd_two : ¬ ((p : ℤ) ∣ 2) := by
          intro h2'
          have h2nat : p ∣ 2 := Int.ofNat_dvd.mp h2'
          have : p ≤ 2 := Nat.le_of_dvd (by omega) h2nat
          have := hp.two_le
          omega
        rcases hp_prime_int.dvd_or_dvd h2x₀ with hp2 | hpx₀
        · exact hp_not_dvd_two hp2
        · have hp_sq : (p : ℤ) ∣ (x₀.val : ℤ) ^ 2 :=
            dvd_trans hpx₀ (dvd_pow_self _ (by omega))
          have hp_sub : (p : ℤ) ∣ (x₀.val : ℤ) ^ 2 - 2 := dvd_trans hp_dvd_pk hx₀_dvd
          have hp2' : (p : ℤ) ∣ 2 := by
            have : (2 : ℤ) = (x₀.val : ℤ) ^ 2 - ((x₀.val : ℤ) ^ 2 - 2) := by ring
            rw [this]
            exact dvd_sub hp_sq hp_sub
          exact hp_not_dvd_two hp2'
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : (p : ℤ) ∣ (x.val : ℤ) - (x₀.val : ℤ)
      · have h2 : ¬ ((p : ℤ) ∣ (x.val : ℤ) + (x₀.val : ℤ)) :=
          fun h2 => hnot_both ⟨h1, h2⟩
        have hcop : IsCoprime (p : ℤ) ((x.val : ℤ) + (x₀.val : ℤ)) :=
          (hp_prime_int.irreducible.coprime_iff_not_dvd).mpr h2
        have hcop_pow : IsCoprime ((p ^ k : ℕ) : ℤ) ((x.val : ℤ) + (x₀.val : ℤ)) := by
          push_cast; exact hcop.pow_left
        have hdvd_sub : ((p ^ k : ℕ) : ℤ) ∣ (x.val : ℤ) - (x₀.val : ℤ) :=
          hcop_pow.dvd_of_dvd_mul_right hdvd_prod
        have hzero : ((((x.val : ℤ) - (x₀.val : ℤ)) : ℤ) : ZMod (p ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_sub
        push_cast at hzero
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hzero
        exact Or.inl hzero
      · have hcop : IsCoprime (p : ℤ) ((x.val : ℤ) - (x₀.val : ℤ)) :=
          (hp_prime_int.irreducible.coprime_iff_not_dvd).mpr h1
        have hcop_pow : IsCoprime ((p ^ k : ℕ) : ℤ) ((x.val : ℤ) - (x₀.val : ℤ)) := by
          push_cast; exact hcop.pow_left
        have hdvd_add : ((p ^ k : ℕ) : ℤ) ∣ (x.val : ℤ) + (x₀.val : ℤ) :=
          hcop_pow.dvd_of_dvd_mul_left hdvd_prod
        have hzero : ((((x.val : ℤ) + (x₀.val : ℤ)) : ℤ) : ZMod (p ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_add
        push_cast at hzero
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg] at hzero
        exact Or.inr hzero
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- For `k ≥ 2`, `x ^ 2 ≡ 2 (mod 2 ^ k)` has no solutions. -/
theorem nu2_two_pow_eq_zero {k : ℕ} (hk : 2 ≤ k) : nu2 (2 ^ k) = 0 := by
  unfold nu2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hr
  have hzero : ((((r : ℤ) ^ 2 - 2) : ℤ) : ZMod (2 ^ k)) = 0 := by
    push_cast; rw [hr, sub_self]
  have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 - 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have h4dvd : (4 : ℤ) ∣ (r : ℤ) ^ 2 - 2 := by
    refine dvd_trans ?_ hdvd
    have : 4 ∣ 2 ^ k := by
      have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
      simpa using this
    exact_mod_cast this
  obtain ⟨q, hq⟩ := h4dvd
  have hsq_mod : ((r : ℤ) ^ 2) % 4 = ((r : ℤ) % 4) ^ 2 % 4 := by
    rw [sq, sq, Int.mul_emod]
  have hmod2 : ((r : ℤ) ^ 2) % 4 = 2 := by omega
  have hmod4 : (r : ℤ) % 4 = 0 ∨ (r : ℤ) % 4 = 1 ∨
      (r : ℤ) % 4 = 2 ∨ (r : ℤ) % 4 = 3 := by omega
  rcases hmod4 with h | h | h | h <;> rw [h] at hsq_mod <;> norm_num at hsq_mod <;> omega

/-- For a prime `p ≡ 3, 5 (mod 8)`, `2` is a quadratic non-residue mod `p`, so `nu2 p = 0`. -/
theorem nu2_prime_eq_zero {p : ℕ} (hp : p.Prime) (h : p % 8 = 3 ∨ p % 8 = 5) :
    nu2 p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hnsq : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  unfold nu2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r _ hr
  exact hnsq ⟨(r : ZMod p), by rw [← sq, hr]⟩

/-- For a prime `p ≡ 1, 7 (mod 8)`, `2` is a quadratic residue mod `p`, so `nu2 p = 2`. -/
theorem nu2_prime_eq_two {p : ℕ} (hp : p.Prime) (h : p % 8 = 1 ∨ p % 8 = 7) :
    nu2 p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr h
  obtain ⟨x, hx⟩ := hsq
  have hx_sq : x ^ 2 = 2 := by rw [sq, ← hx]
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) this
    have := hp.two_le
    omega
  have hx_ne_neg : x ≠ -x := by
    intro heq
    have h2x : (2 : ZMod p) * x = 0 := by
      calc (2 : ZMod p) * x = x + x := two_mul x
        _ = x + -x := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel x
    rcases mul_eq_zero.mp h2x with h20 | hx0
    · exact htwo_ne h20
    · rw [hx0, zero_mul] at hx
      exact htwo_ne hx
  rw [nu2_eq_card_filter_zmod]
  have hset : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 2) = {x, -x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← hx_sq, sq_eq_sq_iff_eq_or_eq_neg]
  rw [hset, Finset.card_pair hx_ne_neg]

/-- For every `n ≥ 1`, `nu2 n ≤ 2 ^ n.primeFactors.card`. -/
theorem nu2_le_two_pow_card_primeFactors (n : ℕ) (hn : 1 ≤ n) :
    nu2 n ≤ 2 ^ n.primeFactors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [nu2_one]
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton, pow_one]
    by_cases hp2 : p = 2
    · subst hp2
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
      · simp [nu2_two]
      · rw [nu2_two_pow_eq_zero hk2]; omega
    · exact nu2_prime_pow_le_two hp hp2 hk
  | coprime a b ha hb hcop iha ihb =>
    rw [nu2_mul_of_coprime hcop, Nat.primeFactors_mul (by omega) (by omega),
      Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]
    exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

private theorem card_range_mod_bounds (X n r : ℕ) (hn : 0 < n) (hr : r < n) :
    X / n ≤ ((Finset.range X).filter (fun m => m % n = r)).card ∧
      ((Finset.range X).filter (fun m => m % n = r)).card ≤ X / n + 1 := by
  constructor
  · have hle := Finset.card_le_card_of_injOn (fun j => j * n + r)
      (s := Finset.range (X / n))
      (t := (Finset.range X).filter (fun m => m % n = r))
      (fun j hj => by
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have h1 : (j + 1) * n ≤ (X / n) * n := Nat.mul_le_mul_right n hj
          have h2 : (X / n) * n ≤ X := Nat.div_mul_le_self X n
          nlinarith
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr])
      (fun i _ j _ hij => by
        dsimp only at hij
        have h1 : i * n = j * n := by omega
        exact Nat.eq_of_mul_eq_mul_right hn h1)
    simpa using hle
  · have hle := Finset.card_le_card_of_injOn (fun m => m / n)
      (s := (Finset.range X).filter (fun m => m % n = r))
      (t := Finset.range (X / n + 1))
      (fun m hm => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
        simp only [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.le))
      (fun m₁ hm₁ m₂ hm₂ hdiv => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        dsimp only at hdiv
        have h1 := Nat.div_add_mod m₁ n
        have h2 := Nat.div_add_mod m₂ n
        rw [hm₁.2] at h1
        rw [hm₂.2] at h2
        rw [hdiv] at h1
        omega)
    simpa using hle

private theorem abs_card_Icc_mod_sub_div_le_two (X n r : ℕ) (hn : 1 ≤ n) (hr : r < n) :
    |(((Finset.Icc 2 X).filter (fun m => m % n = r)).card : ℝ) -
      (X : ℝ) / (n : ℝ)| ≤ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hX2 : X < 2
  · have hempty : Finset.Icc 2 X = ∅ := Finset.Icc_eq_empty_of_lt hX2
    rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg X) hn_pos.le)]
    rw [div_le_iff₀ hn_pos]
    have hX1 : (X : ℝ) ≤ 1 := by exact_mod_cast (by omega : X ≤ 1)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · push Not at hX2
    by_cases hn1 : n = 1
    · subst hn1
      have hr0 : r = 0 := by omega
      subst hr0
      have hcard : ((Finset.Icc 2 X).filter (fun m => m % 1 = 0)).card = X - 1 := by
        simp only [Nat.mod_one, Finset.filter_true, Nat.card_Icc]
        omega
      rw [hcard, Nat.cast_one, div_one]
      have hsub : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one]
      rw [hsub]
      norm_num
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨hlo, hhi⟩ := card_range_mod_bounds X n r (by omega) hr
      set c₀ := ((Finset.range X).filter (fun m => m % n = r)).card
      set c₁ := ((Finset.Icc 2 X).filter (fun m => m % n = r)).card
      have hc₁_le : c₁ ≤ c₀ + 1 := by
        have hsub : (Finset.Icc 2 X).filter (fun m => m % n = r) ⊆
            insert X ((Finset.range X).filter (fun m => m % n = r)) := by
          intro m hm
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
          by_cases hmeq : m = X
          · exact Or.inl hmeq
          · exact Or.inr ⟨by omega, hm.2⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hc₀_le : c₀ ≤ c₁ + 1 := by
        -- Among {0, 1}, at most one element has m % n = r since n ≥ 2
        let extra : ℕ := if r = 0 then 0 else 1
        have hsub : (Finset.range X).filter (fun m => m % n = r) ⊆
            insert extra ((Finset.Icc 2 X).filter (fun m => m % n = r)) := by
          intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          by_cases hm2 : 2 ≤ m
          · exact Or.inr ⟨⟨hm2, by omega⟩, hm.2⟩
          · left
            have hm01 : m = 0 ∨ m = 1 := by omega
            rcases hm01 with rfl | rfl
            · have : r = 0 := by simpa using hm.2.symm
              simp [extra, this]
            · have : r = 1 := by
                rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hm
                exact hm.2.symm
              simp [extra, this]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      -- Now |c₀ - X / n| ≤ 1 and |c₁ - c₀| ≤ 1
      have hdiv_lo : ((X / n : ℕ) : ℝ) ≤ (X : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        exact_mod_cast Nat.div_mul_le_self X n
      have hdiv_hi : (X : ℝ) / (n : ℝ) ≤ ((X / n : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hn_pos]
        have hlt : X < (X / n + 1) * n := by
          have := Nat.lt_div_mul_add (a := X) (b := n) (by omega)
          linarith [Nat.mul_comm n (X / n + 1)]
        have hltR : (X : ℝ) < (((X / n : ℕ) : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hlt
        linarith
      have hloR : ((X / n : ℕ) : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hlo
      have hhiR : (c₀ : ℝ) ≤ ((X / n : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
      have hc₁_leR : (c₁ : ℝ) ≤ (c₀ : ℝ) + 1 := by exact_mod_cast hc₁_le
      have hc₀_leR : (c₀ : ℝ) ≤ (c₁ : ℝ) + 1 := by exact_mod_cast hc₀_le
      rw [abs_le]
      constructor <;> linarith

/-- Approximate count of `m ∈ Finset.Icc 2 X` with `n ∣ m ^ 2 - 2` by `(nu2 n) * X / n`. -/
theorem card_Icc_dvd_sq_sub_two_approx (X n : ℕ) (hn : 1 ≤ n) :
    |(((Finset.Icc 2 X).filter (fun m => n ∣ m ^ 2 - 2)).card : ℝ) -
        (nu2 n : ℝ) * (X : ℝ) / (n : ℝ)| ≤ 2 * (nu2 n : ℝ) := by
  set R : Finset ℕ := (Finset.range n).filter (fun r : ℕ => (r : ZMod n) ^ 2 = 2)
  have hcard_R : R.card = nu2 n := rfl
  have hpart : ((Finset.Icc 2 X).filter (fun m => n ∣ m ^ 2 - 2)).card =
      ∑ r ∈ R, ((Finset.Icc 2 X).filter (fun m => m % n = r)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.Icc 2 X).filter (fun m => n ∣ m ^ 2 - 2))
      (t := R)
      (f := fun m => m % n)
      (fun m hm => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        simp only [Finset.mem_coe, R, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt m (by omega), ?_⟩
        have hm2 : 2 ≤ m ^ 2 := by nlinarith
        have hz : (((m ^ 2 - 2 : ℕ) : ZMod n)) = 0 :=
          (ZMod.natCast_eq_zero_iff (m ^ 2 - 2) n).mpr hm.2
        rw [Nat.cast_sub hm2, Nat.cast_pow, Nat.cast_ofNat, sub_eq_zero] at hz
        have hmod : ((m % n : ℕ) : ZMod n) = (m : ZMod n) := ZMod.natCast_mod m n
        rw [hmod, hz])
    rw [hfib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hr
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm, _⟩, hmr⟩
      exact ⟨hm, hmr⟩
    · rintro ⟨hm, hmr⟩
      refine ⟨⟨hm, ?_⟩, hmr⟩
      have hm2 : 2 ≤ m ^ 2 := by nlinarith
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hm2, Nat.cast_pow, Nat.cast_ofNat, sub_eq_zero]
      have hmod : ((m % n : ℕ) : ZMod n) = (m : ZMod n) := ZMod.natCast_mod m n
      rw [← hmod, hmr, hr.2]
  rw [hpart, Nat.cast_sum, ← hcard_R]
  have hmain : ((R.card : ℝ) * (X : ℝ) / (n : ℝ)) = ∑ _r ∈ R, (X : ℝ) / (n : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R,
          ((((Finset.Icc 2 X).filter (fun m => m % n = r)).card : ℝ) - (X : ℝ) / (n : ℝ))|
      ≤ ∑ r ∈ R,
          |(((Finset.Icc 2 X).filter (fun m => m % n = r)).card : ℝ) - (X : ℝ) / (n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R, (2 : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hr
        exact abs_card_Icc_mod_sub_div_le_two X n r hn hr.1
    _ = 2 * (R.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end FormalConjecturesProofs.Erdos372
