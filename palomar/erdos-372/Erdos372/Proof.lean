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

public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Erdos372.Lemmas

/-!
# Erdős Problem 372 — Main Proof

This file implements the analytic and sieve steps of Balog's (2001) proof of Erdős Problem 372:
there are infinitely many `n : ℕ` with `P(n) > P(n + 1) > P(n + 2)`, where `P(n) = n.maxPrimeFac`.
-/


@[expose] public section

namespace Erdos372

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

section ElementaryBounds

/-- Harmonic sum upper bound: `∑_{k=1}^N 1/k ≤ log N + 1` for `1 ≤ N`. -/
lemma sum_inv_Icc_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k ≤ Real.log N + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog : (1 : ℝ) / (n + 1 : ℕ) ≤ Real.log (n + 1 : ℕ) - Real.log n := by
      have h1 : Real.log ((n : ℝ) / (n + 1 : ℕ)) ≤ (n : ℝ) / (n + 1 : ℕ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
      rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
      have h2 : (n : ℝ) / (n + 1 : ℕ) - 1 = -((1 : ℝ) / (n + 1 : ℕ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- For `d ≥ 1`, `2 ^ d.primeFactors.card ≤ d.divisors.card`. -/
lemma two_pow_card_primeFactors_le_card_divisors {d : ℕ} (hd : 1 ≤ d) :
    2 ^ d.primeFactors.card ≤ d.divisors.card := by
  have hd0 : d ≠ 0 := by omega
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun S => ∏ p ∈ S, p) ?_ ?_
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset] at hS
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hd0⟩
    have hprod_dvd : (∏ p ∈ S, p) ∣ (∏ p ∈ d.primeFactors, p) :=
      Finset.prod_dvd_prod_of_subset S d.primeFactors id hS
    exact hprod_dvd.trans (Nat.prod_primeFactors_dvd d)
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    dsimp only at hEq
    have hpf : ∀ S ⊆ d.primeFactors, (∏ p ∈ S, p).primeFactors = S := by
      intro S hS
      have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
      ext p
      rw [Nat.mem_primeFactors_of_ne_zero hne]
      constructor
      · rintro ⟨hp, hdvd⟩
        obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
        have hq_prime := Nat.prime_of_mem_primeFactors (hS hq)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
        rwa [this]
      · intro hp
        exact ⟨Nat.prime_of_mem_primeFactors (hS hp), Finset.dvd_prod_of_mem _ hp⟩
    rw [← hpf S₁ hS₁, ← hpf S₂ hS₂, hEq]

/-- Sum of divisor counts: `∑_{d=1}^N τ(d) ≤ N * (log N + 1)` for `1 ≤ N`. -/
lemma sum_card_divisors_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) ≤ (N : ℝ) * (Real.log N + 1) := by
  have hswap : ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun d => a ∣ d)).card : ℝ) := by
    have h1 : ∀ d ∈ Finset.Icc 1 N,
        (d.divisors.card : ℝ) = ∑ a ∈ Finset.Icc 1 N, if a ∣ d then (1 : ℝ) else 0 := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext a
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨had, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos had (by omega),
          (Nat.le_of_dvd (by omega) had).trans hd.2⟩,
          had⟩
      · rintro ⟨_, had⟩
        exact ⟨had, by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  calc ∑ a ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun d => a ∣ d)).card : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, (N : ℝ) / a := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.mem_Icc] at ha
        have hcard : ((Finset.Icc 1 N).filter (fun d => a ∣ d)).card ≤ N / a := by
          have hsub : (Finset.Icc 1 N).filter (fun d => a ∣ d) ⊆
              (Finset.Icc 1 (N / a)).image (fun k => a * k) := by
            intro d hd
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hd ⊢
            obtain ⟨k, rfl⟩ := hd.2
            refine ⟨k, ⟨?_, ?_⟩, rfl⟩
            · by_contra hk
              have hk0 : k = 0 := by omega
              simp [hk0] at hd
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hd.1.2)
          calc ((Finset.Icc 1 N).filter (fun d => a ∣ d)).card
              ≤ ((Finset.Icc 1 (N / a)).image (fun k => a * k)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (N / a)).card := Finset.card_image_le
            _ = N / a := by simp
        calc (((Finset.Icc 1 N).filter (fun d => a ∣ d)).card : ℝ)
            ≤ (N / a : ℕ) := by exact_mod_cast hcard
          _ ≤ (N : ℝ) / a := Nat.cast_div_le
    _ = (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ (N : ℝ) * (Real.log N + 1) := by
        gcongr
        exact sum_inv_Icc_le_log_add_one hN

/-- Sum of `2 ^ ω(d)` over `1 ≤ d ≤ N` is at most `N * (log N + 1)`. -/
lemma sum_two_pow_primeFactors_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (2 : ℝ) ^ d.primeFactors.card ≤ (N : ℝ) * (Real.log N + 1) := by
  calc ∑ d ∈ Finset.Icc 1 N, (2 : ℝ) ^ d.primeFactors.card
      ≤ ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        exact_mod_cast two_pow_card_primeFactors_le_card_divisors hd.1
    _ ≤ (N : ℝ) * (Real.log N + 1) := sum_card_divisors_le hN

/-- Elementary Stirling lower bound: `X * log X - X ≤ ∑_{m=1}^X log m` for `1 ≤ X`. -/
lemma mul_log_sub_le_sum_log {X : ℕ} (hX : 1 ≤ X) :
    (X : ℝ) * Real.log X - X ≤ ∑ m ∈ Finset.Icc 1 X, Real.log m := by
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog : Real.log ((n + 1 : ℕ) / (n : ℝ)) ≤ (n + 1 : ℕ) / (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
    have hmul : (n : ℝ) * (Real.log (n + 1 : ℕ) - Real.log n) ≤ 1 := by
      calc (n : ℝ) * (Real.log (n + 1 : ℕ) - Real.log n)
          ≤ (n : ℝ) * ((n + 1 : ℕ) / (n : ℝ) - 1) := by gcongr
        _ = 1 := by push_cast; field_simp; ring
    push_cast at hmul ⊢
    linarith

/-- Lower bound on `∑_{m=2}^X log (m^2 - 2)`. -/
lemma sum_log_sq_sub_two_ge {X : ℕ} (hX : 2 ≤ X) :
    2 * (X : ℝ) * Real.log X - (2 + Real.log 2) * X ≤
      ∑ m ∈ Finset.Icc 2 X, Real.log ((m ^ 2 - 2 : ℕ) : ℝ) := by
  have hterm : ∀ m ∈ Finset.Icc 2 X,
      2 * Real.log m - Real.log 2 ≤ Real.log ((m ^ 2 - 2 : ℕ) : ℝ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hge : (m : ℝ) ^ 2 / 2 ≤ ((m ^ 2 - 2 : ℕ) : ℝ) := by
      have hnat : m ^ 2 ≤ 2 * (m ^ 2 - 2) := by
        have hm2 : 4 ≤ m ^ 2 := by nlinarith [hm.1]
        omega
      have hreal : ((m : ℝ) ^ 2) ≤ 2 * ((m ^ 2 - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hlog : Real.log ((m : ℝ) ^ 2 / 2) ≤ Real.log ((m ^ 2 - 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hlog
    simpa using hlog
  have hsum1 : ∑ m ∈ Finset.Icc 2 X, Real.log m = ∑ m ∈ Finset.Icc 1 X, Real.log m := by
    have hsplit : Finset.Icc 1 X = insert 1 (Finset.Icc 2 X) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.log_one, zero_add]
  have hcard : ((Finset.Icc 2 X).card : ℝ) ≤ X := by
    simp only [Nat.card_Icc]
    exact_mod_cast (show X + 1 - 2 ≤ X by omega)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc 2 * (X : ℝ) * Real.log X - (2 + Real.log 2) * X
      = 2 * ((X : ℝ) * Real.log X - X) - X * Real.log 2 := by ring
    _ ≤ 2 * (∑ m ∈ Finset.Icc 2 X, Real.log m) - ((Finset.Icc 2 X).card : ℝ) *
        Real.log 2 := by
        rw [hsum1]
        have h1 := mul_log_sub_le_sum_log (show 1 ≤ X by omega)
        nlinarith
    _ = ∑ m ∈ Finset.Icc 2 X, (2 * Real.log m - Real.log 2) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.Icc 2 X, Real.log ((m ^ 2 - 2 : ℕ) : ℝ) := Finset.sum_le_sum hterm

/-- Telescoping bound `∑_{n=2}^N 1 / (n * √n) ≤ 2`. -/
lemma sum_inv_mul_sqrt_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt n) ≤ 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 1
    · have : m = 0 := by omega
      subst this; simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep : ∀ k : ℕ, 2 ≤ k →
          (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤ 2 / Real.sqrt (k - 1 : ℕ) - 2 /
            Real.sqrt k := by
        intro k hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hs1 : 0 < Real.sqrt (k - 1 : ℕ) := Real.sqrt_pos.mpr hk1_pos
        have hs2 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
        have hle : Real.sqrt (k - 1 : ℕ) ≤ Real.sqrt k :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show k - 1 ≤ k by omega))
        have hdiff : (Real.sqrt k - Real.sqrt (k - 1 : ℕ)) *
            (Real.sqrt k + Real.sqrt (k - 1 : ℕ)) = 1 := by
          have hring : (Real.sqrt k - Real.sqrt (k - 1 : ℕ)) *
              (Real.sqrt k + Real.sqrt (k - 1 : ℕ)) =
              Real.sqrt k ^ 2 - Real.sqrt (k - 1 : ℕ) ^ 2 := by ring
          rw [hring, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]
          have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        have hsum_le : Real.sqrt k + Real.sqrt (k - 1 : ℕ) ≤ 2 * Real.sqrt k := by linarith
        have hden : Real.sqrt (k - 1 : ℕ) * Real.sqrt k *
          (Real.sqrt k + Real.sqrt (k - 1 : ℕ)) ≤
            2 * ((k : ℝ) * Real.sqrt k) := by
          have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
          nlinarith [mul_le_mul_of_nonneg_right hle hs2.le]
        rw [show 2 / Real.sqrt (k - 1 : ℕ) - 2 / Real.sqrt k =
            2 * (Real.sqrt k - Real.sqrt (k - 1 : ℕ)) / (Real.sqrt (k - 1 : ℕ) * Real.sqrt k) by
          field_simp]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsub_nonneg : 0 ≤ Real.sqrt k - Real.sqrt (k - 1 : ℕ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hden hsub_nonneg
        have hlhs : (Real.sqrt k - Real.sqrt (k - 1 : ℕ)) *
            (Real.sqrt (k - 1 : ℕ) * Real.sqrt k * (Real.sqrt k + Real.sqrt (k - 1 : ℕ))) =
            Real.sqrt (k - 1 : ℕ) * Real.sqrt k := by
          calc _ = Real.sqrt (k - 1 : ℕ) * Real.sqrt k *
                ((Real.sqrt k - Real.sqrt (k - 1 : ℕ)) * (Real.sqrt k + Real.sqrt (k - 1 : ℕ)))
                  :=
                  by ring
            _ = Real.sqrt (k - 1 : ℕ) * Real.sqrt k := by rw [hdiff, mul_one]
        linarith
      -- Prove the stronger bound `≤ 2 - 2 / √N` by direct telescoping!
      clear ih
      suffices hstrong : ∀ M : ℕ, 1 ≤ M →
          ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) * Real.sqrt n) ≤ 2 - 2 / Real.sqrt M by
        have h := hstrong (m + 1) (by omega)
        have hpos : (0 : ℝ) ≤ 2 / Real.sqrt (m + 1 : ℕ) := by positivity
        rw [← Finset.sum_Icc_succ_top (by omega)]
        linarith
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ k hk ihk =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hs := hstep (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        linarith

/-- Geometric tail bound: `∑_{k=2}^K 1 / p^k ≤ 1 / (p * (p - 1))` for `p ≥ 2`. -/
lemma sum_inv_pow_ge_two_le {p K : ℕ} (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  suffices hstrong : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (p : ℝ) ^ k ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ M * ((p : ℝ) - 1)) by
    by_cases hK : 1 ≤ K
    · have h := hstrong K hK
      have hpos : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ K * ((p : ℝ) - 1)) := by positivity
      linarith
    · have : K = 0 := by omega
      subst this; simp; positivity
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ihk =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : (1 : ℝ) / (p : ℝ) ^ (k + 1) =
        1 / ((p : ℝ) ^ k * ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ (k + 1) * ((p : ℝ) - 1)) := by
      have hpk : (p : ℝ) ^ k ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
    linarith

/-- Prime-power sum `∑_{p ≤ N} ∑_{k=2}^K log p / p^k ≤ 8`. -/
lemma sum_prime_pow_log_div_le (N K : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      ∑ k ∈ Finset.Icc 2 K, Real.log p / (p : ℝ) ^ k ≤ 8 := by
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 2 K, Real.log p / (p : ℝ) ^ k
      ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          4 * (1 / ((p : ℝ) * Real.sqrt p)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_filter] at hp
        have hp2 : 2 ≤ p := hp.2.two_le
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
        have hlog_le : Real.log p ≤ 2 * Real.sqrt p := by
          have h1 : Real.log (Real.sqrt p) ≤ Real.sqrt p - 1 :=
            Real.log_le_sub_one_of_pos hsqrt_pos
          rw [Real.log_sqrt hp_pos.le] at h1
          linarith
        have hp1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          linarith
        have hlog_nonneg : 0 ≤ Real.log p :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
        calc ∑ k ∈ Finset.Icc 2 K, Real.log p / (p : ℝ) ^ k
            = Real.log p * ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_; ring
          _ ≤ Real.log p * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
              gcongr
              exact sum_inv_pow_ge_two_le hp2
          _ ≤ (2 * Real.sqrt p) * (1 / ((p : ℝ) * ((p : ℝ) / 2))) := by
              have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              gcongr
          _ = 4 * (1 / ((p : ℝ) * Real.sqrt p)) := by
              have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
              field_simp
              nlinarith
    _ ≤ ∑ n ∈ Finset.Icc 2 N, 4 * (1 / ((n : ℝ) * Real.sqrt n)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.2.two_le, hp.1.2⟩
    _ = 4 * ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * Real.sqrt n) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * 2 := by gcongr; exact sum_inv_mul_sqrt_le_two N
    _ = 8 := by norm_num

/-- Chebyshev prime counting bound: `π(N) * log N ≤ 2 * (log 4 + 1) * N` for `2 ≤ N`. -/
lemma primeCounting_mul_log_le {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.Icc 1 N).filter Nat.Prime).card * Real.log N ≤ 2 * (Real.log 4 + 1) * N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hcard : ((Finset.Icc 1 N).filter Nat.Prime).card = Nat.primeCounting N := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  rw [hcard]
  have hpi := Chebyshev.pi_le_log4_mul_div hN_gt1
  rw [Nat.floor_natCast] at hpi
  have hlog_sqrt : Real.log (Real.sqrt N) = Real.log N / 2 := Real.log_sqrt hN_pos.le
  have hlog_pos : 0 < Real.log N := Real.log_pos hN_gt1
  have hsqrt_log : Real.sqrt N * Real.log N ≤ 2 * N := by
    have h1 : Real.log (Real.sqrt N) ≤ Real.sqrt N := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)]
    rw [hlog_sqrt] at h1
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
    nlinarith [Real.sqrt_nonneg N]
  have hmul : (Nat.primeCounting N : ℝ) * Real.log N ≤
      (Real.log 4 * N / (Real.log N / 2) + Real.sqrt N) * Real.log N := by
    rw [hlog_sqrt] at hpi
    gcongr
  have hsimp : (Real.log 4 * N / (Real.log N / 2) + Real.sqrt N) * Real.log N =
      2 * Real.log 4 * N + Real.sqrt N * Real.log N := by
    field_simp
  linarith

end ElementaryBounds

section SelbergUpperBound

/-- Optimal Selberg sieve upper bound on any `s : SelbergSieve`:
if `|s.rem d| ≤ C * 2 ^ ω(d)` for all `d ∣ s.prodPrimes` with `d ≤ ⌊s.level⌋₊ ^ 2`,
then
`s.siftedSum ≤ s.totalMass / G + C * (∑_{d ∣ P, d ≤ Y} 2 ^ ω(d)) ^ 2`. -/
theorem selberg_siftedSum_le (s : SelbergSieve) {C : ℝ} (hC : 0 ≤ C)
    (hrem : ∀ d : ℕ, d ∣ s.prodPrimes → d ≤ ⌊s.level⌋₊ ^ 2 →
      |s.rem d| ≤ C * (2 : ℝ) ^ d.primeFactors.card) :
    let Y := ⌊s.level⌋₊
    let G := ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ Y), s.selbergTerms l
    s.siftedSum ≤ s.totalMass / G +
      C * (∑ d ∈ s.prodPrimes.divisors.filter (· ≤ Y), (2 : ℝ) ^ d.primeFactors.card) ^ 2
        := by
  intro Y G
  have hY : 1 ≤ Y := Nat.le_floor (by simpa using s.one_le_level)
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  have h1_mem : 1 ∈ s.prodPrimes.divisors.filter (· ≤ Y) := by
    simp [Nat.mem_divisors, hP0, hY]
  have hG_pos : 0 < G := by
    refine Finset.sum_pos' (fun l hl => ?_) ⟨1, h1_mem, s.selbergTerms_pos (one_dvd _)⟩
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    exact (s.selbergTerms_pos hl.1.1).le
  let z : ℕ → ℝ := fun l =>
    if l ∣ s.prodPrimes ∧ l ≤ Y then (μ l : ℝ) * s.selbergTerms l / G else 0
  let w : ℕ → ℝ := fun d =>
    if d ∣ s.prodPrimes ∧ d ≤ Y then
      (s.nu d)⁻¹ * ∑ l ∈ s.prodPrimes.divisors,
        if d ∣ l then (μ (l / d) : ℝ) * z l else 0
    else 0
  -- Helper: `(μ l : ℝ) ^ 2 = 1` for `l ∣ s.prodPrimes`.
  have hmu_sq : ∀ l : ℕ, l ∣ s.prodPrimes → (μ l : ℝ) ^ 2 = 1 := by
    intro l hl
    have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hl
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  -- Step 1: `s.nu d * w d = ∑ l ∈ P.divisors, if d ∣ l then μ(l/d) * z l else 0` for all `d
  -- ∈
  -- P.divisors`.
  have hnu_mul_w : ∀ d ∈ s.prodPrimes.divisors,
      s.nu d * w d = ∑ l ∈ s.prodPrimes.divisors,
        if d ∣ l then (μ (l / d) : ℝ) * z l else 0 := by
    intro d hd
    have hdP : d ∣ s.prodPrimes := (Nat.mem_divisors.mp hd).1
    dsimp only [w]
    by_cases hdY : d ≤ Y
    · rw [ite_eq_left ⟨hdP, hdY⟩, ← mul_assoc, mul_inv_cancel₀ (s.nu_ne_zero hdP), one_mul]
    · rw [ite_eq_right (by tauto), mul_zero]
      symm
      refine Finset.sum_eq_zero fun l hl => ?_
      split_ifs with hdl
      · have hl0 : 0 < l :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 (Nat.mem_divisors.mp hl).1)
        have hle : d ≤ l := Nat.le_of_dvd hl0 hdl
        have hzl : z l = 0 := ite_eq_right (by omega)
        simp [hzl]
      · rfl
  -- Step 2: `∑ d ∈ P.divisors, (if k ∣ d then s.nu d * w d else 0) = z k` for all `k ∈
  -- P.divisors`.
  have hsum_nu_w : ∀ k ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if k ∣ d then s.nu d * w d else 0) = z k := by
    intro k hk
    have hkP : k ∣ s.prodPrimes := (Nat.mem_divisors.mp hk).1
    have hk0 : 0 < k := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hkP)
    calc (∑ d ∈ s.prodPrimes.divisors, if k ∣ d then s.nu d * w d else 0)
        = ∑ d ∈ s.prodPrimes.divisors,
            if k ∣ d then ∑ l ∈ s.prodPrimes.divisors,
              if d ∣ l then (μ (l / d) : ℝ) * z l else 0
            else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          split_ifs
          · exact hnu_mul_w d hd
          · rfl
      _ = ∑ d ∈ s.prodPrimes.divisors, ∑ l ∈ s.prodPrimes.divisors,
            if k ∣ d ∧ d ∣ l then (μ (l / d) : ℝ) * z l else 0 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs with hkd
          · refine Finset.sum_congr rfl fun l _ => ?_
            simp [hkd]
          · symm
            refine Finset.sum_eq_zero fun l _ => ?_
            simp [hkd]
      _ = ∑ l ∈ s.prodPrimes.divisors, ∑ d ∈ s.prodPrimes.divisors,
            if k ∣ d ∧ d ∣ l then (μ (l / d) : ℝ) * z l else 0 := Finset.sum_comm
      _ = ∑ l ∈ s.prodPrimes.divisors,
            z l * ∑ d ∈ s.prodPrimes.divisors,
              if k ∣ d ∧ d ∣ l then (μ (l / d) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> ring
      _ = ∑ l ∈ s.prodPrimes.divisors, if l = k then z l else 0 := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlP : l ∣ s.prodPrimes := (Nat.mem_divisors.mp hl).1
          have hl0 : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hlP)
          by_cases hkl : k ∣ l
          · have hinner : (∑ d ∈ s.prodPrimes.divisors,
                if k ∣ d ∧ d ∣ l then (μ (l / d) : ℝ) else 0) =
                ∑ t ∈ (l / k).divisors, (μ t : ℝ) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_nbij (fun d => l / d) ?_ ?_ ?_ ?_
              · intro d hd
                simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
                refine ⟨?_, Nat.div_ne_zero_iff.mpr ⟨hk0.ne', Nat.le_of_dvd hl0 hkl⟩⟩
                obtain ⟨q, hq⟩ := hd.2.1
                obtain ⟨r, hr⟩ := hd.2.2
                have hq0 : q ≠ 0 := by
                  intro h; rw [h, mul_zero] at hq; rw [hq, zero_mul] at hr; omega
                have hld : l / d = r := by
                  rw [hr, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hd.2.2 hl0)]
                have hlk : l / k = q * r := by
                  rw [hr, hq, mul_assoc, Nat.mul_div_cancel_left _ hk0]
                rw [hld, hlk]
                exact dvd_mul_left r q
              · intro d₁ hd₁ d₂ hd₂ hEq
                simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
                have h1 := Nat.div_mul_cancel hd₁.2.2
                have h2 := Nat.div_mul_cancel hd₂.2.2
                have hpos : 0 < l / d₁ := Nat.div_pos (Nat.le_of_dvd hl0 hd₁.2.2)
                  (Nat.pos_of_dvd_of_pos hd₁.2.2 hl0)
                dsimp only at hEq
                have hpos2 : 0 < l / d₂ := hEq ▸ hpos
                rw [hEq] at h1
                exact Nat.eq_of_mul_eq_mul_left hpos2 (h1.trans h2.symm)
              · intro t ht
                rw [Finset.mem_coe, Nat.mem_divisors] at ht
                obtain ⟨q, hq⟩ := ht.1
                refine ⟨k * q, ?_, ?_⟩
                · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
                  have hkt : l = k * q * t := by
                    have := Nat.mul_div_cancel' hkl
                    rw [hq] at this
                    linarith
                  refine ⟨⟨dvd_trans ⟨t, hkt⟩ hlP, hP0⟩, dvd_mul_right k q,
                    ⟨t, hkt⟩⟩
                · have hkt : l = (k * q) * t := by
                    have := Nat.mul_div_cancel' hkl
                    rw [hq] at this
                    linarith
                  have hkq0 : 0 < k * q := by
                    by_contra h
                    have : k * q = 0 := by omega
                    rw [this, zero_mul] at hkt
                    omega
                  dsimp only
                  rw [hkt, Nat.mul_div_cancel_left _ hkq0]
              · intro d _; rfl
            rw [hinner]
            have hmob : (∑ t ∈ (l / k).divisors, (μ t : ℝ)) = if l / k = 1 then 1 else
              0 := by
              have hZ : (∑ t ∈ (l / k).divisors, μ t) = if l / k = 1 then 1 else 0 := by
                have h := congr_arg (fun f : ArithmeticFunction ℤ => f (l / k))
                  ArithmeticFunction.moebius_mul_coe_zeta
                rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
                rw [← h, ← Nat.sum_divisorsAntidiagonal (fun t _ => μ t)]
                refine Finset.sum_congr rfl fun x hx => ?_
                have hx2 : x.2 ≠ 0 := by
                  have h1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
                  have hlk_pos : 0 < l / k := Nat.div_pos (Nat.le_of_dvd hl0 hkl) hk0
                  intro h0; rw [h0, mul_zero] at h1; omega
                simp [ArithmeticFunction.zeta_apply, hx2]
              exact_mod_cast hZ
            rw [hmob]
            have hlk1 : l / k = 1 ↔ l = k := by
              constructor
              · intro h
                have := Nat.mul_div_cancel' hkl
                rw [h, mul_one] at this
                exact this.symm
              · rintro rfl
                exact Nat.div_self hk0
            simp [hlk1]
          · have hne : l ≠ k := fun h => hkl (h ▸ dvd_refl k)
            rw [ite_eq_right hne]
            have hzero : (∑ d ∈ s.prodPrimes.divisors,
                if k ∣ d ∧ d ∣ l then (μ (l / d) : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun d _ => ?_
              rw [ite_eq_right]
              rintro ⟨hkd, hdl⟩
              exact hkl (dvd_trans hkd hdl)
            rw [hzero, mul_zero]
      _ = z k := by
          rw [Finset.sum_ite_eq' s.prodPrimes.divisors k z, ite_eq_left hk]
  -- Step 3: `w 1 = 1`.
  have hw_one : w 1 = 1 := by
    have h1P : 1 ∈ s.prodPrimes.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hP0⟩
    have h1 := hnu_mul_w 1 h1P
    rw [s.nu_mult.map_one, one_mul] at h1
    rw [h1]
    have hsum : (∑ l ∈ s.prodPrimes.divisors, if 1 ∣ l then (μ (l / 1) : ℝ) * z l else 0) =
        ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ Y), s.selbergTerms l / G := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlP : l ∣ s.prodPrimes := (Nat.mem_divisors.mp hl).1
      simp only [one_dvd, ↓reduceIte, Nat.div_one, z]
      by_cases hlY : l ≤ Y
      · rw [ite_eq_left ⟨hlP, hlY⟩, ite_eq_left hlY]
        have hsq := hmu_sq l hlP
        calc (μ l : ℝ) * ((μ l : ℝ) * s.selbergTerms l / G)
            = (μ l : ℝ) ^ 2 * (s.selbergTerms l / G) := by ring
          _ = s.selbergTerms l / G := by rw [hsq, one_mul]
      · rw [ite_eq_right (by tauto), ite_eq_right hlY, mul_zero]
    rw [hsum, ← Finset.sum_div, div_self hG_pos.ne']
  -- Step 4: `s.mainSum (BoundingSieve.lambdaSquared w) = 1 / G`.
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) = 1 / G := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    calc ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
            (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) ^ 2
        = ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ * (z l) ^ 2 := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [hsum_nu_w l hl]
      _ = ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ Y), s.selbergTerms l / G ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlP : l ∣ s.prodPrimes := (Nat.mem_divisors.mp hl).1
          have hg0 : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
          dsimp only [z]
          by_cases hlY : l ≤ Y
          · rw [ite_eq_left ⟨hlP, hlY⟩, ite_eq_left hlY]
            have hsq := hmu_sq l hlP
            field_simp
            exact hsq
          · rw [ite_eq_right (by tauto), ite_eq_right hlY, zero_pow two_ne_zero, mul_zero]
      _ = G / G ^ 2 := by rw [← Finset.sum_div]
      _ = 1 / G := by field_simp
  -- Step 5: `|w d| ≤ 1` for all `d`.
  have hw_abs_le : ∀ d : ℕ, |w d| ≤ 1 := by
    intro d
    dsimp only [w]
    by_cases hd : d ∣ s.prodPrimes ∧ d ≤ Y
    · rw [ite_eq_left hd]
      obtain ⟨hdP, hdY⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hdP)
      have hcop_P : d.Coprime (s.prodPrimes / d) :=
        Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hdP).symm ▸ s.prodPrimes_squarefree)
      -- Rewrite the sum over `l` as `μ d * g d / G * ∑_{m ∣ P/d, m ≤ Y/d} g m`.
      have hrewrite :
          (∑ l ∈ s.prodPrimes.divisors, if d ∣ l then (μ (l / d) : ℝ) * z l else 0) =
          (μ d : ℝ) * s.selbergTerms d / G *
            ∑ m ∈ (s.prodPrimes / d).divisors.filter (· ≤ Y / d), s.selbergTerms m := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hfilt : s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ Y) =
            ((s.prodPrimes / d).divisors.filter (· ≤ Y / d)).image (fun m => d * m) := by
          ext l
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
          constructor
          · rintro ⟨⟨hlP, _⟩, hdl, hlY⟩
            refine ⟨l / d, ⟨⟨?_, ?_⟩, ?_⟩, Nat.mul_div_cancel' hdl⟩
            · exact (Nat.dvd_div_iff_mul_dvd hdP).mpr (by rw [Nat.mul_div_cancel' hdl]; exact hlP)
            · exact Nat.div_ne_zero_iff.mpr
                ⟨hd0.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hdP⟩
            · exact (Nat.le_div_iff_mul_le hd0).mpr (by rw [Nat.div_mul_cancel hdl]; exact hlY)
          · rintro ⟨m, ⟨⟨hmP, _⟩, hmY⟩, rfl⟩
            refine ⟨⟨?_, hP0⟩, dvd_mul_right d m, ?_⟩
            · have := Nat.mul_dvd_mul_left d hmP
              rwa [Nat.mul_div_cancel' hdP] at this
            · have := (Nat.le_div_iff_mul_le hd0).mp hmY
              linarith
        have hdrop : (∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l),
          (μ (l / d) : ℝ) * z l) =
            ∑ l ∈ s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ l ≤ Y),
              (μ (l / d) : ℝ) * z l := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro l hl; simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.1⟩
          · intro l hl hnot
            simp only [Finset.mem_filter] at hl hnot
            have hlY : ¬ l ≤ Y := fun h => hnot ⟨hl.1, hl.2, h⟩
            have hzl : z l = 0 := ite_eq_right (by tauto)
            simp [hzl]
        rw [hdrop, hfilt, Finset.sum_image (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_filter, Nat.mem_divisors] at hm
        have hdmP : d * m ∣ s.prodPrimes := by
          have := Nat.mul_dvd_mul_left d hm.1.1
          rwa [Nat.mul_div_cancel' hdP] at this
        have hdmY : d * m ≤ Y := by
          have := (Nat.le_div_iff_mul_le hd0).mp hm.2
          linarith
        have hcop_dm : d.Coprime m := hcop_P.coprime_dvd_right hm.1.1
        have hmP : m ∣ s.prodPrimes := dvd_trans (dvd_mul_left m d) hdmP
        have hmu_dm : (μ (d * m) : ℝ) = (μ d : ℝ) * (μ m : ℝ) := by
          exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dm
        have hg_dm : s.selbergTerms (d * m) = s.selbergTerms d * s.selbergTerms m :=
          s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_dm
        have hzm : z (d * m) = (μ (d * m) : ℝ) * s.selbergTerms (d * m) / G :=
          ite_eq_left ⟨hdmP, hdmY⟩
        rw [Nat.mul_div_cancel_left _ hd0, hzm, hmu_dm, hg_dm]
        have hmsq := hmu_sq m hmP
        calc (μ m : ℝ) *
          ((μ d : ℝ) * (μ m : ℝ) * (s.selbergTerms d * s.selbergTerms m) / G)
            = (μ m : ℝ) ^ 2 * ((μ d : ℝ) * s.selbergTerms d / G * s.selbergTerms m) := by ring
          _ = (μ d : ℝ) * s.selbergTerms d / G * s.selbergTerms m := by rw [hmsq, one_mul]
      rw [hrewrite]
      have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
      have hmu_abs : |(μ d : ℝ)| = 1 := by
        have hsq := hmu_sq d hdP
        have : |(μ d : ℝ)| ^ 2 = 1 := by rw [sq_abs, hsq]
        nlinarith [abs_nonneg (μ d : ℝ)]
      have hprod_sum :
          (s.nu d)⁻¹ * s.selbergTerms d *
            (∑ m ∈ (s.prodPrimes / d).divisors.filter (· ≤ Y / d), s.selbergTerms m) ≤
              G := by
        have hdiv : (s.nu d)⁻¹ * s.selbergTerms d = ∑ e ∈ d.divisors, s.selbergTerms e := by
          rw [mul_comm, ← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP,
            ← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP0 hdP]
        rw [hdiv, Finset.sum_mul]
        have hdouble :
            (∑ e ∈ d.divisors, s.selbergTerms e *
              ∑ m ∈ (s.prodPrimes / d).divisors.filter (· ≤ Y / d), s.selbergTerms m) =
            ∑ x ∈ d.divisors ×ˢ ((s.prodPrimes / d).divisors.filter (· ≤ Y / d)),
              s.selbergTerms (x.1 * x.2) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun e he => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have he_dvd : e ∣ d := (Nat.mem_divisors.mp he).1
          have hm_dvd : m ∣ s.prodPrimes / d :=
            (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
          have hcop_em : e.Coprime m := (hcop_P.coprime_dvd_left he_dvd).coprime_dvd_right hm_dvd
          exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_em).symm
        rw [hdouble]
        have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
            ↑(d.divisors ×ˢ ((s.prodPrimes / d).divisors.filter (· ≤ Y / d))) := by
          intro ⟨e₁, m₁⟩ h₁ ⟨e₂, m₂⟩ h₂ hEq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
            Nat.mem_divisors] at h₁ h₂
          have hcop₁ : e₁.Coprime m₂ :=
            (hcop_P.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1.1
          have hcop₂ : e₂.Coprime m₁ :=
            (hcop_P.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1.1
          have he12 : e₁ ∣ e₂ := hcop₁.dvd_of_dvd_mul_right ⟨m₁, by linarith⟩
          have he21 : e₂ ∣ e₁ := hcop₂.dvd_of_dvd_mul_right ⟨m₂, by linarith⟩
          have he_eq : e₁ = e₂ := Nat.dvd_antisymm he12 he21
          have he1_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos h₁.1.1 hd0
          have hm_eq : m₁ = m₂ :=
            Nat.eq_of_mul_eq_mul_left he1_pos (by dsimp only at hEq; rw [he_eq] at hEq ⊢; exact hEq)
          exact Prod.ext he_eq hm_eq
        rw [← Finset.sum_image hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro l hl
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter,
            Nat.mem_divisors] at hl ⊢
          obtain ⟨⟨e, m⟩, ⟨⟨he, _⟩, ⟨hm, _⟩, hmY⟩, rfl⟩ := hl
          refine ⟨⟨?_, hP0⟩, ?_⟩
          · have := Nat.mul_dvd_mul he hm
            rwa [Nat.mul_div_cancel' hdP] at this
          · have he_le : e ≤ d := Nat.le_of_dvd hd0 he
            have hm_le : d * m ≤ Y := by
              have := (Nat.le_div_iff_mul_le hd0).mp hmY
              linarith
            exact (Nat.mul_le_mul_right m he_le).trans hm_le
        · intro l hl _
          rw [Finset.mem_filter, Nat.mem_divisors] at hl
          exact (s.selbergTerms_pos hl.1.1).le
      have hsum_nonneg : 0 ≤ ∑ m ∈ (s.prodPrimes / d).divisors.filter (· ≤ Y / d),
          s.selbergTerms m := by
        refine Finset.sum_nonneg fun m hm => ?_
        rw [Finset.mem_filter, Nat.mem_divisors] at hm
        have hmP : m ∣ s.prodPrimes := dvd_trans hm.1.1 (Nat.div_dvd_of_dvd hdP)
        exact (s.selbergTerms_pos hmP).le
      have habs : |(s.nu d)⁻¹ * ((μ d : ℝ) * s.selbergTerms d / G *
          ∑ m ∈ (s.prodPrimes / d).divisors.filter (· ≤ Y / d), s.selbergTerms m)| =
          ((s.nu d)⁻¹ * s.selbergTerms d *
            ∑ m ∈ (s.prodPrimes / d).divisors.filter (· ≤ Y / d), s.selbergTerms m) / G := by
        rw [show (s.nu d)⁻¹ * ((μ d : ℝ) * s.selbergTerms d / G *
            ∑ m ∈ (s.prodPrimes / d).divisors.filter (· ≤ Y / d), s.selbergTerms m) =
            (μ d : ℝ) * (((s.nu d)⁻¹ * s.selbergTerms d *
              ∑ m ∈ (s.prodPrimes / d).divisors.filter (· ≤ Y / d),
                s.selbergTerms m) / G) by ring]
        rw [abs_mul, hmu_abs, one_mul, abs_of_nonneg]
        exact div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hnu_pos.le)
          (s.selbergTerms_pos hdP).le) hsum_nonneg) hG_pos.le
      rw [habs]
      exact (div_le_one hG_pos).mpr hprod_sum
    · rw [ite_eq_right hd, abs_zero]
      exact zero_le_one
  -- Step 6: Upper bound on `s.errSum (BoundingSieve.lambdaSquared w)`.
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤
      C * (∑ d ∈ s.prodPrimes.divisors.filter (· ≤ Y), (2 : ℝ) ^ d.primeFactors.card) ^ 2
        := by
    rw [BoundingSieve.errSum]
    calc ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ ∑ d ∈ s.prodPrimes.divisors,
            (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem d| else 0) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [BoundingSieve.lambdaSquared]
          calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                if d = d1.lcm d2 then w d1 * w d2 else 0| * |s.rem d|
              ≤ (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  |if d = d1.lcm d2 then w d1 * w d2 else 0|) * |s.rem d| := by
                gcongr
                exact (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun d1 _ => Finset.abs_sum_le_sum_abs _ _)
            _ = ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun d1 _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun d2 _ => ?_
                split_ifs <;> simp [abs_mul]
      _ = ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
            |w d1| * |w d2| * |s.rem (d1.lcm d2)| := by
          have hbig : (∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ d.divisors,
            ∑ d2 ∈ d.divisors,
                if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem d| else 0) =
              ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ s.prodPrimes.divisors,
                ∑ d2 ∈ s.prodPrimes.divisors,
                if d = d1.lcm d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd' := Nat.mem_divisors.mp hd
            have heq : ∀ d1 d2 : ℕ,
              (d1 ∣ d ∧ d2 ∣ d ∧ d = d1.lcm d2) = (d = d1.lcm d2) := by
              intro d1 d2
              exact propext ⟨fun h => h.2.2, fun h =>
                ⟨h ▸ Nat.dvd_lcm_left d1 d2, h ▸ Nat.dvd_lcm_right d1 d2, h⟩⟩
            simp_rw [← Nat.divisors_filter_dvd_of_dvd hd'.2 hd'.1, Finset.sum_filter,
              Finset.ite_sum_zero, ← ite_and, heq]
          rw [hbig, Finset.sum_comm]
          refine Finset.sum_congr rfl fun d1 hd1 => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d2 hd2 => ?_
          have hlcm : d1.lcm d2 ∈ s.prodPrimes.divisors :=
            Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
              ⟨(Nat.mem_divisors.mp hd1).1, (Nat.mem_divisors.mp hd2).1⟩, hP0⟩
          rw [Finset.sum_ite_eq_of_mem' s.prodPrimes.divisors (d1.lcm d2) _ hlcm]
      _ = ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ Y),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ Y),
              |w d1| * |w d2| * |s.rem (d1.lcm d2)| := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          by_cases h1 : d1 ≤ Y
          · rw [ite_eq_left h1, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d2 _ => ?_
            by_cases h2 : d2 ≤ Y
            · rw [ite_eq_left h2]
            · rw [ite_eq_right h2]
              have hw2 : w d2 = 0 := ite_eq_right (by tauto)
              simp [hw2]
          · rw [ite_eq_right h1]
            refine Finset.sum_eq_zero fun d2 _ => ?_
            have hw1 : w d1 = 0 := ite_eq_right (by tauto)
            simp [hw1]
      _ ≤ ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ Y),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ Y),
              C * ((2 : ℝ) ^ d1.primeFactors.card * (2 : ℝ) ^ d2.primeFactors.card) := by
          refine Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => ?_
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
          have hlcm_dvd : d1.lcm d2 ∣ s.prodPrimes := Nat.lcm_dvd_iff.mpr ⟨hd1.1.1, hd2.1.1⟩
          have hlcm_le : d1.lcm d2 ≤ Y ^ 2 := by
            have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hd1.1.1)
            have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hd2.1.1)
            have h1 : d1.lcm d2 ≤ d1 * d2 :=
              Nat.le_of_dvd (Nat.mul_pos hd1_pos hd2_pos) (Nat.lcm_dvd_mul d1 d2)
            have h2 : d1 * d2 ≤ Y * Y := Nat.mul_le_mul hd1.2 hd2.2
            linarith [sq Y]
          have hcard_le : (d1.lcm d2).primeFactors.card ≤
              d1.primeFactors.card + d2.primeFactors.card := by
            have hsub : (d1.lcm d2).primeFactors ⊆ d1.primeFactors ∪ d2.primeFactors := by
              intro p hp
              rw [Nat.mem_primeFactors] at hp
              rw [Finset.mem_union, Nat.mem_primeFactors, Nat.mem_primeFactors]
              have hd10 : d1 ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hd1.1.1
              have hd20 : d2 ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hd2.1.1
              have hpmul : p ∣ d1 * d2 := dvd_trans hp.2.1 (Nat.lcm_dvd_mul d1 d2)
              rcases hp.1.dvd_mul.mp hpmul with h | h
              · exact Or.inl ⟨hp.1, h, hd10⟩
              · exact Or.inr ⟨hp.1, h, hd20⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hpow : (2 : ℝ) ^ (d1.lcm d2).primeFactors.card ≤
              (2 : ℝ) ^ d1.primeFactors.card * (2 : ℝ) ^ d2.primeFactors.card := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) hcard_le
          calc |w d1| * |w d2| * |s.rem (d1.lcm d2)|
              ≤ 1 * 1 * (C * (2 : ℝ) ^ (d1.lcm d2).primeFactors.card) := by
                gcongr
                · exact hw_abs_le d1
                · exact hw_abs_le d2
                · exact hrem (d1.lcm d2) hlcm_dvd hlcm_le
            _ = C * (2 : ℝ) ^ (d1.lcm d2).primeFactors.card := by ring
            _ ≤ C * ((2 : ℝ) ^ d1.primeFactors.card * (2 : ℝ) ^ d2.primeFactors.card) := by
                gcongr
      _ = C * (∑ d ∈ s.prodPrimes.divisors.filter (· ≤ Y), (2 : ℝ) ^ d.primeFactors.card)
          ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  -- Step 7: Combine via `siftedSum_le_mainSum_errSum_of_upperMoebius`.
  have hup : BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared w) :=
    BoundingSieve.upperMoebius_lambdaSquared w hw_one
  have hbound := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w) hup
  rw [hmain, mul_one_div] at hbound
  linarith

end SelbergUpperBound

section PartD_Chebyshev

/-- For `n ≥ 1`, `Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p`.
-/
lemma log_eq_sum_factorization_mul_log {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors,
      (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self hn
    simpa [Finsupp.prod, Nat.support_factorization] using h.symm
  conv_lhs => rw [hprod]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp_prime.ne_zero)

/-- For `n ≥ 1`, `n ≤ M`, and prime `p`, `n.factorization p` equals the count of `k ∈ Icc 1
(Nat.log
p M)`
with `p ^ k ∣ n`. -/
lemma factorization_eq_sum_dvd_pow {n M p : ℕ} (hn : n ≠ 0) (hnM : n ≤ M) (hp : p.Prime) :
    (n.factorization p : ℝ) =
      ∑ k ∈ Finset.Icc 1 (Nat.log p M), if p ^ k ∣ n then (1 : ℝ) else 0 := by
  have hle : n.factorization p ≤ Nat.log p M := by
    have hpow_le : p ^ n.factorization p ≤ M :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p)).trans hnM
    exact Nat.le_log_of_pow_le hp.one_lt hpow_le
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hfilt : (Finset.Icc 1 (Nat.log p M)).filter (fun k => p ^ k ∣ n) =
      Finset.Icc 1 (n.factorization p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hn]
    omega
  rw [hfilt, Nat.card_Icc]
  omega

/-- For `2 ≤ m ≤ X`, the contribution of prime factors `p > X + 1` to `log (m^2 - 2)` is at most
`log (P(m^2 - 2))` if `X + 1 < P(m^2 - 2)` and `0` otherwise. -/
lemma sum_large_primeFactors_sq_sub_two {m X : ℕ} (hm : 2 ≤ m) (hmX : m ≤ X) :
    ∑ p ∈ Finset.filter (fun p : ℕ => X + 1 < p) (m ^ 2 - 2).primeFactors,
      ((m ^ 2 - 2).factorization p : ℝ) * Real.log (p : ℝ) ≤
      if X + 1 < Nat.maxPrimeFac (m ^ 2 - 2) then Real.log (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ)
      else 0 := by
  set n := m ^ 2 - 2
  have hn_pos : 0 < n := by
    have : 4 ≤ m ^ 2 := by nlinarith
    omega
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn_gt1 : 1 < n := by
    have : 4 ≤ m ^ 2 := by nlinarith
    omega
  have hn_lt : n < X ^ 2 := by
    have : m ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hmX 2
    omega
  by_cases hbig : X + 1 < Nat.maxPrimeFac n
  · rw [ite_eq_left hbig]
    -- Every `p ∈ n.primeFactors` with `X + 1 < p` must equal `Nat.maxPrimeFac n`, and have
    -- exponent
    -- 1.
    have hsub : n.primeFactors.filter (fun p : ℕ => X + 1 < p) ⊆ {Nat.maxPrimeFac n} := by
      intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      rw [Finset.mem_singleton]
      by_contra hne
      have hq_prime : (Nat.maxPrimeFac n).Prime := Nat.prime_maxPrimeFac_of_one_lt n hn_gt1
      have hq_dvd : Nat.maxPrimeFac n ∣ n := Nat.maxPrimeFac_dvd
      have hcop : p.Coprime (Nat.maxPrimeFac n) := (Nat.coprime_primes hp.1.1 hq_prime).mpr hne
      have hmul_dvd : p * Nat.maxPrimeFac n ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp.1.2.1 hq_dvd
      have hmul_le : p * Nat.maxPrimeFac n ≤ n := Nat.le_of_dvd hn_pos hmul_dvd
      have hmul_gt : X ^ 2 < p * Nat.maxPrimeFac n := by nlinarith [hp.2, hbig]
      omega
    have hfac1 : n.factorization (Nat.maxPrimeFac n) ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ n.factorization (Nat.maxPrimeFac n) := by omega
      have hq_prime : (Nat.maxPrimeFac n).Prime := Nat.prime_maxPrimeFac_of_one_lt n hn_gt1
      have hsq_dvd : (Nat.maxPrimeFac n) ^ 2 ∣ n :=
        (hq_prime.pow_dvd_iff_le_factorization hn_ne).mpr hge2
      have hsq_le : (Nat.maxPrimeFac n) ^ 2 ≤ n := Nat.le_of_dvd hn_pos hsq_dvd
      have hsq_gt : X ^ 2 < (Nat.maxPrimeFac n) ^ 2 := by nlinarith [hbig]
      omega
    calc ∑ p ∈ n.primeFactors.filter (fun p : ℕ => X + 1 < p),
            (n.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ ({Nat.maxPrimeFac n} : Finset ℕ),
          (n.factorization p : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
          rw [Finset.mem_singleton] at hp; subst hp
          exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1 ≤
            Nat.maxPrimeFac n by omega)))
      _ = (n.factorization (Nat.maxPrimeFac n) : ℝ) * Real.log (Nat.maxPrimeFac n : ℝ) := by
          simp
      _ ≤ 1 * Real.log (Nat.maxPrimeFac n : ℝ) := by
          have hlog0 : 0 ≤ Real.log (Nat.maxPrimeFac n : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ Nat.maxPrimeFac n by omega))
          have h1 : (n.factorization (Nat.maxPrimeFac n) : ℝ) ≤ 1 := by exact_mod_cast hfac1
          nlinarith
      _ = Real.log (Nat.maxPrimeFac n : ℝ) := one_mul _
  · rw [ite_eq_right hbig]
    have hempty : n.primeFactors.filter (fun p : ℕ => X + 1 < p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hle : p ≤ Nat.maxPrimeFac n := Nat.le_maxPrimeFac hn_ne hp.1 hp.2.1
      omega
    rw [hempty, Finset.sum_empty]

/-- Part D (Chebyshev lower bound on `BigQuad`):
There exists an explicit constant `C₃ > 0` such that for all `X ≥ 2`,
`X * log X - C₃ * X ≤ ∑_{m ∈ Icc 2 X, X + 1 < P(m^2 - 2)} log P(m^2 - 2)`. -/
theorem chebyshev_bigQuad_lower_bound {X : ℕ} (hX : 2 ≤ X) :
    let C₃ : ℝ := (2 + Real.log 2) + Real.log 2 / 2 + 1 +
      (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4))) + 16 + 32 * (Real.log 4 + 1)
    (X : ℝ) * Real.log X - C₃ * X ≤
      ∑ m ∈ (Finset.Icc 2 X).filter (fun m => X + 1 < Nat.maxPrimeFac (m ^ 2 - 2)),
        Real.log (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ) := by
  intro C₃
  -- Step 1: Split `∑_{m=2}^X log(m^2 - 2)` into small primes (`p ≤ X + 1`) and large primes (`p
  -- > X
  -- + 1`).
  have hsplit : ∑ m ∈ Finset.Icc 2 X, Real.log ((m ^ 2 - 2 : ℕ) : ℝ) ≤
      (∑ m ∈ Finset.Icc 2 X,
        ∑ p ∈ Finset.filter (fun p : ℕ => p ≤ X + 1) (m ^ 2 - 2).primeFactors,
          ((m ^ 2 - 2).factorization p : ℝ) * Real.log (p : ℝ)) +
      ∑ m ∈ (Finset.Icc 2 X).filter (fun m => X + 1 < Nat.maxPrimeFac (m ^ 2 - 2)),
        Real.log (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hn_ne : m ^ 2 - 2 ≠ 0 := by
      have : 4 ≤ m ^ 2 := by nlinarith [hm.1]
      omega
    rw [log_eq_sum_factorization_mul_log hn_ne]
    have hpart := (Finset.sum_filter_add_sum_filter_not (m ^ 2 - 2).primeFactors
      (fun p : ℕ => p ≤ X + 1)
        (fun p => ((m ^ 2 - 2).factorization p : ℝ) * Real.log (p : ℝ))).symm
    rw [hpart]
    have hnot : (m ^ 2 - 2).primeFactors.filter (fun p : ℕ => ¬ p ≤ X + 1) =
        (m ^ 2 - 2).primeFactors.filter (fun p : ℕ => X + 1 < p) := by
      congr 1; ext p; simp [not_le]
    rw [hnot]
    gcongr
    exact sum_large_primeFactors_sq_sub_two hm.1 hm.2
  -- Step 2: Rewrite the small-prime sum by swapping `m` and `(p, k)`.
  have hsmall_eq :
      (∑ m ∈ Finset.Icc 2 X,
        ∑ p ∈ Finset.filter (fun p : ℕ => p ≤ X + 1) (m ^ 2 - 2).primeFactors,
          ((m ^ 2 - 2).factorization p : ℝ) * Real.log (p : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
        Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 1 (Nat.log p (X ^ 2)),
          (((Finset.Icc 2 X).filter (fun m => p ^ k ∣ m ^ 2 - 2)).card : ℝ) := by
    have h1 : ∀ m ∈ Finset.Icc 2 X,
        (∑ p ∈ Finset.filter (fun p : ℕ => p ≤ X + 1) (m ^ 2 - 2).primeFactors,
          ((m ^ 2 - 2).factorization p : ℝ) * Real.log (p : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
          ((m ^ 2 - 2).factorization p : ℝ) * Real.log (p : ℝ) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hn_ne : m ^ 2 - 2 ≠ 0 := by
        have : 4 ≤ m ^ 2 := by nlinarith [hm.1]
        omega
      refine Finset.sum_subset ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1.one_le, hp.2⟩, hp.1.1⟩
      · intro p hp hnot
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors] at hp hnot
        have hndvd : ¬ p ∣ m ^ 2 - 2 := fun hd => hnot ⟨⟨hp.2, hd, hn_ne⟩, hp.1.2⟩
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [Finset.mul_sum]
    have h2 : ∀ m ∈ Finset.Icc 2 X,
        ((m ^ 2 - 2).factorization p : ℝ) * Real.log p =
        ∑ k ∈ Finset.Icc 1 (Nat.log p (X ^ 2)),
          if p ^ k ∣ m ^ 2 - 2 then Real.log p else 0 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hn_ne : m ^ 2 - 2 ≠ 0 := by
        have : 4 ≤ m ^ 2 := by nlinarith [hm.1]
        omega
      have hn_le : m ^ 2 - 2 ≤ X ^ 2 := by
        have : m ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hm.2 2
        omega
      rw [factorization_eq_sum_dvd_pow hn_ne hn_le hp.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 3: Apply `card_Icc_dvd_sq_sub_two_approx` to bound each `(p, k)` term.
  have hsmall_le :
      (∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
        Real.log p * ∑ k ∈ Finset.Icc 1 (Nat.log p (X ^ 2)),
          (((Finset.Icc 2 X).filter (fun m => p ^ k ∣ m ^ 2 - 2)).card : ℝ)) ≤
      (X : ℝ) * (Real.log X + Real.log 2 / 2 + 1 +
        (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4))) + 16 + 32 * (Real.log 4 + 1)) := by
    have hcard_le : ∀ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
        Real.log p * ∑ k ∈ Finset.Icc 1 (Nat.log p (X ^ 2)),
          (((Finset.Icc 2 X).filter (fun m => p ^ k ∣ m ^ 2 - 2)).card : ℝ) ≤
        (X : ℝ) * ((nu2 p : ℝ) * Real.log p / p) +
        2 * (X : ℝ) * (∑ k ∈ Finset.Icc 2 (Nat.log p (X ^ 2)), Real.log p / (p : ℝ) ^ k) +
        8 * Real.log (X + 1 : ℕ) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_prime : p.Prime := hp.2
      have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      have happrox : ∀ k ∈ Finset.Icc 1 (Nat.log p (X ^ 2)),
          (((Finset.Icc 2 X).filter (fun m => p ^ k ∣ m ^ 2 - 2)).card : ℝ) ≤
            (nu2 (p ^ k) : ℝ) * X / (p : ℝ) ^ k + 4 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp_prime.pos
        have ha := card_Icc_dvd_sq_sub_two_approx X (p ^ k) hpk_pos
        rw [abs_le] at ha
        have hnu_le : nu2 (p ^ k) ≤ 2 := by
          by_cases hp2 : p = 2
          · subst hp2
            by_cases hk1 : k = 1
            · subst hk1; simp [nu2_two]
            · rw [nu2_two_pow_eq_zero (by omega)]; omega
          · exact nu2_prime_pow_le_two hp_prime hp2 hk.1
        have hnu_real : (nu2 (p ^ k) : ℝ) ≤ 2 := by exact_mod_cast hnu_le
        push_cast at ha
        linarith
      have h1 : Real.log p * ∑ k ∈ Finset.Icc 1 (Nat.log p (X ^ 2)),
            (((Finset.Icc 2 X).filter (fun m => p ^ k ∣ m ^ 2 - 2)).card : ℝ) ≤
          Real.log p * ∑ k ∈ Finset.Icc 1 (Nat.log p (X ^ 2)),
            ((nu2 (p ^ k) : ℝ) * X / (p : ℝ) ^ k + 4) := by
        gcongr with k hk
        exact happrox k hk
      -- Split `∑_{k=1}^{L}` into `k = 1` and `k ∈ Icc 2 L`.
      set L := Nat.log p (X ^ 2)
      have hmain_split :
          Real.log p * ∑ k ∈ Finset.Icc 1 L, (nu2 (p ^ k) : ℝ) * X / (p : ℝ) ^ k ≤
          (X : ℝ) * ((nu2 p : ℝ) * Real.log p / p) +
          2 * (X : ℝ) * ∑ k ∈ Finset.Icc 2 L, Real.log p / (p : ℝ) ^ k := by
        by_cases hL : L = 0
        · rw [hL]
          simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0),
            Finset.Icc_eq_empty (by norm_num : ¬ (2 : ℕ) ≤ 0), Finset.sum_empty, mul_zero,
              add_zero]
          positivity
        · have hIcc : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), mul_add]
          have hk1_eq : Real.log p * ((nu2 (p ^ 1) : ℝ) * X / (p : ℝ) ^ 1) =
              (X : ℝ) * ((nu2 p : ℝ) * Real.log p / p) := by simp; ring
          rw [hk1_eq]
          refine add_le_add_right ?_ _
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          have hnu_le : nu2 (p ^ k) ≤ 2 := by
            by_cases hp2 : p = 2
            · subst hp2; rw [nu2_two_pow_eq_zero hk.1]; omega
            · exact nu2_prime_pow_le_two hp_prime hp2 (by omega)
          have hnu_real : (nu2 (p ^ k) : ℝ) ≤ 2 := by exact_mod_cast hnu_le
          have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp_prime.pos) k
          calc Real.log p * ((nu2 (p ^ k) : ℝ) * X / (p : ℝ) ^ k)
              = (nu2 (p ^ k) : ℝ) * ((X : ℝ) * (Real.log p / (p : ℝ) ^ k)) := by ring
            _ ≤ 2 * ((X : ℝ) * (Real.log p / (p : ℝ) ^ k)) := by gcongr
            _ = 2 * (X : ℝ) * (Real.log p / (p : ℝ) ^ k) := by ring
      have herr_le : Real.log p * ∑ _k ∈ Finset.Icc 1 L,
        (4 : ℝ) ≤ 8 * Real.log (X + 1 : ℕ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hL_log : (L : ℝ) * Real.log p ≤ 2 * Real.log (X + 1 : ℕ) := by
          have hpow : p ^ L ≤ X ^ 2 := Nat.pow_log_le_self p (by positivity)
          have hpow_r : ((p : ℝ) ^ L) ≤ ((X : ℝ) ^ 2) := by exact_mod_cast hpow
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
          have hlog1 : Real.log ((p : ℝ) ^ L) ≤ Real.log ((X : ℝ) ^ 2) :=
            Real.log_le_log (pow_pos hp_pos L) hpow_r
          rw [Real.log_pow, Real.log_pow] at hlog1
          push_cast at hlog1
          have hlog_mono : Real.log (X : ℝ) ≤ Real.log (X + 1 : ℕ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (show X ≤ X + 1 by omega))
          linarith
        have hcard : ((L + 1 - 1 : ℕ) : ℝ) = L := by simp
        rw [hcard]
        linarith
      rw [Finset.sum_add_distrib, mul_add] at h1
      linarith
    have hpi_bound : (((Finset.Icc 1 (X + 1)).filter Nat.Prime).card : ℝ) *
      Real.log (X + 1 : ℕ) ≤
        2 * (Real.log 4 + 1) * (X + 1 : ℕ) := primeCounting_mul_log_le (by omega)
    have hmert_bound :
        (∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime, (nu2 p : ℝ) * Real.log p / p) ≤
        Real.log X + Real.log 2 / 2 + 1 +
          (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4))) := by
      have h2_mem : 2 ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      have hnu_split :
          (∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime, (nu2 p : ℝ) * Real.log p / p) =
          Real.log 2 / 2 +
          ∑ p ∈ (Finset.Icc 1 (X + 1)).filter (fun p => p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 7)),
            2 * Real.log p / p := by
        rw [← Finset.add_sum_erase _ _ h2_mem]
        have h2_term : (nu2 2 : ℝ) * Real.log (2 : ℕ) / (2 : ℕ) = Real.log 2 / 2 := by
          rw [nu2_two]; simp
        rw [h2_term]
        congr 1
        rw [← Finset.filter_erase, Finset.sum_filter]
        symm
        rw [Finset.sum_filter]
        have hcongr : ∀ p ∈ (Finset.Icc 1 (X + 1)).erase 2,
            (if p.Prime then (nu2 p : ℝ) * Real.log p / p else 0) =
            if p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 7) then 2 * Real.log p / p else 0 := by
          intro p hp
          have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
          by_cases hpr : p.Prime
          · have hodd : p % 2 = 1 := by
              rcases hpr.eq_two_or_odd with rfl | h
              · exact absurd rfl hp2
              · exact h
            have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
            rcases hmod with h | h | h | h
            · rw [ite_eq_left hpr, ite_eq_left ⟨hpr, Or.inl h⟩, nu2_prime_eq_two hpr (Or.inl h)];
                norm_num
            · rw [ite_eq_left hpr, ite_eq_right (by omega), nu2_prime_eq_zero hpr (Or.inl h)]; simp
            · rw [ite_eq_left hpr, ite_eq_right (by omega), nu2_prime_eq_zero hpr (Or.inr h)]; simp
            · rw [ite_eq_left hpr, ite_eq_left ⟨hpr, Or.inr h⟩, nu2_prime_eq_two hpr (Or.inr h)];
                norm_num
          · simp [hpr]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega,
          by omega⟩ : 2 ∈ Finset.Icc 1 (X + 1))]
        simp only [Nat.prime_two, Nat.reduceMod, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          or_self, and_false, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun p hp => (hcongr p hp).symm
      rw [hnu_split]
      have hmert := mertens_chi8_upper (X + 1) (by omega)
      have hlog_step : Real.log (X + 1 : ℕ) ≤ Real.log X + 1 := by
        have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
        have hX1_pos : (0 : ℝ) < (X + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hX1_pos hX_pos)
        rw [Real.log_div hX1_pos.ne' hX_pos.ne'] at h1
        have h2 : ((X + 1 : ℕ) : ℝ) / X - 1 ≤ 1 := by
          push_cast
          rw [add_div, div_self hX_pos.ne']
          have h1X : (1 : ℝ) / X ≤ 1 :=
            (div_le_one hX_pos).mpr (by exact_mod_cast (show 1 ≤ X by omega))
          linarith
        linarith
      linarith
    have htail_bound :
        (∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 2 (Nat.log p (X ^ 2)), Real.log p / (p : ℝ) ^ k) ≤ 8 := by
      calc ∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 2 (Nat.log p (X ^ 2)), Real.log p / (p : ℝ) ^ k
          ≤ ∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
              ∑ k ∈ Finset.Icc 2 (Nat.log 2 (X ^ 2)), Real.log p / (p : ℝ) ^ k := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.mem_filter] at hp
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by
              exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.one_le)) (by positivity))
            intro k hk
            rw [Finset.mem_Icc] at hk ⊢
            exact ⟨hk.1, hk.2.trans (Nat.log_anti_left (by norm_num : 1 < 2) hp.2.two_le)⟩
        _ ≤ 8 := sum_prime_pow_log_div_le (X + 1) (Nat.log 2 (X ^ 2))
    calc ∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
            Real.log p * ∑ k ∈ Finset.Icc 1 (Nat.log p (X ^ 2)),
              (((Finset.Icc 2 X).filter (fun m => p ^ k ∣ m ^ 2 - 2)).card : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
            ((X : ℝ) * ((nu2 p : ℝ) * Real.log p / p) +
              2 * (X : ℝ) *
                (∑ k ∈ Finset.Icc 2 (Nat.log p (X ^ 2)), Real.log p / (p : ℝ) ^ k) +
              8 * Real.log (X + 1 : ℕ)) := Finset.sum_le_sum hcard_le
      _ = (X : ℝ) *
          (∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime, (nu2 p : ℝ) * Real.log p / p) +
          2 * (X : ℝ) * (∑ p ∈ (Finset.Icc 1 (X + 1)).filter Nat.Prime,
            ∑ k ∈ Finset.Icc 2 (Nat.log p (X ^ 2)), Real.log p / (p : ℝ) ^ k) +
          8 * ((((Finset.Icc 1 (X + 1)).filter Nat.Prime).card : ℝ) * Real.log (X + 1 : ℕ)) :=
            by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) * (Real.log X + Real.log 2 / 2 + 1 +
            (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4)))) +
          2 * (X : ℝ) * 8 +
          8 * (2 * (Real.log 4 + 1) * (X + 1 : ℕ)) := by
          have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
          nlinarith
      _ ≤ (X : ℝ) * (Real.log X + Real.log 2 / 2 + 1 +
            (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4))) + 16 + 32 * (Real.log 4 + 1)) := by
          have hX1 : ((X + 1 : ℕ) : ℝ) ≤ 2 * X := by
            push_cast
            have : (2 : ℝ) ≤ X := by exact_mod_cast hX
            linarith
          have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          nlinarith
  -- Step 4: Combine with `sum_log_sq_sub_two_ge`.
  have hstirling := sum_log_sq_sub_two_ge hX
  rw [hsmall_eq] at hsplit
  dsimp only [C₃]
  linarith

end PartD_Chebyshev

section PartE_SieveN2

/-- Harmonic sum lower bound: `log N ≤ ∑_{k=1}^N 1/k` for `1 ≤ N`. -/
lemma sum_inv_Icc_ge_log {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k := by
  suffices h : Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k by
    have hmono : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show N ≤ N + 1 by omega))
    linarith
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
    have h1 : Real.log (2 : ℝ) ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at h1 ⊢
    linarith
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hn2_pos : (0 : ℝ) < (n + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn2_pos hn1_pos)
    rw [Real.log_div hn2_pos.ne' hn1_pos.ne'] at hlog
    have hdiff : ((n + 2 : ℕ) : ℝ) / (n + 1 : ℕ) - 1 = 1 / (n + 1 : ℕ) := by
      push_cast; field_simp; ring
    linarith

/-- Telescoping bound: `∑_{n=2}^N 1 / n^2 ≤ 1`. -/
lemma sum_inv_sq_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  suffices hstrong : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 - 1 / (M : ℝ) by
    by_cases hN : 1 ≤ N
    · have h := hstrong N hN
      have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    · have : N = 0 := by omega
      subst this; simp
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 /
      ((k + 1 : ℕ) : ℝ) := by
      rw [show 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
          1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by push_cast; field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    linarith

/-- The Dirichlet convolution `1 * chi8`: `rChi8 n = ∑ d ∣ n, chi8 d`. -/
def rChi8 (n : ℕ) : ℝ := ∑ d ∈ n.divisors, chi8 d

lemma rChi8_one : rChi8 1 = 1 := by simp [rChi8, chi8]

lemma rChi8_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    rChi8 (a * b) = rChi8 a * rChi8 b := by
  unfold rChi8
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [Finset.sum_mul]
  have hprod : ∑ d ∈ a.divisors, (chi8 d * ∑ e ∈ b.divisors, chi8 e) =
      ∑ x ∈ a.divisors ×ˢ b.divisors, chi8 (x.1 * x.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => (chi8_mul d e).symm
  rw [hprod]
  symm
  refine Finset.sum_nbij (fun x : ℕ × ℕ => x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [Finset.mem_product, Nat.mem_divisors] at hx ⊢
    exact ⟨Nat.mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero ha hb⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx₁ hx₂
    dsimp only at hEq
    have hcop1 : x₁.1.Coprime x₂.2 :=
      (hab.coprime_dvd_left hx₁.1.1).coprime_dvd_right hx₂.2.1
    have hcop2 : x₂.1.Coprime x₁.2 :=
      (hab.coprime_dvd_left hx₂.1.1).coprime_dvd_right hx₁.2.1
    have h1 : x₁.1 ∣ x₂.1 := hcop1.dvd_of_dvd_mul_right ⟨x₁.2, by linarith⟩
    have h2 : x₂.1 ∣ x₁.1 := hcop2.dvd_of_dvd_mul_right ⟨x₂.2, by linarith⟩
    have hx1_eq : x₁.1 = x₂.1 := Nat.dvd_antisymm h1 h2
    have hx1_pos : 0 < x₁.1 := Nat.pos_of_dvd_of_pos hx₁.1.1 (Nat.pos_of_ne_zero ha)
    have hx2_eq : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [hx1_eq] at hEq ⊢; exact hEq)
    exact Prod.ext hx1_eq hx2_eq
  · intro d hd
    simp only [Finset.mem_coe, Nat.mem_divisors] at hd
    refine ⟨(d.gcd a, d.gcd b), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩
    · dsimp only
      rw [← hab.gcd_mul d, Nat.gcd_eq_left hd.1]

lemma rChi8_prime_pow_eq_sum {p : ℕ} (hp : p.Prime) (e : ℕ) :
    rChi8 (p ^ e) = ∑ j ∈ Finset.range (e + 1), chi8 (p ^ j) := by
  unfold rChi8
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

lemma rChi8_two_pow (e : ℕ) : rChi8 (2 ^ e) = 1 := by
  rw [rChi8_prime_pow_eq_sum Nat.prime_two e]
  rw [Finset.sum_range_succ']
  have hzero : ∑ j ∈ Finset.range e, chi8 (2 ^ (j + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    rw [h2, chi8_mul]
    simp [chi8]
  rw [hzero, zero_add]
  simp [chi8]

lemma chi8_pow (a e : ℕ) : chi8 (a ^ e) = chi8 a ^ e := by
  induction e with
  | zero => simp [chi8]
  | succ k ih => rw [pow_succ, pow_succ, chi8_mul, ih]

lemma rChi8_prime_pow_mod35 {p : ℕ} (hp : p.Prime) (h : p % 8 = 3 ∨ p % 8 = 5) (e : ℕ) :
    rChi8 (p ^ e) = if Even e then 1 else 0 := by
  rw [rChi8_prime_pow_eq_sum hp e]
  have hchi : chi8 p = -1 := by rcases h with h | h <;> simp [chi8, h]
  have hsum : ∑ j ∈ Finset.range (e + 1), chi8 (p ^ j) =
      ∑ j ∈ Finset.range (e + 1), (-1 : ℝ) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chi8_pow, hchi]
  rw [hsum]
  clear hsum
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      rw [ite_eq_left hk, ite_eq_right hk1]
      obtain ⟨m, rfl⟩ := hk
      have : (-1 : ℝ) ^ (m + m + 1) = -1 := by
        rw [pow_succ, ← two_mul, pow_mul]; norm_num
      linarith
    · have hk1 : Even (k + 1) := by rwa [Nat.even_add_one]
      rw [ite_eq_right hk, ite_eq_left hk1]
      obtain ⟨m, hm⟩ := hk1
      rw [hm, ← two_mul, pow_mul]; norm_num

lemma rChi8_prime_pow_mod17 {p : ℕ} (hp : p.Prime) (h : p % 8 = 1 ∨ p % 8 = 7) (e : ℕ) :
    rChi8 (p ^ e) = (e + 1 : ℝ) := by
  rw [rChi8_prime_pow_eq_sum hp e]
  have hchi : chi8 p = 1 := by rcases h with h | h <;> simp [chi8, h]
  have hsum : ∑ j ∈ Finset.range (e + 1), chi8 (p ^ j) =
      ∑ _j ∈ Finset.range (e + 1), (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chi8_pow, hchi, one_pow]
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; rfl

/-- `rChi8` factors over prime powers of `n ≥ 1`. -/
lemma rChi8_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    rChi8 n = ∏ p ∈ n.primeFactors, rChi8 (p ^ n.factorization p) := by
  have h := Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← h]
  simp only [Finsupp.prod, Nat.support_factorization]
  have hpair : (n.primeFactors : Set ℕ).Pairwise fun p q =>
      (p ^ n.factorization p).Coprime (q ^ n.factorization q) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  clear h hn
  revert hpair
  generalize n.primeFactors = S
  intro hpair
  induction S using Finset.induction with
  | empty => simp [rChi8_one]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hcop : (p ^ n.factorization p).Coprime (∏ q ∈ s, q ^ n.factorization q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact hpair (Finset.mem_insert_self p s) (Finset.mem_insert_of_mem hq)
        (fun h => hp (h ▸ hq))
    rw [rChi8_mul_of_coprime hcop, ih (hpair.mono (Finset.subset_insert p s))]

/-- `nu2` factors over prime powers of `n ≥ 1`. -/
lemma nu2_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    nu2 n = ∏ p ∈ n.primeFactors, nu2 (p ^ n.factorization p) := by
  have h := Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← h]
  simp only [Finsupp.prod, Nat.support_factorization]
  have hpair : (n.primeFactors : Set ℕ).Pairwise fun p q =>
      (p ^ n.factorization p).Coprime (q ^ n.factorization q) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  clear h hn
  revert hpair
  generalize n.primeFactors = S
  intro hpair
  induction S using Finset.induction with
  | empty => simp [nu2_one]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hcop : (p ^ n.factorization p).Coprime (∏ q ∈ s, q ^ n.factorization q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact hpair (Finset.mem_insert_self p s) (Finset.mem_insert_of_mem hq)
        (fun h => hp (h ▸ hq))
    rw [nu2_mul_of_coprime hcop, ih (hpair.mono (Finset.subset_insert p s))]

/-- `0 ≤ rChi8 (p^e)` for every prime `p`. -/
lemma rChi8_prime_pow_nonneg {p : ℕ} (hp : p.Prime) (e : ℕ) : 0 ≤ rChi8 (p ^ e) := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [rChi8_two_pow]; norm_num
  · have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hmod with h | h | h | h
    · rw [rChi8_prime_pow_mod17 hp (Or.inl h)]; positivity
    · rw [rChi8_prime_pow_mod35 hp (Or.inl h)]; split_ifs <;> norm_num
    · rw [rChi8_prime_pow_mod35 hp (Or.inr h)]; split_ifs <;> norm_num
    · rw [rChi8_prime_pow_mod17 hp (Or.inr h)]; positivity

lemma rChi8_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ rChi8 n := by
  rw [rChi8_eq_prod_primeFactors (by omega)]
  exact Finset.prod_nonneg fun p hp => rChi8_prime_pow_nonneg (Nat.prime_of_mem_primeFactors hp) _

/-- If `m ∣ n` and `nu2 m = 0`, then `nu2 n = 0` (any root mod `n` reduces mod `m`). -/
lemma nu2_eq_zero_of_dvd {m n : ℕ} (hmn : m ∣ n) (hm0 : nu2 m = 0) : nu2 n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; exact nu2_zero
  rw [nu2, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm0 ⊢
  intro r hr hsq
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmn (Nat.pos_of_ne_zero hn0)
  have hred : ((r % m : ℕ) : ZMod m) ^ 2 = 2 := by
    have hcast := congr_arg (ZMod.castHom hmn (ZMod m)) hsq
    simp only [map_pow, map_natCast, map_ofNat] at hcast
    rw [ZMod.natCast_mod]
    exact hcast
  exact hm0 (Finset.mem_range.mpr (Nat.mod_lt r hm_pos)) hred

/-- Pointwise bound `nu2 n ≤ rChi8 n` for all `n ≥ 1`. -/
lemma nu2_le_rChi8 {n : ℕ} (hn : 1 ≤ n) : (nu2 n : ℝ) ≤ rChi8 n := by
  rw [nu2_eq_prod_primeFactors (by omega), rChi8_eq_prod_primeFactors (by omega), Nat.cast_prod]
  refine Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (by rwa [Nat.support_factorization]))
  rcases hpr.eq_two_or_odd with rfl | hodd
  · rw [rChi8_two_pow]
    by_cases h1 : n.factorization 2 = 1
    · rw [h1, pow_one, nu2_two]; norm_num
    · rw [nu2_two_pow_eq_zero (by omega)]; norm_num
  · have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases hmod with h | h | h | h
    · rw [rChi8_prime_pow_mod17 hpr (Or.inl h)]
      have hnu := nu2_prime_pow_le_two hpr (by omega) he
      have hnu_r : (nu2 (p ^ n.factorization p) : ℝ) ≤ 2 := by exact_mod_cast hnu
      have he_r : (1 : ℝ) ≤ n.factorization p := by exact_mod_cast he
      linarith
    · have h0 : nu2 (p ^ n.factorization p) = 0 :=
        nu2_eq_zero_of_dvd (dvd_pow_self p (by omega)) (nu2_prime_eq_zero hpr (Or.inl h))
      rw [h0, Nat.cast_zero]
      exact rChi8_prime_pow_nonneg hpr _
    · have h0 : nu2 (p ^ n.factorization p) = 0 :=
        nu2_eq_zero_of_dvd (dvd_pow_self p (by omega)) (nu2_prime_eq_zero hpr (Or.inr h))
      rw [h0, Nat.cast_zero]
      exact rChi8_prime_pow_nonneg hpr _
    · rw [rChi8_prime_pow_mod17 hpr (Or.inr h)]
      have hnu := nu2_prime_pow_le_two hpr (by omega) he
      have hnu_r : (nu2 (p ^ n.factorization p) : ℝ) ≤ 2 := by exact_mod_cast hnu
      have he_r : (1 : ℝ) ≤ n.factorization p := by exact_mod_cast he
      linarith

/-- Swapping `∑_{n=1}^N rChi8 n / n = ∑_{a=1}^N (1 / a) * ∑_{d=1}^{N/a} chi8 d / d`. -/
lemma sum_rChi8_div_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, rChi8 n / (n : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a * ∑ d ∈ Finset.Icc 1 (N / a),
        chi8 d / (d : ℝ) := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, rChi8 n / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
        if d ∣ n then chi8 d / (n : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [rChi8, Finset.sum_div, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdn, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega),
        (Nat.le_of_dvd (by omega) hdn).trans hn.2⟩, hdn⟩
    · rintro ⟨_, hdn⟩
      exact ⟨hdn, by omega⟩
  rw [h1]
  have h2 : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
    (if d ∣ n then chi8 d / (n : ℝ) else 0) =
      ∑ a ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / a), chi8 d / ((a * d : ℕ) : ℝ) := by
    -- Bijection `(a, d) ↦ (a * d, d)` on `{(n, d) | d ∣ n}`.
    rw [← Finset.sum_product']
    have hfilt : ∑ x ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun x => x.2 ∣ x.1),
        chi8 x.2 / (x.1 : ℝ) =
        ∑ x ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          if x.2 ∣ x.1 then chi8 x.2 / (x.1 : ℝ) else 0 := Finset.sum_filter _ _
    rw [← hfilt, ← Finset.sum_sigma (Finset.Icc 1 N) (fun a => Finset.Icc 1 (N / a))
      (fun y : Σ _ : ℕ, ℕ => chi8 y.2 / ((y.1 * y.2 : ℕ) : ℝ))]
    refine Finset.sum_nbij (fun x => ⟨x.1 / x.2, x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      have ha_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hx.2) (by omega)
      have ha_le : x.1 / x.2 ≤ N := (Nat.div_le_self x.1 x.2).trans hx.1.1.2
      have hd_le : x.2 ≤ N / (x.1 / x.2) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        rw [mul_comm, Nat.div_mul_cancel hx.2]
        exact hx.1.1.2
      exact ⟨⟨ha_pos, ha_le⟩, ⟨hx.1.2.1, hd_le⟩⟩
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hx₁ hx₂
      have hd : x₁.2 = x₂.2 := congr_arg Sigma.snd hEq
      have hq : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congr_arg Sigma.fst hEq
      have hn : x₁.1 = x₂.1 := by
        calc x₁.1 = x₁.1 / x₁.2 * x₁.2 := (Nat.div_mul_cancel hx₁.2).symm
          _ = x₂.1 / x₂.2 * x₂.2 := by rw [hq, hd]
          _ = x₂.1 := Nat.div_mul_cancel hx₂.2
      exact Prod.ext hn hd
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hy
      refine ⟨(y.1 * y.2, y.2), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hmul_le : y.1 * y.2 ≤ N := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < y.1)).mp hy.2.2
          linarith
        have hmul_ge : 1 ≤ y.1 * y.2 := Nat.mul_pos (by omega) (by omega)
        have hd_le : y.2 ≤ N := (Nat.le_mul_of_pos_left y.2 (by omega : 0 < y.1)).trans hmul_le
        exact ⟨⟨⟨hmul_ge, hmul_le⟩, ⟨hy.2.1, hd_le⟩⟩, dvd_mul_left y.2 y.1⟩
      · simp only [Nat.mul_div_cancel _ (by omega : 0 < y.2)]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      simp only [Nat.div_mul_cancel hx.2]
  rw [h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  push_cast; ring

lemma sum_rChi8_div_ge {N : ℕ} (hN : 1 ≤ N) :
    (1 / 3 : ℝ) * Real.log N ≤ ∑ n ∈ Finset.Icc 1 N, rChi8 n / (n : ℝ) := by
  rw [sum_rChi8_div_eq]
  calc (1 / 3 : ℝ) * Real.log N
      ≤ (1 / 3 : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a := by
        gcongr; exact sum_inv_Icc_ge_log hN
    _ = ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a * (1 / 3) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a * ∑ d ∈ Finset.Icc 1 (N / a),
        chi8 d / (d : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.mem_Icc] at ha
        gcongr
        exact sum_chi8_div_ge_one_third (Nat.div_pos ha.2 (by omega))

lemma sum_rChi8_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, rChi8 n / (n : ℝ) ≤ 2 * (Real.log N + 1) := by
  rw [sum_rChi8_div_eq]
  calc ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a * ∑ d ∈ Finset.Icc 1 (N / a), chi8 d / (d : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a * 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        gcongr
        exact (le_abs_self _).trans (abs_sum_chi8_div_le_two _)
    _ = 2 * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ 2 * (Real.log N + 1) := by gcongr; exact sum_inv_Icc_le_log_add_one hN

/-- Submultiplicativity bound: `nu2 (d * j) ≤ 2 ^ ω(d) * nu2 j` for `d, j ≥ 1`. -/
lemma nu2_mul_le {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    nu2 (d * j) ≤ 2 ^ d.primeFactors.card * nu2 j := by
  -- Induction on `d.primeFactors.card` by peeling off prime powers of `d`?
  -- Even cleaner: compare prime by prime using `nu2_eq_prod_primeFactors`!
  have hdj : d * j ≠ 0 := by positivity
  rw [nu2_eq_prod_primeFactors hdj, nu2_eq_prod_primeFactors (by omega : j ≠ 0)]
  have hpf_union : (d * j).primeFactors = d.primeFactors ∪ j.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  rw [hpf_union]
  have hsplit : ∏ p ∈ d.primeFactors ∪ j.primeFactors, nu2 (p ^ (d * j).factorization p) =
      (∏ p ∈ d.primeFactors, nu2 (p ^ (d * j).factorization p)) *
      (∏ p ∈ j.primeFactors \ d.primeFactors, nu2 (p ^ (d * j).factorization p)) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_self_eq_union]
  rw [hsplit]
  have h2pow : 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (2 : ℕ) := by simp
  have hj_split : ∏ p ∈ j.primeFactors, nu2 (p ^ j.factorization p) =
      (∏ p ∈ d.primeFactors ∩ j.primeFactors, nu2 (p ^ j.factorization p)) *
      (∏ p ∈ j.primeFactors \ d.primeFactors, nu2 (p ^ j.factorization p)) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun p hp1 hp2 => by
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hp1 hp2; exact hp2.2 hp1.1)]
    congr 1
    ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [h2pow, hj_split, ← mul_assoc]
  have hright : ∏ p ∈ j.primeFactors \ d.primeFactors, nu2 (p ^ (d * j).factorization p) =
      ∏ p ∈ j.primeFactors \ d.primeFactors, nu2 (p ^ j.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Finset.mem_sdiff] at hp
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hdp : d.factorization p = 0 := by
      by_contra h0
      exact hp.2 (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h0)
    rw [hdp, zero_add]
  rw [hright]
  refine Nat.mul_le_mul_right _ ?_
  have hleft : ∏ p ∈ d.primeFactors, nu2 (p ^ (d * j).factorization p) ≤
      (∏ _p ∈ d.primeFactors, (2 : ℕ)) *
      ∏ p ∈ d.primeFactors ∩ j.primeFactors, nu2 (p ^ j.factorization p) := by
    have hsub_prod : (∏ p ∈ d.primeFactors ∩ j.primeFactors, nu2 (p ^ j.factorization p)) =
        ∏ p ∈ d.primeFactors,
          if p ∈ j.primeFactors then nu2 (p ^ j.factorization p) else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext p; simp [Finset.mem_inter, Finset.mem_filter]
    rw [hsub_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hle2 : nu2 (p ^ (d * j).factorization p) ≤ 2 := by
      have he : 1 ≤ (d * j).factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
        have h1 : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rwa [Nat.support_factorization]))
        omega
      by_cases hp2 : p = 2
      · subst hp2
        by_cases h1 : (d * j).factorization 2 = 1
        · rw [h1, pow_one, nu2_two]; omega
        · rw [nu2_two_pow_eq_zero (by omega)]; omega
      · exact nu2_prime_pow_le_two hpr hp2 he
    split_ifs with hpj
    · by_cases h0 : nu2 (p ^ j.factorization p) = 0
      · have hdvd : p ^ j.factorization p ∣ p ^ (d * j).factorization p := by
          apply Nat.pow_dvd_pow
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
          omega
        rw [nu2_eq_zero_of_dvd hdvd h0]; omega
      · omega
    · simpa using hle2
  exact hleft

/-- Any prime `p ≡ ±1 (mod 8)` satisfies `7 ≤ p`. -/
lemma seven_le_of_prime_mod17 {p : ℕ} (hp : p.Prime) (h : p % 8 = 1 ∨ p % 8 = 7) : 7 ≤ p := by
  have hp2 := hp.two_le
  by_contra hlt
  interval_cases p <;> simp_all [Nat.Prime]

/-- The sieve prime product `P_sieve y k = ∏_{p ≤ y, p prime, p ≡ ±1 (8), p ∤ k} p`. -/
def P_sieve (y k : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Icc 1 y).filter
    (fun q => q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧ ¬ q ∣ k), q

lemma P_sieve_squarefree (y k : ℕ) : Squarefree (P_sieve y k) := by
  unfold P_sieve
  have hpr : ∀ q ∈ (Finset.Icc 1 y).filter
    (fun q => q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧ ¬ q ∣ k),
      q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  revert hpr
  generalize (Finset.Icc 1 y).filter
    (fun q => q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) ∧ ¬ q ∣ k) = S
  intro hpr
  induction S using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_pr : p.Prime := hpr p (Finset.mem_insert_self p s)
    have hs_sq : Squarefree (∏ q ∈ s, q) := ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun h =>
        hp (h ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, hs_sq⟩

lemma prime_dvd_P_sieve_iff {y k p : ℕ} (hp : p.Prime) :
    p ∣ P_sieve y k ↔ p ≤ y ∧ (p % 8 = 1 ∨ p % 8 = 7) ∧ ¬ p ∣ k := by
  unfold P_sieve
  rw [hp.prime.dvd_finsetProd_iff (fun q => q)]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨q, ⟨⟨_, hqy⟩, hq_pr, hq_mod, hq_ndvd⟩, hpq⟩
    have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
    subst hEq
    exact ⟨hqy, hq_mod, hq_ndvd⟩
  · rintro ⟨hpy, hmod, hndvd⟩
    exact ⟨p, ⟨⟨hp.one_le, hpy⟩, hp, hmod, hndvd⟩, dvd_refl p⟩

lemma coprime_P_sieve_self (y k : ℕ) : (P_sieve y k).Coprime k := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  exact ((prime_dvd_P_sieve_iff hp).mp h1).2.2 h2

/-- The multiplicative density function `nuFunc d = 2 ^ ω(d) / d` (with `nuFunc 0 = 0`). -/
noncomputable def nuFunc : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else (2 : ℝ) ^ d.primeFactors.card / (d : ℝ)
  map_zero' := by simp

lemma nuFunc_apply_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    nuFunc d = (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  simp [nuFunc, hd]

lemma nuFunc_isMultiplicative : nuFunc.IsMultiplicative := by
  refine ⟨by simp [nuFunc], fun {a b} hab => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [nuFunc]
  by_cases hb : b = 0
  · subst hb; simp [nuFunc]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  rw [nuFunc_apply_of_ne_zero hab0, nuFunc_apply_of_ne_zero ha, nuFunc_apply_of_ne_zero hb]
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hab.disjoint_primeFactors,
    pow_add, Nat.cast_mul]
  ring

lemma nuFunc_prime {p : ℕ} (hp : p.Prime) : nuFunc p = 2 / (p : ℝ) := by
  rw [nuFunc_apply_of_ne_zero hp.ne_zero, hp.primeFactors, Finset.card_singleton, pow_one]

/-- For `d ∣ P_sieve y k`, `nu2 d = 2 ^ d.primeFactors.card`. -/
lemma nu2_eq_two_pow_of_dvd_P_sieve {y k d : ℕ} (hd : d ∣ P_sieve y k) :
    nu2 d = 2 ^ d.primeFactors.card := by
  have hd_sq : Squarefree d := Squarefree.squarefree_of_dvd hd (P_sieve_squarefree y k)
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  rw [nu2_eq_prod_primeFactors hd0]
  have hcard : 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (2 : ℕ) := by simp
  rw [hcard]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hpP : p ∣ P_sieve y k := dvd_trans hpd hd
  have hfac1 : d.factorization p = 1 := by
    have hge : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization]))
    have hle : d.factorization p ≤ 1 := by
      by_contra hgt
      have hsq_dvd : p ^ 2 ∣ d := (hpr.pow_dvd_iff_le_factorization hd0).mpr (by omega)
      have hunit : IsUnit p := hd_sq p (by simpa [sq] using hsq_dvd)
      exact hpr.not_isUnit hunit
    omega
  rw [hfac1, pow_one]
  exact nu2_prime_eq_two hpr ((prime_dvd_P_sieve_iff hpr).mp hpP).2.1

/-- Explicit Selberg term `g(l) = ∏_{p ∈ l.primeFactors} (2 / (p - 2))` for `l ∣ P_sieve y k`.
-/
noncomputable def gTerm (l : ℕ) : ℝ :=
  if l = 0 then 0 else ∏ p ∈ l.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

lemma gTerm_one : gTerm 1 = 1 := by simp [gTerm]

lemma gTerm_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    gTerm (a * b) = gTerm a * gTerm b := by
  by_cases ha : a = 0
  · subst ha; simp [gTerm]
  by_cases hb : b = 0
  · subst hb; simp [gTerm]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [gTerm, hab0, ha, hb, ↓reduceIte]
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

lemma gTerm_nonneg_of_dvd_P_sieve {y k l : ℕ} (hl : l ∣ P_sieve y k) : 0 ≤ gTerm l := by
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero (P_sieve_squarefree y k).ne_zero hl
  simp only [gTerm, hl0, ↓reduceIte]
  refine Finset.prod_nonneg fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp7 := seven_le_of_prime_mod17 hpr ((prime_dvd_P_sieve_iff hpr).mp
    (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hl)).2.1
  have : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  exact div_nonneg (by norm_num) (by linarith)

lemma two_pow_div_le_gTerm_of_dvd_P_sieve {y k l : ℕ} (hl : l ∣ P_sieve y k) :
    (2 : ℝ) ^ l.primeFactors.card / (l : ℝ) ≤ gTerm l := by
  have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hl (P_sieve_squarefree y k)
  have hl0 : l ≠ 0 := hl_sq.ne_zero
  simp only [gTerm, hl0, ↓reduceIte]
  have hl_prod : (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hl_sq]
  rw [hl_prod, show (2 : ℝ) ^ l.primeFactors.card = ∏ _p ∈ l.primeFactors, (2 : ℝ) by simp,
    ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp7 := seven_le_of_prime_mod17 hpr ((prime_dvd_P_sieve_iff hpr).mp
    (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hl)).2.1
  have hp_r : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  gcongr
  · linarith
  · linarith

/-- For `e ≥ 1`, `e + 1 ≤ 2 ^ e`. -/
lemma add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ k ih =>
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [pow_succ]; omega

/-- For prime `p ≥ 7` and any `K`, `∑_{e=2}^K (e + 1) / p^e ≤ 8 / p^2`. -/
lemma sum_pow_ge_two_rChi8_le {p K : ℕ} (hp7 : 7 ≤ p) :
    ∑ e ∈ Finset.Icc 2 K, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e ≤ 8 / (p : ℝ) ^ 2 := by
  have hp_r : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have hp_pos : (0 : ℝ) < p := by linarith
  have hstep : ∀ e ∈ Finset.Icc 2 K,
    ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e ≤ (2 / (p : ℝ)) ^ e := by
    intro e _
    rw [div_pow]
    gcongr
    exact_mod_cast add_one_le_two_pow e
  calc ∑ e ∈ Finset.Icc 2 K, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e
      ≤ ∑ e ∈ Finset.Icc 2 K, (2 / (p : ℝ)) ^ e := Finset.sum_le_sum hstep
    _ ≤ (2 / (p : ℝ)) ^ 2 / (1 - 2 / (p : ℝ)) := by
        suffices hstrong : ∀ M : ℕ, 1 ≤ M →
            ∑ e ∈ Finset.Icc 2 M, (2 / (p : ℝ)) ^ e ≤
              (2 / (p : ℝ)) ^ 2 / (1 - 2 / (p : ℝ)) -
              (2 / (p : ℝ)) ^ (M + 1) / (1 - 2 / (p : ℝ)) by
          by_cases hK : 1 ≤ K
          · have h := hstrong K hK
            have h1 : (0 : ℝ) < 1 - 2 / (p : ℝ) := by
              rw [sub_pos, div_lt_one hp_pos]; linarith
            have h2 : (0 : ℝ) ≤ (2 / (p : ℝ)) ^ (K + 1) / (1 - 2 / (p : ℝ)) := by positivity
            linarith
          · have : K = 0 := by omega
            subst this; simp
            have h1 : (0 : ℝ) < 1 - 2 / (p : ℝ) := by
              rw [sub_pos, div_lt_one hp_pos]; linarith
            positivity
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have h1 : (1 - 2 / (p : ℝ)) ≠ 0 := by
            have : 2 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
            linarith
          have halg : (2 / (p : ℝ)) ^ (m + 1) =
              (2 / (p : ℝ)) ^ (m + 1) / (1 - 2 / (p : ℝ)) -
              (2 / (p : ℝ)) ^ (m + 2) / (1 - 2 / (p : ℝ)) := by
            rw [← sub_div]
            have hnum : (2 / (p : ℝ)) ^ (m + 1) - (2 / (p : ℝ)) ^ (m + 2) =
                (2 / (p : ℝ)) ^ (m + 1) * (1 - 2 / (p : ℝ)) := by
              rw [pow_succ]; ring
            rw [hnum, mul_div_cancel_right₀ _ h1]
          linarith
    _ = 4 / ((p : ℝ) * ((p : ℝ) - 2)) := by
        have h1 : (p : ℝ) - 2 ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ 8 / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith

/-- Euler product upper bound for 2-powerful numbers supported on a finite set of primes `p ≡ ±1
(8)`. -/
lemma sum_pow2_rChi8_div_le_prod (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 7)) (y : ℕ) :
    ∑ c ∈ (Finset.Icc 1 y).filter
      (fun c => ∀ p ∈ c.primeFactors, p ∈ S ∧ 2 ≤ c.factorization p),
      rChi8 c / (c : ℝ) ≤
    ∏ p ∈ S, (1 + ∑ e ∈ Finset.Icc 2 (Nat.log p y), ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e)
      := by
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 y).filter (fun c =>
      ∀ p ∈ c.primeFactors, p ∈ (∅ : Finset ℕ) ∧ 2 ≤ c.factorization p) ⊆ {1} := by
      intro c hc
      rw [Finset.mem_filter, Finset.mem_Icc] at hc
      rw [Finset.mem_singleton]
      by_contra h1
      have hgt1 : 1 < c := by omega
      obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd h1
      have hmem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩
      exact Finset.notMem_empty p (hc.2 p hmem).1
    calc ∑ c ∈ (Finset.Icc 1 y).filter _, rChi8 c / (c : ℝ)
        ≤ ∑ c ∈ ({1} : Finset ℕ), rChi8 c / (c : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun c hc _ => by
            rw [Finset.mem_singleton] at hc; subst hc; simp [rChi8_one]
      _ = 1 := by simp [rChi8_one]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_info := hS p (Finset.mem_insert_self p s)
    have hs_info : ∀ q ∈ s, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7) :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set A :=
      (Finset.Icc 1 y).filter (fun c =>
        ∀ q ∈ c.primeFactors, q ∈ insert p s ∧ 2 ≤ c.factorization q)
    set B := (Finset.Icc 1 y).filter
      (fun c => ∀ q ∈ c.primeFactors, q ∈ s ∧ 2 ≤ c.factorization q)
    set E := insert 0 (Finset.Icc 2 (Nat.log p y))
    have h0_not : 0 ∉ Finset.Icc 2 (Nat.log p y) := by simp
    have hE_sum : ∑ e ∈ E,
      (if e = 0 then (1 : ℝ) else ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) =
        1 + ∑ e ∈ Finset.Icc 2 (Nat.log p y), ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e := by
      simp only [E, Finset.sum_insert h0_not, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mem_Icc] at he
      have : e ≠ 0 := by omega
      simp [this]
    have hsplit_le : ∑ c ∈ A, rChi8 c / (c : ℝ) ≤
        (1 + ∑ e ∈ Finset.Icc 2 (Nat.log p y), ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) *
        ∑ c' ∈ B, rChi8 c' / (c' : ℝ) := by
      rw [← hE_sum, Finset.sum_mul]
      have hprod_eq : ∑ e ∈ E,
        (if e = 0 then (1 : ℝ) else ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) *
            ∑ c' ∈ B, rChi8 c' / (c' : ℝ) =
          ∑ x ∈ E ×ˢ B,
            (if x.1 = 0 then (1 : ℝ) else ((x.1 + 1 : ℕ) : ℝ) / (p : ℝ) ^ x.1) *
            (rChi8 x.2 / (x.2 : ℝ)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun e _ => Finset.mul_sum _ _ _
      rw [hprod_eq]
      let split : ℕ → ℕ × ℕ := fun c => (c.factorization p, c / p ^ c.factorization p)
      have hsplit_prop : ∀ c ∈ A,
          split c ∈ E ×ˢ B ∧
          p ^ (split c).1 * (split c).2 = c ∧
          rChi8 c / (c : ℝ) =
            (if (split c).1 =
              0 then (1 : ℝ) else (((split c).1 + 1 : ℕ) : ℝ) / (p : ℝ) ^ (split c).1) *
            (rChi8 (split c).2 / ((split c).2 : ℝ)) := by
        intro c hc
        rw [Finset.mem_filter, Finset.mem_Icc] at hc
        set e := c.factorization p
        set c' := c / p ^ e
        have hdvd : p ^ e ∣ c := Nat.ordProj_dvd c p
        have hmul : p ^ e * c' = c := Nat.mul_div_cancel' hdvd
        have hc'_pos : 1 ≤ c' :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hp_info.1.pos e)
        have hc'_le : c' ≤ y := (Nat.div_le_self c _).trans hc.1.2
        have hcop : (p ^ e).Coprime c' := by
          refine Nat.Coprime.pow_left e ?_
          rw [hp_info.1.coprime_iff_not_dvd]
          intro hpc'
          have hdvd1 : p ^ (e + 1) ∣ c := by
            rw [← hmul, pow_succ]
            exact Nat.mul_dvd_mul_left (p ^ e) hpc'
          have hle := (hp_info.1.pow_dvd_iff_le_factorization (by omega)).mp hdvd1
          omega
        have he_mem : e ∈ E := by
          simp only [E, Finset.mem_insert, Finset.mem_Icc]
          by_cases h0 : e = 0
          · exact Or.inl h0
          · right
            have hpm : p ∈ c.primeFactors :=
              Nat.support_factorization c ▸ Finsupp.mem_support_iff.mpr h0
            have hge2 := (hc.2 p hpm).2
            have hpow : p ^ e ≤ y := (Nat.le_of_dvd (by omega) hdvd).trans hc.1.2
            exact ⟨hge2, Nat.le_log_of_pow_le hp_info.1.one_lt hpow⟩
        have hc'_mem : c' ∈ B := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hc'_pos, hc'_le⟩, fun q hq => ?_⟩
          have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hq_dvd_c : q ∣ c :=
            hmul ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
          have hq_mem_c : q ∈ c.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_c, by omega⟩
          have hq_ne_p : q ≠ p := by
            intro hqp
            rw [hqp] at hq
            have hpc' : p ∣ c' := Nat.dvd_of_mem_primeFactors hq
            have h1 : p ^ (e + 1) ∣ c := by
              rw [← hmul, pow_succ]; exact Nat.mul_dvd_mul_left _ hpc'
            have := (hp_info.1.pow_dvd_iff_le_factorization (by omega)).mp h1
            omega
          have hq_s : q ∈ s := by
            rcases Finset.mem_insert.mp (hc.2 q hq_mem_c).1 with rfl | h
            · exact absurd rfl hq_ne_p
            · exact h
          have hq_fac : c'.factorization q = c.factorization q := by
            have hpe_ne : p ^ e ≠ 0 := pow_ne_zero _ hp_info.1.ne_zero
            have hc'_ne : c' ≠ 0 := by omega
            have hadd : c.factorization q = (p ^ e).factorization q + c'.factorization q := by
              rw [← hmul, Nat.factorization_mul hpe_ne hc'_ne, Finsupp.add_apply]
            rw [hp_info.1.factorization_pow, Finsupp.single_eq_of_ne hq_ne_p, zero_add] at hadd
            exact hadd.symm
          rw [hq_fac]
          exact ⟨hq_s, (hc.2 q hq_mem_c).2⟩
        refine ⟨Finset.mem_product.mpr ⟨he_mem, hc'_mem⟩, hmul, ?_⟩
        have hr_mul : rChi8 c = rChi8 (p ^ e) * rChi8 c' := hmul ▸ rChi8_mul_of_coprime hcop
        have hc_r : (c : ℝ) = (p : ℝ) ^ e * (c' : ℝ) := by exact_mod_cast hmul.symm
        dsimp only [split]
        rw [hr_mul, hc_r, mul_div_mul_comm]
        congr 1
        by_cases h0 : e = 0
        · have he0 : c.factorization p = 0 := h0
          simp [h0, he0, rChi8_one]
        · rw [ite_eq_right h0, rChi8_prime_pow_mod17 hp_info.1 hp_info.2]
          push_cast; rfl
      have hinj : Set.InjOn split ↑A := by
        intro c₁ hc₁ c₂ hc₂ hEq
        have h1 := (hsplit_prop c₁ hc₁).2.1
        have h2 := (hsplit_prop c₂ hc₂).2.1
        rw [← h1, ← h2, hEq]
      let g : ℕ × ℕ → ℝ := fun x =>
        (if x.1 = 0 then (1 : ℝ) else ((x.1 + 1 : ℕ) : ℝ) / (p : ℝ) ^ x.1) *
          (rChi8 x.2 / (x.2 : ℝ))
      calc ∑ c ∈ A, rChi8 c / (c : ℝ)
          = ∑ c ∈ A, g (split c) := Finset.sum_congr rfl fun c hc => (hsplit_prop c hc).2.2
        _ = ∑ x ∈ A.image split, g x := (Finset.sum_image (f := g) hinj).symm
        _ ≤ ∑ x ∈ E ×ˢ B, g x := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro x hx
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
              exact (hsplit_prop c hc).1
            · intro x hx _
              have hxB := (Finset.mem_product.mp hx).2
              have hc1 : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxB).1).1
              exact mul_nonneg (by split_ifs <;> positivity) (div_nonneg (rChi8_nonneg hc1) (by
                  positivity))
    exact hsplit_le.trans (mul_le_mul_of_nonneg_left (ih hs_info) (by positivity))

/-- Lower bound on `G₁(y) = ∑_{l ∣ P_sieve y 1, l ≤ y} gTerm l ≥ log y / (12 * exp 8)`. -/
lemma G1_lower_bound {y : ℕ} (hy : 1 ≤ y) :
    Real.log (y : ℝ) / (12 * Real.exp 8) ≤
      ∑ l ∈ (P_sieve y 1).divisors.filter (· ≤ y), gTerm l := by
  set G1 := ∑ l ∈ (P_sieve y 1).divisors.filter (· ≤ y), gTerm l
  set S := (Finset.Icc 1 y).filter (fun p => p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 7))
  set Pow2 := (Finset.Icc 1 y).filter (fun c =>
    (∀ p ∈ c.primeFactors, p ∈ S ∧ 2 ≤ c.factorization p))
  -- Bound `∑_{c ∈ Pow2} rChi8 c / c ≤ exp 8`.
  have hPow2_le : ∑ c ∈ Pow2, rChi8 c / (c : ℝ) ≤ Real.exp 8 := by
    have hsum_le_prod := sum_pow2_rChi8_div_le_prod S
      (fun p hp => (Finset.mem_filter.mp hp).2) y
    calc ∑ c ∈ Pow2, rChi8 c / (c : ℝ)
        ≤ ∏ p ∈ S, (1 + ∑ e ∈ Finset.Icc 2 (Nat.log p y),
          ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) :=
          hsum_le_prod
      _ ≤ ∏ p ∈ S, Real.exp (8 / (p : ℝ) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
          have hp_mem := Finset.mem_filter.mp hp
          have hp7 := seven_le_of_prime_mod17 hp_mem.2.1 hp_mem.2.2
          calc 1 + ∑ e ∈ Finset.Icc 2 (Nat.log p y), ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e
              ≤ 1 + 8 / (p : ℝ) ^ 2 := add_le_add_right (sum_pow_ge_two_rChi8_le hp7) 1
            _ ≤ Real.exp (8 / (p : ℝ) ^ 2) := by
                linarith [Real.add_one_le_exp (8 / (p : ℝ) ^ 2)]
      _ = Real.exp (∑ p ∈ S, 8 / (p : ℝ) ^ 2) := (Real.exp_sum S _).symm
      _ ≤ Real.exp 8 := by
          gcongr
          calc ∑ p ∈ S, 8 / (p : ℝ) ^ 2
              = 8 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
            _ ≤ 8 * ∑ n ∈ Finset.Icc 2 y, (1 : ℝ) / (n : ℝ) ^ 2 := by
                gcongr
                intro p hp
                simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
                exact ⟨hp.2.1.two_le, hp.1.2⟩
            _ ≤ 8 * 1 := by gcongr; exact sum_inv_sq_le_one y
            _ = 8 := mul_one 8
  -- Bound `∑_{a=0}^y 1 / 2^a ≤ 2` and `∑_{b=1}^y 1 / b^2 ≤ 2`.
  have hpow2_sum : ∑ a ∈ Finset.range (y + 1), (1 : ℝ) / (2 : ℝ) ^ a ≤ 2 := by
    suffices h : ∀ M : ℕ, ∑ a ∈ Finset.range (M + 1),
      (1 : ℝ) / (2 : ℝ) ^ a = 2 - 1 / (2 : ℝ) ^ M by
      rw [h y]
      have h0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ y := by positivity
      linarith
    intro M
    induction M with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hsq_sum : ∑ b ∈ Finset.Icc 1 y, (1 : ℝ) / (b : ℝ) ^ 2 ≤ 2 := by
    have hsplit : Finset.Icc 1 y = insert 1 (Finset.Icc 2 y) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 := sum_inv_sq_le_one y
    simp only [Nat.cast_one, one_pow, div_one]
    linarith
  -- Factor every `n ∈ Icc 1 y` with `rChi8 n > 0` into `(a, b, c, t)`.
  have hmain_factor : ∑ n ∈ Finset.Icc 1 y, rChi8 n / (n : ℝ) ≤
      (∑ a ∈ Finset.range (y + 1), (1 : ℝ) / (2 : ℝ) ^ a) *
      (∑ b ∈ Finset.Icc 1 y, (1 : ℝ) / (b : ℝ) ^ 2) *
      (∑ c ∈ Pow2, rChi8 c / (c : ℝ)) * G1 := by
    set ProdSet := (Finset.range (y + 1)) ×ˢ (Finset.Icc 1 y) ×ˢ Pow2 ×ˢ
      ((P_sieve y 1).divisors.filter (· ≤ y))
    have hprod_eq :
        (∑ a ∈ Finset.range (y + 1), (1 : ℝ) / (2 : ℝ) ^ a) *
        (∑ b ∈ Finset.Icc 1 y, (1 : ℝ) / (b : ℝ) ^ 2) *
        (∑ c ∈ Pow2, rChi8 c / (c : ℝ)) * G1 =
        ∑ x ∈ ProdSet,
          ((1 : ℝ) / (2 : ℝ) ^ x.1) * ((1 : ℝ) / (x.2.1 : ℝ) ^ 2) *
          (rChi8 x.2.2.1 / (x.2.2.1 : ℝ)) * gTerm x.2.2.2 := by
      symm
      simp only [ProdSet, Finset.sum_product, G1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod_eq]
    -- Restrict LHS to `PosN := (Finset.Icc 1 y).filter (fun n => rChi8 n ≠ 0)`.
    set PosN := (Finset.Icc 1 y).filter (fun n => rChi8 n ≠ 0)
    have hdrop : ∑ n ∈ Finset.Icc 1 y, rChi8 n / (n : ℝ) =
        ∑ n ∈ PosN, rChi8 n / (n : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      simp only [PosN, Finset.mem_filter, not_and, not_not] at hnot
      rw [hnot hn, zero_div]
    rw [hdrop]
    -- Define the factorization map `F : ℕ → ℕ × ℕ × ℕ × ℕ`.
    let F : ℕ → ℕ × ℕ × ℕ × ℕ := fun n =>
      (n.factorization 2,
       ∏ p ∈ n.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5),
         p ^ (n.factorization p / 2),
       ∏ p ∈ n.primeFactors.filter
         (fun p => (p % 8 = 1 ∨ p % 8 = 7) ∧ 2 ≤ n.factorization p),
         p ^ n.factorization p,
       ∏ p ∈ n.primeFactors.filter
         (fun p => (p % 8 = 1 ∨ p % 8 = 7) ∧ n.factorization p = 1), p)
    have hF_prop : ∀ n ∈ PosN,
        F n ∈ ProdSet ∧
        2 ^ (F n).1 * (F n).2.1 ^ 2 * (F n).2.2.1 * (F n).2.2.2 = n ∧
        rChi8 n / (n : ℝ) ≤
          ((1 : ℝ) / (2 : ℝ) ^ (F n).1) * ((1 : ℝ) / ((F n).2.1 : ℝ) ^ 2) *
          (rChi8 (F n).2.2.1 / ((F n).2.2.1 : ℝ)) * gTerm (F n).2.2.2 := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hne0 : rChi8 n ≠ 0 := hn.2
      -- For every prime `p ∣ n` with `p % 8 = 3 ∨ p % 8 = 5`, `Even (n.factorization p)`.
      have heven35 : ∀ p ∈ n.primeFactors,
        (p % 8 = 3 ∨ p % 8 = 5) → Even (n.factorization p) := by
        intro p hp hmod
        by_contra hodd
        have hzero : rChi8 (p ^ n.factorization p) = 0 := by
          rw [rChi8_prime_pow_mod35 (Nat.prime_of_mem_primeFactors hp) hmod, ite_eq_right hodd]
        have hr0 : rChi8 n = 0 := by
          rw [rChi8_eq_prod_primeFactors hn0]
          exact Finset.prod_eq_zero hp hzero
        exact hne0 hr0
      set a := (F n).1
      set b := (F n).2.1
      set c := (F n).2.2.1
      set t := (F n).2.2.2
      -- Partition `n.primeFactors` into 4 disjoint parts: `{2}`, `mod 3,5`, `mod 1,7 with e ≥ 2`,
      -- `mod 1,7 with e = 1`.
      set P2 := n.primeFactors.filter (fun p => p = 2)
      set P35 := n.primeFactors.filter (fun p => p % 8 = 3 ∨ p % 8 = 5)
      set P17_ge :=
        n.primeFactors.filter (fun p => (p % 8 = 1 ∨ p % 8 = 7) ∧ 2 ≤ n.factorization p)
      set P17_1 :=
        n.primeFactors.filter (fun p => (p % 8 = 1 ∨ p % 8 = 7) ∧ n.factorization p = 1)
      have hcover : n.primeFactors = P2 ∪ P35 ∪ P17_ge ∪ P17_1 := by
        ext p
        simp only [P2, P35, P17_ge, P17_1, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have he : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by rwa [Nat.support_factorization]))
          rcases hpr.eq_two_or_odd with rfl | hodd
          · exact Or.inl (Or.inl (Or.inl ⟨hp, rfl⟩))
          · have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
            rcases hmod with h | h | h | h
            · by_cases h1 : n.factorization p = 1
              · exact Or.inr ⟨hp, Or.inl h, h1⟩
              · exact Or.inl (Or.inr ⟨hp, Or.inl h, by omega⟩)
            · exact Or.inl (Or.inl (Or.inr ⟨hp, Or.inl h⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨hp, Or.inr h⟩))
            · by_cases h1 : n.factorization p = 1
              · exact Or.inr ⟨hp, Or.inr h, h1⟩
              · exact Or.inl (Or.inr ⟨hp, Or.inr h, by omega⟩)
        · rintro (((h | h) | h) | h) <;> exact h.1
      have hdisj1 : Disjoint P2 P35 := Finset.disjoint_left.mpr fun p h1 h2 => by
        simp only [P2, P35, Finset.mem_filter] at h1 h2; omega
      have hdisj2 : Disjoint (P2 ∪ P35) P17_ge := Finset.disjoint_left.mpr fun p h1 h2 => by
        simp only [P2, P35, P17_ge, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      have hdisj3 : Disjoint (P2 ∪ P35 ∪ P17_ge) P17_1 :=
        Finset.disjoint_left.mpr fun p h1 h2 => by
        simp only [P2, P35, P17_ge, P17_1, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      have hprod2 : ∏ p ∈ P2, p ^ n.factorization p = 2 ^ a := by
        by_cases h2 : 2 ∈ n.primeFactors
        · have hP2 : P2 = {2} := by
            ext p; simp only [P2, Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h =>
              h.2, fun h => ⟨h ▸ h2, h⟩⟩
          rw [hP2, Finset.prod_singleton]
        · have hP2 : P2 = ∅ := by
            ext p; simp only [P2, Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨hp,
              rfl⟩; exact h2 hp
          have ha0 : a = 0 := by
            by_contra h
            exact h2 (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h)
          rw [hP2, Finset.prod_empty, ha0, pow_zero]
      have hprod35 : ∏ p ∈ P35, p ^ n.factorization p = b ^ 2 := by
        dsimp only [b, F]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [← pow_mul]
        have hev := heven35 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
        obtain ⟨k, hk⟩ := hev
        congr 1; omega
      have hprod17_1 : ∏ p ∈ P17_1, p ^ n.factorization p = t := by
        dsimp only [t, F]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2.2, pow_one]
      have hmul_eq : 2 ^ a * b ^ 2 * c * t = n := by
        have hself := Nat.prod_factorization_pow_eq_self hn0
        simp only [Finsupp.prod, Nat.support_factorization] at hself
        rw [← hself, hcover, Finset.prod_union hdisj3, Finset.prod_union hdisj2,
          Finset.prod_union hdisj1, hprod2, hprod35, hprod17_1]
      have ha_le : a < y + 1 := by
        have h2a : 2 ^ a ≤ n := by
          have : 2 ^ a ∣ n :=
            hmul_eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
          exact Nat.le_of_dvd (by omega) this
        have hlt : a < 2 ^ a := Nat.lt_two_pow_self
        omega
      have hb_pos : 1 ≤ b := Finset.one_le_prod fun p hp =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      have hb_le : b ≤ y := by
        have hb2_le : b ^ 2 ≤ n := by
          have : b ^ 2 ∣ n :=
            hmul_eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
          exact Nat.le_of_dvd (by omega) this
        nlinarith
      have hc_pos : 1 ≤ c := Finset.one_le_prod fun p hp =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      have hc_le : c ≤ y := by
        have : c ∣ n := hmul_eq ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        exact (Nat.le_of_dvd (by omega) this).trans hn.1.2
      have hc_mem : c ∈ Pow2 := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hc_pos, hc_le⟩, fun p hp => ?_⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ c := Nat.dvd_of_mem_primeFactors hp
        dsimp only [c, F] at hpd
        obtain ⟨q, hq, hpq⟩ :=
          (hpr.prime.dvd_finsetProd_iff (fun q => q ^ n.factorization q)).mp hpd
        have hq_mem := Finset.mem_filter.mp hq
        have hq_pr := Nat.prime_of_mem_primeFactors hq_mem.1
        have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp (hpr.prime.dvd_of_dvd_pow hpq)
        subst hEq
        refine ⟨?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_Icc]
          have hple : p ≤ y :=
            (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq_mem.1)).trans hn.1.2
          exact ⟨⟨hpr.one_le, hple⟩, hpr, hq_mem.2.1⟩
        · have hfac_c : c.factorization p = n.factorization p := by
            have hcop_rest : p.Coprime (∏ r ∈ P17_ge.erase p, r ^ n.factorization r) := by
              refine Nat.Coprime.prod_right fun r hr => ?_
              have hr_mem := Finset.mem_erase.mp hr
              have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr_mem.2).1
              exact ((Nat.coprime_primes hpr hr_pr).mpr (Ne.symm hr_mem.1)).pow_right _
            have hc_split : c =
              p ^ n.factorization p * ∏ r ∈ P17_ge.erase p, r ^ n.factorization r :=
              (Finset.mul_prod_erase P17_ge (fun r => r ^ n.factorization r) hq).symm
            rw [hc_split, Nat.factorization_mul (pow_ne_zero _ hpr.ne_zero)
              (Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _
                (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_erase.mp
                    hr).2).1).ne_zero),
              Finsupp.add_apply, hpr.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (fun hd =>
                hpr.not_dvd_one (hcop_rest.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hd)),
              add_zero]
          rw [hfac_c]; exact hq_mem.2.2
      have ht_dvd : t ∣ P_sieve y 1 := by
        unfold P_sieve
        refine Finset.prod_dvd_prod_of_subset P17_1 _ id fun p hp => ?_
        simp only [P17_1, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        have hpr := Nat.prime_of_mem_primeFactors hp.1
        have hple : p ≤ y :=
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp.1)).trans hn.1.2
        exact ⟨⟨hpr.one_le, hple⟩, hpr, hp.2.1, fun hd => hpr.not_dvd_one hd⟩
      have ht_le : t ≤ y := by
        have : t ∣ n := hmul_eq ▸ dvd_mul_left _ _
        exact (Nat.le_of_dvd (by omega) this).trans hn.1.2
      have ht_mem : t ∈ (P_sieve y 1).divisors.filter (· ≤ y) := by
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨ht_dvd, (P_sieve_squarefree y 1).ne_zero⟩, ht_le⟩
      -- Now prove the `rChi8` inequality.
      have hr_eq : rChi8 n = rChi8 c * (2 : ℝ) ^ t.primeFactors.card := by
        have h1 : rChi8 n = (∏ p ∈ P2, rChi8 (p ^ n.factorization p)) *
            (∏ p ∈ P35, rChi8 (p ^ n.factorization p)) *
            (∏ p ∈ P17_ge, rChi8 (p ^ n.factorization p)) *
            (∏ p ∈ P17_1, rChi8 (p ^ n.factorization p)) := by
          rw [rChi8_eq_prod_primeFactors hn0, hcover, Finset.prod_union hdisj3,
            Finset.prod_union hdisj2, Finset.prod_union hdisj1]
        have hr2 : ∏ p ∈ P2, rChi8 (p ^ n.factorization p) = 1 :=
          Finset.prod_eq_one fun p hp => by
            have := (Finset.mem_filter.mp hp).2; subst this; exact rChi8_two_pow _
        have hr35 : ∏ p ∈ P35, rChi8 (p ^ n.factorization p) = 1 :=
          Finset.prod_eq_one fun p hp => by
            have hpm := Finset.mem_filter.mp hp
            rw [rChi8_prime_pow_mod35 (Nat.prime_of_mem_primeFactors hpm.1) hpm.2,
              ite_eq_left (heven35 p hpm.1 hpm.2)]
        have hrc : ∏ p ∈ P17_ge, rChi8 (p ^ n.factorization p) = rChi8 c := by
          have hc_pf : c.primeFactors = P17_ge := by
            ext p
            constructor
            · intro hp
              have hpr := Nat.prime_of_mem_primeFactors hp
              have hpd : p ∣ c := Nat.dvd_of_mem_primeFactors hp
              dsimp only [c, F] at hpd
              obtain ⟨q, hq, hpq⟩ :=
                (hpr.prime.dvd_finsetProd_iff (fun q => q ^ n.factorization q)).mp hpd
              have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
              have hEq : p = q :=
                (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp (hpr.prime.dvd_of_dvd_pow hpq)
              rwa [hEq]
            · intro hp
              have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
              have he2 := (Finset.mem_filter.mp hp).2.2
              rw [Nat.mem_primeFactors]
              refine ⟨hpr, dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp),
                by omega⟩
          rw [rChi8_eq_prod_primeFactors (by omega : c ≠ 0), hc_pf]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hcop_rest : p.Coprime (∏ r ∈ P17_ge.erase p, r ^ n.factorization r) := by
            refine Nat.Coprime.prod_right fun r hr => ?_
            have hr_mem := Finset.mem_erase.mp hr
            have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr_mem.2).1
            exact ((Nat.coprime_primes hpr hr_pr).mpr (Ne.symm hr_mem.1)).pow_right _
          have hc_split : c = p ^ n.factorization p * ∏ r ∈ P17_ge.erase p,
            r ^ n.factorization r :=
            (Finset.mul_prod_erase P17_ge (fun r => r ^ n.factorization r) hp).symm
          have hfac_c : c.factorization p = n.factorization p := by
            rw [hc_split, Nat.factorization_mul (pow_ne_zero _ hpr.ne_zero)
              (Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _
                (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_erase.mp
                    hr).2).1).ne_zero),
              Finsupp.add_apply, hpr.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (fun hd =>
                hpr.not_dvd_one (hcop_rest.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hd)),
              add_zero]
          rw [hfac_c]
        have hrt : ∏ p ∈ P17_1,
          rChi8 (p ^ n.factorization p) = (2 : ℝ) ^ t.primeFactors.card := by
          have ht_pf : t.primeFactors = P17_1 := by
            have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
            ext p
            rw [Nat.mem_primeFactors_of_ne_zero ht0]
            constructor
            · rintro ⟨hpr, hpd⟩
              dsimp only [t, F] at hpd
              obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff (fun q => q)).mp hpd
              have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
              have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp hpq
              rwa [hEq]
            · intro hp
              exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
                Finset.dvd_prod_of_mem _ hp⟩
          rw [ht_pf, show (2 : ℝ) ^ P17_1.card = ∏ _p ∈ P17_1, (2 : ℝ) by simp]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpm := Finset.mem_filter.mp hp
          rw [rChi8_prime_pow_mod17 (Nat.prime_of_mem_primeFactors hpm.1) hpm.2.1, hpm.2.2]
          norm_num
        rw [h1, hr2, hr35, hrc, hrt, one_mul, one_mul]
      refine ⟨?_, hmul_eq, ?_⟩
      · simp only [ProdSet, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        exact ⟨ha_le, ⟨hb_pos, hb_le⟩, hc_mem, ht_mem⟩
      · have hn_r : (n : ℝ) = (2 : ℝ) ^ a * (b : ℝ) ^ 2 * (c : ℝ) * (t : ℝ) := by
          exact_mod_cast hmul_eq.symm
        rw [hr_eq, hn_r]
        have hrc0 : 0 ≤ rChi8 c := rChi8_nonneg hc_pos
        have hgt := two_pow_div_le_gTerm_of_dvd_P_sieve ht_dvd
        have hrewrite : rChi8 c * (2 : ℝ) ^ t.primeFactors.card /
            ((2 : ℝ) ^ a * (b : ℝ) ^ 2 * (c : ℝ) * (t : ℝ)) =
            ((1 : ℝ) / (2 : ℝ) ^ a) * ((1 : ℝ) / (b : ℝ) ^ 2) *
            (rChi8 c / (c : ℝ)) * ((2 : ℝ) ^ t.primeFactors.card / (t : ℝ)) := by ring
        rw [hrewrite]
        gcongr
    have hF_inj : Set.InjOn F ↑PosN := by
      intro n₁ hn₁ n₂ hn₂ hEq
      have h1 := (hF_prop n₁ hn₁).2.1
      have h2 := (hF_prop n₂ hn₂).2.1
      rw [← h1, ← h2, hEq]
    let g4 : ℕ × ℕ × ℕ × ℕ → ℝ := fun x =>
      ((1 : ℝ) / (2 : ℝ) ^ x.1) * ((1 : ℝ) / (x.2.1 : ℝ) ^ 2) *
        (rChi8 x.2.2.1 / (x.2.2.1 : ℝ)) * gTerm x.2.2.2
    calc ∑ n ∈ PosN, rChi8 n / (n : ℝ)
        ≤ ∑ n ∈ PosN, g4 (F n) := Finset.sum_le_sum fun n hn => (hF_prop n hn).2.2
      _ = ∑ x ∈ PosN.image F, g4 x := (Finset.sum_image (f := g4) hF_inj).symm
      _ ≤ ∑ x ∈ ProdSet, g4 x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro x hx
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
            exact (hF_prop n hn).1
          · intro x hx _
            have hx' := Finset.mem_product.mp hx
            have hx2 := Finset.mem_product.mp hx'.2
            have hx3 := Finset.mem_product.mp hx2.2
            have hc1 : 1 ≤ x.2.2.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx3.1).1).1
            have ht_dvd : x.2.2.2 ∣ P_sieve y 1 :=
              (Nat.mem_divisors.mp (Finset.mem_filter.mp hx3.2).1).1
            exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
              (div_nonneg (rChi8_nonneg hc1) (by positivity)))
              (gTerm_nonneg_of_dvd_P_sieve ht_dvd)
  have hge := sum_rChi8_div_ge hy
  have hG1_nonneg : 0 ≤ G1 := Finset.sum_nonneg fun l hl => by
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    exact gTerm_nonneg_of_dvd_P_sieve hl.1.1
  have hprod_le : (∑ a ∈ Finset.range (y + 1), (1 : ℝ) / (2 : ℝ) ^ a) *
      (∑ b ∈ Finset.Icc 1 y, (1 : ℝ) / (b : ℝ) ^ 2) *
      (∑ c ∈ Pow2, rChi8 c / (c : ℝ)) ≤ 4 * Real.exp 8 := by
    have h1 : 0 ≤ ∑ a ∈ Finset.range (y + 1), (1 : ℝ) / (2 : ℝ) ^ a :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 : 0 ≤ ∑ b ∈ Finset.Icc 1 y, (1 : ℝ) / (b : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h3 : 0 ≤ ∑ c ∈ Pow2, rChi8 c / (c : ℝ) :=
      Finset.sum_nonneg fun c hc =>
        div_nonneg (rChi8_nonneg (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1) (by positivity)
    calc _ ≤ 2 * 2 * Real.exp 8 := by gcongr
      _ = 4 * Real.exp 8 := by ring
  have hbound : (1 / 3 : ℝ) * Real.log (y : ℝ) ≤ (4 * Real.exp 8) * G1 :=
    hge.trans (hmain_factor.trans (mul_le_mul_of_nonneg_right hprod_le hG1_nonneg))
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Relating `G_1(y)` to `G_k(y)`:
`G_1(y) ≤ (∏_{q ∈ k.primeFactors, q ≡ ±1 (8)} q / (q - 2)) * G_k(y)`. -/
lemma G1_le_prod_mul_Gk {y k : ℕ} (hk : 1 ≤ k) :
    ∑ l ∈ (P_sieve y 1).divisors.filter (· ≤ y), gTerm l ≤
      (∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
        ((q : ℝ) / ((q : ℝ) - 2))) *
      ∑ m ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm m := by
  set D := k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7)
  set Gk := ∑ m ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm m
  have hprod_eq : ∏ q ∈ D, ((q : ℝ) / ((q : ℝ) - 2)) =
      ∑ S ∈ D.powerset, ∏ q ∈ S, (2 : ℝ) / ((q : ℝ) - 2) := by
    have h1 : ∏ q ∈ D, ((q : ℝ) / ((q : ℝ) - 2)) =
        ∏ q ∈ D, (1 + (2 : ℝ) / ((q : ℝ) - 2)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqm := Finset.mem_filter.mp hq
      have hq7 := seven_le_of_prime_mod17 (Nat.prime_of_mem_primeFactors hqm.1) hqm.2
      have hq_r : (7 : ℝ) ≤ q := by exact_mod_cast hq7
      have hne : (q : ℝ) - 2 ≠ 0 := by linarith
      field_simp
      ring
    rw [h1, Finset.prod_one_add]
  rw [hprod_eq, Finset.sum_mul]
  have hprod_sum :
      (∑ S ∈ D.powerset, (∏ q ∈ S, (2 : ℝ) / ((q : ℝ) - 2)) * Gk) =
      ∑ x ∈ D.powerset ×ˢ ((P_sieve y k).divisors.filter (· ≤ y)),
        (∏ q ∈ x.1, (2 : ℝ) / ((q : ℝ) - 2)) * gTerm x.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
  rw [hprod_sum]
  let split : ℕ → Finset ℕ × ℕ := fun l =>
    (l.primeFactors.filter (· ∣ k), ∏ q ∈ l.primeFactors.filter (fun q => ¬ q ∣ k), q)
  let fg : Finset ℕ × ℕ → ℝ := fun x =>
    (∏ q ∈ x.1, (2 : ℝ) / ((q : ℝ) - 2)) * gTerm x.2
  have hprop : ∀ l ∈ (P_sieve y 1).divisors.filter (· ≤ y),
      split l ∈ D.powerset ×ˢ ((P_sieve y k).divisors.filter (· ≤ y)) ∧
      (∏ q ∈ (split l).1, q) * (split l).2 = l ∧
      gTerm l = fg (split l) := by
    intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 (P_sieve_squarefree y 1)
    have hl0 : l ≠ 0 := hl_sq.ne_zero
    set S := l.primeFactors.filter (· ∣ k)
    set T := l.primeFactors.filter (fun q => ¬ q ∣ k)
    set d := ∏ q ∈ S, q
    set m := ∏ q ∈ T, q
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun q h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : S ∪ T = l.primeFactors := by
      ext q; simp only [S, T, Finset.mem_union, Finset.mem_filter]; tauto
    have hdm : d * m = l := by
      dsimp only [d, m]
      rw [← Finset.prod_union hdisj, hunion, Nat.prod_primeFactors_of_squarefree hl_sq]
    have hS_sub : S ⊆ D := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have hpr := Nat.prime_of_mem_primeFactors hq.1
      have hqP : q ∣ P_sieve y 1 := dvd_trans (Nat.dvd_of_mem_primeFactors hq.1) hl.1.1
      have hmod := ((prime_dvd_P_sieve_iff hpr).mp hqP).2.1
      have hk0 : k ≠ 0 := by omega
      simp only [D, Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hpr, hq.2, hk0⟩, hmod⟩
    have hm_dvd : m ∣ P_sieve y k := by
      unfold P_sieve
      refine Finset.prod_dvd_prod_of_subset T _ id fun q hq => ?_
      rw [Finset.mem_filter] at hq
      have hpr := Nat.prime_of_mem_primeFactors hq.1
      have hqP : q ∣ P_sieve y 1 := dvd_trans (Nat.dvd_of_mem_primeFactors hq.1) hl.1.1
      have hinfo := (prime_dvd_P_sieve_iff hpr).mp hqP
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpr.one_le, hinfo.1⟩, hpr, hinfo.2.1, hq.2⟩
    have hm_le : m ≤ y :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) (hdm ▸ dvd_mul_left m d)).trans hl.2
    have hcop_dm : d.Coprime m := Nat.coprime_of_squarefree_mul (hdm.symm ▸ hl_sq)
    have hd_pf : d.primeFactors = S := by
      have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
      ext q
      rw [Nat.mem_primeFactors_of_ne_zero hd0]
      constructor
      · rintro ⟨hpr, hqd⟩
        obtain ⟨r, hr, hqr⟩ := (hpr.prime.dvd_finsetProd_iff (fun r => r)).mp hqd
        have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
        have hEq : q = r := (Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp hqr
        rwa [hEq]
      · intro hq
        exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1,
          Finset.dvd_prod_of_mem _ hq⟩
    have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hS_sub,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd, (P_sieve_squarefree y k).ne_zero⟩,
        hm_le⟩⟩,
      hdm, ?_⟩
    dsimp only [fg, split]
    conv_lhs => rw [← hdm]
    rw [gTerm_mul_of_coprime hcop_dm]
    congr 1
    simp only [gTerm, hd0, ↓reduceIte, hd_pf, S]
  have hinj : Set.InjOn split ↑((P_sieve y 1).divisors.filter (· ≤ y)) := by
    intro l₁ hl₁ l₂ hl₂ hEq
    have h1 := (hprop l₁ hl₁).2.1
    have h2 := (hprop l₂ hl₂).2.1
    rw [← h1, ← h2, hEq]
  calc ∑ l ∈ (P_sieve y 1).divisors.filter (· ≤ y), gTerm l
      = ∑ l ∈ (P_sieve y 1).divisors.filter (· ≤ y), fg (split l) :=
        Finset.sum_congr rfl fun l hl => (hprop l hl).2.2
    _ = ∑ x ∈ ((P_sieve y 1).divisors.filter (· ≤ y)).image split, fg x :=
        (Finset.sum_image (f := fg) hinj).symm
    _ ≤ ∑ x ∈ D.powerset ×ˢ ((P_sieve y k).divisors.filter (· ≤ y)), fg x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro x hx
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
          exact (hprop l hl).1
        · intro x hx _
          have hx' := Finset.mem_product.mp hx
          have hS_sub := Finset.mem_powerset.mp hx'.1
          have hm_dvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx'.2).1).1
          refine mul_nonneg ?_ (gTerm_nonneg_of_dvd_P_sieve hm_dvd)
          refine Finset.prod_nonneg fun q hq => ?_
          have hqm := Finset.mem_filter.mp (hS_sub hq)
          have hq7 := seven_le_of_prime_mod17 (Nat.prime_of_mem_primeFactors hqm.1) hqm.2
          have : (7 : ℝ) ≤ q := by exact_mod_cast hq7
          exact div_nonneg (by norm_num) (by linarith)

/-- Upper bound on the weighted `k`-sum:
`∑_{k=1}^K (nu2 k / k) * ∏_{q ∈ k.primeFactors, q ≡ ±1 (8)} (q / (q - 2)) ≤
  2 * exp 6 * (log K + 1)`. -/
lemma sum_k_weights_upper_bound {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, ((nu2 k : ℝ) / (k : ℝ)) *
      ∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
        ((q : ℝ) / ((q : ℝ) - 2)) ≤
      2 * Real.exp 6 * (Real.log (K : ℝ) + 1) := by
  set SK := (Finset.Icc 1 K).filter (fun q => q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7))
  -- Step 1: Bound `∏ (q / (q - 2)) ≤ ∑_{d ∣ k, d ∣ P_sieve K 1} 3^ω(d) / d`.
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      ((nu2 k : ℝ) / (k : ℝ)) *
        ∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
          ((q : ℝ) / ((q : ℝ) - 2)) ≤
      ∑ d ∈ (P_sieve K 1).divisors,
        if d ∣ k then ((nu2 k : ℝ) / (k : ℝ)) *
          ((3 : ℝ) ^ d.primeFactors.card / (d : ℝ)) else 0 :=
          by
    intro k hk
    rw [Finset.mem_Icc] at hk
    set Dk := k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7)
    have hprod_le : ∏ q ∈ Dk, ((q : ℝ) / ((q : ℝ) - 2)) ≤
        ∏ q ∈ Dk, (1 + (3 : ℝ) / (q : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun q hq => ?_) (fun q hq => ?_)
      · have hqm := Finset.mem_filter.mp hq
        have hq7 := seven_le_of_prime_mod17 (Nat.prime_of_mem_primeFactors hqm.1) hqm.2
        have : (7 : ℝ) ≤ q := by exact_mod_cast hq7
        exact div_nonneg (by positivity) (by linarith)
      · have hqm := Finset.mem_filter.mp hq
        have hq7 := seven_le_of_prime_mod17 (Nat.prime_of_mem_primeFactors hqm.1) hqm.2
        have hq_r : (7 : ℝ) ≤ q := by exact_mod_cast hq7
        rw [show 1 + (3 : ℝ) / (q : ℝ) = ((q : ℝ) + 3) / (q : ℝ) by field_simp]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    have hprod_eq : ∏ q ∈ Dk, (1 + (3 : ℝ) / (q : ℝ)) =
        ∑ S ∈ Dk.powerset, (3 : ℝ) ^ S.card / ((∏ q ∈ S, q : ℕ) : ℝ) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    have hpow_le : ∑ S ∈ Dk.powerset, (3 : ℝ) ^ S.card / ((∏ q ∈ S, q : ℕ) : ℝ) ≤
        ∑ d ∈ (P_sieve K 1).divisors,
          if d ∣ k then (3 : ℝ) ^ d.primeFactors.card / (d : ℝ) else 0 := by
      let emb : Finset ℕ → ℕ := fun S => ∏ q ∈ S, q
      have hpf : ∀ S ∈ Dk.powerset, (emb S).primeFactors = S := by
        intro S hS
        have hS_sub := Finset.mem_powerset.mp hS
        have hne : emb S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hS_sub hq)).1).ne_zero
        ext q
        rw [Nat.mem_primeFactors_of_ne_zero hne]
        constructor
        · rintro ⟨hpr, hqd⟩
          obtain ⟨r, hr, hqr⟩ := (hpr.prime.dvd_finsetProd_iff (fun r => r)).mp hqd
          have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hS_sub hr)).1
          have hEq : q = r := (Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp hqr
          rwa [hEq]
        · intro hq
          exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hS_sub hq)).1,
            Finset.dvd_prod_of_mem _ hq⟩
      have hinj : Set.InjOn emb ↑Dk.powerset := by
        intro S₁ hS₁ S₂ hS₂ hEq
        rw [← hpf S₁ hS₁, ← hpf S₂ hS₂, hEq]
      let g : ℕ → ℝ := fun d =>
        if d ∣ k then (3 : ℝ) ^ d.primeFactors.card / (d : ℝ) else 0
      have hmaps : ∀ S ∈ Dk.powerset, emb S ∈ (P_sieve K 1).divisors ∧ emb S ∣ k := by
        intro S hS
        have hS_sub := Finset.mem_powerset.mp hS
        have hdvd_k : emb S ∣ k := by
          have h1 : emb S ∣ ∏ q ∈ k.primeFactors, q :=
            Finset.prod_dvd_prod_of_subset S k.primeFactors id (fun q hq =>
              (Finset.mem_filter.mp (hS_sub hq)).1)
          exact h1.trans (Nat.prod_primeFactors_dvd k)
        have hdvd_P : emb S ∣ P_sieve K 1 := by
          unfold P_sieve
          refine Finset.prod_dvd_prod_of_subset S _ id fun q hq => ?_
          have hqm := Finset.mem_filter.mp (hS_sub hq)
          have hpr := Nat.prime_of_mem_primeFactors hqm.1
          have hqle : q ≤ K :=
            (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqm.1)).trans hk.2
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hpr.one_le, hqle⟩, hpr, hqm.2, fun hd => hpr.not_dvd_one hd⟩
        exact ⟨Nat.mem_divisors.mpr ⟨hdvd_P, (P_sieve_squarefree K 1).ne_zero⟩, hdvd_k⟩
      calc ∑ S ∈ Dk.powerset, (3 : ℝ) ^ S.card / ((emb S : ℕ) : ℝ)
          = ∑ S ∈ Dk.powerset, g (emb S) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            simp only [g, (hmaps S hS).2, ↓reduceIte, hpf S hS]
        _ = ∑ d ∈ Dk.powerset.image emb, g d := (Finset.sum_image (f := g) hinj).symm
        _ ≤ ∑ d ∈ (P_sieve K 1).divisors, g d := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ =>
              by dsimp only [g]; split_ifs <;> positivity)
            intro d hd
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
            exact (hmaps S hS).1
    calc ((nu2 k : ℝ) / (k : ℝ)) * ∏ q ∈ Dk, ((q : ℝ) / ((q : ℝ) - 2))
        ≤ ((nu2 k : ℝ) / (k : ℝ)) * ∑ d ∈ (P_sieve K 1).divisors,
            if d ∣ k then (3 : ℝ) ^ d.primeFactors.card / (d : ℝ) else 0 := by
          gcongr
          exact hprod_le.trans (hprod_eq ▸ hpow_le)
      _ = ∑ d ∈ (P_sieve K 1).divisors,
            if d ∣ k then ((nu2 k : ℝ) / (k : ℝ)) *
              ((3 : ℝ) ^ d.primeFactors.card / (d : ℝ)) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
  -- Step 2: Swap sums over `k` and `d`, substitute `k = d * j`, apply `nu2_mul_le`.
  calc ∑ k ∈ Finset.Icc 1 K, ((nu2 k : ℝ) / (k : ℝ)) *
        ∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
          ((q : ℝ) / ((q : ℝ) - 2))
      ≤ ∑ k ∈ Finset.Icc 1 K, ∑ d ∈ (P_sieve K 1).divisors,
          if d ∣ k then ((nu2 k : ℝ) / (k : ℝ)) *
            ((3 : ℝ) ^ d.primeFactors.card / (d : ℝ)) else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ (P_sieve K 1).divisors, ∑ k ∈ (Finset.Icc 1 K).filter (fun k => d ∣ k),
          ((nu2 k : ℝ) / (k : ℝ)) * ((3 : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ d ∈ (P_sieve K 1).divisors,
          ((6 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2) * ∑ j ∈ Finset.Icc 1 K,
            (nu2 j : ℝ) / (j : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : 0 < d :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (P_sieve_squarefree K 1).ne_zero
          (Nat.mem_divisors.mp hd).1)
        rw [Finset.mul_sum]
        -- Map `k ↦ k / d` injectively into `Finset.Icc 1 K`.
        let divd : ℕ → ℕ := fun k => k / d
        have hinj : Set.InjOn divd ↑((Finset.Icc 1 K).filter (fun k => d ∣ k)) := by
          intro k₁ hk₁ k₂ hk₂ hEq
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          calc k₁ = d * (k₁ / d) := (Nat.mul_div_cancel' h1).symm
            _ = d * (k₂ / d) := by rw [show k₁ / d = k₂ / d from hEq]
            _ = k₂ := Nat.mul_div_cancel' h2
        let termJ : ℕ → ℝ := fun j =>
          ((6 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2) * ((nu2 j : ℝ) / (j : ℝ))
        calc ∑ k ∈ (Finset.Icc 1 K).filter (fun k => d ∣ k),
              ((nu2 k : ℝ) / (k : ℝ)) * ((3 : ℝ) ^ d.primeFactors.card / (d : ℝ))
            ≤ ∑ k ∈ (Finset.Icc 1 K).filter (fun k => d ∣ k), termJ (divd k) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [Finset.mem_filter, Finset.mem_Icc] at hk
              have hj_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hk.2) hd0
              have hmul : d * (k / d) = k := Nat.mul_div_cancel' hk.2
              have hnu : (nu2 k : ℝ) ≤ (2 : ℝ) ^ d.primeFactors.card *
                (nu2 (k / d) : ℝ) := by
                have := nu2_mul_le (by omega : 1 ≤ d) hj_pos
                rw [hmul] at this
                exact_mod_cast this
              have hk_r : (k : ℝ) = (d : ℝ) * ((k / d : ℕ) : ℝ) := by
                exact_mod_cast hmul.symm
              dsimp only [termJ, divd]
              rw [hk_r]
              have h6 : (6 : ℝ) ^ d.primeFactors.card =
                  (2 : ℝ) ^ d.primeFactors.card * (3 : ℝ) ^ d.primeFactors.card := by
                rw [← mul_pow]; norm_num
              rw [h6]
              have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
              have hj_rpos : (0 : ℝ) < (k / d : ℕ) := Nat.cast_pos.mpr (by omega)
              calc (nu2 k : ℝ) / ((d : ℝ) * ((k / d : ℕ) : ℝ)) *
                ((3 : ℝ) ^ d.primeFactors.card / (d : ℝ))
                  ≤ ((2 : ℝ) ^ d.primeFactors.card * (nu2 (k / d) : ℝ)) /
                      ((d : ℝ) * ((k / d : ℕ) : ℝ)) *
                        ((3 : ℝ) ^ d.primeFactors.card / (d : ℝ)) :=
                        by gcongr
                _ = (2 : ℝ) ^ d.primeFactors.card * (3 : ℝ) ^ d.primeFactors.card /
                    (d : ℝ) ^ 2 *
                      ((nu2 (k / d) : ℝ) / ((k / d : ℕ) : ℝ)) := by ring
          _ = ∑ j ∈ ((Finset.Icc 1 K).filter (fun k => d ∣ k)).image divd, termJ j :=
              (Finset.sum_image (f := termJ) hinj).symm
          _ ≤ ∑ j ∈ Finset.Icc 1 K, termJ j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
                by dsimp only [termJ]; positivity)
              intro j hj
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
              rw [Finset.mem_filter, Finset.mem_Icc] at hk
              rw [Finset.mem_Icc]
              exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hk.2) hd0,
                (Nat.div_le_self k d).trans hk.1.2⟩
    _ = (∑ d ∈ (P_sieve K 1).divisors, (6 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2) *
        (∑ j ∈ Finset.Icc 1 K, (nu2 j : ℝ) / (j : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ Real.exp 6 * (2 * (Real.log (K : ℝ) + 1)) := by
        have hsum_d : ∑ d ∈ (P_sieve K 1).divisors,
          (6 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2 ≤
            Real.exp 6 := by
          have hP_pf : (P_sieve K 1).primeFactors = SK := by
            have hP0 : P_sieve K 1 ≠ 0 := (P_sieve_squarefree K 1).ne_zero
            ext q
            rw [Nat.mem_primeFactors_of_ne_zero hP0]
            simp only [SK, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨hpr, hqd⟩
              have hinfo := (prime_dvd_P_sieve_iff hpr).mp hqd
              exact ⟨⟨hpr.one_le, hinfo.1⟩, hpr, hinfo.2.1⟩
            · rintro ⟨⟨_, hqK⟩, hpr, hmod⟩
              exact ⟨hpr, (prime_dvd_P_sieve_iff hpr).mpr
                ⟨hqK, hmod, fun hd => hpr.not_dvd_one hd⟩⟩
          have hdiv_eq : ∑ d ∈ (P_sieve K 1).divisors,
            (6 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2 =
              ∏ q ∈ SK, (1 + (6 : ℝ) / (q : ℝ) ^ 2) := by
            rw [Finset.prod_one_add]
            symm
            refine Finset.sum_nbij (fun S => ∏ q ∈ S, q) ?_ ?_ ?_ ?_
            · intro S hS
              have hS_sub := Finset.mem_powerset.mp hS
              rw [Nat.mem_divisors]
              refine ⟨?_, (P_sieve_squarefree K 1).ne_zero⟩
              rw [← Nat.prod_primeFactors_of_squarefree (P_sieve_squarefree K 1), hP_pf]
              exact Finset.prod_dvd_prod_of_subset S SK id hS_sub
            · intro S₁ hS₁ S₂ hS₂ hEq
              have hpfS : ∀ S ∈ SK.powerset, (∏ q ∈ S, q).primeFactors = S := by
                intro S hS
                have hS_sub := Finset.mem_powerset.mp hS
                have hne : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
                  (Finset.mem_filter.mp (hS_sub hq)).2.1.ne_zero
                ext q
                rw [Nat.mem_primeFactors_of_ne_zero hne]
                constructor
                · rintro ⟨hpr, hqd⟩
                  obtain ⟨r, hr, hqr⟩ := (hpr.prime.dvd_finsetProd_iff (fun r => r)).mp hqd
                  have hr_pr := (Finset.mem_filter.mp (hS_sub hr)).2.1
                  have hEq' : q = r := (Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp hqr
                  rwa [hEq']
                · intro hq
                  exact ⟨(Finset.mem_filter.mp (hS_sub hq)).2.1, Finset.dvd_prod_of_mem _ hq⟩
              dsimp only at hEq
              rw [← hpfS S₁ hS₁, ← hpfS S₂ hS₂, hEq]
            · intro d hd
              rw [Finset.mem_coe, Nat.mem_divisors] at hd
              have hd_sq : Squarefree d :=
                Squarefree.squarefree_of_dvd hd.1 (P_sieve_squarefree K 1)
              have hsub : d.primeFactors ⊆ SK := by
                rw [← hP_pf]
                exact Nat.primeFactors_mono hd.1 hd.2
              refine ⟨d.primeFactors, Finset.mem_coe.mpr (Finset.mem_powerset.mpr hsub),
                Nat.prod_primeFactors_of_squarefree hd_sq⟩
            · intro S hS
              have hS_sub := Finset.mem_powerset.mp hS
              have hpfS : (∏ q ∈ S, q).primeFactors = S := by
                have hne : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
                  (Finset.mem_filter.mp (hS_sub hq)).2.1.ne_zero
                ext q
                rw [Nat.mem_primeFactors_of_ne_zero hne]
                constructor
                · rintro ⟨hpr, hqd⟩
                  obtain ⟨r, hr, hqr⟩ := (hpr.prime.dvd_finsetProd_iff (fun r => r)).mp hqd
                  have hr_pr := (Finset.mem_filter.mp (hS_sub hr)).2.1
                  have hEq' : q = r := (Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp hqr
                  rwa [hEq']
                · intro hq
                  exact ⟨(Finset.mem_filter.mp (hS_sub hq)).2.1, Finset.dvd_prod_of_mem _ hq⟩
              rw [hpfS, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow, Nat.cast_prod]
          rw [hdiv_eq]
          calc ∏ q ∈ SK, (1 + (6 : ℝ) / (q : ℝ) ^ 2)
              ≤ ∏ q ∈ SK, Real.exp ((6 : ℝ) / (q : ℝ) ^ 2) :=
                Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ => by
                  linarith [Real.add_one_le_exp ((6 : ℝ) / (q : ℝ) ^ 2)]
            _ = Real.exp (∑ q ∈ SK, (6 : ℝ) / (q : ℝ) ^ 2) := (Real.exp_sum SK _).symm
            _ ≤ Real.exp 6 := by
                gcongr
                calc ∑ q ∈ SK, (6 : ℝ) / (q : ℝ) ^ 2
                    = 6 * ∑ q ∈ SK, (1 : ℝ) / (q : ℝ) ^ 2 := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
                  _ ≤ 6 * ∑ n ∈ Finset.Icc 2 K, (1 : ℝ) / (n : ℝ) ^ 2 := by
                      gcongr
                      intro q hq
                      simp only [SK, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
                      exact ⟨hq.2.1.two_le, hq.1.2⟩
                  _ ≤ 6 * 1 := by gcongr; exact sum_inv_sq_le_one K
                  _ = 6 := mul_one 6
        have hsum_j : ∑ j ∈ Finset.Icc 1 K,
          (nu2 j : ℝ) / (j : ℝ) ≤ 2 * (Real.log (K : ℝ) + 1) := by
          calc ∑ j ∈ Finset.Icc 1 K, (nu2 j : ℝ) / (j : ℝ)
              ≤ ∑ j ∈ Finset.Icc 1 K, rChi8 j / (j : ℝ) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.mem_Icc] at hj
                gcongr
                exact nu2_le_rChi8 hj.1
            _ ≤ 2 * (Real.log (K : ℝ) + 1) := sum_rChi8_div_le hK
        gcongr
    _ = 2 * Real.exp 6 * (Real.log (K : ℝ) + 1) := by ring

/-- The Selberg sieve instance for `{(m^2 - 2) / k : m ∈ Icc 2 X, k ∣ m^2 - 2}` with primes
`P_sieve
y k`. -/
noncomputable def mkQuadSieve (X y k : ℕ) (hy : 1 ≤ y) : SelbergSieve where
  support := ((Finset.Icc 2 X).filter (fun m => k ∣ m ^ 2 - 2)).image (fun m => (m ^ 2 - 2) / k)
  prodPrimes := P_sieve y k
  prodPrimes_squarefree := P_sieve_squarefree y k
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (nu2 k : ℝ) * (X : ℝ) / (k : ℝ)
  nu := nuFunc
  nu_mult := nuFunc_isMultiplicative
  nu_pos_of_prime := fun p hp _ => by
    rw [nuFunc_prime hp]
    exact div_pos (by norm_num) (Nat.cast_pos.mpr hp.pos)
  nu_lt_one_of_prime := fun p hp hpd => by
    rw [nuFunc_prime hp]
    have hp7 := seven_le_of_prime_mod17 hp ((prime_dvd_P_sieve_iff hp).mp hpd).2.1
    have hp_r : (7 : ℝ) ≤ p := by exact_mod_cast hp7
    rw [div_lt_one (by linarith)]; linarith
  level := (y : ℝ)
  one_le_level := by exact_mod_cast hy

/-- Per-`k` Selberg sieve upper bound on `(mkQuadSieve X y k hy).siftedSum`. -/
lemma quadSieve_siftedSum_le {X y k : ℕ} (hy : 1 ≤ y) (hk : 1 ≤ k) :
    (mkQuadSieve X y k hy).siftedSum ≤
      ((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) /
        (∑ l ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm l) +
      (2 * (nu2 k : ℝ)) * ((y : ℝ) * (Real.log (y : ℝ) + 1)) ^ 2 := by
  have hrem : ∀ d : ℕ, d ∣ (mkQuadSieve X y k hy).prodPrimes →
      d ≤ ⌊(mkQuadSieve X y k hy).level⌋₊ ^ 2 →
      |(mkQuadSieve X y k hy).rem d| ≤ (2 * (nu2 k : ℝ)) * (2 : ℝ) ^ d.primeFactors.card := by
    intro d hd _
    have hdP : d ∣ P_sieve y k := hd
    have hd_sq : Squarefree d := Squarefree.squarefree_of_dvd hdP (P_sieve_squarefree y k)
    have hd0 : d ≠ 0 := hd_sq.ne_zero
    have hcop_kd : k.Coprime d := (coprime_P_sieve_self y k).symm.coprime_dvd_right hdP
    have hmult : (mkQuadSieve X y k hy).multSum d =
        (((Finset.Icc 2 X).filter (fun m => k * d ∣ m ^ 2 - 2)).card : ℝ) := by
      simp only [BoundingSieve.multSum, mkQuadSieve, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      congr 1
      let divk : ℕ → ℕ := fun m => (m ^ 2 - 2) / k
      have hbij : (((Finset.Icc 2 X).filter (fun m => k ∣ m ^ 2 - 2)).image divk).filter (fun n =>
        d ∣ n) =
          ((Finset.Icc 2 X).filter (fun m => k * d ∣ m ^ 2 - 2)).image divk := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, divk]
        constructor
        · rintro ⟨⟨m, ⟨hm, hkm⟩, rfl⟩, hdn⟩
          refine ⟨m, ⟨hm, ?_⟩, rfl⟩
          have h1 := Nat.mul_dvd_mul_left k hdn
          rwa [Nat.mul_div_cancel' hkm] at h1
        · rintro ⟨m, ⟨hm, hkdm⟩, rfl⟩
          have hkm : k ∣ m ^ 2 - 2 := dvd_trans (dvd_mul_right k d) hkdm
          refine ⟨⟨m, ⟨hm, hkm⟩, rfl⟩, ?_⟩
          exact (Nat.dvd_div_iff_mul_dvd hkm).mpr (mul_comm k d ▸ hkdm)
      rw [hbij]
      refine Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ hEq => ?_
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have h1 : k ∣ m₁ ^ 2 - 2 := dvd_trans (dvd_mul_right k d) hm₁.2
      have h2 : k ∣ m₂ ^ 2 - 2 := dvd_trans (dvd_mul_right k d) hm₂.2
      have hn_eq : m₁ ^ 2 - 2 = m₂ ^ 2 - 2 := by
        calc m₁ ^ 2 - 2 = k * ((m₁ ^ 2 - 2) / k) := (Nat.mul_div_cancel' h1).symm
          _ = k * ((m₂ ^ 2 - 2) / k) := by
              rw [show (m₁ ^ 2 - 2) / k = (m₂ ^ 2 - 2) / k from hEq]
          _ = m₂ ^ 2 - 2 := Nat.mul_div_cancel' h2
      have hm1_4 : 4 ≤ m₁ ^ 2 := by nlinarith [hm₁.1.1]
      have hm2_4 : 4 ≤ m₂ ^ 2 := by nlinarith [hm₂.1.1]
      have hsq : m₁ ^ 2 = m₂ ^ 2 := by omega
      nlinarith [hm₁.1.1, hm₂.1.1]
    have hnu_prod : (mkQuadSieve X y k hy).nu d * (mkQuadSieve X y k hy).totalMass =
        (nu2 (k * d) : ℝ) * (X : ℝ) / ((k * d : ℕ) : ℝ) := by
      simp only [mkQuadSieve, nuFunc_apply_of_ne_zero hd0]
      rw [nu2_mul_of_coprime hcop_kd, nu2_eq_two_pow_of_dvd_P_sieve hdP]
      push_cast; ring
    rw [BoundingSieve.rem, hmult, hnu_prod]
    have hkd_pos : 1 ≤ k * d := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hd0)
    have ha := card_Icc_dvd_sq_sub_two_approx X (k * d) hkd_pos
    rw [nu2_mul_of_coprime hcop_kd, nu2_eq_two_pow_of_dvd_P_sieve hdP] at ha ⊢
    push_cast at ha ⊢
    simpa [mul_assoc] using ha
  have hselb := selberg_siftedSum_le (mkQuadSieve X y k hy) (by positivity) hrem
  dsimp only at hselb
  have hfloor_y : ⌊(mkQuadSieve X y k hy).level⌋₊ = y := Nat.floor_natCast y
  have hG_eq : ∑ l ∈ (mkQuadSieve X y k hy).prodPrimes.divisors.filter (· ≤
    ⌊(mkQuadSieve X y k hy).level⌋₊),
      (mkQuadSieve X y k hy).selbergTerms l =
      ∑ l ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm l := by
    rw [hfloor_y]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 (P_sieve_squarefree y k)
    have hl0 : l ≠ 0 := hl_sq.ne_zero
    rw [BoundingSieve.selbergTerms_apply]
    simp only [mkQuadSieve, nuFunc_apply_of_ne_zero hl0, gTerm, hl0, ↓reduceIte]
    have hl_prod : (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hl_sq]
    rw [hl_prod, show (2 : ℝ) ^ l.primeFactors.card = ∏ _p ∈ l.primeFactors,
      (2 : ℝ) by simp,
      ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp7 := seven_le_of_prime_mod17 hpr ((prime_dvd_P_sieve_iff hpr).mp
      (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hl.1.1)).2.1
    have hp_r : (7 : ℝ) ≤ p := by exact_mod_cast hp7
    rw [nuFunc_prime hpr]
    have hne1 : (p : ℝ) ≠ 0 := by linarith
    have hne2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have herr_sum : ∑ d ∈ (mkQuadSieve X y k hy).prodPrimes.divisors.filter (· ≤
    ⌊(mkQuadSieve X y k hy).level⌋₊),
      (2 : ℝ) ^ d.primeFactors.card ≤ (y : ℝ) * (Real.log (y : ℝ) + 1) := by
    rw [hfloor_y]
    calc ∑ d ∈ (P_sieve y k).divisors.filter (· ≤ y), (2 : ℝ) ^ d.primeFactors.card
        ≤ ∑ d ∈ Finset.Icc 1 y, (2 : ℝ) ^ d.primeFactors.card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rw [Finset.mem_Icc]
          exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (P_sieve_squarefree y k).ne_zero
              hd.1.1), hd.2⟩
      _ ≤ (y : ℝ) * (Real.log (y : ℝ) + 1) := sum_two_pow_primeFactors_le hy
  rw [hG_eq] at hselb
  have hnonneg : 0 ≤
    ∑ d ∈ (mkQuadSieve X y k hy).prodPrimes.divisors.filter
      (· ≤ ⌊(mkQuadSieve X y k hy).level⌋₊),
      (2 : ℝ) ^ d.primeFactors.card := Finset.sum_nonneg fun _ _ => by positivity
  have hsq : (∑ d ∈ (mkQuadSieve X y k hy).prodPrimes.divisors.filter (· ≤
    ⌊(mkQuadSieve X y k hy).level⌋₊),
      (2 : ℝ) ^ d.primeFactors.card) ^ 2 ≤ ((y : ℝ) * (Real.log (y : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ hnonneg herr_sum 2
  have hmass : (mkQuadSieve X y k hy).totalMass = (nu2 k : ℝ) * (X : ℝ) / (k : ℝ) := rfl
  rw [hmass] at hselb
  exact hselb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsq (by positivity)) _)

/-- Counting lemma: every `m ∈ Icc 2 X` with `P(m^2 - 2) > X^(2 - δ)` is counted in the sifted
sum of `mkQuadSieve X y k hy` for `k = (m^2 - 2) / P(m^2 - 2) ∈ Icc 1 K`. -/
lemma card_N2_le_sum_quadSieve {X K y : ℕ} {δ : ℝ} (hX : 256 ≤ X) (hδ0 : 0 < δ)
  (hδ1 : δ ≤ 1 / 4)
    (hK : K = ⌊(X : ℝ) ^ δ⌋₊) (hy_ge1 : 1 ≤ y)
      (hy_le : (y : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)) :
    (((Finset.Icc 2 X).filter
      (fun m => (X : ℝ) ^ (2 - δ) < (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ))).card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 K, (mkQuadSieve X y k hy_ge1).siftedSum := by
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hsift_eq : ∀ k : ℕ, (mkQuadSieve X y k hy_ge1).siftedSum =
      (((mkQuadSieve X y k hy_ge1).support.filter
        (fun n => (mkQuadSieve X y k hy_ge1).prodPrimes.Coprime n)).card : ℝ) := by
    intro k
    rw [BoundingSieve.siftedSum, ← Finset.sum_filter]
    have hwt : ∀ a, (mkQuadSieve X y k hy_ge1).weights a = 1 := fun _ => rfl
    simp_rw [hwt]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hsift_eq, ← Nat.cast_sum]
  norm_cast
  rw [← Finset.card_sigma]
  let f : ℕ → Σ _ : ℕ, ℕ := fun m =>
    ⟨(m ^ 2 - 2) / Nat.maxPrimeFac (m ^ 2 - 2), Nat.maxPrimeFac (m ^ 2 - 2)⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    set n := m ^ 2 - 2
    set p := Nat.maxPrimeFac n
    set k := n / p
    have hn_gt1 : 1 < n := by
      have : 4 ≤ m ^ 2 := by nlinarith [hm.1.1]
      omega
    have hp_pr : p.Prime := Nat.prime_maxPrimeFac_of_one_lt n hn_gt1
    have hp_dvd : p ∣ n := Nat.maxPrimeFac_dvd
    have hkp : k * p = n := Nat.div_mul_cancel hp_dvd
    have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pr.pos
    have hn_lt : (n : ℝ) < (X : ℝ) ^ (2 : ℝ) := by
      have : n < X ^ 2 := by have : m ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hm.1.2 2; omega
      exact_mod_cast this
    have hk_le_K : k ≤ K := by
      rw [hK]
      refine Nat.le_floor ?_
      have hkp_r : (k : ℝ) * (p : ℝ) = (n : ℝ) := by exact_mod_cast hkp
      have hmul : (k : ℝ) * (X : ℝ) ^ (2 - δ) < (X : ℝ) ^ (2 : ℝ) := by
        have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        calc (k : ℝ) * (X : ℝ) ^ (2 - δ)
            < (k : ℝ) * (p : ℝ) := mul_lt_mul_of_pos_left hm.2 hk_rpos
          _ = (n : ℝ) := hkp_r
          _ < (X : ℝ) ^ (2 : ℝ) := hn_lt
      have hX2 : (X : ℝ) ^ (2 : ℝ) = (X : ℝ) ^ δ * (X : ℝ) ^ (2 - δ) := by
        rw [← Real.rpow_add hX_pos]; ring_nf
      rw [hX2] at hmul
      exact (lt_of_mul_lt_mul_right hmul (Real.rpow_nonneg hX_pos.le _)).le
    have hp_gt_y : y < p := by
      have h1 : (y : ℝ) < (p : ℝ) := by
        calc (y : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := hy_le
          _ ≤ (X : ℝ) ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
          _ < (p : ℝ) := hm.2
      exact_mod_cast h1
    have hcop : (P_sieve y k).Coprime p := by
      rw [Nat.coprime_comm, hp_pr.coprime_iff_not_dvd]
      intro hdvd
      have hle := ((prime_dvd_P_sieve_iff hp_pr).mp hdvd).1
      omega
    have hp_mem_supp : p ∈ (mkQuadSieve X y k hy_ge1).support := by
      simp only [mkQuadSieve, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨m, ⟨hm.1, ⟨p, hkp.symm⟩⟩, ?_⟩
      change n / k = p
      rw [← hkp, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, f]
    exact ⟨⟨hk_pos, hk_le_K⟩, hp_mem_supp, hcop⟩
  · intro m₁ hm₁ m₂ hm₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    have hk_eq : (m₁ ^ 2 - 2) / Nat.maxPrimeFac (m₁ ^ 2 - 2) =
        (m₂ ^ 2 - 2) / Nat.maxPrimeFac (m₂ ^ 2 - 2) := congr_arg Sigma.fst hEq
    have hp_eq : Nat.maxPrimeFac (m₁ ^ 2 - 2) = Nat.maxPrimeFac (m₂ ^ 2 - 2) :=
      congr_arg Sigma.snd hEq
    have hn_eq : m₁ ^ 2 - 2 = m₂ ^ 2 - 2 := by
      calc m₁ ^ 2 - 2 =
        (m₁ ^ 2 - 2) / Nat.maxPrimeFac (m₁ ^ 2 - 2) * Nat.maxPrimeFac (m₁ ^ 2 - 2) :=
            (Nat.div_mul_cancel Nat.maxPrimeFac_dvd).symm
        _ = (m₂ ^ 2 - 2) / Nat.maxPrimeFac (m₂ ^ 2 - 2) * Nat.maxPrimeFac (m₂ ^ 2 - 2) := by
            rw [hk_eq, hp_eq]
        _ = m₂ ^ 2 - 2 := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
    have hm1_4 : 4 ≤ m₁ ^ 2 := by nlinarith [hm₁.1.1]
    have hm2_4 : 4 ≤ m₂ ^ 2 := by nlinarith [hm₂.1.1]
    have hsq : m₁ ^ 2 = m₂ ^ 2 := by omega
    nlinarith [hm₁.1.1, hm₂.1.1]

/-- Selberg sieve upper bound on `N₂`: the number of `m ∈ Icc 2 X` with `P(m^2 - 2) > X^(2 -
δ)`. -/
theorem N2_upper_bound {X : ℕ} {δ : ℝ} (hX : 256 ≤ X) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    (((Finset.Icc 2 X).filter
      (fun m => (X : ℝ) ^ (2 - δ) < (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ))).card : ℝ) ≤
      (192 * Real.exp 14) * (X : ℝ) * (δ + 1 / Real.log (X : ℝ)) +
      2 * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) * (Real.log (X : ℝ) + 1) ^ 3 := by
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  set K : ℕ := ⌊(X : ℝ) ^ δ⌋₊
  set y : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊
  have hK_ge1 : 1 ≤ K := Nat.le_floor (by
    simpa using Real.one_le_rpow hX_gt1.le hδ0.le)
  have hK_le : (K : ℝ) ≤ (X : ℝ) ^ δ := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hy_ge4 : 4 ≤ y := Nat.le_floor (by
    have h256 : (4 : ℝ) ^ (4 : ℝ) ≤ (X : ℝ) := by norm_num; exact_mod_cast hX
    calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h256 (by norm_num))
  have hy_ge1 : 1 ≤ y := by omega
  have hy_le : (y : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
    Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hlog_y_ge : Real.log (X : ℝ) / 8 ≤ Real.log (y : ℝ) := by
    have h2_le : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
      have h256 : (2 : ℝ) ^ (8 : ℝ) ≤ (X : ℝ) := by norm_num; exact_mod_cast hX
      calc (2 : ℝ) = ((2 : ℝ) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) h256 (by norm_num)
    have hy1 : (X : ℝ) ^ ((1 : ℝ) / 4) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    have hy2 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by
      have : (4 : ℝ) ≤ y := by exact_mod_cast hy_ge4
      linarith
    have hsq18 : (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 8) =
      (X : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hX18_le_y : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (y : ℝ) := by nlinarith
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hX18_le_y
    rw [Real.log_rpow hX_pos] at hlog
    linarith
  set N2Set := (Finset.Icc 2 X).filter
    (fun m => (X : ℝ) ^ (2 - δ) < (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ))
  have hN2_le_sum : (N2Set.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K,
    (mkQuadSieve X y k hy_ge1).siftedSum :=
    card_N2_le_sum_quadSieve hX hδ0 hδ1 rfl hy_ge1 hy_le
  -- Step 2: Sum `quadSieve_siftedSum_le` over `k ∈ Icc 1 K`.
  have hk_bound : ∀ k ∈ Finset.Icc 1 K,
      (mkQuadSieve X y k hy_ge1).siftedSum ≤
        ((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) /
          (∑ l ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm l) +
        (2 * (nu2 k : ℝ)) * ((y : ℝ) * (Real.log (y : ℝ) + 1)) ^ 2 :=
    fun k hk => quadSieve_siftedSum_le hy_ge1 (Finset.mem_Icc.mp hk).1
  -- Step 3: Sum over `k ∈ Icc 1 K` and bound both the main sum and the error sum.
  set G1 := ∑ l ∈ (P_sieve y 1).divisors.filter (· ≤ y), gTerm l
  have hG1_ge : Real.log (X : ℝ) / (96 * Real.exp 8) ≤ G1 := by
    have h1 := G1_lower_bound (show 1 ≤ y by omega)
    calc Real.log (X : ℝ) / (96 * Real.exp 8)
        = (Real.log (X : ℝ) / 8) / (12 * Real.exp 8) := by ring
      _ ≤ Real.log (y : ℝ) / (12 * Real.exp 8) := by gcongr
      _ ≤ G1 := h1
  have hG1_pos : 0 < G1 := lt_of_lt_of_le (by positivity) hG1_ge
  have hmain_sum : ∑ k ∈ Finset.Icc 1 K,
      ((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) /
        (∑ l ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm l) ≤
      (192 * Real.exp 14) * (X : ℝ) * (δ + 1 / Real.log (X : ℝ)) := by
    have hterm_le : ∀ k ∈ Finset.Icc 1 K,
        ((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) /
          (∑ l ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm l) ≤
        ((X : ℝ) / G1) * (((nu2 k : ℝ) / (k : ℝ)) *
          ∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
            ((q : ℝ) / ((q : ℝ) - 2))) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      set Gk := ∑ l ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm l
      have h1_mem : 1 ∈ (P_sieve y k).divisors.filter (· ≤ y) := by
        simp [Nat.mem_divisors, (P_sieve_squarefree y k).ne_zero, show 1 ≤ y by omega]
      have hGk_pos : 0 < Gk := by
        refine Finset.sum_pos' (fun l hl => ?_) ⟨1, h1_mem, by simp [gTerm_one]⟩
        exact gTerm_nonneg_of_dvd_P_sieve (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1
      have hrel := G1_le_prod_mul_Gk (y := y) hk.1
      have hinv : 1 / Gk ≤ (∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
          ((q : ℝ) / ((q : ℝ) - 2))) / G1 := by
        rw [div_le_div_iff₀ hGk_pos hG1_pos, one_mul]
        exact hrel
      calc ((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) / Gk
          = ((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) * (1 / Gk) := by ring
        _ ≤ ((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) *
            ((∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
              ((q : ℝ) / ((q : ℝ) - 2))) / G1) := by gcongr
        _ = ((X : ℝ) / G1) * (((nu2 k : ℝ) / (k : ℝ)) *
            ∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
              ((q : ℝ) / ((q : ℝ) - 2))) := by ring
    have hlogK_le : Real.log (K : ℝ) ≤ δ * Real.log (X : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hK_le
      rwa [Real.log_rpow hX_pos] at h1
    calc ∑ k ∈ Finset.Icc 1 K,
          ((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) /
            (∑ l ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm l)
        ≤ ∑ k ∈ Finset.Icc 1 K, ((X : ℝ) / G1) * (((nu2 k : ℝ) / (k : ℝ)) *
            ∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
              ((q : ℝ) / ((q : ℝ) - 2))) := Finset.sum_le_sum hterm_le
      _ = ((X : ℝ) / G1) * ∑ k ∈ Finset.Icc 1 K, ((nu2 k : ℝ) / (k : ℝ)) *
            ∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
              ((q : ℝ) / ((q : ℝ) - 2)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((X : ℝ) / (Real.log (X : ℝ) / (96 * Real.exp 8))) *
            (2 * Real.exp 6 * (Real.log (K : ℝ) + 1)) := by
          have hwt := sum_k_weights_upper_bound hK_ge1
          have hwt_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 K, ((nu2 k : ℝ) / (k : ℝ)) *
              ∏ q ∈ k.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 7),
                ((q : ℝ) / ((q : ℝ) - 2)) := by
            refine Finset.sum_nonneg fun k _ =>
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (Finset.prod_nonneg fun q hq => ?_)
            have hqm := Finset.mem_filter.mp hq
            have hq7 := seven_le_of_prime_mod17 (Nat.prime_of_mem_primeFactors hqm.1) hqm.2
            have : (7 : ℝ) ≤ q := by exact_mod_cast hq7
            exact div_nonneg (Nat.cast_nonneg _) (by linarith)
          exact mul_le_mul (div_le_div_of_nonneg_left hX_pos.le (by positivity) hG1_ge)
            hwt hwt_nonneg (div_nonneg hX_pos.le (by positivity))
      _ ≤ ((X : ℝ) / (Real.log (X : ℝ) / (96 * Real.exp 8))) *
            (2 * Real.exp 6 * (δ * Real.log (X : ℝ) + 1)) := by gcongr
      _ = (192 * Real.exp 14) * (X : ℝ) * (δ + 1 / Real.log (X : ℝ)) := by
          have hexp : Real.exp 14 = Real.exp 8 * Real.exp 6 := by
            rw [← Real.exp_add]; norm_num
          rw [hexp]
          field_simp
          ring
  have herr_sum : ∑ k ∈ Finset.Icc 1 K,
      (2 * (nu2 k : ℝ)) * ((y : ℝ) * (Real.log (y : ℝ) + 1)) ^ 2 ≤
      2 * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) * (Real.log (X : ℝ) + 1) ^ 3 := by
    rw [← Finset.sum_mul]
    have hnu_sum : ∑ k ∈ Finset.Icc 1 K,
      2 * (nu2 k : ℝ) ≤ 2 * (K : ℝ) * (Real.log (K : ℝ) + 1) :=
      by
      calc ∑ k ∈ Finset.Icc 1 K, 2 * (nu2 k : ℝ)
          = 2 * ∑ k ∈ Finset.Icc 1 K, (nu2 k : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k.primeFactors.card := by
            gcongr with k hk
            rw [Finset.mem_Icc] at hk
            exact_mod_cast nu2_le_two_pow_card_primeFactors k hk.1
        _ ≤ 2 * ((K : ℝ) * (Real.log (K : ℝ) + 1)) := by
            gcongr; exact sum_two_pow_primeFactors_le hK_ge1
        _ = 2 * (K : ℝ) * (Real.log (K : ℝ) + 1) := by ring
    have hK_le_X : (K : ℝ) ≤ (X : ℝ) := hK_le.trans (by
      calc (X : ℝ) ^ δ ≤ (X : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
        _ = (X : ℝ) := Real.rpow_one _)
    have hy_le_X : (y : ℝ) ≤ (X : ℝ) := hy_le.trans (by
      calc (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) hK_le_X
    have hlogy_le : Real.log (y : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) hy_le_X
    have hKy2 : (K : ℝ) * (y : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
      calc (K : ℝ) * (y : ℝ) ^ 2
          ≤ (X : ℝ) ^ δ * ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by gcongr
        _ = (X : ℝ) ^ δ * (X : ℝ) ^ ((1 : ℝ) / 2) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        _ = (X : ℝ) ^ ((1 : ℝ) / 2 + δ) := by rw [← Real.rpow_add hX_pos, add_comm]
    have hlogK0 : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK_ge1)
    have hlogy0 : 0 ≤ Real.log (y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))
    calc (∑ k ∈ Finset.Icc 1 K, 2 * (nu2 k : ℝ)) * ((y : ℝ) * (Real.log (y : ℝ) + 1)) ^ 2
        ≤ (2 * (K : ℝ) * (Real.log (K : ℝ) + 1)) *
          ((y : ℝ) * (Real.log (y : ℝ) + 1)) ^ 2 := by
          gcongr
      _ = 2 * ((K : ℝ) * (y : ℝ) ^ 2) *
          ((Real.log (K : ℝ) + 1) * (Real.log (y : ℝ) + 1) ^ 2) := by
          ring
      _ ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) *
          ((Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) ^ 2) :=
          by
          gcongr
      _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) * (Real.log (X : ℝ) + 1) ^ 3 := by ring
  calc (N2Set.card : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 K, (mkQuadSieve X y k hy_ge1).siftedSum := hN2_le_sum
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          (((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) /
            (∑ l ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm l) +
          (2 * (nu2 k : ℝ)) * ((y : ℝ) * (Real.log (y : ℝ) + 1)) ^ 2) :=
            Finset.sum_le_sum hk_bound
    _ = (∑ k ∈ Finset.Icc 1 K,
          ((nu2 k : ℝ) * (X : ℝ) / (k : ℝ)) /
            (∑ l ∈ (P_sieve y k).divisors.filter (· ≤ y), gTerm l)) +
        ∑ k ∈ Finset.Icc 1 K,
          (2 * (nu2 k : ℝ)) * ((y : ℝ) * (Real.log (y : ℝ) + 1)) ^ 2 := Finset.sum_add_distrib
    _ ≤ (192 * Real.exp 14) * (X : ℝ) * (δ + 1 / Real.log (X : ℝ)) +
        2 * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) * (Real.log (X : ℝ) + 1) ^ 3 :=
          add_le_add hmain_sum herr_sum

end PartE_SieveN2

section PartF_MainTheorem

/-- Combining the Chebyshev lower bound on `BigQuad` with an upper bound on `N₂` yields
`BigQuad.card ≥ X / 2 + (δ / 24) * X`. -/
lemma card_bigQuad_ge_of_N2_le {X : ℕ} {δ : ℝ} (hX : 2 ≤ X) (hδ0 : 0 < δ)
  (hδ1 : δ ≤ 1 / 4)
    (hN2_small : ((((Finset.Icc 2 X).filter
      (fun m => (X : ℝ) ^ (2 - δ) < (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ))).card : ℝ)) ≤
      (1 / 3 : ℝ) * (X : ℝ))
    (hC3_small : ((2 + Real.log 2) + Real.log 2 / 2 + 1 +
      (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4))) + 16 + 32 * (Real.log 4 + 1)) *
      (X : ℝ) / Real.log (X : ℝ) ≤ (δ / 12) * (X : ℝ)) :
    (X : ℝ) / 2 + (δ / 24) * (X : ℝ) ≤
      (((Finset.Icc 2 X).filter (fun m => X + 1 < Nat.maxPrimeFac (m ^ 2 - 2))).card : ℝ) := by
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  set BigQuad := (Finset.Icc 2 X).filter (fun m => X + 1 < Nat.maxPrimeFac (m ^ 2 - 2))
  set N2Set := (Finset.Icc 2 X).filter
    (fun m => (X : ℝ) ^ (2 - δ) < (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ))
  have hcheb := chebyshev_bigQuad_lower_bound hX
  dsimp only at hcheb
  have hupper_BigQuad :
      ∑ m ∈ BigQuad, Real.log (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ) ≤
      (2 - δ) * Real.log (X : ℝ) * (BigQuad.card : ℝ) +
      δ * Real.log (X : ℝ) * (N2Set.card : ℝ) := by
    have hterm : ∀ m ∈ BigQuad,
        Real.log (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ) ≤
        (2 - δ) * Real.log (X : ℝ) +
        if m ∈ N2Set then δ * Real.log (X : ℝ) else 0 := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      by_cases hm2 : m ∈ N2Set
      · rw [ite_eq_left hm2]
        have hle : Nat.maxPrimeFac (m ^ 2 - 2) ≤ X ^ 2 := by
          have h1 : Nat.maxPrimeFac (m ^ 2 - 2) ≤ m ^ 2 - 2 := Nat.maxPrimeFac_le
          have h2 : m ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hm.1.2 2
          omega
        have hp_pos : (0 : ℝ) < (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ) := by
          exact_mod_cast (show 0 < Nat.maxPrimeFac (m ^ 2 - 2) by omega)
        have hlog := Real.log_le_log hp_pos
          (by exact_mod_cast hle : (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ) ≤ (X : ℝ) ^ 2)
        rw [Real.log_pow] at hlog
        push_cast at hlog
        linarith
      · rw [ite_eq_right hm2, add_zero]
        have hle : (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ) ≤ (X : ℝ) ^ (2 - δ) := by
          by_contra hgt
          push Not at hgt
          exact hm2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, hgt⟩)
        have hp_pos : (0 : ℝ) < (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ) := by
          exact_mod_cast (show 0 < Nat.maxPrimeFac (m ^ 2 - 2) by omega)
        have hlog := Real.log_le_log hp_pos hle
        rwa [Real.log_rpow hX_pos] at hlog
    calc ∑ m ∈ BigQuad, Real.log (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ)
        ≤ ∑ m ∈ BigQuad, ((2 - δ) * Real.log (X : ℝ) +
            if m ∈ N2Set then δ * Real.log (X : ℝ) else 0) := Finset.sum_le_sum hterm
      _ = (2 - δ) * Real.log (X : ℝ) * (BigQuad.card : ℝ) +
          ∑ m ∈ BigQuad, if m ∈ N2Set then δ * Real.log (X : ℝ) else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (2 - δ) * Real.log (X : ℝ) * (BigQuad.card : ℝ) +
          δ * Real.log (X : ℝ) * (N2Set.card : ℝ) := by
          gcongr
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          gcongr
          intro m hm
          exact (Finset.mem_filter.mp hm).2
  have h1 : (X : ℝ) * Real.log (X : ℝ) - ((2 + Real.log 2) + Real.log 2 / 2 + 1 +
      (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4))) + 16 + 32 * (Real.log 4 + 1)) *
        (X : ℝ) ≤
      ((2 - δ) * (BigQuad.card : ℝ) + δ * (N2Set.card : ℝ)) * Real.log (X : ℝ) := by
    linarith
  have h2 : (X : ℝ) - ((2 + Real.log 2) + Real.log 2 / 2 + 1 +
      (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4))) + 16 + 32 * (Real.log 4 + 1)) *
      (X : ℝ) / Real.log (X : ℝ) ≤
      (2 - δ) * (BigQuad.card : ℝ) + δ * (N2Set.card : ℝ) := by
    have := (div_le_iff₀ hlogX_pos).mpr h1
    rw [sub_div, mul_div_cancel_right₀ _ hlogX_pos.ne'] at this
    exact this
  have hδN2 : δ * (N2Set.card : ℝ) ≤ (δ / 3) * (X : ℝ) := by
    have := mul_le_mul_of_nonneg_left hN2_small hδ0.le
    linarith
  have h3 : (2 - δ) * ((X : ℝ) / 2) + (δ / 12) * (X : ℝ) ≤ (2 - δ) *
    (BigQuad.card : ℝ) := by
    linarith
  have h4 : (2 - δ) * ((X : ℝ) / 2 + (δ / 24) * (X : ℝ)) ≤ (2 - δ) *
    (BigQuad.card : ℝ) := by
    have h2d : (2 - δ) * ((δ / 24) * (X : ℝ)) ≤ (δ / 12) * (X : ℝ) := by
      have hsub : 2 - δ ≤ 2 := by linarith
      have := mul_le_mul_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ (δ / 24) * (X : ℝ))
      linarith
    linarith
  exact le_of_mul_le_mul_left h4 (by linarith)

/-- Main theorem (Balog 2001, Erdős Problem 372): there are infinitely many `n : ℕ` such that
`Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
  Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)`. -/
theorem erdos_372_main :
    {n : ℕ | Nat.maxPrimeFac n > Nat.maxPrimeFac (n + 1) ∧
      Nat.maxPrimeFac (n + 1) > Nat.maxPrimeFac (n + 2)}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  set C_abs : ℝ := 192 * Real.exp 14
  set C₃ : ℝ := (2 + Real.log 2) + Real.log 2 / 2 + 1 +
    (Real.log 4 + 4 + 3 * (2 + 2 * (Real.log 4 + 4))) + 16 + 32 * (Real.log 4 + 1)
  set δ : ℝ := min ((1 : ℝ) / 4) (1 / (4 * C_abs))
  have hC_abs_pos : 0 < C_abs := by positivity
  have hC₃_pos : 0 < C₃ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    dsimp only [C₃]; linarith
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hCδ : C_abs * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * C_abs) := min_le_right _ _
    calc C_abs * δ ≤ C_abs * (1 / (4 * C_abs)) := by gcongr
      _ = 1 / 4 := by field_simp
  -- Choose `N : ℕ` large enough and set `X := N ^ 16`.
  let R : ℝ := max 2 (max (Real.exp (12 * (C₃ + C_abs) / δ))
    (max (24 * (12 * (2 * 17 ^ 3))) (24 * ((M : ℝ) + 5) / δ)))
  set N : ℕ := ⌈R⌉₊ + 2
  set X : ℕ := N ^ 16
  have hN_ge2 : 2 ≤ N := by omega
  have hN_r : R ≤ (N : ℝ) :=
    (Nat.le_ceil R).trans (by exact_mod_cast (show ⌈R⌉₊ ≤ N by omega))
  have hX_ge256 : 256 ≤ X := by
    have : 2 ^ 16 ≤ N ^ 16 := Nat.pow_le_pow_left hN_ge2 16
    norm_num at this
    omega
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hX_gt1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hX_eq : (X : ℝ) = (N : ℝ) ^ (16 : ℕ) := by dsimp only [X]; push_cast; rfl
  -- Bound `Real.log X ≥ 12 * (C₃ + C_abs) / δ`.
  have hlogX_ge : 12 * (C₃ + C_abs) / δ ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (12 * (C₃ + C_abs) / δ) ≤ (N : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hN_r)
    have hN_le_X : (N : ℝ) ≤ (X : ℝ) := by
      rw [hX_eq]
      exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
    have h2 := Real.log_le_log (Real.exp_pos _) (h1.trans hN_le_X)
    rwa [Real.log_exp] at h2
  -- Bound `Real.log X ≤ 16 * N`, so `(Real.log X + 1)^3 ≤ 17^3 * N^3`.
  have hlogX_le : Real.log (X : ℝ) + 1 ≤ 17 * (N : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hN_pos
    rw [hX_eq, Real.log_pow]
    push_cast
    linarith
  -- Bound `2 * X ^ (1/2 + δ) * (Real.log X + 1)^3 ≤ (1 / 24) * X`.
  have herr_small : 2 * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) * (Real.log (X : ℝ) + 1) ^ 3 ≤
      (1 / 24 : ℝ) * (X : ℝ) := by
    have hX34 : (X : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ (N : ℝ) ^ (12 : ℕ) := by
      calc (X : ℝ) ^ ((1 : ℝ) / 2 + δ)
          ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
        _ = ((N : ℝ) ^ (16 : ℝ)) ^ ((3 : ℝ) / 4) := by
            rw [hX_eq, ← Real.rpow_natCast (N : ℝ) 16]; norm_num
        _ = (N : ℝ) ^ (12 : ℝ) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
        _ = (N : ℝ) ^ (12 : ℕ) := Real.rpow_natCast _ 12
    have hN_big : 24 * (12 * (2 * (17 : ℝ) ^ 3)) ≤ (N : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_r))
    calc 2 * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) * (Real.log (X : ℝ) + 1) ^ 3
        ≤ 2 * (N : ℝ) ^ (12 : ℕ) * (17 * (N : ℝ)) ^ 3 := by gcongr
      _ = (2 * 17 ^ 3) * (N : ℝ) ^ (15 : ℕ) := by ring
      _ ≤ ((1 / 24 : ℝ) * (N : ℝ)) * (N : ℝ) ^ (15 : ℕ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
      _ = (1 / 24 : ℝ) * (X : ℝ) := by rw [hX_eq]; ring
  -- Bound `N2Set.card ≤ (1 / 3) * X`.
  set N2Set := (Finset.Icc 2 X).filter
    (fun m => (X : ℝ) ^ (2 - δ) < (Nat.maxPrimeFac (m ^ 2 - 2) : ℝ))
  have hN2_small : (N2Set.card : ℝ) ≤ (1 / 3 : ℝ) * (X : ℝ) := by
    have h1 : (N2Set.card : ℝ) ≤ C_abs * (X : ℝ) * (δ + 1 / Real.log (X : ℝ)) +
        2 * (X : ℝ) ^ ((1 : ℝ) / 2 + δ) * (Real.log (X : ℝ) + 1) ^ 3 :=
      N2_upper_bound hX_ge256 hδ_pos hδ_le
    have h2 : C_abs * (X : ℝ) * (1 / Real.log (X : ℝ)) ≤ (1 / 24 : ℝ) * (X : ℝ) := by
      have hlog_ge24 : 24 * C_abs ≤ Real.log (X : ℝ) := by
        have hdiv : 24 * C_abs ≤ 12 * (C₃ + C_abs) / δ := by
          rw [le_div_iff₀ hδ_pos]
          have h1 : 24 * C_abs * δ ≤ 6 * C_abs := by
            have := mul_le_mul_of_nonneg_left hδ_le (by positivity : (0 : ℝ) ≤ 24 * C_abs)
            linarith
          linarith
        linarith
      rw [mul_one_div, div_le_iff₀ hlogX_pos]
      have := mul_le_mul_of_nonneg_right hlog_ge24 hX_pos.le
      linarith
    have h3 : C_abs * (X : ℝ) * (δ + 1 / Real.log (X : ℝ)) =
        (C_abs * δ) * (X : ℝ) + C_abs * (X : ℝ) * (1 / Real.log (X : ℝ)) := by ring
    have h4 : (C_abs * δ) * (X : ℝ) ≤ (1 / 4 : ℝ) * (X : ℝ) :=
      mul_le_mul_of_nonneg_right hCδ hX_pos.le
    linarith
  -- Bound `C₃ * X / Real.log X ≤ (δ / 12) * X`.
  have hC3_small : C₃ * (X : ℝ) / Real.log (X : ℝ) ≤ (δ / 12) * (X : ℝ) := by
    rw [div_le_iff₀ hlogX_pos]
    have h1 : 12 * C₃ ≤ δ * Real.log (X : ℝ) := by
      have h := (div_le_iff₀ hδ_pos).mp hlogX_ge
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hX_pos.le
    linarith
  -- Combine with Chebyshev lower bound on `BigQuad`.
  set BigQuad := (Finset.Icc 2 X).filter (fun m => X + 1 < Nat.maxPrimeFac (m ^ 2 - 2))
  have hBigQuad_ge : (X : ℝ) / 2 + (δ / 24) * (X : ℝ) ≤ (BigQuad.card : ℝ) :=
    card_bigQuad_ge_of_N2_le (by omega) hδ_pos hδ_le hN2_small hC3_small
  -- Intersect `BigQuad` and `(Finset.Icc 2 X).filter NotPeak`.
  set NPSet := (Finset.Icc 2 X).filter NotPeak
  have hNP_ge : ((X : ℝ) - 2) / 2 ≤ (NPSet.card : ℝ) := by
    have h1 := card_notPeak_ge X
    have h2 : X - 2 ≤ 2 * ((X - 1) / 2) := by omega
    have h2r : ((X : ℝ) - 2) ≤ 2 * (((X - 1) / 2 : ℕ) : ℝ) := by
      have : ((X - 2 : ℕ) : ℝ) ≤ 2 * (((X - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      exact this
    have h1r : (((X - 1) / 2 : ℕ) : ℝ) ≤ (NPSet.card : ℝ) := by exact_mod_cast h1
    linarith
  have hinter_ge : (δ / 24) * (X : ℝ) - 1 ≤ ((BigQuad ∩ NPSet).card : ℝ) := by
    have hunion_sub : BigQuad ∪ NPSet ⊆ Finset.Icc 2 X :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hunion_card : (BigQuad ∪ NPSet).card ≤ X := by
      calc (BigQuad ∪ NPSet).card ≤ (Finset.Icc 2 X).card := Finset.card_le_card hunion_sub
        _ = X + 1 - 2 := Nat.card_Icc 2 X
        _ ≤ X := by omega
    have hcard_eq := Finset.card_union_add_card_inter BigQuad NPSet
    have hcard_r : ((BigQuad ∪ NPSet).card : ℝ) + ((BigQuad ∩ NPSet).card : ℝ) =
        (BigQuad.card : ℝ) + (NPSet.card : ℝ) := by exact_mod_cast hcard_eq
    have hunion_r : ((BigQuad ∪ NPSet).card : ℝ) ≤ (X : ℝ) := by exact_mod_cast hunion_card
    linarith
  -- Show `(BigQuad ∩ NPSet).card > M + 3`, so there exists `m ∈ BigQuad ∩ NPSet` with `M + 2
  -- < m`.
  have hcard_gt : M + 3 < (BigQuad ∩ NPSet).card := by
    have hX_big : 24 * ((M : ℝ) + 5) / δ ≤ (X : ℝ) := by
      have h1 : 24 * ((M : ℝ) + 5) / δ ≤ (N : ℝ) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_r))
      have hN_le_X : (N : ℝ) ≤ (X : ℝ) := by
        rw [hX_eq]
        exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      linarith
    have hmul : (M : ℝ) + 5 ≤ (δ / 24) * (X : ℝ) := by
      have := (div_le_iff₀ hδ_pos).mp hX_big
      linarith
    have hreal : ((M + 3 : ℕ) : ℝ) < ((BigQuad ∩ NPSet).card : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  have hexists_m : ∃ m ∈ BigQuad ∩ NPSet, M + 2 < m := by
    by_contra hall
    push Not at hall
    have hsub : BigQuad ∩ NPSet ⊆ Finset.range (M + 3) := by
      intro m hm
      rw [Finset.mem_range]
      have := hall m hm
      omega
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_range (M + 3))
    omega
  obtain ⟨m, hm, hm_gt⟩ := hexists_m
  rw [Finset.mem_inter] at hm
  have hm_big := Finset.mem_filter.mp hm.1
  have hm_icc := Finset.mem_Icc.mp hm_big.1
  have hm_np := (Finset.mem_filter.mp hm.2).2
  refine ⟨m ^ 2 - 2, ?_, ?_⟩
  · exact descending_of_bigQuad_of_notPeak hm_icc.1 hm_icc.2 hm_big.2 hm_np
  · have h1 : (M + 2) * (M + 2) < m * m := Nat.mul_lt_mul'' hm_gt hm_gt
    have h2 : m ^ 2 = m * m := sq m
    have h3 : M + 4 ≤ (M + 2) * (M + 2) := by
      calc M + 4 ≤ M + 2 + (M + 2) := by omega
        _ = 2 * (M + 2) := by ring
        _ ≤ (M + 2) * (M + 2) := Nat.mul_le_mul_right (M + 2) (by omega)
    omega

end PartF_MainTheorem

end Erdos372
