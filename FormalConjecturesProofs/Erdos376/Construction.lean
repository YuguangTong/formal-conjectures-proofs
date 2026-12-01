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

public import FormalConjecturesProofs.Erdos376.Kummer
public import Mathlib.Data.Set.Finite.Basic

/-!
# Simultaneous Small-Digit Construction (EGRS75 Theorem 1)

This file proves the simultaneous base-`p` and base-`q` small-digit existence theorem of
Erdős, Graham, Ruzsa, and Straus (1975): for any two odd primes `p` and `q`, there are
infinitely many natural numbers `n` whose base-`p` digits all satisfy `2 * d < p` and
whose base-`q` digits all satisfy `2 * d < q`.

## Proof overview

The proof is completely elementary over `ℕ` (a discrete Newhouse gap lemma):

* For `p = q`, the powers `p ^ k` have all base-`p` digits in `{0, 1}`, hence `2 * d < p`.
* For `p ≠ q`, at least one of `p, q` is `≥ 5`. Define `halfPow p a = (p ^ a - 1) / 2` and
  the `p`-block `[u * p ^ a, u * p ^ a + halfPow p a]`. When `p` and `q` are odd and
  `Balanced p q a b` holds (meaning `halfPow p (a - 1) ≤ halfPow q b` and
  `halfPow q (b - 1) ≤ halfPow p a`), any intersecting `p`-block and `q`-block can be
  refined by subdividing whichever block has the larger child width while preserving
  `Balanced`, descending to `a = b = 0` to produce a common integer `n` with small digits
  in both bases.
* For `p ≥ 5` and any `N`, choosing `a = N + 1` and the least `b + 1` with
  `halfPow p a < halfPow q (b + 1)` yields a balanced intersecting pair starting at
  `u = 1, v = 0` (when `p ^ a ≤ halfPow q (b + 1)`) or `u = 0, v = 1` at `(a + 1, b + 1)`
  (when `halfPow q (b + 1) < p ^ a`, using `p ≥ 5`), giving a solution `n > N`.
-/


@[expose] public section

namespace FormalConjecturesProofs.Erdos376

private def SmallDigits (p n : ℕ) : Prop :=
  ∀ d ∈ Nat.digits p n, 2 * d < p

private lemma smallDigits_zero (p : ℕ) : SmallDigits p 0 := by
  simp [SmallDigits]

private lemma smallDigits_one {p : ℕ} (hp : 2 < p) : SmallDigits p 1 := by
  simpa [SmallDigits, pow_zero] using forall_digits_pow_two_mul_lt (p := p) (k := 0) hp

private lemma smallDigits_mul_add {p u d : ℕ} (hp : 1 < p) (hu : SmallDigits p u)
    (hd : 2 * d < p) : SmallDigits p (u * p + d) := by
  have hdp : d < p ^ 1 := by simp; omega
  have hd_dig : ∀ x ∈ Nat.digits p d, 2 * x < p := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [Nat.digits_of_lt p d hd0 (by omega)]
      simp [hd]
  simpa [SmallDigits, pow_one] using forall_digits_mul_pow_add_two_mul_lt hp hdp hu hd_dig

/-! ### Half-power widths and balanced block pairs -/

private def halfPow (p a : ℕ) : ℕ := (p ^ a - 1) / 2

private lemma two_mul_halfPow_add_one {p : ℕ} (hodd : Odd p) (a : ℕ) :
    2 * halfPow p a + 1 = p ^ a := by
  unfold halfPow
  obtain ⟨t, ht⟩ := hodd.pow (n := a)
  omega

private lemma halfPow_zero (p : ℕ) : halfPow p 0 = 0 := by
  simp [halfPow]

private lemma halfPow_succ {p : ℕ} (hodd : Odd p) (a : ℕ) :
    halfPow p (a + 1) = (p - 1) / 2 * p ^ a + halfPow p a := by
  have h1 := two_mul_halfPow_add_one hodd a
  have h2 := two_mul_halfPow_add_one hodd (a + 1)
  obtain ⟨t, rfl⟩ := hodd
  have hpow : (2 * t + 1) ^ (a + 1) = (2 * t + 1) * (2 * t + 1) ^ a := pow_succ' _ _
  have hhalf : (2 * t + 1 - 1) / 2 = t := by omega
  rw [hhalf]
  linarith

private lemma halfPow_mono {p : ℕ} (hp : 1 ≤ p) {a b : ℕ} (h : a ≤ b) :
    halfPow p a ≤ halfPow p b := by
  unfold halfPow
  have := Nat.pow_le_pow_right hp h
  omega

/-- Two scales `(a, b)` are balanced if neither child width exceeds the other parent width. -/
private def Balanced (p q a b : ℕ) : Prop :=
  (0 < a → halfPow p (a - 1) ≤ halfPow q b) ∧ (0 < b → halfPow q (b - 1) ≤ halfPow p a)

/-! ### Subdivision and downward descent -/

/-- If a `p`-block `[u * p ^ (a + 1), u * p ^ (a + 1) + halfPow p (a + 1)]` intersects an
interval `[x, y]` of width at least `halfPow p a`, then at least one child subblock
`[(u * p + d) * p ^ a, (u * p + d) * p ^ a + halfPow p a]` with `d ≤ (p - 1) / 2` still
intersects `[x, y]`. -/
private lemma exists_subblock_inter {p u a x y : ℕ} (hp_odd : Odd p)
    (hL : u * p ^ (a + 1) ≤ y)
    (hR : x ≤ u * p ^ (a + 1) + halfPow p (a + 1))
    (hwidth : x + halfPow p a ≤ y) :
    ∃ d ≤ (p - 1) / 2,
      (u * p + d) * p ^ a ≤ y ∧ x ≤ (u * p + d) * p ^ a + halfPow p a := by
  let L : ℕ → ℕ := fun j => (u * p + j) * p ^ a
  let R : ℕ → ℕ := fun j => L j + halfPow p a
  have hL0 : L 0 = u * p ^ (a + 1) := by
    simp [L, mul_assoc, ← pow_succ']
  have hR_top : R ((p - 1) / 2) = u * p ^ (a + 1) + halfPow p (a + 1) := by
    simp only [R, L, add_mul, mul_assoc, ← pow_succ', add_assoc, halfPow_succ hp_odd]
  have hgap : ∀ j, L (j + 1) = R j + halfPow p a + 1 := fun j => by
    have hpow := two_mul_halfPow_add_one hp_odd a
    have hstep : L (j + 1) = L j + p ^ a := by
      simp only [L, add_mul, one_mul, add_assoc]
    dsimp only [R]
    omega
  have hrec : ∀ k, (∃ j ≤ k, L j ≤ y ∧ x ≤ R j) ∨ R k < x := by
    intro k
    induction k with
    | zero =>
      rcases le_or_gt x (R 0) with hx | hx
      · exact Or.inl ⟨0, le_rfl, hL0 ▸ hL, hx⟩
      · exact Or.inr hx
    | succ k ih =>
      rcases ih with ⟨j, hjk, hjL, hjR⟩ | hRk
      · exact Or.inl ⟨j, Nat.le_succ_of_le hjk, hjL, hjR⟩
      · have hLk1 : L (k + 1) ≤ y := by
          rw [hgap k]
          omega
        rcases le_or_gt x (R (k + 1)) with hx | hx
        · exact Or.inl ⟨k + 1, le_rfl, hLk1, hx⟩
        · exact Or.inr hx
  rcases hrec ((p - 1) / 2) with ⟨d, hd, h1, h2⟩ | hlt
  · exact ⟨d, hd, h1, h2⟩
  · exfalso; omega

/-- Any balanced pair of intersecting `p`- and `q`-blocks with small-digit prefixes contains
a common integer `n` with small digits in both bases. -/
private lemma exists_mem_inter_smallDigits {p q : ℕ}
    (hp_odd : Odd p) (hp3 : 3 ≤ p) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    ∀ s a b u v, a + b = s →
      SmallDigits p u → SmallDigits q v → Balanced p q a b →
      u * p ^ a ≤ v * q ^ b + halfPow q b →
      v * q ^ b ≤ u * p ^ a + halfPow p a →
      ∃ n, SmallDigits p n ∧ SmallDigits q n ∧
        u * p ^ a ≤ n ∧ n ≤ u * p ^ a + halfPow p a ∧
        v * q ^ b ≤ n ∧ n ≤ v * q ^ b + halfPow q b := by
  intro s
  induction s with
  | zero =>
    intro a b u v hab hu hv _ h1 h2
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp only [pow_zero, mul_one, halfPow_zero, add_zero] at h1 h2 ⊢
    have huv : u = v := le_antisymm h1 h2
    exact ⟨u, hu, huv ▸ hv, le_rfl, le_rfl, huv ▸ le_rfl, huv ▸ le_rfl⟩
  | succ s ih =>
    intro a b u v hab hu hv hbal h1 h2
    -- Helper to refine the `p`-block when `a = a' + 1` and `Balanced p q a' b`.
    have refine_p : ∀ a', a = a' + 1 → Balanced p q a' b →
        ∃ n, SmallDigits p n ∧ SmallDigits q n ∧
          u * p ^ a ≤ n ∧ n ≤ u * p ^ a + halfPow p a ∧
          v * q ^ b ≤ n ∧ n ≤ v * q ^ b + halfPow q b := by
      intro a' ha hbal'
      subst ha
      have hwidth : v * q ^ b + halfPow p a' ≤ v * q ^ b + halfPow q b := by
        have := hbal.1 (Nat.succ_pos a')
        simp only [Nat.add_sub_cancel] at this
        omega
      obtain ⟨d, hd, h1', h2'⟩ := exists_subblock_inter hp_odd h1 h2 hwidth
      have hd_lt : 2 * d < p := by obtain ⟨t, rfl⟩ := hp_odd; omega
      have hu' : SmallDigits p (u * p + d) := smallDigits_mul_add (by omega) hu hd_lt
      obtain ⟨n, hnp, hnq, hn1, hn2, hn3, hn4⟩ :=
        ih a' b (u * p + d) v (by omega) hu' hv hbal' h1' h2'
      have hsubL : u * p ^ (a' + 1) ≤ (u * p + d) * p ^ a' := by
        rw [add_mul, mul_assoc, ← pow_succ']
        exact Nat.le_add_right _ _
      have hsubR : (u * p + d) * p ^ a' + halfPow p a' ≤ u * p ^ (a' + 1) + halfPow p (a' + 1) := by
        rw [add_mul, mul_assoc, ← pow_succ', add_assoc, halfPow_succ hp_odd]
        gcongr
      exact ⟨n, hnp, hnq, le_trans hsubL hn1, le_trans hn2 hsubR, hn3, hn4⟩
    -- Symmetric helper to refine the `q`-block when `b = b' + 1` and `Balanced p q a b'`.
    have refine_q : ∀ b', b = b' + 1 → Balanced p q a b' →
        ∃ n, SmallDigits p n ∧ SmallDigits q n ∧
          u * p ^ a ≤ n ∧ n ≤ u * p ^ a + halfPow p a ∧
          v * q ^ b ≤ n ∧ n ≤ v * q ^ b + halfPow q b := by
      intro b' hb hbal'
      subst hb
      have hwidth : u * p ^ a + halfPow q b' ≤ u * p ^ a + halfPow p a := by
        have := hbal.2 (Nat.succ_pos b')
        simp only [Nat.add_sub_cancel] at this
        omega
      obtain ⟨e, he, h2', h1'⟩ := exists_subblock_inter hq_odd h2 h1 hwidth
      have he_lt : 2 * e < q := by obtain ⟨t, rfl⟩ := hq_odd; omega
      have hv' : SmallDigits q (v * q + e) := smallDigits_mul_add (by omega) hv he_lt
      obtain ⟨n, hnp, hnq, hn1, hn2, hn3, hn4⟩ :=
        ih a b' u (v * q + e) (by omega) hu hv' hbal' h1' h2'
      have hsubL : v * q ^ (b' + 1) ≤ (v * q + e) * q ^ b' := by
        rw [add_mul, mul_assoc, ← pow_succ']
        exact Nat.le_add_right _ _
      have hsubR : (v * q + e) * q ^ b' + halfPow q b' ≤ v * q ^ (b' + 1) + halfPow q (b' + 1) := by
        rw [add_mul, mul_assoc, ← pow_succ', add_assoc, halfPow_succ hq_odd]
        gcongr
      exact ⟨n, hnp, hnq, hn1, hn2, le_trans hsubL hn3, le_trans hn4 hsubR⟩
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        refine refine_q b' rfl ⟨fun h => absurd h (Nat.not_lt_zero _), fun hb' => ?_⟩
        exact le_trans (halfPow_mono (by omega) (Nat.sub_le b' 1))
          (by simpa using hbal.2 (Nat.succ_pos b'))
    | succ a' =>
      cases b with
      | zero =>
        refine refine_p a' rfl ⟨fun ha' => ?_, fun h => absurd h (Nat.not_lt_zero _)⟩
        exact le_trans (halfPow_mono (by omega) (Nat.sub_le a' 1))
          (by simpa using hbal.1 (Nat.succ_pos a'))
      | succ b' =>
        rcases le_total (halfPow q b') (halfPow p a') with hle | hle
        · refine refine_p a' rfl ⟨fun _ => ?_, fun _ => by simpa using hle⟩
          exact le_trans (halfPow_mono (by omega) (Nat.sub_le a' 1))
            (by simpa using hbal.1 (Nat.succ_pos a'))
        · refine refine_q b' rfl ⟨fun _ => by simpa using hle, fun _ => ?_⟩
          exact le_trans (halfPow_mono (by omega) (Nat.sub_le b' 1))
            (by simpa using hbal.2 (Nat.succ_pos b'))

/-- For odd `p ≥ 5` and odd `q ≥ 3`, there is a number `n > N` with small digits in both
base `p` and base `q`. -/
private lemma exists_gt_smallDigits_of_five_le {p q : ℕ}
    (hp_odd : Odd p) (hp5 : 5 ≤ p) (hq_odd : Odd q) (hq3 : 3 ≤ q) (N : ℕ) :
    ∃ n, SmallDigits p n ∧ SmallDigits q n ∧ N < n := by
  set a : ℕ := N + 1
  have hN_lt_pa : N < p ^ a := by
    have h1 : N < a := Nat.lt_succ_self N
    have h2 : a < p ^ a := Nat.lt_pow_self (by omega)
    omega
  have h_ex : ∃ k, halfPow p a < halfPow q k := by
    refine ⟨p ^ a + 1, ?_⟩
    have h1 := two_mul_halfPow_add_one hp_odd a
    have h2 := two_mul_halfPow_add_one hq_odd (p ^ a + 1)
    have h3 : p ^ a + 1 < q ^ (p ^ a + 1) := Nat.lt_pow_self (by omega)
    omega
  set b' : ℕ := Nat.find h_ex
  have hb'_spec : halfPow p a < halfPow q b' := Nat.find_spec h_ex
  have hb'_pos : 0 < b' := by
    by_contra h0
    have hb0 : b' = 0 := by omega
    rw [hb0, halfPow_zero] at hb'_spec
    omega
  set b : ℕ := b' - 1
  have hb'_eq : b' = b + 1 := by omega
  have hb_le : halfPow q b ≤ halfPow p a := by
    have hmin := Nat.find_min h_ex (by omega : b < b')
    omega
  rw [hb'_eq] at hb'_spec
  rcases le_or_gt (p ^ a) (halfPow q (b + 1)) with hpa | hpa
  · have hbal : Balanced p q a (b + 1) := by
      refine ⟨fun _ => ?_, fun _ => by simpa using hb_le⟩
      exact le_trans (halfPow_mono (by omega) (Nat.sub_le a 1)) (le_of_lt hb'_spec)
    obtain ⟨n, hnp, hnq, hn_lo, _, _, _⟩ :=
      exists_mem_inter_smallDigits hp_odd (by omega) hq_odd hq3
        (a + (b + 1)) a (b + 1) 1 0 rfl
        (smallDigits_one (by omega)) (smallDigits_zero q) hbal
        (by simpa using hpa) (by simp)
    simp only [one_mul] at hn_lo
    exact ⟨n, hnp, hnq, lt_of_lt_of_le hN_lt_pa hn_lo⟩
  · have hpa_lt_qb1 : p ^ a < q ^ (b + 1) := by
      have h1 := two_mul_halfPow_add_one hp_odd a
      have h2 := two_mul_halfPow_add_one hq_odd (b + 1)
      omega
    have hqb1_le : q ^ (b + 1) ≤ halfPow p (a + 1) := by
      have h1 := two_mul_halfPow_add_one hq_odd (b + 1)
      have h2 := two_mul_halfPow_add_one hp_odd (a + 1)
      have hpow : 5 * p ^ a ≤ p ^ (a + 1) := by
        rw [pow_succ' p a]
        exact Nat.mul_le_mul_right (p ^ a) hp5
      omega
    have hbal : Balanced p q (a + 1) (b + 1) := by
      refine ⟨fun _ => by simpa using le_of_lt hb'_spec, fun _ => ?_⟩
      simpa using le_trans hb_le (halfPow_mono (by omega) (Nat.le_succ a))
    obtain ⟨n, hnp, hnq, _, _, hn_lo, _⟩ :=
      exists_mem_inter_smallDigits hp_odd (by omega) hq_odd hq3
        (a + 1 + (b + 1)) (a + 1) (b + 1) 0 1 rfl
        (smallDigits_zero p) (smallDigits_one (by omega)) hbal
        (by simp) (by simpa using hqb1_le)
    simp only [one_mul] at hn_lo
    exact ⟨n, hnp, hnq, lt_of_lt_of_le (lt_trans hN_lt_pa hpa_lt_qb1) hn_lo⟩

/-! ### Main theorem -/

/-- Erdős–Graham–Ruzsa–Straus (1975), Theorem 1: for any two odd primes `p` and `q`, there are
infinitely many natural numbers `n` whose base-`p` digits all satisfy `2 * d < p` and whose
base-`q` digits all satisfy `2 * d < q`. -/
theorem exists_infinitely_many_small_digits {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hq_odd : Odd q) :
    { n : ℕ | (∀ d ∈ Nat.digits p n, 2 * d < p) ∧ (∀ d ∈ Nat.digits q n, 2 * d < q) }.Infinite := by
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t, rfl⟩ := hp_odd; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; obtain ⟨t, rfl⟩ := hq_odd; omega
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_cases hpq : p = q
  · subst hpq
    refine ⟨p ^ (N + 1), ⟨forall_digits_pow_two_mul_lt (by omega),
      forall_digits_pow_two_mul_lt (by omega)⟩, ?_⟩
    exact lt_trans (Nat.lt_succ_self N) (Nat.lt_pow_self (by omega))
  · by_cases hp5 : 5 ≤ p
    · obtain ⟨n, hnp, hnq, hn⟩ := exists_gt_smallDigits_of_five_le hp_odd hp5 hq_odd hq3 N
      exact ⟨n, ⟨hnp, hnq⟩, hn⟩
    · have hq5 : 5 ≤ q := by
        obtain ⟨s, rfl⟩ := hp_odd
        obtain ⟨t, rfl⟩ := hq_odd
        omega
      obtain ⟨n, hnq, hnp, hn⟩ := exists_gt_smallDigits_of_five_le hq_odd hq5 hp_odd hp3 N
      exact ⟨n, ⟨hnp, hnq⟩, hn⟩

end FormalConjecturesProofs.Erdos376
