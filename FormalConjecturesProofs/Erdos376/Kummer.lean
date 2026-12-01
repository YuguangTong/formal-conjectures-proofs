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

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# Kummer's Criterion for Central Binomial Coefficients

This file provides reusable Kummer-criterion lemmas for central binomial coefficients
`n.centralBinom = (2 * n).choose n` and helper lemmas for base-`p` digit expansions
`Nat.digits p n`.

## Main results

* `not_dvd_centralBinom_of_digits_lt`: if every base-`p` digit `d` of `n` satisfies `2 * d < p`,
  then `p ∤ n.centralBinom`.
* `not_dvd_centralBinom_of_digits_le_half`: equivalent form with `d ≤ (p - 1) / 2`.
* `centralBinom_coprime_prime_of_digits_lt`: `n.centralBinom.Coprime p` under the digit bound.
* `centralBinom_coprime_mul_of_digits_lt`: `n.centralBinom.Coprime (p * q)` from digit bounds in
  bases `p` and `q`.
* Base-`b` digit helpers for powers `b ^ k`, shifts `a * b ^ k`, and block decompositions
  `a * b ^ k + r` with `r < b ^ k`.
-/


@[expose] public section

namespace FormalConjecturesProofs.Erdos376

/-- If every base-`p` digit `d` of `n` satisfies `2 * d < p` for a prime `p`, then `p` does not
divide the central binomial coefficient `n.centralBinom = (2 * n).choose n`. -/
theorem not_dvd_centralBinom_of_digits_lt {p n : ℕ} (hp : p.Prime)
    (hdigits : ∀ d ∈ Nat.digits p n, 2 * d < p) : ¬ (p ∣ n.centralBinom) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Nat.centralBinom_zero, hp.not_dvd_one]
    · have hp1 : 1 < p := hp.one_lt
      have hcons : Nat.digits p n = n % p :: Nat.digits p (n / p) :=
        Nat.digits_eq_cons_digits_div hp1 hn
      have hmod : 2 * (n % p) < p := hdigits (n % p) (by rw [hcons]; simp)
      have hdiv_digits : ∀ d ∈ Nat.digits p (n / p), 2 * d < p := fun d hd =>
        hdigits d (by rw [hcons]; exact List.mem_cons_of_mem _ hd)
      have hih : ¬ (p ∣ (n / p).centralBinom) :=
        ih (n / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1) hdiv_digits
      have h2n_mod : (2 * n) % p = 2 * (n % p) := by
        have hdm := Nat.div_add_mod n p
        have h2 : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by linarith
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
      have h2n_div : (2 * n) / p = 2 * (n / p) := by
        have hdm := Nat.div_add_mod n p
        have h2 : 2 * n = 2 * (n % p) + p * (2 * (n / p)) := by linarith
        rw [h2, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hmod, zero_add]
      have hlucas : n.centralBinom ≡ (n % p).centralBinom * (n / p).centralBinom [MOD p] := by
        simpa only [Nat.centralBinom_eq_two_mul_choose, h2n_mod, h2n_div] using
          (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * n) (k := n))
      have hsmall : ¬ (p ∣ (n % p).centralBinom) := by
        intro hdvd
        have hfac : p ∣ (2 * (n % p)).factorial := by
          have hmul : (n % p).centralBinom * (n % p).factorial * (n % p).factorial =
              (2 * (n % p)).factorial := by
            rw [Nat.centralBinom_eq_two_mul_choose]
            have h := Nat.choose_mul_factorial_mul_factorial (by omega : n % p ≤ 2 * (n % p))
            simpa [Nat.two_mul] using h
          exact dvd_trans hdvd
            ⟨(n % p).factorial * (n % p).factorial, by rw [← mul_assoc, hmul]⟩
        exact absurd ((Nat.Prime.dvd_factorial hp).mp hfac) (not_le.mpr hmod)
      intro hdvd
      have hdvd_prod : p ∣ (n % p).centralBinom * (n / p).centralBinom := by
        rw [Nat.dvd_iff_mod_eq_zero, ← hlucas, ← Nat.dvd_iff_mod_eq_zero]
        exact hdvd
      exact (hp.dvd_mul.mp hdvd_prod).elim hsmall hih

/-- Equivalent form of `not_dvd_centralBinom_of_digits_lt` using `d ≤ (p - 1) / 2`. -/
theorem not_dvd_centralBinom_of_digits_le_half {p n : ℕ} (hp : p.Prime)
    (hdigits : ∀ d ∈ Nat.digits p n, d ≤ (p - 1) / 2) : ¬ (p ∣ n.centralBinom) :=
  not_dvd_centralBinom_of_digits_lt hp fun d hd => by
    have := hdigits d hd
    have := hp.pos
    omega

/-- If every base-`p` digit `d` of `n` satisfies `2 * d < p` for a prime `p`, then
`n.centralBinom` is coprime to `p`. -/
theorem centralBinom_coprime_prime_of_digits_lt {p n : ℕ} (hp : p.Prime)
    (hdigits : ∀ d ∈ Nat.digits p n, 2 * d < p) : n.centralBinom.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (not_dvd_centralBinom_of_digits_lt hp hdigits)).symm

/-- Equivalent form of `centralBinom_coprime_prime_of_digits_lt` using `d ≤ (p - 1) / 2`. -/
theorem centralBinom_coprime_prime_of_digits_le_half {p n : ℕ} (hp : p.Prime)
    (hdigits : ∀ d ∈ Nat.digits p n, d ≤ (p - 1) / 2) : n.centralBinom.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (not_dvd_centralBinom_of_digits_le_half hp hdigits)).symm

/-- If every base-`p` digit of `n` is `< p / 2` and every base-`q` digit of `n` is `< q / 2`
for primes `p` and `q`, then `n.centralBinom` is coprime to `p * q`. -/
theorem centralBinom_coprime_mul_of_digits_lt {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_dig : ∀ d ∈ Nat.digits p n, 2 * d < p)
    (hq_dig : ∀ d ∈ Nat.digits q n, 2 * d < q) : n.centralBinom.Coprime (p * q) :=
  (centralBinom_coprime_prime_of_digits_lt hp hp_dig).mul_right
    (centralBinom_coprime_prime_of_digits_lt hq hq_dig)

/-! ### Base-`b` digit helper lemmas -/

/-- The base-`b` digits of `b ^ k` for `1 < b` are `k` zeros followed by `1`. -/
theorem digits_pow {b k : ℕ} (hb : 1 < b) :
    Nat.digits b (b ^ k) = List.replicate k 0 ++ [1] := by
  simpa [Nat.digits_of_lt b 1 one_ne_zero hb] using
    (Nat.digits_base_pow_mul (b := b) (k := k) (m := 1) hb one_pos)

/-- Every base-`b` digit of `b ^ k` is `0` or `1` (hence `≤ 1`) when `1 < b`. -/
theorem digits_pow_le_one {b k d : ℕ} (hb : 1 < b) (hd : d ∈ Nat.digits b (b ^ k)) :
    d ≤ 1 := by
  rw [digits_pow hb, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
  rcases hd with ⟨_, rfl⟩ | rfl <;> omega

/-- For any odd `p` with `1 < p` (in particular any odd prime), every base-`p` digit `d` of
`p ^ k` satisfies `2 * d < p`. -/
theorem forall_digits_pow_two_mul_lt {p k : ℕ} (hp : 2 < p) :
    ∀ d ∈ Nat.digits p (p ^ k), 2 * d < p := fun d hd => by
  have := digits_pow_le_one (by omega) hd
  omega

/-- For any odd `p` with `1 < p`, every base-`p` digit `d` of `p ^ k` satisfies `2 * d < p`. -/
theorem forall_digits_pow_two_mul_lt_of_odd {p k : ℕ} (hp1 : 1 < p) (hodd : Odd p) :
    ∀ d ∈ Nat.digits p (p ^ k), 2 * d < p := by
  obtain ⟨m, rfl⟩ := hodd
  exact forall_digits_pow_two_mul_lt (by omega)

/-- Exact base-`b` digit expansion of `a * b ^ k + r` when `1 < b`, `0 < a`, and `r < b ^ k`. -/
theorem digits_mul_pow_add {b a r k : ℕ} (hb : 1 < b) (ha : 0 < a) (hr : r < b ^ k) :
    Nat.digits b (a * b ^ k + r) =
      Nat.digits b r ++ List.replicate (k - (Nat.digits b r).length) 0 ++ Nat.digits b a := by
  have hlen : (Nat.digits b r).length ≤ k := (Nat.digits_length_le_iff hb r).mpr hr
  have h := Nat.digits_append_zeroes_append_digits hb ha (k := k - (Nat.digits b r).length) (n := r)
  rw [Nat.add_sub_of_le hlen, mul_comm (b ^ k) a, add_comm] at h
  exact h.symm

/-- Every base-`b` digit of `a * b ^ k + r` (with `r < b ^ k`) is either `0`, a digit of `a`, or
a digit of `r`. -/
theorem mem_digits_mul_pow_add {b a r k d : ℕ} (hb : 1 < b) (hr : r < b ^ k)
    (hd : d ∈ Nat.digits b (a * b ^ k + r)) :
    d = 0 ∨ d ∈ Nat.digits b a ∨ d ∈ Nat.digits b r := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [zero_mul, zero_add] at hd
    exact Or.inr (Or.inr hd)
  · rw [digits_mul_pow_add hb ha hr, List.mem_append, List.mem_append, List.mem_replicate] at hd
    rcases hd with (hr' | ⟨_, rfl⟩) | ha'
    · exact Or.inr (Or.inr hr')
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ha')

/-- Predicate transfer for base-`b` digits of `a * b ^ k + r` when `r < b ^ k`. -/
theorem forall_digits_mul_pow_add {b a r k : ℕ} {P : ℕ → Prop} (hb : 1 < b) (hr : r < b ^ k)
    (h0 : P 0) (ha : ∀ d ∈ Nat.digits b a, P d) (hrP : ∀ d ∈ Nat.digits b r, P d) :
    ∀ d ∈ Nat.digits b (a * b ^ k + r), P d := fun d hd => by
  rcases mem_digits_mul_pow_add hb hr hd with rfl | ha' | hr'
  · exact h0
  · exact ha d ha'
  · exact hrP d hr'

/-- Specialized transfer of `2 * d < p` for `a * p ^ k + r` when `r < p ^ k`. -/
theorem forall_digits_mul_pow_add_two_mul_lt {p a r k : ℕ} (hp : 1 < p) (hr : r < p ^ k)
    (ha : ∀ d ∈ Nat.digits p a, 2 * d < p) (hrP : ∀ d ∈ Nat.digits p r, 2 * d < p) :
    ∀ d ∈ Nat.digits p (a * p ^ k + r), 2 * d < p :=
  forall_digits_mul_pow_add hp hr (by omega) ha hrP

/-- Predicate transfer for base-`b` digits of `a * b ^ k`. -/
theorem forall_digits_mul_pow {b a k : ℕ} {P : ℕ → Prop} (hb : 1 < b) (h0 : P 0)
    (ha : ∀ d ∈ Nat.digits b a, P d) : ∀ d ∈ Nat.digits b (a * b ^ k), P d := by
  simpa using forall_digits_mul_pow_add (r := 0) hb (pow_pos (by omega) k) h0 ha (by simp)

/-- Every base-`b` digit of `n` has the form `n / b ^ i % b` for some `i`. -/
theorem exists_div_pow_mod_of_mem_digits {b n d : ℕ} (hb : 1 < b) (hd : d ∈ Nat.digits b n) :
    ∃ i, d = n / b ^ i % b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp at hd
    · rw [Nat.digits_eq_cons_digits_div hb hn, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact ⟨0, by simp⟩
      · obtain ⟨i, rfl⟩ := ih (n / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hb) hd'
        exact ⟨i + 1, by rw [Nat.div_div_eq_div_mul, ← pow_succ']⟩

/-- If `P (n / b ^ i % b)` holds for every `i`, then `P d` holds for every `d ∈ Nat.digits b n`. -/
theorem forall_digits_of_forall_div_pow_mod {b n : ℕ} {P : ℕ → Prop} (hb : 1 < b)
    (h : ∀ i, P (n / b ^ i % b)) : ∀ d ∈ Nat.digits b n, P d := fun d hd => by
  obtain ⟨i, rfl⟩ := exists_div_pow_mod_of_mem_digits hb hd
  exact h i

end FormalConjecturesProofs.Erdos376
