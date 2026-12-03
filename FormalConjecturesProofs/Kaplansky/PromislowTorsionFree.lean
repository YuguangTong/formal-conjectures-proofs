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

public import FormalConjectures.Wikipedia.Kaplansky

/-!
# Torsion-Freeness of the Promislow Group

This file proves `_root_.Kaplansky.promislow_group_is_torsionfree` from `formal_conjectures`:
the Promislow group `P = ⟨a, b | b⁻¹ a² b a² = 1, a⁻¹ b² a b² = 1⟩` is torsion-free
(`Monoid.IsTorsionFree PromislowGroup`).

## Proof summary

1. **Normal form**: let `x = a²`, `y = b²`, `z = abab`. From the two defining relations,
   `x, y, z` pairwise commute and conjugation by `a` or `b` negates two of `(i, j, k)` while
   preserving the third, so every element of `PromislowGroup` has the form
   `x ^ i * y ^ j * z ^ k * r` with `r ∈ {1, a, b, a * b}`.
2. **Faithful action on `ℤ × ℤ × ℤ`**: `a ↦ (u + 1, -v, -w)` and
   `b ↦ (-u, v + 1, 1 - w)` satisfy the defining relations and map `x ^ p * y ^ q * z ^ s`
   to translation by `(2p, 2q, -2s)`, proving `x ^ p * y ^ q * z ^ s = 1 → p = q = s = 0`.
3. **Torsion-freeness**: for `r ∈ {a, b, a * b}`, the square of `x ^ i * y ^ j * z ^ k * r`
   is an odd power of `x`, `y`, or `z`, which cannot have finite order.
-/

@[expose] public section

open Kaplansky

namespace FormalConjecturesProofs.Kaplansky

/-- The Promislow group is torsion-free (`Monoid.IsTorsionFree PromislowGroup`). -/
theorem promislow_group_is_torsionfree :
    Monoid.IsTorsionFree PromislowGroup := by
  let a : PromislowGroup := PresentedGroup.of (0 : Fin 2)
  let b : PromislowGroup := PresentedGroup.of (1 : Fin 2)
  let x : PromislowGroup := a * a
  let y : PromislowGroup := b * b
  let z : PromislowGroup := a * b * a * b
  have hr1 : b⁻¹ * x * b * x = 1 := by
    have h : b⁻¹ * a * a * b * a * a = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by simp))
    simpa only [x, mul_assoc] using h
  have hr2 : a⁻¹ * y * a * y = 1 := by
    have h : a⁻¹ * b * b * a * b * b = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (by simp))
    simpa only [y, mul_assoc] using h
  have hbx : b * x = x⁻¹ * b := by
    calc b * x = x⁻¹ * b * (b⁻¹ * x * b * x) := by group
      _ = x⁻¹ * b := by rw [hr1, mul_one]
  have hay : a * y = y⁻¹ * a := by
    calc a * y = y⁻¹ * a * (a⁻¹ * y * a * y) := by group
      _ = y⁻¹ * a := by rw [hr2, mul_one]
  have hconj_inv : ∀ u v : PromislowGroup, u * v = v⁻¹ * u →
      ∀ m : ℤ, u * v ^ m = v ^ (-m) * u := by
    intro u v huv m
    have h : u * v * u⁻¹ = v⁻¹ := by rw [huv]; group
    calc u * v ^ m = (u * v * u⁻¹) ^ m * u := by rw [conj_zpow]; group
      _ = (v⁻¹) ^ m * u := by rw [h]
      _ = v ^ (-m) * u := by rw [inv_zpow, zpow_neg]
  have hcomm_sq : ∀ u v : PromislowGroup, u * v = v⁻¹ * u → Commute (u * u) v := by
    intro u v huv
    have huv' : u * v⁻¹ = v * u := by simpa using hconj_inv u v huv (-1)
    show u * u * v = v * (u * u)
    calc u * u * v = u * (u * v) := by group
      _ = (u * v⁻¹) * u := by rw [huv]; group
      _ = v * (u * u) := by rw [huv']; group
  have hxy : Commute x y := hcomm_sq a y hay
  have hax : Commute a x := by show a * x = x * a; simp only [x, mul_assoc]
  have hby : Commute b y := by show b * y = y * b; simp only [y, mul_assoc]
  have hba : b * a = x⁻¹ * y * z⁻¹ * (a * b) := by
    have hbx_inv : b * x⁻¹ = x * b := by simpa using hconj_inv b x hbx (-1)
    have hbax : x⁻¹ * (b * x⁻¹) = b := by rw [hbx_inv]; group
    symm
    calc x⁻¹ * y * z⁻¹ * (a * b) = x⁻¹ * b * a⁻¹ := by simp only [y, z]; group
      _ = x⁻¹ * (b * x⁻¹) * a := by simp only [x]; group
      _ = b * a := by rw [hbax]
  have haz : a * z = z⁻¹ * a := by
    have h1 : a * z * a⁻¹ * z = 1 := by
      calc a * z * a⁻¹ * z = x * b * (a * y) * a * b := by simp only [x, y, z]; group
        _ = x * (b * y⁻¹) * x * b := by rw [hay]; simp only [x, mul_assoc]
        _ = x * y⁻¹ * (b * x) * b := by rw [hby.inv_right.eq]; group
        _ = x * y⁻¹ * x⁻¹ * y := by rw [hbx]; simp only [y, mul_assoc]
        _ = 1 := by rw [hxy.inv_right.eq]; group
    calc a * z = (a * z * a⁻¹ * z) * z⁻¹ * a := by group
      _ = z⁻¹ * a := by rw [h1]; group
  have hbz : b * z = z⁻¹ * b := by
    have habz : (a * b) * z = z * (a * b) := by simp only [z, mul_assoc]
    have haz_inv : a * z⁻¹ = z * a := by simpa using hconj_inv a z haz (-1)
    apply mul_left_cancel (a := a)
    calc a * (b * z) = (a * b) * z := by group
      _ = z * a * b := by rw [habz]; group
      _ = a * (z⁻¹ * b) := by rw [← haz_inv]; group
  have hxz : Commute x z := hcomm_sq a z haz
  have hyz : Commute y z := hcomm_sq b z hbz
  have hconj_a : ∀ i j k : ℤ,
      a * (x ^ i * y ^ j * z ^ k) = x ^ i * y ^ (-j) * z ^ (-k) * a := fun i j k => by
    calc a * (x ^ i * y ^ j * z ^ k)
        = (a * x ^ i) * y ^ j * z ^ k := by group
      _ = x ^ i * (a * y ^ j) * z ^ k := by rw [(hax.zpow_right i).eq]; group
      _ = x ^ i * y ^ (-j) * (a * z ^ k) := by rw [hconj_inv a y hay j]; group
      _ = x ^ i * y ^ (-j) * z ^ (-k) * a := by rw [hconj_inv a z haz k]; group
  have hconj_b : ∀ i j k : ℤ,
      b * (x ^ i * y ^ j * z ^ k) = x ^ (-i) * y ^ j * z ^ (-k) * b := fun i j k => by
    calc b * (x ^ i * y ^ j * z ^ k)
        = (b * x ^ i) * y ^ j * z ^ k := by group
      _ = x ^ (-i) * (b * y ^ j) * z ^ k := by rw [hconj_inv b x hbx i]; group
      _ = x ^ (-i) * y ^ j * (b * z ^ k) := by rw [(hby.zpow_right j).eq]; group
      _ = x ^ (-i) * y ^ j * z ^ (-k) * b := by rw [hconj_inv b z hbz k]; group
  have hmul_xyz : ∀ i₁ j₁ k₁ i₂ j₂ k₂ : ℤ,
      (x ^ i₁ * y ^ j₁ * z ^ k₁) * (x ^ i₂ * y ^ j₂ * z ^ k₂) =
        x ^ (i₁ + i₂) * y ^ (j₁ + j₂) * z ^ (k₁ + k₂) := by
    intro i₁ j₁ k₁ i₂ j₂ k₂
    have h1 := ((hxy.zpow_left i₂).zpow_right j₁).symm.eq
    have h2 := ((hxz.zpow_left i₂).zpow_right k₁).symm.eq
    have h3 := ((hyz.zpow_left j₂).zpow_right k₁).symm.eq
    calc (x ^ i₁ * y ^ j₁ * z ^ k₁) * (x ^ i₂ * y ^ j₂ * z ^ k₂)
        = x ^ i₁ * y ^ j₁ * (z ^ k₁ * x ^ i₂) * y ^ j₂ * z ^ k₂ := by group
      _ = x ^ i₁ * (y ^ j₁ * x ^ i₂) * (z ^ k₁ * y ^ j₂) * z ^ k₂ := by rw [h2]; group
      _ = (x ^ i₁ * x ^ i₂) * (y ^ j₁ * y ^ j₂) * (z ^ k₁ * z ^ k₂) := by
          rw [h1, h3]; group
      _ = x ^ (i₁ + i₂) * y ^ (j₁ + j₂) * z ^ (k₁ + k₂) := by simp [zpow_add]
  let P (g : PromislowGroup) : Prop :=
    ∃ (i j k : ℤ) (r : PromislowGroup),
      (r = 1 ∨ r = a ∨ r = b ∨ r = a * b) ∧ g = x ^ i * y ^ j * z ^ k * r
  have hP_xyz : ∀ (i₀ j₀ k₀ : ℤ) {g}, P g → P (x ^ i₀ * y ^ j₀ * z ^ k₀ * g) := by
    rintro i₀ j₀ k₀ g ⟨i, j, k, r, hr, rfl⟩
    exact ⟨i₀ + i, j₀ + j, k₀ + k, r, hr, by rw [← mul_assoc, hmul_xyz]⟩
  have hP_a : ∀ g, P g → P (a * g) := by
    rintro g ⟨i, j, k, r, hr, rfl⟩
    rw [← mul_assoc, hconj_a, mul_assoc]
    apply hP_xyz
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, a, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨1, 0, 0, 1, Or.inl rfl, by simp [x]⟩
    · exact ⟨0, 0, 0, a * b, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
    · exact ⟨1, 0, 0, b, Or.inr (Or.inr (Or.inl rfl)), by simp [x, mul_assoc]⟩
  have hP_b : ∀ g, P g → P (b * g) := by
    rintro g ⟨i, j, k, r, hr, rfl⟩
    rw [← mul_assoc, hconj_b, mul_assoc]
    apply hP_xyz
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, b, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · exact ⟨-1, 1, -1, a * b, Or.inr (Or.inr (Or.inr rfl)), by simpa using hba⟩
    · exact ⟨0, 1, 0, 1, Or.inl rfl, by simp [y]⟩
    · refine ⟨-1, 0, -1, a, Or.inr (Or.inl rfl), ?_⟩
      calc b * (a * b) = (b * a) * b := by group
        _ = x⁻¹ * y * z⁻¹ * (a * y) := by rw [hba]; simp only [y, mul_assoc]
        _ = x⁻¹ * y * (z⁻¹ * y⁻¹) * a := by rw [hay]; group
        _ = x⁻¹ * y * (y⁻¹ * z⁻¹) * a := by congr 2; exact hyz.inv_left.inv_right.symm.eq
        _ = x ^ (-1 : ℤ) * y ^ (0 : ℤ) * z ^ (-1 : ℤ) * a := by group
  have hP_all : ∀ g : PromislowGroup, P g := by
    let q : FreeGroup (Fin 2) →* PromislowGroup := QuotientGroup.mk' _
    have hmul : ∀ (w : FreeGroup (Fin 2)) (g : PromislowGroup), P g → P (q w * g) := by
      intro w
      induction w using FreeGroup.induction_on with
      | C1 => intro g hg; simpa using hg
      | of i => intro g hg; fin_cases i; exact hP_a g hg; exact hP_b g hg
      | inv_of i =>
        intro g hg
        fin_cases i
        · change P (a⁻¹ * g)
          rw [show a⁻¹ * g = x ^ (-1 : ℤ) * y ^ (0 : ℤ) * z ^ (0 : ℤ) * (a * g) by
            simp only [x]; group]
          exact hP_xyz _ _ _ (hP_a g hg)
        · change P (b⁻¹ * g)
          rw [show b⁻¹ * g = x ^ (0 : ℤ) * y ^ (-1 : ℤ) * z ^ (0 : ℤ) * (b * g) by
            simp only [y]; group]
          exact hP_xyz _ _ _ (hP_b g hg)
      | mul w₁ w₂ ih₁ ih₂ => intro g hg; rw [map_mul, mul_assoc]; exact ih₁ _ (ih₂ g hg)
    intro g
    refine QuotientGroup.induction_on g fun w => ?_
    exact (by simpa [mul_one] using hmul w 1 ⟨0, 0, 0, 1, Or.inl rfl, by simp⟩ : P (q w))
  let α : Equiv.Perm (ℤ × ℤ × ℤ) :=
    { toFun := fun p => (p.1 + 1, -p.2.1, -p.2.2)
      invFun := fun p => (p.1 - 1, -p.2.1, -p.2.2)
      left_inv := fun ⟨u, v, w⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨u, v, w⟩ => by ext <;> dsimp <;> omega }
  let β : Equiv.Perm (ℤ × ℤ × ℤ) :=
    { toFun := fun p => (-p.1, p.2.1 + 1, 1 - p.2.2)
      invFun := fun p => (-p.1, p.2.1 - 1, 1 - p.2.2)
      left_inv := fun ⟨u, v, w⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨u, v, w⟩ => by ext <;> dsimp <;> omega }
  let φ : PromislowGroup →* Equiv.Perm (ℤ × ℤ × ℤ) :=
    PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then α else β) (by
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl <;>
        (ext ⟨u, v, w⟩ <;> simp [α, β, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]))
  let shift : Multiplicative (ℤ × ℤ × ℤ) →* Equiv.Perm (ℤ × ℤ × ℤ) :=
    { toFun := fun d =>
        let v := Multiplicative.toAdd d
        { toFun := fun p => (p.1 + v.1, p.2.1 + v.2.1, p.2.2 + v.2.2)
          invFun := fun p => (p.1 - v.1, p.2.1 - v.2.1, p.2.2 - v.2.2)
          left_inv := fun ⟨_, _, _⟩ => by ext <;> dsimp <;> omega
          right_inv := fun ⟨_, _, _⟩ => by ext <;> dsimp <;> omega }
      map_one' := by ext ⟨_, _, _⟩ <;> simp
      map_mul' := fun _ _ => by ext ⟨_, _, _⟩ <;> simp <;> ring }
  have hφx : φ x = shift (.ofAdd (2, 0, 0)) := by
    ext ⟨_, _, _⟩ <;>
      (simp [x, φ, a, PresentedGroup.toGroup.of, α, shift, Equiv.Perm.mul_apply]; try omega)
  have hφy : φ y = shift (.ofAdd (0, 2, 0)) := by
    ext ⟨_, _, _⟩ <;>
      (simp [y, φ, b, PresentedGroup.toGroup.of, β, shift, Equiv.Perm.mul_apply]; try omega)
  have hφz : φ z = shift (.ofAdd (0, 0, -2)) := by
    ext ⟨_, _, _⟩ <;>
      (simp [z, φ, a, b, PresentedGroup.toGroup.of, α, β, shift, Equiv.Perm.mul_apply]
       try omega)
  have hxyz_eq_one : ∀ p q s : ℤ, x ^ p * y ^ q * z ^ s = 1 → p = 0 ∧ q = 0 ∧ s = 0 := by
    intro p q s h
    have hφ : φ (x ^ p * y ^ q * z ^ s) = shift (.ofAdd (2 * p, 2 * q, -2 * s)) := by
      rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, hφx, hφy, hφz,
        ← shift.map_zpow, ← shift.map_zpow, ← shift.map_zpow,
        ← shift.map_mul, ← shift.map_mul,
        ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, ← ofAdd_add]
      congr 2; ext <;> simp <;> ring
    have h0 := congrArg (fun f : Equiv.Perm (ℤ × ℤ × ℤ) => f (0, 0, 0))
      (hφ.symm.trans (by rw [h, map_one]))
    simp only [shift, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd,
      Equiv.Perm.one_apply, zero_add, Prod.mk.injEq] at h0
    omega
  intro g hne hfin
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨i, j, k, r, hr, rfl⟩ := hP_all g
  have hn_ne : (n : ℤ) ≠ 0 := by omega
  rcases hr with rfl | rfl | rfl | rfl
  · have hpow : (x ^ i * y ^ j * z ^ k * 1) ^ n =
        x ^ (i * n) * y ^ (j * n) * z ^ (k * n) := by
      rw [mul_one, ((hxz.zpow_left i).mul_left (hyz.zpow_left j) |>.zpow_right k).mul_pow,
        ((hxy.zpow_left i).zpow_right j).mul_pow]
      simp [← zpow_natCast, ← zpow_mul]
    obtain ⟨hi, hj, hk⟩ := hxyz_eq_one _ _ _ (hpow.symm.trans hgn)
    have : i = 0 ∧ j = 0 ∧ k = 0 :=
      ⟨(mul_eq_zero.mp hi).resolve_right hn_ne, (mul_eq_zero.mp hj).resolve_right hn_ne,
       (mul_eq_zero.mp hk).resolve_right hn_ne⟩
    rcases this with ⟨rfl, rfl, rfl⟩
    exact hne (by simp)
  · have hsq : (x ^ i * y ^ j * z ^ k * a) ^ 2 = x ^ (2 * i + 1) := by
      calc (x ^ i * y ^ j * z ^ k * a) ^ 2
          = (x ^ i * y ^ j * z ^ k) * (a * (x ^ i * y ^ j * z ^ k)) * a := by
            simp only [sq, mul_assoc]
        _ = (x ^ i * y ^ j * z ^ k) * (x ^ i * y ^ (-j) * z ^ (-k)) * (a * a) := by
            rw [hconj_a]; group
        _ = x ^ (i + i) * x ^ (1 : ℤ) := by rw [hmul_xyz]; simp [x]
        _ = x ^ (2 * i + 1) := by rw [← zpow_add]; ring_nf
    have hpow : x ^ ((2 * i + 1) * n) * y ^ (0 : ℤ) * z ^ (0 : ℤ) = 1 := by
      simp only [zpow_zero, mul_one, zpow_mul, zpow_natCast, ← hsq, ← pow_mul]
      rw [mul_comm 2 n, pow_mul, hgn, one_pow]
    have hi := (hxyz_eq_one _ _ _ hpow).1
    rcases mul_eq_zero.mp hi with h | h <;> omega
  · have hsq : (x ^ i * y ^ j * z ^ k * b) ^ 2 = y ^ (2 * j + 1) := by
      calc (x ^ i * y ^ j * z ^ k * b) ^ 2
          = (x ^ i * y ^ j * z ^ k) * (b * (x ^ i * y ^ j * z ^ k)) * b := by
            simp only [sq, mul_assoc]
        _ = (x ^ i * y ^ j * z ^ k) * (x ^ (-i) * y ^ j * z ^ (-k)) * (b * b) := by
            rw [hconj_b]; group
        _ = y ^ (j + j) * y ^ (1 : ℤ) := by rw [hmul_xyz]; simp [y]
        _ = y ^ (2 * j + 1) := by rw [← zpow_add]; ring_nf
    have hpow : x ^ (0 : ℤ) * y ^ ((2 * j + 1) * n) * z ^ (0 : ℤ) = 1 := by
      simp only [zpow_zero, one_mul, mul_one, zpow_mul, zpow_natCast, ← hsq, ← pow_mul]
      rw [mul_comm 2 n, pow_mul, hgn, one_pow]
    have hj := (hxyz_eq_one _ _ _ hpow).2.1
    rcases mul_eq_zero.mp hj with h | h <;> omega
  · have hsq : (x ^ i * y ^ j * z ^ k * (a * b)) ^ 2 = z ^ (2 * k + 1) := by
      calc (x ^ i * y ^ j * z ^ k * (a * b)) ^ 2
          = (x ^ i * y ^ j * z ^ k) * (a * (b * (x ^ i * y ^ j * z ^ k))) * (a * b) := by
            simp only [sq, mul_assoc]
        _ = (x ^ i * y ^ j * z ^ k) * (x ^ (-i) * y ^ (-j) * z ^ k) * (a * b * a * b) := by
            rw [hconj_b, ← mul_assoc a, hconj_a]; simp only [neg_neg]; group
        _ = z ^ (k + k) * z ^ (1 : ℤ) := by rw [hmul_xyz]; simp [z]
        _ = z ^ (2 * k + 1) := by rw [← zpow_add]; ring_nf
    have hpow : x ^ (0 : ℤ) * y ^ (0 : ℤ) * z ^ ((2 * k + 1) * n) = 1 := by
      simp only [zpow_zero, one_mul, zpow_mul, zpow_natCast, ← hsq, ← pow_mul]
      rw [mul_comm 2 n, pow_mul, hgn, one_pow]
    have hk := (hxyz_eq_one _ _ _ hpow).2.2
    rcases mul_eq_zero.mp hk with h | h <;> omega

/-- Exact statement-equivalence check against upstream
`_root_.Kaplansky.promislow_group_is_torsionfree`. -/
example :
    @promislow_group_is_torsionfree = @_root_.Kaplansky.promislow_group_is_torsionfree := rfl

end FormalConjecturesProofs.Kaplansky
