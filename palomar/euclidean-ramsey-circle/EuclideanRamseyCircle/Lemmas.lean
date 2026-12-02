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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Helper Lemmas for Euclidean Ramsey Configurations on a Circle

This file implements Stages 1–3 of the proof of `at_most_five_circle_points_ramsey`:
1. Extending `s ≤ 5` distinct points on a circle to 5 distinct points on the same circle
   (`extend_circle_points_to_five`).
2. Quadratic interpolation and the rational tensor certificate over `ℝ ⊗[ℚ] ℝ`.
3. Finite lattice identity (Lemma 3.1) via flatness of `MvPowerSeries (Fin k) ℚ` over
   `AddMonoidAlgebra ℚ (Fin k → ℤ)`.
4. Smoothing function (Lemma 4.2) via simultaneous diagonalization and 1D Gaussian heat equation.
5. Discretization and two-scale coordinate-permutation configurations
   (`exists_two_scale_perm_configs`).
-/

@[expose] public section

namespace EuclideanRamseyCircle

open scoped Matrix TensorProduct BigOperators

/-! ### Stage 1: Circle extension -/

private lemma dist_zero_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    dist x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [dist_zero_right, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma circle_infinite {r : ℝ} (hr : 0 < r) :
    {x : EuclideanSpace ℝ (Fin 2) | dist x 0 = r}.Infinite := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun n =>
    WithLp.toLp 2 ![r * Real.cos (1 / (n + 2 : ℝ)), r * Real.sin (1 / (n + 2 : ℝ))]
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m n hmn
    have h0 : f m 0 = f n 0 := congrArg (fun v => v 0) hmn
    simp only [f, Matrix.cons_val_zero] at h0
    have hcos : Real.cos (1 / (m + 2 : ℝ)) = Real.cos (1 / (n + 2 : ℝ)) :=
      mul_left_cancel₀ hr.ne' h0
    have hmem : ∀ k : ℕ, 1 / (k + 2 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      intro k
      refine ⟨by positivity, ?_⟩
      have h1 : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith [Real.two_le_pi]
    have hinv : (1 : ℝ) / (m + 2 : ℝ) = 1 / (n + 2 : ℝ) :=
      Real.strictAntiOn_cos.injOn (hmem m) (hmem n) hcos
    have hmn' : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp at hinv
      linarith
    exact_mod_cast add_right_cancel hmn'
  · intro n
    show dist (f n) 0 = r
    have hsq : dist (f n) 0 ^ 2 = r ^ 2 := by
      rw [dist_zero_sq_fin2]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc := Real.cos_sq_add_sin_sq (1 / (n + 2 : ℝ))
      nlinarith
    nlinarith [dist_nonneg (x := f n) (y := 0)]

private lemma extend_circle_points_step {n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin 2)) (ha : Function.Injective a)
    {r : ℝ} (hr : 0 < r) (hdist : ∀ i, dist (a i) 0 = r) :
    ∃ a' : Fin (n + 1) → EuclideanSpace ℝ (Fin 2),
      Function.Injective a' ∧
      (∀ i, dist (a' i) 0 = r) ∧
      (∀ i : Fin n, a' i.castSucc = a i) := by
  have hdiff : ({x : EuclideanSpace ℝ (Fin 2) | dist x 0 = r} \ Set.range a).Nonempty :=
    ((circle_infinite hr).sdiff (Set.finite_range a)).nonempty
  obtain ⟨x, hx_circ, hx_not⟩ := hdiff
  let a' : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) :=
    Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 2)) a x
  have ha'_cast : ∀ i : Fin n, a' i.castSucc = a i := fun i => by simp [a']
  have ha'_last : a' (Fin.last n) = x := by simp [a']
  refine ⟨a', ?_, ?_, ha'_cast⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
      rw [ha'_last, ha'_cast] at hij
      exact absurd ⟨j', hij.symm⟩ hx_not
    · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
      · rw [ha'_cast, ha'_last] at hij
        exact absurd ⟨i', hij⟩ hx_not
      · rw [ha'_cast, ha'_cast] at hij
        exact congrArg Fin.castSucc (ha hij)
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simpa [ha'_last] using hx_circ
    · simpa [ha'_cast] using hdist i'

/-- Extend `s ≤ 5` distinct points on a circle of radius `r > 0` centered at `0`
to `5` distinct points on the same circle. -/
theorem extend_circle_points_to_five {s : ℕ} (_hs2 : 2 ≤ s) (hs5 : s ≤ 5)
    (a : Fin s → EuclideanSpace ℝ (Fin 2)) (ha : Function.Injective a)
    {r : ℝ} (hr : 0 < r) (hdist : ∀ i, dist (a i) 0 = r) :
    ∃ a₅ : Fin 5 → EuclideanSpace ℝ (Fin 2),
      Function.Injective a₅ ∧
      (∀ i, dist (a₅ i) 0 = r) ∧
      (∀ i : Fin s, a₅ (Fin.castLE hs5 i) = a i) := by
  have hgen : ∀ k : ℕ, ∀ s : ℕ, (hsk : s + k = 5) →
      ∀ (a : Fin s → EuclideanSpace ℝ (Fin 2)), Function.Injective a →
      (∀ i, dist (a i) 0 = r) →
      ∃ a₅ : Fin 5 → EuclideanSpace ℝ (Fin 2),
        Function.Injective a₅ ∧
        (∀ i, dist (a₅ i) 0 = r) ∧
        (∀ i : Fin s, a₅ (Fin.castLE (by omega) i) = a i) := by
    intro k
    induction k with
    | zero =>
      intro s hsk a ha hdist
      simp only [add_zero] at hsk
      subst hsk
      exact ⟨a, ha, hdist, fun i => rfl⟩
    | succ k ih =>
      intro s hsk a ha hdist
      obtain ⟨a', ha', hdist', hcast⟩ := extend_circle_points_step a ha hr hdist
      obtain ⟨a₅, ha₅, hdist₅, hcast₅⟩ := ih (s + 1) (by omega) a' ha' hdist'
      refine ⟨a₅, ha₅, hdist₅, fun i => ?_⟩
      have h1 := hcast₅ i.castSucc
      simpa [hcast i] using h1
  exact hgen (5 - s) s (by omega) a ha hdist

/-! ### Stage 2: Quadratic interpolation and rational tensor certificate -/

private def lineDet (p q x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (q 0 - p 0) * (x 1 - p 1) - (q 1 - p 1) * (x 0 - p 0)

private lemma lineDet_self_left (p q : EuclideanSpace ℝ (Fin 2)) : lineDet p q p = 0 := by
  simp [lineDet]

private lemma lineDet_self_right (p q : EuclideanSpace ℝ (Fin 2)) : lineDet p q q = 0 := by
  simp [lineDet]; ring

private lemma lineDet_ne_zero_of_circle {r : ℝ} {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : dist p 0 = r) (hq : dist q 0 = r) (hx : dist x 0 = r)
    (hpq : p ≠ q) (hxp : x ≠ p) (hxq : x ≠ q) : lineDet p q x ≠ 0 := by
  intro hdet
  have hp2 : p 0 ^ 2 + p 1 ^ 2 = r ^ 2 := by rw [← dist_zero_sq_fin2, hp]
  have hq2 : q 0 ^ 2 + q 1 ^ 2 = r ^ 2 := by rw [← dist_zero_sq_fin2, hq]
  have hx2 : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := by rw [← dist_zero_sq_fin2, hx]
  set dx := q 0 - p 0
  set dy := q 1 - p 1
  have hd_pos : 0 < dx ^ 2 + dy ^ 2 := by
    by_contra hle
    have hdx : dx = 0 := by nlinarith
    have hdy : dy = 0 := by nlinarith
    apply hpq
    ext i
    fin_cases i
    · change p 0 = q 0; dsimp [dx] at hdx; linarith
    · change p 1 = q 1; dsimp [dy] at hdy; linarith
  set t := ((x 0 - p 0) * dx + (x 1 - p 1) * dy) / (dx ^ 2 + dy ^ 2)
  have hdet' : dx * (x 1 - p 1) = dy * (x 0 - p 0) := by
    dsimp [lineDet, dx, dy] at hdet; linarith
  have hx0 : x 0 - p 0 = t * dx := by
    dsimp [t]
    rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne']
    linear_combination -dy * hdet'
  have hx1 : x 1 - p 1 = t * dy := by
    dsimp [t]
    rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne']
    linear_combination dx * hdet'
  have hq_exp : 2 * (p 0 * dx + p 1 * dy) + (dx ^ 2 + dy ^ 2) = 0 := by
    have : (p 0 + dx) ^ 2 + (p 1 + dy) ^ 2 = r ^ 2 := by
      simpa [dx, dy] using hq2
    nlinarith
  have hx_exp : 2 * t * (p 0 * dx + p 1 * dy) + t ^ 2 * (dx ^ 2 + dy ^ 2) = 0 := by
    have : (p 0 + t * dx) ^ 2 + (p 1 + t * dy) ^ 2 = r ^ 2 := by
      have h0' : p 0 + t * dx = x 0 := by linarith
      have h1' : p 1 + t * dy = x 1 := by linarith
      rw [h0', h1']; exact hx2
    nlinarith
  have htt : t * (t - 1) * (dx ^ 2 + dy ^ 2) = 0 := by
    linear_combination hx_exp - t * hq_exp
  have ht01 : t = 0 ∨ t = 1 := by
    rcases mul_eq_zero.mp htt with h | h
    · rcases mul_eq_zero.mp h with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · linarith
  rcases ht01 with ht0 | ht1
  · apply hxp; ext i; fin_cases i
    · change x 0 = p 0; simp [ht0] at hx0; linarith
    · change x 1 = p 1; simp [ht0] at hx1; linarith
  · apply hxq; ext i; fin_cases i
    · change x 0 = q 0; simp [ht1, dx] at hx0; linarith
    · change x 1 = q 1; simp [ht1, dy] at hx1; linarith

private def pVec (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![1, x 0, x 1]

private def lineCoeffs (p q : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![p 0 * q 1 - p 1 * q 0, -(q 1 - p 1), q 0 - p 0]

private lemma sum_lineCoeffs_pVec (p q x : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : Fin 3, lineCoeffs p q α * pVec x α = lineDet p q x := by
  rw [Fin.sum_univ_three]
  simp [lineCoeffs, pVec, lineDet]
  ring

private def evalMat (a : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 5) (Fin 3 × Fin 3) ℝ :=
  fun i p => pVec (a i) p.1 * pVec (a i) p.2

private lemma evalMat_surjective (a : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (ha : Function.Injective a) {r : ℝ} (hdist : ∀ i, dist (a i) 0 = r) :
    Function.Surjective (evalMat a).mulVec := by
  have hbasis : ∀ i : Fin 5, ∃ v : Fin 3 × Fin 3 → ℝ,
      (evalMat a *ᵥ v) i ≠ 0 ∧ ∀ k : Fin 5, k ≠ i → (evalMat a *ᵥ v) k = 0 := by
    intro i
    let j0 := i.succAbove 0
    let j1 := i.succAbove 1
    let j2 := i.succAbove 2
    let j3 := i.succAbove 3
    let u1 := lineCoeffs (a j0) (a j1)
    let u2 := lineCoeffs (a j2) (a j3)
    refine ⟨fun p => u1 p.1 * u2 p.2, ?_, ?_⟩
    · have heq : (evalMat a *ᵥ fun p => u1 p.1 * u2 p.2) i =
          lineDet (a j0) (a j1) (a i) * lineDet (a j2) (a j3) (a i) := by
        simp only [Matrix.mulVec, dotProduct, evalMat, Fintype.sum_prod_type]
        calc
          ∑ α : Fin 3, ∑ β : Fin 3, pVec (a i) α * pVec (a i) β * (u1 α * u2 β)
              = (∑ α : Fin 3, u1 α * pVec (a i) α) * (∑ β : Fin 3, u2 β *
                pVec (a i) β) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
          _ = lineDet (a j0) (a j1) (a i) * lineDet (a j2) (a j3) (a i) := by
            rw [sum_lineCoeffs_pVec, sum_lineCoeffs_pVec]
      rw [heq]
      refine mul_ne_zero ?_ ?_
      · exact lineDet_ne_zero_of_circle (hdist j0) (hdist j1) (hdist i)
          (fun h => by have := Fin.succAbove_right_injective (ha h); simp at this)
          (fun h => (Fin.succAbove_ne i 0) (ha h).symm)
          (fun h => (Fin.succAbove_ne i 1) (ha h).symm)
      · exact lineDet_ne_zero_of_circle (hdist j2) (hdist j3) (hdist i)
          (fun h => by have := Fin.succAbove_right_injective (ha h); simp at this)
          (fun h => (Fin.succAbove_ne i 2) (ha h).symm)
          (fun h => (Fin.succAbove_ne i 3) (ha h).symm)
    · intro k hki
      have heq : (evalMat a *ᵥ fun p => u1 p.1 * u2 p.2) k =
          lineDet (a j0) (a j1) (a k) * lineDet (a j2) (a j3) (a k) := by
        simp only [Matrix.mulVec, dotProduct, evalMat, Fintype.sum_prod_type]
        calc
          ∑ α : Fin 3, ∑ β : Fin 3, pVec (a k) α * pVec (a k) β * (u1 α * u2 β)
              = (∑ α : Fin 3, u1 α * pVec (a k) α) * (∑ β : Fin 3, u2 β *
                pVec (a k) β) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
          _ = lineDet (a j0) (a j1) (a k) * lineDet (a j2) (a j3) (a k) := by
            rw [sum_lineCoeffs_pVec, sum_lineCoeffs_pVec]
      rw [heq]
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hki
      fin_cases m
      · simp [j0, lineDet_self_left]
      · simp [j1, lineDet_self_right]
      · simp [j2, lineDet_self_left]
      · simp [j3, lineDet_self_right]
  intro y
  choose v hv_ne hv_zero using hbasis
  refine ⟨∑ i : Fin 5, (y i / (evalMat a *ᵥ v i) i) • v i, ?_⟩
  ext k
  rw [Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · exact div_mul_cancel₀ (y k) (hv_ne k)
  · intro i _ hik
    rw [hv_zero i k hik.symm, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma exists_nonsingular_cols (a : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (ha : Function.Injective a) {r : ℝ} (hdist : ∀ i, dist (a i) 0 = r) :
    ∃ σ : Fin 5 → Fin 3 × Fin 3, ((evalMat a).submatrix id σ).det ≠ 0 := by
  have hspan : Submodule.span ℝ (Set.range (fun p : Fin 3 × Fin 3 => fun i => evalMat a i p)) =
    ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨v, rfl⟩ := evalMat_surjective a ha hdist y
    have hmul : evalMat a *ᵥ v = ∑ p : Fin 3 × Fin 3, v p • (fun i => evalMat a i p) := by
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ :=
    exists_linearIndependent ℝ (Set.range (fun p : Fin 3 × Fin 3 => fun i => evalMat a i p))
  rw [hspan] at hs_span
  let b := Module.Basis.mk hs_indep (by rw [Subtype.range_coe_subtype]; exact hs_span.ge)
  have hcard : Nat.card s = 5 := by
    have := Module.finrank_eq_nat_card_basis b
    simpa [Module.finrank_fin_fun] using this.symm
  have hfin : s.Finite := (Set.finite_range _).subset hs_sub
  let : Fintype s := hfin.fintype
  have hcard' : Fintype.card s = 5 := by rwa [Nat.card_eq_fintype_card] at hcard
  let e : Fin 5 ≃ s := (Fintype.equivFinOfCardEq hcard').symm
  choose σ hσ using fun j : Fin 5 => hs_sub (e j).2
  refine ⟨σ, ?_⟩
  have hli : LinearIndependent ℝ (fun j : Fin 5 => fun i => (evalMat a).submatrix id σ i j) := by
    have h1 : (fun j : Fin 5 => fun i => (evalMat a).submatrix id σ i j) =
        (fun x : s => (x : Fin 5 → ℝ)) ∘ e := by
      ext j i
      exact congrFun (hσ j) i
    rw [h1]
    exact hs_indep.comp e e.injective
  have hli_rows : LinearIndependent ℝ ((evalMat a).submatrix id σ)ᵀ := hli
  rw [← Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli_rows) |>.ne_zero

private lemma exists_tensor_P (a : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (ha : Function.Injective a) {r : ℝ} (hdist : ∀ i, dist (a i) 0 = r) :
    ∃ P : Fin 3 × Fin 3 → ℝ ⊗[ℚ] ℝ,
      (∀ α β, Algebra.TensorProduct.comm ℚ ℝ ℝ (P (β, α)) = P (α, β)) ∧
      (∀ α β, Algebra.TensorProduct.lmul' ℚ (P (α, β)) =
        (Matrix.diagonal ![-r ^ 2, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) α β) ∧
      (∀ i : Fin 5,
        ∑ p : Fin 3 × Fin 3, (pVec (a i) p.1 ⊗ₜ[ℚ] pVec (a i) p.2) * P p = 0) := by
  let B := ℝ ⊗[ℚ] ℝ
  let mulB : B →ₐ[ℚ] ℝ := Algebra.TensorProduct.lmul' ℚ
  let h : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-r ^ 2, 1, 1]
  have hh_symm : ∀ α β, h β α = h α β := by
    intro α β; fin_cases α <;> fin_cases β <;> simp [h]
  let M_B : Matrix (Fin 5) (Fin 3 × Fin 3) B :=
    fun i p => pVec (a i) p.1 ⊗ₜ[ℚ] pVec (a i) p.2
  have hmul_M : ∀ i p, mulB (M_B i p) = evalMat a i p := fun _ _ =>
    Algebra.TensorProduct.lmul'_apply_tmul _ _
  obtain ⟨σ, hδ⟩ := exists_nonsingular_cols a ha hdist
  set δ := ((evalMat a).submatrix id σ).det
  let S_B : Matrix (Fin 5) (Fin 5) B := M_B.submatrix id σ
  have hmul_det : mulB S_B.det = δ := by
    change mulB.toRingHom S_B.det = δ
    rw [RingHom.map_det]
    congr 1
  let b : Fin 3 × Fin 3 → B := fun p => h p.1 p.2 ⊗ₜ[ℚ] 1
  have hmul_b : ∀ p, mulB (b p) = h p.1 p.2 := fun p =>
    (Algebra.TensorProduct.lmul'_apply_tmul (h p.1 p.2) 1).trans (mul_one _)
  have hmul_Mb : ∀ i, mulB ((M_B *ᵥ b) i) = 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hmul_M, hmul_b,
      Fintype.sum_prod_type, evalMat]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, h, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, pVec, mul_ite, mul_zero,
      Fin.reduceEq, ↓reduceIte, add_zero, zero_add, one_mul, mul_one]
    have hi := dist_zero_sq_fin2 (a i)
    rw [hdist i] at hi
    linarith
  let w : Fin 5 → B := S_B.adjugate *ᵥ (M_B *ᵥ b)
  let z : Fin 3 × Fin 3 → B := fun p =>
    S_B.det * b p -
      ∑ j : Fin 5, (Pi.single (σ j) (w j) : Fin 3 × Fin 3 → B) p
  have hMz : M_B *ᵥ z = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    simp only [z, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
    have h1 : ∑ p : Fin 3 × Fin 3, M_B i p * (S_B.det * b p) = S_B.det * (M_B *ᵥ b) i := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have h2 : ∑ p : Fin 3 × Fin 3,
          M_B i p * (∑ j : Fin 5, (Pi.single (σ j) (w j) : Fin 3 × Fin 3 → B) p) =
        S_B.det * (M_B *ᵥ b) i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h3 : ∀ j : Fin 5,
          ∑ p : Fin 3 × Fin 3,
            M_B i p * (Pi.single (σ j) (w j) : Fin 3 × Fin 3 → B) p =
          S_B i j * w j := by
        intro j
        rw [Finset.sum_eq_single (σ j)]
        · simp [S_B]
        · intro p _ hp; simp [Pi.single_eq_of_ne hp]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [h3]
      have h4 : (S_B *ᵥ w) i = S_B.det * (M_B *ᵥ b) i := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      exact h4
    rw [h1, h2, sub_self]
  have hmul_z : ∀ p, mulB (z p) = δ * h p.1 p.2 := by
    intro p
    simp only [z, map_sub, map_mul, hmul_det, hmul_b, map_sum]
    have hzero : ∀ j : Fin 5,
        mulB ((Pi.single (σ j) (w j) : Fin 3 × Fin 3 → B) p) = 0 := by
      intro j
      by_cases hp : p = σ j
      · subst hp
        rw [Pi.single_eq_same]
        dsimp only [w]
        rw [Matrix.mulVec, dotProduct, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_mul, hmul_Mb k, mul_zero]
      · simp [Pi.single_eq_of_ne hp]
    simp [hzero]
  let P_raw : Fin 3 × Fin 3 → B := fun p => (δ⁻¹ ⊗ₜ[ℚ] 1) * z p
  let swap : B ≃ₐ[ℚ] B := Algebra.TensorProduct.comm ℚ ℝ ℝ
  let P : Fin 3 × Fin 3 → B := fun p => (1 / 2 : ℚ) • (P_raw p + swap (P_raw (p.2, p.1)))
  have hP_symm : ∀ α β, swap (P (β, α)) = P (α, β) := by
    intro α β
    simp only [P, map_smul, map_add]
    have hinv : swap (swap (P_raw (α, β))) = P_raw (α, β) := by
      change (Algebra.TensorProduct.comm ℚ ℝ ℝ) ((Algebra.TensorProduct.comm ℚ ℝ ℝ) _) =
        _
      exact Algebra.TensorProduct.comm_symm ℚ ℝ ℝ ▸
        (Algebra.TensorProduct.comm ℚ ℝ ℝ).apply_symm_apply _
    rw [hinv, add_comm]
  have hmul_swap : ∀ t : B, mulB (swap t) = mulB t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      change mulB (y ⊗ₜ[ℚ] x) = mulB (x ⊗ₜ[ℚ] y)
      rw [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
    | add x y hx hy => simp [hx, hy]
  have hmul_P : ∀ α β, mulB (P (α, β)) = h α β := by
    intro α β
    simp only [P, map_smul, map_add, hmul_swap, P_raw, map_mul, hmul_z]
    have hmul_inv : mulB (δ⁻¹ ⊗ₜ[ℚ] (1 : ℝ)) = δ⁻¹ :=
      (Algebra.TensorProduct.lmul'_apply_tmul δ⁻¹ 1).trans (mul_one _)
    rw [hmul_inv, hh_symm β α]
    simp only [Rat.smul_def]
    push_cast
    field_simp [hδ]
    ring
  have hMP : ∀ i : Fin 5, ∑ p : Fin 3 × Fin 3, M_B i p * P p = 0 := by
    intro i
    have h1 : ∑ p : Fin 3 × Fin 3, M_B i p * P_raw p = 0 := by
      have := congrFun hMz i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      calc
        ∑ p, M_B i p * P_raw p = (δ⁻¹ ⊗ₜ[ℚ] 1) * ∑ p, M_B i p * z p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by dsimp [P_raw]; ring
        _ = 0 := by rw [this, mul_zero]
    have h2 : ∑ p : Fin 3 × Fin 3, M_B i p * swap (P_raw (p.2, p.1)) = 0 := by
      have hswap_M : ∀ p : Fin 3 × Fin 3, M_B i p = swap (M_B i (p.2, p.1)) := fun _ => rfl
      calc
        ∑ p : Fin 3 × Fin 3, M_B i p * swap (P_raw (p.2, p.1))
            = swap (∑ p : Fin 3 × Fin 3, M_B i (p.2, p.1) * P_raw (p.2, p.1)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun p _ => by rw [hswap_M p, ← map_mul]
        _ = swap (∑ p : Fin 3 × Fin 3, M_B i p * P_raw p) := by
          congr 1
          exact Fintype.sum_equiv (Equiv.prodComm (Fin 3) (Fin 3)) _ _ (fun _ => rfl)
        _ = 0 := by rw [h1, map_zero]
    simp only [P, mul_smul_comm, mul_add, ← Finset.smul_sum, Finset.sum_add_distrib, h1, h2,
      add_zero, smul_zero]
  exact ⟨P, hP_symm, hmul_P, hMP⟩

/-- Rational tensor certificate (Stage 2): produces a finite dimension `k > 0`,
vectors `w : Fin k → Fin 3 → ℝ`, and a symmetric rational matrix `C : Matrix (Fin k) (Fin k)
ℚ`
such that `U * C_ℝ * Uᵀ = 1` (for the spatial rows `U` of `w`) and
`∑ a b, C a b • (e_i a ⊗ₜ e_i b) = 0` in `ℝ ⊗[ℚ] ℝ` for all `i : Fin 5`. -/
private theorem exists_rational_tensor_cert (a : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (ha : Function.Injective a) {r : ℝ} (hdist : ∀ i, dist (a i) 0 = r) :
    ∃ (k : ℕ) (_ : 0 < k) (w : Fin k → Fin 3 → ℝ) (C : Matrix (Fin k) (Fin k) ℚ),
      C.IsSymm ∧
      (let U : Matrix (Fin 2) (Fin k) ℝ := Matrix.of fun r idx => w idx r.succ
       U * C.map (algebraMap ℚ ℝ) * Uᵀ = 1) ∧
      (∀ i : Fin 5,
        let e : Fin k → ℝ := fun idx => ∑ α : Fin 3, pVec (a i) α * w idx α
        ∑ p : Fin k, ∑ q : Fin k, C p q • (e p ⊗ₜ[ℚ] e q) =
          (0 : ℝ ⊗[ℚ] ℝ)) := by
  let B := ℝ ⊗[ℚ] ℝ
  let mulB : B →ₐ[ℚ] ℝ := Algebra.TensorProduct.lmul' ℚ
  let swap : B ≃ₐ[ℚ] B := Algebra.TensorProduct.comm ℚ ℝ ℝ
  let h : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-r ^ 2, 1, 1]
  let M_B : Matrix (Fin 5) (Fin 3 × Fin 3) B :=
    fun i p => pVec (a i) p.1 ⊗ₜ[ℚ] pVec (a i) p.2
  obtain ⟨P, hP_symm, hmul_P, hMP⟩ := exists_tensor_P a ha hdist
  -- Extract a finite-dimensional ℚ-subspace V ⊆ ℝ containing all tensor factors of P
  have hex_span : ∀ p : Fin 3 × Fin 3,
      ∃ s : Finset ℝ, P p ∈ Submodule.span ℚ
        {t : B | ∃ x ∈ s, ∃ y ∈ s, t = x ⊗ₜ[ℚ] y} := by
    intro p
    induction P p using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨{x, y}, Submodule.subset_span ⟨x, by simp, y, by simp, rfl⟩⟩
    | add u v hu hv =>
      obtain ⟨s1, hs1⟩ := hu
      obtain ⟨s2, hs2⟩ := hv
      refine ⟨s1 ∪ s2, Submodule.add_mem _ ?_ ?_⟩
      · refine Submodule.span_mono ?_ hs1
        rintro t ⟨x, hx, y, hy, rfl⟩
        exact ⟨x, Finset.mem_union_left _ hx, y, Finset.mem_union_left _ hy, rfl⟩
      · refine Submodule.span_mono ?_ hs2
        rintro t ⟨x, hx, y, hy, rfl⟩
        exact ⟨x, Finset.mem_union_right _ hx, y, Finset.mem_union_right _ hy, rfl⟩
  choose s_p hs_p using hex_span
  let S_all : Finset ℝ := Finset.univ.biUnion s_p
  let V : Submodule ℚ ℝ := Submodule.span ℚ (S_all : Set ℝ)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ S_all.finite_toSet
  let bV := Module.finBasis ℚ V
  set m := Module.finrank ℚ V
  let v : Fin m → ℝ := fun j => (bV j : ℝ)
  have hP_in_V : ∀ p : Fin 3 × Fin 3,
      ∃ c : Fin m → Fin m → ℚ,
        P p = ∑ i1 : Fin m, ∑ i2 : Fin m, c i1 i2 • (v i1 ⊗ₜ[ℚ] v i2) := by
    intro p
    have hmem : P p ∈ Submodule.span ℚ
        {t : B | ∃ i1 : Fin m, ∃ i2 : Fin m, t = v i1 ⊗ₜ[ℚ] v i2} := by
      refine Submodule.span_le.mpr ?_ (hs_p p)
      rintro t ⟨x, hx, y, hy, rfl⟩
      have hxV : x ∈ V :=
        Submodule.subset_span (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩)
      have hyV : y ∈ V :=
        Submodule.subset_span (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hy⟩)
      have hxb : x = ∑ i1 : Fin m, bV.repr ⟨x, hxV⟩ i1 • v i1 := by
        have h1 := congrArg Subtype.val (bV.sum_repr ⟨x, hxV⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
      have hyb : y = ∑ i2 : Fin m, bV.repr ⟨y, hyV⟩ i2 • v i2 := by
        have h1 := congrArg Subtype.val (bV.sum_repr ⟨y, hyV⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
      rw [hxb, hyb, TensorProduct.sum_tmul]
      refine Submodule.sum_mem _ fun i1 _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i2 _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i1, i2,
        rfl⟩))
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨f, hf_sub, hf_sum⟩ := hmem
    have hmem' : P p ∈ Submodule.span ℚ
        (Set.range fun q : Fin m × Fin m => v q.1 ⊗ₜ[ℚ] v q.2) := by
      rw [← hf_sum]
      refine Submodule.sum_mem _ fun t ht => ?_
      obtain ⟨i1, i2, rfl⟩ := hf_sub ht
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i1, i2), rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
    obtain ⟨c0, hc0⟩ := hmem'
    refine ⟨fun i1 i2 => c0 (i1, i2), ?_⟩
    rw [← hc0, Fintype.sum_prod_type]
  choose c0 hc0 using hP_in_V
  let c : Fin 3 × Fin 3 → Fin m → Fin m → ℚ := fun p i1 i2 =>
    (1 / 2 : ℚ) * (c0 p i1 i2 + c0 (p.2, p.1) i2 i1)
  have hc_symm : ∀ α β i1 i2, c (β, α) i2 i1 = c (α, β) i1 i2 := by
    intro α β i1 i2; dsimp [c]; ring
  have hc : ∀ p : Fin 3 × Fin 3,
      P p = ∑ i1 : Fin m, ∑ i2 : Fin m, c p i1 i2 • (v i1 ⊗ₜ[ℚ] v i2) := by
    intro ⟨α, β⟩
    have havg : P (α, β) = (1 / 2 : ℚ) • (P (α, β) + swap (P (β, α))) := by
      rw [hP_symm α β, ← two_smul ℚ, smul_smul]
      norm_num
    rw [havg, hc0 (α, β), hc0 (β, α), map_sum]
    have hsw : ∑ i1 : Fin m, swap (∑ i2 : Fin m, c0 (β,
      α) i1 i2 • (v i1 ⊗ₜ[ℚ] v i2)) =
        ∑ i1 : Fin m, ∑ i2 : Fin m, c0 (β, α) i2 i1 • (v i1 ⊗ₜ[ℚ] v i2) := by
      simp_rw [map_sum, map_smul]
      exact Finset.sum_comm
    rw [hsw, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    rw [← add_smul, smul_smul]
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    have h0 : P (1, 1) = 0 := by
      rw [hc (1, 1)]
      have : IsEmpty (Fin m) := by rw [hm']; infer_instance
      simp
    have h1 : mulB (P (1, 1)) = 1 := by simpa [h] using hmul_P 1 1
    rw [h0, map_zero] at h1
    norm_num at h1
  let eIdx : Fin 3 × Fin m ≃ Fin (3 * m) := finProdFinEquiv
  refine ⟨3 * m, by omega,
    fun idx => (Pi.single (eIdx.symm idx).1 (v (eIdx.symm idx).2) : Fin 3 → ℝ),
    Matrix.of fun idx1 idx2 => c ((eIdx.symm idx1).1, (eIdx.symm idx2).1)
      (eIdx.symm idx1).2 (eIdx.symm idx2).2,
    ?_, ?_, ?_⟩
  · ext idx1 idx2
    exact hc_symm _ _ _ _
  · ext r1 r2
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
    have hsum := Fintype.sum_equiv eIdx.symm
      (fun idx => (∑ x : Fin (3 * m),
        (Pi.single (eIdx.symm x).1 (v (eIdx.symm x).2) : Fin 3 → ℝ) r1.succ *
          (algebraMap ℚ ℝ) (c ((eIdx.symm x).1, (eIdx.symm idx).1)
            (eIdx.symm x).2 (eIdx.symm idx).2)) *
        (Pi.single (eIdx.symm idx).1 (v (eIdx.symm idx).2) : Fin 3 → ℝ) r2.succ)
      (fun q2 => (∑ q1 : Fin 3 × Fin m,
        (Pi.single q1.1 (v q1.2) : Fin 3 → ℝ) r1.succ *
          (algebraMap ℚ ℝ) (c (q1.1, q2.1) q1.2 q2.2)) *
        (Pi.single q2.1 (v q2.2) : Fin 3 → ℝ) r2.succ)
      (fun idx => by
        congr 1
        exact Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl))
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hcollapse : ∀ (q2 : Fin 3) (j2 : Fin m),
        (∑ q1 : Fin 3, ∑ j1 : Fin m,
          (Pi.single q1 (v j1) : Fin 3 → ℝ) r1.succ * (algebraMap ℚ ℝ) (c (q1, q2) j1 j2)) =
        ∑ j1 : Fin m, v j1 * (algebraMap ℚ ℝ) (c (r1.succ, q2) j1 j2) := by
      intro q2 j2
      rw [Finset.sum_eq_single r1.succ]
      · simp
      · intro q1 _ hq1; simp [Pi.single_eq_of_ne hq1.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hcollapse]
    rw [Finset.sum_eq_single r2.succ]
    · simp only [Pi.single_eq_same]
      have hmul_eq := hmul_P r1.succ r2.succ
      rw [hc (r1.succ, r2.succ)] at hmul_eq
      simp only [map_sum, map_smul, Algebra.TensorProduct.lmul'_apply_tmul,
        Rat.smul_def] at hmul_eq
      have hrearr :
          ∑ j2 : Fin m, (∑ j1 : Fin m, v j1 * (c (r1.succ, r2.succ) j1 j2 : ℝ)) * v j2 =
          ∑ j1 : Fin m, ∑ j2 : Fin m, (c (r1.succ, r2.succ) j1 j2 : ℝ) * (v j1 * v j2) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => by ring
      simp only [eq_ratCast]
      rw [hrearr, hmul_eq]
      fin_cases r1 <;> fin_cases r2 <;> simp
    · intro q2 _ hq2; simp [Pi.single_eq_of_ne hq2.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro i
    have he_eval : ∀ idx : Fin (3 * m),
        (∑ α : Fin 3, pVec (a i) α *
          (Pi.single (eIdx.symm idx).1 (v (eIdx.symm idx).2) : Fin 3 → ℝ) α) =
        pVec (a i) (eIdx.symm idx).1 * v (eIdx.symm idx).2 := by
      intro idx
      rw [Finset.sum_eq_single (eIdx.symm idx).1]
      · simp
      · intro α _ hα; simp [Pi.single_eq_of_ne hα]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [he_eval, Matrix.of_apply]
    have hsum1 := Fintype.sum_equiv eIdx.symm
      (fun idx1 => ∑ idx2 : Fin (3 * m),
        c ((eIdx.symm idx1).1, (eIdx.symm idx2).1) (eIdx.symm idx1).2 (eIdx.symm idx2).2 •
          ((pVec (a i) (eIdx.symm idx1).1 * v (eIdx.symm idx1).2) ⊗ₜ[ℚ]
            (pVec (a i) (eIdx.symm idx2).1 * v (eIdx.symm idx2).2)))
      (fun q1 => ∑ q2 : Fin 3 × Fin m,
        c (q1.1, q2.1) q1.2 q2.2 •
          ((pVec (a i) q1.1 * v q1.2) ⊗ₜ[ℚ] (pVec (a i) q2.1 * v q2.2)))
      (fun idx1 => Fintype.sum_equiv eIdx.symm _ _ (fun _ => rfl))
    rw [hsum1, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc
      ∑ α : Fin 3, ∑ j1 : Fin m, ∑ β : Fin 3, ∑ j2 : Fin m,
          c (α, β) j1 j2 • ((pVec (a i) α * v j1) ⊗ₜ[ℚ] (pVec (a i) β * v j2))
          = ∑ α : Fin 3, ∑ β : Fin 3, M_B i (α, β) * P (α, β) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hc (α, β), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [mul_smul_comm]
        congr 1
        dsimp only [M_B]
        exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
      _ = ∑ p : Fin 3 × Fin 3, M_B i p * P p :=
        (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 => M_B i p * P p)).symm
      _ = 0 := hMP i

/-! ### Stage 3: Finite lattice identity (Lemma 3.1) -/

private lemma flat_map_iInf {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ι → Ideal R) :
    (⨅ i, J i).map (algebraMap R S) = ⨅ i, (J i).map (algebraMap R S) := by
  refine le_antisymm (le_iInf fun i => Ideal.map_mono (iInf_le J i)) ?_
  intro s hs
  rw [Ideal.mem_iInf] at hs
  let I := ⨅ i, J i
  let f : (R ⧸ I) →ₗ[R] (∀ i, R ⧸ J i) :=
    Submodule.liftQ I (LinearMap.pi fun i => (Ideal.Quotient.mkₐ R (J i)).toLinearMap) (by
      intro r hr
      ext i
      simp only [LinearMap.pi_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_iInf.mp hr i)
  have hf_mk : ∀ r : R, f (Ideal.Quotient.mk I r) = fun i => Ideal.Quotient.mk (J i) r :=
    fun _ => rfl
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_iInf]
    intro i
    have hi := congrFun hx i
    rw [hf_mk] at hi
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hi
  have hlt_inj : Function.Injective (LinearMap.lTensor S f) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf_inj
  have hzero_pi : LinearMap.lTensor S f (s ⊗ₜ[R] Ideal.Quotient.mk I 1) = 0 := by
    apply (TensorProduct.piRight R S S (fun i => R ⧸ J i)).injective
    rw [map_zero]
    ext i
    rw [LinearMap.lTensor_tmul]
    change s ⊗ₜ[R] (f (Ideal.Quotient.mk I 1) i) = 0
    rw [hf_mk]
    have hsi : s ∈ (J i).map (algebraMap R S) := hs i
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
        rw [TensorProduct.add_tmul, hx, hy, add_zero])
      (fun a x _ hx => ?_) hsi
    · rintro _ ⟨r, hr, rfl⟩
      have h1 : algebraMap R S r ⊗ₜ[R] Ideal.Quotient.mk (J i) 1 =
          (1 : S) ⊗ₜ[R] (r • Ideal.Quotient.mk (J i) 1) := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rw [h1]
      have h2 : r • Ideal.Quotient.mk (J i) (1 : R) = 0 := by
        rw [Algebra.smul_def, map_one, mul_one]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hr
      rw [h2, TensorProduct.tmul_zero]
    · have hmul : (a • x) ⊗ₜ[R] Ideal.Quotient.mk (J i) 1 =
          LinearMap.rTensor (R ⧸ J i) (Algebra.lmul R S a)
            (x ⊗ₜ[R] Ideal.Quotient.mk (J i) 1) := by
        simp [smul_eq_mul]
      rw [hmul, hx, map_zero]
  have hst : s ⊗ₜ[R] Ideal.Quotient.mk I 1 = (0 : S ⊗[R] (R ⧸ I)) :=
    hlt_inj (by rw [hzero_pi, map_zero])
  let qI : S →+* S ⧸ I.map (algebraMap R S) := Ideal.Quotient.mk (I.map (algebraMap R S))
  let Ψ : S ⊗[R] (R ⧸ I) →ₗ[R] S ⧸ I.map (algebraMap R S) :=
    TensorProduct.lift
      { toFun := fun t =>
          Submodule.liftQ I
            { toFun := fun r => qI (t * algebraMap R S r)
              map_add' := fun r1 r2 => by rw [map_add, mul_add, map_add]
              map_smul' := fun r1 r2 => by
                simp only [smul_eq_mul, RingHom.id_apply, Algebra.smul_def]
                change qI (t * algebraMap R S (r1 * r2)) =
                  qI (algebraMap R S r1) * qI (t * algebraMap R S r2)
                rw [map_mul (algebraMap R S), ← map_mul qI]; congr 1; ring }
            (by
              intro r hr
              exact (Ideal.Quotient.eq_zero_iff_mem).mpr
                (Ideal.mul_mem_left _ t (Ideal.mem_map_of_mem _ hr)))
        map_add' := fun t1 t2 => by
          apply LinearMap.ext; intro x
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.add_apply]
          change qI ((t1 + t2) * algebraMap R S r) =
            qI (t1 * algebraMap R S r) + qI (t2 * algebraMap R S r)
          rw [add_mul, map_add]
        map_smul' := fun r t => by
          apply LinearMap.ext; intro x
          obtain ⟨r2, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.smul_apply, RingHom.id_apply, Algebra.smul_def]
          change qI ((algebraMap R S r * t) * algebraMap R S r2) =
            qI (algebraMap R S r) * qI (t * algebraMap R S r2)
          rw [← map_mul]; congr 1; ring }
  have hΨ : Ψ (s ⊗ₜ[R] Ideal.Quotient.mk I 1) = qI s := by
    change qI (s * algebraMap R S 1) = qI s
    simp
  rw [hst, map_zero] at hΨ
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hΨ.symm

private lemma powerSeries_exp_subst_log :
    (PowerSeries.exp ℚ).subst (PowerSeries.log ℚ) = 1 + PowerSeries.X := by
  set g : PowerSeries ℚ := (PowerSeries.exp ℚ).subst (PowerSeries.log ℚ)
  have hg_const : PowerSeries.constantCoeff g = 1 := by
    have h1 : PowerSeries.constantCoeff g =
        (PowerSeries.constantCoeff (PowerSeries.exp ℚ)) := by
      have := PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.log (A := ℚ))
        (PowerSeries.exp ℚ)
      change MvPowerSeries.constantCoeff g = _
      rw [this, finsum_eq_single _ 0]
      · simp [PowerSeries.constantCoeff_exp]
      · intro d hd
        have h0 : MvPowerSeries.constantCoeff (PowerSeries.log ℚ) = 0 :=
          PowerSeries.constantCoeff_log
        rw [map_pow, h0, zero_pow hd, smul_zero]
    simpa [PowerSeries.constantCoeff_exp] using h1
  have hderiv_log : (1 + PowerSeries.X : PowerSeries ℚ) *
      PowerSeries.derivative (PowerSeries.log ℚ) = 1 := by
    rw [PowerSeries.derivative_log, add_mul, one_mul]
    ext n
    rw [map_add, PowerSeries.coeff_one]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [pow_succ]; ring
  have hdg : (1 + PowerSeries.X : PowerSeries ℚ) * PowerSeries.derivative g = g := by
    have h1 := PowerSeries.derivative_subst (f := PowerSeries.exp ℚ)
      (PowerSeries.HasSubst.log (A := ℚ))
    rw [PowerSeries.derivative_exp] at h1
    calc
      (1 + PowerSeries.X) * PowerSeries.derivative g
          = (1 + PowerSeries.X) * (g * PowerSeries.derivative (PowerSeries.log ℚ)) := by
        rw [h1]
      _ = g * ((1 + PowerSeries.X) * PowerSeries.derivative (PowerSeries.log ℚ)) := by ring
      _ = g := by rw [hderiv_log, mul_one]
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n g = if n ≤ 1 then 1 else 0 := by
    intro n
    induction n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hg_const
    | succ m ih =>
      have hmul := congrArg (PowerSeries.coeff m) hdg
      rw [add_mul, one_mul, map_add] at hmul
      cases m with
      | zero =>
        simp only [PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_derivative,
          PowerSeries.coeff_zero_eq_constantCoeff, hg_const] at hmul
        simpa using hmul
      | succ m' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.coeff_derivative] at hmul
        have hm_pos : ((m' + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        cases m' with
        | zero =>
          simp only [Nat.reduceLeDiff, ↓reduceIte] at ih
          simp only [zero_add, ih, Nat.cast_one] at hmul
          have : PowerSeries.coeff 2 g = 0 := by push_cast at hmul; linarith
          simpa using this
        | succ m'' =>
          have hih : PowerSeries.coeff (m'' + 2) g = 0 := by simpa using ih
          rw [hih] at hmul
          have : PowerSeries.coeff (m'' + 3) g * ((m'' + 2 + 1 : ℕ) : ℚ) = 0 := by
            push_cast at hmul ⊢; linarith
          have hzero : PowerSeries.coeff (m'' + 3) g = 0 :=
            (mul_eq_zero.mp this).resolve_right hm_pos
          simpa using hzero
  ext n
  rw [hcoeff n]
  rcases n with _ | _ | n' <;> simp [PowerSeries.coeff_X]

private lemma mvPowerSeries_coeff_pow_zero_of_lt {k : ℕ} {a : MvPowerSeries (Fin k) ℚ}
    (ha : MvPowerSeries.constantCoeff a = 0) {n : ℕ} {d : Fin k →₀ ℕ} (hd : d.degree < n) :
    MvPowerSeries.coeff d (a ^ n) = 0 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, ha, mul_zero]
    · have hpos : 0 < x.2.degree := by
        by_contra h0
        have hsum0 : ∑ i ∈ x.2.support, x.2 i = 0 := by
          change x.2.degree = 0; omega
        rw [Finset.sum_eq_zero_iff] at hsum0
        apply hx2
        ext i
        by_cases hi : i ∈ x.2.support
        · exact hsum0 i hi
        · exact Finsupp.notMem_support_iff.mp hi
      have hdeg : x.1.degree + x.2.degree = d.degree := by
        rw [← hx, map_add]
      rw [ih (by omega), zero_mul]

private lemma powerSeries_subst_coeff_eq_sum {k : ℕ} (f : PowerSeries ℚ)
    {a : MvPowerSeries (Fin k) ℚ} (ha : MvPowerSeries.constantCoeff a =
      0) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (f.subst a) =
      ∑ n ∈ Finset.range (d.degree + 1), PowerSeries.coeff n f *
        MvPowerSeries.coeff d (a ^ n) := by
  have hha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  rw [PowerSeries.coeff_subst hha]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (d.degree + 1))]
  · refine Finset.sum_congr rfl fun n _ => by simp [smul_eq_mul]
  · intro n hn
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    exact hn (by rw [mvPowerSeries_coeff_pow_zero_of_lt ha (by omega), mul_zero])

private lemma mvPowerSeries_exp_subst_add {k : ℕ} {a b : MvPowerSeries (Fin k) ℚ}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    (PowerSeries.exp ℚ).subst (a + b) =
      (PowerSeries.exp ℚ).subst a * (PowerSeries.exp ℚ).subst b := by
  have hab : MvPowerSeries.constantCoeff (a + b) = 0 := by simp [ha, hb]
  ext d
  rw [powerSeries_subst_coeff_eq_sum _ hab d, MvPowerSeries.coeff_mul]
  have hrhs : ∀ x ∈ Finset.antidiagonal d,
      MvPowerSeries.coeff x.1 ((PowerSeries.exp ℚ).subst a) *
        MvPowerSeries.coeff x.2 ((PowerSeries.exp ℚ).subst b) =
      ∑ i ∈ Finset.range (d.degree + 1), ∑ j ∈ Finset.range (d.degree + 1),
        (1 / (i.factorial : ℚ)) * (1 / (j.factorial : ℚ)) *
          (MvPowerSeries.coeff x.1 (a ^ i) * MvPowerSeries.coeff x.2 (b ^ j)) := by
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hdeg1 : x.1.degree ≤ d.degree := by
      have : x.1.degree + x.2.degree = d.degree := by rw [← hx, map_add]
      omega
    have hdeg2 : x.2.degree ≤ d.degree := by
      have : x.1.degree + x.2.degree = d.degree := by rw [← hx, map_add]
      omega
    rw [powerSeries_subst_coeff_eq_sum _ ha x.1, powerSeries_subst_coeff_eq_sum _ hb x.2]
    simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    have hs1 : ∑ n ∈ Finset.range (x.1.degree + 1),
          (1 / (n.factorial : ℚ)) * MvPowerSeries.coeff x.1 (a ^ n) =
        ∑ i ∈ Finset.range (d.degree + 1),
          (1 / (i.factorial : ℚ)) * MvPowerSeries.coeff x.1 (a ^ i) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      rw [mvPowerSeries_coeff_pow_zero_of_lt ha (by omega), mul_zero]
    have hs2 : ∑ n ∈ Finset.range (x.2.degree + 1),
          (1 / (n.factorial : ℚ)) * MvPowerSeries.coeff x.2 (b ^ n) =
        ∑ j ∈ Finset.range (d.degree + 1),
          (1 / (j.factorial : ℚ)) * MvPowerSeries.coeff x.2 (b ^ j) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
      simp only [Finset.mem_range, not_lt] at hn
      rw [mvPowerSeries_coeff_pow_zero_of_lt hb (by omega), mul_zero]
    rw [hs1, hs2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hrhs, Finset.sum_comm]
  have hswap : ∑ i ∈ Finset.range (d.degree + 1), ∑ x ∈ Finset.antidiagonal d,
        ∑ j ∈ Finset.range (d.degree + 1),
          (1 / (i.factorial : ℚ)) * (1 / (j.factorial : ℚ)) *
            (MvPowerSeries.coeff x.1 (a ^ i) * MvPowerSeries.coeff x.2 (b ^ j)) =
      ∑ i ∈ Finset.range (d.degree + 1), ∑ j ∈ Finset.range (d.degree + 1),
        (1 / (i.factorial : ℚ)) * (1 / (j.factorial : ℚ)) *
          MvPowerSeries.coeff d (a ^ i * b ^ j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, MvPowerSeries.coeff_mul]
  rw [hswap]
  have hlhs : ∑ n ∈ Finset.range (d.degree + 1),
        PowerSeries.coeff n (PowerSeries.exp ℚ) * MvPowerSeries.coeff d ((a + b) ^ n) =
      ∑ n ∈ Finset.range (d.degree + 1), ∑ i ∈ Finset.range (n + 1),
        (1 / (i.factorial : ℚ)) * (1 / ((n - i).factorial : ℚ)) *
          MvPowerSeries.coeff d (a ^ i * b ^ (n - i)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [add_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
    have hch : (n.choose i : ℚ) * (1 / (n.factorial : ℚ)) =
        (1 / (i.factorial : ℚ)) * (1 / ((n - i).factorial : ℚ)) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial hin
      have hfac' : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast hfac
      have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
      have h2 : (i.factorial : ℚ) ≠ 0 := by positivity
      have h3 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      linarith
    have hC : MvPowerSeries.coeff d (a ^ i * b ^ (n - i) *
      (n.choose i : MvPowerSeries (Fin k) ℚ)) =
        MvPowerSeries.coeff d (a ^ i * b ^ (n - i)) * (n.choose i : ℚ) := by
      rw [← map_natCast (MvPowerSeries.C (σ := Fin k) (R := ℚ)), MvPowerSeries.coeff_mul_C]
    rw [hC]
    calc
      (1 / (n.factorial : ℚ)) * (MvPowerSeries.coeff d (a ^ i * b ^ (n - i)) * (n.choose i : ℚ))
          = ((n.choose i : ℚ) * (1 / (n.factorial : ℚ))) *
              MvPowerSeries.coeff d (a ^ i * b ^ (n - i)) := by ring
      _ = (1 / (i.factorial : ℚ)) * (1 / ((n - i).factorial : ℚ)) *
            MvPowerSeries.coeff d (a ^ i * b ^ (n - i)) := by rw [hch]
  rw [hlhs]
  have hzero_ab : ∀ i j : ℕ, d.degree < i + j → MvPowerSeries.coeff d (a ^ i * b ^ j) =
    0 := by
    intro i j hij
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = d.degree := by rw [← hx, map_add]
    by_cases h1 : x.1.degree < i
    · rw [mvPowerSeries_coeff_pow_zero_of_lt ha h1, zero_mul]
    · rw [mvPowerSeries_coeff_pow_zero_of_lt hb (by omega), mul_zero]
  let f : ℕ × ℕ → ℚ := fun p =>
    (1 / (p.1.factorial : ℚ)) * (1 / (p.2.factorial : ℚ)) *
      MvPowerSeries.coeff d (a ^ p.1 * b ^ p.2)
  have h1 : ∑ n ∈ Finset.range (d.degree + 1), ∑ i ∈ Finset.range (n + 1), f (i, n - i) =
      ∑ p ∈ (Finset.range (d.degree + 1) ×ˢ Finset.range (d.degree + 1)).filter
        (fun p => p.1 + p.2 ≤ d.degree), f p := by
    rw [← Finset.sum_sigma (Finset.range (d.degree + 1)) (fun n => Finset.range (n + 1))
      (fun s => f (s.2, s.1 - s.2))]
    refine Finset.sum_nbij (fun s => (s.2, s.1 - s.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro s1 hs1 s2 hs2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hs1 hs2
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext (by omega) (heq_of_eq heq.1)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      · exact Prod.ext rfl (by dsimp; omega)
  rw [h1, ← Finset.sum_product']
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
  simp only [Finset.mem_filter, not_and, not_le] at hnot
  dsimp only [f]
  rw [hzero_ab p.1 p.2 (hnot hp), mul_zero]

private lemma mvPowerSeries_exp_sub_one_eq_mul_unit {k : ℕ} {a : MvPowerSeries (Fin k) ℚ}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    ∃ u : (MvPowerSeries (Fin k) ℚ)ˣ,
      (PowerSeries.exp ℚ).subst a - 1 = a * (u : MvPowerSeries (Fin k) ℚ) := by
  let q : PowerSeries ℚ := PowerSeries.mk fun n => 1 / ((n + 1).factorial : ℚ)
  have h1d : PowerSeries.exp ℚ - 1 = PowerSeries.X * q := by
    ext n
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_X_mul]
    | succ m =>
      simp [q, PowerSeries.coeff_succ_X_mul]
  have hha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hsub : (PowerSeries.exp ℚ).subst a - 1 = a * q.subst a := by
    have := congrArg (fun f : PowerSeries ℚ => f.subst a) h1d
    rw [PowerSeries.subst_sub hha, PowerSeries.subst_mul hha, PowerSeries.subst_X hha] at this
    have h1 : (1 : PowerSeries ℚ).subst a = 1 := by
      simpa using (PowerSeries.subst_C (S := ℚ) (a := a) (1 : ℚ))
    rwa [h1] at this
  have hconst : MvPowerSeries.constantCoeff (q.subst a) = 1 := by
    rw [PowerSeries.constantCoeff_subst hha, finsum_eq_single _ 0]
    · simp [q]
    · intro d hd
      rw [map_pow, ha, zero_pow hd, smul_zero]
  have hu : IsUnit (q.subst a) :=
    (MvPowerSeries.isUnit_iff_constantCoeff).mpr (by rw [hconst]; exact isUnit_one)
  exact ⟨hu.unit, by simpa using hsub⟩

private noncomputable def laurentUnit (k : ℕ) (j : Fin k) : (MvPowerSeries (Fin k) ℚ)ˣ :=
  ((MvPowerSeries.isUnit_iff_constantCoeff).mpr (by
    simp only [map_add, map_one, MvPowerSeries.constantCoeff_X, add_zero]
    exact isUnit_one) : IsUnit (1 + MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ)).unit

private noncomputable def laurentToMvPowerSeries (k : ℕ) :
    AddMonoidAlgebra ℚ (Fin k → ℤ) →ₐ[ℚ] MvPowerSeries (Fin k) ℚ :=
  AddMonoidAlgebra.lift ℚ (MvPowerSeries (Fin k) ℚ) (Fin k → ℤ)
    { toFun := fun γ => ∏ j : Fin k, ((laurentUnit k j ^ (Multiplicative.toAdd γ j) :
        (MvPowerSeries (Fin k) ℚ)ˣ) : MvPowerSeries (Fin k) ℚ)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul, Finset.prod_mul_distrib] }

private noncomputable def polyToLaurent (k : ℕ) :
    MvPolynomial (Fin k) ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ (Fin k → ℤ) :=
  MvPolynomial.aeval fun j => AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1 - 1

private lemma laurentToMvPowerSeries_comp_polyToLaurent (k : ℕ) :
    (laurentToMvPowerSeries k).comp (polyToLaurent k) =
      MvPolynomial.coeToMvPowerSeries.algHom ℚ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, polyToLaurent, MvPolynomial.aeval_X, map_sub, map_one,
    MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coe_X]
  have h1 : laurentToMvPowerSeries k (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) 1) =
      1 + MvPowerSeries.X j := by
    simp only [laurentToMvPowerSeries, AddMonoidAlgebra.lift_single, one_smul,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single j]
    · simp [laurentUnit]
    · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h1, add_sub_cancel_left]
  simp [Algebra.algebraMap_self]

private lemma laurentToMvPowerSeries_flat (k : ℕ) :
    letI : Algebra (AddMonoidAlgebra ℚ (Fin k → ℤ)) (MvPowerSeries (Fin k) ℚ) :=
      (laurentToMvPowerSeries k).toAlgebra
    Module.Flat (AddMonoidAlgebra ℚ (Fin k → ℤ)) (MvPowerSeries (Fin k) ℚ) := by
  let P := MvPolynomial (Fin k) ℚ
  let R := AddMonoidAlgebra ℚ (Fin k → ℤ)
  let S := MvPowerSeries (Fin k) ℚ
  let : Algebra P R := (polyToLaurent k).toAlgebra
  let : Algebra R S := (laurentToMvPowerSeries k).toAlgebra
  have hcomp : ∀ p : P, laurentToMvPowerSeries k (polyToLaurent k p) =
      MvPolynomial.coeToMvPowerSeries.algHom ℚ p :=
    fun p => congrArg (fun f => f p) (laurentToMvPowerSeries_comp_polyToLaurent k)
  have : IsScalarTower P R S := IsScalarTower.of_algebraMap_eq fun p => (hcomp p).symm
  have hflat_PS : Module.Flat P S := by
    have : IsNoetherianRing P := MvPolynomial.isNoetherianRing
    have : Module.Flat P (AdicCompletion (MvPolynomial.idealOfVars (Fin k) ℚ) P) :=
      AdicCompletion.flat_of_isNoetherian (MvPolynomial.idealOfVars (Fin k) ℚ)
    exact Module.Flat.of_linearEquiv
      (MvPowerSeries.toAdicCompletionAlgEquiv (Fin k) ℚ).toLinearEquiv
  let g : P := ∏ j : Fin k, (1 + MvPolynomial.X j)
  let M : Submonoid P := Submonoid.powers g
  have hg_img : polyToLaurent k g = AddMonoidAlgebra.single (fun _ : Fin k => (1 : ℤ)) 1 := by
    simp only [g, map_prod, map_add, map_one, polyToLaurent, MvPolynomial.aeval_X,
      add_sub_cancel]
    have hprod : ∀ s : Finset (Fin k),
        ∏ j ∈ s, (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : ℚ) : R) =
        AddMonoidAlgebra.single (∑ j ∈ s, Pi.single j (1 : ℤ)) 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [AddMonoidAlgebra.one_def]
      | cons a s ha ih =>
        rw [Finset.prod_cons, ih, Finset.sum_cons, AddMonoidAlgebra.single_mul_single, mul_one]
    rw [hprod]
    congr 1
    ext j
    simp [Finset.sum_apply]
  have hloc_R : IsLocalization M R := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, ⟨n, rfl⟩⟩
      change IsUnit (polyToLaurent k (g ^ n))
      rw [map_pow, hg_img]
      refine IsUnit.pow n ?_
      refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1, ?_⟩
      rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
      congr 1
    · intro r
      let N : ℕ := r.coeff.support.sup fun γ => Finset.univ.sup fun j : Fin k => (-γ j).toNat
      have hN : ∀ γ ∈ r.coeff.support, ∀ j : Fin k, 0 ≤ γ j + (N : ℤ) := by
        intro γ hγ j
        have h1 : (-γ j).toNat ≤ Finset.univ.sup (fun j' : Fin k => (-γ j').toNat) :=
          Finset.le_sup (f := fun j' : Fin k => (-γ j').toNat) (Finset.mem_univ j)
        have h2 : Finset.univ.sup (fun j' : Fin k => (-γ j').toNat) ≤ N :=
          Finset.le_sup (f := fun γ' => Finset.univ.sup fun j' : Fin k => (-γ' j').toNat) hγ
        omega
      let p : P := ∑ γ ∈ r.coeff.support, MvPolynomial.C (r.coeff γ) *
        ∏ j : Fin k, (1 + MvPolynomial.X j) ^ (γ j + (N : ℤ)).toNat
      refine ⟨(p, ⟨g ^ N, ⟨N, rfl⟩⟩), ?_⟩
      change r * polyToLaurent k (g ^ N) = polyToLaurent k p
      rw [map_pow, hg_img]
      have hpow : (AddMonoidAlgebra.single (fun _ : Fin k => (1 : ℤ)) (1 : ℚ) : R) ^ N =
          AddMonoidAlgebra.single (fun _ : Fin k => (N : ℤ)) 1 := by
        induction N with
        | zero => simp [AddMonoidAlgebra.one_def]; rfl
        | succ m ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one]
          congr 1
      rw [hpow]
      have hr_sum : r = ∑ γ ∈ r.coeff.support, AddMonoidAlgebra.single γ (r.coeff γ) := by
        ext γ
        simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          AddMonoidAlgebra.coeff_single]
        by_cases hγ : γ ∈ r.coeff.support
        · rw [Finset.sum_eq_single γ]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hm; exact absurd hγ hm
        · rw [Finset.sum_eq_zero]
          · exact Finsupp.notMem_support_iff.mp hγ
          · intro b hb; simp [show γ ≠ b from fun h => hγ (h ▸ hb)]
      conv_lhs => rw [hr_sum]
      rw [Finset.sum_mul]
      simp only [p, map_sum, map_mul, MvPolynomial.aeval_C, map_prod, map_pow, map_add,
        map_one, polyToLaurent, MvPolynomial.aeval_X, add_sub_cancel]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have hterm : ∏ j : Fin k,
            (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : ℚ) : R) ^
              (γ j + (N : ℤ)).toNat =
          AddMonoidAlgebra.single (γ + fun _ => (N : ℤ)) 1 := by
        have hpow_j : ∀ j : Fin k,
            (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : ℚ) : R) ^
              (γ j + (N : ℤ)).toNat =
            AddMonoidAlgebra.single (Pi.single j (γ j + (N : ℤ))) 1 := by
          intro j
          have hnn : ((γ j + (N : ℤ)).toNat : ℤ) = γ j + (N : ℤ) :=
            Int.toNat_of_nonneg (hN γ hγ j)
          rw [← hnn]
          have hgen_pow : ∀ m : ℕ,
              (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : ℚ) : R) ^ m =
              AddMonoidAlgebra.single (Pi.single j (m : ℤ)) 1 := by
            intro m
            induction m with
            | zero => simp [AddMonoidAlgebra.one_def]
            | succ m ih =>
              rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one]
              congr 1; ext i
              by_cases hi : i = j
              · subst hi; simp
              · simp [Pi.single_eq_of_ne hi]
          exact hgen_pow (γ j + (N : ℤ)).toNat
        simp_rw [hpow_j]
        have hprod : ∀ s : Finset (Fin k),
            ∏ j ∈ s, (AddMonoidAlgebra.single (Pi.single j (γ j + (N : ℤ))) (1 : ℚ) : R) =
            AddMonoidAlgebra.single (∑ j ∈ s, Pi.single j (γ j + (N : ℤ))) 1 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [AddMonoidAlgebra.one_def]
          | cons a s ha ih =>
            rw [Finset.prod_cons, ih, Finset.sum_cons, AddMonoidAlgebra.single_mul_single, mul_one]
        rw [hprod]
        congr 1; ext j; simp [Finset.sum_apply]
      rw [hterm, AddMonoidAlgebra.single_mul_single, mul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
    · intro x y hxy
      have hinj : Function.Injective (polyToLaurent k) := by
        intro a b hab
        have h1 := congrArg (laurentToMvPowerSeries k) hab
        rw [hcomp, hcomp] at h1
        ext d
        have h2 := congrArg (MvPowerSeries.coeff d) h1
        simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coeff_coe] using h2
      exact ⟨1, by simp [hinj hxy]⟩
  have hloc_S : IsLocalizedModule M (LinearMap.id : S →ₗ[P] S) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, ⟨n, rfl⟩⟩
      have hu : IsUnit (algebraMap P S g) := by
        change IsUnit (MvPolynomial.coeToMvPowerSeries.algHom ℚ g)
        simp only [g, map_prod, map_add, map_one,
          MvPolynomial.coeToMvPowerSeries.algHom_apply, MvPolynomial.coe_X,
          Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply]
        refine isUnit_iff_exists_inv.mpr ⟨∏ j : Fin k, ((laurentUnit k j)⁻¹ : Sˣ), ?_⟩
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ => (laurentUnit k j).mul_inv
      have hu_n : IsUnit (algebraMap P S (g ^ n)) := by
        rw [map_pow]; exact hu.pow n
      rw [Module.End.isUnit_iff]
      refine ⟨fun a b hab => ?_, fun a => ⟨((hu_n.unit⁻¹ : Sˣ) : S) * a, ?_⟩⟩
      · change algebraMap P S (g ^ n) * a = algebraMap P S (g ^ n) * b at hab
        have := congrArg (fun x => ((hu_n.unit⁻¹ : Sˣ) : S) * x) hab
        simpa [← mul_assoc] using this
      · change algebraMap P S (g ^ n) * (((hu_n.unit⁻¹ : Sˣ) : S) * a) = a
        rw [← mul_assoc]
        have : algebraMap P S (g ^ n) * ((hu_n.unit⁻¹ : Sˣ) : S) = 1 := hu_n.unit.mul_inv
        rw [this, one_mul]
    · intro s
      exact ⟨(s, 1), by simp⟩
    · intro x y hxy
      exact ⟨1, by simpa using hxy⟩
  exact Module.Flat.of_isLocalizedModule (S := M) (Rp := R) (f := (LinearMap.id : S →ₗ[P] S))

private noncomputable def logVar (k : ℕ) (j : Fin k) : MvPowerSeries (Fin k) ℚ :=
  (PowerSeries.log ℚ).subst (MvPowerSeries.X j)

private lemma logVar_constantCoeff (k : ℕ) (j : Fin k) :
    MvPowerSeries.constantCoeff (logVar k j) = 0 := by
  have hX : PowerSeries.HasSubst (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [logVar, PowerSeries.constantCoeff_subst hX, finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [map_pow, MvPowerSeries.constantCoeff_X, zero_pow hd, smul_zero]

private lemma exp_subst_logVar (k : ℕ) (j : Fin k) :
    (PowerSeries.exp ℚ).subst (logVar k j) = 1 + MvPowerSeries.X j := by
  have hX : PowerSeries.HasSubst (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hlog : PowerSeries.HasSubst (PowerSeries.log ℚ) := PowerSeries.HasSubst.log
  have hcomp := PowerSeries.substAlgHom_comp_substAlgHom (R := ℚ) (S := ℚ) hlog hX
  have h1 := congrArg (fun f => f (PowerSeries.exp ℚ)) hcomp
  simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', PowerSeries.coe_substAlgHom] at h1
  rw [powerSeries_exp_subst_log, PowerSeries.subst_add hX, PowerSeries.subst_X hX] at h1
  have h1' : PowerSeries.subst (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ)
      (1 : PowerSeries ℚ) = 1 := by
    simpa using (PowerSeries.subst_C (S := ℚ) (a :=
      (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ))
      (1 : ℚ))
  rw [h1'] at h1
  exact h1.symm

private lemma mvPowerSeries_constantCoeff_smul {k : ℕ} (q : ℚ) (s : MvPowerSeries (Fin k) ℚ) :
    MvPowerSeries.constantCoeff (q • s) = q * MvPowerSeries.constantCoeff s := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, map_smul, smul_eq_mul]

private lemma laurentToMvPowerSeries_single_eq_exp {k : ℕ} (γ : Fin k → ℤ) :
    laurentToMvPowerSeries k (AddMonoidAlgebra.single γ 1) =
      (PowerSeries.exp ℚ).subst (∑ j : Fin k, (γ j : ℚ) • logVar k j) := by
  let S := MvPowerSeries (Fin k) ℚ
  have hexp_zsmul : ∀ (j : Fin k) (n : ℤ),
      (PowerSeries.exp ℚ).subst ((n : ℚ) • logVar k j) =
        ((laurentUnit k j ^ n : Sˣ) : S) := by
    intro j n
    induction n using Int.induction_on with
    | zero =>
      simp only [Int.cast_zero, zero_smul, zpow_zero, Units.val_one]
      ext d
      rw [powerSeries_subst_coeff_eq_sum _ (by simp) d]
      by_cases hd : d = 0
      · subst hd; simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
      · rw [MvPowerSeries.coeff_one, ite_eq_right hd]
        refine Finset.sum_eq_zero fun m _ => ?_
        cases m with
        | zero => simp [MvPowerSeries.coeff_one, hd]
        | succ m' => simp
    | succ m ih =>
      have hcast : (((m : ℤ) + 1 : ℤ) : ℚ) • logVar k j =
          ((m : ℤ) : ℚ) • logVar k j + logVar k j := by
        push_cast; rw [add_smul, one_smul]
      have h0 : MvPowerSeries.constantCoeff (((m : ℤ) : ℚ) • logVar k j) = 0 := by
        rw [mvPowerSeries_constantCoeff_smul, logVar_constantCoeff, mul_zero]
      rw [hcast, mvPowerSeries_exp_subst_add h0 (logVar_constantCoeff k j), ih, exp_subst_logVar]
      have hunit : (1 + MvPowerSeries.X j : S) = (laurentUnit k j : S) := rfl
      rw [hunit, ← Units.val_mul, zpow_add_one]
    | pred m ih =>
      have hcast : ((-(m : ℤ) : ℤ) : ℚ) • logVar k j =
          ((-(m : ℤ) - 1 : ℤ) : ℚ) • logVar k j + logVar k j := by
        push_cast; rw [sub_smul, one_smul]; abel
      have h0 : MvPowerSeries.constantCoeff (((-(m : ℤ) - 1 : ℤ) : ℚ) • logVar k j) =
        0 := by
        rw [mvPowerSeries_constantCoeff_smul, logVar_constantCoeff, mul_zero]
      have hmul := mvPowerSeries_exp_subst_add h0 (logVar_constantCoeff k j)
      rw [← hcast, ih, exp_subst_logVar] at hmul
      have hunit : (1 + MvPowerSeries.X j : S) = (laurentUnit k j : S) := rfl
      rw [hunit] at hmul
      have hstep : (PowerSeries.exp ℚ).subst (((-(m : ℤ) - 1 : ℤ) : ℚ) • logVar k j) *
          (laurentUnit k j : S) * ((laurentUnit k j)⁻¹ : Sˣ) =
          ((laurentUnit k j ^ (-(m : ℤ)) : Sˣ) : S) * ((laurentUnit k j)⁻¹ : Sˣ) := by
        rw [← hmul]
      rw [mul_assoc, Units.mul_inv, mul_one] at hstep
      rw [hstep, ← Units.val_mul]
      congr 1
      rw [← zpow_neg_one, ← zpow_add]
      congr 1
  have h1 : laurentToMvPowerSeries k (AddMonoidAlgebra.single γ 1) =
      ∏ j : Fin k, ((laurentUnit k j ^ (γ j) : Sˣ) : S) := by
    simp [laurentToMvPowerSeries]
  rw [h1]
  have hprod : ∀ s : Finset (Fin k),
      ∏ j ∈ s, ((laurentUnit k j ^ (γ j) : Sˣ) : S) =
      (PowerSeries.exp ℚ).subst (∑ j ∈ s, (γ j : ℚ) • logVar k j) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      ext d
      rw [powerSeries_subst_coeff_eq_sum _ (by simp) d]
      by_cases hd : d = 0
      · subst hd; simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
      · rw [MvPowerSeries.coeff_one, ite_eq_right hd]
        refine (Finset.sum_eq_zero fun m _ => ?_).symm
        cases m with
        | zero => simp [MvPowerSeries.coeff_one, hd]
        | succ m' => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, ← hexp_zsmul a (γ a)]
      symm
      have h0a : MvPowerSeries.constantCoeff ((γ a : ℚ) • logVar k a) = 0 := by
        rw [mvPowerSeries_constantCoeff_smul, logVar_constantCoeff, mul_zero]
      have h0s : MvPowerSeries.constantCoeff (∑ j ∈ s, (γ j : ℚ) • logVar k j) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => by
          rw [mvPowerSeries_constantCoeff_smul, logVar_constantCoeff, mul_zero]
      exact mvPowerSeries_exp_subst_add h0a h0s
  exact hprod Finset.univ

private lemma logVar_coeff_single_one {k : ℕ} (j p : Fin k) :
    MvPowerSeries.coeff (Finsupp.single p 1) (logVar k j) = if j = p then 1 else 0 := by
  rw [logVar, powerSeries_subst_coeff_eq_sum _ (by simp)]
  rw [Finsupp.degree_single, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [PowerSeries.coeff_log, ↓reduceIte, zero_mul, zero_add, one_ne_zero,
    Nat.cast_one, div_one, pow_one, MvPowerSeries.coeff_X]
  by_cases hjp : j = p
  · subst hjp; simp
  · rw [ite_eq_right hjp, ite_eq_right]
    · simp
    · intro h; exact hjp ((Finsupp.single_left_inj (by omega)).mp h).symm

private lemma logVar_coeff_single_two {k : ℕ} (j p : Fin k) :
    MvPowerSeries.coeff (Finsupp.single p 2) (logVar k j) =
      if j = p then -(1 / 2 : ℚ) else 0 := by
  let S := MvPowerSeries (Fin k) ℚ
  rw [logVar, powerSeries_subst_coeff_eq_sum _ (by simp)]
  rw [Finsupp.degree_single, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hX2 : MvPowerSeries.coeff (Finsupp.single p 2) ((MvPowerSeries.X j : S) ^ 2) =
      if j = p then 1 else 0 := by
    rw [sq, MvPowerSeries.coeff_mul]
    by_cases hjp : j = p
    · subst hjp
      rw [Finset.sum_eq_single (Finsupp.single j 1, Finsupp.single j 1)]
      · simp [MvPowerSeries.coeff_X]
      · intro x hx hne
        by_cases hx1 : x.1 = Finsupp.single j 1
        · rw [Finset.mem_antidiagonal, hx1] at hx
          have hx2 : x.2 = Finsupp.single j 1 := by
            ext i; have := congrArg (fun g : Fin k →₀ ℕ => g i) hx
            simp only [Finsupp.add_apply, Finsupp.single_apply] at this ⊢
            split_ifs at this ⊢ <;> omega
          exact absurd (Prod.ext hx1 hx2) hne
        · rw [MvPowerSeries.coeff_X, ite_eq_right hx1, zero_mul]
      · intro hmem
        exfalso; apply hmem
        rw [Finset.mem_antidiagonal, ← Finsupp.single_add]
    · refine (Finset.sum_eq_zero fun x hx => ?_).trans (ite_eq_right hjp).symm
      by_cases hx1 : x.1 = Finsupp.single j 1
      · rw [Finset.mem_antidiagonal, hx1] at hx
        by_cases hx2 : x.2 = Finsupp.single j 1
        · rw [hx2, ← Finsupp.single_add] at hx
          have := congrArg (fun g : Fin k →₀ ℕ => g j) hx
          simp [hjp] at this
        · rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, ite_eq_right hx2, mul_zero]
      · rw [MvPowerSeries.coeff_X, ite_eq_right hx1, zero_mul]
  have hX1 : MvPowerSeries.coeff (Finsupp.single p 2) (MvPowerSeries.X j : S) = 0 := by
    rw [MvPowerSeries.coeff_X, ite_eq_right]
    intro heq
    have := congrArg (fun g : Fin k →₀ ℕ => g j) heq
    simp only [Finsupp.single_apply, ↓reduceIte] at this
    split_ifs at this
    omega
  simp only [PowerSeries.coeff_log, ↓reduceIte, zero_mul, zero_add, one_ne_zero,
    OfNat.ofNat_ne_zero, pow_one, hX1, mul_zero, add_zero, hX2]
  split_ifs <;> norm_num

private lemma logVar_coeff_pair {k : ℕ} (j p q : Fin k) (hpq : p ≠ q) :
    MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) (logVar k j) = 0 := by
  let S := MvPowerSeries (Fin k) ℚ
  rw [logVar, powerSeries_subst_coeff_eq_sum _ (by simp)]
  have hdeg : (Finsupp.single p (1 : ℕ) + Finsupp.single q 1).degree = 2 := by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hX1 : MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1)
      (MvPowerSeries.X j : S) = 0 := by
    rw [MvPowerSeries.coeff_X, ite_eq_right]
    intro heq
    have := congrArg Finsupp.degree heq
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single] at this
    omega
  have hX2 : MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1)
      ((MvPowerSeries.X j : S) ^ 2) = 0 := by
    rw [sq, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hx1 : x.1 = Finsupp.single j 1
    · by_cases hx2 : x.2 = Finsupp.single j 1
      · rw [Finset.mem_antidiagonal, hx1, hx2, ← Finsupp.single_add] at hx
        have := congrArg (fun g : Fin k →₀ ℕ => g j) hx
        simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at this
        by_cases hjp : p = j
        · subst hjp; simp [hpq.symm] at this
        · by_cases hjq : q = j
          · subst hjq; simp [hpq] at this
          · simp [hjp, hjq] at this
      · rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, ite_eq_right hx2, mul_zero]
    · rw [MvPowerSeries.coeff_X, ite_eq_right hx1, zero_mul]
  simp [PowerSeries.coeff_log, hX1, hX2]

private lemma mvPowerSeries_mul_coeff_single_one {k : ℕ} {a b : MvPowerSeries (Fin k) ℚ}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0)
    (p : Fin k) : MvPowerSeries.coeff (Finsupp.single p 1) (a * b) = 0 := by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = 1 := by
    have : (Finsupp.single p (1 : ℕ)).degree = 1 := Finsupp.degree_single p 1
    rw [← this, ← hx, map_add]
  have hzero_of_deg0 : ∀ d : Fin k →₀ ℕ, d.degree = 0 → d = 0 := by
    intro d hd
    ext i
    have hsum : ∑ j ∈ d.support, d j = 0 := hd
    by_cases hi : i ∈ d.support
    · exact (Finset.sum_eq_zero_iff.mp hsum) i hi
    · exact Finsupp.notMem_support_iff.mp hi
  by_cases h1 : x.1.degree = 0
  · rw [hzero_of_deg0 x.1 h1, MvPowerSeries.coeff_zero_eq_constantCoeff, ha, zero_mul]
  · rw [hzero_of_deg0 x.2 (by omega), MvPowerSeries.coeff_zero_eq_constantCoeff, hb, mul_zero]

private lemma mvPowerSeries_mul_coeff_single_two {k : ℕ} {a b : MvPowerSeries (Fin k) ℚ}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0)
    (p : Fin k) :
    MvPowerSeries.coeff (Finsupp.single p 2) (a * b) =
      MvPowerSeries.coeff (Finsupp.single p 1) a *
        MvPowerSeries.coeff (Finsupp.single p 1) b := by
  rw [MvPowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (Finsupp.single p 1, Finsupp.single p 1)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 = 0
    · rw [hx1, MvPowerSeries.coeff_zero_eq_constantCoeff, ha, zero_mul]
    · by_cases hx2 : x.2 = 0
      · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, hb, mul_zero]
      · exfalso; apply hne
        have hdeg : x.1.degree + x.2.degree = 2 := by
          have : (Finsupp.single p (2 : ℕ)).degree = 2 := Finsupp.degree_single p 2
          rw [← this, ← hx, map_add]
        have hpos : ∀ d : Fin k →₀ ℕ, d ≠ 0 → 0 < d.degree := by
          intro d hd
          by_contra h0
          have hsum : ∑ j ∈ d.support, d j = 0 := by change d.degree = 0; omega
          apply hd; ext i
          by_cases hi : i ∈ d.support
          · exact (Finset.sum_eq_zero_iff.mp hsum) i hi
          · exact Finsupp.notMem_support_iff.mp hi
        have hd1 : x.1.degree = 1 := by have := hpos x.1 hx1; have := hpos x.2 hx2; omega
        have hsupp : ∀ i, i ≠ p → x.1 i = 0 ∧ x.2 i = 0 := by
          intro i hip
          have := congrArg (fun g : Fin k →₀ ℕ => g i) hx
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hip.symm] at this
          omega
        have hp_eq : x.1 p + x.2 p = 2 := by
          have := congrArg (fun g : Fin k →₀ ℕ => g p) hx
          simpa using this
        have hx1p : x.1 p = 1 := by
          have : x.1.degree = x.1 p := by
            change ∑ i ∈ x.1.support, x.1 i = x.1 p
            by_cases hp : p ∈ x.1.support
            · rw [Finset.sum_eq_single p]
              · intro i _ hip; exact (hsupp i hip).1
              · intro hm; exact absurd hp hm
            · rw [Finsupp.notMem_support_iff.mp hp]
              exact Finset.sum_eq_zero fun i _ =>
                if hip : i = p then hip ▸ Finsupp.notMem_support_iff.mp hp
                else (hsupp i hip).1
          omega
        have hx2p : x.2 p = 1 := by omega
        apply Prod.ext <;> ext i
        · by_cases hi : i = p
          · subst hi; simpa using hx1p
          · simp [hi, (hsupp i hi).1]
        · by_cases hi : i = p
          · subst hi; simpa using hx2p
          · simp [hi, (hsupp i hi).2]
  · intro hmem
    exfalso; apply hmem
    rw [Finset.mem_antidiagonal, ← Finsupp.single_add]

private lemma mvPowerSeries_mul_coeff_pair {k : ℕ} {a b : MvPowerSeries (Fin k) ℚ}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0)
    {p q : Fin k} (hpq : p ≠ q) :
    MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) (a * b) =
      MvPowerSeries.coeff (Finsupp.single p 1) a * MvPowerSeries.coeff (Finsupp.single q 1) b +
      MvPowerSeries.coeff (Finsupp.single q 1) a * MvPowerSeries.coeff (Finsupp.single p 1) b := by
  rw [MvPowerSeries.coeff_mul]
  let s2 : Finset ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) :=
    {(Finsupp.single p 1, Finsupp.single q 1), (Finsupp.single q 1, Finsupp.single p 1)}
  have hsub : s2 ⊆ Finset.antidiagonal (Finsupp.single p 1 + Finsupp.single q 1) := by
    intro x hx
    simp only [s2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_antidiagonal.mpr rfl
    · exact Finset.mem_antidiagonal.mpr (add_comm _ _)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair]
    intro heq
    have := congrArg (fun z : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) => z.1 p) heq
    simp [hpq.symm] at this
  · intro x hx hnot
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 = 0
    · rw [hx1, MvPowerSeries.coeff_zero_eq_constantCoeff, ha, zero_mul]
    · by_cases hx2 : x.2 = 0
      · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, hb, mul_zero]
      · exfalso; apply hnot
        have hsupp : ∀ i, i ≠ p → i ≠ q → x.1 i = 0 ∧ x.2 i = 0 := by
          intro i hip hiq
          have := congrArg (fun g : Fin k →₀ ℕ => g i) hx
          simp [hip.symm, hiq.symm] at this
          omega
        have hp_eq : x.1 p + x.2 p = 1 := by
          have := congrArg (fun g : Fin k →₀ ℕ => g p) hx
          simp [hpq.symm] at this
          exact this
        have hq_eq : x.1 q + x.2 q = 1 := by
          have := congrArg (fun g : Fin k →₀ ℕ => g q) hx
          simp [hpq] at this
          exact this
        simp only [s2, Finset.mem_insert, Finset.mem_singleton]
        by_cases hp1 : x.1 p = 1
        · have hq1 : x.1 q = 0 := by
            by_contra hq1'
            have hq1_eq : x.1 q = 1 := by omega
            apply hx2; ext i
            by_cases hip : i = p
            · subst hip; simp; omega
            · by_cases hiq : i = q
              · subst hiq; simp; omega
              · simp [(hsupp i hip hiq).2]
          left; apply Prod.ext <;> ext i
          · by_cases hip : i = p
            · subst hip; simpa using hp1
            · by_cases hiq : i = q
              · subst hiq; simp [hpq.symm, hq1]
              · simp [hip, (hsupp i hip hiq).1]
          · by_cases hiq : i = q
            · subst hiq; simp; omega
            · by_cases hip : i = p
              · subst hip; simp [hpq]; omega
              · simp [hiq, (hsupp i hip hiq).2]
        · have hp1' : x.1 p = 0 := by omega
          have hq1 : x.1 q = 1 := by
            by_contra hq1'
            have hq1_0 : x.1 q = 0 := by omega
            apply hx1; ext i
            by_cases hip : i = p
            · subst hip; exact hp1'
            · by_cases hiq : i = q
              · subst hiq; exact hq1_0
              · exact (hsupp i hip hiq).1
          right; apply Prod.ext <;> ext i
          · by_cases hiq : i = q
            · subst hiq; simpa using hq1
            · by_cases hip : i = p
              · subst hip; simp [hpq, hp1']
              · simp [hiq, (hsupp i hip hiq).1]
          · by_cases hip : i = p
            · subst hip; simp; omega
            · by_cases hiq : i = q
              · subst hiq; simp [hpq.symm]; omega
              · simp [hip, (hsupp i hip hiq).2]

private lemma exists_lattice_identity {k : ℕ} (e : Fin 5 → Fin k → ℝ)
    (C : Matrix (Fin k) (Fin k) ℚ) (hC_symm : C.IsSymm)
    (hC_tensor : ∀ i : Fin 5,
      ∑ p : Fin k, ∑ q : Fin k, C p q • (e i p ⊗ₜ[ℚ] e i q) = (0 : ℝ ⊗[ℚ] ℝ)) :
    ∃ ν : (Fin k → ℤ) →₀ ℚ,
      (∑ γ ∈ ν.support, ν γ = 0) ∧
      (∀ p : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) = 0) ∧
      (∀ p q : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) * (γ q : ℚ) = C p q) ∧
      (∀ (i : Fin 5) (t : ℝ),
        ∑ γ ∈ ν.support.filter (fun γ => ∑ p : Fin k, (γ p : ℝ) * e i p = t), ν γ =
          0) := by
  let R := AddMonoidAlgebra ℚ (Fin k → ℤ)
  let S := MvPowerSeries (Fin k) ℚ
  let φ : R →ₐ[ℚ] S := laurentToMvPowerSeries k
  let : Algebra R S := φ.toAlgebra
  have : Module.Flat R S := laurentToMvPowerSeries_flat k
  let Λ : Fin 5 → Set (Fin k → ℤ) := fun i => {h | ∑ p : Fin k, (h p : ℝ) * e i p = 0}
  let J : Fin 5 → Ideal R := fun i =>
    Ideal.span {r : R | ∃ h ∈ Λ i, r = AddMonoidAlgebra.single h 1 - 1}
  let L : Fin k → S := logVar k
  have hℓ_const : ∀ γ : Fin k → ℤ,
      MvPowerSeries.constantCoeff (∑ j : Fin k, (γ j : ℚ) • L j) = 0 := fun γ => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [mvPowerSeries_constantCoeff_smul, logVar_constantCoeff, mul_zero]
  have hlin_in_J : ∀ (i : Fin 5) (h : Fin k → ℤ), h ∈ Λ i →
      (∑ j : Fin k, (h j : ℚ) • L j) ∈ (J i).map φ.toRingHom := by
    intro i h hh
    have hmem : φ (AddMonoidAlgebra.single h 1 - 1) ∈ (J i).map φ.toRingHom :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨h, hh, rfl⟩)
    rw [map_sub, map_one, laurentToMvPowerSeries_single_eq_exp] at hmem
    obtain ⟨u, hu⟩ := mvPowerSeries_exp_sub_one_eq_mul_unit (hℓ_const h)
    rw [hu] at hmem
    have := Ideal.mul_mem_right ((u⁻¹ : Sˣ) : S) _ hmem
    rwa [mul_assoc, Units.mul_inv, mul_one] at this
  let F : S := (1 / 2 : ℚ) • ∑ p : Fin k, ∑ q : Fin k, C p q • (L p * L q)
  have hF_in_Ji : ∀ i : Fin 5, F ∈ (J i).map φ.toRingHom := by
    intro i
    let ev_i : (Fin k → ℚ) →ₗ[ℚ] ℝ :=
      { toFun := fun v => ∑ p : Fin k, (v p : ℝ) * e i p
        map_add' := fun u v => by
          simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, RingHom.id_apply, Rat.smul_def,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring }
    let V : Submodule ℚ (Fin k → ℚ) := LinearMap.ker ev_i
    obtain ⟨K, hVK⟩ := Submodule.exists_isCompl V
    let std : Fin k → (Fin k → ℚ) := fun p => Pi.single p 1
    have hev_std : ∀ p : Fin k, ev_i (std p) = e i p := by
      intro p
      change ∑ q : Fin k, ((Pi.single p (1 : ℚ) : Fin k → ℚ) q : ℝ) * e i q = e i p
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hsplit_ex : ∀ p : Fin k, ∃ v : V, ∃ u : K, (v : Fin k → ℚ) + (u : Fin k →
      ℚ) = std p := by
      intro p
      have hmem : std p ∈ V ⊔ K := hVK.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨v, hv, u, hu, hvu⟩ := Submodule.mem_sup.mp hmem
      exact ⟨⟨v, hv⟩, ⟨u, hu⟩, hvu⟩
    choose vStd uStd hvuStd using hsplit_ex
    have hK_inj : Function.Injective (ev_i.comp K.subtype) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro ⟨x, hxK⟩ hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype] at hx
      have hxV : x ∈ V := LinearMap.mem_ker.mpr hx
      have h0 : x = 0 := (Submodule.disjoint_def.mp hVK.disjoint) x hxV hxK
      exact Subtype.ext h0
    let tK : K ⊗[ℚ] K :=
      ∑ p : Fin k, ∑ q : Fin k, C p q • (uStd p ⊗ₜ[ℚ] uStd q)
    have htK_zero : tK = 0 := by
      have hmap_inj : Function.Injective
          (TensorProduct.map (ev_i.comp K.subtype) (ev_i.comp K.subtype)) := by
        have h1 : TensorProduct.map (ev_i.comp K.subtype) (ev_i.comp K.subtype) =
            (LinearMap.lTensor ℝ (ev_i.comp K.subtype)).comp
              (LinearMap.rTensor K (ev_i.comp K.subtype)) := by
          ext a b; rfl
        rw [h1]
        exact (Module.Flat.lTensor_preserves_injective_linearMap _ hK_inj).comp
          (Module.Flat.rTensor_preserves_injective_linearMap _ hK_inj)
      apply hmap_inj
      rw [map_zero, map_sum]
      simp_rw [map_sum, map_smul, TensorProduct.map_tmul, LinearMap.comp_apply,
        Submodule.coe_subtype]
      have heq : ∀ p : Fin k, ev_i (uStd p : Fin k → ℚ) = e i p := by
        intro p
        have h1 := congrArg ev_i (hvuStd p)
        rw [map_add, LinearMap.mem_ker.mp (vStd p).2, zero_add, hev_std] at h1
        exact h1
      simp_rw [heq]
      exact hC_tensor i
    let linL : (Fin k → ℚ) →ₗ[ℚ] S :=
      { toFun := fun v => ∑ a : Fin k, v a • L a
        map_add' := fun u v => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hlinL_V : ∀ v : V, linL (v : Fin k → ℚ) ∈ (J i).map φ.toRingHom := by
      intro ⟨v, hv⟩
      let D : ℕ := ∏ p : Fin k, (v p).den
      have hD_pos : 0 < D := Finset.prod_pos fun p _ => (v p).pos
      have hD_ne : (D : ℚ) ≠ 0 := by positivity
      let h : Fin k → ℤ := fun p => (v p).num * (D / (v p).den : ℕ)
      have hh_eq : ∀ p : Fin k, (h p : ℚ) = (D : ℚ) * v p := by
        intro p
        have hdvd : (v p).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
        have hden_ne : ((v p).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v p).den_nz
        dsimp only [h]
        rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
        calc
          ((v p).num : ℚ) * ((D : ℚ) / ((v p).den : ℚ))
              = (D : ℚ) * (((v p).num : ℚ) / ((v p).den : ℚ)) := by ring
          _ = (D : ℚ) * v p := by rw [Rat.num_div_den]
      have hh_mem : h ∈ Λ i := by
        show ∑ p : Fin k, (h p : ℝ) * e i p = 0
        have h1 : ∀ p : Fin k, (h p : ℝ) = (D : ℝ) * (v p : ℝ) := by
          intro p; exact_mod_cast hh_eq p
        simp_rw [h1, mul_assoc, ← Finset.mul_sum]
        have hv0 : ∑ p : Fin k, (v p : ℝ) * e i p = 0 := LinearMap.mem_ker.mp hv
        rw [hv0, mul_zero]
      have hmem := hlin_in_J i h hh_mem
      have hsc : (∑ p : Fin k, (h p : ℚ) • L p) = (D : ℚ) • linL v := by
        change (∑ p : Fin k, (h p : ℚ) • L p) = (D : ℚ) • ∑ p : Fin k, v p • L p
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [hh_eq p, mul_smul]
      rw [hsc] at hmem
      have hinv := Ideal.mul_mem_left _ (MvPowerSeries.C ((D : ℚ)⁻¹)) hmem
      have hC_smul : ∀ (q : ℚ) (s : S), MvPowerSeries.C q * s = q • s := fun q s => by
        ext d
        rw [MvPowerSeries.coeff_C_mul, map_smul, smul_eq_mul]
      have hcancel : MvPowerSeries.C ((D : ℚ)⁻¹) * ((D : ℚ) • linL v) = linL v := by
        rw [hC_smul, smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
      rwa [hcancel] at hinv
    let bilL : (Fin k → ℚ) ⊗[ℚ] (Fin k → ℚ) →ₗ[ℚ] S :=
      TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun y => linL x * linL y
              map_add' := fun y1 y2 => by rw [map_add, mul_add]
              map_smul' := fun r y => by simp [map_smul] }
          map_add' := fun x1 x2 => by ext y; simp [map_add, add_mul]
          map_smul' := fun r x => by ext y; simp [map_smul] }
    have hK_zero_S : ∑ p : Fin k, ∑ q : Fin k,
        C p q • (linL (uStd p : Fin k → ℚ) * linL (uStd q : Fin k → ℚ)) = 0 := by
      have hmap := congrArg (bilL.comp (TensorProduct.map K.subtype K.subtype)) htK_zero
      rw [map_zero] at hmap
      simpa [tK, bilL, map_sum, map_smul] using hmap
    have hdecomp : ∑ p : Fin k, ∑ q : Fin k, C p q • (L p * L q) =
        (∑ p : Fin k, ∑ q : Fin k,
          C p q • (linL (vStd p : Fin k → ℚ) * L q)) +
        (∑ p : Fin k, ∑ q : Fin k,
          C p q • (linL (uStd p : Fin k → ℚ) * linL (vStd q : Fin k → ℚ))) := by
      have hL_std : ∀ p : Fin k, linL (std p) = L p := by
        intro p
        change ∑ a : Fin k, (Pi.single p (1 : ℚ) : Fin k → ℚ) a • L a = L p
        rw [Finset.sum_eq_single p]
        · simp
        · intro a _ hap; simp [Pi.single_eq_of_ne hap]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hterm : ∀ p q : Fin k,
          L p * L q = linL (vStd p : Fin k → ℚ) * L q +
            linL (uStd p : Fin k → ℚ) * linL (vStd q : Fin k → ℚ) +
            linL (uStd p : Fin k → ℚ) * linL (uStd q : Fin k → ℚ) := by
        intro p q
        have hp : L p = linL (vStd p : Fin k → ℚ) + linL (uStd p : Fin k → ℚ) := by
          rw [← map_add, hvuStd p, hL_std]
        have hq : L q = linL (vStd q : Fin k → ℚ) + linL (uStd q : Fin k → ℚ) := by
          rw [← map_add, hvuStd q, hL_std]
        calc
          L p * L q = (linL (vStd p : Fin k → ℚ) + linL (uStd p : Fin k → ℚ)) *
              L q := by rw [← hp]
          _ = linL (vStd p : Fin k → ℚ) * L q +
              linL (uStd p : Fin k → ℚ) *
                (linL (vStd q : Fin k → ℚ) + linL (uStd q : Fin k → ℚ)) := by
            rw [add_mul, ← hq]
          _ = _ := by ring
      simp_rw [hterm, smul_add, Finset.sum_add_distrib, hK_zero_S, add_zero]
    have hC_smul : ∀ (q : ℚ) (s : S), q • s = MvPowerSeries.C q * s := fun q s => by
      ext d
      rw [MvPowerSeries.coeff_C_mul, map_smul, smul_eq_mul]
    have hmem_sum : ∑ p : Fin k, ∑ q : Fin k, C p q • (L p *
      L q) ∈ (J i).map φ.toRingHom := by
      rw [hdecomp]
      refine Ideal.add_mem _ (Ideal.sum_mem _ fun p _ => Ideal.sum_mem _ fun q _ => ?_)
        (Ideal.sum_mem _ fun p _ => Ideal.sum_mem _ fun q _ => ?_)
      · rw [hC_smul]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (hlinL_V (vStd p)))
      · rw [hC_smul]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hlinL_V (vStd q)))
    have hsmul_eq : F = MvPowerSeries.C (1 / 2 : ℚ) *
        ∑ p : Fin k, ∑ q : Fin k, C p q • (L p * L q) := hC_smul _ _
    rw [hsmul_eq]
    exact Ideal.mul_mem_left _ _ hmem_sum
  have hF_in_I : F ∈ (⨅ i : Fin 5, J i).map φ.toRingHom := by
    rw [show φ.toRingHom = algebraMap R S from rfl, flat_map_iInf]
    exact Ideal.mem_iInf.mpr hF_in_Ji
  have hlift : ∃ f : R, f ∈ ⨅ i : Fin 5, J i ∧
      ∀ d : Fin k →₀ ℕ, d.degree < 3 → MvPowerSeries.coeff d (φ f) =
        MvPowerSeries.coeff d F := by
    have hgen : ∀ s ∈ (⨅ i : Fin 5, J i).map φ.toRingHom,
        ∃ f : R, f ∈ ⨅ i : Fin 5, J i ∧
          ∀ d : Fin k →₀ ℕ, d.degree < 3 →
            MvPowerSeries.coeff d (φ f) = MvPowerSeries.coeff d s := by
      intro s hs
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
      · rintro _ ⟨r, hr, rfl⟩
        exact ⟨r, hr, fun _ _ => rfl⟩
      · exact ⟨0, Ideal.zero_mem _, fun _ _ => by simp⟩
      · intro x y _ _ ⟨fx, hfx, hdx⟩ ⟨fy, hfy, hdy⟩
        exact ⟨fx + fy, Ideal.add_mem _ hfx hfy, fun d hd => by
          simp [map_add, hdx d hd, hdy d hd]⟩
      · intro a x _ ⟨fx, hfx, hdx⟩
        let p : MvPolynomial (Fin k) ℚ := MvPowerSeries.truncTotal 3 a
        refine ⟨polyToLaurent k p * fx, Ideal.mul_mem_left _ _ hfx, fun d hd => ?_⟩
        have hcomp_p : φ (polyToLaurent k p) = MvPolynomial.coeToMvPowerSeries.algHom ℚ p :=
          congrArg (fun g : MvPolynomial (Fin k) ℚ →ₐ[ℚ] S => g p)
            (laurentToMvPowerSeries_comp_polyToLaurent k)
        rw [map_mul, hcomp_p, MvPowerSeries.coeff_mul, smul_eq_mul, MvPowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mem_antidiagonal] at hy
        have hd1 : y.1.degree < 3 := by
          have : y.1.degree + y.2.degree = d.degree := by rw [← hy, map_add]
          omega
        have hd2 : y.2.degree < 3 := by
          have : y.1.degree + y.2.degree = d.degree := by rw [← hy, map_add]
          omega
        rw [MvPolynomial.coeToMvPowerSeries.algHom_apply]
        simp only [Algebra.algebraMap_self, MvPowerSeries.map_id, RingHom.id_apply,
          MvPolynomial.coeff_coe]
        dsimp only [p]
        rw [MvPowerSeries.coeff_truncTotal, hdx y.2 hd2]
        simp [hd1]
    exact hgen F hF_in_I
  obtain ⟨f, hf_I, hf_coeff⟩ := hlift
  have hphi_c0 : ∀ γ : Fin k → ℤ, MvPowerSeries.coeff 0 (φ (AddMonoidAlgebra.single γ 1)) =
    1 := by
    intro γ
    rw [laurentToMvPowerSeries_single_eq_exp, powerSeries_subst_coeff_eq_sum _ (hℓ_const γ)]
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  have hphi_c1 : ∀ (γ : Fin k → ℤ) (p : Fin k),
      MvPowerSeries.coeff (Finsupp.single p 1) (φ (AddMonoidAlgebra.single γ 1)) =
        (γ p : ℚ) := by
    intro γ p
    rw [laurentToMvPowerSeries_single_eq_exp, powerSeries_subst_coeff_eq_sum _ (hℓ_const γ)]
    rw [Finsupp.degree_single, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul, Nat.factorial_one, pow_one,
      MvPowerSeries.coeff_one, Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte,
      zero_add, map_sum, map_smul, smul_eq_mul]
    simp [L, logVar_coeff_single_one]
  have hphi_c2 : ∀ (γ : Fin k → ℤ) (p : Fin k),
      MvPowerSeries.coeff (Finsupp.single p 2) (φ (AddMonoidAlgebra.single γ 1)) =
        -(1 / 2 : ℚ) * (γ p : ℚ) + (1 / 2 : ℚ) * (γ p : ℚ) ^ 2 := by
    intro γ p
    rw [laurentToMvPowerSeries_single_eq_exp, powerSeries_subst_coeff_eq_sum _ (hℓ_const γ)]
    rw [Finsupp.degree_single, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    set ℓ : S := ∑ j : Fin k, (γ j : ℚ) • L j
    have hℓ0 : MvPowerSeries.constantCoeff ℓ = 0 := hℓ_const γ
    have hℓ1 : MvPowerSeries.coeff (Finsupp.single p 1) ℓ = (γ p : ℚ) := by
      simp [ℓ, map_sum, map_smul, L, logVar_coeff_single_one]
    have hℓ2 : MvPowerSeries.coeff (Finsupp.single p 2) ℓ = -(1 / 2 : ℚ) * (γ p : ℚ) := by
      simp [ℓ, map_sum, map_smul, L, logVar_coeff_single_two, mul_comm]
    have hℓsq : MvPowerSeries.coeff (Finsupp.single p 2) (ℓ ^ 2) = (γ p : ℚ) ^ 2 := by
      rw [sq, mvPowerSeries_mul_coeff_single_two hℓ0 hℓ0 p, hℓ1, sq]
    simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one, pow_zero, pow_one, one_mul, MvPowerSeries.coeff_one, Finsupp.single_eq_zero,
      OfNat.ofNat_ne_zero, ↓reduceIte, zero_add, hℓ2, hℓsq]
  have hphi_c11 : ∀ (γ : Fin k → ℤ) (p q : Fin k), p ≠ q →
      MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1)
        (φ (AddMonoidAlgebra.single γ 1)) = (γ p : ℚ) * (γ q : ℚ) := by
    intro γ p q hpq
    rw [laurentToMvPowerSeries_single_eq_exp, powerSeries_subst_coeff_eq_sum _ (hℓ_const γ)]
    have hdeg : (Finsupp.single p (1 : ℕ) + Finsupp.single q 1).degree = 2 := by
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    set ℓ : S := ∑ j : Fin k, (γ j : ℚ) • L j
    have hℓ0 : MvPowerSeries.constantCoeff ℓ = 0 := hℓ_const γ
    have hℓ1 : ∀ r : Fin k, MvPowerSeries.coeff (Finsupp.single r 1) ℓ = (γ r : ℚ) := by
      intro r; simp [ℓ, map_sum, map_smul, L, logVar_coeff_single_one]
    have hℓ11 : MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) ℓ = 0 := by
      simp [ℓ, map_sum, map_smul, L, logVar_coeff_pair _ _ _ hpq]
    have hℓsq : MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) (ℓ ^ 2) =
        2 * ((γ p : ℚ) * (γ q : ℚ)) := by
      rw [sq, mvPowerSeries_mul_coeff_pair hℓ0 hℓ0 hpq, hℓ1 p, hℓ1 q]; ring
    have hne0 : Finsupp.single p (1 : ℕ) + Finsupp.single q 1 ≠ 0 := by
      intro h; have := congrArg (fun g : Fin k →₀ ℕ => g p) h
      simp [Finsupp.single_apply] at this
    simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one, pow_zero, pow_one, one_mul, MvPowerSeries.coeff_one, ite_eq_right hne0, zero_add,
      hℓ11, hℓsq]
    ring
  have hf_sum : f = ∑ γ ∈ f.coeff.support, AddMonoidAlgebra.single γ (f.coeff γ) := by
    ext γ
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single]
    by_cases hγ : γ ∈ f.coeff.support
    · rw [Finset.sum_eq_single γ]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact absurd hγ hm
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hγ
      · intro b hb; simp [show γ ≠ b from fun h => hγ (h ▸ hb)]
  have hphif : ∀ d : Fin k →₀ ℕ,
      MvPowerSeries.coeff d (φ f) =
        ∑ γ ∈ f.coeff.support,
          f.coeff γ * MvPowerSeries.coeff d (φ (AddMonoidAlgebra.single γ 1)) := by
    intro d
    conv_lhs => rw [hf_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have h1 : AddMonoidAlgebra.single γ (f.coeff γ) =
        f.coeff γ • AddMonoidAlgebra.single γ (1 : ℚ) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, smul_eq_mul]
  refine ⟨f.coeff, ?_, ?_, ?_, ?_⟩
  · have h0 := hf_coeff 0 (by simp)
    rw [hphif] at h0
    simp only [hphi_c0, mul_one] at h0
    have hF0 : MvPowerSeries.coeff 0 F = 0 := by
      dsimp only [F]
      simp only [map_smul, map_sum, smul_eq_mul]
      rw [Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_, mul_zero]
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, logVar_constantCoeff,
        zero_mul, mul_zero]
    linarith
  · intro p
    have h1 := hf_coeff (Finsupp.single p 1) (by rw [Finsupp.degree_single]; omega)
    rw [hphif] at h1
    simp only [hphi_c1] at h1
    have hF1 : MvPowerSeries.coeff (Finsupp.single p 1) F = 0 := by
      dsimp only [F]
      simp only [map_smul, map_sum, smul_eq_mul]
      rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_, mul_zero]
      rw [mvPowerSeries_mul_coeff_single_one (logVar_constantCoeff k a)
        (logVar_constantCoeff k b) p, mul_zero]
    linarith
  · intro p q
    by_cases hpq : p = q
    · subst hpq
      have h1 := hf_coeff (Finsupp.single p 1) (by rw [Finsupp.degree_single]; omega)
      rw [hphif] at h1
      simp only [hphi_c1] at h1
      have hF1 : MvPowerSeries.coeff (Finsupp.single p 1) F = 0 := by
        dsimp only [F]
        simp only [map_smul, map_sum, smul_eq_mul]
        rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_, mul_zero]
        rw [mvPowerSeries_mul_coeff_single_one (logVar_constantCoeff k a)
          (logVar_constantCoeff k b) p, mul_zero]
      have hsum1 : ∑ γ ∈ f.coeff.support, f.coeff γ * (γ p : ℚ) = 0 := by linarith
      have h2 := hf_coeff (Finsupp.single p 2) (by rw [Finsupp.degree_single]; omega)
      rw [hphif] at h2
      simp only [hphi_c2, mul_add, Finset.sum_add_distrib] at h2
      have hF2 : MvPowerSeries.coeff (Finsupp.single p 2) F = (1 / 2 : ℚ) * C p p := by
        dsimp only [F]
        simp only [map_smul, map_sum, smul_eq_mul]
        congr 1
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single p]
          · rw [mvPowerSeries_mul_coeff_single_two (logVar_constantCoeff k p)
              (logVar_constantCoeff k p) p, logVar_coeff_single_one, ite_eq_left rfl, mul_one, mul_one]
          · intro b _ hbp
            rw [mvPowerSeries_mul_coeff_single_two (logVar_constantCoeff k p)
              (logVar_constantCoeff k b) p, logVar_coeff_single_one, logVar_coeff_single_one,
              ite_eq_right hbp, mul_zero, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro a _ hap
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [mvPowerSeries_mul_coeff_single_two (logVar_constantCoeff k a)
            (logVar_constantCoeff k b) p, logVar_coeff_single_one, logVar_coeff_single_one,
            ite_eq_right hap, zero_mul, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hpart1 : ∑ γ ∈ f.coeff.support, f.coeff γ * (-(1 / 2 : ℚ) * (γ p : ℚ)) =
        0 := by
        calc
          ∑ γ ∈ f.coeff.support, f.coeff γ * (-(1 / 2 : ℚ) * (γ p : ℚ))
              = -(1 / 2 : ℚ) * ∑ γ ∈ f.coeff.support, f.coeff γ * (γ p : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => by ring
          _ = 0 := by rw [hsum1, mul_zero]
      have hpart2 : ∑ γ ∈ f.coeff.support, f.coeff γ * ((1 / 2 : ℚ) * (γ p : ℚ) ^ 2) =
          (1 / 2 : ℚ) * ∑ γ ∈ f.coeff.support, f.coeff γ * (γ p : ℚ) * (γ p : ℚ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => by ring
      rw [hpart1, zero_add, hpart2, hF2] at h2
      linarith
    · have h11 := hf_coeff (Finsupp.single p 1 + Finsupp.single q 1)
        (by rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega)
      rw [hphif] at h11
      simp only [hphi_c11 _ p q hpq] at h11
      have hF11 : MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) F = C p q := by
        dsimp only [F]
        simp only [map_smul, map_sum, smul_eq_mul]
        have hsum : ∑ a : Fin k, ∑ b : Fin k,
              C a b * MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) (L a * L b) =
            C p q + C q p := by
          have hterm : ∀ a b : Fin k,
              C a b * MvPowerSeries.coeff (Finsupp.single p 1 + Finsupp.single q 1) (L a * L b) =
              (if a = p ∧ b = q then C p q else 0) + (if a = q ∧ b = p then C q p else 0) := by
            intro a b
            rw [mvPowerSeries_mul_coeff_pair (logVar_constantCoeff k a)
              (logVar_constantCoeff k b) hpq, logVar_coeff_single_one, logVar_coeff_single_one,
              logVar_coeff_single_one, logVar_coeff_single_one]
            by_cases hap : a = p
            · subst hap
              rw [ite_eq_left rfl, ite_eq_right hpq]
              by_cases hbq : b = q
              · subst hbq; simp [hpq, Ne.symm hpq]
              · simp [hbq, hpq]
            · rw [ite_eq_right hap]
              by_cases haq : a = q
              · subst haq
                rw [ite_eq_left rfl]
                by_cases hbp : b = p
                · subst hbp; simp [hpq, Ne.symm hpq]
                · simp [hbp, Ne.symm hpq]
              · simp [haq, hap]
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single p]
            · rw [Finset.sum_eq_single q]
              · simp
              · intro b _ hbq; simp [hbq]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro a _ hap; refine Finset.sum_eq_zero fun b _ => by simp [hap]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [Finset.sum_eq_single q]
            · rw [Finset.sum_eq_single p]
              · simp
              · intro b _ hbp; simp [hbp]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro a _ haq; refine Finset.sum_eq_zero fun b _ => by simp [haq]
            · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsum, hC_symm.apply p q]
        ring
      have hre : ∑ γ ∈ f.coeff.support, f.coeff γ * (γ p : ℚ) * (γ q : ℚ) =
          ∑ γ ∈ f.coeff.support, f.coeff γ * ((γ p : ℚ) * (γ q : ℚ)) :=
        Finset.sum_congr rfl fun γ _ => by ring
      rw [hre, h11, hF11]
  · intro i t
    let evR : R →ₐ[ℚ] AddMonoidAlgebra ℚ ℝ :=
      AddMonoidAlgebra.lift ℚ (AddMonoidAlgebra ℚ ℝ) (Fin k → ℤ)
        { toFun := fun γ =>
            AddMonoidAlgebra.single (∑ p : Fin k, (Multiplicative.toAdd γ p : ℝ) * e i p) 1
          map_one' := by simp [AddMonoidAlgebra.one_def]
          map_mul' := fun x y => by
            rw [AddMonoidAlgebra.single_mul_single, mul_one]
            congr 1
            simp only [toAdd_mul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }
    have hev_single : ∀ γ : Fin k → ℤ,
        evR (AddMonoidAlgebra.single γ 1) =
          AddMonoidAlgebra.single (∑ p : Fin k, (γ p : ℝ) * e i p) 1 := fun γ => by
      dsimp only [evR]
      rw [AddMonoidAlgebra.lift_single]
      simp
    have hJi_ker : J i ≤ RingHom.ker evR.toRingHom := by
      rw [Ideal.span_le]
      rintro r ⟨h, hh, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change evR (AddMonoidAlgebra.single h 1 - 1) = 0
      rw [map_sub, map_one, hev_single, hh, ← AddMonoidAlgebra.one_def, sub_self]
    have hf_ev : evR f = 0 := hJi_ker ((Ideal.mem_iInf.mp hf_I) i)
    have hcoeff_t : (evR f).coeff t =
        ∑ γ ∈ f.coeff.support.filter (fun γ => ∑ p : Fin k, (γ p : ℝ) * e i p = t),
          f.coeff γ := by
      conv_lhs => rw [hf_sum]
      rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ => ?_
      have h1 : AddMonoidAlgebra.single γ (f.coeff γ) =
          f.coeff γ • AddMonoidAlgebra.single γ (1 : ℚ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hev_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact mul_one _
      · exact mul_zero _
    rw [← hcoeff_t, hf_ev]
    simp

/-! ### Stage 4: Simultaneous diagonalization and Gaussian smoothing -/

private lemma abs_coord_le_sqrt_dot {k : ℕ} (u : Fin k → ℝ) (p : Fin k) :
    |u p| ≤ Real.sqrt (u ⬝ᵥ u) := by
  have hsq : (u p) ^ 2 ≤ u ⬝ᵥ u := by
    rw [dotProduct]
    have hmem : p ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ p
    calc (u p) ^ 2 = u p * u p := sq _
      _ ≤ ∑ i : Fin k, u i * u i :=
        Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) hmem
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma abs_dotProduct_mulVec_le {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ)
    (u v : Fin k → ℝ) :
    |u ⬝ᵥ (C *ᵥ v)| ≤
      (∑ p : Fin k, ∑ q : Fin k, |C p q|) *
        Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have h1 : u ⬝ᵥ (C *ᵥ v) = ∑ p : Fin k, ∑ q : Fin k, u p * C p q * v q := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [h1]
  calc |∑ p : Fin k, ∑ q : Fin k, u p * C p q * v q|
      ≤ ∑ p : Fin k, |∑ q : Fin k, u p * C p q * v q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin k, ∑ q : Fin k, |u p * C p q * v q| :=
        Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin k, ∑ q : Fin k,
          |C p q| * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_mul]
        have hu := abs_coord_le_sqrt_dot u p
        have hv := abs_coord_le_sqrt_dot v q
        have hC := abs_nonneg (C p q)
        have hru := Real.sqrt_nonneg (u ⬝ᵥ u)
        have hrv := Real.sqrt_nonneg (v ⬝ᵥ v)
        have hstep1 : |u p| * |C p q| ≤ |C p q| * Real.sqrt (u ⬝ᵥ u) := by
          rw [mul_comm |C p q|]; exact mul_le_mul_of_nonneg_right hu hC
        have hstep2 := mul_le_mul hstep1 hv (abs_nonneg (v q)) (mul_nonneg hC hru)
        linarith
    _ = (∑ p : Fin k, ∑ q : Fin k, |C p q|) *
          Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
        simp only [← Finset.sum_mul]

private lemma dotProduct_self_pos_iff {k : ℕ} (x : Fin k → ℝ) :
    0 < x ⬝ᵥ x ↔ x ≠ 0 := by
  constructor
  · intro h hx; subst hx; simp at h
  · intro hx
    have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    have hle : x i * x i ≤ ∑ j : Fin k, x j * x j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi) hle

private lemma exists_pd_perturbation {k : ℕ} (U : Matrix (Fin 2) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) (hC_symm : C.IsSymm)
    (hUCU : U * C * Uᵀ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Matrix (Fin k) (Fin k) ℝ,
      S.IsSymm ∧
      (∀ x : Fin k → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) ∧
      (∀ x : Fin k → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((S + C) *ᵥ x)) ∧
      ∑ r : Fin 2, (U * S * Uᵀ) r r < δ := by
  set G : Matrix (Fin 2) (Fin 2) ℝ := U * Uᵀ
  have hG_symm : G.IsSymm := by
    ext i j; simp [G, Matrix.mul_apply, mul_comm]
  have hUt_inj : ∀ y : Fin 2 → ℝ, Uᵀ *ᵥ y = 0 → y = 0 := by
    intro y hy
    have h1 : (U * C * Uᵀ) *ᵥ y = y := by rw [hUCU, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero] at h1
    exact h1.symm
  have hG_pos : ∀ y : Fin 2 → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (G *ᵥ y) := by
    intro y hy
    have h2 : y ⬝ᵥ (G *ᵥ y) = (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) := by
      rw [show G *ᵥ y = U *ᵥ (Uᵀ *ᵥ y) from (Matrix.mulVec_mulVec y U Uᵀ).symm,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h2, dotProduct_self_pos_iff]
    intro h0; exact hy (hUt_inj y h0)
  have hG_det : G.det ≠ 0 := by
    intro hdet
    rw [Matrix.det_fin_two] at hdet
    have hG00 : 0 < G 0 0 := by
      have := hG_pos ![1, 0] (by intro h; have := congr_fun h 0; norm_num at this)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
    let y : Fin 2 → ℝ := ![-G 0 1, G 0 0]
    have hy : y ≠ 0 := by
      intro h; have := congr_fun h 1; simp [y] at this; linarith
    have hGy : G *ᵥ y = 0 := by
      ext r
      fin_cases r
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, y, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.zero_apply, Fin.mk_zero]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, y, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.zero_apply, Fin.mk_one]
        have hsym : G 1 0 = G 0 1 := hG_symm.apply 0 1
        rw [hsym] at hdet ⊢
        linarith
    have hpos := hG_pos y hy
    rw [hGy, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_det
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_unit
  have hGinv_symm : (G⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hG_symm.eq]
  set PH : Matrix (Fin k) (Fin k) ℝ := Uᵀ * G⁻¹ * U
  set PV : Matrix (Fin k) (Fin k) ℝ := 1 - PH
  have hPH_symm : PH.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hGinv_symm.eq, ← Matrix.mul_assoc]
  have hPV_symm : PV.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, hPH_symm.eq]
  have hUPH : U * PH = U := by
    calc U * (Uᵀ * G⁻¹ * U) = (G * G⁻¹) * U := by simp only [G, Matrix.mul_assoc]
      _ = U := by rw [hGGinv, Matrix.one_mul]
  have hUPV : U * PV = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hUPH, sub_self]
  have hPH_idem : PH * PH = PH := by
    calc PH * PH = Uᵀ * G⁻¹ * (U * PH) := by simp only [PH, Matrix.mul_assoc]
      _ = PH := by rw [hUPH]
  have hPV_idem : PV * PV = PV := by
    dsimp only [PV]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hPH_idem]
    abel
  set trG : ℝ := ∑ r : Fin 2, G r r
  have htrG_nn : 0 ≤ trG := by
    refine Finset.sum_nonneg fun r _ => ?_
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun p _ => mul_self_nonneg _
  set ε : ℝ := δ / (trG + 1)
  have hε_pos : 0 < ε := div_pos hδ (by linarith)
  set M : ℝ := ∑ p : Fin k, ∑ q : Fin k, |C p q|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg _
  set L : ℝ := M + 2 * M ^ 2 / ε + 1
  have hL_pos : 0 < L := by positivity
  set S : Matrix (Fin k) (Fin k) ℝ := ε • PH + L • PV
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      hPH_symm.eq, hPV_symm.eq]
  · intro x hx
    set h : Fin k → ℝ := PH *ᵥ x
    set v : Fin k → ℝ := PV *ᵥ x
    have hxv : h + v = x := by
      dsimp only [h, v, PV]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
    have hSh : x ⬝ᵥ (PH *ᵥ x) = h ⬝ᵥ h := by
      calc x ⬝ᵥ (PH *ᵥ x) = x ⬝ᵥ ((PH * PH) *ᵥ x) := by rw [hPH_idem]
        _ = x ⬝ᵥ (PH *ᵥ (PH *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
        _ = (x ᵥ* PH) ⬝ᵥ h := by rw [Matrix.dotProduct_mulVec]
        _ = (PHᵀ *ᵥ x) ⬝ᵥ h := by rw [← Matrix.mulVec_transpose]
        _ = h ⬝ᵥ h := by rw [hPH_symm.eq]
    have hSv : x ⬝ᵥ (PV *ᵥ x) = v ⬝ᵥ v := by
      calc x ⬝ᵥ (PV *ᵥ x) = x ⬝ᵥ ((PV * PV) *ᵥ x) := by rw [hPV_idem]
        _ = x ⬝ᵥ (PV *ᵥ (PV *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
        _ = (x ᵥ* PV) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
        _ = (PVᵀ *ᵥ x) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
        _ = v ⬝ᵥ v := by rw [hPV_symm.eq]
    have hSx : x ⬝ᵥ (S *ᵥ x) = ε * (h ⬝ᵥ h) + L * (v ⬝ᵥ v) := by
      simp only [S, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hSh, hSv]
    rw [hSx]
    have hh_nn : 0 ≤ h ⬝ᵥ h := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    by_cases hh0 : h = 0
    · have hv0 : v ≠ 0 := by intro hv0; rw [hh0, hv0, add_zero] at hxv; exact hx hxv.symm
      have hvp : 0 < v ⬝ᵥ v := (dotProduct_self_pos_iff v).mpr hv0
      nlinarith
    · have hhp : 0 < h ⬝ᵥ h := (dotProduct_self_pos_iff h).mpr hh0
      nlinarith
  · intro x hx
    set h : Fin k → ℝ := PH *ᵥ x
    set v : Fin k → ℝ := PV *ᵥ x
    have hxv : x = h + v := by
      dsimp only [h, v, PV]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
    have hSh : x ⬝ᵥ (PH *ᵥ x) = h ⬝ᵥ h := by
      calc x ⬝ᵥ (PH *ᵥ x) = x ⬝ᵥ ((PH * PH) *ᵥ x) := by rw [hPH_idem]
        _ = x ⬝ᵥ (PH *ᵥ (PH *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
        _ = (x ᵥ* PH) ⬝ᵥ h := by rw [Matrix.dotProduct_mulVec]
        _ = (PHᵀ *ᵥ x) ⬝ᵥ h := by rw [← Matrix.mulVec_transpose]
        _ = h ⬝ᵥ h := by rw [hPH_symm.eq]
    have hSv : x ⬝ᵥ (PV *ᵥ x) = v ⬝ᵥ v := by
      calc x ⬝ᵥ (PV *ᵥ x) = x ⬝ᵥ ((PV * PV) *ᵥ x) := by rw [hPV_idem]
        _ = x ⬝ᵥ (PV *ᵥ (PV *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
        _ = (x ᵥ* PV) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
        _ = (PVᵀ *ᵥ x) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
        _ = v ⬝ᵥ v := by rw [hPV_symm.eq]
    have hSx : x ⬝ᵥ (S *ᵥ x) = ε * (h ⬝ᵥ h) + L * (v ⬝ᵥ v) := by
      simp only [S, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hSh, hSv]
    have hChh : 0 ≤ h ⬝ᵥ (C *ᵥ h) := by
      set y : Fin 2 → ℝ := G⁻¹ *ᵥ (U *ᵥ x)
      have hh_eq : h = Uᵀ *ᵥ y := by
        dsimp only [h, PH, y]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hquad : (Uᵀ *ᵥ y) ⬝ᵥ (C *ᵥ (Uᵀ *ᵥ y)) =
        y ⬝ᵥ ((U * C * Uᵀ) *ᵥ y) := by
        calc (Uᵀ *ᵥ y) ⬝ᵥ (C *ᵥ (Uᵀ *ᵥ y))
            = (y ᵥ* U) ⬝ᵥ (C *ᵥ (Uᵀ *ᵥ y)) := by rw [← Matrix.mulVec_transpose]
          _ = y ⬝ᵥ (U *ᵥ (C *ᵥ (Uᵀ *ᵥ y))) := by rw [← Matrix.dotProduct_mulVec]
          _ = y ⬝ᵥ ((U * C * Uᵀ) *ᵥ y) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hh_eq, hquad, hUCU, Matrix.one_mulVec]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hChv_sym : v ⬝ᵥ (C *ᵥ h) = h ⬝ᵥ (C *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC_symm.eq, dotProduct_comm]
    have hCx : x ⬝ᵥ (C *ᵥ x) =
        h ⬝ᵥ (C *ᵥ h) + 2 * (h ⬝ᵥ (C *ᵥ v)) + v ⬝ᵥ (C *ᵥ v) := by
      conv_lhs => rw [hxv]
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hChv_sym]
      ring
    have h1 : |h ⬝ᵥ (C *ᵥ v)| ≤ M * Real.sqrt (h ⬝ᵥ h) * Real.sqrt (v ⬝ᵥ v) :=
      abs_dotProduct_mulVec_le C h v
    have h2 : |v ⬝ᵥ (C *ᵥ v)| ≤ M * Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) :=
      abs_dotProduct_mulVec_le C v v
    have hh_nn : 0 ≤ h ⬝ᵥ h := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hsq_h : Real.sqrt (h ⬝ᵥ h) ^ 2 = h ⬝ᵥ h := Real.sq_sqrt hh_nn
    have hsq_v : Real.sqrt (v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hv_nn
    have h2' : -(v ⬝ᵥ (C *ᵥ v)) ≤ M * (v ⬝ᵥ v) := by
      have h2a := neg_le_of_abs_le h2
      have hrv := Real.mul_self_sqrt hv_nn
      nlinarith
    have h1' : -(2 * (h ⬝ᵥ (C *ᵥ v))) ≤
      (ε / 2) * (h ⬝ᵥ h) + (2 * M ^ 2 / ε) * (v ⬝ᵥ v) := by
      have hle1 : -(h ⬝ᵥ (C *ᵥ v)) ≤
        M * Real.sqrt (h ⬝ᵥ h) * Real.sqrt (v ⬝ᵥ v) := by
        linarith [neg_le_of_abs_le h1]
      have hkey : 2 * (M * Real.sqrt (h ⬝ᵥ h) * Real.sqrt (v ⬝ᵥ v)) ≤
          (ε / 2) * (h ⬝ᵥ h) + (2 * M ^ 2 / ε) * (v ⬝ᵥ v) := by
        have hmul : 0 ≤ (ε * Real.sqrt (h ⬝ᵥ h) - 2 * M * Real.sqrt (v ⬝ᵥ v)) ^ 2 :=
          sq_nonneg _
        have hmul' : 4 * M * ε * Real.sqrt (h ⬝ᵥ h) * Real.sqrt (v ⬝ᵥ v) ≤
            ε ^ 2 * (h ⬝ᵥ h) + 4 * M ^ 2 * (v ⬝ᵥ v) := by
          nlinarith [hsq_h, hsq_v]
        have hdiv := div_le_div_of_nonneg_right hmul' (show (0 : ℝ) ≤ 2 * ε by linarith)
        have hne : ε ≠ 0 := ne_of_gt hε_pos
        have hlhs : 4 * M * ε * Real.sqrt (h ⬝ᵥ h) * Real.sqrt (v ⬝ᵥ v) / (2 * ε) =
            2 * (M * Real.sqrt (h ⬝ᵥ h) * Real.sqrt (v ⬝ᵥ v)) := by field_simp; ring
        have hrhs : (ε ^ 2 * (h ⬝ᵥ h) + 4 * M ^ 2 * (v ⬝ᵥ v)) / (2 * ε) =
            (ε / 2) * (h ⬝ᵥ h) + (2 * M ^ 2 / ε) * (v ⬝ᵥ v) := by field_simp; ring
        linarith
      linarith
    have htotal : x ⬝ᵥ ((S + C) *ᵥ x) = x ⬝ᵥ (S *ᵥ x) + x ⬝ᵥ (C *ᵥ x) := by
      rw [Matrix.add_mulVec, dotProduct_add]
    rw [htotal, hSx, hCx]
    have hL_eq : L * (v ⬝ᵥ v) =
      M * (v ⬝ᵥ v) + (2 * M ^ 2 / ε) * (v ⬝ᵥ v) + (v ⬝ᵥ v) := by
      dsimp only [L]; ring
    have hlower : (ε / 2) * (h ⬝ᵥ h) + (v ⬝ᵥ v) ≤
        ε * (h ⬝ᵥ h) + L * (v ⬝ᵥ v) + (h ⬝ᵥ (C *ᵥ h) + 2 * (h ⬝ᵥ (C *ᵥ v)) +
          v ⬝ᵥ (C *ᵥ v)) := by
      linarith
    have hstrict : 0 < (ε / 2) * (h ⬝ᵥ h) + (v ⬝ᵥ v) := by
      by_cases hh0 : h = 0
      · have hv0 : v ≠ 0 := by intro hv0; rw [hh0, hv0, add_zero] at hxv; exact hx hxv
        have hvp : 0 < v ⬝ᵥ v := (dotProduct_self_pos_iff v).mpr hv0
        nlinarith
      · have hhp : 0 < h ⬝ᵥ h := (dotProduct_self_pos_iff h).mpr hh0
        nlinarith
    linarith
  · have hUSU : U * S * Uᵀ = ε • G := by
      simp only [S, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, hUPH, hUPV,
        smul_zero, add_zero, G]
    rw [hUSU]
    have hsum : ∑ r : Fin 2, (ε • G) r r = ε * trG := by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, trG]
    rw [hsum]
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < trG + 1)]
    nlinarith

private lemma exists_symm_sqrt {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (hS_symm : S.IsSymm) (hS_pos : ∀ x : Fin k → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    ∃ A Ainv : Matrix (Fin k) (Fin k) ℝ,
      A.IsSymm ∧ Ainv.IsSymm ∧ A * A = S ∧ A * Ainv = 1 ∧ Ainv * A = 1 := by
  have hS_herm : S.IsHermitian := hS_symm
  let Q : Matrix (Fin k) (Fin k) ℝ := (hS_herm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hQQ : Q * Qᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hS_herm.eigenvectorUnitary.prop
    simpa [Q, Matrix.star_eq_conjTranspose] using this
  have hQQt : Qᵀ * Q = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hS_herm.eigenvectorUnitary.prop
    simpa [Q, Matrix.star_eq_conjTranspose] using this
  have hS_spec : S = Q * Matrix.diagonal hS_herm.eigenvalues * Qᵀ := by
    have hsp := hS_herm.spectral_theorem
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hsp
  have heig_pos : ∀ j : Fin k, 0 < hS_herm.eigenvalues j := by
    intro j
    have hne : (hS_herm.eigenvectorBasis j : Fin k → ℝ) ≠ 0 := by
      intro h0
      have h1 := hS_herm.eigenvectorBasis.orthonormal.1 j
      rw [show hS_herm.eigenvectorBasis j = 0 from PiLp.ext (congr_fun h0)] at h1
      simp at h1
    have hval := hS_herm.eigenvalues_eq j
    have hpos := hS_pos (hS_herm.eigenvectorBasis j) hne
    rw [hval]
    simpa using hpos
  let A : Matrix (Fin k) (Fin k) ℝ :=
    Q * Matrix.diagonal (fun j => Real.sqrt (hS_herm.eigenvalues j)) * Qᵀ
  let Ainv : Matrix (Fin k) (Fin k) ℝ :=
    Q * Matrix.diagonal (fun j => (Real.sqrt (hS_herm.eigenvalues j))⁻¹) * Qᵀ
  refine ⟨A, Ainv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc]
  · calc A * A
        = Q * Matrix.diagonal (fun j => Real.sqrt (hS_herm.eigenvalues j)) * (Qᵀ * Q) *
            Matrix.diagonal (fun j => Real.sqrt (hS_herm.eigenvalues j)) * Qᵀ := by
            simp only [A, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun j => Real.sqrt (hS_herm.eigenvalues j)) *
            Matrix.diagonal (fun j => Real.sqrt (hS_herm.eigenvalues j))) * Qᵀ := by
            rw [hQQt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal hS_herm.eigenvalues * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : (fun j => Real.sqrt (hS_herm.eigenvalues j) *
                Real.sqrt (hS_herm.eigenvalues j)) = hS_herm.eigenvalues := by
              ext j; exact Real.mul_self_sqrt (le_of_lt (heig_pos j))
            rw [hdiag]
      _ = S := hS_spec.symm
  · calc A * Ainv
        = Q * Matrix.diagonal (fun j => Real.sqrt (hS_herm.eigenvalues j)) * (Qᵀ * Q) *
            Matrix.diagonal (fun j => (Real.sqrt (hS_herm.eigenvalues j))⁻¹) * Qᵀ := by
            simp only [A, Ainv, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun j => Real.sqrt (hS_herm.eigenvalues j)) *
            Matrix.diagonal (fun j => (Real.sqrt (hS_herm.eigenvalues j))⁻¹)) * Qᵀ := by
            rw [hQQt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (1 : Matrix (Fin k) (Fin k) ℝ) * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : (fun j => Real.sqrt (hS_herm.eigenvalues j) *
                (Real.sqrt (hS_herm.eigenvalues j))⁻¹) = fun _ => (1 : ℝ) := by
              ext j; exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (heig_pos j)))
            rw [hdiag, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hQQ]
  · calc Ainv * A
        = Q * Matrix.diagonal (fun j => (Real.sqrt (hS_herm.eigenvalues j))⁻¹) * (Qᵀ * Q) *
            Matrix.diagonal (fun j => Real.sqrt (hS_herm.eigenvalues j)) * Qᵀ := by
            simp only [A, Ainv, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun j => (Real.sqrt (hS_herm.eigenvalues j))⁻¹) *
            Matrix.diagonal (fun j => Real.sqrt (hS_herm.eigenvalues j))) * Qᵀ := by
            rw [hQQt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * (1 : Matrix (Fin k) (Fin k) ℝ) * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : (fun j => (Real.sqrt (hS_herm.eigenvalues j))⁻¹ *
                Real.sqrt (hS_herm.eigenvalues j)) = fun _ => (1 : ℝ) := by
              ext j; exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (heig_pos j)))
            rw [hdiag, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hQQ]

private lemma exists_simultaneous_diag {k : ℕ} (U : Matrix (Fin 2) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin k) ℝ) (hC_symm : C.IsSymm)
    (hUCU : U * C * Uᵀ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ),
      P.det ≠ 0 ∧
      (∀ j : Fin k, 0 < 1 + d j) ∧
      P * Matrix.diagonal d * Pᵀ = C ∧
      ∑ r : Fin 2, ∑ j : Fin k, ((U * P) r j) ^ 2 < δ := by
  obtain ⟨S, hS_symm, hS_pos, hSC_pos, htr⟩ := exists_pd_perturbation U C hC_symm hUCU hδ
  obtain ⟨A, Ainv, hA_symm, hAinv_symm, hAA, hAAinv, hAinvA⟩ :=
    exists_symm_sqrt S hS_symm hS_pos
  set M' : Matrix (Fin k) (Fin k) ℝ := Ainv * C * Ainv
  have hM'_herm : M'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, hAinv_symm.eq, hC_symm.eq, ← Matrix.mul_assoc]
  let R : Matrix (Fin k) (Fin k) ℝ := (hM'_herm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hRR : R * Rᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hM'_herm.eigenvectorUnitary.prop
    simpa [R, Matrix.star_eq_conjTranspose] using this
  have hRRt : Rᵀ * R = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hM'_herm.eigenvectorUnitary.prop
    simpa [R, Matrix.star_eq_conjTranspose] using this
  have hM'_spec : M' = R * Matrix.diagonal hM'_herm.eigenvalues * Rᵀ := by
    have hsp := hM'_herm.spectral_theorem
    simpa [R, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hsp
  let P : Matrix (Fin k) (Fin k) ℝ := A * R
  let Pinv : Matrix (Fin k) (Fin k) ℝ := Rᵀ * Ainv
  have hPPinv : P * Pinv = 1 := by
    calc A * R * (Rᵀ * Ainv) = A * (R * Rᵀ) * Ainv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRR, Matrix.mul_one, hAAinv]
  have hP_det : P.det ≠ 0 := by
    intro h0
    have := congr_arg Matrix.det hPPinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  refine ⟨P, hM'_herm.eigenvalues, hP_det, ?_, ?_, ?_⟩
  · intro j
    let e : Fin k → ℝ := Pi.single j 1
    let x : Fin k → ℝ := Ainv *ᵥ (R *ᵥ e)
    have hx_ne : x ≠ 0 := by
      intro h0
      have h1 : (Rᵀ * A) *ᵥ x = 0 := by rw [h0, Matrix.mulVec_zero]
      have h2 : (Rᵀ * A) *ᵥ x = e := by
        dsimp only [x]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          show Rᵀ * A * Ainv * R = Rᵀ * (A * Ainv) * R by simp only [Matrix.mul_assoc],
          hAAinv, Matrix.mul_one, hRRt, Matrix.one_mulVec]
      rw [h2] at h1
      have := congr_fun h1 j
      simp [e] at this
    have hpos := hSC_pos x hx_ne
    have hval : x ⬝ᵥ ((S + C) *ᵥ x) = 1 + hM'_herm.eigenvalues j := by
      have hPinvT : Pinvᵀ = Ainv * R := by
        dsimp only [Pinv]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hAinv_symm.eq]
      have hSC_eq : Pinv * (S + C) * Pinvᵀ = 1 + Matrix.diagonal hM'_herm.eigenvalues := by
        have h1 : Pinv * S * Pinvᵀ = 1 := by
          rw [hPinvT]
          calc Rᵀ * Ainv * S * (Ainv * R)
              = Rᵀ * ((Ainv * A) * (A * Ainv)) * R := by
                rw [← hAA]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hAinvA, hAAinv, Matrix.mul_one, Matrix.mul_one, hRRt]
        have h2 : Pinv * C * Pinvᵀ = Matrix.diagonal hM'_herm.eigenvalues := by
          rw [hPinvT]
          have hM_rw : Rᵀ * Ainv * C * (Ainv * R) = Rᵀ * M' * R := by
            simp only [M', Matrix.mul_assoc]
          rw [hM_rw]
          conv_lhs => rw [hM'_spec]
          calc Rᵀ * (R * Matrix.diagonal hM'_herm.eigenvalues * Rᵀ) * R
              = (Rᵀ * R) * Matrix.diagonal hM'_herm.eigenvalues * (Rᵀ * R) := by
                  simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal hM'_herm.eigenvalues := by
                rw [hRRt, Matrix.one_mul, Matrix.mul_one]
        rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
      have hx_eq : x = Pinvᵀ *ᵥ e := by
        rw [hPinvT]; dsimp only [x]; rw [Matrix.mulVec_mulVec]
      have hquad : (Pinvᵀ *ᵥ e) ⬝ᵥ ((S + C) *ᵥ (Pinvᵀ *ᵥ e)) =
          e ⬝ᵥ ((Pinv * (S + C) * Pinvᵀ) *ᵥ e) := by
        calc (Pinvᵀ *ᵥ e) ⬝ᵥ ((S + C) *ᵥ (Pinvᵀ *ᵥ e))
            = (e ᵥ* Pinv) ⬝ᵥ ((S + C) *ᵥ (Pinvᵀ *ᵥ e)) := by
              rw [← Matrix.mulVec_transpose]
          _ = e ⬝ᵥ (Pinv *ᵥ ((S + C) *ᵥ (Pinvᵀ *ᵥ e))) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = e ⬝ᵥ ((Pinv * (S + C) * Pinvᵀ) *ᵥ e) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hx_eq, hquad, hSC_eq, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
      simp [e, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    linarith
  · calc P * Matrix.diagonal hM'_herm.eigenvalues * Pᵀ
        = A * (R * Matrix.diagonal hM'_herm.eigenvalues * Rᵀ) * A := by
            simp only [P, Matrix.transpose_mul, hA_symm.eq, Matrix.mul_assoc]
      _ = (A * Ainv) * C * (Ainv * A) := by
            rw [← hM'_spec]; simp only [M', Matrix.mul_assoc]
      _ = C := by rw [hAAinv, hAinvA, Matrix.one_mul, Matrix.mul_one]
  · have hPPT : P * Pᵀ = S := by
      calc A * R * (A * R)ᵀ = A * (R * Rᵀ) * A := by
              rw [Matrix.transpose_mul, hA_symm.eq]; simp only [Matrix.mul_assoc]
        _ = S := by rw [hRR, Matrix.mul_one, hAA]
    have hUSU : U * S * Uᵀ = (U * P) * (U * P)ᵀ := by
      rw [Matrix.transpose_mul U P, ← hPPT]
      simp only [Matrix.mul_assoc]
    have hsum : ∑ r : Fin 2, ∑ j : Fin k, ((U * P) r j) ^ 2 =
      ∑ r : Fin 2, (U * S * Uᵀ) r r := by
      rw [hUSU]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.transpose_apply, sq]
    rw [hsum]
    exact htr

/-! ### Stage 4.2: 1D Gaussian kernel, moments, heat equation, and Taylor bounds -/

private noncomputable def gauss1 (a u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (-u ^ 2 / (2 * a))

private lemma gauss1_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < gauss1 a u := by
  unfold gauss1
  positivity

private lemma gauss1_nonneg {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 ≤ gauss1 a u :=
  le_of_lt (gauss1_pos ha u)

private lemma gauss1_neg (a u : ℝ) : gauss1 a (-u) = gauss1 a u := by
  simp [gauss1]

private lemma gauss1_integral {a : ℝ} (ha : 0 < a) : ∫ u : ℝ, gauss1 a u = 1 := by
  unfold gauss1
  rw [MeasureTheory.integral_const_mul]
  have heq : (fun u : ℝ => Real.exp (-u ^ 2 / (2 * a))) =
      fun u : ℝ => Real.exp (-(1 / (2 * a)) * u ^ 2) := by
    ext u; congr 1; ring
  rw [heq, integral_gaussian]
  have hpi : Real.pi / (1 / (2 * a)) = 2 * Real.pi * a := by field_simp
  rw [hpi]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

private lemma gauss1_integrable {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun u : ℝ => gauss1 a u) := by
  unfold gauss1
  simp_rw [show ∀ u : ℝ, -u ^ 2 / (2 * a) = -(1 / (2 * a)) * u ^ 2 from fun u => by ring]
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * a))).const_mul _

private lemma pow_two_mul_exp_le (m : ℕ) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    u ^ (2 * m) * Real.exp (-c * u ^ 2) ≤
      ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * u ^ 2) := by
  have hx : 0 ≤ (c / 2) * u ^ 2 := by positivity
  have hexp : ((c / 2) * u ^ 2) ^ m / (m.factorial : ℝ) ≤ Real.exp ((c / 2) * u ^ 2) :=
    Real.pow_div_factorial_le_exp _ hx m
  have hpow : ((c / 2) * u ^ 2) ^ m = (c / 2) ^ m * u ^ (2 * m) := by
    rw [mul_pow, ← pow_mul]
  rw [hpow] at hexp
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hc_pos : (0 : ℝ) < (c / 2) ^ m := by positivity
  have h1 : u ^ (2 * m) ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * u ^ 2) := by
    rw [div_le_iff₀ hm_pos] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    nlinarith
  calc u ^ (2 * m) * Real.exp (-c * u ^ 2)
      ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * u ^ 2) *
          Real.exp (-c * u ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    _ = ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring

private lemma gauss1_mul_integral (a : ℝ) :
    ∫ u : ℝ, u * gauss1 a u = 0 := by
  have hneg : ∫ u : ℝ, (-u) * gauss1 a (-u) = ∫ u : ℝ, u * gauss1 a u :=
    MeasureTheory.integral_neg_eq_self (fun u : ℝ => u * gauss1 a u) MeasureTheory.volume
  have hodd : (fun u : ℝ => (-u) * gauss1 a (-u)) = fun u : ℝ => -(u * gauss1 a u) := by
    ext u; rw [gauss1_neg]; ring
  rw [hodd, MeasureTheory.integral_neg] at hneg
  linarith

private lemma hasDerivAt_gauss1_u {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (fun x => gauss1 a x) (-(u / a) * gauss1 a u) u := by
  unfold gauss1
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (2 * a)) (-(u / a)) u := by
    have hsq : HasDerivAt (fun x : ℝ => (-1 : ℝ) * x ^ 2) (-(2 * u)) u := by
      refine ((hasDerivAt_pow 2 u).const_mul (-1 : ℝ)).congr_deriv ?_; ring
    have hsq' : (fun x : ℝ => (-1 : ℝ) * x ^ 2) = fun x => -x ^ 2 := by ext x; ring
    rw [hsq'] at hsq
    refine (hsq.div_const (2 * a)).congr_deriv ?_
    field_simp [ne_of_gt ha]
  refine ((h1.exp).const_mul ((Real.sqrt (2 * Real.pi * a))⁻¹)).congr_deriv ?_
  ring

private lemma hasDerivAt_gauss1_u2 {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (fun x => -(x / a) * gauss1 a x)
      ((u ^ 2 / a ^ 2 - 1 / a) * gauss1 a u) u := by
  have h1 : HasDerivAt (fun x : ℝ => -(x / a)) (-(1 / a)) u := by
    have h0 : HasDerivAt (fun x : ℝ => (-1 : ℝ) * (x / a)) (-(1 / a)) u := by
      refine (((hasDerivAt_id u).div_const a).const_mul (-1 : ℝ)).congr_deriv ?_; ring
    have h0' : (fun x : ℝ => (-1 : ℝ) * (x / a)) = fun x => -(x / a) := by ext x; ring
    rwa [h0'] at h0
  refine (h1.mul (hasDerivAt_gauss1_u ha u)).congr_deriv ?_
  ring

private lemma hasDerivAt_gauss1_u3 {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (fun x => (x ^ 2 / a ^ 2 - 1 / a) * gauss1 a x)
      ((3 * u / a ^ 2 - u ^ 3 / a ^ 3) * gauss1 a u) u := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / a ^ 2 - 1 / a) (2 * u / a ^ 2) u := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    simpa using (hsq.div_const (a ^ 2)).sub_const (1 / a)
  refine (h1.mul (hasDerivAt_gauss1_u ha u)).congr_deriv ?_
  field_simp [ne_of_gt ha]
  ring

private lemma hasDerivAt_gauss1_a {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (fun t => gauss1 t u)
      ((u ^ 2 / (2 * a ^ 2) - 1 / (2 * a)) * gauss1 a u) a := by
  unfold gauss1
  have h2pa : 0 < 2 * Real.pi * a := by positivity
  have h2pa_ne : 2 * Real.pi * a ≠ 0 := ne_of_gt h2pa
  have hsqrt_ne : Real.sqrt (2 * Real.pi * a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pa)
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) a := by
    simpa using (hasDerivAt_id a).const_mul (2 * Real.pi)
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (2 * Real.pi * t))
      (2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) a := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      (Real.hasDerivAt_sqrt h2pa_ne).comp a hlin
  have hinv : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi * t))⁻¹)
      (-(2 * Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) /
        (Real.sqrt (2 * Real.pi * a)) ^ 2) a :=
    hsqrt.inv hsqrt_ne
  have hexp_arg : HasDerivAt (fun t : ℝ => -u ^ 2 / (2 * t))
      (u ^ 2 / (2 * a ^ 2)) a := by
    have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 a := by
      simpa using (hasDerivAt_id a).const_mul (2 : ℝ)
    refine ((hasDerivAt_const a (-u ^ 2)).div h2t (by positivity : (2 * a) ≠ 0)).congr_deriv ?_
    field_simp [ne_of_gt ha]
    ring
  have hexp := hexp_arg.exp
  refine (hinv.mul hexp).congr_deriv ?_
  have hsq : Real.sqrt (2 * Real.pi * a) ^ 2 = 2 * Real.pi * a :=
    Real.sq_sqrt (le_of_lt h2pa)
  field_simp [ne_of_gt ha, hsqrt_ne, ne_of_gt Real.pi_pos]
  nlinarith [hsq]

private lemma hasDerivAt_gauss1_a2 {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (fun t => (u ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * gauss1 t u)
      (((u ^ 2 / (2 * a ^ 2) - 1 / (2 * a)) ^ 2 +
        (1 / (2 * a ^ 2) - u ^ 2 / a ^ 3)) * gauss1 a u) a := by
  have h1 : HasDerivAt (fun t : ℝ => u ^ 2 / (2 * t ^ 2)) (-u ^ 2 / a ^ 3) a := by
    have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * a) a := by
      refine ((hasDerivAt_pow 2 a).const_mul (2 : ℝ)).congr_deriv ?_; ring
    refine ((hasDerivAt_const a (u ^ 2)).div hden (by positivity : 2 * a ^ 2 ≠ 0)).congr_deriv ?_
    field_simp [ne_of_gt ha]; ring
  have h2 : HasDerivAt (fun t : ℝ => 1 / (2 * t)) (-1 / (2 * a ^ 2)) a := by
    have hden : HasDerivAt (fun t : ℝ => 2 * t) 2 a := by
      simpa using (hasDerivAt_id a).const_mul (2 : ℝ)
    refine ((hasDerivAt_const a (1 : ℝ)).div hden (by positivity : 2 * a ≠ 0)).congr_deriv ?_
    field_simp [ne_of_gt ha]; ring
  refine ((h1.sub h2).mul (hasDerivAt_gauss1_a ha u)).congr_deriv ?_
  dsimp only [Pi.sub_apply]
  ring

private lemma gauss1_sq_mul_integrable {a : ℝ} (ha : 0 < a) :
    MeasureTheory.Integrable (fun u : ℝ => u ^ 2 * gauss1 a u) := by
  have hc : (0 : ℝ) < 1 / (2 * a) := by positivity
  have hdom : MeasureTheory.Integrable
      (fun u : ℝ => (Real.sqrt (2 * Real.pi * a))⁻¹ *
        ((1 / (1 / (2 * a) / 2)) * Real.exp (-(1 / (2 * a) / 2) * u ^ 2))) :=
    ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) <
      1 / (2 * a) / 2)).const_mul _).const_mul _
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
  · exact ((continuous_pow 2).mul (continuous_const.mul
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg u) (gauss1_nonneg ha u))]
    unfold gauss1
    have hbound := pow_two_mul_exp_le 1 hc u
    simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at hbound
    have heq : -u ^ 2 / (2 * a) = -(1 / (2 * a)) * u ^ 2 := by ring
    rw [heq, ← mul_assoc, mul_comm (u ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)

private lemma gauss1_sq_mul_integral {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, u ^ 2 * gauss1 a u = a := by
  have hF : ∀ u : ℝ, HasDerivAt (fun x => -a * x * gauss1 a x)
      ((u ^ 2 - a) * gauss1 a u) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    refine (h1.mul (hasDerivAt_gauss1_u ha u)).congr_deriv ?_
    field_simp [ne_of_gt ha]; ring
  have hint : MeasureTheory.Integrable (fun u : ℝ => (u ^ 2 - a) * gauss1 a u) := by
    have hsub : (fun u : ℝ => (u ^ 2 - a) * gauss1 a u) =
        fun u => u ^ 2 * gauss1 a u - a * gauss1 a u := by ext u; ring
    rw [hsub]
    exact (gauss1_sq_mul_integrable ha).sub ((gauss1_integrable ha).const_mul a)
  have hcont : Continuous (fun u : ℝ => (u ^ 2 - a) * gauss1 a u) := by
    unfold gauss1
    fun_prop
  have hftc : ∀ R : ℝ,
      ∫ u in (-R)..R, (u ^ 2 - a) * gauss1 a u = -2 * a * R * gauss1 a R := fun R => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
      (hcont.intervalIntegrable _ _)]
    rw [gauss1_neg]
    ring
  have htend1 : Filter.Tendsto (fun R : ℝ => ∫ u in (-R)..R, (u ^ 2 - a) * gauss1 a u)
      Filter.atTop (nhds (∫ u : ℝ, (u ^ 2 - a) * gauss1 a u)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint
      Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have htend2 : Filter.Tendsto (fun R : ℝ => -2 * a * R * gauss1 a R)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun R : ℝ => (4 * a ^ 2 * (Real.sqrt (2 * Real.pi * a))⁻¹) / R)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
      abs_of_pos ha, abs_of_pos hR, abs_of_pos (gauss1_pos ha R)]
    unfold gauss1
    have hexp : R ^ 2 / (2 * a) ≤ Real.exp (R ^ 2 / (2 * a)) := by
      linarith [Real.add_one_le_exp (R ^ 2 / (2 * a))]
    have hexp_inv : Real.exp (-R ^ 2 / (2 * a)) ≤ 2 * a / R ^ 2 := by
      have hpos : 0 < R ^ 2 / (2 * a) := by positivity
      have h1 := inv_anti₀ hpos hexp
      rw [← Real.exp_neg, inv_div] at h1
      have hneg : -(R ^ 2 / (2 * a)) = -R ^ 2 / (2 * a) := by ring
      rwa [hneg] at h1
    have hmul := mul_le_mul_of_nonneg_left hexp_inv
      (show (0 : ℝ) ≤ 2 * a * R * (Real.sqrt (2 * Real.pi * a))⁻¹ by positivity)
    calc -(-2) * a * R * ((Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (-R ^ 2 / (2 * a)))
        = 2 * a * R * (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (-R ^ 2 / (2 * a)) := by ring
      _ ≤ 2 * a * R * (Real.sqrt (2 * Real.pi * a))⁻¹ * (2 * a / R ^ 2) := hmul
      _ = 4 * a ^ 2 * (Real.sqrt (2 * Real.pi * a))⁻¹ / R := by
          field_simp [ne_of_gt hR]; ring
  simp_rw [hftc] at htend1
  have hzero : ∫ u : ℝ, (u ^ 2 - a) * gauss1 a u = 0 := tendsto_nhds_unique htend1 htend2
  have hsplit : ∫ u : ℝ, (u ^ 2 - a) * gauss1 a u =
      (∫ u : ℝ, u ^ 2 * gauss1 a u) - a * ∫ u : ℝ, gauss1 a u := by
    have hsub : (fun u : ℝ => (u ^ 2 - a) * gauss1 a u) =
        fun u => u ^ 2 * gauss1 a u - a * gauss1 a u := by ext u; ring
    rw [hsub, MeasureTheory.integral_sub (gauss1_sq_mul_integrable ha)
      ((gauss1_integrable ha).const_mul a), MeasureTheory.integral_const_mul]
  rw [hsplit, gauss1_integral ha, mul_one] at hzero
  linarith

/-! ### Stage 4.3: 1D Taylor remainders and multi-D Gaussian heat equation -/

private lemma hasDerivAt_const_sub (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) : HasDerivAt (fun t => c - f t) (-f') x := by
  have h1 : HasDerivAt (fun t => c + (-1 : ℝ) * f t) (-f') x := by
    refine ((hf.const_mul (-1 : ℝ)).const_add c).congr_deriv ?_; ring
  have hfun : (fun t => c + (-1 : ℝ) * f t) = fun t => c - f t := by ext t; ring
  rwa [hfun] at h1

private lemma taylor2_bound {f f' f'' : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Set.Icc a b, |f'' x| ≤ M) :
    |f b - f a - f' a * (b - a)| ≤ M * (b - a) ^ 2 / 2 := by
  set h : ℝ := b - a
  have hh : 0 < h := sub_pos.mpr hab
  set K : ℝ := (f b - f a - f' a * h) / h ^ 2
  let g : ℝ → ℝ := fun t => f b - f t - f' t * (b - t) - K * (b - t) ^ 2
  have hga : g a = 0 := by
    have hba : b - a ≠ 0 := ne_of_gt hh
    dsimp only [g, K, h]
    field_simp [hba]; ring
  have hgb : g b = 0 := by dsimp only [g]; ring
  have hg_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt g ((2 * K - f'' t) * (b - t)) t := fun t ht => by
    have hbt : HasDerivAt (fun x : ℝ => b - x) (-1) t :=
      hasDerivAt_const_sub b (hasDerivAt_id t)
    have hbt2 : HasDerivAt (fun x : ℝ => (b - x) ^ 2) (-2 * (b - t)) t := by
      refine (hbt.pow 2).congr_deriv ?_; ring
    have hterm1 : HasDerivAt (fun x : ℝ => f b - f x) (-f' t) t :=
      hasDerivAt_const_sub (f b) (hf t ht)
    have hterm2 : HasDerivAt (fun x : ℝ => f' x * (b - x))
        (f'' t * (b - t) - f' t) t := by
      refine ((hf' t ht).mul hbt).congr_deriv ?_; ring
    have hterm3 : HasDerivAt (fun x : ℝ => K * (b - x) ^ 2)
        (-2 * K * (b - t)) t := by
      refine (hbt2.const_mul K).congr_deriv ?_; ring
    refine ((hterm1.sub hterm2).sub hterm3).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht =>
    (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_hasDerivAt_eq_zero hab hg_cont (by rw [hga, hgb])
    (fun t ht => hg_deriv t (Set.Ioo_subset_Icc_self ht))
  have hbξ : 0 < b - ξ := sub_pos.mpr hξ_mem.2
  have h2K : 2 * K - f'' ξ = 0 := (mul_eq_zero.mp hξ_zero).resolve_right (ne_of_gt hbξ)
  have hK_eq : K = f'' ξ / 2 := by linarith
  have hK_le : |K| ≤ M / 2 := by
    rw [hK_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hM ξ (Set.Ioo_subset_Icc_self hξ_mem)) (by norm_num)
  have hrem : f b - f a - f' a * h = K * h ^ 2 := by
    dsimp only [K]; field_simp [ne_of_gt hh]
  rw [hrem, abs_mul, abs_of_pos (sq_pos_of_pos hh)]
  have := mul_le_mul_of_nonneg_right hK_le (sq_nonneg h)
  linarith

private lemma taylor3_bound {f f' f'' f''' : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, HasDerivAt f'' (f''' x) x)
    (hM : ∀ x ∈ Set.Icc a b, |f''' x| ≤ M) :
    |f b - f a - f' a * (b - a) - f'' a * (b - a) ^ 2 / 2| ≤ M * (b - a) ^ 3 / 6 := by
  set h : ℝ := b - a
  have hh : 0 < h := sub_pos.mpr hab
  set K : ℝ := (f b - f a - f' a * h - f'' a * h ^ 2 / 2) / h ^ 3
  let g : ℝ → ℝ := fun t =>
    f b - f t - f' t * (b - t) - f'' t * (b - t) ^ 2 / 2 - K * (b - t) ^ 3
  have hga : g a = 0 := by
    have hba : b - a ≠ 0 := ne_of_gt hh
    dsimp only [g, K, h]
    field_simp [hba]; ring
  have hgb : g b = 0 := by dsimp only [g]; ring
  have hg_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt g ((3 * K - f''' t / 2) * (b - t) ^ 2) t := fun t ht => by
    have hbt : HasDerivAt (fun x : ℝ => b - x) (-1) t :=
      hasDerivAt_const_sub b (hasDerivAt_id t)
    have hbt2 : HasDerivAt (fun x : ℝ => (b - x) ^ 2) (-2 * (b - t)) t := by
      refine (hbt.pow 2).congr_deriv ?_; ring
    have hbt3 : HasDerivAt (fun x : ℝ => (b - x) ^ 3) (-3 * (b - t) ^ 2) t := by
      refine (hbt.pow 3).congr_deriv ?_; ring
    have h1 : HasDerivAt (fun x : ℝ => f b - f x) (-f' t) t :=
      hasDerivAt_const_sub (f b) (hf t ht)
    have h2 : HasDerivAt (fun x : ℝ => f' x * (b - x)) (f'' t * (b - t) - f' t) t := by
      refine ((hf' t ht).mul hbt).congr_deriv ?_; ring
    have h3 : HasDerivAt (fun x : ℝ => f'' x * (b - x) ^ 2 / 2)
        ((f''' t * (b - t) ^ 2 - 2 * f'' t * (b - t)) / 2) t := by
      refine (((hf'' t ht).mul hbt2).div_const 2).congr_deriv ?_; ring
    have h4 : HasDerivAt (fun x : ℝ => K * (b - x) ^ 3) (-3 * K * (b - t) ^ 2) t := by
      refine (hbt3.const_mul K).congr_deriv ?_; ring
    refine (((h1.sub h2).sub h3).sub h4).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht =>
    (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_hasDerivAt_eq_zero hab hg_cont (by rw [hga, hgb])
    (fun t ht => hg_deriv t (Set.Ioo_subset_Icc_self ht))
  have hbξ : 0 < (b - ξ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hξ_mem.2)
  have h3K : 3 * K - f''' ξ / 2 = 0 := (mul_eq_zero.mp hξ_zero).resolve_right (ne_of_gt hbξ)
  have hK_eq : K = f''' ξ / 6 := by linarith
  have hK_le : |K| ≤ M / 6 := by
    rw [hK_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact div_le_div_of_nonneg_right (hM ξ (Set.Ioo_subset_Icc_self hξ_mem)) (by norm_num)
  have hrem : f b - f a - f' a * h - f'' a * h ^ 2 / 2 = K * h ^ 3 := by
    dsimp only [K]; field_simp [ne_of_gt hh]
  rw [hrem, abs_mul, abs_of_pos (pow_pos hh 3)]
  have := mul_le_mul_of_nonneg_right hK_le (pow_nonneg (le_of_lt hh) 3)
  linarith

private noncomputable def multiGauss {k : ℕ} (d : Fin k → ℝ) (t : ℝ) (y : Fin k →
  ℝ) : ℝ :=
  ∏ j : Fin k, gauss1 (1 + t * d j) (y j)

private noncomputable def multiGaussT1 {k : ℕ} (d : Fin k → ℝ) (t : ℝ) (y : Fin k →
  ℝ) : ℝ :=
  ∑ j : Fin k, d j * (y j ^ 2 / (2 * (1 + t * d j) ^ 2) - 1 / (2 * (1 + t * d j)))

private lemma multiGauss_pos {k : ℕ} {d : Fin k → ℝ} {t : ℝ}
    (ha : ∀ j : Fin k, 0 < 1 + t * d j) (y : Fin k → ℝ) :
    0 < multiGauss d t y :=
  Finset.prod_pos fun j _ => gauss1_pos (ha j) (y j)

private lemma multiGauss_nonneg {k : ℕ} {d : Fin k → ℝ} {t : ℝ}
    (ha : ∀ j : Fin k, 0 < 1 + t * d j) (y : Fin k → ℝ) :
    0 ≤ multiGauss d t y :=
  le_of_lt (multiGauss_pos ha y)

private lemma multiGauss_integral {k : ℕ} {d : Fin k → ℝ} {t : ℝ}
    (ha : ∀ j : Fin k, 0 < 1 + t * d j) :
    ∫ y : Fin k → ℝ, multiGauss d t y = 1 := by
  unfold multiGauss
  rw [MeasureTheory.volume_pi, MeasureTheory.integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one fun j _ => gauss1_integral (ha j)

private lemma multiGauss_integrable {k : ℕ} {d : Fin k → ℝ} {t : ℝ}
    (ha : ∀ j : Fin k, 0 < 1 + t * d j) :
    MeasureTheory.Integrable (fun y : Fin k → ℝ => multiGauss d t y) := by
  unfold multiGauss
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod fun j => gauss1_integrable (ha j)

private lemma multiGauss_zero_mul_integral {k : ℕ} (d : Fin k → ℝ) (j₁ j₂ : Fin k) :
    ∫ y : Fin k → ℝ, y j₁ * y j₂ * multiGauss d 0 y = if j₁ = j₂ then 1 else 0 := by
  have h0 : ∀ y : Fin k → ℝ, multiGauss d 0 y = ∏ j : Fin k, gauss1 1 (y j) := fun y => by
    simp [multiGauss]
  simp_rw [h0]
  by_cases hjj : j₁ = j₂
  · subst hjj
    rw [ite_eq_left rfl]
    have hprod : (fun y : Fin k → ℝ => y j₁ * y j₁ * ∏ j : Fin k, gauss1 1 (y j)) =
        fun y => ∏ j : Fin k, (if j =
          j₁ then y j ^ 2 * gauss1 1 (y j) else gauss1 1 (y j)) := by
      ext y
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
      rw [ite_eq_left rfl]
      have herase : ∏ j ∈ Finset.univ.erase j₁,
          (if j = j₁ then y j ^ 2 * gauss1 1 (y j) else gauss1 1 (y j)) =
          ∏ j ∈ Finset.univ.erase j₁, gauss1 1 (y j) :=
        Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
      rw [herase]; ring
    rw [hprod, MeasureTheory.volume_pi]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun j u => if j = j₁ then u ^ 2 * gauss1 1 u else gauss1 1 u)]
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs
    · exact gauss1_sq_mul_integral zero_lt_one
    · exact gauss1_integral zero_lt_one
  · rw [ite_eq_right hjj]
    have hprod : (fun y : Fin k → ℝ => y j₁ * y j₂ * ∏ j : Fin k, gauss1 1 (y j)) =
        fun y => ∏ j : Fin k,
          (if j = j₁ then y j * gauss1 1 (y j)
           else if j = j₂ then y j * gauss1 1 (y j) else gauss1 1 (y j)) := by
      ext y
      have hmem2 : j₂ ∈ Finset.univ.erase j₁ :=
        Finset.mem_erase.mpr ⟨Ne.symm hjj, Finset.mem_univ j₂⟩
      have hlhs : ∏ j : Fin k, gauss1 1 (y j) =
          gauss1 1 (y j₁) * (gauss1 1 (y j₂) *
            ∏ j ∈ (Finset.univ.erase j₁).erase j₂, gauss1 1 (y j)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁),
          ← Finset.mul_prod_erase _ _ hmem2]
      have hrhs : ∏ j : Fin k,
          (if j = j₁ then y j * gauss1 1 (y j)
           else if j = j₂ then y j * gauss1 1 (y j) else gauss1 1 (y j)) =
          (y j₁ * gauss1 1 (y j₁)) * ((y j₂ * gauss1 1 (y j₂)) *
            ∏ j ∈ (Finset.univ.erase j₁).erase j₂, gauss1 1 (y j)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁),
          ← Finset.mul_prod_erase _ _ hmem2, ite_eq_left rfl, ite_eq_right (Ne.symm hjj), ite_eq_left rfl]
        congr 2
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne2 : j ≠ j₂ := Finset.ne_of_mem_erase hj
        have hne1 : j ≠ j₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        rw [ite_eq_right hne1, ite_eq_right hne2]
      rw [hlhs, hrhs]; ring
    rw [hprod, MeasureTheory.volume_pi]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun j u =>
        if j = j₁ then u * gauss1 1 u
        else if j = j₂ then u * gauss1 1 u else gauss1 1 u)]
    exact Finset.prod_eq_zero (Finset.mem_univ j₁)
      (by simp only [↓reduceIte]; exact gauss1_mul_integral 1)

private lemma hasDerivAt_multiGauss_t {k : ℕ} {d : Fin k → ℝ} {t : ℝ}
    (ha : ∀ j : Fin k, 0 < 1 + t * d j) (y : Fin k → ℝ) :
    HasDerivAt (fun s => multiGauss d s y) (multiGaussT1 d t y * multiGauss d t y) t := by
  unfold multiGauss
  have hfact : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun s => gauss1 (1 + s * d j) (y j))
        (d j * (y j ^ 2 / (2 * (1 + t * d j) ^ 2) - 1 / (2 * (1 + t * d j))) *
          gauss1 (1 + t * d j) (y j)) t := fun j _ => by
    have hlin : HasDerivAt (fun s : ℝ => 1 + s * d j) (d j) t := by
      simpa using ((hasDerivAt_id t).mul_const (d j)).const_add 1
    refine ((hasDerivAt_gauss1_a (ha j) (y j)).comp t hlin).congr_deriv ?_
    ring
  have hprod : HasDerivAt (fun s => ∏ j : Fin k, gauss1 (1 + s * d j) (y j)) _ t :=
    (HasDerivAt.finsetProd hfact).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp [Finset.prod_apply])
  refine hprod.congr_deriv ?_
  unfold multiGaussT1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  ring

private lemma hasDerivAt_multiGauss_shift {k : ℕ} {d : Fin k → ℝ} {t : ℝ}
    (ha : ∀ j : Fin k, 0 < 1 + t * d j) (y w : Fin k → ℝ) (s : ℝ) :
    HasDerivAt (fun r => multiGauss d t (y - r • w))
      ((∑ j : Fin k, ((y j - s * w j) / (1 + t * d j)) * w j) *
        multiGauss d t (y - s • w)) s := by
  unfold multiGauss
  have hfact : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun r => gauss1 (1 + t * d j) (y j - r * w j))
        ((((y j - s * w j) / (1 + t * d j)) * w j) *
          gauss1 (1 + t * d j) (y j - s * w j)) s := fun j _ => by
    have hlin : HasDerivAt (fun r : ℝ => y j - r * w j) (-w j) s := by
      have h0 : HasDerivAt (fun r : ℝ => r * w j) (w j) s := by
        simpa using (hasDerivAt_id s).mul_const (w j)
      exact hasDerivAt_const_sub (y j) h0
    refine ((hasDerivAt_gauss1_u (ha j) (y j - s * w j)).comp s hlin).congr_deriv ?_
    ring
  have hprod : HasDerivAt (fun r => ∏ j : Fin k, gauss1 (1 + t * d j) ((y - r • w) j)) _ s :=
    (HasDerivAt.finsetProd hfact).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => by simp [Finset.prod_apply])
  refine hprod.congr_deriv ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma pow_mul_exp_neg_le (m : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    r ^ m * Real.exp (-c * r) ≤
      ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * r) := by
  have hx : 0 ≤ (c / 2) * r := by positivity
  have hexp : ((c / 2) * r) ^ m / (m.factorial : ℝ) ≤ Real.exp ((c / 2) * r) :=
    Real.pow_div_factorial_le_exp _ hx m
  rw [mul_pow] at hexp
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hc_pos : (0 : ℝ) < (c / 2) ^ m := by positivity
  have h1 : r ^ m ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * r) := by
    rw [div_le_iff₀ hm_pos] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    nlinarith
  calc r ^ m * Real.exp (-c * r)
      ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp ((c / 2) * r) * Real.exp (-c * r) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    _ = ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * r) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma multiGauss_le_exp {k : ℕ} {d : Fin k → ℝ} {t aMin aMax : ℝ}
    (haMin : 0 < aMin) (haMax : 0 < aMax)
    (ha : ∀ j : Fin k, aMin ≤ 1 + t * d j ∧ 1 + t * d j ≤ aMax) (y : Fin k → ℝ) :
    multiGauss d t y ≤
      ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k *
        Real.exp (-(1 / (2 * aMax)) * (y ⬝ᵥ y)) := by
  unfold multiGauss
  have hterm : ∀ j : Fin k, gauss1 (1 + t * d j) (y j) ≤
      (Real.sqrt (2 * Real.pi * aMin))⁻¹ * Real.exp (-(1 / (2 * aMax)) * (y j) ^ 2) := fun j =>
        by
    unfold gauss1
    have h1 : (Real.sqrt (2 * Real.pi * (1 + t * d j)))⁻¹ ≤
      (Real.sqrt (2 * Real.pi * aMin))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [(ha j).1, Real.pi_pos]))
    have h2 : Real.exp (-(y j) ^ 2 / (2 * (1 + t * d j))) ≤
        Real.exp (-(1 / (2 * aMax)) * (y j) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hpos1 : 0 < 2 * (1 + t * d j) := by linarith [(ha j).1]
      have hpos2 : 0 < 2 * aMax := by positivity
      have hinv : (2 * aMax)⁻¹ ≤ (2 * (1 + t * d j))⁻¹ :=
        inv_anti₀ hpos1 (by linarith [(ha j).2])
      have hmul := mul_le_mul_of_nonneg_right hinv (sq_nonneg (y j))
      have hl : -(y j) ^ 2 / (2 * (1 + t * d j)) = -((2 * (1 + t * d j))⁻¹ * (y j) ^ 2) := by
        ring
      have hr : -(1 / (2 * aMax)) * (y j) ^ 2 = -((2 * aMax)⁻¹ * (y j) ^ 2) := by ring
      linarith
    exact mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) (by positivity)
  calc ∏ j : Fin k, gauss1 (1 + t * d j) (y j)
      ≤ ∏ j : Fin k, ((Real.sqrt (2 * Real.pi * aMin))⁻¹ *
          Real.exp (-(1 / (2 * aMax)) * (y j) ^ 2)) :=
        Finset.prod_le_prod₀ (fun j _ => gauss1_nonneg (lt_of_lt_of_le haMin (ha j).1) (y j))
          (fun j _ => hterm j)
    _ = ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k *
          ∏ j : Fin k, Real.exp (-(1 / (2 * aMax)) * (y j) ^ 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k *
          Real.exp (-(1 / (2 * aMax)) * (y ⬝ᵥ y)) := by
        rw [← Real.exp_sum]
        congr 2
        rw [← Finset.mul_sum]
        congr 1
        simp [dotProduct, sq]

private lemma affine_bounds_of_pos {k : ℕ} (hk : 0 < k) (d : Fin k → ℝ)
    (hd : ∀ j : Fin k, 0 < 1 + d j) :
    ∃ aMin aMax : ℝ, 0 < aMin ∧ 0 < aMax ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin k, aMin ≤ 1 + t * d j ∧ 1 + t * d j ≤
        aMax := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  let aMin : ℝ := min 1 (Finset.univ.inf' hne (fun j => 1 + d j))
  let aMax : ℝ := max 1 (Finset.univ.sup' hne (fun j => 1 + d j))
  have haMin_pos : 0 < aMin := by
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    exact fun j _ => hd j
  have haMax_pos : 0 < aMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨aMin, aMax, haMin_pos, haMax_pos, fun t ht j => ?_⟩
  have h1 : aMin ≤ 1 := min_le_left _ _
  have h2 : aMin ≤ 1 + d j := le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ j))
  have h3 : 1 ≤ aMax := le_max_left _ _
  have h4 : 1 + d j ≤ aMax := le_trans (Finset.le_sup' (fun i => 1 + d i) (Finset.mem_univ j))
    (le_max_right _ _)
  have hconv : 1 + t * d j = (1 - t) * 1 + t * (1 + d j) := by ring
  rw [hconv]
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma multiGauss_t_taylor_sum {k : ℕ} (hk : 0 < k) (d : Fin k → ℝ)
    (hd : ∀ j : Fin k, 0 < 1 + d j) :
    ∃ (C_t c₀ : ℝ), 0 < C_t ∧ 0 < c₀ ∧
      ∀ (N : ℕ), 0 < N → ∀ y : Fin k → ℝ,
        |(1 / (N : ℝ)) *
            ∑ m : Fin N, multiGaussT1 d ((m : ℝ) / (N : ℝ)) y *
              multiGauss d ((m : ℝ) / (N : ℝ)) y -
          (multiGauss d 1 y - multiGauss d 0 y)| ≤
          (C_t / (N : ℝ)) * Real.exp (-c₀ * (y ⬝ᵥ y)) := by
  obtain ⟨aMin, aMax, haMin, haMax, ha⟩ := affine_bounds_of_pos hk d hd
  set c : ℝ := 1 / (2 * aMax)
  have hc : 0 < c := by positivity
  set c₀ : ℝ := c / 2
  have hc₀ : 0 < c₀ := by positivity
  set D : ℝ := ∑ j : Fin k, |d j|
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg _
  set A0 : ℝ := ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k
  have hA0_pos : 0 < A0 := by positivity
  set B1 : ℝ := D / (2 * aMin ^ 2)
  set B0 : ℝ := D / (2 * aMin)
  set E1 : ℝ := D ^ 2 / aMin ^ 3
  set E0 : ℝ := D ^ 2 / (2 * aMin ^ 2)
  set K0 : ℝ := E0 + B0 ^ 2
  set K1 : ℝ := E1 + 2 * B0 * B1
  set K2 : ℝ := B1 ^ 2
  have hK0 : 0 ≤ K0 := by positivity
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  set C_t : ℝ :=
    A0 * (K0 + K1 * (1 / (c / 2)) + K2 * (2 / (c / 2) ^ 2)) + 1
  have hCt_pos : 0 < C_t := by positivity
  refine ⟨C_t, c₀, hCt_pos, hc₀, fun N hN y => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set r : ℝ := y ⬝ᵥ y
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hy_sq : ∀ j : Fin k, y j ^ 2 ≤ r := fun j => by
    calc y j ^ 2 = y j * y j := sq _
      _ ≤ ∑ i : Fin k, y i * y i :=
        Finset.single_le_sum (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  let T1' : ℝ → ℝ := fun s =>
    ∑ j : Fin k, d j ^ 2 * (1 / (2 * (1 + s * d j) ^ 2) - y j ^ 2 / (1 + s * d j) ^ 3)
  have hT1_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => multiGaussT1 d u y) (T1' s) s := fun s hs => by
    unfold multiGaussT1
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        HasDerivAt (fun u => d j * (y j ^ 2 / (2 * (1 + u * d j) ^ 2) - 1 / (2 * (1 + u * d j))))
          (d j ^ 2 * (1 / (2 * (1 + s * d j) ^ 2) - y j ^ 2 / (1 + s * d j) ^ 3)) s := by
      intro j _
      have haj : 0 < 1 + s * d j := lt_of_lt_of_le haMin (ha s hs j).1
      have hlin : HasDerivAt (fun u : ℝ => 1 + u * d j) (d j) s := by
        simpa using ((hasDerivAt_id s).mul_const (d j)).const_add 1
      have hden2 : HasDerivAt (fun u : ℝ => 2 * (1 + u * d j) ^ 2)
          (4 * (1 + s * d j) * d j) s := by
        refine ((hlin.pow 2).const_mul (2 : ℝ)).congr_deriv ?_; ring
      have hq1 : HasDerivAt (fun u : ℝ => y j ^ 2 / (2 * (1 + u * d j) ^ 2))
          (-(y j ^ 2 * d j) / (1 + s * d j) ^ 3) s := by
        refine ((hasDerivAt_const s (y j ^ 2)).div hden2 (by positivity)).congr_deriv ?_
        field_simp [ne_of_gt haj]; ring
      have hden1 : HasDerivAt (fun u : ℝ => 2 * (1 + u * d j)) (2 * d j) s := by
        refine (hlin.const_mul (2 : ℝ)).congr_deriv ?_; ring
      have hq2 : HasDerivAt (fun u : ℝ => 1 / (2 * (1 + u * d j)))
          (-d j / (2 * (1 + s * d j) ^ 2)) s := by
        refine ((hasDerivAt_const s (1 : ℝ)).div hden1 (by positivity)).congr_deriv ?_
        field_simp [ne_of_gt haj]; ring
      refine ((hq1.sub hq2).const_mul (d j)).congr_deriv ?_
      ring
    exact HasDerivAt.fun_sum hterm
  have hf''_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => multiGaussT1 d u y * multiGauss d u y)
        ((T1' s + multiGaussT1 d s y ^ 2) * multiGauss d s y) s := fun s hs => by
    have haj : ∀ j, 0 < 1 + s * d j := fun j => lt_of_lt_of_le haMin (ha s hs j).1
    refine ((hT1_deriv s hs).mul (hasDerivAt_multiGauss_t haj y)).congr_deriv ?_
    ring
  have hf''_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |(T1' s + multiGaussT1 d s y ^ 2) * multiGauss d s y| ≤
        C_t * Real.exp (-c₀ * r) := fun s hs => by
    have haj : ∀ j, 0 < 1 + s * d j := fun j => lt_of_lt_of_le haMin (ha s hs j).1
    have hT1_le : |multiGaussT1 d s y| ≤ B1 * r + B0 := by
      unfold multiGaussT1
      calc |∑ j : Fin k, d j * (y j ^ 2 / (2 * (1 + s * d j) ^ 2) - 1 / (2 * (1 + s * d j)))|
          ≤ ∑ j : Fin k, |d j * (y j ^ 2 / (2 * (1 + s * d j) ^ 2) - 1 / (2 * (1 + s *
            d j)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, |d j| * (r / (2 * aMin ^ 2) + 1 / (2 * aMin)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have htri : |y j ^ 2 / (2 * (1 + s * d j) ^ 2) - 1 / (2 * (1 + s * d j))| ≤
                y j ^ 2 / (2 * (1 + s * d j) ^ 2) + 1 / (2 * (1 + s * d j)) := by
              have h1 : 0 ≤ y j ^ 2 / (2 * (1 + s * d j) ^ 2) := by
                have := haj j; positivity
              have h2 : 0 ≤ 1 / (2 * (1 + s * d j)) := by
                have := haj j; positivity
              rw [abs_le]; constructor <;> linarith
            have ha1 := (ha s hs j).1
            have hq1 : y j ^ 2 / (2 * (1 + s * d j) ^ 2) ≤ r / (2 * aMin ^ 2) := by
              exact div_le_div₀ hr_nn (hy_sq j) (by positivity) (by nlinarith)
            have hq2 : 1 / (2 * (1 + s * d j)) ≤ 1 / (2 * aMin) := by
              exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
            linarith
        _ = B1 * r + B0 := by
            rw [← Finset.sum_mul]; dsimp only [B1, B0, D]; ring
    have hT1'_le : |T1' s| ≤ E1 * r + E0 := by
      dsimp only [T1']
      calc |∑ j : Fin k, d j ^ 2 * (1 / (2 * (1 + s * d j) ^ 2) - y j ^ 2 / (1 + s * d j) ^ 3)|
          ≤ ∑ j : Fin k, |d j ^ 2 * (1 / (2 * (1 + s * d j) ^ 2) - y j ^ 2 / (1 + s *
            d j) ^ 3)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, (|d j| * D) * (1 / (2 * aMin ^ 2) + r / aMin ^ 3) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hd_le : d j ^ 2 ≤ |d j| * D := by
              have hjD : |d j| ≤ D :=
                Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
              rw [← sq_abs, sq]
              exact mul_le_mul_of_nonneg_left hjD (abs_nonneg _)
            have ha1 := (ha s hs j).1
            have htri : |1 / (2 * (1 + s * d j) ^ 2) - y j ^ 2 / (1 + s * d j) ^ 3| ≤
                1 / (2 * aMin ^ 2) + r / aMin ^ 3 := by
              have h1 : 0 ≤ 1 / (2 * (1 + s * d j) ^ 2) := by have := haj j; positivity
              have h2 : 0 ≤ y j ^ 2 / (1 + s * d j) ^ 3 := by have := haj j; positivity
              have hq1 : 1 / (2 * (1 + s * d j) ^ 2) ≤ 1 / (2 * aMin ^ 2) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
              have hq2 : y j ^ 2 / (1 + s * d j) ^ 3 ≤ r / aMin ^ 3 :=
                div_le_div₀ hr_nn (hy_sq j) (by positivity)
                  (pow_le_pow_left₀ (le_of_lt haMin) ha1 3)
              rw [abs_le]; constructor <;> linarith
            exact mul_le_mul hd_le htri (abs_nonneg _) (by positivity)
        _ = E1 * r + E0 := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            dsimp only [E1, E0, D]; ring
    have hpoly : |T1' s + multiGaussT1 d s y ^ 2| ≤ K0 + K1 * r + K2 * r ^ 2 := by
      have hsq : multiGaussT1 d s y ^ 2 ≤ (B1 * r + B0) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hT1_le 2
      have htri := abs_add_le (T1' s) (multiGaussT1 d s y ^ 2)
      rw [abs_of_nonneg (sq_nonneg (multiGaussT1 d s y))] at htri
      dsimp only [K0, K1, K2]
      nlinarith
    have hmg := multiGauss_le_exp haMin haMax (ha s hs) y
    rw [abs_mul, abs_of_nonneg (multiGauss_nonneg haj y)]
    have hprod : |T1' s + multiGaussT1 d s y ^ 2| * multiGauss d s y ≤
        A0 * (K0 + K1 * r + K2 * r ^ 2) * Real.exp (-c * r) := by
      have h1 := mul_le_mul hpoly hmg (multiGauss_nonneg haj y) (by positivity)
      linarith
    have he0 : Real.exp (-c * r) ≤ Real.exp (-c₀ * r) :=
      Real.exp_le_exp.mpr (by dsimp only [c₀]; nlinarith)
    have he1 := pow_mul_exp_neg_le 1 hc hr_nn
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at he1
    have he2 := pow_mul_exp_neg_le 2 hc hr_nn
    simp only [Nat.factorial_two, Nat.cast_ofNat] at he2
    have hcomb : (K0 + K1 * r + K2 * r ^ 2) * Real.exp (-c * r) ≤
        (K0 + K1 * (1 / (c / 2)) + K2 * (2 / (c / 2) ^ 2)) * Real.exp (-c₀ * r) := by
      have h0' := mul_le_mul_of_nonneg_left he0 hK0
      have h1' := mul_le_mul_of_nonneg_left he1 hK1
      have h2' := mul_le_mul_of_nonneg_left he2 hK2
      dsimp only [c₀]
      linarith
    have hfinal := mul_le_mul_of_nonneg_left hcomb (le_of_lt hA0_pos)
    have hexp_pos : 0 < Real.exp (-c₀ * r) := Real.exp_pos _
    dsimp only [C_t]
    nlinarith
  have hstep : ∀ m : Fin N,
      |multiGauss d (((m : ℕ) + 1 : ℕ) / (N : ℝ)) y - multiGauss d ((m : ℝ) / (N : ℝ)) y -
        (1 / (N : ℝ)) * (multiGaussT1 d ((m : ℝ) / (N : ℝ)) y *
          multiGauss d ((m : ℝ) / (N : ℝ)) y)| ≤
        C_t * Real.exp (-c₀ * r) * (1 / (N : ℝ)) ^ 2 / 2 := fun m => by
    set a : ℝ := (m : ℝ) / (N : ℝ)
    set b : ℝ := (((m : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)
    have hab : a < b := by
      dsimp only [a, b]
      exact div_lt_div_of_pos_right (by push_cast; linarith) hN_pos
    have hba : b - a = 1 / (N : ℝ) := by
      dsimp only [a, b]; push_cast; field_simp [ne_of_gt hN_pos]; ring
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
      intro s hs
      refine ⟨le_trans (by dsimp only [a]; positivity) hs.1,
        le_trans hs.2 ?_⟩
      dsimp only [b]
      rw [div_le_one hN_pos]
      exact_mod_cast Nat.succ_le_of_lt m.isLt
    have ht2 := taylor2_bound (M := C_t * Real.exp (-c₀ * r)) hab
      (fun s hs => hasDerivAt_multiGauss_t
        (fun j => lt_of_lt_of_le haMin (ha s (hsub hs) j).1) y)
      (fun s hs => hf''_deriv s (hsub hs))
      (fun s hs => hf''_bound s (hsub hs))
    rw [hba] at ht2
    convert ht2 using 2
    ring
  have htele : ∑ m : Fin N,
      (multiGauss d (((m : ℕ) + 1 : ℕ) / (N : ℝ)) y - multiGauss d ((m : ℝ) /
        (N : ℝ)) y) =
      multiGauss d 1 y - multiGauss d 0 y := by
    rw [Fin.sum_univ_eq_sum_range
      (fun m =>
        multiGauss d ((m + 1 : ℕ) / (N : ℝ)) y - multiGauss d ((m : ℝ) / (N : ℝ)) y)]
    rw [Finset.sum_range_sub (fun m => multiGauss d ((m : ℝ) / (N : ℝ)) y) N]
    simp [div_self (ne_of_gt hN_pos)]
  have hdiff : (1 / (N : ℝ)) *
      ∑ m : Fin N, multiGaussT1 d ((m : ℝ) / (N : ℝ)) y * multiGauss d ((m : ℝ) /
        (N : ℝ)) y -
      (multiGauss d 1 y - multiGauss d 0 y) =
      -(∑ m : Fin N, (multiGauss d (((m : ℕ) + 1 : ℕ) / (N : ℝ)) y -
        multiGauss d ((m : ℝ) / (N : ℝ)) y -
        (1 / (N : ℝ)) * (multiGaussT1 d ((m : ℝ) / (N : ℝ)) y *
          multiGauss d ((m : ℝ) / (N : ℝ)) y))) := by
    rw [Finset.sum_sub_distrib, htele, ← Finset.mul_sum]; ring
  rw [hdiff, abs_neg]
  calc |∑ m : Fin N, (multiGauss d (((m : ℕ) + 1 : ℕ) / (N : ℝ)) y -
          multiGauss d ((m : ℝ) / (N : ℝ)) y -
          (1 / (N : ℝ)) * (multiGaussT1 d ((m : ℝ) / (N : ℝ)) y *
            multiGauss d ((m : ℝ) / (N : ℝ)) y))|
      ≤ ∑ m : Fin N, |multiGauss d (((m : ℕ) + 1 : ℕ) / (N : ℝ)) y -
          multiGauss d ((m : ℝ) / (N : ℝ)) y -
          (1 / (N : ℝ)) * (multiGaussT1 d ((m : ℝ) / (N : ℝ)) y *
            multiGauss d ((m : ℝ) / (N : ℝ)) y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin N, C_t * Real.exp (-c₀ * r) * (1 / (N : ℝ)) ^ 2 / 2 :=
        Finset.sum_le_sum fun m _ => hstep m
    _ = (N : ℝ) * (C_t * Real.exp (-c₀ * r) * (1 / (N : ℝ)) ^ 2 / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_t / (N : ℝ)) * Real.exp (-c₀ * r) := by
        have heq : (N : ℝ) * (C_t * Real.exp (-c₀ * r) * (1 / (N : ℝ)) ^ 2 / 2) =
            (C_t / (N : ℝ)) * Real.exp (-c₀ * r) / 2 := by
          field_simp [ne_of_gt hN_pos]
        rw [heq]
        have hpos : 0 ≤ (C_t / (N : ℝ)) * Real.exp (-c₀ * r) := by positivity
        linarith

private lemma multiGauss_shift_d3_bound {k : ℕ} {d : Fin k → ℝ}
    {aMin aMax : ℝ} (haMin : 0 < aMin) (haMax : 0 < aMax)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin k, aMin ≤ 1 + t * d j ∧ 1 + t * d j ≤
      aMax)
    (w : Fin k → ℝ) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (y : Fin k → ℝ) {s : ℝ}, 0 ≤ s → s ≤ 1 →
        |((∑ j : Fin k, ((y j - s * w j) / (1 + t * d j)) * w j) ^ 3 +
            3 * (-(∑ j : Fin k, w j ^ 2 / (1 + t * d j))) *
              (∑ j : Fin k, ((y j - s * w j) / (1 + t * d j)) * w j)) *
            multiGauss d t (y - s • w)| ≤
          C_w * Real.exp (-(1 / (8 * aMax)) * (y ⬝ᵥ y)) := by
  set c : ℝ := 1 / (2 * aMax)
  have hc : 0 < c := by positivity
  set c_half : ℝ := c / 2
  have hc_half : 0 < c_half := by positivity
  set c₁ : ℝ := c_half / 2
  have hc₁_eq : c₁ = 1 / (8 * aMax) := by dsimp only [c₁, c_half, c]; ring
  set A0 : ℝ := ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k * Real.exp (c * (w ⬝ᵥ w))
  have hA0_pos : 0 < A0 := by positivity
  set W1 : ℝ := ∑ j : Fin k, |w j|
  set W2 : ℝ := ∑ j : Fin k, w j ^ 2
  have hW1 : 0 ≤ W1 := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hW2 : 0 ≤ W2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  set B : ℝ := (W1 + W2) / aMin + 1
  have hB : 0 < B := by positivity
  set K_bound : ℝ := B ^ 3 + 3 * (W2 / aMin) * B
  have hK_nn : 0 ≤ K_bound := by positivity
  let M1 : ℝ := 3 * (1 / (c_half / 2))
  let M2 : ℝ := 3 * (2 / (c_half / 2) ^ 2)
  let M3 : ℝ := 6 / (c_half / 2) ^ 3
  set C_w : ℝ := A0 * K_bound * (1 + M1 + M2 + M3) + 1
  have hCw_pos : 0 < C_w := by positivity
  refine ⟨C_w, hCw_pos, fun t ht y s hs0 hs1 => ?_⟩
  have haj : ∀ j : Fin k, 0 < 1 + t * d j := fun j => lt_of_lt_of_le haMin (ha t ht j).1
  set r : ℝ := y ⬝ᵥ y
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  set S1s : ℝ := ∑ j : Fin k, ((y j - s * w j) / (1 + t * d j)) * w j
  set K2 : ℝ := -(∑ j : Fin k, w j ^ 2 / (1 + t * d j))
  have hS1_le : |S1s| ≤ B * (1 + r) := by
    dsimp only [S1s]
    calc |∑ j : Fin k, ((y j - s * w j) / (1 + t * d j)) * w j|
        ≤ ∑ j : Fin k, |((y j - s * w j) / (1 + t * d j)) * w j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, ((1 + r) * |w j| + w j ^ 2) / aMin := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_div, abs_of_pos (haj j), div_mul_eq_mul_div]
          refine div_le_div₀ (by positivity) ?_ haMin (ha t ht j).1
          have hy_le : |y j| ≤ 1 + r := by
            have hsq : y j ^ 2 ≤ r := by
              calc y j ^ 2 = y j * y j := sq _
                _ ≤ ∑ i : Fin k, y i * y i :=
                  Finset.single_le_sum (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
            have h1 : |y j| ≤ 1 + |y j| ^ 2 := by nlinarith [sq_nonneg (|y j| - 1)]
            rw [sq_abs] at h1; linarith
          have htri : |y j - s * w j| ≤ |y j| + |w j| := by
            have hsw : |s * w j| ≤ |w j| := by
              rw [abs_mul, abs_of_nonneg hs0]
              exact mul_le_of_le_one_left (abs_nonneg _) hs1
            have := abs_sub (y j) (s * w j)
            linarith
          have hle : |y j - s * w j| ≤ (1 + r) + |w j| := by linarith
          have hmul := mul_le_mul_of_nonneg_right hle (abs_nonneg (w j))
          rw [add_mul, ← sq, sq_abs] at hmul
          exact hmul
      _ = ((1 + r) * W1 + W2) / aMin := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ B * (1 + r) := by
          dsimp only [B]
          have h1 : (1 + r) * W1 + W2 ≤ (W1 + W2) * (1 + r) := by nlinarith
          have h2 := div_le_div_of_nonneg_right h1 (le_of_lt haMin)
          have h3 : (W1 + W2) * (1 + r) / aMin = ((W1 + W2) / aMin) * (1 + r) := by ring
          nlinarith
  have hK2_le : |K2| ≤ W2 / aMin := by
    dsimp only [K2]
    rw [abs_neg, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (le_of_lt (haj j)))]
    calc ∑ j : Fin k, w j ^ 2 / (1 + t * d j)
        ≤ ∑ j : Fin k, w j ^ 2 / aMin :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (sq_nonneg _) haMin (ha t ht j).1
      _ = W2 / aMin := by rw [← Finset.sum_div]
  have hpoly : |S1s ^ 3 + 3 * K2 * S1s| ≤ K_bound * (1 + r) ^ 3 := by
    have h1 : |S1s ^ 3| ≤ B ^ 3 * (1 + r) ^ 3 := by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hS1_le 3
    have h2 : |3 * K2 * S1s| ≤ 3 * (W2 / aMin) * B * (1 + r) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1r : 1 + r ≤ (1 + r) ^ 3 := by
        have hexp : (1 + r) ^ 3 - (1 + r) = (1 + r) * (r ^ 2 + 2 * r) := by ring
        have hnn : 0 ≤ (1 + r) * (r ^ 2 + 2 * r) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      have hmul1 : 3 * |K2| ≤ 3 * (W2 / aMin) := by linarith
      have hmul2 := mul_le_mul hmul1 hS1_le (abs_nonneg _) (by positivity)
      have hmul3 : 3 * (W2 / aMin) * (B * (1 + r)) ≤ 3 * (W2 / aMin) * B * (1 + r) ^ 3 := by
        have hcoef : 0 ≤ 3 * (W2 / aMin) * B := by positivity
        have := mul_le_mul_of_nonneg_left h1r hcoef
        linarith
      linarith
    have htri := abs_add_le (S1s ^ 3) (3 * K2 * S1s)
    dsimp only [K_bound]
    linarith
  have hshift_dot : (1 / 2) * r - (w ⬝ᵥ w) ≤ (y - s • w) ⬝ᵥ (y - s • w) := by
    have hcoord : ∀ j : Fin k, (1 / 2) * (y j * y j) - (w j * w j) ≤
        (y j - s * w j) * (y j - s * w j) := fun j => by
      have hsq1 : 0 ≤ (y j - 2 * (s * w j)) ^ 2 := sq_nonneg _
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      have hsw : (s * w j) ^ 2 ≤ w j * w j := by
        have : (s * w j) ^ 2 = s ^ 2 * (w j * w j) := by ring
        nlinarith [mul_self_nonneg (w j)]
      nlinarith
    calc (1 / 2) * r - (w ⬝ᵥ w)
        = ∑ j : Fin k, ((1 / 2) * (y j * y j) - w j * w j) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      _ ≤ ∑ j : Fin k, (y j - s * w j) * (y j - s * w j) :=
          Finset.sum_le_sum fun j _ => hcoord j
      _ = (y - s • w) ⬝ᵥ (y - s • w) := rfl
  have hf_le : multiGauss d t (y - s • w) ≤ A0 * Real.exp (-c_half * r) := by
    have hmg := multiGauss_le_exp haMin haMax (ha t ht) (y - s • w)
    have hexp : Real.exp (-c * ((y - s • w) ⬝ᵥ (y - s • w))) ≤
        Real.exp (c * (w ⬝ᵥ w)) * Real.exp (-c_half * r) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcm := mul_le_mul_of_nonneg_left hshift_dot (le_of_lt hc)
      dsimp only [c_half]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp
      (show (0 : ℝ) ≤ ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k by positivity)
    dsimp only [A0]
    linarith
  rw [abs_mul, abs_of_nonneg (multiGauss_nonneg haj (y - s • w)), ← hc₁_eq]
  have hprod : |S1s ^ 3 + 3 * K2 * S1s| * multiGauss d t (y - s • w) ≤
      A0 * K_bound * ((1 + r) ^ 3 * Real.exp (-c_half * r)) := by
    have h1 := mul_le_mul hpoly hf_le (multiGauss_nonneg haj (y - s • w)) (by positivity)
    linarith
  have he0 : Real.exp (-c_half * r) ≤ Real.exp (-c₁ * r) :=
    Real.exp_le_exp.mpr (by dsimp only [c₁]; linarith [mul_nonneg (le_of_lt hc_half) hr_nn])
  have he1 := pow_mul_exp_neg_le 1 hc_half hr_nn
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at he1
  have he2 := pow_mul_exp_neg_le 2 hc_half hr_nn
  simp only [Nat.factorial_two, Nat.cast_ofNat] at he2
  have he3 := pow_mul_exp_neg_le 3 hc_half hr_nn
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfac3] at he3
  have hexp_poly : (1 + r) ^ 3 * Real.exp (-c_half * r) ≤
      (1 + M1 + M2 + M3) * Real.exp (-c₁ * r) := by
    have hexpand : (1 + r) ^ 3 * Real.exp (-c_half * r) =
        Real.exp (-c_half * r) + 3 * (r * Real.exp (-c_half * r)) +
        3 * (r ^ 2 * Real.exp (-c_half * r)) + r ^ 3 * Real.exp (-c_half * r) := by ring
    rw [hexpand]
    dsimp only [M1, M2, M3, c₁]
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hexp_poly (show (0 : ℝ) ≤ A0 * K_bound by positivity)
  have hexp_pos : 0 < Real.exp (-c₁ * r) := Real.exp_pos _
  dsimp only [C_w]
  linarith

private lemma multiGauss_shift_taylor {k : ℕ} (hk : 0 < k) (d : Fin k → ℝ)
    (hd : ∀ j : Fin k, 0 < 1 + d j) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ w : Fin k → ℝ, ∃ C_w : ℝ, 0 < C_w ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (y : Fin k → ℝ) {h : ℝ}, 0 < h → h ≤ 1 →
        |multiGauss d t (y - h • w) - multiGauss d t y -
          h * ((∑ j : Fin k, (y j / (1 + t * d j)) * w j) * multiGauss d t y) -
          (h ^ 2 / 2) * (((∑ j : Fin k, (y j / (1 + t * d j)) * w j) ^ 2 -
            ∑ j : Fin k, w j ^ 2 / (1 + t * d j)) * multiGauss d t y)| ≤
          C_w * h ^ 3 * Real.exp (-c₁ * (y ⬝ᵥ y)) := by
  obtain ⟨aMin, aMax, haMin, haMax, ha⟩ := affine_bounds_of_pos hk d hd
  set c₁ : ℝ := 1 / (8 * aMax)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁, fun w => ?_⟩
  obtain ⟨C_w, hCw_pos, hCw⟩ := multiGauss_shift_d3_bound haMin haMax ha w
  refine ⟨C_w, hCw_pos, fun t ht y h hh hh1 => ?_⟩
  have haj : ∀ j : Fin k, 0 < 1 + t * d j := fun j => lt_of_lt_of_le haMin (ha t ht j).1
  let S1 : ℝ → ℝ := fun s => ∑ j : Fin k, ((y j - s * w j) / (1 + t * d j)) * w j
  set K2 : ℝ := -(∑ j : Fin k, w j ^ 2 / (1 + t * d j))
  have hS1_deriv : ∀ s : ℝ, HasDerivAt S1 K2 s := fun s => by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        HasDerivAt (fun u : ℝ => ((y j - u * w j) / (1 + t * d j)) * w j)
          (-(w j ^ 2 / (1 + t * d j))) s := fun j _ => by
      have h0 : HasDerivAt (fun u : ℝ => u * w j) (w j) s := by
        simpa using (hasDerivAt_id s).mul_const (w j)
      have h1 := ((hasDerivAt_const_sub (y j) h0).div_const (1 + t * d j)).mul_const (w j)
      refine h1.congr_deriv ?_; ring
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    dsimp only [K2]; rw [Finset.sum_neg_distrib]
  let f : ℝ → ℝ := fun s => multiGauss d t (y - s • w)
  let f' : ℝ → ℝ := fun s => S1 s * f s
  let f'' : ℝ → ℝ := fun s => (S1 s ^ 2 + K2) * f s
  let f''' : ℝ → ℝ := fun s => (S1 s ^ 3 + 3 * K2 * S1 s) * f s
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt f (f' s) s := fun s _ =>
    hasDerivAt_multiGauss_shift haj y w s
  have hf' : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt f' (f'' s) s := fun s hs => by
    refine ((hS1_deriv s).mul (hf s hs)).congr_deriv ?_
    dsimp only [f'']; ring
  have hf'' : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt f'' (f''' s) s := fun s hs => by
    have h1 : HasDerivAt (fun u => S1 u ^ 2 + K2) (2 * S1 s * K2) s := by
      refine (((hS1_deriv s).pow 2).add_const K2).congr_deriv ?_; ring
    refine (h1.mul (hf s hs)).congr_deriv ?_
    dsimp only [f''']; ring
  have ht3 := taylor3_bound (M := C_w * Real.exp (-c₁ * (y ⬝ᵥ y))) hh hf hf' hf''
    (fun s hs => hCw t ht y hs.1 (le_trans hs.2 hh1))
  have hf0 : f 0 = multiGauss d t y := by simp [f]
  have hS10 : S1 0 = ∑ j : Fin k, (y j / (1 + t * d j)) * w j := by simp [S1]
  have hf'0 : f' 0 = S1 0 * multiGauss d t y := by dsimp only [f']; rw [hf0]
  have hf''0 : f'' 0 = (S1 0 ^ 2 + K2) * multiGauss d t y := by dsimp only [f'']; rw [hf0]
  rw [hf0, hf'0, hf''0, sub_zero] at ht3
  have hdiv6 : C_w * Real.exp (-c₁ * (y ⬝ᵥ y)) * h ^ 3 / 6 ≤
      C_w * h ^ 3 * Real.exp (-c₁ * (y ⬝ᵥ y)) := by
    have : 0 ≤ C_w * h ^ 3 * Real.exp (-c₁ * (y ⬝ᵥ y)) := by positivity
    linarith
  have hre : f h - multiGauss d t y - (S1 0 * multiGauss d t y) * h -
      ((S1 0 ^ 2 + K2) * multiGauss d t y) * h ^ 2 / 2 =
      multiGauss d t (y - h • w) - multiGauss d t y -
      h * (S1 0 * multiGauss d t y) -
      (h ^ 2 / 2) * ((S1 0 ^ 2 + K2) * multiGauss d t y) := by
    dsimp only [f]; ring
  rw [hre, hS10] at ht3
  have hK2_rw : (∑ j : Fin k, (y j / (1 + t * d j)) * w j) ^ 2 + K2 =
      (∑ j : Fin k, (y j / (1 + t * d j)) * w j) ^ 2 -
        ∑ j : Fin k, w j ^ 2 / (1 + t * d j) := by
    dsimp only [K2]; ring
  rw [hK2_rw] at ht3
  exact le_trans ht3 hdiv6

private lemma multiGauss_conv_taylor {k : ℕ} (hk : 0 < k)
    (P : Matrix (Fin k) (Fin k) ℝ) (hP_det : P.det ≠ 0)
    (d : Fin k → ℝ) (hd : ∀ j : Fin k, 0 < 1 + d j)
    (C : Matrix (Fin k) (Fin k) ℚ)
    (hPdP : P * Matrix.diagonal d * Pᵀ = C.map (Rat.cast : ℚ → ℝ))
    (ν : (Fin k → ℤ) →₀ ℚ)
    (hν0 : ∑ γ ∈ ν.support, ν γ = 0)
    (hν1 : ∀ p : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) = 0)
    (hν2 : ∀ p q : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) * (γ q : ℚ) = C p q) :
    ∃ (C_ν c₁ : ℝ), 0 < C_ν ∧ 0 < c₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (y : Fin k → ℝ) {h : ℝ}, 0 < h → h ≤ 1 →
        |∑ γ ∈ ν.support, (ν γ : ℝ) *
            multiGauss d t (y - h • (P⁻¹ *ᵥ (fun p => (γ p : ℝ)))) -
          h ^ 2 * (multiGaussT1 d t y * multiGauss d t y)| ≤
          C_ν * h ^ 3 * Real.exp (-c₁ * (y ⬝ᵥ y)) := by
  obtain ⟨c₁, hc₁, hshift⟩ := multiGauss_shift_taylor hk d hd
  let wOf : (Fin k → ℤ) → (Fin k → ℝ) := fun γ => P⁻¹ *ᵥ (fun p => (γ p : ℝ))
  choose Cw hCw_pos hCw_bound using fun γ : Fin k → ℤ => hshift (wOf γ)
  set C_ν : ℝ := (∑ γ ∈ ν.support, |(ν γ : ℝ)| * Cw γ) + 1
  have hCν_pos : 0 < C_ν := by
    have hnn : 0 ≤ ∑ γ ∈ ν.support, |(ν γ : ℝ)| * Cw γ :=
      Finset.sum_nonneg fun γ _ => mul_nonneg (abs_nonneg _) (le_of_lt (hCw_pos γ))
    linarith
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_unit
  have hPTinv : Pᵀ * (P⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPinvP, Matrix.transpose_one]
  have hPinvCPinvT : P⁻¹ * C.map (Rat.cast : ℚ → ℝ) * (P⁻¹)ᵀ = Matrix.diagonal d := by
    rw [← hPdP]
    calc P⁻¹ * (P * Matrix.diagonal d * Pᵀ) * (P⁻¹)ᵀ
        = (P⁻¹ * P) * Matrix.diagonal d * (Pᵀ * (P⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hPinvP, hPTinv, Matrix.one_mul, Matrix.mul_one]
  have hν0R : ∑ γ ∈ ν.support, (ν γ : ℝ) = 0 := by exact_mod_cast hν0
  have hν1R : ∀ p : Fin k, ∑ γ ∈ ν.support, (ν γ : ℝ) * (γ p : ℝ) = 0 := fun p => by
    have := congr_arg (Rat.cast : ℚ → ℝ) (hν1 p)
    simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this
  have hν2R : ∀ p q : Fin k,
      ∑ γ ∈ ν.support, (ν γ : ℝ) * (γ p : ℝ) * (γ q : ℝ) = (C p q : ℝ) :=
        fun p q => by
    have := congr_arg (Rat.cast : ℚ → ℝ) (hν2 p q)
    simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this
  have hw1 : ∀ j : Fin k, ∑ γ ∈ ν.support, (ν γ : ℝ) * wOf γ j = 0 := fun j => by
    have h1 : ∑ γ ∈ ν.support, (ν γ : ℝ) * wOf γ j =
        ∑ p : Fin k, P⁻¹ j p * ∑ γ ∈ ν.support, (ν γ : ℝ) * (γ p : ℝ) := by
      simp only [wOf, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun γ _ => ?_; ring
    rw [h1]
    exact Finset.sum_eq_zero fun p _ => by rw [hν1R p, mul_zero]
  have hw2 : ∀ j₁ j₂ : Fin k,
      ∑ γ ∈ ν.support, (ν γ : ℝ) * (wOf γ j₁ * wOf γ j₂) =
        if j₁ = j₂ then d j₁ else 0 := fun j₁ j₂ => by
    have h1 : ∑ γ ∈ ν.support, (ν γ : ℝ) * (wOf γ j₁ * wOf γ j₂) =
        (P⁻¹ * C.map (Rat.cast : ℚ → ℝ) * (P⁻¹)ᵀ) j₁ j₂ := by
      simp only [wOf, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply,
        Matrix.transpose_apply]
      calc ∑ γ ∈ ν.support, (ν γ : ℝ) *
              ((∑ p : Fin k, P⁻¹ j₁ p * (γ p : ℝ)) * (∑ q : Fin k, P⁻¹ j₂ q *
                (γ q : ℝ)))
          = ∑ γ ∈ ν.support, ∑ p : Fin k, ∑ q : Fin k,
              P⁻¹ j₁ p * ((ν γ : ℝ) * (γ p : ℝ) * (γ q : ℝ)) * P⁻¹ j₂ q := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_; ring
        _ = ∑ q : Fin k, (∑ p : Fin k, P⁻¹ j₁ p * (C p q : ℝ)) * P⁻¹ j₂ q := by
            rw [Finset.sum_comm]
            have hswap : ∑ p : Fin k, ∑ γ ∈ ν.support, ∑ q : Fin k,
                P⁻¹ j₁ p * ((ν γ : ℝ) * (γ p : ℝ) * (γ q : ℝ)) * P⁻¹ j₂ q =
                ∑ q : Fin k, ∑ p : Fin k,
                  P⁻¹ j₁ p * (∑ γ ∈ ν.support, (ν γ : ℝ) * (γ p : ℝ) *
                    (γ q : ℝ)) * P⁻¹ j₂ q := by
              trans (∑ p : Fin k, ∑ q : Fin k, ∑ γ ∈ ν.support,
                  P⁻¹ j₁ p * ((ν γ : ℝ) * (γ p : ℝ) * (γ q : ℝ)) * P⁻¹ j₂ q)
              · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
            rw [hswap]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by rw [hν2R p q]
    rw [h1, hPinvCPinvT, Matrix.diagonal_apply]
  refine ⟨C_ν, c₁, hCν_pos, hc₁, fun t ht y h hh hh1 => ?_⟩
  let rem : (Fin k → ℤ) → ℝ := fun γ =>
    multiGauss d t (y - h • wOf γ) - multiGauss d t y -
      h * ((∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) * multiGauss d t y) -
      (h ^ 2 / 2) * (((∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) ^ 2 -
        ∑ j : Fin k, wOf γ j ^ 2 / (1 + t * d j)) * multiGauss d t y)
  have hsum_rem : ∑ γ ∈ ν.support, (ν γ : ℝ) * rem γ =
      ∑ γ ∈ ν.support, (ν γ : ℝ) * multiGauss d t (y - h • wOf γ) -
        h ^ 2 * (multiGaussT1 d t y * multiGauss d t y) := by
    have hterm0 : ∑ γ ∈ ν.support, (ν γ : ℝ) * multiGauss d t y = 0 := by
      rw [← Finset.sum_mul, hν0R, zero_mul]
    have hterm1 : ∑ γ ∈ ν.support, (ν γ : ℝ) *
        (h * ((∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) * multiGauss d t y)) = 0 := by
      have hre : ∑ γ ∈ ν.support, (ν γ : ℝ) *
          (h * ((∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) * multiGauss d t y)) =
          h * multiGauss d t y * ∑ j : Fin k,
            (y j / (1 + t * d j)) * (∑ γ ∈ ν.support, (ν γ : ℝ) * wOf γ j) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => ?_; ring
      rw [hre]
      simp [hw1]
    have hterm2 : ∑ γ ∈ ν.support, (ν γ : ℝ) *
        ((h ^ 2 / 2) * (((∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) ^ 2 -
          ∑ j : Fin k, wOf γ j ^ 2 / (1 + t * d j)) * multiGauss d t y)) =
        h ^ 2 * (multiGaussT1 d t y * multiGauss d t y) := by
      have hsq : ∑ γ ∈ ν.support, (ν γ : ℝ) *
          (∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) ^ 2 =
          ∑ j : Fin k, d j * (y j / (1 + t * d j)) ^ 2 := by
        have hexp : ∑ γ ∈ ν.support, (ν γ : ℝ) *
            (∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) ^ 2 =
            ∑ j₁ : Fin k, ∑ j₂ : Fin k,
              (y j₁ / (1 + t * d j₁)) * (y j₂ / (1 + t * d j₂)) *
                (∑ γ ∈ ν.support, (ν γ : ℝ) * (wOf γ j₁ * wOf γ j₂)) := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun γ _ => ?_; ring
        rw [hexp]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        simp_rw [hw2]
        rw [Finset.sum_eq_single j₁]
        · rw [ite_eq_left rfl]; ring
        · intro j₂ _ hj; rw [ite_eq_right (Ne.symm hj), mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hdiag : ∑ γ ∈ ν.support, (ν γ : ℝ) *
          (∑ j : Fin k, wOf γ j ^ 2 / (1 + t * d j)) =
          ∑ j : Fin k, d j / (1 + t * d j) := by
        have hexp : ∑ γ ∈ ν.support, (ν γ : ℝ) *
            (∑ j : Fin k, wOf γ j ^ 2 / (1 + t * d j)) =
            ∑ j : Fin k, (1 / (1 + t * d j)) *
              (∑ γ ∈ ν.support, (ν γ : ℝ) * (wOf γ j * wOf γ j)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => ?_; ring
        rw [hexp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw2 j j, ite_eq_left rfl]; ring
      have hfactor : ∑ γ ∈ ν.support, (ν γ : ℝ) *
          ((h ^ 2 / 2) * (((∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) ^ 2 -
            ∑ j : Fin k, wOf γ j ^ 2 / (1 + t * d j)) * multiGauss d t y)) =
          (h ^ 2 / 2) * multiGauss d t y *
            ((∑ γ ∈ ν.support, (ν γ : ℝ) *
                (∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) ^ 2) -
              (∑ γ ∈ ν.support, (ν γ : ℝ) *
                (∑ j : Fin k, wOf γ j ^ 2 / (1 + t * d j)))) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun γ _ => ?_; ring
      rw [hfactor, hsq, hdiag, ← Finset.sum_sub_distrib]
      unfold multiGaussT1
      rw [show h ^ 2 * ((∑ j : Fin k, d j * (y j ^ 2 / (2 * (1 + t * d j) ^ 2) -
          1 / (2 * (1 + t * d j)))) * multiGauss d t y) =
          (h ^ 2 / 2) * multiGauss d t y *
            (∑ j : Fin k, (d j * (y j / (1 + t * d j)) ^ 2 - d j / (1 + t * d j))) by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; field_simp]
    have hsplit : ∑ γ ∈ ν.support, (ν γ : ℝ) * rem γ =
        (∑ γ ∈ ν.support, (ν γ : ℝ) * multiGauss d t (y - h • wOf γ)) -
        (∑ γ ∈ ν.support, (ν γ : ℝ) * multiGauss d t y) -
        (∑ γ ∈ ν.support, (ν γ : ℝ) *
          (h * ((∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) * multiGauss d t y))) -
        (∑ γ ∈ ν.support, (ν γ : ℝ) *
          ((h ^ 2 / 2) * (((∑ j : Fin k, (y j / (1 + t * d j)) * wOf γ j) ^ 2 -
            ∑ j : Fin k, wOf γ j ^ 2 / (1 + t * d j)) * multiGauss d t y))) := by
      simp_rw [rem, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hterm0, hterm1, hterm2]; ring
  rw [← hsum_rem]
  calc |∑ γ ∈ ν.support, (ν γ : ℝ) * rem γ|
      ≤ ∑ γ ∈ ν.support, |(ν γ : ℝ) * rem γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ γ ∈ ν.support, |(ν γ : ℝ)| * (Cw γ * h ^ 3 * Real.exp (-c₁ *
        (y ⬝ᵥ y))) := by
        refine Finset.sum_le_sum fun γ _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hCw_bound γ t ht y hh hh1) (abs_nonneg _)
    _ = (∑ γ ∈ ν.support, |(ν γ : ℝ)| * Cw γ) * h ^ 3 * Real.exp (-c₁ *
        (y ⬝ᵥ y)) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
    _ ≤ C_ν * h ^ 3 * Real.exp (-c₁ * (y ⬝ᵥ y)) := by
        have hpos : 0 ≤ h ^ 3 * Real.exp (-c₁ * (y ⬝ᵥ y)) := by positivity
        dsimp only [C_ν]
        nlinarith

/-! ### Stage 4.4: Discrete exponential sums, Riemann sums, and lattice weight construction -/

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ q ∈ Finset.range M, r ^ q ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  rw [show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by
    have : r - 1 = -(1 - r) := by ring
    rw [this, div_neg]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 M]) (le_of_lt hden)

private lemma discrete_exp_pos_block_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (M₁ M : ℕ) (hM : M₁ ≤ M) :
    (1 / (n : ℝ)) *
        ∑ m ∈ Finset.Ioc ((M₁ * n : ℕ) : ℤ) ((M * n : ℕ) : ℤ),
          Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) ≤
      Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ m ∈ Finset.Ioc ((M₁ * n : ℕ) : ℤ) ((M * n : ℕ) : ℤ),
      Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) ≤
        Real.exp (-c * (((m.toNat - 1) / n : ℕ) : ℝ)) := fun m hm => by
    have hm1 : ((M₁ * n : ℕ) : ℤ) < m := (Finset.mem_Ioc.mp hm).1
    have hm_pos : (0 : ℤ) < m := lt_of_le_of_lt (Nat.cast_nonneg _) hm1
    have hm_nat : 1 ≤ m.toNat := by omega
    have hq_le : (((m.toNat - 1) / n : ℕ) : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have h1 : (m.toNat - 1) / n * n ≤ m.toNat :=
        le_trans (Nat.div_mul_le_self (m.toNat - 1) n) (Nat.sub_le _ _)
      have h2 : (m.toNat : ℝ) = (m : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (le_of_lt hm_pos)
      rw [← h2]
      exact_mod_cast h1
    have hq_sq : (((m.toNat - 1) / n : ℕ) : ℝ) ≤ ((m : ℝ) / (n : ℝ)) ^ 2 := by
      set q : ℕ := (m.toNat - 1) / n
      have hq_le_sq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
        rcases eq_or_ne q 0 with hq0 | hq0
        · rw [hq0]; simp
        · have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0
          nlinarith
      exact le_trans hq_le_sq (pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le 2)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hsum_le : ∑ m ∈ Finset.Ioc ((M₁ * n : ℕ) : ℤ) ((M * n : ℕ) : ℤ),
      Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) ≤
      ∑ m ∈ Finset.Ioc ((M₁ * n : ℕ) : ℤ) ((M * n : ℕ) : ℤ),
        Real.exp (-c * (((m.toNat - 1) / n : ℕ) : ℝ)) :=
    Finset.sum_le_sum hterm
  have hgroup : ∑ m ∈ Finset.Ioc ((M₁ * n : ℕ) : ℤ) ((M * n : ℕ) : ℤ),
      Real.exp (-c * (((m.toNat - 1) / n : ℕ) : ℝ)) =
      (n : ℝ) * ∑ q ∈ Finset.Ico M₁ M, Real.exp (-c * (q : ℝ)) := by
    have hbij : ∑ m ∈ Finset.Ioc ((M₁ * n : ℕ) : ℤ) ((M * n : ℕ) : ℤ),
        Real.exp (-c * (((m.toNat - 1) / n : ℕ) : ℝ)) =
        ∑ j ∈ Finset.Ico (M₁ * n) (M * n), Real.exp (-c * ((j / n : ℕ) : ℝ)) := by
      refine Finset.sum_nbij' (fun m => m.toNat - 1) (fun j => (j + 1 : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
        rw [Finset.mem_Ico]; omega
      · intro j hj
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        rw [Finset.mem_Ioc]; omega
      · intro m hm
        have h1 := (Finset.mem_Ioc.mp hm).1; omega
      · intro j _; omega
      · intro m _; rfl
    rw [hbij]
    have hpart : ∑ j ∈ Finset.Ico (M₁ * n) (M * n), Real.exp (-c * ((j / n : ℕ) : ℝ)) =
        ∑ q ∈ Finset.Ico M₁ M, ∑ r ∈ Finset.range n,
          Real.exp (-c * (((q * n + r) / n : ℕ) : ℝ)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun j => (j / n, j % n)) (fun p => p.1 * n + p.2) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
        refine ⟨⟨Nat.le_div_iff_mul_le hn |>.mpr h1, (Nat.div_lt_iff_lt_mul hn).mpr h2⟩,
          Nat.mod_lt j hn⟩
      · intro ⟨q, r⟩ hp
        rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp
        rw [Finset.mem_Ico]
        refine ⟨le_trans (Nat.mul_le_mul_right n hp.1.1) (Nat.le_add_right _ _), ?_⟩
        calc q * n + r < q * n + n := Nat.add_lt_add_left hp.2 _
          _ = (q + 1) * n := by ring
          _ ≤ M * n := Nat.mul_le_mul_right n hp.1.2
      · intro j _; exact Nat.div_add_mod' j n
      · intro ⟨q, r⟩ hp
        rw [Finset.mem_product, Finset.mem_range] at hp
        ext
        · dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hp.2, add_zero]
        · dsimp only
          simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2]
      · intro j _
        dsimp only
        rw [Nat.div_add_mod' j n]
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hconst : ∀ r ∈ Finset.range n,
        Real.exp (-c * (((q * n + r) / n : ℕ) : ℝ)) = Real.exp (-c * (q : ℝ)) := fun r hr =>
          by
      have hr' : r < n := Finset.mem_range.mp hr
      have hdiv : (q * n + r) / n = q := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hr', add_zero]
      rw [hdiv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hgeom : ∑ q ∈ Finset.Ico M₁ M, Real.exp (-c * (q : ℝ)) ≤
      Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c)) := by
    have hshift : ∑ q ∈ Finset.Ico M₁ M, Real.exp (-c * (q : ℝ)) =
        Real.exp (-c * (M₁ : ℝ)) * ∑ j ∈ Finset.range (M - M₁), (Real.exp (-c)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun q => q - M₁) (fun j => j + M₁) ?_ ?_ ?_ ?_ ?_
      · intro q hq; rw [Finset.mem_Ico] at hq; rw [Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro q hq; rw [Finset.mem_Ico] at hq; omega
      · intro j _; omega
      · intro q hq
        rw [Finset.mem_Ico] at hq
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have hcast : ((q - M₁ : ℕ) : ℝ) = (q : ℝ) - (M₁ : ℝ) := Nat.cast_sub hq.1
        rw [hcast]; ring
    rw [hshift]
    have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hle := geom_sum_le_inv (le_of_lt (Real.exp_pos _)) hlt1 (M - M₁)
    have := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-c * (M₁ : ℝ))))
    linarith [show Real.exp (-c * (M₁ : ℝ)) * (1 / (1 - Real.exp (-c))) =
      Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c)) by ring]
  calc (1 / (n : ℝ)) * ∑ m ∈ Finset.Ioc ((M₁ * n : ℕ) : ℤ) ((M * n : ℕ) : ℤ),
        Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2)
      ≤ (1 / (n : ℝ)) * ((n : ℝ) * ∑ q ∈ Finset.Ico M₁ M, Real.exp (-c *
        (q : ℝ))) := by
        rw [← hgroup]
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ∑ q ∈ Finset.Ico M₁ M, Real.exp (-c * (q : ℝ)) := by field_simp [ne_of_gt hn_pos]
    _ ≤ Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c)) := hgeom

private lemma discrete_exp_sum_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n) (M : ℕ) :
    (1 / (n : ℝ)) *
        ∑ m ∈ Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ),
          Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) ≤
      2 / (1 - Real.exp (-c)) + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set S : Finset ℤ := Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ)
  set Spos : Finset ℤ := Finset.Ioc (0 : ℤ) ((M * n : ℕ) : ℤ)
  set Sneg : Finset ℤ := S.filter (fun m => m < 0)
  have hsplit : ∑ m ∈ S, Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) =
      1 + ∑ m ∈ Spos, Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) +
        ∑ m ∈ Sneg, Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) := by
    have h0 : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0]
    have hzero : Real.exp (-c * (((0 : ℤ) : ℝ) / (n : ℝ)) ^ 2) = 1 := by simp
    rw [hzero, add_assoc]
    congr 1
    have hunion : S.erase 0 = Spos ∪ Sneg := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc,
        Finset.mem_filter, S, Spos, Sneg]
      omega
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_Ioc, Finset.mem_filter, Spos, Sneg] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hneg_eq : ∑ m ∈ Sneg, Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) =
      ∑ m ∈ Spos, Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) := by
    refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, S, Spos,
        Sneg] at hm ⊢; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, S, Spos,
        Sneg] at hm ⊢; omega
    · intro m _; simp
    · intro m _; simp
    · intro m _; push_cast; ring_nf
  rw [hsplit, hneg_eq]
  have hpos := discrete_exp_pos_block_le hc hn 0 M (Nat.zero_le M)
  simp only [Nat.zero_mul, Nat.cast_zero, mul_zero, Real.exp_zero] at hpos
  have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hn
  have h2 : (2 : ℝ) * (1 / (1 - Real.exp (-c))) = 2 / (1 - Real.exp (-c)) := by ring
  dsimp only [Spos]
  linarith

private lemma discrete_exp_tail_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    {M₁ M : ℕ} (hM : M₁ ≤ M) :
    (1 / (n : ℝ)) *
        ∑ m ∈ (Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ)).filter
            (fun m => ((M₁ * n : ℕ) : ℤ) < |m|),
          Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) ≤
      2 * Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c)) := by
  set S : Finset ℤ :=
    (Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ)).filter
      (fun m => ((M₁ * n : ℕ) : ℤ) < |m|)
  set Spos : Finset ℤ := Finset.Ioc ((M₁ * n : ℕ) : ℤ) ((M * n : ℕ) : ℤ)
  set Sneg : Finset ℤ := S.filter (fun m => m < 0)
  have hunion : S = Spos ∪ Sneg := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, S, Spos, Sneg]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_or_ge m 0 with hm | hm
      · exact Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, hm⟩
      · rw [abs_of_nonneg hm] at h3
        exact Or.inl ⟨h3, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · refine ⟨⟨by omega, h2⟩, ?_⟩
        rw [abs_of_nonneg (by omega)]; exact h1
      · exact h1
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_Ioc, Finset.mem_filter, Spos, Sneg] at h1 h2
    omega
  have hneg_eq : ∑ m ∈ Sneg, Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) =
      ∑ m ∈ Spos, Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) := by
    refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, S, Spos, Sneg] at hm ⊢
      have habs : |m| = -m := abs_of_neg hm.2
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, S, Spos, Sneg] at hm ⊢
      have habs : |-m| = m := by rw [abs_neg, abs_of_pos (by omega)]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro m _; simp
    · intro m _; simp
    · intro m _; push_cast; ring_nf
  rw [hunion, Finset.sum_union hdisj, hneg_eq]
  have hpos := discrete_exp_pos_block_le hc hn M₁ M hM
  have h2 : (2 : ℝ) * (Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c))) =
      2 * Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c)) := by ring
  dsimp only [Spos]
  linarith

private lemma discrete_multi_exp_sum_le {k : ℕ} {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (M : ℕ) :
    (1 / (n : ℝ) ^ k) *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin k =>
          Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ)),
          Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      (2 / (1 - Real.exp (-c)) + 1) ^ k := by
  have hprod : ∀ v : Fin k → ℤ,
      Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) =
        ∏ j : Fin k, Real.exp (-c * ((v j : ℝ) / (n : ℝ)) ^ 2) := fun v => by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin k =>
        Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ))
      (f := fun _ m => Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2)),
    show (1 / (n : ℝ) ^ k) = ∏ _j : Fin k, (1 / (n : ℝ)) by simp]
  rw [← Finset.prod_mul_distrib]
  have hnn : ∀ j : Fin k, 0 ≤ (1 / (n : ℝ)) *
      ∑ m ∈ Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ),
        Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) := fun _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  calc ∏ j : Fin k, ((1 / (n : ℝ)) *
          ∑ m ∈ Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ),
            Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2))
      ≤ ∏ _j : Fin k, (2 / (1 - Real.exp (-c)) + 1) :=
        Finset.prod_le_prod₀ (fun j _ => hnn j) (fun _ _ => discrete_exp_sum_le hc hn M)
    _ = (2 / (1 - Real.exp (-c)) + 1) ^ k := by
        simp [Finset.prod_const]

private lemma discrete_multi_exp_tail_le {k : ℕ} {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    {M₁ M : ℕ} (hM : M₁ ≤ M) :
    (1 / (n : ℝ) ^ k) *
        ∑ v ∈ (Fintype.piFinset
            (fun _ : Fin k => Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ))).filter
            (fun v => ∃ j : Fin k, ((M₁ * n : ℕ) : ℤ) < |v j|),
          Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      (k : ℝ) * (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) *
        (2 * Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c))) := by
  set I1 : Finset ℤ := Finset.Icc (-((M * n : ℕ) : ℤ)) ((M * n : ℕ) : ℤ)
  set I1_tail : Finset ℤ := I1.filter (fun m => ((M₁ * n : ℕ) : ℤ) < |m|)
  set B : Finset (Fin k → ℤ) := Fintype.piFinset (fun _ : Fin k => I1)
  let Bj : Fin k → Finset (Fin k → ℤ) := fun j₀ =>
    Fintype.piFinset (fun j : Fin k => if j = j₀ then I1_tail else I1)
  have hsub : B.filter (fun v => ∃ j : Fin k, ((M₁ * n : ℕ) : ℤ) < |v j|) ⊆
      Finset.univ.biUnion Bj := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨j₀, hj₀⟩ := hv.2
    rw [Finset.mem_biUnion]
    refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    have hvj : v j ∈ I1 := (Fintype.mem_piFinset.mp hv.1) j
    split_ifs with h
    · subst h; exact Finset.mem_filter.mpr ⟨hvj, hj₀⟩
    · exact hvj
  have h1 : ∑ v ∈ B.filter (fun v => ∃ j : Fin k, ((M₁ * n : ℕ) : ℤ) < |v j|),
      Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      ∑ j₀ : Fin k, ∑ v ∈ Bj j₀,
        Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
    calc _ ≤ ∑ v ∈ Finset.univ.biUnion Bj,
            Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_of_lt (Real.exp_pos _))
      _ ≤ ∑ j₀ : Fin k, ∑ v ∈ Bj j₀,
            Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
          have hbu : ∀ s : Finset (Fin k),
              ∑ v ∈ s.biUnion Bj, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) /
                (n : ℝ)) ^ 2) ≤
                ∑ j₀ ∈ s, ∑ v ∈ Bj j₀,
                  Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu := Finset.sum_union_inter (s₁ := Bj a) (s₂ := s.biUnion Bj)
                (f := fun v => Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2))
              have hinter : 0 ≤ ∑ v ∈ Bj a ∩ s.biUnion Bj,
                  Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) :=
                Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
              linarith
          exact hbu Finset.univ
  have hterm : ∀ j₀ : Fin k, (1 / (n : ℝ) ^ k) *
      ∑ v ∈ Bj j₀, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) *
        (2 * Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c))) := fun j₀ => by
    have hprod : ∀ v : Fin k → ℤ,
        Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) =
          ∏ j : Fin k, Real.exp (-c * ((v j : ℝ) / (n : ℝ)) ^ 2) := fun v => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    dsimp only [Bj]
    rw [← Finset.prod_univ_sum (t := fun j : Fin k => if j = j₀ then I1_tail else I1)
      (f := fun _ m => Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2)),
      show (1 / (n : ℝ) ^ k) = ∏ _j : Fin k, (1 / (n : ℝ)) by
        simp, ← Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), ite_eq_left rfl]
    have htail := discrete_exp_tail_le hc hn hM
    have hrest : ∏ j ∈ Finset.univ.erase j₀,
        ((1 / (n : ℝ)) * ∑ m ∈ (if j = j₀ then I1_tail else I1),
          Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2)) ≤
        (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) := by
      calc ∏ j ∈ Finset.univ.erase j₀,
            ((1 / (n : ℝ)) * ∑ m ∈ (if j = j₀ then I1_tail else I1),
              Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2))
          ≤ ∏ _j ∈ Finset.univ.erase j₀, (2 / (1 - Real.exp (-c)) + 1) := by
            refine Finset.prod_le_prod₀ (fun j _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)))
              (fun j hj => ?_)
            rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
            exact discrete_exp_sum_le hc hn M
        _ = (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_fin]
    have hnn1 : 0 ≤
      (1 / (n : ℝ)) * ∑ m ∈ I1_tail, Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
    have hnn2 : 0 ≤ ∏ j ∈ Finset.univ.erase j₀,
        ((1 / (n : ℝ)) * ∑ m ∈ (if j = j₀ then I1_tail else I1),
          Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2)) :=
      Finset.prod_nonneg fun _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
    have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnn3 : 0 ≤ 2 * Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c)) :=
      div_nonneg (by positivity) (by linarith)
    rw [mul_comm]
    exact mul_le_mul hrest htail hnn1 (by positivity)
  calc (1 / (n : ℝ) ^ k) *
          ∑ v ∈ B.filter (fun v => ∃ j : Fin k, ((M₁ * n : ℕ) : ℤ) < |v j|),
            Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2)
      ≤ (1 / (n : ℝ) ^ k) *
          ∑ j₀ : Fin k, ∑ v ∈ Bj j₀,
            Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ∑ j₀ : Fin k, (1 / (n : ℝ) ^ k) *
          ∑ v ∈ Bj j₀, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _j₀ : Fin k, (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) *
          (2 * Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c))) :=
        Finset.sum_le_sum fun j₀ _ => hterm j₀
    _ = (k : ℝ) * (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) *
          (2 * Real.exp (-c * (M₁ : ℝ)) / (1 - Real.exp (-c))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma discrete_multi_exp_sdiff_box_le {k : ℕ} {c : ℝ} (hc : 0 < c)
    {n R₁ R : ℕ} (hn : 0 < n) (hR₁ : 1 ≤ R₁) (hR : R₁ ≤ R) :
    let E : Finset (Fin k → ℤ) :=
      Fintype.piFinset (fun _ : Fin k => Finset.Icc (-((R * n : ℕ) : ℤ)) ((R * n : ℕ) : ℤ))
    let Box1 : Finset (Fin k → ℤ) :=
      Fintype.piFinset (fun _ : Fin k =>
        Finset.Ico (-((R₁ * n : ℕ) : ℤ)) ((R₁ * n : ℕ) : ℤ))
    (1 / (n : ℝ) ^ k) *
        ∑ v ∈ E \ Box1, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      (3 / 2) * ((k : ℝ) * (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) *
        (2 / (1 - Real.exp (-c))) * Real.exp (-c * (R₁ : ℝ))) := by
  intro E Box1
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set I1 : Finset ℤ := Finset.Icc (-((R * n : ℕ) : ℤ)) ((R * n : ℕ) : ℤ)
  set Tail1 : Finset (Fin k → ℤ) :=
    E.filter (fun v => ∃ j : Fin k, ((R₁ * n : ℕ) : ℤ) < |v j|)
  let Face : Fin k → Finset (Fin k → ℤ) := fun j₀ =>
    Fintype.piFinset (fun j : Fin k => if j = j₀ then {((R₁ * n : ℕ) : ℤ)} else I1)
  have hsub : E \ Box1 ⊆ Tail1 ∪ Finset.univ.biUnion Face := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rw [Finset.mem_union]
    by_cases ht : ∃ j : Fin k, ((R₁ * n : ℕ) : ℤ) < |v j|
    · exact Or.inl (Finset.mem_filter.mpr ⟨hv.1, ht⟩)
    · right
      push Not at ht
      have hnot_box : ∃ j : Fin k,
          ¬(v j ∈ Finset.Ico (-((R₁ * n : ℕ) : ℤ)) ((R₁ * n : ℕ) : ℤ)) := by
        by_contra hall; push Not at hall
        exact hv.2 (Fintype.mem_piFinset.mpr hall)
      obtain ⟨j₀, hj₀⟩ := hnot_box
      rw [Finset.mem_biUnion]
      refine ⟨j₀, Finset.mem_univ j₀, Fintype.mem_piFinset.mpr fun j => ?_⟩
      split_ifs with h
      · subst h
        rw [Finset.mem_singleton]
        have h1 := abs_le.mp (ht j)
        rw [Finset.mem_Ico] at hj₀
        omega
      · exact (Fintype.mem_piFinset.mp hv.1) j
  have htail_le := discrete_multi_exp_tail_le (k := k) hc hn hR
  have hface_le : ∀ j₀ : Fin k, (1 / (n : ℝ) ^ k) *
      ∑ v ∈ Face j₀, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) * Real.exp (-c * (R₁ : ℝ)) := fun j₀ => by
    have hprod : ∀ v : Fin k → ℤ,
        Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) =
          ∏ j : Fin k, Real.exp (-c * ((v j : ℝ) / (n : ℝ)) ^ 2) := fun v => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    dsimp only [Face]
    rw [← Finset.prod_univ_sum (t := fun j : Fin k => if j =
      j₀ then {((R₁ * n : ℕ) : ℤ)} else I1)
      (f := fun _ m => Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2)),
      show (1 / (n : ℝ) ^ k) =
        ∏ _j : Fin k, (1 / (n : ℝ)) by simp, ← Finset.prod_mul_distrib]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), ite_eq_left rfl, Finset.sum_singleton]
    have h1 : (1 / (n : ℝ)) * Real.exp (-c * ((((R₁ * n : ℕ) : ℤ) : ℝ) /
      (n : ℝ)) ^ 2) ≤
        Real.exp (-c * (R₁ : ℝ)) := by
      have hdiv : ((((R₁ * n : ℕ) : ℤ) : ℝ) / (n : ℝ)) = (R₁ : ℝ) := by
        push_cast; field_simp [ne_of_gt hn_real]
      rw [hdiv]
      have hsq : (R₁ : ℝ) ≤ (R₁ : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR₁
        nlinarith
      have hexp : Real.exp (-c * (R₁ : ℝ) ^ 2) ≤ Real.exp (-c * (R₁ : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1n : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_real).mpr (by exact_mod_cast hn)
      have := mul_le_mul h1n hexp (le_of_lt (Real.exp_pos _)) zero_le_one
      linarith
    have hrest : ∏ j ∈ Finset.univ.erase j₀,
        ((1 / (n : ℝ)) * ∑ m ∈ (if j = j₀ then {((R₁ * n : ℕ) : ℤ)} else I1),
          Real.exp (-c * ((m : ℝ) / (n : ℝ)) ^ 2)) ≤
        (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) := by
      calc _ ≤ ∏ _j ∈ Finset.univ.erase j₀, (2 / (1 - Real.exp (-c)) + 1) := by
            refine Finset.prod_le_prod₀ (fun _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)))
              (fun j hj => ?_)
            rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
            exact discrete_exp_sum_le hc hn R
        _ = (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_fin]
    rw [mul_comm]
    exact mul_le_mul hrest h1 (by positivity) (by
      have : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      positivity)
  have hbu_face : ∑ v ∈ Finset.univ.biUnion Face,
      Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      ∑ j₀ : Fin k, ∑ v ∈ Face j₀,
        Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
    have hbu : ∀ s : Finset (Fin k),
        ∑ v ∈ s.biUnion Face, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
          ∑ j₀ ∈ s, ∑ v ∈ Face j₀,
            Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := Face a) (s₂ := s.biUnion Face)
          (f := fun v => Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2))
        have hinter : 0 ≤ ∑ v ∈ Face a ∩ s.biUnion Face,
            Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) :=
          Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
        linarith
    exact hbu Finset.univ
  have hsum1 : ∑ v ∈ E \ Box1, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      (∑ v ∈ Tail1, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2)) +
      (∑ j₀ : Fin k, ∑ v ∈ Face j₀,
        Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2)) := by
    have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun v => Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2)) hsub
      (fun _ _ _ => le_of_lt (Real.exp_pos _))
    have hu := Finset.sum_union_inter (s₁ := Tail1) (s₂ := Finset.univ.biUnion Face)
      (f := fun v => Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2))
    have hinter : 0 ≤ ∑ v ∈ Tail1 ∩ Finset.univ.biUnion Face,
        Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) :=
      Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
    linarith
  have hsum2 := mul_le_mul_of_nonneg_left hsum1 (show (0 : ℝ) ≤ 1 / (n : ℝ) ^ k by positivity)
  rw [mul_add] at hsum2
  have hface_mul : (1 / (n : ℝ) ^ k) *
      ∑ j₀ : Fin k, ∑ v ∈ Face j₀, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) /
        (n : ℝ)) ^ 2) =
      ∑ j₀ : Fin k, (1 / (n : ℝ) ^ k) *
        ∑ v ∈ Face j₀, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) :=
    Finset.mul_sum _ _ _
  have hface_sum : ∑ j₀ : Fin k, (1 / (n : ℝ) ^ k) *
      ∑ v ∈ Face j₀, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      (k : ℝ) * (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) * Real.exp (-c * (R₁ : ℝ)) := by
    calc _ ≤ ∑ _j₀ : Fin k, (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) *
            Real.exp (-c * (R₁ : ℝ)) := Finset.sum_le_sum fun j₀ _ => hface_le j₀
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hcomb : (1 / (n : ℝ) ^ k) *
      ∑ v ∈ E \ Box1, Real.exp (-c * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      (k : ℝ) * (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) *
        (2 * Real.exp (-c * (R₁ : ℝ)) / (1 - Real.exp (-c)) + Real.exp (-c *
          (R₁ : ℝ))) := by
    dsimp only [Tail1] at hsum2
    linarith [htail_le, hface_sum, hface_mul]
  have h1_le_inv : Real.exp (-c * (R₁ : ℝ)) ≤
      Real.exp (-c * (R₁ : ℝ)) / (1 - Real.exp (-c)) := by
    have hpos : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hlt1 : 1 - Real.exp (-c) ≤ 1 := by linarith [Real.exp_pos (-c)]
    rw [le_div_iff₀ hpos]
    exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hlt1
  have hpos1 : 0 ≤ (k : ℝ) * (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) := by
    have : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    positivity
  have h32 : 2 * Real.exp (-c * (R₁ : ℝ)) / (1 - Real.exp (-c)) + Real.exp (-c *
    (R₁ : ℝ)) ≤
      (3 / 2) * (2 / (1 - Real.exp (-c)) * Real.exp (-c * (R₁ : ℝ))) := by
    have : (3 / 2) * (2 / (1 - Real.exp (-c)) * Real.exp (-c * (R₁ : ℝ))) =
        2 * Real.exp (-c * (R₁ : ℝ)) / (1 - Real.exp (-c)) +
        Real.exp (-c * (R₁ : ℝ)) / (1 - Real.exp (-c)) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left h32 hpos1
  linarith [show (k : ℝ) * (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) *
      ((3 / 2) * (2 / (1 - Real.exp (-c)) * Real.exp (-c * (R₁ : ℝ)))) =
      (3 / 2) * ((k : ℝ) * (2 / (1 - Real.exp (-c)) + 1) ^ (k - 1) *
        (2 / (1 - Real.exp (-c))) * Real.exp (-c * (R₁ : ℝ))) by ring]

private lemma riemann_sum_box_approx {k : ℕ} (R₁ n : ℕ) (hn : 0 < n)
    {F : (Fin k → ℝ) → ℝ} (hF_cont : Continuous F)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y : Fin k → ℝ,
      (∀ j, -(R₁ : ℝ) ≤ x j ∧ x j ≤ (R₁ : ℝ)) →
      (∀ j, -(R₁ : ℝ) ≤ y j ∧ y j ≤ (R₁ : ℝ)) →
      |F x - F y| ≤ L * ∑ j : Fin k, |x j - y j|) :
    |(1 / (n : ℝ) ^ k) *
        ∑ v ∈ Fintype.piFinset
            (fun _ : Fin k => Finset.Ico (-((R₁ * n : ℕ) : ℤ)) ((R₁ * n : ℕ) : ℤ)),
          F (fun j => (v j : ℝ) / (n : ℝ)) -
      ∫ x in Set.univ.pi (fun _ : Fin k => Set.Ico (-(R₁ : ℝ)) (R₁ : ℝ)), F x| ≤
      L * ((k : ℝ) / (n : ℝ)) * (2 * (R₁ : ℝ)) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set Box : Finset (Fin k → ℤ) :=
    Fintype.piFinset (fun _ : Fin k =>
      Finset.Ico (-((R₁ * n : ℕ) : ℤ)) ((R₁ * n : ℕ) : ℤ))
  let Q : (Fin k → ℤ) → Set (Fin k → ℝ) := fun v =>
    Set.univ.pi (fun j : Fin k => Set.Ico ((v j : ℝ) / (n : ℝ)) (((v j : ℝ) + 1) / (n : ℝ)))
  set S : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k => Set.Ico (-(R₁ : ℝ)) (R₁ : ℝ))
  have hQ_meas : ∀ v : Fin k → ℤ, MeasurableSet (Q v) := fun v =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQ_vol : ∀ v : Fin k → ℤ,
      MeasureTheory.volume (Q v) = ENNReal.ofReal ((1 / (n : ℝ)) ^ k) := fun v => by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    have h1 : ∀ j : Fin k, MeasureTheory.volume
        (Set.Ico ((v j : ℝ) / (n : ℝ)) (((v j : ℝ) + 1) / (n : ℝ))) =
        ENNReal.ofReal (1 / (n : ℝ)) := fun j => by
      rw [Real.volume_Ico]
      congr 1; field_simp [ne_of_gt hn_pos]; ring
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  have hQ_disj : Set.PairwiseDisjoint (↑Box : Set (Fin k → ℤ)) Q := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    ext j
    have h1 := hx1 j (Set.mem_univ j)
    have h2 := hx2 j (Set.mem_univ j)
    have hlt1 : (v₁ j : ℝ) < (v₂ j : ℝ) + 1 := by
      have : (v₁ j : ℝ) / (n : ℝ) < ((v₂ j : ℝ) + 1) / (n : ℝ) :=
        lt_of_le_of_lt h1.1 h2.2
      exact (div_lt_div_iff_of_pos_right hn_pos).mp this
    have hlt2 : (v₂ j : ℝ) < (v₁ j : ℝ) + 1 := by
      have : (v₂ j : ℝ) / (n : ℝ) < ((v₁ j : ℝ) + 1) / (n : ℝ) :=
        lt_of_le_of_lt h2.1 h1.2
      exact (div_lt_div_iff_of_pos_right hn_pos).mp this
    have h1' : v₁ j < v₂ j + 1 := by exact_mod_cast hlt1
    have h2' : v₂ j < v₁ j + 1 := by exact_mod_cast hlt2
    omega
  have hS_eq : S = ⋃ v ∈ Box, Q v := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ_pi, Set.mem_Ico, S, Q, Box, Fintype.mem_piFinset,
      Finset.mem_Ico]
    constructor
    · intro hx
      refine ⟨fun j => ⌊x j * (n : ℝ)⌋, fun j => ?_, fun j => ?_⟩
      · have hlo : -((R₁ * n : ℕ) : ℝ) ≤ x j * (n : ℝ) := by
          push_cast; nlinarith [(hx j).1]
        have hhi : x j * (n : ℝ) < ((R₁ * n : ℕ) : ℝ) := by
          push_cast; nlinarith [(hx j).2]
        exact ⟨Int.le_floor.mpr (by exact_mod_cast hlo),
          Int.floor_lt.mpr (by exact_mod_cast hhi)⟩
      · constructor
        · rw [div_le_iff₀ hn_pos]; exact Int.floor_le (x j * (n : ℝ))
        · rw [lt_div_iff₀ hn_pos]; exact Int.lt_floor_add_one (x j * (n : ℝ))
    · rintro ⟨v, hv, hxv⟩ j
      have hlo : -((R₁ * n : ℕ) : ℝ) ≤ (v j : ℝ) := by exact_mod_cast (hv j).1
      have hhi : (v j : ℝ) + 1 ≤ ((R₁ * n : ℕ) : ℝ) := by
        have : v j + 1 ≤ ((R₁ * n : ℕ) : ℤ) := (hv j).2
        exact_mod_cast this
      constructor
      · have : -(R₁ : ℝ) ≤ (v j : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; push_cast at hlo; linarith
        exact le_trans this (hxv j).1
      · have : ((v j : ℝ) + 1) / (n : ℝ) ≤ (R₁ : ℝ) := by
          rw [div_le_iff₀ hn_pos]; push_cast at hhi; linarith
        exact lt_of_lt_of_le (hxv j).2 this
  have hQ_int : ∀ v ∈ Box, MeasureTheory.IntegrableOn F (Q v) MeasureTheory.volume := fun v _ =>
    by
    have hcomp : IsCompact (Set.univ.pi (fun j : Fin k =>
        Set.Icc ((v j : ℝ) / (n : ℝ)) (((v j : ℝ) + 1) / (n : ℝ)))) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    exact (hF_cont.continuousOn.integrableOn_compact hcomp).mono_set
      (fun x hx j hj => Set.Ico_subset_Icc_self (hx j hj))
  have hint_eq : ∫ x in S, F x = ∑ v ∈ Box, ∫ x in Q v, F x := by
    rw [hS_eq, MeasureTheory.integral_biUnion_finset Box (fun v _ => hQ_meas v) hQ_disj hQ_int]
  have hconst_int : ∀ v ∈ Box,
      (1 / (n : ℝ) ^ k) * F (fun j => (v j : ℝ) / (n : ℝ)) =
        ∫ _x in Q v, F (fun j => (v j : ℝ) / (n : ℝ)) := fun v _ => by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
      hQ_vol v, ENNReal.toReal_ofReal (by positivity), one_div_pow]
  have hcell : ∀ v ∈ Box,
      |(1 / (n : ℝ) ^ k) * F (fun j => (v j : ℝ) / (n : ℝ)) - ∫ x in Q v, F x| ≤
        (1 / (n : ℝ) ^ k) * (L * ((k : ℝ) / (n : ℝ))) := fun v hv => by
    have hconst_intable : MeasureTheory.IntegrableOn
        (fun _x : Fin k → ℝ => F (fun j =>
          (v j : ℝ) / (n : ℝ))) (Q v) MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (by rw [hQ_vol v]; exact ENNReal.ofReal_ne_top)
    rw [hconst_int v hv, ← MeasureTheory.integral_sub hconst_intable (hQ_int v hv)]
    have hbound : ∀ x ∈ Q v,
        ‖F (fun j => (v j : ℝ) / (n : ℝ)) - F x‖ ≤ L * ((k : ℝ) / (n : ℝ)) :=
          fun x hx => by
      rw [Real.norm_eq_abs]
      have hv_box : ∀ j : Fin k, -(R₁ : ℝ) ≤ (v j : ℝ) / (n : ℝ) ∧
          (v j : ℝ) / (n : ℝ) ≤ (R₁ : ℝ) := fun j => by
        have hj := (Fintype.mem_piFinset.mp hv) j
        rw [Finset.mem_Ico] at hj
        have hlo : -((R₁ * n : ℕ) : ℝ) ≤ (v j : ℝ) := by exact_mod_cast hj.1
        have hhi : (v j : ℝ) ≤ ((R₁ * n : ℕ) : ℝ) := by exact_mod_cast le_of_lt hj.2
        constructor
        · rw [le_div_iff₀ hn_pos]; push_cast at hlo; linarith
        · rw [div_le_iff₀ hn_pos]; push_cast at hhi; linarith
      have hx_box : ∀ j : Fin k, -(R₁ : ℝ) ≤ x j ∧ x j ≤ (R₁ : ℝ) := fun j => by
        have hmem : x ∈ S := hS_eq ▸ Set.mem_biUnion hv hx
        have hj := hmem j (Set.mem_univ j)
        exact ⟨hj.1, le_of_lt hj.2⟩
      have hcoord : ∀ j : Fin k, |(v j : ℝ) / (n : ℝ) - x j| ≤ 1 / (n : ℝ) := fun j => by
        have hj := hx j (Set.mem_univ j)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hj.1)]
        have hdiff : ((v j : ℝ) + 1) / (n : ℝ) - (v j : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
          field_simp [ne_of_gt hn_pos]; ring
        linarith [hj.2]
      calc |F (fun j => (v j : ℝ) / (n : ℝ)) - F x|
          ≤ L * ∑ j : Fin k, |(v j : ℝ) / (n : ℝ) - x j| := hLip _ _ hv_box hx_box
        _ ≤ L * ∑ _j : Fin k, (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcoord j) hL
        _ = L * ((k : ℝ) / (n : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (by rw [hQ_vol v]; exact ENNReal.ofReal_lt_top) hbound
    rw [Real.norm_eq_abs, MeasureTheory.Measure.real_def, hQ_vol v,
      ENNReal.toReal_ofReal (by positivity), one_div_pow] at hnorm
    linarith
  rw [hint_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcard : (Box.card : ℝ) = (2 * (R₁ : ℝ) * (n : ℝ)) ^ k := by
    dsimp only [Box]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hc1 : (Finset.Ico (-((R₁ * n : ℕ) : ℤ)) ((R₁ * n : ℕ) : ℤ)).card =
      2 * (R₁ * n) := by
      rw [Int.card_Ico]; omega
    rw [hc1]; push_cast; ring
  calc |∑ v ∈ Box, ((1 / (n : ℝ) ^ k) * F (fun j =>
    (v j : ℝ) / (n : ℝ)) - ∫ x in Q v, F x)|
      ≤ ∑ v ∈ Box, |(1 / (n : ℝ) ^ k) * F (fun j =>
        (v j : ℝ) / (n : ℝ)) - ∫ x in Q v, F x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ Box, (1 / (n : ℝ) ^ k) * (L * ((k : ℝ) / (n : ℝ))) :=
        Finset.sum_le_sum hcell
    _ = (Box.card : ℝ) * ((1 / (n : ℝ) ^ k) * (L * ((k : ℝ) / (n : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = L * ((k : ℝ) / (n : ℝ)) * (2 * (R₁ : ℝ)) ^ k := by
        rw [hcard, mul_pow]
        field_simp [ne_of_gt hn_pos]

private lemma integral_comp_mulVec_inv {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (hP_det : P.det ≠ 0) {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x : Fin k → ℝ, g (P⁻¹ *ᵥ x) = |P.det| * ∫ y : Fin k → ℝ, g y := by
  let L : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.toLin' P
  have hL_det : LinearMap.det L ≠ 0 := by
    rw [LinearMap.det_toLin']; exact hP_det
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hL_det
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_unit
  have hcomp : ∀ y : Fin k → ℝ, g (P⁻¹ *ᵥ (L y)) = g y := fun y => by
    change g (P⁻¹ *ᵥ (P *ᵥ y)) = g y
    rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
  have hL_meas : AEMeasurable L MeasureTheory.volume :=
    L.continuous_of_finiteDimensional.measurable.aemeasurable
  have hg_cont : Continuous (fun x : Fin k → ℝ => g (P⁻¹ *ᵥ x)) :=
    hg.comp (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional
  have h1 : ∫ y : Fin k → ℝ, g y =
      ∫ x : Fin k →
        ℝ, g (P⁻¹ *ᵥ x) ∂(MeasureTheory.Measure.map L MeasureTheory.volume) := by
    rw [MeasureTheory.integral_map hL_meas hg_cont.aestronglyMeasurable]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => (hcomp y).symm)
  rw [hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    LinearMap.det_toLin', abs_inv, smul_eq_mul] at h1
  have habs_ne : |P.det| ≠ 0 := abs_ne_zero.mpr hP_det
  calc ∫ x : Fin k → ℝ, g (P⁻¹ *ᵥ x)
      = |P.det| * (|P.det|⁻¹ * ∫ x : Fin k → ℝ, g (P⁻¹ *ᵥ x)) := by
          rw [← mul_assoc, mul_inv_cancel₀ habs_ne, one_mul]
    _ = |P.det| * ∫ y : Fin k → ℝ, g y := by rw [← h1]

private lemma lip_of_coord_deriv_bound {k : ℕ} {R₁ : ℝ} {L : ℝ}
    {F : (Fin k → ℝ) → ℝ}
    (hderiv : ∀ (x : Fin k → ℝ) (j : Fin k),
      (∀ i : Fin k, -R₁ ≤ x i ∧ x i ≤ R₁) →
      ∃ f' : ℝ → ℝ, (∀ u ∈ Set.Icc (-R₁) R₁,
        HasDerivAt (fun t => F (Function.update x j t)) (f' u) u ∧ |f' u| ≤ L)) :
    ∀ x y : Fin k → ℝ,
      (∀ j : Fin k, -R₁ ≤ x j ∧ x j ≤ R₁) →
      (∀ j : Fin k, -R₁ ≤ y j ∧ y j ≤ R₁) →
      |F x - F y| ≤ L * ∑ j : Fin k, |x j - y j| := by
  intro x y hx hy
  let z : ℕ → Fin k → ℝ := fun m j => if j.1 < m then x j else y j
  have hz_box : ∀ m : ℕ, ∀ j : Fin k, -R₁ ≤ z m j ∧ z m j ≤ R₁ := fun m j => by
    dsimp only [z]; split_ifs
    · exact hx j
    · exact hy j
  have hz0 : z 0 = y := by ext j; simp [z]
  have hzk : z k = x := by ext j; simp [z, j.isLt]
  have hstep : ∀ m : Fin k,
      |F (z (m.1 + 1)) - F (z m.1)| ≤ L * |x m - y m| := fun m => by
    have hupd_x : z (m.1 + 1) = Function.update (z m.1) m (x m) := by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp [z]
      · have hne : j.1 ≠ m.1 := fun h => hjm (Fin.ext h)
        rw [Function.update_of_ne hjm]
        dsimp only [z]
        by_cases hlt : j.1 < m.1
        · rw [ite_eq_left (by omega), ite_eq_left hlt]
        · rw [ite_eq_right (by omega), ite_eq_right hlt]
    have hupd_y : z m.1 = Function.update (z m.1) m (y m) := by
      ext j
      by_cases hjm : j = m
      · subst hjm; simp [z]
      · rw [Function.update_of_ne hjm]
    obtain ⟨f', hf'⟩ := hderiv (z m.1) m (hz_box m.1)
    have hFy : F (z m.1) = F (Function.update (z m.1) m (y m)) := congr_arg F hupd_y
    rw [hupd_x, hFy]
    rcases lt_trichotomy (y m) (x m) with hlt | heq | hgt
    · have hsub : Set.Icc (y m) (x m) ⊆ Set.Icc (-R₁) R₁ := fun u hu =>
        ⟨le_trans (hy m).1 hu.1, le_trans hu.2 (hx m).2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t => F (Function.update (z m.1) m t)) f' hlt
        (fun u hu => (hf' u (hsub hu)).1.continuousAt.continuousWithinAt)
        (fun u hu => (hf' u (hsub (Set.Ioo_subset_Icc_self hu))).1)
      have hpos : 0 < x m - y m := sub_pos.mpr hlt
      have hdiff : F (Function.update (z m.1) m (x m)) -
          F (Function.update (z m.1) m (y m)) = f' ξ * (x m - y m) := by
        rw [hslope]; field_simp [ne_of_gt hpos]
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hf' ξ (hsub (Set.Ioo_subset_Icc_self hξ))).2 (abs_nonneg
        _)
    · rw [heq]; simp
    · have hsub : Set.Icc (x m) (y m) ⊆ Set.Icc (-R₁) R₁ := fun u hu =>
        ⟨le_trans (hx m).1 hu.1, le_trans hu.2 (hy m).2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t => F (Function.update (z m.1) m t)) f' hgt
        (fun u hu => (hf' u (hsub hu)).1.continuousAt.continuousWithinAt)
        (fun u hu => (hf' u (hsub (Set.Ioo_subset_Icc_self hu))).1)
      have hpos : 0 < y m - x m := sub_pos.mpr hgt
      have hdiff : F (Function.update (z m.1) m (y m)) -
          F (Function.update (z m.1) m (x m)) = f' ξ * (y m - x m) := by
        rw [hslope]; field_simp [ne_of_gt hpos]
      rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hf' ξ (hsub (Set.Ioo_subset_Icc_self hξ))).2 (abs_nonneg
        _)
  have htele : F x - F y = ∑ m : Fin k, (F (z (m.1 + 1)) - F (z m.1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => F (z (m + 1)) - F (z m)),
      Finset.sum_range_sub (fun m => F (z m)) k, hzk, hz0]
  rw [htele, Finset.mul_sum]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => hstep m)

private lemma continuous_multiGauss {k : ℕ} (d : Fin k → ℝ) (t : ℝ) :
    Continuous (fun y : Fin k → ℝ => multiGauss d t y) := by
  unfold multiGauss gauss1
  fun_prop

private lemma exists_multiGauss_box_lip {k : ℕ} (hk : 0 < k)
    (P : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (hd : ∀ j : Fin k, 0 < 1 + d j) (R₁ : ℝ) (hR₁ : 0 ≤ R₁) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : Fin k → ℝ,
        (∀ j : Fin k, -R₁ ≤ x j ∧ x j ≤ R₁) →
        (∀ j : Fin k, -R₁ ≤ y j ∧ y j ≤ R₁) →
        |multiGauss d t (P⁻¹ *ᵥ x) - multiGauss d t (P⁻¹ *ᵥ y)| ≤
          L * ∑ j : Fin k, |x j - y j| := by
  obtain ⟨aMin, aMax, haMin, haMax, ha⟩ := affine_bounds_of_pos hk d hd
  set A0 : ℝ := ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k
  set M_P : ℝ := (∑ i : Fin k, ∑ j : Fin k, |P⁻¹ i j|) + 1
  set L : ℝ := (M_P * R₁ * M_P / aMin) * A0
  have hL_nn : 0 ≤ L := by positivity
  refine ⟨L, hL_nn, fun t ht => ?_⟩
  have haj : ∀ j : Fin k, 0 < 1 + t * d j := fun j => lt_of_lt_of_le haMin (ha t ht j).1
  refine lip_of_coord_deriv_bound fun x j₀ hx => ?_
  let e : Fin k → ℝ := Pi.single j₀ 1
  let v : Fin k → ℝ := P⁻¹ *ᵥ e
  let y₀ : Fin k → ℝ := P⁻¹ *ᵥ (Function.update x j₀ 0)
  have hupd_eq : ∀ u : ℝ, P⁻¹ *ᵥ (Function.update x j₀ u) = y₀ - (-u) • v := fun u =>
    by
    have hlin : Function.update x j₀ u = Function.update x j₀ 0 - (-u) • e := by
      ext i
      by_cases hi : i = j₀
      · subst hi; simp [e]
      · simp [e, hi]
    rw [hlin, Matrix.mulVec_sub, Matrix.mulVec_smul]
  let f' : ℝ → ℝ := fun u =>
    -((∑ j : Fin k, ((y₀ j + u * v j) / (1 + t * d j)) * v j) *
      multiGauss d t (P⁻¹ *ᵥ Function.update x j₀ u))
  refine ⟨f', fun u hu => ⟨?_, ?_⟩⟩
  · have hcomp := (hasDerivAt_multiGauss_shift haj y₀ v (-u)).comp u
      (show HasDerivAt (fun r : ℝ => -r) (-1 : ℝ) u from by
        have h0 := hasDerivAt_const_sub 0 (hasDerivAt_id u)
        have hfun : (fun r : ℝ => 0 - id r) = fun r => -r := by ext r; simp
        rw [hfun] at h0; exact h0)
    have hfun : (fun r : ℝ => multiGauss d t (y₀ - (-r) • v)) =
        fun r => multiGauss d t (P⁻¹ *ᵥ Function.update x j₀ r) := by
      ext r; rw [hupd_eq r]
    dsimp only [Function.comp_def] at hcomp
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    dsimp only [f']
    rw [hupd_eq u]
    simp only [neg_mul, sub_neg_eq_add]
    ring
  · dsimp only [f']
    rw [abs_neg, abs_mul, abs_of_nonneg (multiGauss_nonneg haj _)]
    have hmg_le : multiGauss d t (P⁻¹ *ᵥ Function.update x j₀ u) ≤ A0 := by
      have h1 := multiGauss_le_exp haMin haMax (ha t ht) (P⁻¹ *ᵥ Function.update x j₀ u)
      have hexp : Real.exp (-(1 / (2 * aMax)) *
          ((P⁻¹ *ᵥ Function.update x j₀ u) ⬝ᵥ (P⁻¹ *ᵥ Function.update x j₀ u)))
            ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤
          (P⁻¹ *ᵥ Function.update x j₀ u) ⬝ᵥ (P⁻¹ *ᵥ Function.update x j₀ u) :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        nlinarith [show (0 : ℝ) < 1 / (2 * aMax) by positivity]
      have hmul := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ A0 by positivity)
      linarith
    have hcoord_le : ∀ j : Fin k, |y₀ j + u * v j| ≤ M_P * R₁ := fun j => by
      have heq : y₀ j + u * v j = (P⁻¹ *ᵥ Function.update x j₀ u) j := by
        rw [hupd_eq u]; simp
      rw [heq]
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ i : Fin k, P⁻¹ j i * Function.update x j₀ u i|
          ≤ ∑ i : Fin k, |P⁻¹ j i * Function.update x j₀ u i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, |P⁻¹ j i| * R₁ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            by_cases hi : i = j₀
            · subst hi; simp [abs_le.mpr hu]
            · rw [Function.update_of_ne hi]; exact abs_le.mpr (hx i)
        _ = (∑ i : Fin k, |P⁻¹ j i|) * R₁ := by rw [← Finset.sum_mul]
        _ ≤ M_P * R₁ := by
            refine mul_le_mul_of_nonneg_right ?_ hR₁
            have hle : ∑ i : Fin k, |P⁻¹ j i| ≤ ∑ r : Fin k, ∑ i : Fin k, |P⁻¹ r i| :=
              Finset.single_le_sum (f := fun r : Fin k => ∑ i : Fin k, |P⁻¹ r i|)
                (fun r _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ j)
            dsimp only [M_P]; linarith
    have hv_sum : ∑ j : Fin k, |v j| ≤ M_P := by
      have hv_eq : ∀ j : Fin k, v j = P⁻¹ j j₀ := fun j => by simp [v, e]
      simp_rw [hv_eq]
      have hle : ∑ j : Fin k, |P⁻¹ j j₀| ≤ ∑ j : Fin k, ∑ i : Fin k, |P⁻¹ j i| :=
        Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (f := fun i : Fin k => |P⁻¹ j i|)
            (fun i _ => abs_nonneg _) (Finset.mem_univ j₀)
      dsimp only [M_P]; linarith
    have hS_le : |∑ j : Fin k, ((y₀ j + u * v j) / (1 + t * d j)) * v j| ≤
        M_P * R₁ * M_P / aMin := by
      calc |∑ j : Fin k, ((y₀ j + u * v j) / (1 + t * d j)) * v j|
          ≤ ∑ j : Fin k, |((y₀ j + u * v j) / (1 + t * d j)) * v j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, (M_P * R₁ / aMin) * |v j| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_div, abs_of_pos (haj j)]
            exact mul_le_mul_of_nonneg_right
              (div_le_div₀ (by positivity) (hcoord_le j) haMin (ha t ht j).1) (abs_nonneg _)
        _ = (M_P * R₁ / aMin) * ∑ j : Fin k, |v j| := by rw [← Finset.mul_sum]
        _ ≤ (M_P * R₁ / aMin) * M_P :=
            mul_le_mul_of_nonneg_left hv_sum (by positivity)
        _ = M_P * R₁ * M_P / aMin := by ring
    exact mul_le_mul hS_le hmg_le (multiGauss_nonneg haj _) (by positivity)

private lemma exists_quad_multiGauss_box_lip {k : ℕ} (hk : 0 < k)
    (U : Matrix (Fin 2) (Fin k) ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (hd : ∀ j : Fin k, 0 < 1 + d j) (R₁ : ℝ) (hR₁ : 0 ≤ R₁) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : Fin k → ℝ,
        (∀ j : Fin k, -R₁ ≤ x j ∧ x j ≤ R₁) →
        (∀ j : Fin k, -R₁ ≤ y j ∧ y j ≤ R₁) →
        |(∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x) -
          (∑ r : Fin 2, (U *ᵥ y) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ y)| ≤
          L * ∑ j : Fin k, |x j - y j| := by
  obtain ⟨L_mg, hL_mg, hmg_lip⟩ := exists_multiGauss_box_lip hk P d hd R₁ hR₁
  set A0 : ℝ := ((Real.sqrt (2 * Real.pi * 1))⁻¹) ^ k
  set M_U : ℝ := ∑ r : Fin 2, ∑ j : Fin k, |U r j|
  have hMU : 0 ≤ M_U := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set L : ℝ := 2 * M_U ^ 2 * R₁ * A0 + 2 * (M_U * R₁) ^ 2 * L_mg
  refine ⟨L, by positivity, fun x y hx hy => ?_⟩
  have hUx_le : ∀ r : Fin 2, |(U *ᵥ x) r| ≤ M_U * R₁ := fun r => by
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin k, U r j * x j|
        ≤ ∑ j : Fin k, |U r j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, |U r j| * R₁ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr (hx j)) (abs_nonneg _)
      _ = (∑ j : Fin k, |U r j|) * R₁ := by rw [← Finset.sum_mul]
      _ ≤ M_U * R₁ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun r' : Fin 2 => ∑ j : Fin k, |U r' j|)
            (fun r' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)) hR₁
  have hUy_le : ∀ r : Fin 2, |(U *ᵥ y) r| ≤ M_U * R₁ := fun r => by
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin k, U r j * y j|
        ≤ ∑ j : Fin k, |U r j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, |U r j| * R₁ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr (hy j)) (abs_nonneg _)
      _ = (∑ j : Fin k, |U r j|) * R₁ := by rw [← Finset.sum_mul]
      _ ≤ M_U * R₁ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun r' : Fin 2 => ∑ j : Fin k, |U r' j|)
            (fun r' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)) hR₁
  have hquad_le : ∑ r : Fin 2, (U *ᵥ y) r ^ 2 ≤ 2 * (M_U * R₁) ^ 2 := by
    calc ∑ r : Fin 2, (U *ᵥ y) r ^ 2
        ≤ ∑ _r : Fin 2, (M_U * R₁) ^ 2 := Finset.sum_le_sum fun r _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUy_le r) 2
      _ = 2 * (M_U * R₁) ^ 2 := by simp
  have hquad_diff : |(∑ r : Fin 2, (U *ᵥ x) r ^ 2) - (∑ r : Fin 2, (U *ᵥ y) r ^ 2)| ≤
      2 * M_U ^ 2 * R₁ * ∑ j : Fin k, |x j - y j| := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ r : Fin 2, ((U *ᵥ x) r ^ 2 - (U *ᵥ y) r ^ 2)|
        ≤ ∑ r : Fin 2, |(U *ᵥ x) r ^ 2 - (U *ᵥ y) r ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin 2, (2 * M_U * R₁) * ((∑ j : Fin k, |U r j|) * ∑ j : Fin k, |x j -
          y j|) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [show (U *ᵥ x) r ^ 2 - (U *ᵥ y) r ^ 2 =
            ((U *ᵥ x) r + (U *ᵥ y) r) * ((U *ᵥ x) r - (U *ᵥ y) r) by ring, abs_mul]
          have h1 : |(U *ᵥ x) r + (U *ᵥ y) r| ≤ 2 * M_U * R₁ :=
            le_trans (abs_add_le _ _) (by linarith [hUx_le r, hUy_le r])
          have h2 : |(U *ᵥ x) r - (U *ᵥ y) r| ≤
              (∑ j : Fin k, |U r j|) * ∑ j : Fin k, |x j - y j| := by
            simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
            calc |∑ j : Fin k, U r j * (x j - y j)|
                ≤ ∑ j : Fin k, |U r j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin k, (∑ i : Fin k, |U r i|) * |x j - y j| :=
                  Finset.sum_le_sum fun j _ => by
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_right
                      (Finset.single_le_sum (f := fun i : Fin k => |U r i|)
                        (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
                      (abs_nonneg _)
              _ = (∑ i : Fin k, |U r i|) * ∑ j : Fin k, |x j - y j| := by
                  rw [← Finset.mul_sum]
          exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * M_U ^ 2 * R₁ * ∑ j : Fin k, |x j - y j| := by
          simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
          dsimp only [M_U]; ring
  have hmg0_le : multiGauss d 0 (P⁻¹ *ᵥ x) ≤ A0 := by
    have h1 := multiGauss_le_exp (d := d) (t := 0) zero_lt_one zero_lt_one
      (fun j => by simp) (P⁻¹ *ᵥ x)
    have hexp : Real.exp (-(1 / (2 * 1)) * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnn : 0 ≤ (P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x) := Finset.sum_nonneg fun _ _ =>
        mul_self_nonneg _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ A0 by positivity)
    linarith
  have hsplit : (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x) -
      (∑ r : Fin 2, (U *ᵥ y) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ y) =
      ((∑ r : Fin 2, (U *ᵥ x) r ^ 2) - (∑ r : Fin 2, (U *ᵥ y) r ^ 2)) *
        multiGauss d 0 (P⁻¹ *ᵥ x) +
      (∑ r : Fin 2, (U *ᵥ y) r ^ 2) *
        (multiGauss d 0 (P⁻¹ *ᵥ x) - multiGauss d 0 (P⁻¹ *ᵥ y)) := by ring
  rw [hsplit]
  have htri := abs_add_le
    (((∑ r : Fin 2, (U *ᵥ x) r ^ 2) - (∑ r : Fin 2, (U *ᵥ y) r ^ 2)) *
      multiGauss d 0 (P⁻¹ *ᵥ x))
    ((∑ r : Fin 2, (U *ᵥ y) r ^ 2) *
      (multiGauss d 0 (P⁻¹ *ᵥ x) - multiGauss d 0 (P⁻¹ *ᵥ y)))
  have hpart1 : |((∑ r : Fin 2, (U *ᵥ x) r ^ 2) - (∑ r : Fin 2, (U *ᵥ y) r ^ 2)) *
      multiGauss d 0 (P⁻¹ *ᵥ x)| ≤
      (2 * M_U ^ 2 * R₁ * A0) * ∑ j : Fin k, |x j - y j| := by
    rw [abs_mul, abs_of_nonneg (multiGauss_nonneg (fun _ => by simp) _)]
    have h1 := mul_le_mul hquad_diff hmg0_le (multiGauss_nonneg (fun _ =>
      by simp) _) (by positivity)
    linarith
  have hpart2 : |(∑ r : Fin 2, (U *ᵥ y) r ^ 2) *
      (multiGauss d 0 (P⁻¹ *ᵥ x) - multiGauss d 0 (P⁻¹ *ᵥ y))| ≤
      (2 * (M_U * R₁) ^ 2 * L_mg) * ∑ j : Fin k, |x j - y j| := by
    rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hmg_d := hmg_lip 0 ⟨le_refl 0, zero_le_one⟩ x y hx hy
    have h1 := mul_le_mul hquad_le hmg_d (abs_nonneg _) (by positivity)
    linarith
  dsimp only [L]
  linarith

private lemma quad_multiGauss_zero_integral {k : ℕ}
    (U : Matrix (Fin 2) (Fin k) ℝ) (P : Matrix (Fin k) (Fin k) ℝ) (hP_det : P.det ≠ 0)
    (d : Fin k → ℝ) :
    ∫ x : Fin k → ℝ, (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x) =
      |P.det| * ∑ r : Fin 2, ∑ j : Fin k, ((U * P) r j) ^ 2 := by
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_unit
  let g : (Fin k → ℝ) → ℝ := fun y =>
    (∑ r : Fin 2, ((U * P) *ᵥ y) r ^ 2) * multiGauss d 0 y
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact (continuous_finsetSum _ fun r _ =>
      ((continuous_apply r).comp (Matrix.toLin' (U * P)).continuous_of_finiteDimensional).pow 2).mul
      (continuous_multiGauss d 0)
  have hcomp_eq : ∀ x : Fin k → ℝ,
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x) = g (P⁻¹ *ᵥ x) :=
        fun x => by
    dsimp only [g]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hPPinv, Matrix.mul_one]
  simp_rw [hcomp_eq]
  rw [integral_comp_mulVec_inv P hP_det hg_cont]
  congr 1
  have hexpand : ∀ y : Fin k → ℝ, g y =
      ∑ r : Fin 2, ∑ j₁ : Fin k, ∑ j₂ : Fin k,
        ((U * P) r j₁ * (U * P) r j₂) * (y j₁ * y j₂ * multiGauss d 0 y) := fun y => by
    dsimp only [g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_; ring
  simp_rw [hexpand]
  have hint_term : ∀ j₁ j₂ : Fin k,
      MeasureTheory.Integrable (fun y : Fin k → ℝ => y j₁ * y j₂ * multiGauss d 0 y) :=
        fun j₁ j₂ =>
        by
    have h0 : ∀ y : Fin k → ℝ, multiGauss d 0 y = ∏ j : Fin k, gauss1 1 (y j) := fun y => by
      simp [multiGauss]
    simp_rw [h0]
    have hdom : MeasureTheory.Integrable
        (fun y : Fin k → ℝ => ∏ j : Fin k, ((1 + y j ^ 2) * gauss1 1 (y j))) := by
      rw [MeasureTheory.volume_pi]
      refine MeasureTheory.Integrable.fintype_prod
        (f := fun (_ : Fin k) (u : ℝ) => (1 + u ^ 2) * gauss1 1 u) fun _ => ?_
      have hadd : (fun u : ℝ => (1 + u ^ 2) * gauss1 1 u) =
          fun u => gauss1 1 u + u ^ 2 * gauss1 1 u := by ext u; ring
      rw [hadd]
      exact (gauss1_integrable zero_lt_one).add (gauss1_sq_mul_integrable zero_lt_one)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (((continuous_apply j₁).mul (continuous_apply j₂)).mul
        (continuous_finsetProd _ fun j _ =>
          by unfold gauss1; fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ =>
        gauss1_nonneg zero_lt_one _)]
      have hbound : |y j₁ * y j₂| ≤ ∏ j : Fin k, (1 + y j ^ 2) := by
        have hone_le : ∀ s : Finset (Fin k), 1 ≤ ∏ j ∈ s, (1 + y j ^ 2) := fun s =>
          Finset.one_le_prod₀ (fun j _ => by nlinarith [sq_nonneg (y j)])
        by_cases hjj : j₁ = j₂
        · subst hjj
          rw [← sq, abs_of_nonneg (sq_nonneg _),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
          exact le_trans (by linarith : y j₁ ^ 2 ≤ 1 + y j₁ ^ 2)
            (le_mul_of_one_le_right (by positivity) (hone_le _))
        · have h1 : |y j₁ * y j₂| ≤ (1 + y j₁ ^ 2) * (1 + y j₂ ^ 2) := by
            rw [abs_mul]
            have ha : |y j₁| ≤ 1 + y j₁ ^ 2 := by
              nlinarith [sq_abs (y j₁), sq_nonneg (|y j₁| - 1)]
            have hb : |y j₂| ≤ 1 + y j₂ ^ 2 := by
              nlinarith [sq_abs (y j₂), sq_nonneg (|y j₂| - 1)]
            exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
          have hmem2 : j₂ ∈ Finset.univ.erase j₁ :=
            Finset.mem_erase.mpr ⟨Ne.symm hjj, Finset.mem_univ j₂⟩
          have h2 : (1 + y j₁ ^ 2) * (1 + y j₂ ^ 2) ≤ ∏ j : Fin k, (1 + y j ^ 2) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁),
              ← Finset.mul_prod_erase _ _ hmem2, ← mul_assoc]
            exact le_mul_of_one_le_right (by positivity) (hone_le _)
          exact le_trans h1 h2
      rw [Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right hbound
        (Finset.prod_nonneg fun _ _ => gauss1_nonneg zero_lt_one _)
  rw [MeasureTheory.integral_finsetSum _ fun r _ =>
    MeasureTheory.integrable_finsetSum _ fun j₁ _ =>
      MeasureTheory.integrable_finsetSum _ fun j₂ _ => (hint_term j₁ j₂).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j₁ _ =>
    MeasureTheory.integrable_finsetSum _ fun j₂ _ => (hint_term j₁ j₂).const_mul _]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j₂ _ => (hint_term j₁ j₂).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul, multiGauss_zero_mul_integral]
  rw [Finset.sum_eq_single j₁]
  · rw [ite_eq_left rfl, mul_one, sq]
  · intro j₂ _ hj; rw [ite_eq_right (Ne.symm hj), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma mulVec_dot_le_frob {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (y : Fin k → ℝ) :
    (A *ᵥ y) ⬝ᵥ (A *ᵥ y) ≤ (∑ i : Fin m, ∑ j : Fin k, A i j ^ 2) * (y ⬝ᵥ y) := by
  have hrow : ∀ i : Fin m, (A *ᵥ y) i ^ 2 ≤ (∑ j : Fin k, A i j ^ 2) * (y ⬝ᵥ y) :=
    fun i => by
    simp only [Matrix.mulVec, dotProduct]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun j => A i j) (fun j => y j)
    simpa only [sq] using hcs
  calc (A *ᵥ y) ⬝ᵥ (A *ᵥ y) = ∑ i : Fin m, (A *ᵥ y) i ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i : Fin m, (∑ j : Fin k, A i j ^ 2) * (y ⬝ᵥ y) := Finset.sum_le_sum fun i _ =>
        hrow i
    _ = (∑ i : Fin m, ∑ j : Fin k, A i j ^ 2) * (y ⬝ᵥ y) := by rw [← Finset.sum_mul]

private lemma inv_mulVec_dot_ge {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP_det : P.det ≠ 0)
    (x : Fin k → ℝ) :
    x ⬝ᵥ x ≤
      ((∑ i : Fin k, ∑ j : Fin k, P i j ^ 2) + 1) *
        ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x)) := by
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_unit
  have hx : x = P *ᵥ (P⁻¹ *ᵥ x) := by rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
  have h1 : x ⬝ᵥ x ≤
    (∑ i : Fin k, ∑ j : Fin k, P i j ^ 2) * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x)) := by
    conv_lhs => rw [hx]
    exact mulVec_dot_le_frob P (P⁻¹ *ᵥ x)
  have hnn : 0 ≤ (P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x) := Finset.sum_nonneg fun _ _ =>
    mul_self_nonneg _
  nlinarith

private lemma pow_mul_exp_neg_sq_le_inv (m : ℕ) {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) :
    R ^ m * Real.exp (-c * R ^ 2) ≤ (((m + 1).factorial : ℝ) / c ^ (m + 1)) / R := by
  have hR_pos : 0 < R := by linarith
  have hcR : 0 ≤ c * R := by positivity
  have hexp1 : (c * R) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp (c * R) :=
    Real.pow_div_factorial_le_exp _ hcR (m + 1)
  have hexp2 : Real.exp (c * R) ≤ Real.exp (c * R ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hle : (c * R) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ Real.exp (c * R ^ 2) :=
    le_trans hexp1 hexp2
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hinv : Real.exp (-c * R ^ 2) ≤ ((m + 1).factorial : ℝ) / (c * R) ^ (m + 1) := by
    have hpos : 0 < (c * R) ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
    have h1 := inv_anti₀ hpos hle
    rw [← Real.exp_neg, inv_div] at h1
    have hneg : -(c * R ^ 2) = -c * R ^ 2 := by ring
    rwa [hneg] at h1
  calc R ^ m * Real.exp (-c * R ^ 2)
      ≤ R ^ m * (((m + 1).factorial : ℝ) / (c * R) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (((m + 1).factorial : ℝ) / c ^ (m + 1)) / R := by
        rw [mul_pow, pow_succ]
        field_simp [ne_of_gt hc, ne_of_gt hR_pos]; ring

private lemma exists_R1_for_b_and_q0 {k : ℕ} (hk : 0 < k)
    (U : Matrix (Fin 2) (Fin k) ℝ) (P : Matrix (Fin k) (Fin k) ℝ) (hP_det : P.det ≠ 0)
    (d : Fin k → ℝ) (aMin aMax c_min c_x2 c_x K_quad : ℝ)
    (haMin : 0 < aMin) (haMax : 0 < aMax) (hc_x2 : 0 < c_x2) (hc_x : 0 < c_x)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin k, aMin ≤ 1 + t * d j ∧ 1 + t * d j ≤
      aMax)
    (hc_min_le : c_min ≤ 1 / (2 * aMax))
    (hc_x2_eq : c_x2 = c_min / ((∑ i : Fin k, ∑ j : Fin k, P i j ^ 2) + 1))
    (hexp_quad_le : ∀ x : Fin k → ℝ,
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c_min *
        ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) ≤
        K_quad * Real.exp (-c_x * (x ⬝ᵥ x)))
    {η : ℝ} (hη : 0 < η) (hUP_lt : ∑ r : Fin 2, ∑ j : Fin k, ((U * P) r j) ^ 2 < η / 8)
    {N : ℕ} (hN_pos : 0 < N) :
    let b : (Fin k → ℝ) → ℝ := fun x =>
      (1 / (N : ℝ)) * ∑ m : Fin N, multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ x)
    let q0 : (Fin k → ℝ) → ℝ := fun x =>
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x)
    let Sbox : ℕ → Set (Fin k → ℝ) := fun R =>
      Set.univ.pi (fun _ : Fin k => Set.Ico (-(R : ℝ)) (R : ℝ))
    let A0_zero : ℝ := ((Real.sqrt (2 * Real.pi * 1))⁻¹) ^ k
    let K_tail : ℝ :=
      A0_zero * K_quad * (k : ℝ) * (2 / (1 - Real.exp (-c_x)) + 1) ^ (k - 1) *
        (2 / (1 - Real.exp (-c_x)))
    ∃ R₁ : ℕ, 1 ≤ R₁ ∧
      (3 / 4) * |P.det| < ∫ x in Sbox R₁, b x ∧
      ∫ x in Sbox R₁, q0 x < (η / 8) * |P.det| ∧
      K_tail * Real.exp (-c_x * (R₁ : ℝ)) < (η / 32) * |P.det| := by
  intro b q0 Sbox A0_zero K_tail
  set Δ : ℝ := |P.det|
  have hΔ : 0 < Δ := abs_pos.mpr hP_det
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set Pfrob : ℝ := (∑ i : Fin k, ∑ j : Fin k, P i j ^ 2) + 1
  have hPfrob : 0 < Pfrob := by positivity
  have hterm_int : ∀ m : Fin N,
      MeasureTheory.Integrable (fun x : Fin k → ℝ =>
        multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ x)) := fun m => by
    have hm : ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast le_of_lt m.isLt)⟩
    set A0 := ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k
    have hdom : MeasureTheory.Integrable
        (fun x : Fin k → ℝ => A0 * ∏ j : Fin k, Real.exp (-c_x2 * x j ^ 2)) := by
      refine MeasureTheory.Integrable.const_mul ?_ A0
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hc_x2
    refine hdom.mono'
      ((continuous_multiGauss d _).comp
        (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (multiGauss_nonneg (fun j => lt_of_lt_of_le haMin (ha _ hm j).1) _)]
    have h1 := multiGauss_le_exp haMin haMax (ha _ hm) (P⁻¹ *ᵥ x)
    have h2 : c_x2 * (x ⬝ᵥ x) ≤
      (1 / (2 * aMax)) * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x)) := by
      have hP1 := inv_mulVec_dot_ge P hP_det x
      have hnn : 0 ≤ (P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x) := Finset.sum_nonneg fun _ _ =>
        mul_self_nonneg _
      have h2a := mul_le_mul_of_nonneg_left hP1 (le_of_lt hc_x2)
      have heq : c_x2 * (Pfrob * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) =
          c_min * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x)) := by
        rw [hc_x2_eq]; dsimp only [Pfrob]; field_simp [ne_of_gt hPfrob]
      nlinarith
    have hprod : ∏ j : Fin k, Real.exp (-c_x2 * x j ^ 2) = Real.exp (-c_x2 * (x ⬝ᵥ x)) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]; congr 2; simp [dotProduct, sq]
    rw [hprod]
    exact le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by
      positivity))
  have hb_integrable : MeasureTheory.Integrable b :=
    (MeasureTheory.integrable_finsetSum _ fun m _ => hterm_int m).const_mul _
  have hb_int_val : ∫ x : Fin k → ℝ, b x = Δ := by
    dsimp only [b]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun m _ => hterm_int m]
    have hterm_val : ∀ m : Fin N,
        ∫ x : Fin k → ℝ, multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ x) = Δ := fun m =>
          by
      have hm : ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast le_of_lt m.isLt)⟩
      rw [integral_comp_mulVec_inv P hP_det (continuous_multiGauss d _),
        multiGauss_integral (fun j => lt_of_lt_of_le haMin (ha _ hm j).1), mul_one]
    simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hN_real]
  have hS_mono : Monotone Sbox := fun R₁ R₂ hle x hx j hj => by
    have h := hx j hj
    have hR : (R₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hle
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hS_union : ⋃ R : ℕ, Sbox R = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Sbox, Set.mem_univ_pi, Set.mem_Ico]
    obtain ⟨R, hR⟩ := exists_nat_gt (∑ j : Fin k, |x j|)
    refine ⟨R, fun j => ?_⟩
    have hj : |x j| ≤ ∑ i : Fin k, |x i| :=
      Finset.single_le_sum (f := fun i : Fin k => |x i|) (fun _ _ =>
        abs_nonneg _) (Finset.mem_univ j)
    have hlt : |x j| < (R : ℝ) := lt_of_le_of_lt hj hR
    exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2⟩
  have htend_b : Filter.Tendsto (fun R : ℕ => ∫ x in Sbox R, b x) Filter.atTop (nhds Δ) := by
    have h1 := MeasureTheory.tendsto_setIntegral_of_monotone
      (fun R => MeasurableSet.univ_pi fun _ => measurableSet_Ico) hS_mono hb_integrable.integrableOn
    rwa [hS_union, MeasureTheory.setIntegral_univ, hb_int_val] at h1
  have hev_b : ∀ᶠ R : ℕ in Filter.atTop, (3 / 4) * Δ < ∫ x in Sbox R, b x :=
    htend_b.eventually (Ioi_mem_nhds (by linarith))
  have hev_tail : ∀ᶠ R : ℕ in Filter.atTop, K_tail * Real.exp (-c_x * (R : ℝ)) <
    (η / 32) * Δ := by
    have ht0 : Filter.Tendsto (fun R : ℕ => K_tail * Real.exp (-c_x * (R : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun R : ℕ => -c_x * (R : ℝ)) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul K_tail
    exact ht0.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨R₁, hR₁_ge1, hR₁_b, hR₁_tail⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hev_b.and hev_tail)).exists
  have hq0_cont : Continuous q0 := by
    dsimp only [q0]
    exact (continuous_finsetSum _ fun r _ =>
      ((continuous_apply r).comp (Matrix.toLin' U).continuous_of_finiteDimensional).pow 2).mul
      ((continuous_multiGauss d 0).comp (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional)
  have hq0_integrable : MeasureTheory.Integrable q0 := by
    have hdom : MeasureTheory.Integrable
        (fun x : Fin k → ℝ =>
          (A0_zero * K_quad) * ∏ j : Fin k, Real.exp (-c_x * x j ^ 2)) := by
      refine MeasureTheory.Integrable.const_mul ?_ _
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hc_x
    refine hdom.mono' hq0_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hUx_nn : 0 ≤ ∑ r : Fin 2, (U *ᵥ x) r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hUx_nn (multiGauss_nonneg (fun _ =>
      by simp) _))]
    have h1 := multiGauss_le_exp (d := d) (t := 0) zero_lt_one zero_lt_one
      (fun _ => by simp) (P⁻¹ *ᵥ x)
    have hc_le : c_min ≤ 1 / (2 * 1) := by
      have h1a : 1 ≤ aMax := by
        have := (ha 0 ⟨le_refl 0, zero_le_one⟩ ⟨0, hk⟩).2; simpa using this
      exact le_trans hc_min_le
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have h2 : Real.exp (-(1 / (2 * 1)) * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) ≤
        Real.exp (-c_min * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ (P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x) := Finset.sum_nonneg fun _ _ =>
        mul_self_nonneg _
      nlinarith
    have h3 : q0 x ≤ A0_zero * ((∑ r : Fin 2, (U *ᵥ x) r ^ 2) *
        Real.exp (-c_min * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x)))) := by
      dsimp only [q0]
      have hmg_le := le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      have := mul_le_mul_of_nonneg_left hmg_le hUx_nn
      linarith
    have hprod : ∏ j : Fin k, Real.exp (-c_x * x j ^ 2) = Real.exp (-c_x * (x ⬝ᵥ x)) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]; congr 2; simp [dotProduct, sq]
    rw [hprod]
    exact le_trans h3 (by
      have := mul_le_mul_of_nonneg_left (hexp_quad_le x) (show (0 : ℝ) ≤ A0_zero by positivity)
      linarith)
  have hq0_int_le : ∫ x in Sbox R₁, q0 x < (η / 8) * Δ := by
    have hle : ∫ x in Sbox R₁, q0 x ≤ ∫ x : Fin k → ℝ, q0 x :=
      MeasureTheory.setIntegral_le_integral hq0_integrable
        (Filter.Eventually.of_forall fun x =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (multiGauss_nonneg (fun _ => by simp) _))
    rw [quad_multiGauss_zero_integral U P hP_det d] at hle
    exact lt_of_le_of_lt hle (by
      have := mul_lt_mul_of_pos_left hUP_lt hΔ
      dsimp only [Δ]; linarith)
  exact ⟨R₁, hR₁_ge1, hR₁_b, hq0_int_le, hR₁_tail⟩

private lemma real_weight_bdy_bound {k : ℕ}
    (U : Matrix (Fin 2) (Fin k) ℝ) (P : Matrix (Fin k) (Fin k) ℝ) (hP_det : P.det ≠ 0)
    (d : Fin k → ℝ) (ν : (Fin k → ℤ) →₀ ℚ)
    (aMin aMax c_min c_x2 : ℝ) (haMin : 0 < aMin) (haMax : 0 < aMax) (hc_x2 : 0 < c_x2)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin k, aMin ≤ 1 + t * d j ∧ 1 + t * d j ≤
      aMax)
    (hc_min_le : c_min ≤ 1 / (2 * aMax))
    (hc_x2_eq : c_x2 = c_min / ((∑ i : Fin k, ∑ j : Fin k, P i j ^ 2) + 1))
    {N n M_ν R : ℕ} (hN_pos : 0 < N) (hn_pos : 0 < n)
    (hMν_ge : ∀ γ ∈ ν.support, ∀ j : Fin k, |γ j| ≤ (M_ν : ℤ))
    (hR_ge_4M : 4 * M_ν + 1 ≤ R) :
    let b : (Fin k → ℝ) → ℝ := fun x =>
      (1 / (N : ℝ)) * ∑ m : Fin N, multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ x)
    let E : Finset (Fin k → ℤ) :=
      Fintype.piFinset (fun _ : Fin k => Finset.Icc (-((R * n : ℕ) : ℤ)) ((R * n : ℕ) : ℤ))
    let w : (Fin k → ℤ) → ℝ := fun v => if v ∈ E then b (fun j =>
      (v j : ℝ) / (n : ℝ)) else 0
    let E_μ : Finset (Fin k → ℤ) :=
      Fintype.piFinset (fun _ : Fin k =>
        Finset.Icc (-((R * n + M_ν : ℕ) : ℤ)) ((R * n + M_ν : ℕ) : ℤ))
    let B_R : Finset (Fin k → ℤ) :=
      E_μ.filter (fun v => ¬∀ j : Fin k, |v j| ≤ ((R * n - M_ν : ℕ) : ℤ))
    let A0_all : ℝ := ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k
    let ν_l1 : ℝ := ∑ γ ∈ ν.support, |(ν γ : ℝ)|
    let Ufrob : ℝ := (∑ r : Fin 2, ∑ j : Fin k, U r j ^ 2) + 1
    let c_bdy : ℝ := c_x2 / 4
    let K_bdy : ℝ :=
      (4 * (n : ℝ)) ^ k * ν_l1 * A0_all * Ufrob * (k : ℝ) * (2 * (n : ℝ)) ^ 2
    ∑ v ∈ B_R, max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ))) 0 *
        (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) ≤
      K_bdy * (R : ℝ) ^ (k + 2) * Real.exp (-c_bdy * (R : ℝ) ^ 2) := by
  intro b E w E_μ B_R A0_all ν_l1 Ufrob c_bdy K_bdy
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set Pfrob : ℝ := (∑ i : Fin k, ∑ j : Fin k, P i j ^ 2) + 1
  have hPfrob : 0 < Pfrob := by positivity
  have hUfrob : 0 < Ufrob := by positivity
  have hb_nonneg : ∀ x : Fin k → ℝ, 0 ≤ b x := fun x => by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)
    have hm : ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast le_of_lt m.isLt)⟩
    exact multiGauss_nonneg (fun j => lt_of_lt_of_le haMin (ha _ hm j).1) _
  have hw_nn : ∀ v, 0 ≤ w v := fun v => by
    dsimp only [w]; split_ifs
    · exact hb_nonneg _
    · exact le_refl 0
  have hterm_bdy : ∀ v ∈ B_R,
      max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ))) 0 *
          (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) ≤
        ν_l1 * A0_all * Real.exp (-c_bdy * (R : ℝ) ^ 2) *
          (Ufrob * (k : ℝ) * (2 * (R : ℝ) * (n : ℝ)) ^ 2) := fun v hv => by
    have hv_mem : v ∈ E_μ := (Finset.mem_filter.mp hv).1
    have hv_not : ¬∀ j : Fin k, |v j| ≤ ((R * n - M_ν : ℕ) : ℤ) :=
      (Finset.mem_filter.mp hv).2
    push Not at hv_not
    obtain ⟨j₀, hj₀⟩ := hv_not
    have hμ_le : max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ))) 0 ≤
        ν_l1 * A0_all * Real.exp (-c_bdy * (R : ℝ) ^ 2) := by
      have h1 : max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ))) 0 ≤
          |∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ)| := by
        rw [max_le_iff]; exact ⟨neg_le_abs _, abs_nonneg _⟩
      refine le_trans h1 ?_
      calc |∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ)|
          ≤ ∑ γ ∈ ν.support, |(ν γ : ℝ) * w (v - γ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ γ ∈ ν.support, |(ν γ : ℝ)| * (A0_all * Real.exp (-c_bdy *
            (R : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun γ hγ => ?_
            rw [abs_mul, abs_of_nonneg (hw_nn _)]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            dsimp only [w]
            split_ifs
            · dsimp only [b]
              have hγj₀ := hMν_ge γ hγ j₀
              have hR_mul : 4 * M_ν ≤ R * n :=
                le_trans (by omega : 4 * M_ν ≤ R) (Nat.le_mul_of_pos_right R hn_pos)
              have hdiff_ge : (R : ℝ) / 2 ≤ |(((v - γ) j₀ : ℤ) : ℝ) / (n : ℝ)| := by
                rw [abs_div, abs_of_pos hn_real, le_div_iff₀ hn_real]
                have habs_int : (R * n : ℤ) - 2 * (M_ν : ℤ) ≤ |(v - γ) j₀| := by
                  have hsub_eq : (v - γ) j₀ = v j₀ - γ j₀ := rfl
                  rw [hsub_eq]
                  have htri := abs_sub_abs_le_abs_sub (v j₀) (γ j₀)
                  omega
                have hhalf : ((R * n : ℤ) : ℝ) / 2 ≤
                  ((R * n : ℤ) - 2 * (M_ν : ℤ) : ℤ) := by
                  have : 4 * (M_ν : ℝ) ≤ (R : ℝ) * (n : ℝ) := by exact_mod_cast hR_mul
                  push_cast; linarith
                have habs_R : (((R * n : ℤ) - 2 * (M_ν : ℤ) : ℤ) : ℝ) ≤
                  |((v - γ) j₀ : ℝ)| := by
                  exact_mod_cast habs_int
                push_cast at hhalf habs_R
                linarith
              have hdot_ge : (R : ℝ) ^ 2 / 4 ≤
                  (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ)) ⬝ᵥ
                    (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ)) := by
                have hsq : (R : ℝ) ^ 2 / 4 ≤
                  ((((v - γ) j₀ : ℤ) : ℝ) / (n : ℝ)) ^ 2 := by
                  have hpow2 := pow_le_pow_left₀ (by positivity) hdiff_ge 2
                  have hhalf2 : ((R : ℝ) / 2) ^ 2 = (R : ℝ) ^ 2 / 4 := by ring
                  rw [sq_abs] at hpow2
                  linarith
                calc (R : ℝ) ^ 2 / 4 ≤ ((((v - γ) j₀ : ℤ) : ℝ) / (n : ℝ)) ^ 2 := hsq
                  _ ≤ ∑ j : Fin k, ((((v - γ) j : ℤ) : ℝ) / (n : ℝ)) ^ 2 :=
                      Finset.single_le_sum
                        (f := fun j : Fin k => ((((v - γ) j : ℤ) : ℝ) / (n : ℝ)) ^ 2)
                        (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
                  _ = _ := by simp [dotProduct, sq]
              have hm_le : ∀ m : Fin N,
                  multiGauss d ((m : ℝ) / (N : ℝ))
                    (P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ))) ≤
                    A0_all * Real.exp (-c_bdy * (R : ℝ) ^ 2) := fun m => by
                have hm : ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast le_of_lt m.isLt)⟩
                have h1 := multiGauss_le_exp haMin haMax (ha _ hm)
                  (P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ)))
                have hP1 := inv_mulVec_dot_ge P hP_det (fun j =>
                  (((v - γ) j : ℤ) : ℝ) / (n : ℝ))
                have h2 : c_bdy * (R : ℝ) ^ 2 ≤
                    (1 / (2 * aMax)) *
                      ((P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ))) ⬝ᵥ
                        (P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ)))) := by
                  have h2a := mul_le_mul_of_nonneg_left hP1 (le_of_lt hc_x2)
                  have heq : c_x2 * (Pfrob *
                      ((P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ))) ⬝ᵥ
                        (P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ))))) =
                      c_min * ((P⁻¹ *ᵥ (fun j =>
                        (((v - γ) j : ℤ) : ℝ) / (n : ℝ))) ⬝ᵥ
                        (P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ)))) := by
                    rw [hc_x2_eq]; dsimp only [Pfrob]; field_simp [ne_of_gt hPfrob]
                  have hnn : 0 ≤ (P⁻¹ *ᵥ (fun j =>
                    (((v - γ) j : ℤ) : ℝ) / (n : ℝ))) ⬝ᵥ
                      (P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ))) :=
                    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
                  have h3 := mul_le_mul_of_nonneg_left hdot_ge (le_of_lt hc_x2)
                  dsimp only [c_bdy]; nlinarith
                exact le_trans h1
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
              calc (1 / (N : ℝ)) * ∑ m : Fin N,
                    multiGauss d ((m : ℝ) / (N : ℝ))
                      (P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ)))
                  ≤ (1 / (N : ℝ)) * ∑ _m : Fin N, (A0_all * Real.exp (-c_bdy *
                    (R : ℝ) ^ 2)) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hm_le m) (by positivity)
                _ = A0_all * Real.exp (-c_bdy * (R : ℝ) ^ 2) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    field_simp [ne_of_gt hN_real]
            · positivity
        _ = ν_l1 * A0_all * Real.exp (-c_bdy * (R : ℝ) ^ 2) := by
            rw [← Finset.sum_mul, mul_assoc]
    have hquad_le : ∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2 ≤
        Ufrob * (k : ℝ) * (2 * (R : ℝ) * (n : ℝ)) ^ 2 := by
      have h1 := mulVec_dot_le_frob U (fun p => (v p : ℝ))
      have h2 : ∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2 =
          (U *ᵥ (fun p => (v p : ℝ))) ⬝ᵥ (U *ᵥ (fun p => (v p : ℝ))) := by
        simp [Matrix.mulVec, dotProduct, sq]
      have hv_dot : (fun p => (v p : ℝ)) ⬝ᵥ (fun p => (v p : ℝ)) ≤
          (k : ℝ) * (2 * (R : ℝ) * (n : ℝ)) ^ 2 := by
        calc (fun p => (v p : ℝ)) ⬝ᵥ (fun p => (v p : ℝ))
            = ∑ p : Fin k, (v p : ℝ) ^ 2 := by simp [dotProduct, sq]
          _ ≤ ∑ _p : Fin k, (2 * (R : ℝ) * (n : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hp := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hv_mem) p)
              have hM_le : M_ν ≤ R * n := le_trans (by omega : M_ν ≤ R)
                (Nat.le_mul_of_pos_right R hn_pos)
              have habs : |(v p : ℝ)| ≤ 2 * (R : ℝ) * (n : ℝ) := by
                have h1 : |v p| ≤ (R * n + M_ν : ℕ) := by rw [abs_le]; exact hp
                have h2 : ((R * n + M_ν : ℕ) : ℝ) ≤ 2 * (R : ℝ) * (n : ℝ) := by
                  have hnat : R * n + M_ν ≤ 2 * (R * n) := by omega
                  have hcast : ((R * n + M_ν : ℕ) : ℝ) ≤ ((2 * (R * n) : ℕ) : ℝ) := by
                    exact_mod_cast hnat
                  push_cast at hcast ⊢; linarith
                exact le_trans (by exact_mod_cast h1) h2
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (k : ℝ) * (2 * (R : ℝ) * (n : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h2]
      have hnn : 0 ≤ (fun p => (v p : ℝ)) ⬝ᵥ (fun p => (v p : ℝ)) :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have h3 : (∑ r : Fin 2, ∑ p : Fin k, U r p ^ 2) *
          ((fun p => (v p : ℝ)) ⬝ᵥ (fun p => (v p : ℝ))) ≤
          Ufrob * ((k : ℝ) * (2 * (R : ℝ) * (n : ℝ)) ^ 2) :=
        mul_le_mul (by dsimp only [Ufrob]; linarith) hv_dot hnn (le_of_lt hUfrob)
      linarith
    exact mul_le_mul hμ_le hquad_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by have : 0 ≤ ν_l1 := Finset.sum_nonneg fun _ _ => abs_nonneg _; positivity)
  have hcard_B : (B_R.card : ℝ) ≤ (4 * (R : ℝ) * (n : ℝ)) ^ k := by
    have h1 : B_R.card ≤ E_μ.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : E_μ.card = (2 * (R * n + M_ν) + 1) ^ k := by
      dsimp only [E_μ]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; rw [Int.card_Icc]; omega
    have h3 : 2 * (R * n + M_ν) + 1 ≤ 4 * (R * n) := by
      have : 2 * M_ν + 1 ≤ R := by omega
      have : 2 * M_ν + 1 ≤ R * n := le_trans this (Nat.le_mul_of_pos_right R hn_pos)
      omega
    have h4 : B_R.card ≤ (4 * (R * n)) ^ k := le_trans h1 (h2 ▸ Nat.pow_le_pow_left h3 k)
    have h5 : (B_R.card : ℝ) ≤ (((4 * (R * n)) ^ k : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at h5
    linarith [show (4 * ((R : ℝ) * (n : ℝ))) ^ k = (4 * (R : ℝ) * (n : ℝ)) ^ k by ring]
  calc ∑ v ∈ B_R, max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ))) 0 *
        (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)
      ≤ ∑ _v ∈ B_R, ν_l1 * A0_all * Real.exp (-c_bdy * (R : ℝ) ^ 2) *
          (Ufrob * (k : ℝ) * (2 * (R : ℝ) * (n : ℝ)) ^ 2) := Finset.sum_le_sum hterm_bdy
    _ = (B_R.card : ℝ) * (ν_l1 * A0_all * Real.exp (-c_bdy * (R : ℝ) ^ 2) *
          (Ufrob * (k : ℝ) * (2 * (R : ℝ) * (n : ℝ)) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (R : ℝ) * (n : ℝ)) ^ k * (ν_l1 * A0_all * Real.exp (-c_bdy * (R : ℝ) ^ 2) *
          (Ufrob * (k : ℝ) * (2 * (R : ℝ) * (n : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard_B
          (by have : 0 ≤ ν_l1 := Finset.sum_nonneg fun _ _ => abs_nonneg _; positivity)
    _ = K_bdy * (R : ℝ) ^ (k + 2) * Real.exp (-c_bdy * (R : ℝ) ^ 2) := by
        dsimp only [K_bdy]
        rw [show 4 * (R : ℝ) * (n : ℝ) = (4 * (n : ℝ)) * (R : ℝ) by ring, mul_pow,
          show 2 * (R : ℝ) * (n : ℝ) = (2 * (n : ℝ)) * (R : ℝ) by ring, mul_pow, pow_add]
        ring

private lemma real_weight_int_pointwise {k : ℕ}
    (U : Matrix (Fin 2) (Fin k) ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (hd : ∀ j : Fin k, 0 < 1 + d j)
    (ν : (Fin k → ℤ) →₀ ℚ)
    (C_t c₀ C_ν c₁ c_min c_x K_quad : ℝ) (hCt_pos : 0 < C_t) (hCν_pos : 0 < C_ν)
    (hc0_ge : c_min ≤ c₀) (hc1_ge : c_min ≤ c₁)
    (ht_taylor : ∀ (N : ℕ), 0 < N → ∀ y : Fin k → ℝ,
      |(1 / (N : ℝ)) * ∑ m : Fin N, multiGaussT1 d ((m : ℝ) / (N : ℝ)) y *
          multiGauss d ((m : ℝ) / (N : ℝ)) y - (multiGauss d 1 y - multiGauss d 0 y)| ≤
        (C_t / (N : ℝ)) * Real.exp (-c₀ * (y ⬝ᵥ y)))
    (hconv_taylor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (y : Fin k → ℝ) {h : ℝ}, 0 < h →
      h ≤ 1 →
      |∑ γ ∈ ν.support, (ν γ : ℝ) *
          multiGauss d t (y - h • (P⁻¹ *ᵥ (fun p => (γ p : ℝ)))) -
        h ^ 2 * (multiGaussT1 d t y * multiGauss d t y)| ≤
        C_ν * h ^ 3 * Real.exp (-c₁ * (y ⬝ᵥ y)))
    (hexp_quad_le : ∀ x : Fin k → ℝ,
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c_min *
        ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) ≤
        K_quad * Real.exp (-c_x * (x ⬝ᵥ x)))
    {N n M_ν R : ℕ} (hN_pos : 0 < N) (hn_pos : 0 < n)
    (hMν_ge : ∀ γ ∈ ν.support, ∀ j : Fin k, |γ j| ≤ (M_ν : ℤ))
    (hM_le : M_ν ≤ R * n)
    (v : Fin k → ℤ) (hv_int : ∀ j : Fin k, |v j| ≤ ((R * n - M_ν : ℕ) : ℤ)) :
    let b : (Fin k → ℝ) → ℝ := fun x =>
      (1 / (N : ℝ)) * ∑ m : Fin N, multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ x)
    let E : Finset (Fin k → ℤ) :=
      Fintype.piFinset (fun _ : Fin k => Finset.Icc (-((R * n : ℕ) : ℤ)) ((R * n : ℕ) : ℤ))
    let w : (Fin k → ℤ) → ℝ := fun u => if u ∈ E then b (fun j =>
      (u j : ℝ) / (n : ℝ)) else 0
    let q0 : (Fin k → ℝ) → ℝ := fun x =>
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x)
    max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ))) 0 *
        (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) ≤
      q0 (fun j => (v j : ℝ) / (n : ℝ)) +
        ((C_t / (N : ℝ) + C_ν / (n : ℝ)) * K_quad) *
          Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
  intro b E w q0
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let μv : ℝ := ∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ)
  let x : Fin k → ℝ := fun j => (v j : ℝ) / (n : ℝ)
  let y : Fin k → ℝ := P⁻¹ *ᵥ x
  have hμ_eq : μv =
      (1 / (N : ℝ)) * ∑ m : Fin N, ∑ γ ∈ ν.support, (ν γ : ℝ) *
        multiGauss d ((m : ℝ) / (N : ℝ))
          (y - (1 / (n : ℝ)) • (P⁻¹ *ᵥ (fun p => (γ p : ℝ)))) := by
    dsimp only [μv]
    have hmem_E : ∀ γ ∈ ν.support, v - γ ∈ E := fun γ hγ => by
      rw [Fintype.mem_piFinset]
      intro j
      have h1 := abs_le.mp (hv_int j)
      have h2 := abs_le.mp (hMν_ge γ hγ j)
      rw [Finset.mem_Icc]
      have hsub_eq : (v - γ) j = v j - γ j := rfl
      rw [hsub_eq]; omega
    have harg : ∀ γ : Fin k → ℤ,
        P⁻¹ *ᵥ (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ)) =
          y - (1 / (n : ℝ)) • (P⁻¹ *ᵥ (fun p => (γ p : ℝ))) := fun γ => by
      have hvec : (fun j => (((v - γ) j : ℤ) : ℝ) / (n : ℝ)) =
          x - (1 / (n : ℝ)) • (fun p => (γ p : ℝ)) := by
        ext j; simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub]; ring
      rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul]
    calc ∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ)
        = ∑ γ ∈ ν.support, (ν γ : ℝ) *
            ((1 / (N : ℝ)) * ∑ m : Fin N, multiGauss d ((m : ℝ) / (N : ℝ))
              (y - (1 / (n : ℝ)) • (P⁻¹ *ᵥ (fun p => (γ p : ℝ))))) := by
          refine Finset.sum_congr rfl fun γ hγ => ?_
          dsimp only [w]; rw [ite_eq_left (hmem_E γ hγ)]; dsimp only [b]; rw [harg γ]
      _ = (1 / (N : ℝ)) * ∑ m : Fin N, ∑ γ ∈ ν.support, (ν γ : ℝ) *
            multiGauss d ((m : ℝ) / (N : ℝ))
              (y - (1 / (n : ℝ)) • (P⁻¹ *ᵥ (fun p => (γ p : ℝ)))) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun γ _ => ?_; ring
  have hconv_err : |μv - (1 / (n : ℝ)) ^ 2 *
      ((1 / (N : ℝ)) * ∑ m : Fin N,
        multiGaussT1 d ((m : ℝ) / (N : ℝ)) y * multiGauss d ((m : ℝ) / (N : ℝ)) y)| ≤
      (C_ν / (n : ℝ) ^ 3) * Real.exp (-c₁ * (y ⬝ᵥ y)) := by
    rw [hμ_eq]
    have hdiff : (1 / (N : ℝ)) * ∑ m : Fin N, ∑ γ ∈ ν.support, (ν γ : ℝ) *
          multiGauss d ((m : ℝ) / (N : ℝ))
            (y - (1 / (n : ℝ)) • (P⁻¹ *ᵥ (fun p => (γ p : ℝ)))) -
        (1 / (n : ℝ)) ^ 2 * ((1 / (N : ℝ)) * ∑ m : Fin N,
          multiGaussT1 d ((m : ℝ) / (N : ℝ)) y * multiGauss d ((m : ℝ) / (N : ℝ)) y) =
        (1 / (N : ℝ)) * ∑ m : Fin N,
          ((∑ γ ∈ ν.support, (ν γ : ℝ) *
            multiGauss d ((m : ℝ) / (N : ℝ))
              (y - (1 / (n : ℝ)) • (P⁻¹ *ᵥ (fun p => (γ p : ℝ))))) -
            (1 / (n : ℝ)) ^ 2 * (multiGaussT1 d ((m : ℝ) / (N : ℝ)) y *
              multiGauss d ((m : ℝ) / (N : ℝ)) y)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
    have h1n_le1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_real).mpr (by exact_mod_cast hn_pos)
    calc (1 / (N : ℝ)) * |∑ m : Fin N, _|
        ≤ (1 / (N : ℝ)) * ∑ _m : Fin N,
            C_ν * (1 / (n : ℝ)) ^ 3 * Real.exp (-c₁ * (y ⬝ᵥ y)) := by
          refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun m _ => ?_)) (by positivity)
          have hm : ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast le_of_lt m.isLt)⟩
          exact hconv_taylor _ hm y (by positivity) h1n_le1
      _ = (C_ν / (n : ℝ) ^ 3) * Real.exp (-c₁ * (y ⬝ᵥ y)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hN_real, ne_of_gt hn_real]
  have ht_err := ht_taylor N hN_pos y
  have hneg_le : max (-μv) 0 ≤
      (1 / (n : ℝ)) ^ 2 * (multiGauss d 0 y +
        (C_t / (N : ℝ)) * Real.exp (-c₀ * (y ⬝ᵥ y)) +
        (C_ν / (n : ℝ)) * Real.exp (-c₁ * (y ⬝ᵥ y))) := by
    have hmg1_nn : 0 ≤ (1 / (n : ℝ)) ^ 2 * multiGauss d 1 y :=
      mul_nonneg (by positivity) (multiGauss_nonneg (fun j => by simpa using hd j) y)
    have h1 := (abs_le.mp hconv_err).1
    have h2 := (abs_le.mp ht_err).1
    have h2' := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (1 / (n : ℝ)) ^ 2 by positivity)
    have hdiv : (1 / (n : ℝ)) ^ 2 * ((C_ν / (n : ℝ)) * Real.exp (-c₁ * (y ⬝ᵥ y))) =
        (C_ν / (n : ℝ) ^ 3) * Real.exp (-c₁ * (y ⬝ᵥ y)) := by
      field_simp [ne_of_gt hn_real]
    rw [max_le_iff]
    refine ⟨by linarith, by
      have hmg0_nn : 0 ≤ multiGauss d 0 y := multiGauss_nonneg (fun _ => by simp) y
      positivity⟩
  have hquad_scale : ∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2 =
      (n : ℝ) ^ 2 * (∑ r : Fin 2, (U *ᵥ x) r ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : ∑ p : Fin k, U r p * (v p : ℝ) = (n : ℝ) * (U *ᵥ x) r := by
      simp only [Matrix.mulVec, dotProduct, x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp [ne_of_gt hn_real]
    rw [h1, mul_pow]
  change max (-μv) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) ≤ _
  rw [hquad_scale]
  have hmul := mul_le_mul_of_nonneg_right hneg_le
    (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * (∑ r : Fin 2, (U *ᵥ x) r ^ 2) by
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hcancel : (1 / (n : ℝ)) ^ 2 * (multiGauss d 0 y +
        (C_t / (N : ℝ)) * Real.exp (-c₀ * (y ⬝ᵥ y)) +
        (C_ν / (n : ℝ)) * Real.exp (-c₁ * (y ⬝ᵥ y))) *
      ((n : ℝ) ^ 2 * (∑ r : Fin 2, (U *ᵥ x) r ^ 2)) =
      q0 x +
      (C_t / (N : ℝ)) * ((∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c₀ * (y ⬝ᵥ y))) +
      (C_ν / (n : ℝ)) * ((∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c₁ *
        (y ⬝ᵥ y))) := by
    dsimp only [q0, y]
    field_simp [ne_of_gt hn_real]
  rw [hcancel] at hmul
  have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hec0 : Real.exp (-c₀ * (y ⬝ᵥ y)) ≤ Real.exp (-c_min * (y ⬝ᵥ y)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hec1 : Real.exp (-c₁ * (y ⬝ᵥ y)) ≤ Real.exp (-c_min * (y ⬝ᵥ y)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hq_c0 : (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c₀ * (y ⬝ᵥ y)) ≤
      K_quad * Real.exp (-c_x * (x ⬝ᵥ x)) :=
    le_trans (mul_le_mul_of_nonneg_left hec0 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (hexp_quad_le x)
  have hq_c1 : (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c₁ * (y ⬝ᵥ y)) ≤
      K_quad * Real.exp (-c_x * (x ⬝ᵥ x)) :=
    le_trans (mul_le_mul_of_nonneg_left hec1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (hexp_quad_le x)
  have hx_dot : x ⬝ᵥ x = ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2 := by
    simp [x, dotProduct, sq]
  rw [hx_dot] at hq_c0 hq_c1
  have h1 := mul_le_mul_of_nonneg_left hq_c0 (show (0 : ℝ) ≤ C_t / (N : ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hq_c1 (show (0 : ℝ) ≤ C_ν / (n : ℝ) by positivity)
  linarith

private lemma real_weight_q0_sum_lt {k : ℕ} (hk : 0 < k)
    (U : Matrix (Fin 2) (Fin k) ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (aMax c_min c_x K_quad Δ η L_q : ℝ)
    (hc_x : 0 < c_x) (hL_q : 0 ≤ L_q) (hK_quad : 0 < K_quad)
    (haMax_ge1 : 1 ≤ aMax) (hc_min_le : c_min ≤ 1 / (2 * aMax)) (hηΔ : 0 ≤ η * Δ)
    (hexp_quad_le : ∀ x : Fin k → ℝ,
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c_min *
        ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) ≤
        K_quad * Real.exp (-c_x * (x ⬝ᵥ x)))
    {R₁ n R : ℕ} (hR₁_ge1 : 1 ≤ R₁) (hn_pos : 0 < n) (hR_gt_R1 : R₁ ≤ R)
    (hq0_int_le : ∫ x in Set.univ.pi (fun _ : Fin k => Set.Ico (-(R₁ : ℝ)) (R₁ : ℝ)),
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x) < (η / 8) * Δ)
    (hq_lip : ∀ x y : Fin k → ℝ,
      (∀ j : Fin k, -(R₁ : ℝ) ≤ x j ∧ x j ≤ (R₁ : ℝ)) →
      (∀ j : Fin k, -(R₁ : ℝ) ≤ y j ∧ y j ≤ (R₁ : ℝ)) →
      |(∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x) -
        (∑ r : Fin 2, (U *ᵥ y) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ y)| ≤
        L_q * ∑ j : Fin k, |x j - y j|)
    (hn_q : L_q * ((k : ℝ) / (n : ℝ)) * (2 * (R₁ : ℝ)) ^ k < (η / 16) * Δ)
    (hR₁_tail : ((Real.sqrt (2 * Real.pi * 1))⁻¹) ^ k * K_quad * (k : ℝ) *
      (2 / (1 - Real.exp (-c_x)) + 1) ^ (k - 1) * (2 / (1 - Real.exp (-c_x))) *
        Real.exp (-c_x * (R₁ : ℝ)) < (η / 32) * Δ) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin k =>
      Finset.Icc (-((R * n : ℕ) : ℤ)) ((R * n : ℕ) : ℤ)),
      (∑ r : Fin 2, (U *ᵥ (fun j => (v j : ℝ) / (n : ℝ))) r ^ 2) *
        multiGauss d 0 (P⁻¹ *ᵥ (fun j => (v j : ℝ) / (n : ℝ))) <
      (4 / 16) * η * (n : ℝ) ^ k * Δ := by
  have _ := hk
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set E : Finset (Fin k → ℤ) :=
    Fintype.piFinset (fun _ : Fin k => Finset.Icc (-((R * n : ℕ) : ℤ)) ((R * n : ℕ) : ℤ))
  set Box1 : Finset (Fin k → ℤ) :=
    Fintype.piFinset (fun _ : Fin k =>
      Finset.Ico (-((R₁ * n : ℕ) : ℤ)) ((R₁ * n : ℕ) : ℤ))
  let q0 : (Fin k → ℝ) → ℝ := fun x =>
    (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x)
  have hq0_cont : Continuous q0 := by
    dsimp only [q0]
    exact (continuous_finsetSum _ fun r _ =>
      ((continuous_apply r).comp (Matrix.toLin' U).continuous_of_finiteDimensional).pow 2).mul
      ((continuous_multiGauss d 0).comp (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional)
  have hBox1_sub : Box1 ⊆ E := by
    intro v hv; rw [Fintype.mem_piFinset] at hv ⊢; intro j
    have hj := Finset.mem_Ico.mp (hv j); rw [Finset.mem_Icc]
    have hmul : R₁ * n ≤ R * n := Nat.mul_le_mul_right n hR_gt_R1
    omega
  have hriem_q := riemann_sum_box_approx R₁ n hn_pos hq0_cont hL_q hq_lip
  have hq_box1 : ∑ v ∈ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ)) <
    (3 / 16) * η * (n : ℝ) ^ k * Δ := by
    have habs := (abs_le.mp hriem_q).2
    have h1 : (1 / (n : ℝ) ^ k) * ∑ v ∈ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ)) <
        (3 / 16) * η * Δ := by linarith [hq0_int_le, hn_q]
    have hmul := mul_lt_mul_of_pos_left h1 (pow_pos hn_real k)
    have heq : (n : ℝ) ^ k * ((1 / (n : ℝ) ^ k) * ∑ v ∈ Box1, q0 (fun j =>
      (v j : ℝ) / (n : ℝ))) =
        ∑ v ∈ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ)) := by field_simp [ne_of_gt hn_real]
    linarith
  set A0_zero : ℝ := ((Real.sqrt (2 * Real.pi * 1))⁻¹) ^ k
  have hq_le_exp : ∀ v : Fin k → ℤ,
      q0 (fun j => (v j : ℝ) / (n : ℝ)) ≤
        A0_zero * K_quad * Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) :=
          fun v => by
    let x : Fin k → ℝ := fun j => (v j : ℝ) / (n : ℝ)
    have h1 := multiGauss_le_exp (d := d) (t := 0) zero_lt_one zero_lt_one
      (fun _ => by simp) (P⁻¹ *ᵥ x)
    have hc_le : c_min ≤ 1 / (2 * 1) :=
      le_trans hc_min_le (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have h2 : Real.exp (-(1 / (2 * 1)) * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) ≤
        Real.exp (-c_min * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) := by
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ (P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x) := Finset.sum_nonneg fun _ _ =>
        mul_self_nonneg _
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left
      (le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 2))) fun r _ => sq_nonneg ((U *ᵥ x) r))
    have h4 := mul_le_mul_of_nonneg_left (hexp_quad_le x) (show (0 : ℝ) ≤ A0_zero by positivity)
    have hx_dot : x ⬝ᵥ x = ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2 := by
      simp [x, dotProduct, sq]
    rw [hx_dot] at h4
    dsimp only [q0]
    linarith
  have hq_rest : ∑ v ∈ E \ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ)) <
      (1 / 16) * η * (n : ℝ) ^ k * Δ := by
    have hsdiff := discrete_multi_exp_sdiff_box_le (k := k) hc_x hn_pos hR₁_ge1 hR_gt_R1
    have hq1 : ∑ v ∈ E \ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ)) ≤
        A0_zero * K_quad *
          ∑ v ∈ E \ Box1, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun v _ => hq_le_exp v
    have hq2 := mul_le_mul_of_nonneg_left hq1 (show (0 : ℝ) ≤ 1 / (n : ℝ) ^ k by positivity)
    have hq3 : A0_zero * K_quad * ((1 / (n : ℝ) ^ k) *
        ∑ v ∈ E \ Box1, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2)) ≤
        A0_zero * K_quad * ((3 / 2) * ((k : ℝ) * (2 / (1 - Real.exp (-c_x)) + 1) ^ (k - 1) *
          (2 / (1 - Real.exp (-c_x))) * Real.exp (-c_x * (R₁ : ℝ)))) :=
      mul_le_mul_of_nonneg_left hsdiff
        (mul_nonneg (show (0 : ℝ) ≤ A0_zero by positivity) (le_of_lt hK_quad))
    have hre : (1 / (n : ℝ) ^ k) * (A0_zero * K_quad *
        ∑ v ∈ E \ Box1, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2)) =
        A0_zero * K_quad * ((1 / (n : ℝ) ^ k) *
          ∑ v ∈ E \ Box1, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2)) := by
            ring
    have hKeq : A0_zero * K_quad * ((3 / 2) * ((k : ℝ) * (2 / (1 - Real.exp (-c_x)) + 1) ^ (k -
      1) *
        (2 / (1 - Real.exp (-c_x))) * Real.exp (-c_x * (R₁ : ℝ)))) =
        (3 / 2) * (A0_zero * K_quad * (k : ℝ) * (2 / (1 - Real.exp (-c_x)) + 1) ^ (k - 1) *
          (2 / (1 - Real.exp (-c_x))) * Real.exp (-c_x * (R₁ : ℝ))) := by ring
    have hlt : (1 / (n : ℝ) ^ k) * ∑ v ∈ E \ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ)) <
        (1 / 16) * η * Δ := by linarith [hq2, hq3, hre, hKeq, hR₁_tail, hηΔ]
    have hmul := mul_lt_mul_of_pos_left hlt (pow_pos hn_real k)
    have heq : (n : ℝ) ^ k * ((1 / (n : ℝ) ^ k) *
        ∑ v ∈ E \ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ))) =
        ∑ v ∈ E \ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ)) := by
          field_simp [ne_of_gt hn_real]
    linarith
  have hE_split : ∑ v ∈ E, q0 (fun j => (v j : ℝ) / (n : ℝ)) =
      (∑ v ∈ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ))) +
      (∑ v ∈ E \ Box1, q0 (fun j => (v j : ℝ) / (n : ℝ))) :=
    (Finset.sum_sdiff hBox1_sub).symm.trans (add_comm _ _)
  change ∑ v ∈ E, q0 (fun j => (v j : ℝ) / (n : ℝ)) < _
  linarith

private lemma real_weight_int_sum_lt {k : ℕ} (hk : 0 < k)
    (U : Matrix (Fin 2) (Fin k) ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (hd : ∀ j, 0 < 1 + d j) (ν : (Fin k → ℤ) →₀ ℚ)
    (C_t c₀ C_ν c₁ aMax c_min c_x K_quad Δ η L_q S_exp : ℝ)
    (hCt_pos : 0 < C_t) (hCν_pos : 0 < C_ν) (hc_x : 0 < c_x) (hL_q : 0 ≤ L_q)
    (hK_quad : 0 < K_quad) (haMax_ge1 : 1 ≤ aMax) (hηΔ : 0 ≤ η * Δ)
    (hc_min_c0 : c_min ≤ c₀) (hc_min_c1 : c_min ≤ c₁) (hc_min_aMax : c_min ≤
      1 / (2 * aMax))
    (ht_taylor : ∀ (N : ℕ), 0 < N → ∀ y : Fin k → ℝ,
      |(1 / (N : ℝ)) * ∑ m : Fin N, multiGaussT1 d ((m : ℝ) / (N : ℝ)) y *
          multiGauss d ((m : ℝ) / (N : ℝ)) y - (multiGauss d 1 y - multiGauss d 0 y)| ≤
        (C_t / (N : ℝ)) * Real.exp (-c₀ * (y ⬝ᵥ y)))
    (hconv_taylor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (y : Fin k → ℝ) {h : ℝ}, 0 < h →
      h ≤ 1 →
      |∑ γ ∈ ν.support, (ν γ : ℝ) *
          multiGauss d t (y - h • (P⁻¹ *ᵥ (fun p => (γ p : ℝ)))) -
        h ^ 2 * (multiGaussT1 d t y * multiGauss d t y)| ≤
        C_ν * h ^ 3 * Real.exp (-c₁ * (y ⬝ᵥ y)))
    (hexp_quad_le : ∀ x : Fin k → ℝ,
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c_min *
        ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) ≤
        K_quad * Real.exp (-c_x * (x ⬝ᵥ x)))
    {N R₁ n R M_ν : ℕ} (hN_pos : 0 < N) (hR₁_ge1 : 1 ≤ R₁) (hn_pos : 0 < n)
    (hR_gt_R1 : R₁ ≤ R) (hMν_ge : ∀ γ ∈ ν.support, ∀ j : Fin k, |γ j| ≤
      (M_ν : ℤ))
    (hM_le : M_ν ≤ R * n)
    (hS_exp : S_exp = (2 / (1 - Real.exp (-c_x)) + 1) ^ k)
    (hN_err : (C_t / (N : ℝ)) * K_quad * S_exp < (η / 16) * Δ)
    (hn_ν : (C_ν / (n : ℝ)) * K_quad * S_exp < (η / 16) * Δ)
    (hq0_int_le : ∫ x in Set.univ.pi (fun _ : Fin k => Set.Ico (-(R₁ : ℝ)) (R₁ : ℝ)),
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x) < (η / 8) * Δ)
    (hq_lip : ∀ x y : Fin k → ℝ,
      (∀ j : Fin k, -(R₁ : ℝ) ≤ x j ∧ x j ≤ (R₁ : ℝ)) →
      (∀ j : Fin k, -(R₁ : ℝ) ≤ y j ∧ y j ≤ (R₁ : ℝ)) →
      |(∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x) -
        (∑ r : Fin 2, (U *ᵥ y) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ y)| ≤
        L_q * ∑ j : Fin k, |x j - y j|)
    (hn_q : L_q * ((k : ℝ) / (n : ℝ)) * (2 * (R₁ : ℝ)) ^ k < (η / 16) * Δ)
    (hR₁_tail : ((Real.sqrt (2 * Real.pi * 1))⁻¹) ^ k * K_quad * (k : ℝ) *
      (2 / (1 - Real.exp (-c_x)) + 1) ^ (k - 1) * (2 / (1 - Real.exp (-c_x))) *
        Real.exp (-c_x * (R₁ : ℝ)) < (η / 32) * Δ) :
    let E : Finset (Fin k → ℤ) :=
      Fintype.piFinset (fun _ : Fin k => Finset.Icc (-((R * n : ℕ) : ℤ)) ((R * n : ℕ) : ℤ))
    let E_μ : Finset (Fin k → ℤ) :=
      Fintype.piFinset (fun _ : Fin k =>
        Finset.Icc (-((R * n + M_ν : ℕ) : ℤ)) ((R * n + M_ν : ℕ) : ℤ))
    let I_R : Finset (Fin k → ℤ) :=
      E_μ.filter (fun v => ∀ j : Fin k, |v j| ≤ ((R * n - M_ν : ℕ) : ℤ))
    let b : (Fin k → ℝ) → ℝ := fun x =>
      (1 / (N : ℝ)) * ∑ m : Fin N, multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ x)
    let w : (Fin k → ℤ) → ℝ := fun v => if v ∈ E then b (fun j =>
      (v j : ℝ) / (n : ℝ)) else 0
    let μ : (Fin k → ℤ) → ℝ := fun v => ∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ)
    ∑ v ∈ I_R, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) <
      (6 / 16) * η * (n : ℝ) ^ k * Δ := by
  intro E E_μ I_R b w μ
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let q0 : (Fin k → ℝ) → ℝ := fun x =>
    (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x)
  have hterm_int : ∀ v ∈ I_R,
      max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) ≤
        q0 (fun j => (v j : ℝ) / (n : ℝ)) +
          ((C_t / (N : ℝ) + C_ν / (n : ℝ)) * K_quad) *
            Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := fun v hv =>
    real_weight_int_pointwise U P d hd ν C_t c₀ C_ν c₁ c_min c_x K_quad hCt_pos hCν_pos
      hc_min_c0 hc_min_c1 ht_taylor hconv_taylor hexp_quad_le hN_pos hn_pos hMν_ge hM_le v
      (Finset.mem_filter.mp hv).2
  have hI_sub_E : I_R ⊆ E := by
    intro v hv
    have h1 := (Finset.mem_filter.mp hv).2
    rw [Fintype.mem_piFinset]
    intro j
    have h1a := abs_le.mp (h1 j)
    rw [Finset.mem_Icc]
    omega
  have hcoef_nn : (0 : ℝ) ≤ (C_t / (N : ℝ) + C_ν / (n : ℝ)) * K_quad :=
    mul_nonneg (add_nonneg (div_nonneg (le_of_lt hCt_pos) (le_of_lt hN_real))
      (div_nonneg (le_of_lt hCν_pos) (le_of_lt hn_real))) (le_of_lt hK_quad)
  have hsum_le :
      ∑ v ∈ I_R, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) ≤
        (∑ v ∈ E, q0 (fun j => (v j : ℝ) / (n : ℝ))) +
        ((C_t / (N : ℝ) + C_ν / (n : ℝ)) * K_quad) *
          ∑ v ∈ E, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
    calc _ ≤ ∑ v ∈ I_R, (q0 (fun j => (v j : ℝ) / (n : ℝ)) +
            ((C_t / (N : ℝ) + C_ν / (n : ℝ)) * K_quad) *
              Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2)) :=
          Finset.sum_le_sum hterm_int
      _ = (∑ v ∈ I_R, q0 (fun j => (v j : ℝ) / (n : ℝ))) +
          ((C_t / (N : ℝ) + C_ν / (n : ℝ)) * K_quad) *
            ∑ v ∈ I_R, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := add_le_add
          (Finset.sum_le_sum_of_subset_of_nonneg hI_sub_E fun v _ _ =>
            mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (multiGauss_nonneg (fun _ => by simp) _))
          (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hI_sub_E fun _ _ _ =>
              le_of_lt (Real.exp_pos _)) hcoef_nn)
  have hexp_sum := discrete_multi_exp_sum_le (k := k) hc_x hn_pos R
  rw [← hS_exp] at hexp_sum
  have hexp_sum' : ∑ v ∈ E, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) ≤
      (n : ℝ) ^ k * S_exp := by
    have hmul := mul_le_mul_of_nonneg_left hexp_sum (pow_nonneg (le_of_lt hn_real) k)
    have heq : (n : ℝ) ^ k * ((1 / (n : ℝ) ^ k) *
        ∑ v ∈ E, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2)) =
        ∑ v ∈ E, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) := by
      field_simp [ne_of_gt hn_real]
    linarith
  have hterm2_lt : ((C_t / (N : ℝ) + C_ν / (n : ℝ)) * K_quad) *
      ∑ v ∈ E, Real.exp (-c_x * ∑ j : Fin k, ((v j : ℝ) / (n : ℝ)) ^ 2) <
      (2 / 16) * η * (n : ℝ) ^ k * Δ := by
    have h1 := mul_le_mul_of_nonneg_left hexp_sum' hcoef_nn
    have h2 : (C_t / (N : ℝ) + C_ν / (n : ℝ)) * K_quad * ((n : ℝ) ^ k * S_exp) =
        (n : ℝ) ^ k * ((C_t / (N : ℝ)) * K_quad * S_exp + (C_ν / (n : ℝ)) * K_quad *
          S_exp) := by
      ring
    have h3 : (n : ℝ) ^ k * ((C_t / (N : ℝ)) * K_quad * S_exp + (C_ν / (n : ℝ)) * K_quad *
      S_exp) <
        (n : ℝ) ^ k * ((η / 16) * Δ + (η / 16) * Δ) :=
      mul_lt_mul_of_pos_left (add_lt_add hN_err hn_ν) (pow_pos hn_real k)
    linarith
  have hq_sum_lt : ∑ v ∈ E, q0 (fun j => (v j : ℝ) / (n : ℝ)) <
    (4 / 16) * η * (n : ℝ) ^ k * Δ :=
    real_weight_q0_sum_lt hk U P d aMax c_min c_x K_quad Δ η L_q hc_x hL_q hK_quad
      haMax_ge1 hc_min_aMax hηΔ hexp_quad_le hR₁_ge1 hn_pos hR_gt_R1 hq0_int_le hq_lip hn_q
        hR₁_tail
  linarith

private lemma exists_good_real_weight {k : ℕ} (hk : 0 < k)
    (U : Matrix (Fin 2) (Fin k) ℝ) (C : Matrix (Fin k) (Fin k) ℚ)
    (hC_symm : C.IsSymm) (hUCU : U * C.map (Rat.cast : ℚ → ℝ) * Uᵀ = 1)
    (ν : (Fin k → ℤ) →₀ ℚ)
    (hν0 : ∑ γ ∈ ν.support, ν γ = 0)
    (hν1 : ∀ p : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) = 0)
    (hν2 : ∀ p q : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) * (γ q : ℚ) = C p q)
    {η : ℝ} (hη : 0 < η) :
    ∃ (E : Finset (Fin k → ℤ)) (w : (Fin k → ℤ) → ℝ),
      (∀ v, 0 ≤ w v) ∧
      (∀ v, v ∉ E → w v = 0) ∧
      0 < ∑ v ∈ E, w v ∧
      ∀ S : Finset (Fin k → ℤ),
        (∀ v, (∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ)) ≠ 0 → v ∈ S) →
        ∑ v ∈ S, max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ))) 0 *
            (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) <
          (7 / 8) * η * (∑ v ∈ E, w v) := by
  have hCR_symm : (C.map (Rat.cast : ℚ → ℝ)).IsSymm := by
    ext p q; simp [hC_symm.apply p q]
  obtain ⟨P, d, hP_det, hd, hPdP, hUP_lt⟩ :=
    exists_simultaneous_diag U (C.map (Rat.cast : ℚ → ℝ)) hCR_symm hUCU (by linarith : 0 <
      η / 8)
  set Δ : ℝ := |P.det|
  have hΔ : 0 < Δ := abs_pos.mpr hP_det
  obtain ⟨aMin, aMax, haMin, haMax, ha⟩ := affine_bounds_of_pos hk d hd
  obtain ⟨C_t, c₀, hCt_pos, hc₀, ht_taylor⟩ := multiGauss_t_taylor_sum hk d hd
  obtain ⟨C_ν, c₁, hCν_pos, hc₁, hconv_taylor⟩ :=
    multiGauss_conv_taylor hk P hP_det d hd C hPdP ν hν0 hν1 hν2
  set c_min : ℝ := min (min c₀ c₁) (1 / (2 * aMax))
  have hc_min : 0 < c_min := lt_min (lt_min hc₀ hc₁) (by positivity)
  set Pfrob : ℝ := (∑ i : Fin k, ∑ j : Fin k, P i j ^ 2) + 1
  have hPfrob : 0 < Pfrob := by positivity
  set Ufrob : ℝ := (∑ r : Fin 2, ∑ j : Fin k, U r j ^ 2) + 1
  have hUfrob : 0 < Ufrob := by positivity
  set c_x2 : ℝ := c_min / Pfrob
  have hc_x2 : 0 < c_x2 := by positivity
  set c_x : ℝ := c_x2 / 2
  have hc_x : 0 < c_x := by positivity
  set K_quad : ℝ := Ufrob * (1 / (c_x2 / 2))
  have hK_quad : 0 < K_quad := by positivity
  have hexp_quad_le : ∀ x : Fin k → ℝ,
      (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c_min *
        ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) ≤
        K_quad * Real.exp (-c_x * (x ⬝ᵥ x)) := fun x => by
    have hU_le : ∑ r : Fin 2, (U *ᵥ x) r ^ 2 ≤ Ufrob * (x ⬝ᵥ x) := by
      have h1 := mulVec_dot_le_frob U x
      have h2 : ∑ r : Fin 2, (U *ᵥ x) r ^ 2 = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := by
        simp [dotProduct, sq]
      have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [h2]; dsimp only [Ufrob]; nlinarith
    have hP_le : c_x2 * (x ⬝ᵥ x) ≤ c_min * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x)) := by
      have h1 := inv_mulVec_dot_ge P hP_det x
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_x2)
      dsimp only [c_x2, Pfrob] at h2 ⊢
      have heq : c_min / ((∑ i : Fin k, ∑ j : Fin k, P i j ^ 2) + 1) *
          (((∑ i : Fin k, ∑ j : Fin k, P i j ^ 2) + 1) *
            ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) =
          c_min * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x)) := by
        field_simp [ne_of_gt hPfrob]
      linarith
    have hexp_le : Real.exp (-c_min * ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x))) ≤
        Real.exp (-c_x2 * (x ⬝ᵥ x)) := Real.exp_le_exp.mpr (by linarith)
    have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hpow := pow_mul_exp_neg_le 1 hc_x2 hx_nn
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpow
    calc (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * Real.exp (-c_min *
      ((P⁻¹ *ᵥ x) ⬝ᵥ (P⁻¹ *ᵥ x)))
        ≤ (Ufrob * (x ⬝ᵥ x)) * Real.exp (-c_x2 * (x ⬝ᵥ x)) :=
          mul_le_mul hU_le hexp_le (le_of_lt (Real.exp_pos _))
            (mul_nonneg (le_of_lt hUfrob) hx_nn)
      _ = Ufrob * ((x ⬝ᵥ x) * Real.exp (-c_x2 * (x ⬝ᵥ x))) := by ring
      _ ≤ Ufrob * ((1 / (c_x2 / 2)) * Real.exp (-(c_x2 / 2) * (x ⬝ᵥ x))) :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hUfrob)
      _ = K_quad * Real.exp (-c_x * (x ⬝ᵥ x)) := by dsimp only [K_quad, c_x]; ring
  set S_exp : ℝ := (2 / (1 - Real.exp (-c_x)) + 1) ^ k
  have hS_exp_pos : 0 < S_exp := by
    have h1 : Real.exp (-c_x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : 0 < 1 - Real.exp (-c_x) := sub_pos.mpr h1
    positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt (C_t * K_quad * S_exp / ((η / 16) * Δ))
  let N : ℕ := max N0 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_err : (C_t / (N : ℝ)) * K_quad * S_exp < (η / 16) * Δ := by
    have hN_gt : C_t * K_quad * S_exp / ((η / 16) * Δ) < (N : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (η / 16) * Δ)] at hN_gt
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hN_real]
    linarith
  let b : (Fin k → ℝ) → ℝ := fun x =>
    (1 / (N : ℝ)) * ∑ m : Fin N, multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ x)
  let q0 : (Fin k → ℝ) → ℝ := fun x =>
    (∑ r : Fin 2, (U *ᵥ x) r ^ 2) * multiGauss d 0 (P⁻¹ *ᵥ x)
  have hb_nonneg : ∀ x : Fin k → ℝ, 0 ≤ b x := fun x => by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)
    have hm : ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast le_of_lt m.isLt)⟩
    exact multiGauss_nonneg (fun j => lt_of_lt_of_le haMin (ha _ hm j).1) _
  have hb_cont : Continuous b := by
    dsimp only [b]
    exact continuous_const.mul (continuous_finsetSum _ fun m _ =>
      (continuous_multiGauss d ((m : ℝ) / (N : ℝ))).comp
        (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional)
  have hq0_cont : Continuous q0 := by
    dsimp only [q0]
    exact (continuous_finsetSum _ fun r _ =>
      ((continuous_apply r).comp (Matrix.toLin' U).continuous_of_finiteDimensional).pow 2).mul
      ((continuous_multiGauss d 0).comp (Matrix.toLin' P⁻¹).continuous_of_finiteDimensional)
  set A0_zero : ℝ := ((Real.sqrt (2 * Real.pi * 1))⁻¹) ^ k
  set K_tail : ℝ :=
    A0_zero * K_quad * (k : ℝ) * (2 / (1 - Real.exp (-c_x)) + 1) ^ (k - 1) *
      (2 / (1 - Real.exp (-c_x)))
  obtain ⟨R₁, hR₁_ge1, hR₁_b, hq0_int_le, hR₁_tail⟩ :=
    exists_R1_for_b_and_q0 hk U P hP_det d aMin aMax c_min c_x2 c_x K_quad
      haMin haMax hc_x2 hc_x ha (min_le_right _ _) rfl hexp_quad_le hη hUP_lt hN_pos
  obtain ⟨L_mg, hL_mg, hmg_lip⟩ :=
    exists_multiGauss_box_lip hk P d hd (R₁ : ℝ) (Nat.cast_nonneg R₁)
  have hb_lip : ∀ x y : Fin k → ℝ,
      (∀ j : Fin k, -(R₁ : ℝ) ≤ x j ∧ x j ≤ (R₁ : ℝ)) →
      (∀ j : Fin k, -(R₁ : ℝ) ≤ y j ∧ y j ≤ (R₁ : ℝ)) →
      |b x - b y| ≤ L_mg * ∑ j : Fin k, |x j - y j| := fun x y hx hy => by
    dsimp only [b]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) <
      1 / (N : ℝ))]
    calc (1 / (N : ℝ)) * |∑ m : Fin N, (multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ x) -
            multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ y))|
        ≤ (1 / (N : ℝ)) * ∑ m : Fin N, |multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ x) -
            multiGauss d ((m : ℝ) / (N : ℝ)) (P⁻¹ *ᵥ y)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _m : Fin N, (L_mg * ∑ j : Fin k, |x j - y j|) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
          have hm : ((m : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast le_of_lt m.isLt)⟩
          exact hmg_lip _ hm x y hx hy
      _ = L_mg * ∑ j : Fin k, |x j - y j| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hN_real]
  obtain ⟨L_q, hL_q, hq_lip⟩ :=
    exists_quad_multiGauss_box_lip hk U P d hd (R₁ : ℝ) (Nat.cast_nonneg R₁)
  set E_b_const : ℝ := L_mg * (k : ℝ) * (2 * (R₁ : ℝ)) ^ k
  set E_q_const : ℝ := L_q * (k : ℝ) * (2 * (R₁ : ℝ)) ^ k
  set E_ν_const : ℝ := C_ν * K_quad * S_exp
  obtain ⟨n0, hn0⟩ := exists_nat_gt
    (max (E_b_const / ((1 / 4) * Δ))
      (max (E_q_const / ((η / 16) * Δ)) (E_ν_const / ((η / 16) * Δ))))
  let n : ℕ := max n0 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_b : L_mg * ((k : ℝ) / (n : ℝ)) * (2 * (R₁ : ℝ)) ^ k < (1 / 4) * Δ := by
    have h1 : E_b_const / ((1 / 4) * Δ) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hn0 (by exact_mod_cast le_max_left n0 1))
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (1 / 4) * Δ)] at h1
    have heq : L_mg * ((k : ℝ) / (n : ℝ)) * (2 * (R₁ : ℝ)) ^ k = E_b_const / (n : ℝ) := by
      dsimp only [E_b_const]; ring
    rw [heq, div_lt_iff₀ hn_real]; linarith
  have hn_q : L_q * ((k : ℝ) / (n : ℝ)) * (2 * (R₁ : ℝ)) ^ k < (η / 16) * Δ := by
    have h1 : E_q_const / ((η / 16) * Δ) < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
        (lt_of_lt_of_le hn0 (by exact_mod_cast le_max_left n0 1))
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (η / 16) * Δ)] at h1
    have heq : L_q * ((k : ℝ) / (n : ℝ)) * (2 * (R₁ : ℝ)) ^ k = E_q_const / (n : ℝ) := by
      dsimp only [E_q_const]; ring
    rw [heq, div_lt_iff₀ hn_real]; linarith
  have hn_ν : (C_ν / (n : ℝ)) * K_quad * S_exp < (η / 16) * Δ := by
    have h1 : E_ν_const / ((η / 16) * Δ) < (n : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _))
        (lt_of_lt_of_le hn0 (by exact_mod_cast le_max_left n0 1))
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (η / 16) * Δ)] at h1
    have heq : (C_ν / (n : ℝ)) * K_quad * S_exp = E_ν_const / (n : ℝ) := by
      dsimp only [E_ν_const]; ring
    rw [heq, div_lt_iff₀ hn_real]; linarith
  set M_ν : ℕ := ν.support.sup (fun γ => Finset.univ.sup (fun j : Fin k => (γ j).natAbs))
  have hMν_ge : ∀ γ ∈ ν.support, ∀ j : Fin k, |γ j| ≤ (M_ν : ℤ) := fun γ hγ j => by
    have h1 : (γ j).natAbs ≤ M_ν :=
      le_trans (Finset.le_sup (f := fun j : Fin k => (γ j).natAbs) (Finset.mem_univ j))
        (Finset.le_sup (f := fun γ => Finset.univ.sup (fun j : Fin k => (γ j).natAbs)) hγ)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h1
  set A0_all : ℝ := ((Real.sqrt (2 * Real.pi * aMin))⁻¹) ^ k
  set ν_l1 : ℝ := ∑ γ ∈ ν.support, |(ν γ : ℝ)|
  set c_bdy : ℝ := c_x2 / 4
  have hc_bdy : 0 < c_bdy := by positivity
  set K_bdy : ℝ :=
    (4 * (n : ℝ)) ^ k * ν_l1 * A0_all * Ufrob * (k : ℝ) * (2 * (n : ℝ)) ^ 2
  set C_bdy_inv : ℝ := K_bdy * (((k + 3).factorial : ℝ) / c_bdy ^ (k + 3))
  obtain ⟨R0, hR0⟩ := exists_nat_gt (C_bdy_inv / ((η / 16) * (n : ℝ) ^ k * Δ))
  let R : ℕ := max (max R0 (R₁ + 1)) (4 * M_ν + 1)
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by
    have : 1 ≤ R := le_trans (by omega) (le_max_right _ _)
    exact_mod_cast this
  have hR_gt_R1 : R₁ ≤ R :=
    le_trans (Nat.le_succ R₁) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hR_ge_4M : 4 * M_ν + 1 ≤ R := le_max_right _ _
  have hR_bdy : K_bdy * (R : ℝ) ^ (k + 2) * Real.exp (-c_bdy * (R : ℝ) ^ 2) <
      (η / 16) * (n : ℝ) ^ k * Δ := by
    have hpow := pow_mul_exp_neg_sq_le_inv (k + 2) hc_bdy hR_ge1
    have hK_nn : 0 ≤ K_bdy := by
      have : 0 ≤ ν_l1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    have h1 := mul_le_mul_of_nonneg_left hpow hK_nn
    have hR_gt : C_bdy_inv / ((η / 16) * (n : ℝ) ^ k * Δ) < (R : ℝ) :=
      lt_of_lt_of_le hR0 (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (η / 16) * (n : ℝ) ^ k * Δ)] at hR_gt
    have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
    have h2 : K_bdy * ((((k + 2 + 1).factorial : ℝ) / c_bdy ^ (k + 2 + 1)) / (R : ℝ)) =
        C_bdy_inv / (R : ℝ) := by dsimp only [C_bdy_inv]; ring
    rw [h2] at h1
    have h3 : C_bdy_inv / (R : ℝ) < (η / 16) * (n : ℝ) ^ k * Δ := by
      rw [div_lt_iff₀ hR_pos]; linarith
    linarith
  set E : Finset (Fin k → ℤ) :=
    Fintype.piFinset (fun _ : Fin k => Finset.Icc (-((R * n : ℕ) : ℤ)) ((R * n : ℕ) : ℤ))
  let w : (Fin k → ℤ) → ℝ := fun v => if v ∈ E then b (fun j =>
    (v j : ℝ) / (n : ℝ)) else 0
  have hw_nn : ∀ v, 0 ≤ w v := fun v => by
    dsimp only [w]; split_ifs
    · exact hb_nonneg _
    · exact le_refl 0
  have hw_out : ∀ v, v ∉ E → w v = 0 := fun v hv => by dsimp only [w]; rw [ite_eq_right hv]
  have hζ_lower : (1 / 2) * (n : ℝ) ^ k * Δ ≤ ∑ v ∈ E, w v := by
    set Box1 : Finset (Fin k → ℤ) :=
      Fintype.piFinset (fun _ : Fin k =>
        Finset.Ico (-((R₁ * n : ℕ) : ℤ)) ((R₁ * n : ℕ) : ℤ))
    have hsub : Box1 ⊆ E := by
      intro v hv
      rw [Fintype.mem_piFinset] at hv ⊢
      intro j
      have hj := Finset.mem_Ico.mp (hv j)
      rw [Finset.mem_Icc]
      have hmul : R₁ * n ≤ R * n := Nat.mul_le_mul_right n hR_gt_R1
      omega
    have hriem := riemann_sum_box_approx R₁ n hn_pos hb_cont hL_mg hb_lip
    have hbox_ge : (1 / 2) * Δ ≤
        (1 / (n : ℝ) ^ k) * ∑ v ∈ Box1, b (fun j => (v j : ℝ) / (n : ℝ)) := by
      have habs := (abs_le.mp hriem).1
      linarith
    have hsum_ge : (1 / 2) * (n : ℝ) ^ k * Δ ≤ ∑ v ∈ Box1, b (fun j =>
      (v j : ℝ) / (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hbox_ge (show (0 : ℝ) ≤
        (n : ℝ) ^ k by positivity)
      have heq : (n : ℝ) ^ k * ((1 / (n : ℝ) ^ k) * ∑ v ∈ Box1, b (fun j =>
        (v j : ℝ) / (n : ℝ))) =
          ∑ v ∈ Box1, b (fun j => (v j : ℝ) / (n : ℝ)) := by
        field_simp [ne_of_gt hn_real]
      linarith
    have hEq_Box1 : ∑ v ∈ Box1, b (fun j => (v j : ℝ) / (n : ℝ)) = ∑ v ∈ Box1, w v :=
      Finset.sum_congr rfl fun v hv => by dsimp only [w]; rw [ite_eq_left (hsub hv)]
    rw [hEq_Box1] at hsum_ge
    exact le_trans hsum_ge (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw_nn v)
  refine ⟨E, w, hw_nn, hw_out, lt_of_lt_of_le (by positivity) hζ_lower, fun S hS => ?_⟩
  set E_μ : Finset (Fin k → ℤ) :=
    Fintype.piFinset (fun _ : Fin k =>
      Finset.Icc (-((R * n + M_ν : ℕ) : ℤ)) ((R * n + M_ν : ℕ) : ℤ))
  let μ : (Fin k → ℤ) → ℝ := fun v => ∑ γ ∈ ν.support, (ν γ : ℝ) * w (v - γ)
  have hμ_supp : ∀ v : Fin k → ℤ, μ v ≠ 0 → v ∈ E_μ := by
    intro v hv
    by_contra hnot
    apply hv
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hnotE : v - γ ∉ E := by
      intro hmem
      apply hnot
      rw [Fintype.mem_piFinset]
      intro j
      have hj := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hmem) j)
      have hγj := hMν_ge γ hγ j
      rw [Finset.mem_Icc]
      have hsub_eq : (v - γ) j = v j - γ j := rfl
      rw [hsub_eq] at hj
      have habs := abs_le.mp hγj
      omega
    rw [hw_out _ hnotE, mul_zero]
  have hS_eq : ∑ v ∈ S, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p *
    (v p : ℝ)) ^ 2) =
      ∑ v ∈ E_μ, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p *
        (v p : ℝ)) ^ 2) := by
    have hzero : ∀ v : Fin k → ℤ, μ v = 0 →
        max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) = 0 := fun v hv =>
          by
      simp [hv]
    let fsum : (Fin k → ℤ) → ℝ := fun v =>
      max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)
    change ∑ v ∈ S, fsum v = ∑ v ∈ E_μ, fsum v
    calc ∑ v ∈ S, fsum v = ∑ v ∈ S ∪ E_μ, fsum v :=
          Finset.sum_subset Finset.subset_union_left
            (fun v _ hv => hzero v (by by_contra hne; exact hv (hS v hne)))
      _ = ∑ v ∈ E_μ, fsum v :=
          (Finset.sum_subset Finset.subset_union_right
            (fun v _ hv => hzero v (by by_contra hne; exact hv (hμ_supp v hne)))).symm
  rw [hS_eq]
  set I_R : Finset (Fin k → ℤ) :=
    E_μ.filter (fun v => ∀ j : Fin k, |v j| ≤ ((R * n - M_ν : ℕ) : ℤ))
  set B_R : Finset (Fin k → ℤ) :=
    E_μ.filter (fun v => ¬∀ j : Fin k, |v j| ≤ ((R * n - M_ν : ℕ) : ℤ))
  have hEμ_split : ∑ v ∈ E_μ, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p *
    (v p : ℝ)) ^ 2) =
      (∑ v ∈ I_R, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)) +
      (∑ v ∈ B_R, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not E_μ _ _).symm
  rw [hEμ_split]
  have hB_bound :
      ∑ v ∈ B_R, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) <
        (η / 16) * (n : ℝ) ^ k * Δ :=
    lt_of_le_of_lt
      (real_weight_bdy_bound U P hP_det d ν aMin aMax c_min c_x2 haMin haMax hc_x2 ha
        (min_le_right _ _) rfl hN_pos hn_pos hMν_ge hR_ge_4M)
      hR_bdy
  -- Bound the interior sum I_R < (6 / 16) * η * n^k * Δ
  have hM_le : M_ν ≤ R * n :=
    le_trans (by omega : M_ν ≤ R) (Nat.le_mul_of_pos_right R hn_pos)
  have haMax_ge1 : (1 : ℝ) ≤ aMax := by
    have := (ha 0 ⟨le_refl 0, zero_le_one⟩ ⟨0, hk⟩).2; simpa using this
  have hI_bound :
      ∑ v ∈ I_R, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) <
        (6 / 16) * η * (n : ℝ) ^ k * Δ :=
    real_weight_int_sum_lt hk U P d hd ν C_t c₀ C_ν c₁ aMax c_min c_x K_quad Δ η L_q S_exp
      hCt_pos hCν_pos hc_x hL_q hK_quad haMax_ge1 (by positivity)
      (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_left _ _) (min_le_right _ _))
      (min_le_right _ _) ht_taylor hconv_taylor hexp_quad_le hN_pos hR₁_ge1 hn_pos hR_gt_R1
      hMν_ge hM_le rfl hN_err hn_ν hq0_int_le hq_lip hn_q hR₁_tail
  have hfinal_lt :
      (∑ v ∈ I_R, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)) +
      (∑ v ∈ B_R, max (-μ v) 0 * (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)) <
        (7 / 16) * η * (n : ℝ) ^ k * Δ := by linarith [hI_bound, hB_bound]
  have h78 : (7 / 16) * η * (n : ℝ) ^ k * Δ ≤ (7 / 8) * η * (∑ v ∈ E, w v) := by
    have := mul_le_mul_of_nonneg_left hζ_lower (show (0 : ℝ) ≤ (7 / 8) * η by positivity)
    linarith
  linarith

private lemma exists_good_lattice_weight {k : ℕ} (hk : 0 < k)
    (U : Matrix (Fin 2) (Fin k) ℝ) (C : Matrix (Fin k) (Fin k) ℚ)
    (hC_symm : C.IsSymm) (hUCU : U * C.map (Rat.cast : ℚ → ℝ) * Uᵀ = 1)
    (ν : (Fin k → ℤ) →₀ ℚ)
    (hν0 : ∑ γ ∈ ν.support, ν γ = 0)
    (hν1 : ∀ p : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) = 0)
    (hν2 : ∀ p q : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) * (γ q : ℚ) = C p q)
    {η : ℝ} (hη : 0 < η) :
    ∃ w : (Fin k → ℤ) →₀ ℚ,
      (∀ v, 0 ≤ w v) ∧
      0 < ∑ v ∈ w.support, w v ∧
      ∀ S : Finset (Fin k → ℤ),
        (∀ v, (∑ γ ∈ ν.support, ν γ * w (v - γ)) ≠ 0 → v ∈ S) →
        ∑ v ∈ S, max (-((∑ γ ∈ ν.support, ν γ * w (v - γ)) : ℝ)) 0 *
            (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) <
          η * (∑ v ∈ w.support, (w v : ℝ)) := by
  obtain ⟨E, wR, hwR_nn, hwR_out, hζR_pos, hgood⟩ :=
    exists_good_real_weight hk U C hC_symm hUCU ν hν0 hν1 hν2 hη
  set S_μ : Finset (Fin k → ℤ) := E.biUnion (fun δ => ν.support.image (fun γ => δ + γ))
  have hSμ_real : ∀ v, (∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ)) ≠ 0 →
    v ∈ S_μ := by
    intro v hv
    by_contra hnot
    apply hv
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hnotE : v - γ ∉ E := fun hmem => hnot (Finset.mem_biUnion.mpr
      ⟨v - γ, hmem, Finset.mem_image.mpr ⟨γ, hγ, sub_add_cancel v γ⟩⟩)
    rw [hwR_out _ hnotE, mul_zero]
  have hstrict := hgood S_μ hSμ_real
  set ζR : ℝ := ∑ v ∈ E, wR v
  set gap : ℝ := η * ζR -
    ∑ v ∈ S_μ, max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ))) 0 *
      (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)
  have hgap_pos : 0 < gap := by dsimp only [gap, ζR]; nlinarith
  set Q_sum : ℝ :=
    ∑ v ∈ S_μ, (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)
  set ν_l1 : ℝ := ∑ γ ∈ ν.support, |(ν γ : ℝ)|
  set denom : ℝ := Q_sum * ν_l1 + η * (E.card : ℝ) + 1
  have hdenom_pos : 0 < denom := by
    have h1 : 0 ≤ Q_sum := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ν_l1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  set ε : ℝ := min (gap / (2 * denom)) (ζR / (2 * ((E.card : ℝ) + 1)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hrat : ∀ v : Fin k → ℤ, ∃ q : ℚ, 0 ≤ q ∧ |(q : ℝ) - wR v| ≤ ε := fun v =>
    by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show wR v < wR v + ε by linarith)
    refine ⟨q, ?_, ?_⟩
    · have : (0 : ℝ) ≤ (q : ℝ) := le_trans (hwR_nn v) (le_of_lt hq1)
      exact_mod_cast this
    · rw [abs_le]; exact ⟨by linarith, by linarith⟩
  choose qFun hq_nn hq_close using hrat
  let w : (Fin k → ℤ) →₀ ℚ := Finsupp.onFinset E (fun v => if v ∈ E then qFun v else 0)
    (fun v hv => by by_contra hnot; simp [hnot] at hv)
  have hw_apply : ∀ v, w v = if v ∈ E then qFun v else 0 := fun v => rfl
  have hw_nn : ∀ v, 0 ≤ w v := fun v => by rw [hw_apply]; split_ifs; exacts [hq_nn v, le_refl 0]
  have hw_close : ∀ v, |(w v : ℝ) - wR v| ≤ ε := fun v => by
    rw [hw_apply]; split_ifs with h
    · exact hq_close v
    · rw [hwR_out v h]; simp [le_of_lt hε_pos]
  have hw_supp_sub : w.support ⊆ E := fun v hv => by
    rw [Finsupp.mem_support_iff, hw_apply] at hv
    by_contra hnot; simp [hnot] at hv
  have hζQ_eq : ∑ v ∈ w.support, (w v : ℝ) = ∑ v ∈ E, (w v : ℝ) :=
    Finset.sum_subset hw_supp_sub fun v _ hv => by
      rw [Finsupp.notMem_support_iff.mp hv, Rat.cast_zero]
  have hζ_diff : |∑ v ∈ E, (w v : ℝ) - ζR| ≤ (E.card : ℝ) * ε := by
    dsimp only [ζR]
    rw [← Finset.sum_sub_distrib]
    calc |∑ v ∈ E, ((w v : ℝ) - wR v)|
        ≤ ∑ v ∈ E, |(w v : ℝ) - wR v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ E, ε := Finset.sum_le_sum fun v _ => hw_close v
      _ = (E.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
  have hζQ_pos_R : 0 < ∑ v ∈ w.support, (w v : ℝ) := by
    rw [hζQ_eq]
    have h1 := (abs_le.mp hζ_diff).1
    have h2 : (E.card : ℝ) * ε ≤ ζR / 2 := by
      have hε2 : ε ≤ ζR / (2 * ((E.card : ℝ) + 1)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hε2 (Nat.cast_nonneg E.card)
      have hle : (E.card : ℝ) * (ζR / (2 * ((E.card : ℝ) + 1))) ≤ ζR / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      linarith
    linarith
  have hζQ_pos : 0 < ∑ v ∈ w.support, w v := by
    have : (0 : ℝ) < ((∑ v ∈ w.support, w v : ℚ) : ℝ) := by
      simpa [Rat.cast_sum] using hζQ_pos_R
    exact_mod_cast this
  refine ⟨w, hw_nn, hζQ_pos, fun S hS => ?_⟩
  have hSμ_rat : ∀ v, (∑ γ ∈ ν.support, ν γ * w (v - γ)) ≠ 0 → v ∈ S_μ := by
    intro v hv
    by_contra hnot
    apply hv
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hnotE : v - γ ∉ E := fun hmem => hnot (Finset.mem_biUnion.mpr
      ⟨v - γ, hmem, Finset.mem_image.mpr ⟨γ, hγ, sub_add_cancel v γ⟩⟩)
    rw [hw_apply, ite_eq_right hnotE, mul_zero]
  have hS_eq : ∑ v ∈ S, max (-((∑ γ ∈ ν.support, ν γ * w (v - γ)) : ℝ)) 0 *
      (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) =
      ∑ v ∈ S_μ, max (-((∑ γ ∈ ν.support, ν γ * w (v - γ)) : ℝ)) 0 *
      (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) := by
    have hzero : ∀ v, (∑ γ ∈ ν.support, ν γ * w (v - γ)) = 0 →
        max (-((∑ γ ∈ ν.support, ν γ * w (v - γ)) : ℝ)) 0 *
          (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) = 0 := fun v hv => by
      have hvR : ∑ γ ∈ ν.support, (ν γ : ℝ) * (w (v - γ) : ℝ) = 0 := by
        have := congr_arg (Rat.cast : ℚ → ℝ) hv
        simpa [Rat.cast_sum, Rat.cast_mul] using this
      simp [hvR]
    let fsum : (Fin k → ℤ) → ℝ := fun v =>
      max (-((∑ γ ∈ ν.support, ν γ * w (v - γ)) : ℝ)) 0 *
        (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)
    change ∑ v ∈ S, fsum v = ∑ v ∈ S_μ, fsum v
    calc ∑ v ∈ S, fsum v = ∑ v ∈ S ∪ S_μ, fsum v :=
          Finset.sum_subset Finset.subset_union_left
            (fun v _ hv => hzero v (by by_contra hne; exact hv (hS v hne)))
      _ = ∑ v ∈ S_μ, fsum v :=
          (Finset.sum_subset Finset.subset_union_right
            (fun v _ hv => hzero v (by by_contra hne; exact hv (hSμ_rat v hne)))).symm
  rw [hS_eq, hζQ_eq]
  have hmax_diff : ∀ v ∈ S_μ,
      max (-((∑ γ ∈ ν.support, ν γ * w (v - γ)) : ℝ)) 0 -
        max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ))) 0 ≤ ν_l1 * ε := fun v _ =>
          by
    have hμ_diff : |(∑ γ ∈ ν.support, (ν γ : ℝ) * (w (v - γ) : ℝ)) -
        (∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ))| ≤ ν_l1 * ε := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ γ ∈ ν.support, ((ν γ : ℝ) * (w (v - γ) : ℝ) - (ν γ : ℝ) * wR (v -
        γ))|
          ≤ ∑ γ ∈ ν.support, |(ν γ : ℝ) * ((w (v - γ) : ℝ) - wR (v - γ))| := by
            simp_rw [← mul_sub]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ γ ∈ ν.support, |(ν γ : ℝ)| * ε := Finset.sum_le_sum fun γ _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_close _) (abs_nonneg _)
        _ = ν_l1 * ε := by rw [← Finset.sum_mul]
    have h1 := (abs_le.mp hμ_diff).1
    have h2 : -(∑ γ ∈ ν.support, (ν γ : ℝ) * (w (v - γ) : ℝ)) ≤
        -(∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ)) + ν_l1 * ε := by linarith
    have h3 : 0 ≤ ν_l1 * ε := mul_nonneg (Finset.sum_nonneg fun _ _ =>
      abs_nonneg _) (le_of_lt hε_pos)
    have h4 : max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * (w (v - γ) : ℝ))) 0 ≤
        max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ))) 0 + ν_l1 * ε := by
      rw [max_le_iff]
      exact ⟨by linarith [le_max_left (-(∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ))) 0],
        by linarith [le_max_right (-(∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ))) 0]⟩
    linarith
  have hsum_diff :
      (∑ v ∈ S_μ, max (-((∑ γ ∈ ν.support, ν γ * w (v - γ)) : ℝ)) 0 *
        (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)) -
      (∑ v ∈ S_μ, max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ))) 0 *
        (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2)) ≤ Q_sum * ν_l1 * ε := by
    rw [← Finset.sum_sub_distrib]
    calc _ = ∑ v ∈ S_μ, (max (-((∑ γ ∈ ν.support, ν γ * w (v - γ)) : ℝ)) 0 -
              max (-(∑ γ ∈ ν.support, (ν γ : ℝ) * wR (v - γ))) 0) *
              (∑ r : Fin 2, (∑ p : Fin k, U r p * (v p : ℝ)) ^ 2) :=
          Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ S_μ, (ν_l1 * ε) * (∑ r : Fin 2, (∑ p : Fin k, U r p *
          (v p : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hmax_diff v hv)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = Q_sum * ν_l1 * ε := by rw [← Finset.mul_sum]; dsimp only [Q_sum]; ring
  have hε_bound : (Q_sum * ν_l1 + η * (E.card : ℝ)) * ε < gap := by
    have hε1 : ε ≤ gap / (2 * denom) := min_le_left _ _
    have hlt : Q_sum * ν_l1 + η * (E.card : ℝ) < denom := by dsimp only [denom]; linarith
    have h1 := mul_lt_mul_of_pos_right hlt hε_pos
    have h2 : denom * ε ≤ gap / 2 := by
      have := mul_le_mul_of_nonneg_left hε1 (le_of_lt hdenom_pos)
      have heq : denom * (gap / (2 * denom)) = gap / 2 := by field_simp [ne_of_gt hdenom_pos]
      linarith
    linarith
  have hζ_lb := (abs_le.mp hζ_diff).1
  have hηζ := mul_le_mul_of_nonneg_left hζ_lb (le_of_lt hη)
  dsimp only [gap] at hε_bound
  linarith

/-! ### Stage 5: Two-scale permutation-equivalent configurations -/

private lemma list_perm_exists_equiv {α : Type*} :
    ∀ {l₁ l₂ : List α} (h : l₁.Perm l₂),
      ∃ σ : Equiv.Perm (Fin l₁.length),
        ∀ m : Fin l₁.length, l₂[m.1]'(h.length_eq ▸ m.2) = l₁[(σ m).1] := by
  intro l₁ l₂ h
  induction h with
  | nil => exact ⟨Equiv.refl _, fun m => Fin.elim0 m⟩
  | @cons x l₁ l₂ h ih =>
    obtain ⟨σ, hσ⟩ := ih
    let toFun : Fin (l₁.length + 1) → Fin (l₁.length + 1) :=
      Fin.cases 0 (fun j => (σ j).succ)
    let invFun : Fin (l₁.length + 1) → Fin (l₁.length + 1) :=
      Fin.cases 0 (fun j => (σ.symm j).succ)
    refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [toFun, invFun]
    · intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [toFun, invFun]
    · intro m; refine Fin.cases ?_ (fun j => ?_) m
      · rfl
      · simpa [toFun] using hσ j
  | swap x y l =>
    let p0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let p1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
    refine ⟨Equiv.swap p0 p1, fun m => ?_⟩
    by_cases h0 : m = p0
    · subst h0; simp [p0, p1]
    · by_cases h1 : m = p1
      · subst h1; simp [p0, p1]
      · simp only [Equiv.swap_apply_of_ne_of_ne h0 h1]
        rcases m with ⟨k, hk⟩
        have hk0 : k ≠ 0 := fun h => h0 (Fin.ext h)
        have hk1 : k ≠ 1 := fun h => h1 (Fin.ext h)
        match k, hk with
        | 0, _ => omega
        | 1, _ => omega
        | _ + 2, _ => rfl
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁
    obtain ⟨σ₂, hσ₂⟩ := ih₂
    have hlen : l₁.length = l₂.length := h₁₂.length_eq
    let e : Fin l₁.length ≃ Fin l₂.length := finCongr hlen
    refine ⟨(e.trans σ₂).trans (e.symm.trans σ₁), fun m => ?_⟩
    have h2 := hσ₂ (e m)
    have h1 := hσ₁ (e.symm (σ₂ (e m)))
    simpa [e] using h2.trans h1

private lemma cholesky_two_by_two (D : Matrix (Fin 2) (Fin 2) ℝ)
    (hD_symm : D 0 1 = D 1 0) (hD00 : 0 < D 0 0)
    (hdet : 0 ≤ D 0 0 * D 1 1 - D 0 1 ^ 2) :
    ∃ r₁ r₂ : Fin 2 → ℝ, ∀ p q : Fin 2, r₁ p * r₁ q + r₂ p * r₂ q = D p q := by
  let s := Real.sqrt (D 0 0)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD00
  have hs_sq : s * s = D 0 0 := Real.mul_self_sqrt (le_of_lt hD00)
  let r₁ : Fin 2 → ℝ := ![s, D 0 1 / s]
  let r₂ : Fin 2 → ℝ := ![0, Real.sqrt ((D 0 0 * D 1 1 - D 0 1 ^ 2) / D 0 0)]
  refine ⟨r₁, r₂, fun p q => ?_⟩
  fin_cases p <;> fin_cases q
  · simp [r₁, r₂, hs_sq]
  · simp [r₁, r₂, mul_div_cancel₀ _ (ne_of_gt hs_pos)]
  · simp [r₁, r₂, div_mul_cancel₀ _ (ne_of_gt hs_pos), hD_symm]
  · simp only [r₁, r₂, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.mul_self_sqrt (div_nonneg hdet (le_of_lt hD00))]
    have h1 : D 0 1 / s * (D 0 1 / s) = D 0 1 ^ 2 / D 0 0 := by
      rw [div_mul_div_comm, hs_sq, sq]
    rw [h1, ← add_div]
    field_simp [ne_of_gt hD00]
    ring

private lemma conv_algebraic_identities {k : ℕ}
    (ν w : (Fin k → ℤ) →₀ ℚ) (C : Matrix (Fin k) (Fin k) ℚ) (e : Fin 5 → Fin k →
      ℝ)
    (hν0 : ∑ γ ∈ ν.support, ν γ = 0)
    (hν1 : ∀ p : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) = 0)
    (hν2 : ∀ p q : Fin k, ∑ γ ∈ ν.support, ν γ * (γ p : ℚ) * (γ q : ℚ) = C p q)
    (hν_fib : ∀ (i : Fin 5) (t : ℝ),
      ∑ γ ∈ ν.support.filter (fun γ => ∑ p : Fin k, (γ p : ℝ) * e i p = t), ν γ = 0) :
    let S_μ : Finset (Fin k → ℤ) :=
      w.support.biUnion (fun δ => ν.support.image (fun γ => δ + γ))
    let μ : (Fin k → ℤ) → ℚ := fun v => ∑ γ ∈ ν.support, ν γ * w (v - γ)
    let ζ : ℚ := ∑ δ ∈ w.support, w δ
    (∀ v, μ v ≠ 0 → v ∈ S_μ) ∧
    (∑ v ∈ S_μ, μ v = 0) ∧
    (∀ p q : Fin k, ∑ v ∈ S_μ, μ v * (v p : ℚ) * (v q : ℚ) = ζ * C p q) ∧
    (∀ (i : Fin 5) (t : ℝ),
      ∑ v ∈ S_μ.filter (fun v => ∑ p : Fin k, (v p : ℝ) * e i p = t), μ v = 0) := by
  intro S_μ μ ζ
  have hconv : ∀ f : (Fin k → ℤ) → ℚ,
      ∑ v ∈ S_μ, μ v * f v =
        ∑ δ ∈ w.support, w δ * ∑ γ ∈ ν.support, ν γ * f (δ + γ) := by
    intro f
    calc ∑ v ∈ S_μ, (∑ γ ∈ ν.support, ν γ * w (v - γ)) * f v
        = ∑ v ∈ S_μ, ∑ γ ∈ ν.support, ν γ * w (v - γ) * f v := by
          simp_rw [Finset.sum_mul]
      _ = ∑ γ ∈ ν.support, ∑ v ∈ S_μ, ν γ * w (v - γ) * f v := Finset.sum_comm
      _ = ∑ γ ∈ ν.support, ∑ v ∈ w.support.image (fun δ =>
          δ + γ), ν γ * w (v - γ) * f v := by
          refine Finset.sum_congr rfl fun γ hγ => (Finset.sum_subset ?_ ?_).symm
          · intro v hv
            rcases Finset.mem_image.mp hv with ⟨δ, hδ, rfl⟩
            exact Finset.mem_biUnion.mpr ⟨δ, hδ, Finset.mem_image.mpr ⟨γ, hγ, rfl⟩⟩
          · intro v _ hv
            have hnot : v - γ ∉ w.support := fun hmem =>
              hv (Finset.mem_image.mpr ⟨v - γ, hmem, sub_add_cancel v γ⟩)
            rw [Finsupp.notMem_support_iff.mp hnot, mul_zero, zero_mul]
      _ = ∑ γ ∈ ν.support, ∑ δ ∈ w.support, ν γ * w δ * f (δ + γ) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
          exact Finset.sum_congr rfl fun δ _ => by rw [add_sub_cancel_right]
      _ = ∑ δ ∈ w.support, ∑ γ ∈ ν.support, w δ * (ν γ * f (δ + γ)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => by ring
      _ = ∑ δ ∈ w.support, w δ * ∑ γ ∈ ν.support, ν γ * f (δ + γ) := by
          simp_rw [← Finset.mul_sum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    by_contra hnot
    apply hv
    refine Finset.sum_eq_zero fun γ hγ => ?_
    have hnotw : v - γ ∉ w.support := fun hmem =>
      hnot (Finset.mem_biUnion.mpr
        ⟨v - γ, hmem, Finset.mem_image.mpr ⟨γ, hγ, sub_add_cancel v γ⟩⟩)
    rw [Finsupp.notMem_support_iff.mp hnotw, mul_zero]
  · have h1 := hconv (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, hν0]
    simp
  · intro p q
    have h1 := hconv (fun v => (v p : ℚ) * (v q : ℚ))
    have hmul : ∑ v ∈ S_μ, μ v * (v p : ℚ) * (v q : ℚ) =
        ∑ v ∈ S_μ, μ v * ((v p : ℚ) * (v q : ℚ)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul, h1]
    have hinner : ∀ δ : Fin k → ℤ,
        ∑ γ ∈ ν.support, ν γ * (((δ + γ) p : ℤ) : ℚ) * (((δ + γ) q : ℤ) : ℚ) =
          C p q := by
      intro δ
      have hexp : ∀ γ : Fin k → ℤ,
          ν γ * (((δ + γ) p : ℤ) : ℚ) * (((δ + γ) q : ℤ) : ℚ) =
            (δ p : ℚ) * (δ q : ℚ) * ν γ + (δ p : ℚ) * (ν γ * (γ q : ℚ)) +
            (δ q : ℚ) * (ν γ * (γ p : ℚ)) + ν γ * (γ p : ℚ) * (γ q : ℚ) := fun γ =>
              by
        simp only [Pi.add_apply, Int.cast_add]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hν0, hν1 q, hν1 p, hν2 p q]
      ring
    have h2 : ∑ δ ∈ w.support, w δ * ∑ γ ∈ ν.support,
        ν γ * (((δ + γ) p : ℤ) : ℚ) * (((δ + γ) q : ℤ) : ℚ) = ζ * C p q := by
      simp_rw [hinner, ← Finset.sum_mul]; rfl
    simpa only [mul_assoc] using h2
  · intro i t
    let φ : (Fin k → ℤ) → ℝ := fun v => ∑ p : Fin k, (v p : ℝ) * e i p
    let f : (Fin k → ℤ) → ℚ := fun v => if φ v = t then 1 else 0
    have h1 := hconv f
    have hlhs : ∑ v ∈ S_μ.filter (fun v => φ v = t), μ v = ∑ v ∈ S_μ, μ v * f v := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ => by dsimp only [f]; split_ifs <;> simp
    rw [hlhs, h1]
    refine Finset.sum_eq_zero fun δ _ => ?_
    have hadd : ∀ γ : Fin k → ℤ, φ (δ + γ) = φ δ + φ γ := fun γ => by
      dsimp only [φ]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by simp only [Pi.add_apply, Int.cast_add]; ring
    have hinner : ∑ γ ∈ ν.support, ν γ * f (δ + γ) =
        ∑ γ ∈ ν.support.filter (fun γ => φ γ = t - φ δ), ν γ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ => ?_
      dsimp only [f]
      rw [hadd γ]
      have hiff : φ δ + φ γ = t ↔ φ γ = t - φ δ := by constructor <;> intro h <;> linarith
      by_cases hγ : φ γ = t - φ δ
      · simp [hγ]
      · simp [hγ, show φ δ + φ γ ≠ t from fun h => hγ (hiff.mp h)]
    rw [hinner, hν_fib i (t - φ δ), mul_zero]

private lemma flatMap_replicate_sum_real {α : Type*} (S : Finset α) (cnt : α → ℕ)
    (g : α → ℝ) :
    let L := S.toList.flatMap (fun v => List.replicate (cnt v) v)
    (L.length = ∑ v ∈ S, cnt v) ∧
    (∑ m : Fin L.length, g L[m.1]) = ∑ v ∈ S, (cnt v : ℝ) * g v := by
  intro L
  constructor
  · dsimp only [L]
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  · have h1 : ∑ m : Fin L.length, g L[m.1] = (L.map g).sum := by
      rw [← List.sum_ofFn (f := fun m : Fin L.length => g L[m.1])]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    have hsum_fm : ∀ l : List α,
        ((l.flatMap (fun v => List.replicate (cnt v) v)).map g).sum =
          (l.map (fun v => (cnt v : ℝ) * g v)).sum := fun l => by
      induction l with
      | nil => simp
      | cons a s ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, nsmul_eq_mul, List.map_cons, List.sum_cons, ih]
    rw [h1]
    dsimp only [L]
    rw [hsum_fm, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma flatMap_replicate_count_map {α β : Type*} [DecidableEq β]
    (S : Finset α) (cnt : α → ℕ) (φ : α → β) (t : β) :
    ((S.toList.flatMap (fun v => List.replicate (cnt v) v)).map φ).count t =
      ∑ v ∈ S.filter (fun v => φ v = t), cnt v := by
  have hcnt : ∀ l : List α,
      ((l.flatMap (fun v => List.replicate (cnt v) v)).map φ).count t =
        (l.map (fun v => if φ v = t then cnt v else 0)).sum := fun l => by
    induction l with
    | nil => simp
    | cons a s ih =>
      simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_replicate,
        List.count_replicate, List.map_cons, List.sum_cons, ih, beq_iff_eq]
  rw [hcnt, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  change ∑ v ∈ S, (if φ v = t then cnt v else 0) = _
  rw [Finset.sum_filter]

theorem exists_two_scale_perm_configs
    (a : Fin 5 → EuclideanSpace ℝ (Fin 2)) (r : ℝ) (_hr : 0 < r)
    (ha_circ : ∀ i : Fin 5, dist (a i) 0 = r) (ha_inj : Function.Injective a)
    (η : ℝ) (hη : 0 < η) :
    ∃ (ℓ : ℕ) (_ : 0 < ℓ) (f g : Fin 5 → (Fin ℓ → ℝ)),
      (∀ i : Fin 5, ∃ σ : Equiv.Perm (Fin ℓ), ∀ m : Fin ℓ, g i m = f i (σ m)) ∧
      (∀ i j : Fin 5, ∑ m : Fin ℓ, (f i m - f j m) ^ 2 = (dist (a i) (a j)) ^ 2) ∧
      (∀ i j : Fin 5, ∑ m : Fin ℓ, (g i m - g j m) ^ 2 =
        (η / (1 + η)) * (dist (a i) (a j)) ^ 2) := by
  classical
  -- Step 1: Rational tensor certificate (Stage 2)
  obtain ⟨k, hk, w_cert, C, hC_symm, hUCU, htensor⟩ :=
    exists_rational_tensor_cert a ha_inj ha_circ
  let U : Matrix (Fin 2) (Fin k) ℝ := Matrix.of fun r idx => w_cert idx r.succ
  let e : Fin 5 → Fin k → ℝ := fun i idx => ∑ α : Fin 3, pVec (a i) α * w_cert idx α
  -- Step 2: Finite lattice identity (Stage 3)
  obtain ⟨ν, hν0, hν1, hν2, hν_fib⟩ := exists_lattice_identity e C hC_symm htensor
  -- Step 3: Good rational lattice weight (Stage 4)
  have hUCU' : U * C.map (Rat.cast : ℚ → ℝ) * Uᵀ = 1 := hUCU
  obtain ⟨w, _hw_nn, hζ_pos, hneg_lt⟩ :=
    exists_good_lattice_weight hk U C hC_symm hUCU' ν hν0 hν1 hν2 hη
  -- Step 4: Convolution identities on finite support S_μ
  let S_μ : Finset (Fin k → ℤ) :=
    w.support.biUnion (fun δ => ν.support.image (fun γ => δ + γ))
  let μ : (Fin k → ℤ) → ℚ := fun v => ∑ γ ∈ ν.support, ν γ * w (v - γ)
  let ζ : ℚ := ∑ δ ∈ w.support, w δ
  obtain ⟨hμ_supp, hμ_sum0, hμ_mom2, hμ_fib0⟩ :=
    conv_algebraic_identities ν w C e hν0 hν1 hν2 hν_fib
  let φ : Fin 5 → (Fin k → ℤ) → ℝ := fun i v => ∑ p : Fin k, (v p : ℝ) * e i p
  -- Step 5: Clear denominators
  let M : ℕ := ∏ v ∈ S_μ, (μ v).den
  have hM_pos : 0 < M := Finset.prod_pos fun v _ => (μ v).pos
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hζ_real : (0 : ℝ) < (ζ : ℝ) := by exact_mod_cast hζ_pos
  let c : (Fin k → ℤ) → ℤ := fun v => ((M / (μ v).den : ℕ) : ℤ) * (μ v).num
  have hc_eq : ∀ v ∈ S_μ, (c v : ℚ) = (M : ℚ) * μ v := fun v hv => by
    have hdvd : (μ v).den ∣ M := Finset.dvd_prod_of_mem (fun u => (μ u).den) hv
    have hmul : (M / (μ v).den) * (μ v).den = M := Nat.div_mul_cancel hdvd
    have hnum : ((μ v).num : ℚ) = μ v * ((μ v).den : ℚ) := (Rat.mul_den_eq_num (μ v)).symm
    have hmulQ : ((M / (μ v).den : ℕ) : ℚ) * ((μ v).den : ℚ) = (M : ℚ) := by
      exact_mod_cast hmul
    dsimp only [c]
    push_cast
    calc ((M / (μ v).den : ℕ) : ℚ) * ((μ v).num : ℚ)
        = ((M / (μ v).den : ℕ) : ℚ) * (μ v * ((μ v).den : ℚ)) := by rw [hnum]
      _ = (((M / (μ v).den : ℕ) : ℚ) * ((μ v).den : ℚ)) * μ v := by ring
      _ = (M : ℚ) * μ v := by rw [hmulQ]
  let c_pos : (Fin k → ℤ) → ℕ := fun v => (c v).toNat
  let c_neg : (Fin k → ℤ) → ℕ := fun v => (-c v).toNat
  have hc_split : ∀ v, (c_pos v : ℤ) - (c_neg v : ℤ) = c v := fun v => by
    dsimp only [c_pos, c_neg]; omega
  have hc_neg_real : ∀ v ∈ S_μ, (c_neg v : ℝ) = (M : ℝ) * max (-(μ v : ℝ)) 0 :=
    fun v hv => by
    have hcR : (c v : ℝ) = (M : ℝ) * (μ v : ℝ) := by
      have := congr_arg (Rat.cast : ℚ → ℝ) (hc_eq v hv)
      simpa using this
    dsimp only [c_neg]
    by_cases hle : 0 ≤ -c v
    · have h1 : ((-c v).toNat : ℤ) = -c v := Int.toNat_of_nonneg hle
      have h1R : (((-c v).toNat : ℕ) : ℝ) = -(c v : ℝ) := by exact_mod_cast h1
      have hμ_le : (μ v : ℝ) ≤ 0 := by
        have : (c v : ℝ) ≤ 0 := by exact_mod_cast (by omega : c v ≤ 0)
        nlinarith
      rw [h1R, hcR, max_eq_left (by linarith)]; ring
    · have h1 : (-c v).toNat = 0 := Int.toNat_of_nonpos (by omega)
      have hμ_ge : 0 ≤ (μ v : ℝ) := by
        have : (0 : ℝ) ≤ (c v : ℝ) := by exact_mod_cast (by omega : 0 ≤ c v)
        nlinarith
      rw [h1, Nat.cast_zero, max_eq_right (by linarith), mul_zero]
  -- Step 6: Build L_pos and L_neg and prove coordinatewise permutations
  let L_pos := S_μ.toList.flatMap (fun v => List.replicate (c_pos v) v)
  let L_neg := S_μ.toList.flatMap (fun v => List.replicate (c_neg v) v)
  have hlen_pos : L_pos.length = ∑ v ∈ S_μ, c_pos v :=
    (flatMap_replicate_sum_real S_μ c_pos (fun _ => 0)).1
  have hlen_neg : L_neg.length = ∑ v ∈ S_μ, c_neg v :=
    (flatMap_replicate_sum_real S_μ c_neg (fun _ => 0)).1
  have hlen_eq : L_pos.length = L_neg.length := by
    rw [hlen_pos, hlen_neg]
    have hdiff : ((∑ v ∈ S_μ, c_pos v : ℕ) : ℚ) - ((∑ v ∈ S_μ, c_neg v : ℕ) : ℚ) =
      0 := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hstep : ∀ v ∈ S_μ, ((c_pos v : ℚ) - (c_neg v : ℚ)) = (M : ℚ) * μ v :=
        fun v hv => by
        rw [← hc_eq v hv, ← hc_split v]; push_cast; ring
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, hμ_sum0, mul_zero]
    have hEqQ : ((∑ v ∈ S_μ, c_pos v : ℕ) : ℚ) =
      ((∑ v ∈ S_μ, c_neg v : ℕ) : ℚ) := by linarith
    exact_mod_cast hEqQ
  have hperm_map : ∀ i : Fin 5, (L_pos.map (φ i)).Perm (L_neg.map (φ i)) := fun i => by
    rw [List.perm_iff_count]
    intro t
    rw [flatMap_replicate_count_map, flatMap_replicate_count_map]
    let Ft := S_μ.filter (fun v => φ i v = t)
    have hdiff : ((∑ v ∈ Ft, c_pos v : ℕ) : ℚ) - ((∑ v ∈ Ft, c_neg v : ℕ) : ℚ) =
      0 := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hstep : ∀ v ∈ Ft, ((c_pos v : ℚ) - (c_neg v : ℚ)) = (M : ℚ) * μ v :=
        fun v hv => by
        have hvS : v ∈ S_μ := (Finset.mem_filter.mp hv).1
        rw [← hc_eq v hvS, ← hc_split v]; push_cast; ring
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, hμ_fib0 i t, mul_zero]
    have hEqQ : ((∑ v ∈ Ft, c_pos v : ℕ) : ℚ) = ((∑ v ∈ Ft, c_neg v : ℕ) : ℚ) := by
      linarith
    exact_mod_cast hEqQ
  -- Step 7: 2x2 Gram matrices B⁺, B⁻ and Cholesky for D = η I₂ - B⁻
  let uv : (Fin k → ℤ) → Fin 2 → ℝ := fun v r => ∑ p : Fin k, U r p * (v p : ℝ)
  let Bpos : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s =>
    (1 / ((M : ℝ) * (ζ : ℝ))) * ∑ v ∈ S_μ, (c_pos v : ℝ) * uv v r * uv v s
  let Bneg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s =>
    (1 / ((M : ℝ) * (ζ : ℝ))) * ∑ v ∈ S_μ, (c_neg v : ℝ) * uv v r * uv v s
  have hBdiff : ∀ r s : Fin 2, Bpos r s - Bneg r s = (1 : Matrix (Fin 2) (Fin 2) ℝ) r s := by
    intro r s
    dsimp only [Bpos, Bneg, Matrix.of_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ v ∈ S_μ, (c_pos v : ℝ) * uv v r * uv v s - (c_neg v : ℝ) * uv v r *
      uv v s =
        (M : ℝ) * (μ v : ℝ) * uv v r * uv v s := fun v hv => by
      have hcR : (c v : ℝ) = (M : ℝ) * (μ v : ℝ) := by
        have := congr_arg (Rat.cast : ℚ → ℝ) (hc_eq v hv); simpa using this
      have hsp : (c_pos v : ℝ) - (c_neg v : ℝ) = (c v : ℝ) := by
        have := congr_arg (Int.cast : ℤ → ℝ) (hc_split v); simpa using this
      calc (c_pos v : ℝ) * uv v r * uv v s - (c_neg v : ℝ) * uv v r * uv v s
          = ((c_pos v : ℝ) - (c_neg v : ℝ)) * uv v r * uv v s := by ring
        _ = (M : ℝ) * (μ v : ℝ) * uv v r * uv v s := by rw [hsp, hcR]
    rw [Finset.sum_congr rfl hterm]
    have hexp : ∑ v ∈ S_μ, (M : ℝ) * (μ v : ℝ) * uv v r * uv v s =
        (M : ℝ) * (ζ : ℝ) * (U * C.map (Rat.cast : ℚ → ℝ) * Uᵀ) r s := by
      have h1 : ∀ v : Fin k → ℤ, (M : ℝ) * (μ v : ℝ) * uv v r * uv v s =
          ∑ p : Fin k, ∑ q : Fin k, (M : ℝ) * U r p * U s q *
            ((μ v : ℝ) * (v p : ℝ) * (v q : ℝ)) := fun v => by
        dsimp only [uv]
        calc (M : ℝ) * (μ v : ℝ) * (∑ p : Fin k, U r p * (v p : ℝ)) *
              (∑ q : Fin k, U s q * (v q : ℝ))
            = (∑ p : Fin k, (M : ℝ) * (μ v : ℝ) * (U r p * (v p : ℝ))) *
                (∑ q : Fin k, U s q * (v q : ℝ)) := by congr 1; exact Finset.mul_sum _ _ _
          _ = ∑ p : Fin k, ((M : ℝ) * (μ v : ℝ) * (U r p * (v p : ℝ))) *
                (∑ q : Fin k, U s q * (v q : ℝ)) := Finset.sum_mul _ _ _
          _ = ∑ p : Fin k, ∑ q : Fin k, (M : ℝ) * U r p * U s q *
                ((μ v : ℝ) * (v p : ℝ) * (v q : ℝ)) :=
              Finset.sum_congr rfl fun p _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans ∑ p : Fin k, ∑ q : Fin k, (M : ℝ) * U r p * U s q *
          ∑ v ∈ S_μ, (μ v : ℝ) * (v p : ℝ) * (v q : ℝ)
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      · have hmomR : ∀ p q : Fin k,
            ∑ v ∈ S_μ, (μ v : ℝ) * (v p : ℝ) * (v q : ℝ) = (ζ : ℝ) * (C p q : ℝ) :=
              fun p q => by
          have hq : ∑ v ∈ S_μ, μ v * (v p : ℚ) * (v q : ℚ) = ζ * C p q := hμ_mom2 p q
          have := congr_arg (Rat.cast : ℚ → ℝ) hq
          simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this
        simp_rw [hmomR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
        rw [Finset.mul_sum]
        symm
        calc ∑ q : Fin k, (M : ℝ) * (ζ : ℝ) *
              ((∑ p : Fin k, U r p * (C p q : ℝ)) * U s q)
            = ∑ q : Fin k, ∑ p : Fin k, (M : ℝ) * U r p * U s q * ((ζ : ℝ) *
              (C p q : ℝ)) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ p : Fin k, ∑ q : Fin k, (M : ℝ) * U r p * U s q * ((ζ : ℝ) *
              (C p q : ℝ)) :=
              Finset.sum_comm
    rw [hexp, hUCU']
    field_simp [ne_of_gt hM_real, ne_of_gt hζ_real]
  have hBneg_tr : Bneg 0 0 + Bneg 1 1 < η := by
    dsimp only [Bneg, Matrix.of_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hsum_eq : ∑ v ∈ S_μ,
        ((c_neg v : ℝ) * uv v 0 * uv v 0 + (c_neg v : ℝ) * uv v 1 * uv v 1) =
        (M : ℝ) * ∑ v ∈ S_μ, max (-(μ v : ℝ)) 0 * (∑ r : Fin 2, (uv v r) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hc_neg_real v hv, Fin.sum_univ_two]; ring
    rw [hsum_eq]
    have hlt := hneg_lt S_μ hμ_supp
    have hμR : ∀ v, ∑ γ ∈ ν.support, (ν γ : ℝ) * (w (v - γ) : ℝ) = (μ v : ℝ) :=
      fun v => by
      dsimp only [μ]; simp [Rat.cast_sum, Rat.cast_mul]
    have hζ_cast : ∑ v ∈ w.support, (w v : ℝ) = (ζ : ℝ) := by
      dsimp only [ζ]; simp [Rat.cast_sum]
    simp_rw [hμR] at hlt
    rw [hζ_cast] at hlt
    have hlt' : (1 / ((M : ℝ) * (ζ : ℝ))) *
        ((M : ℝ) * ∑ v ∈ S_μ, max (-(μ v : ℝ)) 0 * (∑ r : Fin 2, (uv v r) ^ 2)) <
        (1 / ((M : ℝ) * (ζ : ℝ))) * ((M : ℝ) * (η * (ζ : ℝ))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hM_real) (by positivity)
    have hrhs : (1 / ((M : ℝ) * (ζ : ℝ))) * ((M : ℝ) * (η * (ζ : ℝ))) = η := by
      field_simp [ne_of_gt hM_real, ne_of_gt hζ_real]
    linarith
  have hBneg_det : 0 ≤ Bneg 0 0 * Bneg 1 1 - Bneg 0 1 ^ 2 := by
    dsimp only [Bneg, Matrix.of_apply]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_μ
      (fun v => Real.sqrt (c_neg v : ℝ) * uv v 0)
      (fun v => Real.sqrt (c_neg v : ℝ) * uv v 1)
    have hsq0 : ∀ v ∈ S_μ, (Real.sqrt (c_neg v : ℝ) * uv v 0) ^ 2 =
        (c_neg v : ℝ) * uv v 0 * uv v 0 := fun v _ => by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hsq1 : ∀ v ∈ S_μ, (Real.sqrt (c_neg v : ℝ) * uv v 1) ^ 2 =
        (c_neg v : ℝ) * uv v 1 * uv v 1 := fun v _ => by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hmul01 : ∀ v ∈ S_μ,
        Real.sqrt (c_neg v : ℝ) * uv v 0 * (Real.sqrt (c_neg v : ℝ) * uv v 1) =
          (c_neg v : ℝ) * uv v 0 * uv v 1 := fun v _ => by
      calc _ = (Real.sqrt (c_neg v : ℝ) * Real.sqrt (c_neg v : ℝ)) * uv v 0 * uv v 1 := by ring
        _ = (c_neg v : ℝ) * uv v 0 * uv v 1 := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hmul01, Finset.sum_congr rfl hsq0, Finset.sum_congr rfl hsq1] at hcs
    have hfac : (1 / ((M : ℝ) * (ζ : ℝ)) * ∑ v ∈ S_μ, (c_neg v : ℝ) * uv v 0 * uv v 0) *
          (1 / ((M : ℝ) * (ζ : ℝ)) * ∑ v ∈ S_μ, (c_neg v : ℝ) * uv v 1 * uv v 1) -
        (1 / ((M : ℝ) * (ζ : ℝ)) * ∑ v ∈ S_μ, (c_neg v : ℝ) * uv v 0 * uv v 1) ^ 2 =
        (1 / ((M : ℝ) * (ζ : ℝ))) ^ 2 *
          ((∑ v ∈ S_μ, (c_neg v : ℝ) * uv v 0 * uv v 0) *
            (∑ v ∈ S_μ, (c_neg v : ℝ) * uv v 1 * uv v 1) -
            (∑ v ∈ S_μ, (c_neg v : ℝ) * uv v 0 * uv v 1) ^ 2) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hBneg11_nn : 0 ≤ Bneg 1 1 := by
    dsimp only [Bneg, Matrix.of_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => ?_)
    have : (c_neg v : ℝ) * uv v 1 * uv v 1 = (c_neg v : ℝ) * (uv v 1) ^ 2 := by ring
    rw [this]; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let D : Matrix (Fin 2) (Fin 2) ℝ := η • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Bneg
  have hD_symm : D 0 1 = D 1 0 := by
    dsimp only [D, Bneg, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply]
    simp only [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    congr 2
    exact Finset.sum_congr rfl fun v _ => by ring
  have hD00 : 0 < D 0 0 := by
    dsimp only [D, Matrix.sub_apply, Matrix.smul_apply]
    simp only [Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith
  have hD_det : 0 ≤ D 0 0 * D 1 1 - D 0 1 ^ 2 := by
    have hD00_eq : D 0 0 = η - Bneg 0 0 := by simp [D]
    have hD11_eq : D 1 1 = η - Bneg 1 1 := by simp [D]
    have hD01_eq : D 0 1 = -Bneg 0 1 := by simp [D]
    rw [hD00_eq, hD11_eq, hD01_eq]
    nlinarith
  obtain ⟨r₁, r₂, hr_chol⟩ := cholesky_two_by_two D hD_symm hD00 hD_det
  -- Step 8: Assemble f, g : Fin 5 → (Fin (ℓ₁ + 2) → ℝ)
  let ℓ₁ := L_pos.length
  let ℓ := ℓ₁ + 2
  have h1η : (0 : ℝ) < 1 + η := by linarith
  let s_main := Real.sqrt ((M : ℝ) * (ζ : ℝ) * (1 + η))
  let s_tail := Real.sqrt (1 + η)
  have hs_main_sq : s_main ^ 2 = (M : ℝ) * (ζ : ℝ) * (1 + η) :=
    Real.sq_sqrt (by positivity)
  have hs_tail_sq : s_tail ^ 2 = 1 + η := Real.sq_sqrt (le_of_lt h1η)
  let f : Fin 5 → (Fin ℓ → ℝ) := fun i m =>
    if h : m.1 < ℓ₁ then φ i L_pos[m.1] / s_main
    else if m.1 = ℓ₁ then (a i 0 * r₁ 0 + a i 1 * r₁ 1) / s_tail
    else (a i 0 * r₂ 0 + a i 1 * r₂ 1) / s_tail
  let g : Fin 5 → (Fin ℓ → ℝ) := fun i m =>
    if h : m.1 < ℓ₁ then φ i (L_neg[m.1]'(by omega)) / s_main
    else if m.1 = ℓ₁ then (a i 0 * r₁ 0 + a i 1 * r₁ 1) / s_tail
    else (a i 0 * r₂ 0 + a i 1 * r₂ 1) / s_tail
  refine ⟨ℓ, by omega, f, g, ?_, ?_, ?_⟩
  · -- Coordinatewise permutation equivalence
    intro i
    obtain ⟨σ₁, hσ₁⟩ := list_perm_exists_equiv (hperm_map i)
    have hlen_map : (L_pos.map (φ i)).length = ℓ₁ := by simp [ℓ₁]
    let e₁ : Fin ℓ₁ ≃ Fin (L_pos.map (φ i)).length := finCongr hlen_map.symm
    let τ : Equiv.Perm (Fin ℓ₁) := (e₁.trans σ₁).trans e₁.symm
    have hτ : ∀ m : Fin ℓ₁, φ i (L_neg[m.1]'(by omega)) = φ i L_pos[(τ m).1] := fun m =>
      by
      have h := hσ₁ (e₁ m)
      simpa [τ, e₁] using h
    let toF : Fin ℓ → Fin ℓ := fun m =>
      if h : m.1 < ℓ₁ then ⟨(τ ⟨m.1, h⟩).1, by omega⟩ else m
    let invF : Fin ℓ → Fin ℓ := fun m =>
      if h : m.1 < ℓ₁ then ⟨(τ.symm ⟨m.1, h⟩).1, by omega⟩ else m
    refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
    · intro m; ext; dsimp only [toF, invF]
      by_cases h1 : m.1 < ℓ₁
      · simp [h1, (τ ⟨m.1, h1⟩).isLt]
      · simp [h1]
    · intro m; ext; dsimp only [toF, invF]
      by_cases h1 : m.1 < ℓ₁
      · simp [h1, (τ.symm ⟨m.1, h1⟩).isLt]
      · simp [h1]
    · intro m; dsimp only [f, g, toF, Equiv.coe_fn_mk]
      by_cases h1 : m.1 < ℓ₁
      · simp only [h1, ↓reduceDIte, (τ ⟨m.1, h1⟩).isLt]
        rw [hτ ⟨m.1, h1⟩]
      · simp [h1]
  · -- Squared distances for f
    intro i j
    have hφ_sub : ∀ v : Fin k → ℤ,
        φ i v - φ j v = (a i 0 - a j 0) * uv v 0 + (a i 1 - a j 1) * uv v 1 := fun v => by
      dsimp only [φ, e, uv, U, Matrix.of_apply]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ p : Fin k,
          (v p : ℝ) * (∑ α : Fin 3, pVec (a i) α * w_cert p α) -
          (v p : ℝ) * (∑ α : Fin 3, pVec (a j) α * w_cert p α) =
          (a i 0 - a j 0) * (w_cert p 1 * (v p : ℝ)) +
          (a i 1 - a j 1) * (w_cert p 2 * (v p : ℝ)) := fun p => by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [pVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hsplit : ∑ m : Fin ℓ, (f i m - f j m) ^ 2 =
        (∑ m : Fin ℓ₁, ((φ i L_pos[m.1] - φ j L_pos[m.1]) / s_main) ^ 2) +
        (((a i 0 - a j 0) * r₁ 0 + (a i 1 - a j 1) * r₁ 1) / s_tail) ^ 2 +
        (((a i 0 - a j 0) * r₂ 0 + (a i 1 - a j 1) * r₂ 1) / s_tail) ^ 2 := by
      dsimp only [ℓ]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_
          dsimp only [f]
          simp only [Fin.val_castSucc, m.isLt, ↓reduceDIte]
          ring
        · dsimp only [f]
          simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
          ring
      · dsimp only [f]
        have hlt : ¬(ℓ₁ + 1 < ℓ₁) := by omega
        have hne : ¬(ℓ₁ + 1 = ℓ₁) := by omega
        simp only [Fin.val_last, hlt, hne, ↓reduceDIte, ↓reduceIte]
        ring
    rw [hsplit]
    let dx := a i 0 - a j 0
    let dy := a i 1 - a j 1
    have hmain : ∑ m : Fin ℓ₁, ((φ i L_pos[m.1] - φ j L_pos[m.1]) / s_main) ^ 2 =
        (1 / (1 + η)) * (dx ^ 2 * Bpos 0 0 + 2 * dx * dy * Bpos 0 1 + dy ^ 2 * Bpos 1 1) := by
      have h1 := (flatMap_replicate_sum_real S_μ c_pos
        (fun v => ((φ i v - φ j v) / s_main) ^ 2)).2
      change ∑ m : Fin L_pos.length, ((φ i L_pos[m.1] - φ j L_pos[m.1]) / s_main) ^ 2 = _
      rw [h1]
      have hterm : ∀ v : Fin k → ℤ,
          (c_pos v : ℝ) * ((φ i v - φ j v) / s_main) ^ 2 =
            (1 / ((M : ℝ) * (ζ : ℝ) * (1 + η))) *
              (dx ^ 2 * ((c_pos v : ℝ) * uv v 0 * uv v 0) +
               2 * dx * dy * ((c_pos v : ℝ) * uv v 0 * uv v 1) +
               dy ^ 2 * ((c_pos v : ℝ) * uv v 1 * uv v 1)) := fun v => by
        rw [div_pow, hs_main_sq, hφ_sub v]; dsimp only [dx, dy]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [Bpos, Matrix.of_apply]
      field_simp [ne_of_gt hM_real, ne_of_gt hζ_real, ne_of_gt h1η]
    have htail : ((dx * r₁ 0 + dy * r₁ 1) / s_tail) ^ 2 +
        ((dx * r₂ 0 + dy * r₂ 1) / s_tail) ^ 2 =
        (1 / (1 + η)) * (dx ^ 2 * D 0 0 + 2 * dx * dy * D 0 1 + dy ^ 2 * D 1 1) := by
      rw [div_pow, div_pow, hs_tail_sq]
      have h00 := hr_chol 0 0
      have h01 := hr_chol 0 1
      have h11 := hr_chol 1 1
      field_simp [ne_of_gt h1η]
      rw [← h00, ← h01, ← h11]
      ring
    have hsum00 : Bpos 0 0 + D 0 0 = 1 + η := by
      have := hBdiff 0 0; simp only [D, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] at this ⊢; linarith
    have hsum01 : Bpos 0 1 + D 0 1 = 0 := by
      have := hBdiff 0 1; simp only [D, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul, mul_zero] at this ⊢
      linarith
    have hsum11 : Bpos 1 1 + D 1 1 = 1 + η := by
      have := hBdiff 1 1; simp only [D, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] at this ⊢; linarith
    have hdist : (dist (a i) (a j)) ^ 2 = dx ^ 2 + dy ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.dist_eq, dx, dy]
    rw [hmain, add_assoc, htail, hdist]
    have hcomb : (1 / (1 + η)) * (dx ^ 2 * Bpos 0 0 + 2 * dx * dy * Bpos 0 1 + dy ^ 2 * Bpos 1 1) +
        (1 / (1 + η)) * (dx ^ 2 * D 0 0 + 2 * dx * dy * D 0 1 + dy ^ 2 * D 1 1) =
        (1 / (1 + η)) * (dx ^ 2 * (Bpos 0 0 + D 0 0) + 2 * dx * dy * (Bpos 0 1 + D 0 1) +
          dy ^ 2 * (Bpos 1 1 + D 1 1)) := by ring
    rw [hcomb, hsum00, hsum01, hsum11]
    field_simp [ne_of_gt h1η]
    ring
  · -- Squared distances for g
    intro i j
    have hφ_sub : ∀ v : Fin k → ℤ,
        φ i v - φ j v = (a i 0 - a j 0) * uv v 0 + (a i 1 - a j 1) * uv v 1 := fun v => by
      dsimp only [φ, e, uv, U, Matrix.of_apply]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ p : Fin k,
          (v p : ℝ) * (∑ α : Fin 3, pVec (a i) α * w_cert p α) -
          (v p : ℝ) * (∑ α : Fin 3, pVec (a j) α * w_cert p α) =
          (a i 0 - a j 0) * (w_cert p 1 * (v p : ℝ)) +
          (a i 1 - a j 1) * (w_cert p 2 * (v p : ℝ)) := fun p => by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [pVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hsplit : ∑ m : Fin ℓ, (g i m - g j m) ^ 2 =
        (∑ m : Fin L_neg.length, ((φ i L_neg[m.1] - φ j L_neg[m.1]) / s_main) ^ 2) +
        (((a i 0 - a j 0) * r₁ 0 + (a i 1 - a j 1) * r₁ 1) / s_tail) ^ 2 +
        (((a i 0 - a j 0) * r₂ 0 + (a i 1 - a j 1) * r₂ 1) / s_tail) ^ 2 := by
      dsimp only [ℓ]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      congr 1
      · congr 1
        · refine (Finset.sum_equiv (finCongr hlen_eq) (by simp) fun m _ => ?_)
          dsimp only [g]
          simp only [Fin.val_castSucc, m.isLt, ↓reduceDIte, finCongr_apply, Fin.val_cast]
          ring
        · dsimp only [g]
          simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
          ring
      · dsimp only [g]
        have hlt : ¬(ℓ₁ + 1 < ℓ₁) := by omega
        have hne : ¬(ℓ₁ + 1 = ℓ₁) := by omega
        simp only [Fin.val_last, hlt, hne, ↓reduceDIte, ↓reduceIte]
        ring
    rw [hsplit]
    let dx := a i 0 - a j 0
    let dy := a i 1 - a j 1
    have hmain : ∑ m : Fin L_neg.length, ((φ i L_neg[m.1] - φ j L_neg[m.1]) / s_main) ^ 2 =
        (1 / (1 + η)) * (dx ^ 2 * Bneg 0 0 + 2 * dx * dy * Bneg 0 1 + dy ^ 2 * Bneg 1 1) := by
      have h1 := (flatMap_replicate_sum_real S_μ c_neg
        (fun v => ((φ i v - φ j v) / s_main) ^ 2)).2
      rw [h1]
      have hterm : ∀ v : Fin k → ℤ,
          (c_neg v : ℝ) * ((φ i v - φ j v) / s_main) ^ 2 =
            (1 / ((M : ℝ) * (ζ : ℝ) * (1 + η))) *
              (dx ^ 2 * ((c_neg v : ℝ) * uv v 0 * uv v 0) +
               2 * dx * dy * ((c_neg v : ℝ) * uv v 0 * uv v 1) +
               dy ^ 2 * ((c_neg v : ℝ) * uv v 1 * uv v 1)) := fun v => by
        rw [div_pow, hs_main_sq, hφ_sub v]; dsimp only [dx, dy]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [Bneg, Matrix.of_apply]
      field_simp [ne_of_gt hM_real, ne_of_gt hζ_real, ne_of_gt h1η]
    have htail : ((dx * r₁ 0 + dy * r₁ 1) / s_tail) ^ 2 +
        ((dx * r₂ 0 + dy * r₂ 1) / s_tail) ^ 2 =
        (1 / (1 + η)) * (dx ^ 2 * D 0 0 + 2 * dx * dy * D 0 1 + dy ^ 2 * D 1 1) := by
      rw [div_pow, div_pow, hs_tail_sq]
      have h00 := hr_chol 0 0
      have h01 := hr_chol 0 1
      have h11 := hr_chol 1 1
      field_simp [ne_of_gt h1η]
      rw [← h00, ← h01, ← h11]
      ring
    have hsum00 : Bneg 0 0 + D 0 0 = η := by simp [D]
    have hsum01 : Bneg 0 1 + D 0 1 = 0 := by simp [D]
    have hsum11 : Bneg 1 1 + D 1 1 = η := by simp [D]
    have hdist : (dist (a i) (a j)) ^ 2 = dx ^ 2 + dy ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.dist_eq, dx, dy]
    rw [hmain, add_assoc, htail, hdist]
    have hcomb : (1 / (1 + η)) * (dx ^ 2 * Bneg 0 0 + 2 * dx * dy * Bneg 0 1 + dy ^ 2 * Bneg 1 1) +
        (1 / (1 + η)) * (dx ^ 2 * D 0 0 + 2 * dx * dy * D 0 1 + dy ^ 2 * D 1 1) =
        (1 / (1 + η)) * (dx ^ 2 * (Bneg 0 0 + D 0 0) + 2 * dx * dy * (Bneg 0 1 + D 0 1) +
          dy ^ 2 * (Bneg 1 1 + D 1 1)) := by ring
    rw [hcomb, hsum00, hsum01, hsum11]
    field_simp [ne_of_gt h1η]
    ring

end EuclideanRamseyCircle
