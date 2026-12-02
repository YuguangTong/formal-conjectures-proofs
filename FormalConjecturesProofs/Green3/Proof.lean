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

public import FormalConjecturesProofs.Green3.Lemmas

/-!
# Proof of `key_lemma` for Ben Green's Open Problem 3

This file proves `key_lemma` (Section 4.2–4.10 of Franchi–Gowers–Yip, arXiv:2607.06073):
for any sum-free finite union of closed intervals `A ⊆ [1, ∞)` with `1 ∈ A` and `u ≥ 1`,
`F(u - 1) + F(u) + F(u + 1) ≤ u`, where `F(t) = volume.real (A ∩ [0, t])`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Pointwise

namespace FormalConjecturesProofs.Green3

/-! ### Distribution function and elementary measure helpers -/

/-- Distribution function `F_A(x) = |A ∩ [0, x]|`. -/
noncomputable def distFn (A : Set ℝ) (x : ℝ) : ℝ :=
  volume.real (A ∩ Icc 0 x)

theorem distFn_nonneg (A : Set ℝ) (x : ℝ) : 0 ≤ distFn A x :=
  measureReal_nonneg

theorem distFn_mono {A : Set ℝ} {p q : ℝ} (hpq : p ≤ q) :
    distFn A p ≤ distFn A q := by
  refine measureReal_mono (inter_subset_inter_right A (Icc_subset_Icc_right hpq)) ?_
  exact (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne

theorem distFn_sub_eq {A : Set ℝ} (hA : MeasurableSet A) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    distFn A q - distFn A p = volume.real (A ∩ Icc p q) := by
  have h := volume_real_inter_Icc_add hA hp hpq
  simp only [distFn]
  linarith

theorem distFn_sub_le {A : Set ℝ} (hA : MeasurableSet A) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    distFn A q - distFn A p ≤ q - p := by
  rw [distFn_sub_eq hA hp hpq]
  have h1 := measureReal_mono (inter_subset_right (s := A) (t := Icc p q))
    (isCompact_Icc.measure_lt_top (μ := volume)).ne
  rwa [Real.volume_real_Icc_of_le hpq] at h1

theorem distFn_eq_zero_of_le_one {A : Set ℝ} (hA1 : A ⊆ Ici 1) {p : ℝ} (hp : p ≤ 1) :
    distFn A p = 0 := by
  have hsub : A ∩ Icc 0 p ⊆ ({1} : Set ℝ) := by
    intro z ⟨hzA, _, hzp⟩
    exact mem_singleton_iff.mpr (le_antisymm (hzp.trans hp) (hA1 hzA))
  have h1 : volume.real (A ∩ Icc 0 p) ≤ volume.real ({1} : Set ℝ) :=
    measureReal_mono hsub (by simp)
  have h2 : volume.real ({1} : Set ℝ) = 0 := by simp [Measure.real]
  have h0 : 0 ≤ distFn A p := distFn_nonneg A p
  simp only [distFn] at h0 ⊢
  linarith

theorem distFn_eq_of_disjoint_Ioo {A : Set ℝ} (hA : MeasurableSet A) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hd : Disjoint A (Ioo p q)) :
    distFn A q = distFn A p := by
  rw [← sub_eq_zero, distFn_sub_eq hA hp hpq]
  have hsub : A ∩ Icc p q ⊆ ({p, q} : Set ℝ) := by
    intro z ⟨hzA, hzp, hzq⟩
    by_cases h1 : z = p
    · exact Or.inl h1
    · by_cases h2 : z = q
      · exact Or.inr h2
      · exfalso
        exact Set.disjoint_left.mp hd hzA
          ⟨lt_of_le_of_ne hzp (Ne.symm h1), lt_of_le_of_ne hzq h2⟩
  have h0_vol : volume ({p, q} : Set ℝ) = 0 := by
    rw [show ({p, q} : Set ℝ) = {p} ∪ {q} from rfl]
    have hle' := measure_union_le (μ := volume) ({p} : Set ℝ) ({q} : Set ℝ)
    simp only [Real.volume_singleton, add_zero, nonpos_iff_eq_zero] at hle'
    exact hle'
  have hle : volume.real (A ∩ Icc p q) ≤ volume.real ({p, q} : Set ℝ) :=
    measureReal_mono hsub (by rw [h0_vol]; exact ENNReal.zero_ne_top)
  have h0 : volume.real ({p, q} : Set ℝ) = 0 := by
    rw [Measure.real, h0_vol, ENNReal.toReal_zero]
  linarith [measureReal_nonneg (μ := volume) (s := A ∩ Icc p q)]

theorem distFn_sub_le_one_of_len_le_two {A : Set ℝ} (hA : MeasurableSet A)
    (hSF : SumFree A) (h1A : (1 : ℝ) ∈ A) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hlen : q - p ≤ 2) :
    distFn A q - distFn A p ≤ 1 := by
  rw [distFn_sub_eq hA hp hpq]
  exact volume_real_inter_Icc_le_one_of_len_le_two hA (hSF.disjoint_sub_const h1A) hlen

theorem distFn_add_disjoint_le {A S : Set ℝ} (hA : MeasurableSet A) (_hS : MeasurableSet S)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hSsub : S ⊆ Icc p q) (hdisj : Disjoint S A) :
    volume.real S + (distFn A q - distFn A p) ≤ q - p := by
  rw [distFn_sub_eq hA hp hpq]
  have hdisj' : Disjoint S (A ∩ Icc p q) := hdisj.mono_right inter_subset_left
  have hfinS : volume S ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hSsub) isCompact_Icc.measure_lt_top).ne
  have hfinA : volume (A ∩ Icc p q) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have hle : volume.real S + volume.real (A ∩ Icc p q) ≤ volume.real (Icc p q) := by
    rw [← measureReal_union hdisj' (hA.inter measurableSet_Icc) hfinS hfinA]
    exact measureReal_mono (union_subset hSsub inter_subset_right) isCompact_Icc.measure_lt_top.ne
  rwa [Real.volume_real_Icc_of_le hpq] at hle

theorem distFn_add_disjoint_le_of_compact {A S : Set ℝ} (hA : MeasurableSet A)
    (hS : IsCompact S) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hSsub : S ⊆ Icc p q)
    (hdisj : Disjoint S A) :
    volume.real S + (distFn A q - distFn A p) ≤ q - p :=
  distFn_add_disjoint_le hA hS.measurableSet hp hpq hSsub hdisj

theorem distFn_translate_le {A : Set ℝ} (hA : MeasurableSet A) (hSF : SumFree A)
    {c p q : ℝ} (hc : c ∈ A) (hp : 0 ≤ p) (hpq : p ≤ q) (hpc : 0 ≤ p + c) :
    (distFn A q - distFn A p) + (distFn A (q + c) - distFn A (p + c)) ≤ q - p := by
  set S := (· + c) '' (A ∩ Icc p q)
  have hSmeas : MeasurableSet S :=
    (measurableEmbedding_addRight c).measurableSet_image.mpr (hA.inter measurableSet_Icc)
  have hSsub : S ⊆ Icc (p + c) (q + c) := by
    rintro _ ⟨z, ⟨_, hz1, hz2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  have hSdisj : Disjoint S A := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzA, _⟩, rfl⟩ hzcA
    exact hSF z hzA c hc hzcA
  have hSvol : volume.real S = distFn A q - distFn A p := by
    simp only [S]
    rw [distFn_sub_eq hA hp hpq, Measure.real, Measure.real,
      image_add_right, measure_preimage_add_right]
  have h := distFn_add_disjoint_le hA hSmeas hpc (by linarith) hSsub hSdisj
  linarith

theorem distFn_reflect_le {A : Set ℝ} (hA : MeasurableSet A) (hSF : SumFree A)
    {c p q : ℝ} (hc : c ∈ A) (hp : 0 ≤ p) (hpq : p ≤ q) (hqc : q ≤ c) :
    (distFn A q - distFn A p) + (distFn A (c - p) - distFn A (c - q)) ≤ q - p := by
  set S := (fun z => c - z) '' (A ∩ Icc p q)
  have hSeq : S = (· + c) '' (Neg.neg '' (A ∩ Icc p q)) := by
    ext w
    simp only [S, mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨-z, ⟨z, hz, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by ring⟩
  have hSmeas : MeasurableSet S := by
    rw [hSeq]
    exact (measurableEmbedding_addRight c).measurableSet_image.mpr
      ((MeasurableEquiv.neg ℝ).measurableEmbedding.measurableSet_image.mpr
        (hA.inter measurableSet_Icc))
  have hSsub : S ⊆ Icc (c - q) (c - p) := by
    rintro _ ⟨z, ⟨_, hz1, hz2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  have hSdisj : Disjoint S A := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzA, _⟩, rfl⟩ hczA
    exact hSF z hzA (c - z) hczA (by ring_nf; exact hc)
  have hSvol : volume.real S = distFn A q - distFn A p := by
    rw [distFn_sub_eq hA hp hpq, hSeq, Measure.real, Measure.real,
      image_add_right, measure_preimage_add_right]
    have hneg : Neg.neg '' (A ∩ Icc p q) = Neg.neg ⁻¹' (A ∩ Icc p q) := by
      ext w; simp
    rw [hneg, Measure.measure_preimage_neg]
  have h := distFn_add_disjoint_le hA hSmeas (by linarith) (by linarith) hSsub hSdisj
  linarith

theorem distFn_sub_translate_le {A : Set ℝ} (hA : MeasurableSet A) (hSF : SumFree A)
    {c p q : ℝ} (hc : c ∈ A) (hp : 0 ≤ p) (hpq : p ≤ q) (hpc : 0 ≤ p - c) :
    (distFn A q - distFn A p) + (distFn A (q - c) - distFn A (p - c)) ≤ q - p := by
  have h := distFn_translate_le hA hSF hc hpc (by linarith : p - c ≤ q - c) (by linarith)
  have heq1 : p - c + c = p := by ring
  have heq2 : q - c + c = q := by ring
  rw [heq1, heq2] at h
  linarith

theorem add_self_balanced_Icc {A : Set ℝ} (hA : IsFinIntervals A) {a b : ℝ}
    (hbal : IsBalanced A a b) :
    Icc (2 * a) (2 * b) ⊆ A + A := by
  intro z hz
  set B := (· + z) '' (-A)
  have hBfin : IsFinIntervals B := hA.neg.add_const z
  have hbalB : IsBalanced B (z - b) (z - a) := by
    have h1 := hbal.neg.add_const z
    have heq1 : -b + z = z - b := by ring
    have heq2 : -a + z = z - a := by ring
    rwa [heq1, heq2] at h1
  have hov : (Icc a b ∩ Icc (z - b) (z - a)).Nonempty :=
    ⟨z / 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩,
      ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩
  have heq : disc A a b = disc B (z - b) (z - a) := by
    have h1 := disc_add_const (-A) (-b) (-a) z
    rw [disc_neg] at h1
    have heq1 : -b + z = z - b := by ring
    have heq2 : -a + z = z - a := by ring
    rw [heq1, heq2] at h1
    exact h1.symm
  rcases intersect_balanced hA hBfin hbal hbalB hov heq with ⟨w, ⟨hwA, _⟩, ⟨hwB, _⟩⟩
  rcases hwB with ⟨v, hvneg, rfl⟩
  have hvA : -v ∈ A := hvneg
  exact ⟨v + z, hwA, -v, hvA, by ring⟩

theorem mMinus_le_distFn {A : Set ℝ} (hA : IsFinIntervals A) (hA1 : A ⊆ Ici 1)
    {z : ℝ} (_hz : 0 ≤ z) :
    mMinus A z ≤ distFn A z := by
  rcases exists_mMinus_of_compact hA.isCompact z with ⟨r, hrz, hr_eq⟩
  rw [← hr_eq]
  have hsub : A ∩ Icc r z ⊆ A ∩ Icc 0 z := by
    intro w ⟨hwA, _, hwz⟩
    exact ⟨hwA, le_trans zero_le_one (hA1 hwA), hwz⟩
  have hfin : volume (A ∩ Icc 0 z) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have h1 : volume.real (A ∩ Icc r z) ≤ distFn A z := measureReal_mono hsub hfin
  have h2 : volume.real (A ∩ Icc r z) ≤ z - r := by
    have h := measureReal_mono (inter_subset_right (s := A) (t := Icc r z))
      (isCompact_Icc.measure_lt_top (μ := volume)).ne
    rwa [Real.volume_real_Icc_of_le hrz] at h
  simp only [disc]
  linarith

theorem diff_self_distFn_bound {A : Set ℝ} (hA : IsFinIntervals A) (hSF : SumFree A)
    (M p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hqM : q ≤ M) :
    2 * (distFn A q - distFn A p) + distFn A (q - p) ≤
      (q - p) + maxDisc (A ∩ Icc 0 M) := by
  set B := A ∩ Icc p q
  have hBfin : IsFinIntervals B := hA.inter_Icc p q
  have hBsub : B ⊆ Icc p (p + (q - p)) := by
    intro w hw; exact ⟨hw.2.1, by linarith [hw.2.2]⟩
  have hdiff := diff_self_lower_bound hBfin (by linarith : 0 ≤ q - p) hBsub
  have hdle : maxDisc B ≤ maxDisc (A ∩ Icc 0 M) :=
    maxDisc_mono (hA.inter_Icc 0 M).measure_ne_top
      (inter_subset_inter_right A (Icc_subset_Icc hp hqM))
  have hvolB : volume.real B = distFn A q - distFn A p :=
    (distFn_sub_eq hA.measurableSet hp hpq).symm
  set S := (B - B) ∩ Icc 0 (q - p)
  have hSmeas : MeasurableSet S := by
    have hcomp : IsCompact (B - B) := by
      have heq : B - B = (fun xy : ℝ × ℝ => xy.1 - xy.2) '' (B ×ˢ B) := by
        ext z; simp [Set.mem_sub]
      rw [heq]
      exact (hBfin.isCompact.prod hBfin.isCompact).image (continuous_fst.sub continuous_snd)
    exact hcomp.measurableSet.inter measurableSet_Icc
  have hSdisj : Disjoint S A := by
    have hsub : B - B ⊆ A - A := sub_subset_sub inter_subset_left inter_subset_left
    exact hSF.disjoint_sub.mono (inter_subset_left.trans hsub) le_rfl
  have hsum := distFn_add_disjoint_le hA.measurableSet hSmeas (le_refl 0) (by linarith)
    inter_subset_right hSdisj
  have h0 : distFn A 0 = 0 := by
    simp only [distFn, Icc_self]
    have hsub : A ∩ {0} ⊆ ({0} : Set ℝ) := inter_subset_right
    have h1 := measureReal_mono hsub (by rw [Real.volume_singleton]; exact ENNReal.zero_ne_top)
    have h2 : volume.real ({0} : Set ℝ) = 0 := by
      rw [Measure.real, Real.volume_singleton, ENNReal.toReal_zero]
    linarith [measureReal_nonneg (μ := volume) (s := A ∩ {0})]
  linarith

theorem brunn_minkowski_sub {S T : Set ℝ} (hS : IsCompact S) (hT : IsCompact T)
    (hSne : S.Nonempty) (hTne : T.Nonempty) :
    volume.real S + volume.real T ≤ volume.real (S - T) := by
  have h := brunn_minkowski_1d hS hT.neg hSne (Set.Nonempty.neg hTne)
  have hvol : volume.real (-T) = volume.real T := by
    have hpre : -T = Neg.neg ⁻¹' T := rfl
    rw [Measure.real, Measure.real, hpre, Measure.measure_preimage_neg]
  rw [hvol, ← sub_eq_add_neg] at h
  exact h

/-! ### Section 4.2: Setup and the first gap -/

/-- Helper: `∫ u in Ioc p q, ((· + c) '' A).indicator 1 u = F(q - c) - F(p - c)`. -/
private theorem setIntegral_indicator_add_const {A : Set ℝ} (hA : MeasurableSet A)
    {p q c : ℝ} (hpq : p ≤ q) (hpc : 0 ≤ p - c) :
    ∫ u in Ioc p q, (((· + c) '' A).indicator (1 : ℝ → ℝ) u) =
      distFn A (q - c) - distFn A (p - c) := by
  have hmeas : MeasurableSet ((· + c) '' A) :=
    (measurableEmbedding_addRight c).measurableSet_image.mpr hA
  rw [integral_indicator_one hmeas, Measure.real, Measure.restrict_apply hmeas]
  have hpre : ((· + c) '' A) ∩ Ioc p q = (· + c) '' (A ∩ Ioc (p - c) (q - c)) := by
    ext w
    simp only [mem_inter_iff, mem_image, mem_Ioc]
    constructor
    · rintro ⟨⟨a, haA, rfl⟩, h1, h2⟩
      exact ⟨a, ⟨haA, by linarith, by linarith⟩, rfl⟩
    · rintro ⟨a, ⟨haA, h1, h2⟩, rfl⟩
      exact ⟨⟨a, haA, rfl⟩, by linarith, by linarith⟩
  rw [hpre, image_add_right, measure_preimage_add_right]
  have hvol : volume.real (A ∩ Ioc (p - c) (q - c)) = volume.real (A ∩ Icc (p - c) (q - c)) :=
    volume_real_inter_Ioc_eq_Icc A (p - c) (q - c)
  rw [← Measure.real, hvol, ← distFn_sub_eq hA hpc (by linarith)]

/-- Lemma 4.4 (`positive-triple-reduction`): if `F(z-1) + F(z) + F(z+1) > z` for some `z ≥ 1`,
then there exist `x ≥ 1` and `ε > 0` such that the strict inequality holds on `[x - ε, x + ε]`
and `[x - 1 - ε, x - 1 + ε] ∪ [x + 1 - ε, x + 1 + ε] ⊆ A`. -/
theorem positive_triple_reduction {A : Set ℝ} (hA : IsFinIntervals A) (hSF : SumFree A)
    (hA1 : A ⊆ Ici 1) (h1A : (1 : ℝ) ∈ A) {z : ℝ} (hz1 : 1 ≤ z)
    (hzH : z < distFn A (z - 1) + distFn A z + distFn A (z + 1)) :
    ∃ x ε : ℝ, 1 ≤ x ∧ 0 < ε ∧
      (∀ w ∈ Icc (x - ε) (x + ε), w < distFn A (w - 1) + distFn A w + distFn A (w + 1)) ∧
      Icc (x - 1 - ε) (x - 1 + ε) ⊆ A ∧ Icc (x + 1 - ε) (x + 1 + ε) ⊆ A := by
  let H : ℝ → ℝ := fun w => distFn A (w - 1) + distFn A w + distFn A (w + 1) - w
  have hH_cont : Continuous H := by
    have hF_cont : Continuous (distFn A) := by
      rw [Metric.continuous_iff]
      intro u ε hε
      refine ⟨ε, hε, fun v huv => ?_⟩
      rw [Real.dist_eq] at huv ⊢
      have h1 : ∀ p q : ℝ, p ≤ q → |distFn A q - distFn A p| ≤ q - p := by
        intro p q hpq
        rw [abs_of_nonneg (sub_nonneg.mpr (distFn_mono hpq))]
        by_cases hq0 : q ≤ 0
        · have hp0 : p ≤ 0 := le_trans hpq hq0
          rw [distFn_eq_zero_of_le_one hA1 (by linarith),
            distFn_eq_zero_of_le_one hA1 (by linarith)]
          linarith
        · push Not at hq0
          by_cases hp0 : 0 ≤ p
          · exact distFn_sub_le hA.measurableSet hp0 hpq
          · push Not at hp0
            have h0 := distFn_sub_le hA.measurableSet (p := 0) (q := q) (le_refl 0) hq0.le
            have h0z : distFn A 0 = 0 := distFn_eq_zero_of_le_one hA1 zero_le_one
            have hpz : distFn A p = 0 := distFn_eq_zero_of_le_one hA1 (by linarith)
            linarith
      rcases le_total u v with huv' | hvu'
      · have h2 := h1 u v huv'
        have h3 : |v - u| = v - u := abs_of_nonneg (sub_nonneg.mpr huv')
        linarith
      · rw [abs_sub_comm]
        have h2 := h1 v u hvu'
        have h3 : |u - v| = u - v := abs_of_nonneg (sub_nonneg.mpr hvu')
        rw [abs_sub_comm] at huv
        linarith
    exact (((hF_cont.comp (continuous_id.sub continuous_const)).add hF_cont).add
      (hF_cont.comp (continuous_id.add continuous_const))).sub continuous_id
  have hH1 : H 1 ≤ 0 := by
    simp only [H]
    rw [distFn_eq_zero_of_le_one hA1 (by norm_num), distFn_eq_zero_of_le_one hA1 le_rfl]
    have h2 := distFn_sub_le hA.measurableSet (p := 1) (q := 1 + 1) zero_le_one (by norm_num)
    rw [distFn_eq_zero_of_le_one hA1 le_rfl] at h2
    linarith
  have hHz : 0 < H z := by simp only [H]; linarith
  let S : Set ℝ := Icc 1 z ∩ {r | H r ≤ 0}
  have hSne : S.Nonempty := ⟨1, ⟨le_rfl, hz1⟩, hH1⟩
  have hSbdd : BddAbove S := ⟨z, fun r hr => hr.1.2⟩
  let α := sSup S
  have hα_ge : 1 ≤ α := le_csSup hSbdd ⟨⟨le_rfl, hz1⟩, hH1⟩
  have hα_le : α ≤ z := csSup_le hSne (fun r hr => hr.1.2)
  have hScl : IsClosed S :=
    isClosed_Icc.inter (isClosed_le hH_cont continuous_const)
  have hα_mem : α ∈ S := hScl.csSup_mem hSne hSbdd
  have hHα_le : H α ≤ 0 := hα_mem.2
  have hα_lt : α < z := by
    rcases eq_or_lt_of_le hα_le with heq | hlt
    · rw [heq] at hHα_le; linarith
    · exact hlt
  have hH_pos_on : ∀ w ∈ Ioc α z, 0 < H w := by
    intro w ⟨hw1, hw2⟩
    by_contra hle
    push Not at hle
    have hwS : w ∈ S := ⟨⟨le_trans hα_ge hw1.le, hw2⟩, hle⟩
    linarith [le_csSup hSbdd hwS]
  -- Now show `Icc α z ∩ ((· + 1) '' A) ∩ ((· - 1) '' A)` has positive measure.
  set A1 := (· + (1 : ℝ)) '' A
  set A2 := (· + (-1 : ℝ)) '' A
  have hA1m : MeasurableSet A1 :=
    (measurableEmbedding_addRight 1).measurableSet_image.mpr hA.measurableSet
  have hA2m : MeasurableSet A2 :=
    (measurableEmbedding_addRight (-1)).measurableSet_image.mpr hA.measurableSet
  have hIoc_lt : volume (Ioc α z) < ⊤ :=
    lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) (isCompact_Icc.measure_lt_top (μ := volume))
  have hpos_inter : 0 < volume.real ((A1 ∩ A2) ∩ Icc α z) := by
    by_contra hle
    push Not at hle
    have h0 : volume.real ((A1 ∩ A2) ∩ Icc α z) = 0 :=
      le_antisymm hle measureReal_nonneg
    have hvol0 : volume ((A1 ∩ A2) ∩ Ioc α z) = 0 := by
      have hsub : (A1 ∩ A2) ∩ Ioc α z ⊆ (A1 ∩ A2) ∩ Icc α z :=
        inter_subset_inter_right _ Ioc_subset_Icc_self
      have hfin : volume ((A1 ∩ A2) ∩ Icc α z) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono inter_subset_right)
          (isCompact_Icc.measure_lt_top (μ := volume))).ne
      have hle' : volume ((A1 ∩ A2) ∩ Ioc α z) ≤ volume ((A1 ∩ A2) ∩ Icc α z) :=
        measure_mono hsub
      have heq0 : volume ((A1 ∩ A2) ∩ Icc α z) = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right hfin
      exact le_antisymm (hle'.trans heq0.le) (bot_le)
    let g1 : ℝ → ℝ := A1.indicator (1 : ℝ → ℝ)
    let g2 : ℝ → ℝ := A.indicator (1 : ℝ → ℝ)
    let g3 : ℝ → ℝ := A2.indicator (1 : ℝ → ℝ)
    have hint1 : IntegrableOn g1 (Ioc α z) volume :=
      (integrableOn_const (hs := hIoc_lt.ne)).indicator hA1m
    have hint2 : IntegrableOn g2 (Ioc α z) volume :=
      (integrableOn_const (hs := hIoc_lt.ne)).indicator hA.measurableSet
    have hint3 : IntegrableOn g3 (Ioc α z) volume :=
      (integrableOn_const (hs := hIoc_lt.ne)).indicator hA2m
    have hintc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc α z) volume :=
      integrableOn_const (hs := hIoc_lt.ne)
    have hI1 : ∫ u in Ioc α z, g1 u = distFn A (z - 1) - distFn A (α - 1) :=
      setIntegral_indicator_add_const hA.measurableSet hα_le (by linarith)
    have hI2 : ∫ u in Ioc α z, g2 u = distFn A z - distFn A α := by
      have h := setIntegral_indicator_add_const (c := 0) hA.measurableSet hα_le (by linarith)
      have hA0eq : (· + (0 : ℝ)) '' A = A := by ext w; simp
      rw [hA0eq, sub_zero, sub_zero] at h
      exact h
    have hI3 : ∫ u in Ioc α z, g3 u = distFn A (z + 1) - distFn A (α + 1) := by
      have h := setIntegral_indicator_add_const (c := -1) hA.measurableSet hα_le (by linarith)
      rw [sub_neg_eq_add, sub_neg_eq_add] at h
      exact h
    have hIc : ∫ _ in Ioc α z, (1 : ℝ) = z - α := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hα_le]
    have hHdiff : H z - H α = ∫ u in Ioc α z, (g1 u + g2 u + g3 u - 1) := by
      have hsub := integral_sub (μ := volume.restrict (Ioc α z))
        ((hint1.add hint2).add hint3) hintc
      have hadd1 := integral_add (μ := volume.restrict (Ioc α z)) (hint1.add hint2) hint3
      have hadd2 := integral_add (μ := volume.restrict (Ioc α z)) hint1 hint2
      simp only [Pi.add_apply] at hsub hadd1 hadd2
      rw [hsub, hadd1, hadd2, hI1, hI2, hI3, hIc]
      simp only [H]
      ring
    have hae : ∀ᵐ u ∂volume.restrict (Ioc α z), g1 u + g2 u + g3 u - 1 ≤ 0 := by
      have hnull : volume.restrict (Ioc α z) (A1 ∩ A2) = 0 := by
        rw [Measure.restrict_apply (hA1m.inter hA2m)]
        exact hvol0
      filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu
      have hnotboth : ¬(u ∈ A1 ∧ u ∈ A2) := hu
      have h12 : ¬(u ∈ A1 ∧ u ∈ A) := by
        rintro ⟨⟨a, haA, rfl⟩, hua⟩
        exact hSF a haA 1 h1A hua
      have h23 : ¬(u ∈ A ∧ u ∈ A2) := by
        rintro ⟨huA, ⟨a, haA, haeq⟩⟩
        have hmem : u + 1 ∈ A := by
          have : a = u + 1 := by linarith
          rwa [← this]
        exact hSF u huA 1 h1A hmem
      simp only [g1, g2, g3, indicator, Pi.one_apply]
      by_cases h1 : u ∈ A1 <;> by_cases h2 : u ∈ A <;> by_cases h3 : u ∈ A2
      · exfalso; exact h12 ⟨h1, h2⟩
      · exfalso; exact h12 ⟨h1, h2⟩
      · exfalso; exact hnotboth ⟨h1, h3⟩
      · simp [h1, h2, h3]
      · exfalso; exact h23 ⟨h2, h3⟩
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    have hint_le : ∫ u in Ioc α z, (g1 u + g2 u + g3 u - 1) ≤ 0 :=
      integral_nonpos_of_ae hae
    linarith
  have hfin_set : IsFinIntervals ((A1 ∩ A2) ∩ Icc α z) :=
    ((hA.add_const 1).inter (hA.add_const (-1))).inter_Icc α z
  rcases hfin_set.exists_Icc_subset_of_volume_pos hpos_inter with ⟨x, δ, hδ, hIsub⟩
  have hx_gt : α < x := by
    have h1 := (hIsub ⟨by linarith, by linarith⟩ : x - δ ∈ (A1 ∩ A2) ∩ Icc α z).2.1
    linarith
  have hx_le : x ≤ z := (hIsub ⟨by linarith, by linarith⟩).2.2
  set ε := min (δ / 2) ((x - α) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  refine ⟨x, ε, by linarith, hε, ?_, ?_, ?_⟩
  · intro w hw
    have hw_gt : α < w := by
      have : ε ≤ (x - α) / 2 := min_le_right _ _
      linarith [hw.1]
    have hw_le : w ≤ z := by
      have h1 : ε ≤ δ / 2 := min_le_left _ _
      have h2 : x + δ ≤ z := (hIsub ⟨by linarith, by linarith⟩).2.2
      linarith [hw.2]
    have hpos := hH_pos_on w ⟨hw_gt, hw_le⟩
    simp only [H] at hpos
    linarith
  · intro w hw
    have hw1 : w + 1 ∈ Icc (x - δ) (x + δ) := by
      have h1 : ε ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rcases (hIsub hw1).1.1 with ⟨a, haA, haeq⟩
    have : w = a := by linarith
    rwa [this]
  · intro w hw
    have hw1 : w - 1 ∈ Icc (x - δ) (x + δ) := by
      have h1 : ε ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    rcases (hIsub hw1).1.2 with ⟨a, haA, haeq⟩
    have : w = a := by linarith
    rwa [this]

/-- Bundled state of a hypothetical counterexample to `key_lemma`. -/
structure Counterexample where
  A : Set ℝ
  hA : IsFinIntervals A
  hSF : SumFree A
  hA1 : A ⊆ Ici 1
  h1A : (1 : ℝ) ∈ A
  x : ℝ
  ε : ℝ
  hx1 : 1 ≤ x
  hε : 0 < ε
  hH : ∀ w ∈ Icc (x - ε) (x + ε),
    w < distFn A (w - 1) + distFn A w + distFn A (w + 1)
  hxm1_sub : Icc (x - 1 - ε) (x - 1 + ε) ⊆ A
  hxp1_sub : Icc (x + 1 - ε) (x + 1 + ε) ⊆ A
  a : ℝ
  b : ℝ
  haA : a ∈ A
  hbA : b ∈ A
  hab : a ≤ b
  hIsub : Icc a b ⊆ Icc 0 (x + 1)
  hmax : disc (A ∩ Icc 0 (x + 1)) a b = maxDisc (A ∩ Icc 0 (x + 1))
  ht_pos : 0 < maxDisc (A ∩ Icc 0 (x + 1))

namespace Counterexample

variable (C : Counterexample)

noncomputable def F (r : ℝ) : ℝ := distFn C.A r
noncomputable def t : ℝ := maxDisc (C.A ∩ Icc 0 (C.x + 1))
def s : ℝ := C.b - C.a
def y : ℝ := C.x + 1 - C.a

theorem hxH : C.x < C.F (C.x - 1) + C.F C.x + C.F (C.x + 1) :=
  C.hH C.x ⟨by linarith [C.hε], by linarith [C.hε]⟩

theorem hxm1_mem : C.x - 1 ∈ C.A :=
  C.hxm1_sub ⟨by linarith [C.hε], by linarith [C.hε]⟩

theorem hxp1_mem : C.x + 1 ∈ C.A :=
  C.hxp1_sub ⟨by linarith [C.hε], by linarith [C.hε]⟩

theorem ha_ge_one : 1 ≤ C.a := C.hA1 C.haA
theorem hb_ge_one : 1 ≤ C.b := C.hA1 C.hbA
theorem hb_le : C.b ≤ C.x + 1 := (C.hIsub (right_mem_Icc.mpr C.hab)).2
theorem ha_le : C.a ≤ C.x + 1 := le_trans C.hab C.hb_le

theorem hdisc_eq : disc C.A C.a C.b = C.t := by
  have h : disc (C.A ∩ Icc 0 (C.x + 1)) C.a C.b = disc C.A C.a C.b := by
    simp only [disc, inter_assoc, inter_eq_right.mpr C.hIsub]
  rw [← h, C.hmax]; rfl

theorem hFI : C.F C.b - C.F C.a = (C.s + C.t) / 2 := by
  have h1 := C.hdisc_eq
  simp only [disc] at h1
  have h2 := distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one]) C.hab
  simp only [F, s]
  linarith

theorem ht_le_s : C.t ≤ C.s := by
  have h := disc_le_len (A := C.A) C.hab
  rw [C.hdisc_eq] at h
  exact h

theorem hs_lt_one : C.s < 1 := by
  have hcomp : IsCompact (C.A ∩ Icc 0 (C.x + 1)) := (C.hA.inter_Icc 0 (C.x + 1)).isCompact
  have hdisj : Disjoint (C.A ∩ Icc 0 (C.x + 1)) ((· - 1) '' (C.A ∩ Icc 0 (C.x + 1))) :=
    (C.hSF.disjoint_sub_const C.h1A).mono inter_subset_left (image_mono inter_subset_left)
  exact discrepancy_maximizer_len_lt_one hcomp hdisj C.hab C.hmax

theorem ht_lt_one : C.t < 1 := lt_of_le_of_lt C.ht_le_s C.hs_lt_one

theorem hdisc_le (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ C.x + 1) :
    2 * (C.F q - C.F p) - (q - p) ≤ C.t := by
  have h := disc_le_maxDisc (C.hA.inter_Icc 0 (C.x + 1)).measure_ne_top hpq
  have hsub : Icc p q ⊆ Icc 0 (C.x + 1) := Icc_subset_Icc hp hq
  have heq : (C.A ∩ Icc 0 (C.x + 1)) ∩ Icc p q = C.A ∩ Icc p q := by
    rw [inter_assoc, inter_eq_right.mpr hsub]
  simp only [disc, heq] at h
  rw [← distFn_sub_eq C.hA.measurableSet hp hpq] at h
  exact h

theorem hmMinus_le_t {z : ℝ} (hz : z ≤ C.x + 1) : mMinus C.A z ≤ C.t := by
  rcases exists_mMinus_of_compact C.hA.isCompact z with ⟨r, hrz, hr_eq⟩
  rw [← hr_eq]
  have hsub : C.A ∩ Icc r z ⊆ (C.A ∩ Icc 0 (C.x + 1)) ∩ Icc r z := by
    intro w ⟨hwA, hwr, hwz⟩
    exact ⟨⟨hwA, le_trans zero_le_one (C.hA1 hwA), le_trans hwz hz⟩, hwr, hwz⟩
  have h1 : disc C.A r z ≤ disc (C.A ∩ Icc 0 (C.x + 1)) r z := by
    simp only [disc]
    have hfin : volume ((C.A ∩ Icc 0 (C.x + 1)) ∩ Icc r z) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_right)
        (isCompact_Icc.measure_lt_top (μ := volume))).ne
    linarith [measureReal_mono hsub hfin]
  exact h1.trans (disc_le_maxDisc (C.hA.inter_Icc 0 (C.x + 1)).measure_ne_top hrz)

theorem hmMinus_zero {z : ℝ} (hz0 : 0 ≤ z) (hzM : z ≤ C.x + 1)
    (hmem : C.a + z ∈ C.A ∨ C.b - z ∈ C.A) : mMinus C.A z = 0 :=
  mMinus_eq_zero_of_mem C.hA C.hSF (C.hA1.trans (Ici_subset_Ici.mpr zero_le_one))
    C.hab C.hIsub C.haA C.hbA C.hmax hz0 hzM hmem

/-- Lemma 4.5 (`fx+1-fx`): `F(x + 1) - F(x) > 1 - t`. -/
theorem hFx1_sub_Fx : 1 - C.t < C.F (C.x + 1) - C.F C.x := by
  have h := diff_self_distFn_bound C.hA C.hSF (C.x + 1) 1 C.x zero_le_one C.hx1 (by linarith)
  rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at h
  have hH := C.hxH
  simp only [F, t] at *
  linarith

/-- Lemma 4.6 (`gapy`): `A ∩ [y - 1, y - s] = ∅`. -/
theorem hgap_y : Disjoint C.A (Icc (C.y - 1) (C.y - C.s)) := by
  rw [Set.disjoint_left]
  intro r hrA hrI
  have h1 : r + C.a ≥ C.x := by simp only [y] at hrI; linarith [hrI.1]
  have h2 : r + C.b ≤ C.x + 1 := by simp only [y, s] at hrI; linarith [hrI.2]
  set S := (· + r) '' (C.A ∩ Icc C.a C.b)
  have hSmeas : MeasurableSet S :=
    (measurableEmbedding_addRight r).measurableSet_image.mpr
      (C.hA.measurableSet.inter measurableSet_Icc)
  have hSsub : S ⊆ Icc C.x (C.x + 1) := by
    rintro _ ⟨w, ⟨_, hw1, hw2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  have hSdisj : Disjoint S C.A := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, ⟨hwA, _⟩, rfl⟩ hwrA
    exact C.hSF w hwA r hrA hwrA
  have hSvol : volume.real S = C.F C.b - C.F C.a := by
    simp only [S, F]
    rw [distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one]) C.hab,
      Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
  have hle := distFn_add_disjoint_le C.hA.measurableSet hSmeas (by linarith [C.hx1])
    (by linarith) hSsub hSdisj
  rw [hSvol] at hle
  have hFI := C.hFI
  have hFx1 := C.hFx1_sub_Fx
  simp only [F] at *
  linarith [C.ht_le_s]

/-! ### Section 4.3: Pushing the maximizing interval away from `x` -/

/-- Lemma 4.7: `y > 1 + s` (equivalently `b < x`). -/
theorem hb_lt_x : C.b < C.x := by
  by_contra hge
  push Not at hge
  have hxm1_ge1 : 1 ≤ C.x - 1 := C.hA1 C.hxm1_mem
  have hb_ge2 : 2 ≤ C.b := by linarith
  have hm0 : mMinus C.A (C.b - 1) = 0 :=
    C.hmMinus_zero (by linarith) (by linarith [C.hb_le])
      (Or.inr (by ring_nf; exact C.h1A))
  have hmd' := minterv_diff C.hA C.hab C.hIsub C.haA C.hmax zero_le_one
    (by linarith : 1 ≤ C.b - 1) (by linarith [C.hb_le])
  rw [hm0, sub_zero, show C.b - (C.b - 1) = 1 by ring] at hmd'
  have hAvol : volume.real (C.A ∩ Icc 1 (C.b - 1)) = C.F (C.b - 1) := by
    rw [F, ← distFn_sub_eq C.hA.measurableSet zero_le_one (by linarith),
      distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero]
  rw [hAvol] at hmd'
  set S := (C.A - C.A) ∩ Icc 1 (C.b - 1)
  have hSmeas : MeasurableSet S := by
    have hcomp : IsCompact (C.A - C.A) := by
      have heq : C.A - C.A = (fun xy : ℝ × ℝ => xy.1 - xy.2) '' (C.A ×ˢ C.A) := by
        ext w; simp [Set.mem_sub]
      rw [heq]
      exact (C.hA.isCompact.prod C.hA.isCompact).image (continuous_fst.sub continuous_snd)
    exact hcomp.measurableSet.inter measurableSet_Icc
  have hSdisj : Disjoint S C.A := C.hSF.disjoint_sub.mono_left inter_subset_left
  have hle1 := distFn_add_disjoint_le C.hA.measurableSet hSmeas zero_le_one
    (by linarith : 1 ≤ C.b - 1) inter_subset_right hSdisj
  rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hle1
  have h3F : 3 * C.F (C.b - 1) ≤ C.b - 2 := by simp only [F] at *; linarith
  have hlen2 : C.F (C.x + 1) - C.F (C.b - 1) ≤ 1 :=
    distFn_sub_le_one_of_len_le_two C.hA.measurableSet C.hSF C.h1A
      (by linarith) (by linarith [C.hb_le]) (by linarith)
  have hFx_le : C.F C.x - C.F (C.b - 1) ≤ C.x - (C.b - 1) :=
    distFn_sub_le C.hA.measurableSet (by linarith) (by linarith [C.hb_le])
  have hFxm1_le : C.F (C.x - 1) ≤ C.F (C.b - 1) := distFn_mono (by linarith)
  linarith [C.hxH]

theorem hy_gt_one_add_s : 1 + C.s < C.y := by
  simp only [y, s]; linarith [C.hb_lt_x]

/-- Lemma 4.8: `y > 2` (equivalently `a < x - 1`). -/
theorem hy_gt_two : 2 < C.y := by
  by_contra hle
  push Not at hle
  have h1mem : (1 : ℝ) ∈ Icc (C.y - 1) (C.y - C.s) :=
    ⟨by linarith, by linarith [C.hy_gt_one_add_s]⟩
  exact Set.disjoint_left.mp C.hgap_y C.h1A h1mem

theorem ha_lt_xm1 : C.a < C.x - 1 := by
  have h := C.hy_gt_two
  simp only [y] at h; linarith

noncomputable def u : ℝ := sSup (C.A ∩ Iic (C.y - 1))
noncomputable def v : ℝ := sInf (C.A ∩ Ici (C.y - 1))

theorem hu_mem : C.u ∈ C.A ∧ C.u ≤ C.y - 1 := by
  have hcomp : IsCompact (C.A ∩ Iic (C.y - 1)) := C.hA.isCompact.inter_right isClosed_Iic
  have h1le : (1 : ℝ) ≤ C.y - 1 := by linarith [C.hy_gt_two]
  have hne : (C.A ∩ Iic (C.y - 1)).Nonempty := ⟨1, C.h1A, h1le⟩
  exact hcomp.sSup_mem hne

theorem huA : C.u ∈ C.A := C.hu_mem.1
theorem hu_le : C.u ≤ C.y - 1 := C.hu_mem.2
theorem hu_ge_one : 1 ≤ C.u := C.hA1 C.huA

theorem hu_lt : C.u < C.y - 1 := by
  rcases eq_or_lt_of_le C.hu_le with heq | hlt
  · exfalso
    have hmem : C.u ∈ Icc (C.y - 1) (C.y - C.s) :=
      ⟨by linarith, by linarith [C.hs_lt_one]⟩
    exact Set.disjoint_left.mp C.hgap_y C.huA hmem
  · exact hlt

theorem hv_mem : C.v ∈ C.A ∧ C.y - 1 ≤ C.v := by
  have hcomp : IsCompact (C.A ∩ Ici (C.y - 1)) := C.hA.isCompact.inter_right isClosed_Ici
  have hle : C.y - 1 ≤ C.x + 1 := by simp only [y]; linarith [C.ha_ge_one]
  have hne : (C.A ∩ Ici (C.y - 1)).Nonempty := ⟨C.x + 1, C.hxp1_mem, hle⟩
  exact hcomp.sInf_mem hne

theorem hvA : C.v ∈ C.A := C.hv_mem.1
theorem hv_ge : C.y - 1 ≤ C.v := C.hv_mem.2

theorem hv_gt : C.y - C.s < C.v := by
  by_contra hle
  push Not at hle
  exact Set.disjoint_left.mp C.hgap_y C.hvA ⟨C.hv_ge, hle⟩

theorem hdisj_uv : Disjoint C.A (Ioo C.u C.v) := by
  rw [Set.disjoint_left]
  intro r hrA ⟨hr1, hr2⟩
  rcases le_or_gt r (C.y - 1) with hle | hgt
  · have hbdd : BddAbove (C.A ∩ Iic (C.y - 1)) :=
      (C.hA.isCompact.inter_right isClosed_Iic).bddAbove
    have h := le_csSup hbdd ⟨hrA, hle⟩
    change r ≤ C.u at h; linarith
  · have hbdd : BddBelow (C.A ∩ Ici (C.y - 1)) :=
      (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
    have h := csInf_le hbdd ⟨hrA, hgt.le⟩
    change C.v ≤ r at h; linarith

theorem hFv_eq_Fu : C.F C.v = C.F C.u :=
  distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu_ge_one])
    (by linarith [C.hu_lt, C.hv_ge]) C.hdisj_uv

theorem hFym1_eq_Fu : C.F (C.y - 1) = C.F C.u :=
  distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu_ge_one]) C.hu_le
    (C.hdisj_uv.mono_right (Ioo_subset_Ioo_right C.hv_ge))

/-- Lemma 4.9 (`y - 1 gap lem`): `v - u ≥ 1`. -/
theorem hv_sub_u_ge_one : 1 ≤ C.v - C.u := by
  by_contra hlt
  push Not at hlt
  have hu_gt : C.y - C.s - 1 < C.u := by linarith [C.hv_gt]
  set S₁ := (· + C.u) '' (C.A ∩ Icc C.a C.b)
  set S₂ := (· + C.v) '' (C.A ∩ Icc C.a C.b)
  have hS₁m : MeasurableSet S₁ :=
    (measurableEmbedding_addRight C.u).measurableSet_image.mpr
      (C.hA.measurableSet.inter measurableSet_Icc)
  have hS₂m : MeasurableSet S₂ :=
    (measurableEmbedding_addRight C.v).measurableSet_image.mpr
      (C.hA.measurableSet.inter measurableSet_Icc)
  have hdisjA : Disjoint (S₁ ∪ S₂) C.A := by
    rw [Set.disjoint_left]
    rintro _ (⟨w, ⟨hwA, _⟩, rfl⟩ | ⟨w, ⟨hwA, _⟩, rfl⟩) hA'
    · exact C.hSF w hwA C.u C.huA hA'
    · exact C.hSF w hwA C.v C.hvA hA'
  -- The uncovered part of `[x, x + 1]` by `[a+u, b+u] ∪ [a+v, b+v]` is `[b+u, a+v]`.
  have hI_cover : Icc C.x (C.x + 1) \ (Icc (C.a + C.u) (C.b + C.u) ∪
      Icc (C.a + C.v) (C.b + C.v)) ⊆ Icc (C.b + C.u) (C.a + C.v) := by
    intro w ⟨hwI, hwnot⟩
    simp only [mem_union, mem_Icc, not_or, not_and_or, not_le] at hwnot
    have h1 : C.a + C.u < C.x := by
      have h' := C.hu_lt; simp only [y] at h'; linarith
    have h2 : C.x + 1 < C.b + C.v := by
      have h' := C.hv_gt; simp only [y, s] at h'; linarith
    rcases hwnot.1 with hlt1 | hgt1
    · linarith [hwI.1]
    · rcases hwnot.2 with hlt2 | hgt2
      · exact ⟨hgt1.le, hlt2.le⟩
      · linarith [hwI.2]
  -- Cover `A ∩ [x, x + 1]` by the uncovered gap plus `(Iu \ S₁) ∪ (Iv \ S₂)`.
  set Iu := Icc (C.a + C.u) (C.b + C.u)
  set Iv := Icc (C.a + C.v) (C.b + C.v)
  have hsub : C.A ∩ Icc C.x (C.x + 1) ⊆
      Icc (C.b + C.u) (C.a + C.v) ∪ (Iu \ S₁) ∪ (Iv \ S₂) := by
    intro w ⟨hwA, hwI⟩
    by_cases h1 : w ∈ Iu
    · exact Or.inl (Or.inr ⟨h1, fun hwS => Set.disjoint_left.mp hdisjA (Or.inl hwS) hwA⟩)
    · by_cases h2 : w ∈ Iv
      · exact Or.inr ⟨h2, fun hwS => Set.disjoint_left.mp hdisjA (Or.inr hwS) hwA⟩
      · exact Or.inl (Or.inl (hI_cover ⟨hwI, by simp [Iu, Iv, h1, h2]⟩))
  have hIu_diff : volume.real (Iu \ S₁) = (C.s - C.t) / 2 := by
    have hS₁sub : S₁ ⊆ Iu := by
      rintro _ ⟨w, ⟨_, hw1, hw2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    have hfinIu : volume Iu ≠ ⊤ := (isCompact_Icc.measure_lt_top (μ := volume)).ne
    have hdiff := measureReal_sdiff (μ := volume) hS₁sub hS₁m hfinIu
    rw [hdiff]
    have hvolIu : volume.real Iu = C.s := by
      rw [Real.volume_real_Icc_of_le (by linarith [C.hab])]; simp only [s]; ring
    have hvolS₁ : volume.real S₁ = (C.s + C.t) / 2 := by
      simp only [S₁]
      rw [Measure.real, image_add_right, measure_preimage_add_right, ← Measure.real,
        ← distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one]) C.hab]
      exact C.hFI
    linarith
  have hIv_diff : volume.real (Iv \ S₂) = (C.s - C.t) / 2 := by
    have hS₂sub : S₂ ⊆ Iv := by
      rintro _ ⟨w, ⟨_, hw1, hw2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    have hfinIv : volume Iv ≠ ⊤ := (isCompact_Icc.measure_lt_top (μ := volume)).ne
    have hdiff := measureReal_sdiff (μ := volume) hS₂sub hS₂m hfinIv
    rw [hdiff]
    have hvolIv : volume.real Iv = C.s := by
      rw [Real.volume_real_Icc_of_le (by linarith [C.hab])]; simp only [s]; ring
    have hvolS₂ : volume.real S₂ = (C.s + C.t) / 2 := by
      simp only [S₂]
      rw [Measure.real, image_add_right, measure_preimage_add_right, ← Measure.real,
        ← distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one]) C.hab]
      exact C.hFI
    linarith
  have hfin_rhs : volume (Icc (C.b + C.u) (C.a + C.v) ∪ (Iu \ S₁) ∪ (Iv \ S₂)) ≠ ⊤ := by
    refine ((lt_of_le_of_lt (measure_union_le _ _) ?_).ne)
    refine ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (measure_union_le _ _) ?_,
      lt_of_le_of_lt (measure_mono sdiff_subset) (isCompact_Icc.measure_lt_top (μ := volume))⟩
    exact ENNReal.add_lt_top.mpr ⟨isCompact_Icc.measure_lt_top (μ := volume),
      lt_of_le_of_lt (measure_mono sdiff_subset) (isCompact_Icc.measure_lt_top (μ := volume))⟩
  have hle := measureReal_mono hsub hfin_rhs
  have hle2 : volume.real (Icc (C.b + C.u) (C.a + C.v) ∪ (Iu \ S₁) ∪ (Iv \ S₂)) ≤
      volume.real (Icc (C.b + C.u) (C.a + C.v)) +
        volume.real (Iu \ S₁) + volume.real (Iv \ S₂) := by
    have h1 := measureReal_union_le (μ := volume) (Icc (C.b + C.u) (C.a + C.v) ∪ (Iu \ S₁))
      (Iv \ S₂)
    have h2 := measureReal_union_le (μ := volume) (Icc (C.b + C.u) (C.a + C.v)) (Iu \ S₁)
    linarith
  have hvol_gap : volume.real (Icc (C.b + C.u) (C.a + C.v)) ≤ 1 - C.s := by
    by_cases hle' : C.b + C.u ≤ C.a + C.v
    · rw [Real.volume_real_Icc_of_le hle']; simp only [s]; linarith
    · rw [Icc_eq_empty hle', measureReal_empty]; linarith [C.hs_lt_one]
  have hFx_diff : volume.real (C.A ∩ Icc C.x (C.x + 1)) = C.F (C.x + 1) - C.F C.x :=
    (distFn_sub_eq C.hA.measurableSet (by linarith [C.hx1]) (by linarith)).symm
  linarith [C.hFx1_sub_Fx]

/-- Lemma 4.10 (`another boost lem`). -/
theorem another_boost {d c : ℝ} (hmd : mMinus C.A d = 0) (hd_le : d ≤ C.x + 1)
    (hcA : c ∈ C.A) (hc1 : 1 ≤ c) (hcd : c ≤ d - C.s) :
    2 * C.F d + (C.F (C.b - mMinus C.A c) - C.F C.a) - 2 * (C.F (c + C.s) - C.F c) ≤
      volume.real ((C.A - C.A) ∩ Icc (C.b - d) (C.b - 1)) := by
  have hmc0 : 0 ≤ mMinus C.A c := mMinus_nonneg C.hA.measure_ne_top c
  have hs0 : 0 ≤ C.s := by simp only [s]; linarith [C.hab]
  have hmc_le_s : mMinus C.A c ≤ C.s :=
    (C.hmMinus_le_t (by linarith)).trans C.ht_le_s
  have h1 := minterv_diff C.hA C.hab C.hIsub C.haA C.hmax zero_le_one hc1 (by linarith)
  rw [← distFn_sub_eq C.hA.measurableSet zero_le_one hc1,
    distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at h1
  have h2 := minterv_diff C.hA C.hab C.hIsub C.haA C.hmax
    (by linarith : 0 ≤ c + C.s) (by linarith) hd_le
  rw [hmd, sub_zero, show C.b - (c + C.s) = C.b - c - C.s by ring,
    ← distFn_sub_eq C.hA.measurableSet (by linarith) (by linarith)] at h2
  set S₃ := (· + (-c)) '' (C.A ∩ Icc C.a (C.b - mMinus C.A c))
  have hS₃sub : S₃ ⊆ (C.A - C.A) ∩ Icc (C.b - c - C.s) (C.b - c - mMinus C.A c) := by
    rintro _ ⟨w, ⟨hwA, hw1, hw2⟩, rfl⟩
    refine ⟨⟨w, hwA, c, hcA, by ring⟩, ?_, ?_⟩
    · simp only [s]; linarith
    · linarith
  have hS₃vol : volume.real S₃ = C.F (C.b - mMinus C.A c) - C.F C.a := by
    simp only [S₃, F]
    rw [distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one])
      (by simp only [s] at hmc_le_s; linarith),
      Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
  have h3 : C.F (C.b - mMinus C.A c) - C.F C.a ≤
      volume.real ((C.A - C.A) ∩ Icc (C.b - c - C.s) (C.b - c - mMinus C.A c)) := by
    rw [← hS₃vol]
    exact measureReal_mono hS₃sub
      (lt_of_le_of_lt (measure_mono inter_subset_right)
        (isCompact_Icc.measure_lt_top (μ := volume))).ne
  have hAAm : MeasurableSet (C.A - C.A) := by
    have heq : C.A - C.A = (fun xy : ℝ × ℝ => xy.1 - xy.2) '' (C.A ×ˢ C.A) := by
      ext w; simp [Set.mem_sub]
    rw [heq]
    exact ((C.hA.isCompact.prod C.hA.isCompact).image
      (continuous_fst.sub continuous_snd)).measurableSet
  have hadd1 := volume_real_inter_Icc_add hAAm (by linarith : C.b - d ≤ C.b - c - C.s)
    (by linarith : C.b - c - C.s ≤ C.b - c - mMinus C.A c)
  have hadd2 := volume_real_inter_Icc_add hAAm
    (by linarith : C.b - d ≤ C.b - c - mMinus C.A c)
    (by linarith : C.b - c - mMinus C.A c ≤ C.b - 1)
  simp only [F] at *
  linarith

/-- Corollary 4.11 (`another boost cor`). -/
theorem another_boost_u {d : ℝ} (hmd : mMinus C.A d = 0) (hd_le : d ≤ C.x + 1)
    (hd_ge : C.u + C.s ≤ d) :
    2 * C.F d + (C.F (C.b - mMinus C.A C.u) - C.F C.a) ≤
      volume.real ((C.A - C.A) ∩ Icc (C.b - d) (C.b - 1)) := by
  have h := C.another_boost hmd hd_le C.huA C.hu_ge_one (by linarith)
  have h0 : C.F (C.u + C.s) = C.F C.u :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu_ge_one])
      (by simp only [s]; linarith [C.hab])
      (C.hdisj_uv.mono_right (Ioo_subset_Ioo_right (by linarith [C.hv_sub_u_ge_one, C.hs_lt_one])))
  linarith

/-! ### Section 4.4: Pushing the maximizing interval to the left of `x - 1` -/

/-- Helper: either `a ≥ v` or `b ≤ u`. -/
theorem ha_ge_v_or_hb_le_u : C.v ≤ C.a ∨ C.b ≤ C.u := by
  by_cases hav : C.v ≤ C.a
  · exact Or.inl hav
  · push Not at hav
    right
    have ha_le_u : C.a ≤ C.u := by
      have ha_lt_ym1 : C.a < C.y - 1 := by
        by_contra hge; push Not at hge
        have hbdd : BddBelow (C.A ∩ Ici (C.y - 1)) :=
          (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
        have h := csInf_le hbdd ⟨C.haA, hge⟩
        change C.v ≤ C.a at h; linarith
      have hbdd : BddAbove (C.A ∩ Iic (C.y - 1)) :=
        (C.hA.isCompact.inter_right isClosed_Iic).bddAbove
      exact le_csSup hbdd ⟨C.haA, ha_lt_ym1.le⟩
    by_contra hbu
    push Not at hbu
    have hbv : C.v ≤ C.b := by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp C.hdisj_uv C.hbA ⟨hbu, hlt⟩
    have hlen : C.v - C.u ≤ C.s := by simp only [s]; linarith
    linarith [C.hv_sub_u_ge_one, C.hs_lt_one]

/-- Lemma 4.12 (`small case`): if `y < 3 + s`, then `a ≥ v`. -/
theorem ha_ge_v_of_y_lt (hy : C.y < 3 + C.s) : C.v ≤ C.a := by
  rcases C.ha_ge_v_or_hb_le_u with hav | hbu
  · exact hav
  · exfalso
    have hxm1_lt_v : C.x - 1 < C.v := by
      have hv1 := C.hv_sub_u_ge_one
      simp only [y, s] at hy; linarith
    set ε' := min C.ε ((C.v - (C.x - 1)) / 2)
    have hε' : 0 < ε' := lt_min C.hε (by linarith)
    have hmem : C.x - 1 + ε' ∈ C.A :=
      C.hxm1_sub ⟨by linarith [min_le_left C.ε ((C.v - (C.x - 1)) / 2)],
        by linarith [min_le_left C.ε ((C.v - (C.x - 1)) / 2)]⟩
    have hlt_v : C.x - 1 + ε' < C.v := by
      linarith [min_le_right C.ε ((C.v - (C.x - 1)) / 2)]
    have hlt_ym1 : C.x - 1 + ε' < C.y - 1 := by
      by_contra hge; push Not at hge
      have hbdd : BddBelow (C.A ∩ Ici (C.y - 1)) :=
        (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
      have h := csInf_le hbdd ⟨hmem, hge⟩
      change C.v ≤ C.x - 1 + ε' at h; linarith
    have ha_lt_one : C.a < 1 := by simp only [y] at hlt_ym1; linarith
    linarith [C.ha_ge_one]

/-- Corollary 4.13: if `y < 3 + s`, then `3 F(b - 1) ≤ b - 2 - (s + t)/2 + m_A^-(u)`. -/
theorem three_F_bm1_le (hy : C.y < 3 + C.s) :
    3 * C.F (C.b - 1) ≤ C.b - 2 - (C.s + C.t) / 2 + mMinus C.A C.u := by
  have hav : C.v ≤ C.a := C.ha_ge_v_of_y_lt hy
  have hb_ge : C.u + C.s ≤ C.b - 1 := by
    simp only [s]; linarith [C.hv_sub_u_ge_one]
  have hm0 : mMinus C.A (C.b - 1) = 0 :=
    C.hmMinus_zero (by linarith [C.hu_ge_one, C.hv_sub_u_ge_one, C.hab]) (by linarith [C.hb_le])
      (Or.inr (by ring_nf; exact C.h1A))
  have hboost := C.another_boost_u hm0 (by linarith [C.hb_le]) hb_ge
  rw [show C.b - (C.b - 1) = 1 by ring] at hboost
  set S := (C.A - C.A) ∩ Icc 1 (C.b - 1)
  have hSmeas : MeasurableSet S := by
    have heq : C.A - C.A = (fun xy : ℝ × ℝ => xy.1 - xy.2) '' (C.A ×ˢ C.A) := by
      ext w; simp [Set.mem_sub]
    simp only [S]
    rw [heq]
    exact (((C.hA.isCompact.prod C.hA.isCompact).image
      (continuous_fst.sub continuous_snd)).measurableSet).inter measurableSet_Icc
  have hdisj : Disjoint S C.A := C.hSF.disjoint_sub.mono_left inter_subset_left
  have hle := distFn_add_disjoint_le C.hA.measurableSet hSmeas zero_le_one
    (by simp only [s] at hb_ge; linarith [C.hu_ge_one, C.hab]) inter_subset_right hdisj
  rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hle
  have hmu0 : 0 ≤ mMinus C.A C.u := mMinus_nonneg C.hA.measure_ne_top C.u
  have hmu_le_s : mMinus C.A C.u ≤ C.s :=
    (C.hmMinus_le_t (by have := C.hu_le; simp only [y] at this; linarith [C.ha_ge_one])).trans
      C.ht_le_s
  have hcut : C.F C.b - C.F (C.b - mMinus C.A C.u) ≤ mMinus C.A C.u := by
    have h := distFn_sub_le C.hA.measurableSet (p := C.b - mMinus C.A C.u) (q := C.b)
      (by simp only [s] at hmu_le_s; linarith [C.ha_ge_one]) (by linarith)
    simp only [F]; linarith
  have hFI := C.hFI
  simp only [F] at *
  linarith

/-- Shared bound from `y < 3 + s`:
`F(x - 1) + 2 F(b + 1) ≤ x - (y + 1)/2 + m_A^-(u) + s + 2 (F(a + 1) - F(b))`. -/
theorem Fxm1_add_two_Fbp1_le (hy : C.y < 3 + C.s) :
    C.F (C.x - 1) + 2 * C.F (C.b + 1) ≤
      C.x - (C.y + 1) / 2 + mMinus C.A C.u + C.s + 2 * (C.F (C.a + 1) - C.F C.b) := by
  have h3 := C.three_F_bm1_le hy
  have hbm1_ge1 : 1 ≤ C.b - 1 := by
    have := C.ha_ge_v_of_y_lt hy
    linarith [C.hv_sub_u_ge_one, C.hu_ge_one, C.hab]
  have hdisc1 := C.hdisc_le (C.b - 1) (C.x - 1) (by linarith)
    (by linarith [C.hb_lt_x]) (by linarith)
  have htrI := distFn_translate_le C.hA.measurableSet C.hSF C.h1A
    (by linarith [C.ha_ge_one]) C.hab (by linarith [C.ha_ge_one])
  have hdisc2 := C.hdisc_le (C.b - 1) C.b (by linarith) (by linarith) (by linarith [C.hb_le])
  have hFI := C.hFI
  simp only [F, y, s] at *
  linarith

/-- Lemma 4.14: `y > 2 + s` (equivalently `b < x - 1`). -/
theorem hy_gt_two_add_s : 2 + C.s < C.y := by
  by_contra hle
  push Not at hle
  have hy3 : C.y < 3 + C.s := by linarith
  have hmain := C.Fxm1_add_two_Fbp1_le hy3
  set S₁ := C.A ∩ Icc 0 (C.y - 1)
  set S₂ := C.A ∩ Icc C.b (C.a + 1)
  have hS₁c : IsCompact S₁ := (C.hA.inter_Icc 0 (C.y - 1)).isCompact
  have hS₂c : IsCompact S₂ := (C.hA.inter_Icc C.b (C.a + 1)).isCompact
  have hS₁ne : S₁.Nonempty := ⟨1, C.h1A, zero_le_one, by linarith [C.hy_gt_two]⟩
  have hS₂ne : S₂.Nonempty := by
    have hs := C.hs_lt_one; simp only [s] at hs
    exact ⟨C.b, C.hbA, le_rfl, by linarith⟩
  have hbm := brunn_minkowski_1d hS₁c hS₂c hS₁ne hS₂ne
  have hsum_sub : S₁ + S₂ ⊆ Icc (C.b + 1) (C.x + 1) := by
    rintro _ ⟨p, ⟨hpA, _, hp2⟩, q, ⟨_, hq1, hq2⟩, rfl⟩
    have hp1 : 1 ≤ p := C.hA1 hpA
    simp only [y] at hp2; exact ⟨by linarith, by linarith⟩
  have hsum_comp : IsCompact (S₁ + S₂) := by
    have heq : S₁ + S₂ = (fun xy : ℝ × ℝ => xy.1 + xy.2) '' (S₁ ×ˢ S₂) := by
      ext w; simp [Set.mem_add]
    rw [heq]; exact (hS₁c.prod hS₂c).image (continuous_fst.add continuous_snd)
  have hsum_disj : Disjoint (S₁ + S₂) C.A :=
    C.hSF.disjoint_add.mono_left (add_subset_add inter_subset_left inter_subset_left)
  have hbm_le := distFn_add_disjoint_le_of_compact C.hA.measurableSet hsum_comp
    (by linarith [C.hb_ge_one]) (by linarith [C.hb_lt_x]) hsum_sub hsum_disj
  have hvolS₁ : volume.real S₁ = C.F (C.y - 1) := rfl
  have hvolS₂ : volume.real S₂ = C.F (C.a + 1) - C.F C.b := by
    have hs := C.hs_lt_one; simp only [s] at hs
    exact (distFn_sub_eq C.hA.measurableSet (by linarith [C.hb_ge_one]) (by linarith)).symm
  have hFx_le : C.F C.x ≤ C.F (C.b + 1) := by
    simp only [y, s] at hle
    exact distFn_mono (by linarith)
  have hmu_le : mMinus C.A C.u ≤ C.F (C.y - 1) := by
    have h1 := mMinus_le_distFn C.hA C.hA1 (z := C.u) (by linarith [C.hu_ge_one])
    have h2 : C.F C.u = C.F (C.y - 1) := C.hFym1_eq_Fu.symm
    simp only [F] at *; linarith
  have hdisc_a1 := C.hdisc_le C.a (C.a + 1) (by linarith [C.ha_ge_one]) (by linarith)
    (by linarith [C.ha_lt_xm1])
  have hFI := C.hFI
  have hH := C.hxH
  simp only [F, y, s] at *
  linarith

theorem hb_lt_xm1 : C.b < C.x - 1 := by
  have h := C.hy_gt_two_add_s
  simp only [y, s] at h; linarith

/-! ### Section 4.5: Excluding the range `y ≤ 3` -/

/-- Lemma 4.15 (`y > 3 lem`): `y > 3`. -/
theorem hy_gt_three : 3 < C.y := by
  by_contra hy3
  push Not at hy3
  have htpos : 0 < C.t := C.ht_pos
  have hy3s : C.y < 3 + C.s := by linarith [htpos, C.ht_le_s]
  by_cases hne : (C.A ∩ Icc (C.b + 1) C.x).Nonempty
  · -- Case 1: `A ∩ [b + 1, x] ≠ ∅`.
    rcases hne with ⟨z, hzA, hzb, hzx⟩
    set S := (fun w => z - w) '' (C.A ∩ Icc C.a C.b)
    have hSeq : S = (· + z) '' (Neg.neg '' (C.A ∩ Icc C.a C.b)) := by
      ext w; simp only [S, mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨-p, ⟨p, hp, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, by ring⟩
    have hSmeas : MeasurableSet S := by
      rw [hSeq]
      exact (measurableEmbedding_addRight z).measurableSet_image.mpr
        ((MeasurableEquiv.neg ℝ).measurableEmbedding.measurableSet_image.mpr
          (C.hA.measurableSet.inter measurableSet_Icc))
    have hSsub : S ⊆ Icc 1 (C.y - 1) := by
      rintro _ ⟨w, ⟨_, hw1, hw2⟩, rfl⟩
      simp only [y]; exact ⟨by linarith, by linarith⟩
    have hSdisj : Disjoint S C.A := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, ⟨hwA, _⟩, rfl⟩ hzwA
      exact C.hSF w hwA (z - w) hzwA (by ring_nf; exact hzA)
    have hSvol : volume.real S = (C.s + C.t) / 2 := by
      rw [hSeq, Measure.real, image_add_right, measure_preimage_add_right]
      have hneg : Neg.neg '' (C.A ∩ Icc C.a C.b) = Neg.neg ⁻¹' (C.A ∩ Icc C.a C.b) := by
        ext w; simp
      rw [hneg, Measure.measure_preimage_neg, ← Measure.real,
        ← distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one]) C.hab]
      exact C.hFI
    have hFu_le := distFn_add_disjoint_le C.hA.measurableSet hSmeas zero_le_one
      (by linarith [C.hy_gt_two] : 1 ≤ C.y - 1) hSsub hSdisj
    rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero, hSvol] at hFu_le
    have hFys_eq : C.F (C.y - C.s) = C.F C.u := by
      have h1 := distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hy_gt_two])
        (by linarith [C.hs_lt_one] : C.y - 1 ≤ C.y - C.s)
        (C.hgap_y.mono_right Ioo_subset_Icc_self)
      have h2 := C.hFym1_eq_Fu
      simp only [F] at *; linarith
    have hrefl := distFn_reflect_le C.hA.measurableSet C.hSF C.hxp1_mem
      (p := C.y - C.s) (q := C.y)
      (by linarith [C.hy_gt_one_add_s]) (by simp only [s]; linarith [C.hab])
      (by simp only [y]; linarith [C.ha_ge_one])
    have heq1 : C.x + 1 - C.y = C.a := by simp only [y]; ring
    have heq2 : C.x + 1 - (C.y - C.s) = C.b := by simp only [y, s]; ring
    rw [heq1, heq2] at hrefl
    have hdiff := diff_self_distFn_bound C.hA C.hSF (C.x + 1) C.y (C.x + 1)
      (by linarith [C.hy_gt_two]) (by simp only [y]; linarith [C.ha_ge_one]) le_rfl
    have heq3 : C.x + 1 - C.y = C.a := by simp only [y]; ring
    rw [heq3] at hdiff
    have hdisc_ax := C.hdisc_le C.a (C.x - 1) (by linarith [C.ha_ge_one])
      (by linarith [C.ha_lt_xm1]) (by linarith)
    have hFI := C.hFI
    have hFx1 := C.hFx1_sub_Fx
    have hH := C.hxH
    have hts := C.ht_le_s
    have hy2s := C.hy_gt_two_add_s
    have hFym1 := C.hFym1_eq_Fu
    simp only [F, t, y] at *
    linarith
  · -- Case 2: `A ∩ [b + 1, x] = ∅`.
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hFx_eq : C.F C.x = C.F (C.b + 1) :=
      distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hb_ge_one])
        (by linarith [C.hb_lt_xm1])
        ((Set.disjoint_iff_inter_eq_empty.mpr hne).mono_right Ioo_subset_Icc_self)
    have hmain := C.Fxm1_add_two_Fbp1_le hy3s
    set S₁ := C.A ∩ Icc 0 (C.y - 1)
    set S₂ := C.A ∩ Icc (C.x - 1) (C.a + 1)
    have hS₁c : IsCompact S₁ := (C.hA.inter_Icc 0 (C.y - 1)).isCompact
    have hS₂c : IsCompact S₂ := (C.hA.inter_Icc (C.x - 1) (C.a + 1)).isCompact
    have hS₁ne : S₁.Nonempty := ⟨1, C.h1A, zero_le_one, by linarith [C.hy_gt_two]⟩
    have hS₂ne : S₂.Nonempty :=
      ⟨C.x - 1, C.hxm1_mem, le_rfl, by simp only [y] at hy3; linarith⟩
    have hbm := brunn_minkowski_1d hS₁c hS₂c hS₁ne hS₂ne
    have hsum_sub : S₁ + S₂ ⊆ Icc C.x (C.x + 1) := by
      rintro _ ⟨p, ⟨hpA, _, hp2⟩, q, ⟨_, hq1, hq2⟩, rfl⟩
      have hp1 : 1 ≤ p := C.hA1 hpA
      simp only [y] at hp2; exact ⟨by linarith, by linarith⟩
    have hsum_comp : IsCompact (S₁ + S₂) := by
      have heq : S₁ + S₂ = (fun xy : ℝ × ℝ => xy.1 + xy.2) '' (S₁ ×ˢ S₂) := by
        ext w; simp [Set.mem_add]
      rw [heq]; exact (hS₁c.prod hS₂c).image (continuous_fst.add continuous_snd)
    have hsum_disj : Disjoint (S₁ + S₂) C.A :=
      C.hSF.disjoint_add.mono_left (add_subset_add inter_subset_left inter_subset_left)
    have hbm_le := distFn_add_disjoint_le_of_compact C.hA.measurableSet hsum_comp
      (by linarith [C.hx1]) (by linarith) hsum_sub hsum_disj
    have hvolS₁ : volume.real S₁ = C.F (C.y - 1) := rfl
    have hvolS₂ : volume.real S₂ = C.F (C.a + 1) - C.F (C.x - 1) :=
      (distFn_sub_eq C.hA.measurableSet (by linarith [C.hx1])
        (by simp only [y] at hy3; linarith)).symm
    have hmu_le : mMinus C.A C.u ≤ C.F (C.y - 1) := by
      have h1 := mMinus_le_distFn C.hA C.hA1 (z := C.u) (by linarith [C.hu_ge_one])
      have h2 : C.F C.u = C.F (C.y - 1) := C.hFym1_eq_Fu.symm
      simp only [F] at *; linarith
    have hdisc_a1 := C.hdisc_le C.a (C.a + 1) (by linarith [C.ha_ge_one]) (by linarith)
      (by linarith [C.ha_lt_xm1])
    have hdisc_ax := C.hdisc_le C.a (C.x - 1) (by linarith [C.ha_ge_one])
      (by linarith [C.ha_lt_xm1]) (by linarith)
    have hFI := C.hFI
    have hH := C.hxH
    simp only [F, y, s] at *
    linarith

/-! ### Section 4.6: A gap around `x` and the inequality `t > 1/2` -/

/-- Lemma 4.16: `a > 2`. -/
theorem ha_gt_two : 2 < C.a := by
  by_contra ha2
  push Not at ha2
  have hbu : C.b ≤ C.u := by
    rcases C.ha_ge_v_or_hb_le_u with hav | hbu
    · linarith [C.hv_ge, C.hy_gt_three]
    · exact hbu
  have hy_gt_a : C.a < C.y := by linarith [C.hy_gt_three]
  have hm0 : mMinus C.A C.y = 0 :=
    C.hmMinus_zero (by linarith [C.hy_gt_three]) (by simp only [y]; linarith [C.ha_ge_one])
      (Or.inl (by rw [show C.a + C.y = C.x + 1 by simp only [y]; ring]; exact C.hxp1_mem))
  have hms := minterv_sum C.hA C.hab C.hIsub C.haA C.hmax (by linarith [C.ha_ge_one])
    hy_gt_a.le (by simp only [y]; linarith [C.ha_ge_one])
  rw [hm0, add_zero, show C.a + C.a = 2 * C.a by ring,
    show C.a + C.y = C.x + 1 by simp only [y]; ring,
    ← distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one]) hy_gt_a.le] at hms
  set S := (C.A + C.A) ∩ Icc (2 * C.a) (C.x + 1)
  have hSmeas : MeasurableSet S := by
    have heq : C.A + C.A = (fun xy : ℝ × ℝ => xy.1 + xy.2) '' (C.A ×ˢ C.A) := by
      ext w; simp [Set.mem_add]
    simp only [S]; rw [heq]
    exact (((C.hA.isCompact.prod C.hA.isCompact).image
      (continuous_fst.add continuous_snd)).measurableSet).inter measurableSet_Icc
  have hSdisj : Disjoint S C.A := C.hSF.disjoint_add.mono_left inter_subset_left
  have hle1 := distFn_add_disjoint_le C.hA.measurableSet hSmeas (by linarith [C.ha_ge_one])
    (by simp only [y] at hy_gt_a; linarith) inter_subset_right hSdisj
  have hrefl := distFn_reflect_le C.hA.measurableSet C.hSF C.hxp1_mem zero_le_one C.ha_ge_one
    (by linarith [C.ha_lt_xm1])
  rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero,
    show C.x + 1 - 1 = C.x by ring, show C.x + 1 - C.a = C.y by simp only [y]] at hrefl
  have hFxm1_le : C.F (C.x - 1) ≤ C.F C.y := distFn_mono (by simp only [y]; linarith)
  have hlen2 : C.F (2 * C.a) - C.F C.a ≤ 1 :=
    distFn_sub_le_one_of_len_le_two C.hA.measurableSet C.hSF C.h1A
      (by linarith [C.ha_ge_one]) (by linarith [C.ha_ge_one]) (by linarith)
  have hdisc1b := C.hdisc_le 1 C.b zero_le_one C.hb_ge_one C.hb_le
  rw [show C.F 1 = 0 from distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hdisc1b
  have hFI := C.hFI
  have hH := C.hxH
  simp only [F, y, s] at *
  linarith

/-- Equation (diff eq): `2 (F(x - 1) - F(y)) + F(a - 2) ≤ a - 2 + t`. -/
theorem hdiff_eq : 2 * (C.F (C.x - 1) - C.F C.y) + C.F (C.a - 2) ≤ C.a - 2 + C.t := by
  have h := diff_self_distFn_bound C.hA C.hSF (C.x + 1) C.y (C.x - 1)
    (by linarith [C.hy_gt_three]) (by simp only [y]; linarith [C.ha_gt_two]) (by linarith)
  rw [show C.x - 1 - C.y = C.a - 2 by simp only [y]; ring] at h
  exact h

/-- Equation (alt diff eq): `2 (F(x + 1) - F(y)) + F(a) ≤ a + t`. -/
theorem halt_diff_eq : 2 * (C.F (C.x + 1) - C.F C.y) + C.F C.a ≤ C.a + C.t := by
  have h := diff_self_distFn_bound C.hA C.hSF (C.x + 1) C.y (C.x + 1)
    (by linarith [C.hy_gt_three]) (by simp only [y]; linarith [C.ha_ge_one]) le_rfl
  rw [show C.x + 1 - C.y = C.a by simp only [y]; ring] at h
  exact h

/-- Surplus `g = y - 3 - 2 F(y - 2) - (F(x - 1) - F(a + 1))`. -/
noncomputable def g : ℝ :=
  C.y - 3 - 2 * C.F (C.y - 2) - (C.F (C.x - 1) - C.F (C.a + 1))

theorem hg_nonneg : 0 ≤ C.g := by
  have hm0 : mMinus C.A (C.y - 2) = 0 :=
    C.hmMinus_zero (by linarith [C.hy_gt_three])
      (by simp only [y]; linarith [C.ha_gt_two])
      (Or.inl (by rw [show C.a + (C.y - 2) = C.x - 1 by simp only [y]; ring]; exact C.hxm1_mem))
  have hms := minterv_sum C.hA C.hab C.hIsub C.haA C.hmax zero_le_one
    (by linarith [C.hy_gt_three] : 1 ≤ C.y - 2) (by simp only [y]; linarith [C.ha_gt_two])
  rw [hm0, add_zero, show C.a + (C.y - 2) = C.x - 1 by simp only [y]; ring,
    ← distFn_sub_eq C.hA.measurableSet zero_le_one (by linarith [C.hy_gt_three]),
    distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hms
  set S := (C.A + C.A) ∩ Icc (C.a + 1) (C.x - 1)
  have hSmeas : MeasurableSet S := by
    have heq : C.A + C.A = (fun xy : ℝ × ℝ => xy.1 + xy.2) '' (C.A ×ˢ C.A) := by
      ext w; simp [Set.mem_add]
    simp only [S]; rw [heq]
    exact (((C.hA.isCompact.prod C.hA.isCompact).image
      (continuous_fst.add continuous_snd)).measurableSet).inter measurableSet_Icc
  have hSdisj : Disjoint S C.A := C.hSF.disjoint_add.mono_left inter_subset_left
  have hax : C.a + 1 ≤ C.x - 1 := by
    have hy := C.hy_gt_three; simp only [y] at hy; linarith
  have hle := distFn_add_disjoint_le C.hA.measurableSet hSmeas (by linarith [C.ha_ge_one])
    hax inter_subset_right hSdisj
  simp only [g, F, y] at *
  linarith

/-- Lower bound `F(y) - F(y - 2) > 5/4 * (1 - t) + g / 2`. -/
theorem hFy_sub_Fym2_gt : 5 / 4 * (1 - C.t) + C.g / 2 < C.F C.y - C.F (C.y - 2) := by
  have halt := C.halt_diff_eq
  have hdisc := C.hdisc_le C.a (C.a + 1) (by linarith [C.ha_ge_one]) (by linarith)
    (by linarith [C.ha_lt_xm1])
  have hH := C.hxH
  have hFx1 := C.hFx1_sub_Fx
  simp only [g, y] at *
  linarith

/-- `u > y - 2`. -/
theorem hu_gt_ym2 : C.y - 2 < C.u := by
  by_contra hle
  push Not at hle
  have hdisj : Disjoint C.A (Ioo (C.y - 2) (C.y - 1)) :=
    C.hdisj_uv.mono_right (Ioo_subset_Ioo hle C.hv_ge)
  have h1 : C.F (C.y - 1) = C.F (C.y - 2) :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hy_gt_three])
      (by linarith) hdisj
  have h2 : C.F (C.y - C.s) = C.F (C.y - 1) :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hy_gt_three])
      (by linarith [C.hs_lt_one]) (C.hgap_y.mono_right Ioo_subset_Icc_self)
  have hrefl := distFn_reflect_le C.hA.measurableSet C.hSF C.hxp1_mem
    (p := C.y - C.s) (q := C.y)
    (by linarith [C.hy_gt_three, C.hs_lt_one]) (by simp only [s]; linarith [C.hab])
    (by simp only [y]; linarith [C.ha_ge_one])
  rw [show C.x + 1 - C.y = C.a by simp only [y]; ring,
    show C.x + 1 - (C.y - C.s) = C.b by simp only [y, s]; ring] at hrefl
  have hFI := C.hFI
  have hFy := C.hFy_sub_Fym2_gt
  have hg := C.hg_nonneg
  have hs := C.hs_lt_one
  have ht := C.ht_lt_one
  simp only [F] at *
  linarith

/-- Lemma 4.17: `A` is disjoint from `[u + b - 1, x]`. -/
theorem hgap_x : Disjoint C.A (Icc (C.u + C.b - 1) C.x) := by
  rw [Set.disjoint_left]
  intro z hzA hzI
  have hzb : C.u - 1 ≤ z - C.b := by linarith [hzI.1]
  have hza : z - C.a ≤ C.y - 1 := by simp only [y]; linarith [hzI.2]
  set p := min (z - C.b) (C.y - 2)
  have hI'sub1 : Icc (z - C.b) (z - C.a) ⊆ Icc p (p + 1) := by
    refine Icc_subset_Icc (min_le_left _ _) ?_
    simp only [p]
    rcases le_total (z - C.b) (C.y - 2) with h | h
    · rw [min_eq_left h]; have hs := C.hs_lt_one; simp only [s] at hs; linarith
    · rw [min_eq_right h]; linarith
  have hI'sub2 : Icc (C.y - 2) C.u ⊆ Icc p (p + 1) := by
    refine Icc_subset_Icc (min_le_right _ _) ?_
    simp only [p]
    rcases le_total (z - C.b) (C.y - 2) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [C.hu_le]
  set S := (fun w => z - w) '' (C.A ∩ Icc C.a C.b)
  have hSeq : S = (· + z) '' (Neg.neg '' (C.A ∩ Icc C.a C.b)) := by
    ext w; simp only [S, mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨-r, ⟨r, hr, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, by ring⟩
  have hSmeas : MeasurableSet S := by
    rw [hSeq]
    exact (measurableEmbedding_addRight z).measurableSet_image.mpr
      ((MeasurableEquiv.neg ℝ).measurableEmbedding.measurableSet_image.mpr
        (C.hA.measurableSet.inter measurableSet_Icc))
  have hSsub : S ⊆ Icc p (p + 1) := by
    refine (fun w hw => hI'sub1 ?_)
    rcases hw with ⟨r, ⟨_, hr1, hr2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  have hSdisj : Disjoint S C.A := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, ⟨hrA, _⟩, rfl⟩ hzrA
    exact C.hSF r hrA (z - r) hzrA (by ring_nf; exact hzA)
  have hSvol : volume.real S = (C.s + C.t) / 2 := by
    rw [hSeq, Measure.real, image_add_right, measure_preimage_add_right]
    have hneg : Neg.neg '' (C.A ∩ Icc C.a C.b) = Neg.neg ⁻¹' (C.A ∩ Icc C.a C.b) := by
      ext w; simp
    rw [hneg, Measure.measure_preimage_neg, ← Measure.real,
      ← distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one]) C.hab]
    exact C.hFI
  have hp0 : 0 ≤ p := le_min (by linarith [C.hu_ge_one]) (by linarith [C.hy_gt_three])
  have hle1 := distFn_add_disjoint_le C.hA.measurableSet hSmeas hp0 (by linarith) hSsub hSdisj
  have hAmono : C.F C.u - C.F (C.y - 2) ≤ C.F (p + 1) - C.F p := by
    rw [F, F, F, F, distFn_sub_eq C.hA.measurableSet (by linarith [C.hy_gt_three]) C.hu_gt_ym2.le,
      distFn_sub_eq C.hA.measurableSet hp0 (by linarith)]
    exact measureReal_mono (inter_subset_inter_right C.A hI'sub2)
      (lt_of_le_of_lt (measure_mono inter_subset_right)
        (isCompact_Icc.measure_lt_top (μ := volume))).ne
  have hFys_eq : C.F (C.y - C.s) = C.F C.u := by
    have h1 := distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hy_gt_three])
      (by linarith [C.hs_lt_one] : C.y - 1 ≤ C.y - C.s)
      (C.hgap_y.mono_right Ioo_subset_Icc_self)
    have h2 := C.hFym1_eq_Fu
    simp only [F] at *; linarith
  have hrefl := distFn_reflect_le C.hA.measurableSet C.hSF C.hxp1_mem
    (p := C.y - C.s) (q := C.y)
    (by linarith [C.hy_gt_three, C.hs_lt_one]) (by simp only [s]; linarith [C.hab])
    (by simp only [y]; linarith [C.ha_ge_one])
  rw [show C.x + 1 - C.y = C.a by simp only [y]; ring,
    show C.x + 1 - (C.y - C.s) = C.b by simp only [y, s]; ring] at hrefl
  have hFI := C.hFI
  have hFy := C.hFy_sub_Fym2_gt
  have hg := C.hg_nonneg
  have ht := C.ht_lt_one
  simp only [F] at *
  linarith

noncomputable def u' : ℝ := sSup (C.A ∩ Iic C.x)
noncomputable def v' : ℝ := sInf (C.A ∩ Ici C.x)

theorem hu'_mem : C.u' ∈ C.A ∧ C.u' ≤ C.x := by
  have hcomp : IsCompact (C.A ∩ Iic C.x) := C.hA.isCompact.inter_right isClosed_Iic
  have hle : C.x - 1 ≤ C.x := by linarith
  exact hcomp.sSup_mem ⟨C.x - 1, C.hxm1_mem, hle⟩

theorem hu'A : C.u' ∈ C.A := C.hu'_mem.1
theorem hu'_le : C.u' ≤ C.x := C.hu'_mem.2

theorem hu'_ge_xm1 : C.x - 1 ≤ C.u' := by
  have hbdd : BddAbove (C.A ∩ Iic C.x) := (C.hA.isCompact.inter_right isClosed_Iic).bddAbove
  have hle : C.x - 1 ≤ C.x := by linarith
  exact le_csSup hbdd ⟨C.hxm1_mem, hle⟩

theorem hu'_lt_ubm1 : C.u' < C.u + C.b - 1 := by
  by_contra hge
  push Not at hge
  exact Set.disjoint_left.mp C.hgap_x C.hu'A ⟨hge, C.hu'_le⟩

theorem hv'_mem : C.v' ∈ C.A ∧ C.x ≤ C.v' := by
  have hcomp : IsCompact (C.A ∩ Ici C.x) := C.hA.isCompact.inter_right isClosed_Ici
  have hle : C.x ≤ C.x + 1 := by linarith
  exact hcomp.sInf_mem ⟨C.x + 1, C.hxp1_mem, hle⟩

theorem hv'A : C.v' ∈ C.A := C.hv'_mem.1
theorem hv'_ge : C.x ≤ C.v' := C.hv'_mem.2

theorem hv'_le_xp1 : C.v' ≤ C.x + 1 := by
  have hbdd : BddBelow (C.A ∩ Ici C.x) := (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
  have hle : C.x ≤ C.x + 1 := by linarith
  exact csInf_le hbdd ⟨C.hxp1_mem, hle⟩

theorem hv'_gt_x : C.x < C.v' := by
  rcases eq_or_lt_of_le C.hv'_ge with heq | hlt
  · exfalso
    have hmem : C.x ∈ Icc (C.u + C.b - 1) C.x := by
      have h1 := C.hu_le; have hs := C.hs_lt_one; simp only [y, s] at h1 hs
      exact ⟨by linarith, le_rfl⟩
    exact Set.disjoint_left.mp C.hgap_x (heq ▸ C.hv'A) hmem
  · exact hlt

theorem hdisj_u'v' : Disjoint C.A (Ioo C.u' C.v') := by
  rw [Set.disjoint_left]
  intro r hrA ⟨hr1, hr2⟩
  rcases le_or_gt r C.x with hle | hgt
  · have hbdd : BddAbove (C.A ∩ Iic C.x) := (C.hA.isCompact.inter_right isClosed_Iic).bddAbove
    have h := le_csSup hbdd ⟨hrA, hle⟩
    change r ≤ C.u' at h; linarith
  · have hbdd : BddBelow (C.A ∩ Ici C.x) := (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
    have h := csInf_le hbdd ⟨hrA, hgt.le⟩
    change C.v' ≤ r at h; linarith

theorem hFv'_eq_Fu' : C.F C.v' = C.F C.u' :=
  distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hx1, C.hu'_ge_xm1])
    (le_trans C.hu'_le C.hv'_ge) C.hdisj_u'v'

theorem hFx_eq_Fu' : C.F C.x = C.F C.u' :=
  distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hx1, C.hu'_ge_xm1])
    C.hu'_le (C.hdisj_u'v'.mono_right (Ioo_subset_Ioo_right C.hv'_ge))

/-- Lemma 4.18: `v' ≥ u' + 1`. -/
theorem hv'_sub_u'_ge_one : 1 ≤ C.v' - C.u' := by
  by_contra hlt
  push Not at hlt
  have hv'_lt : C.v' < C.u + C.b := by linarith [C.hu'_lt_ubm1]
  have h1a : C.a ≤ C.v' - C.u := by
    have := C.hu_le; simp only [y] at this; linarith [C.hv'_ge]
  have h1b : C.v' - C.u < C.b := by linarith
  set S₁ := (fun w => C.u' - w) '' (C.A ∩ Icc C.a C.b)
  set S₂ := (fun w => C.v' - w) '' (C.A ∩ Icc (C.v' - C.u) C.b)
  set I₁ := Icc (C.u' - C.b) (C.u' - C.a)
  set I₂ := Icc (C.v' - C.b) C.u
  have hdisjS : Disjoint (S₁ ∪ S₂) C.A := by
    rw [Set.disjoint_left]
    rintro _ (⟨w, ⟨hwA, _⟩, rfl⟩ | ⟨w, ⟨hwA, _⟩, rfl⟩) hA'
    · exact C.hSF w hwA (C.u' - w) hA' (by ring_nf; exact C.hu'A)
    · exact C.hSF w hwA (C.v' - w) hA' (by ring_nf; exact C.hv'A)
  have hcover : Icc (C.y - 2) C.u \ (I₁ ∪ I₂) ⊆ Icc (C.u' - C.a) (C.v' - C.b) := by
    intro w ⟨hwI, hwnot⟩
    simp only [I₁, I₂, mem_union, mem_Icc, not_or, not_and_or, not_le] at hwnot
    have hlow : C.u' - C.b < C.y - 2 := by
      have := C.hu'_lt_ubm1; linarith [C.hu_le]
    have hhigh1 : C.y - 2 ≤ C.u' - C.a := by simp only [y]; linarith [C.hu'_ge_xm1]
    rcases hwnot.1 with h1 | h2
    · linarith [hwI.1]
    · rcases hwnot.2 with h3 | h4
      · exact ⟨h2.le, h3.le⟩
      · linarith [hwI.2]
  have hsub : C.A ∩ Icc (C.y - 2) C.u ⊆
      Icc (C.u' - C.a) (C.v' - C.b) ∪ (I₁ \ S₁) ∪ (I₂ \ S₂) := by
    intro w ⟨hwA, hwI⟩
    by_cases h1 : w ∈ I₁
    · exact Or.inl (Or.inr ⟨h1, fun hwS => Set.disjoint_left.mp hdisjS (Or.inl hwS) hwA⟩)
    · by_cases h2 : w ∈ I₂
      · exact Or.inr ⟨h2, fun hwS => Set.disjoint_left.mp hdisjS (Or.inr hwS) hwA⟩
      · exact Or.inl (Or.inl (hcover ⟨hwI, by simp [I₁, I₂, h1, h2]⟩))
  have hvol_refl : ∀ (c p q : ℝ), 0 ≤ p → p ≤ q →
      MeasurableSet ((fun w => c - w) '' (C.A ∩ Icc p q)) ∧
      volume.real ((fun w => c - w) '' (C.A ∩ Icc p q)) = C.F q - C.F p := by
    intro c p q hp hpq
    have heq : (fun w => c - w) '' (C.A ∩ Icc p q) =
        (· + c) '' (Neg.neg '' (C.A ∩ Icc p q)) := by
      ext w; simp only [mem_image]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨-r, ⟨r, hr, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, by ring⟩
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact (measurableEmbedding_addRight c).measurableSet_image.mpr
        ((MeasurableEquiv.neg ℝ).measurableEmbedding.measurableSet_image.mpr
          (C.hA.measurableSet.inter measurableSet_Icc))
    · rw [heq, Measure.real, image_add_right, measure_preimage_add_right]
      have hneg : Neg.neg '' (C.A ∩ Icc p q) = Neg.neg ⁻¹' (C.A ∩ Icc p q) := by ext w; simp
      rw [hneg, Measure.measure_preimage_neg, ← Measure.real,
        ← distFn_sub_eq C.hA.measurableSet hp hpq]; rfl
  rcases hvol_refl C.u' C.a C.b (by linarith [C.ha_ge_one]) C.hab with ⟨hS₁m, hS₁v⟩
  rcases hvol_refl C.v' (C.v' - C.u) C.b (by linarith [C.ha_ge_one]) h1b.le with
    ⟨hS₂m, hS₂v⟩
  have hI₁_diff : volume.real (I₁ \ S₁) = (C.s - C.t) / 2 := by
    have hS₁sub : S₁ ⊆ I₁ := by
      rintro _ ⟨w, ⟨_, hw1, hw2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    have hfin : volume I₁ ≠ ⊤ := (isCompact_Icc.measure_lt_top (μ := volume)).ne
    rw [measureReal_sdiff (μ := volume) hS₁sub hS₁m hfin,
      Real.volume_real_Icc_of_le (by linarith [C.hab]), hS₁v]
    have := C.hFI; simp only [s] at *; linarith
  have hI₂_diff :
      volume.real (I₂ \ S₂) = (C.b - (C.v' - C.u)) - (C.F C.b - C.F (C.v' - C.u)) := by
    have hS₂sub : S₂ ⊆ I₂ := by
      rintro _ ⟨w, ⟨_, hw1, hw2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    have hfin : volume I₂ ≠ ⊤ := (isCompact_Icc.measure_lt_top (μ := volume)).ne
    rw [measureReal_sdiff (μ := volume) hS₂sub hS₂m hfin,
      Real.volume_real_Icc_of_le (by linarith), hS₂v]
    ring
  have hfin_rhs :
      volume (Icc (C.u' - C.a) (C.v' - C.b) ∪ (I₁ \ S₁) ∪ (I₂ \ S₂)) ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_union_le _ _) ?_).ne
    refine ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (measure_union_le _ _) ?_,
      lt_of_le_of_lt (measure_mono sdiff_subset) (isCompact_Icc.measure_lt_top (μ := volume))⟩
    exact ENNReal.add_lt_top.mpr ⟨isCompact_Icc.measure_lt_top (μ := volume),
      lt_of_le_of_lt (measure_mono sdiff_subset) (isCompact_Icc.measure_lt_top (μ := volume))⟩
  have hle_tot : C.F C.u - C.F (C.y - 2) ≤
      volume.real (Icc (C.u' - C.a) (C.v' - C.b)) + volume.real (I₁ \ S₁) +
        volume.real (I₂ \ S₂) := by
    have h1 := measureReal_mono hsub hfin_rhs
    have h2 := measureReal_union_le (μ := volume)
      (Icc (C.u' - C.a) (C.v' - C.b) ∪ (I₁ \ S₁)) (I₂ \ S₂)
    have h3 := measureReal_union_le (μ := volume) (Icc (C.u' - C.a) (C.v' - C.b)) (I₁ \ S₁)
    rw [← distFn_sub_eq C.hA.measurableSet (by linarith [C.hy_gt_three]) C.hu_gt_ym2.le] at h1
    simp only [F]; linarith
  have hvol_gap : volume.real (Icc (C.u' - C.a) (C.v' - C.b)) ≤ 1 - C.s := by
    by_cases hle' : C.u' - C.a ≤ C.v' - C.b
    · rw [Real.volume_real_Icc_of_le hle']; simp only [s]; linarith
    · rw [Icc_eq_empty hle', measureReal_empty]; linarith [C.hs_lt_one]
  -- Now bound `(F(y) - F(u)) + volume.real (I₂ \ S₂) ≤ (s - t) / 2`.
  have htail : (C.F C.y - C.F C.u) + volume.real (I₂ \ S₂) ≤ (C.s - C.t) / 2 := by
    by_cases hvy : C.y ≤ C.v
    · have hFy_eq : C.F C.y = C.F C.u :=
        distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu_ge_one])
          (by linarith [C.hu_le]) (C.hdisj_uv.mono_right (Ioo_subset_Ioo_right hvy))
      have hsubI : C.F (C.v' - C.u) - C.F C.a ≤ (C.v' - C.u) - C.a :=
        distFn_sub_le C.hA.measurableSet (by linarith [C.ha_ge_one]) h1a
      have hFI := C.hFI
      simp only [s] at *
      linarith
    · push Not at hvy
      have hrefl := distFn_reflect_le C.hA.measurableSet C.hSF C.hxp1_mem
        (p := C.v) (q := C.y)
        (by linarith [C.hv_ge, C.hy_gt_three]) hvy.le (by simp only [y]; linarith [C.ha_ge_one])
      rw [show C.x + 1 - C.y = C.a by simp only [y]; ring,
        show C.x + 1 - C.v = C.a + C.y - C.v by simp only [y]; ring] at hrefl
      have hdisj_mid : C.a + C.y - C.v ≤ C.v' - C.u := by
        simp only [y]; linarith [C.hv_sub_u_ge_one, C.hv'_ge]
      have hmid_le : C.F (C.v' - C.u) - C.F (C.a + C.y - C.v) ≤
          (C.v' - C.u) - (C.a + C.y - C.v) :=
        distFn_sub_le C.hA.measurableSet (by linarith [C.ha_ge_one]) hdisj_mid
      have hFI := C.hFI
      have hFv := C.hFv_eq_Fu
      simp only [F, s] at *
      linarith
  have hFy := C.hFy_sub_Fym2_gt
  have hg := C.hg_nonneg
  have ht := C.ht_lt_one
  linarith

/-- Corollary 4.19 (`rough t bound`): `t > 1 / 2`. -/
theorem ht_gt_half : 1 / 2 < C.t := by
  have hu'_ge1 : 1 ≤ C.u' := C.hA1 C.hu'A
  have hdiff := diff_self_distFn_bound C.hA C.hSF (C.x + 1) 1 C.u' zero_le_one hu'_ge1
    (by linarith [C.hu'_le])
  rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hdiff
  have hdisc1 := C.hdisc_le C.v' (C.x + 1) (by linarith [C.hv'_ge, C.hx1]) C.hv'_le_xp1 le_rfl
  have hdisc2 := C.hdisc_le (C.u' - 1) (C.x - 1) (by linarith) (by linarith [C.hu'_le])
    (by linarith)
  have hFx := C.hFx_eq_Fu'
  have hFv := C.hFv'_eq_Fu'
  have hv1 := C.hv'_sub_u'_ge_one
  have hH := C.hxH
  simp only [F, t] at *
  linarith

/-! ### Section 4.7: Reducing to the range `3 < y < 3 + s` -/

/-- Equation (three Fxminus estimate). -/
theorem hthree_Fxm1 :
    3 * C.F (C.x - 1) ≤
      C.x - 4 + C.s + 2 * (C.F (C.y - 1) - C.F (C.y - 2)) +
        C.F (C.a + 1) - C.F (C.a - 2) - C.g := by
  have hFys_eq : C.F (C.y - C.s) = C.F (C.y - 1) :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hy_gt_three])
      (by linarith [C.hs_lt_one]) (C.hgap_y.mono_right Ioo_subset_Icc_self)
  have hrefl := distFn_reflect_le C.hA.measurableSet C.hSF C.hxp1_mem
    (p := C.y - C.s) (q := C.y)
    (by linarith [C.hy_gt_three, C.hs_lt_one]) (by simp only [s]; linarith [C.hab])
    (by simp only [y]; linarith [C.ha_ge_one])
  rw [show C.x + 1 - C.y = C.a by simp only [y]; ring,
    show C.x + 1 - (C.y - C.s) = C.b by simp only [y, s]; ring] at hrefl
  have hdiff := C.hdiff_eq
  have hFI := C.hFI
  simp only [g, F, y] at *
  linarith

/-- Equation (x interval mass estimate):
`F(x + 1) - F(x - 1) ≤ 2 - s - (F(y) - F(y - 2)) - (F(a + 1) - F(b))`. -/
theorem hx_interval_mass :
    C.F (C.x + 1) - C.F (C.x - 1) ≤
      2 - C.s - (C.F C.y - C.F (C.y - 2)) - (C.F (C.a + 1) - C.F C.b) := by
  -- Piece 1: `(A ∩ [y - 2, u' - a]) + a ⊆ [x - 1, u']`.
  have hu'a_ge : C.y - 2 ≤ C.u' - C.a := by simp only [y]; linarith [C.hu'_ge_xm1]
  have hu'a_le : C.u' - C.a ≤ C.u := by
    have h := C.hu'_lt_ubm1; have hs := C.hs_lt_one; simp only [s] at hs; linarith
  have h1 := distFn_translate_le C.hA.measurableSet C.hSF C.haA
    (by linarith [C.hy_gt_three]) hu'a_ge (by linarith [C.hy_gt_three, C.ha_ge_one])
  rw [show C.y - 2 + C.a = C.x - 1 by simp only [y]; ring,
    show C.u' - C.a + C.a = C.u' by ring] at h1
  -- Piece 2: `(A ∩ [u' - a, u]) + (A ∩ [b, a + 1]) ⊆ [u' + s, u + a + 1]`.
  set S₁ := C.A ∩ Icc (C.u' - C.a) C.u
  set S₂ := C.A ∩ Icc C.b (C.a + 1)
  have hS₁c : IsCompact S₁ := (C.hA.inter_Icc (C.u' - C.a) C.u).isCompact
  have hS₂c : IsCompact S₂ := (C.hA.inter_Icc C.b (C.a + 1)).isCompact
  have hS₁ne : S₁.Nonempty := ⟨C.u, C.huA, hu'a_le, le_rfl⟩
  have hS₂ne : S₂.Nonempty := by
    have hs := C.hs_lt_one; simp only [s] at hs
    exact ⟨C.b, C.hbA, le_rfl, by linarith⟩
  have hbm := brunn_minkowski_1d hS₁c hS₂c hS₁ne hS₂ne
  have hsum_comp : IsCompact (S₁ + S₂) := by
    have heq : S₁ + S₂ = (fun xy : ℝ × ℝ => xy.1 + xy.2) '' (S₁ ×ˢ S₂) := by
      ext w; simp [Set.mem_add]
    rw [heq]; exact (hS₁c.prod hS₂c).image (continuous_fst.add continuous_snd)
  have hsum_sub : S₁ + S₂ ⊆ Icc (C.u' + C.s) (C.u + C.a + 1) := by
    rintro _ ⟨p, ⟨_, hp1, hp2⟩, q, ⟨_, hq1, hq2⟩, rfl⟩
    simp only [s]; exact ⟨by linarith, by linarith⟩
  have hsum_disj : Disjoint (S₁ + S₂) C.A :=
    C.hSF.disjoint_add.mono_left (add_subset_add inter_subset_left inter_subset_left)
  have hs0 : 0 ≤ C.s := by simp only [s]; linarith [C.hab]
  have h2 := distFn_add_disjoint_le_of_compact C.hA.measurableSet hsum_comp
    (by linarith [C.hu'_ge_xm1, C.hx1])
    (by have := C.hu'_lt_ubm1; have hs := C.hs_lt_one; simp only [s] at hs ⊢; linarith)
    hsum_sub hsum_disj
  have hvolS₁ : volume.real S₁ = C.F C.u - C.F (C.u' - C.a) :=
    (distFn_sub_eq C.hA.measurableSet (by linarith [C.hy_gt_three]) hu'a_le).symm
  have hvolS₂ : volume.real S₂ = C.F (C.a + 1) - C.F C.b := by
    have hs := C.hs_lt_one; simp only [s] at hs
    exact (distFn_sub_eq C.hA.measurableSet (by linarith [C.hb_ge_one]) (by linarith)).symm
  -- Gap `[u', u' + s]` has zero mass of `A`.
  have hgap_u's : C.F (C.u' + C.s) = C.F C.u' :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu'_ge_xm1, C.hx1]) (by linarith)
      (C.hdisj_u'v'.mono_right (Ioo_subset_Ioo_right
        (by linarith [C.hv'_sub_u'_ge_one, C.hs_lt_one])))
  -- Piece 3: either `v ≤ y` or `v > y`.
  by_cases hvy : C.v ≤ C.y
  · have h3 := distFn_translate_le C.hA.measurableSet C.hSF C.haA
      (by linarith [C.hv_ge, C.hy_gt_three]) hvy (by linarith [C.hv_ge, C.hy_gt_three, C.ha_ge_one])
    rw [show C.y + C.a = C.x + 1 by simp only [y]; ring] at h3
    have hmid : C.F (C.v + C.a) - C.F (C.u + C.a + 1) ≤ (C.v + C.a) - (C.u + C.a + 1) :=
      distFn_sub_le C.hA.measurableSet (by linarith [C.hu_ge_one, C.ha_ge_one])
        (by linarith [C.hv_sub_u_ge_one])
    have hFv := C.hFv_eq_Fu
    simp only [F, y] at *
    linarith
  · push Not at hvy
    have hFy_eq : C.F C.y = C.F C.u :=
      distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu_ge_one])
        (by linarith [C.hu_le]) (C.hdisj_uv.mono_right (Ioo_subset_Ioo_right hvy.le))
    have hrem : C.F (C.x + 1) - C.F (C.u + C.a + 1) ≤ (C.x + 1) - (C.u + C.a + 1) :=
      distFn_sub_le C.hA.measurableSet (by linarith [C.hu_ge_one, C.ha_ge_one])
        (by have := C.hu_le; simp only [y] at this; linarith)
    simp only [F, y] at *
    linarith

/-- Equation (boost and interval around a): `1 - t + g + (s - t) / 2 < F(a) - F(a - 2)`. -/
theorem hboost_around_a : 1 - C.t + C.g + (C.s - C.t) / 2 < C.F C.a - C.F (C.a - 2) := by
  have h3 := C.hthree_Fxm1
  have hx := C.hx_interval_mass
  have hFym1_le : C.F (C.y - 1) ≤ C.F C.y := distFn_mono (by linarith)
  have hFb_le : C.F C.b ≤ C.F (C.a + 1) := by
    have hs := C.hs_lt_one; simp only [s] at hs; exact distFn_mono (by linarith)
  have hFI := C.hFI
  have hH := C.hxH
  have hFx1 := C.hFx1_sub_Fx
  linarith

/-- Lemma 4.20: `A ∩ [a - 2, a - 1] ≠ ∅`. -/
theorem hA_inter_am2_am1_nonempty : (C.A ∩ Icc (C.a - 2) (C.a - 1)).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : C.F (C.a - 1) = C.F (C.a - 2) :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.ha_gt_two]) (by linarith)
      ((Set.disjoint_iff_inter_eq_empty.mpr hne).mono_right Ioo_subset_Icc_self)
  have htr := distFn_translate_le C.hA.measurableSet C.hSF C.h1A
    (by linarith [C.ha_gt_two]) (by linarith [C.hab] : C.a - 1 ≤ C.b - 1)
    (by linarith [C.ha_gt_two])
  rw [show C.a - 1 + 1 = C.a by ring, show C.b - 1 + 1 = C.b by ring] at htr
  have hrem : C.F C.a - C.F (C.b - 1) ≤ C.a - (C.b - 1) := by
    have hs := C.hs_lt_one; simp only [s] at hs
    exact distFn_sub_le C.hA.measurableSet (by linarith [C.ha_gt_two, C.hab]) (by linarith)
  have hFI := C.hFI
  have hboost := C.hboost_around_a
  have hg := C.hg_nonneg
  have hts := C.ht_le_s
  simp only [F, s] at *
  linarith

noncomputable def w : ℝ := sSup (C.A ∩ Icc (C.a - 2) (C.a - 1)) - (C.a - 2)

theorem hw_mem : C.a - 2 + C.w ∈ C.A ∧ C.a - 2 + C.w ∈ Icc (C.a - 2) (C.a - 1) := by
  have hcomp : IsCompact (C.A ∩ Icc (C.a - 2) (C.a - 1)) :=
    (C.hA.inter_Icc (C.a - 2) (C.a - 1)).isCompact
  have h := hcomp.sSup_mem C.hA_inter_am2_am1_nonempty
  have heq : C.a - 2 + C.w = sSup (C.A ∩ Icc (C.a - 2) (C.a - 1)) := by simp only [w]; ring
  rwa [heq]

theorem hw_nonneg : 0 ≤ C.w := by linarith [C.hw_mem.2.1]
theorem hw_le_one : C.w ≤ 1 := by linarith [C.hw_mem.2.2]

theorem hFam1_eq : C.F (C.a - 1) = C.F (C.a - 2 + C.w) := by
  refine distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.ha_gt_two, C.hw_nonneg])
    (by linarith [C.hw_le_one]) ?_
  rw [Set.disjoint_left]
  intro r hrA ⟨hr1, hr2⟩
  have hbdd : BddAbove (C.A ∩ Icc (C.a - 2) (C.a - 1)) :=
    (C.hA.inter_Icc (C.a - 2) (C.a - 1)).isCompact.bddAbove
  have h := le_csSup hbdd ⟨hrA, by linarith [C.hw_nonneg], hr2.le⟩
  have heq : sSup (C.A ∩ Icc (C.a - 2) (C.a - 1)) = C.a - 2 + C.w := by simp only [w]; ring
  linarith

/-- Equation (w ineq): `F(a) - F(a - 2) ≤ 1 - F(2 - w)`. -/
theorem hw_ineq : C.F C.a - C.F (C.a - 2) ≤ 1 - C.F (2 - C.w) := by
  have htr1 := distFn_translate_le C.hA.measurableSet C.hSF C.h1A
    (by linarith [C.ha_gt_two]) (by linarith [C.hw_nonneg] : C.a - 2 ≤ C.a - 2 + C.w)
    (by linarith [C.ha_gt_two])
  rw [show C.a - 2 + 1 = C.a - 1 by ring, show C.a - 2 + C.w + 1 = C.a - 1 + C.w by ring] at htr1
  have htr2 := distFn_translate_le C.hA.measurableSet C.hSF C.hw_mem.1
    zero_le_one (by linarith [C.hw_le_one] : 1 ≤ 2 - C.w)
    (by linarith [C.ha_gt_two, C.hw_nonneg])
  rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero,
    show 1 + (C.a - 2 + C.w) = C.a - 1 + C.w by ring,
    show 2 - C.w + (C.a - 2 + C.w) = C.a by ring] at htr2
  have hFam1 := C.hFam1_eq
  simp only [F] at *
  linarith

/-- Lemma 4.21 (`c lem`): for `c ∈ A` with `c ≤ y - s - 2`,
`g ≥ (F(b) - F(a + m_A^-(c))) - 2 (F(c + s) - F(c))`. -/
theorem hc_lem {c : ℝ} (hcA : c ∈ C.A) (hc_le : c ≤ C.y - C.s - 2) :
    (C.F C.b - C.F (C.a + mMinus C.A c)) - 2 * (C.F (c + C.s) - C.F c) ≤ C.g := by
  have hc1 : 1 ≤ c := C.hA1 hcA
  have hmc0 : 0 ≤ mMinus C.A c := mMinus_nonneg C.hA.measure_ne_top c
  have hs0 : 0 ≤ C.s := by simp only [s]; linarith [C.hab]
  have hmc_le_s : mMinus C.A c ≤ C.s :=
    (C.hmMinus_le_t (by simp only [y] at hc_le; linarith [C.ha_gt_two])).trans C.ht_le_s
  have h1 := minterv_sum C.hA C.hab C.hIsub C.haA C.hmax zero_le_one hc1
    (by simp only [y] at hc_le; linarith [C.ha_gt_two])
  rw [← distFn_sub_eq C.hA.measurableSet zero_le_one hc1,
    distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at h1
  have hm0 : mMinus C.A (C.y - 2) = 0 :=
    C.hmMinus_zero (by linarith [C.hy_gt_three]) (by simp only [y]; linarith [C.ha_gt_two])
      (Or.inl (by rw [show C.a + (C.y - 2) = C.x - 1 by simp only [y]; ring]; exact C.hxm1_mem))
  have h2 := minterv_sum C.hA C.hab C.hIsub C.haA C.hmax (by linarith : 0 ≤ c + C.s)
    (by linarith : c + C.s ≤ C.y - 2) (by simp only [y]; linarith [C.ha_gt_two])
  rw [hm0, add_zero, show C.a + (c + C.s) = C.b + c by simp only [s]; ring,
    show C.a + (C.y - 2) = C.x - 1 by simp only [y]; ring,
    ← distFn_sub_eq C.hA.measurableSet (by linarith) (by linarith)] at h2
  set S₃ := (· + c) '' (C.A ∩ Icc (C.a + mMinus C.A c) C.b)
  have hS₃sub : S₃ ⊆ (C.A + C.A) ∩ Icc (C.a + c + mMinus C.A c) (C.b + c) := by
    rintro _ ⟨r, ⟨hrA, hr1, hr2⟩, rfl⟩
    exact ⟨⟨r, hrA, c, hcA, rfl⟩, by linarith, by linarith⟩
  have hS₃vol : volume.real S₃ = C.F C.b - C.F (C.a + mMinus C.A c) := by
    simp only [S₃, F]
    rw [distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one])
      (by simp only [s] at hmc_le_s; linarith),
      Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
  have h3 : C.F C.b - C.F (C.a + mMinus C.A c) ≤
      volume.real ((C.A + C.A) ∩ Icc (C.a + c + mMinus C.A c) (C.b + c)) := by
    rw [← hS₃vol]
    exact measureReal_mono hS₃sub
      (lt_of_le_of_lt (measure_mono inter_subset_right)
        (isCompact_Icc.measure_lt_top (μ := volume))).ne
  have hAAm : MeasurableSet (C.A + C.A) := by
    have heq : C.A + C.A = (fun xy : ℝ × ℝ => xy.1 + xy.2) '' (C.A ×ˢ C.A) := by
      ext w; simp [Set.mem_add]
    rw [heq]
    exact ((C.hA.isCompact.prod C.hA.isCompact).image
      (continuous_fst.add continuous_snd)).measurableSet
  have hadd1 := volume_real_inter_Icc_add hAAm (by linarith : C.a + 1 ≤ C.a + c + mMinus C.A c)
    (by simp only [s] at hmc_le_s; linarith : C.a + c + mMinus C.A c ≤ C.b + c)
  have hadd2 := volume_real_inter_Icc_add hAAm
    (by simp only [s] at hmc_le_s; linarith : C.a + 1 ≤ C.b + c)
    (by simp only [y, s] at hc_le; linarith : C.b + c ≤ C.x - 1)
  have hax : C.a + 1 ≤ C.x - 1 := by
    have hy := C.hy_gt_three; simp only [y] at hy; linarith
  have hle := distFn_add_disjoint_le C.hA.measurableSet (hAAm.inter measurableSet_Icc)
    (p := C.a + 1) (q := C.x - 1) (by linarith [C.ha_ge_one]) hax
    inter_subset_right (C.hSF.disjoint_add.mono_left inter_subset_left)
  simp only [g, F, y] at *
  linarith

/-- Lemma 4.22: `y < 4 - w + s`. -/
theorem hy_lt_four_sub_w_add_s : C.y < 4 - C.w + C.s := by
  by_contra hge
  push Not at hge
  have hcomp : IsCompact (C.A ∩ Icc 1 (2 - C.w)) := (C.hA.inter_Icc 1 (2 - C.w)).isCompact
  have hne : (C.A ∩ Icc 1 (2 - C.w)).Nonempty := ⟨1, C.h1A, le_rfl, by linarith [C.hw_le_one]⟩
  let c := sSup (C.A ∩ Icc 1 (2 - C.w))
  have hc_mem : c ∈ C.A ∧ c ∈ Icc 1 (2 - C.w) := hcomp.sSup_mem hne
  have hcle : c ≤ C.y - C.s - 2 := by linarith [hc_mem.2.2]
  have hclem := C.hc_lem hc_mem.1 hcle
  have hdisj_c : Disjoint C.A (Ioo c (2 - C.w)) := by
    rw [Set.disjoint_left]
    intro r hrA ⟨hr1, hr2⟩
    have h := le_csSup hcomp.bddAbove ⟨hrA, le_trans hc_mem.2.1 hr1.le, hr2.le⟩
    change r ≤ c at h; linarith
  have hFc_eq : C.F (2 - C.w) = C.F c :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [hc_mem.2.1]) hc_mem.2.2 hdisj_c
  have htail : C.F (c + C.s) - C.F c ≤ (C.s - C.t) / 2 := by
    by_cases hcs : c + C.s ≤ 2 - C.w
    · have h0 : C.F (c + C.s) = C.F c :=
        distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [hc_mem.2.1])
          (by simp only [s]; linarith [C.hab]) (hdisj_c.mono_right (Ioo_subset_Ioo_right hcs))
      linarith [C.ht_le_s]
    · push Not at hcs
      have htr := distFn_translate_le C.hA.measurableSet C.hSF C.hw_mem.1
        (by linarith [C.hw_le_one]) hcs.le (by linarith [C.ha_gt_two])
      rw [show 2 - C.w + (C.a - 2 + C.w) = C.a by ring] at htr
      have hmono : C.F C.b - C.F (c + C.s + (C.a - 2 + C.w)) ≤
          C.b - (c + C.s + (C.a - 2 + C.w)) :=
        distFn_sub_le C.hA.measurableSet (by linarith [C.ha_gt_two, hc_mem.2.1, C.hab])
          (by simp only [s]; linarith [hc_mem.2.2])
      have hFI := C.hFI
      simp only [F, s] at *
      linarith
  have hmc0 : 0 ≤ mMinus C.A c := mMinus_nonneg C.hA.measure_ne_top c
  have hmc_le_Fc : mMinus C.A c ≤ C.F c := mMinus_le_distFn C.hA C.hA1 (by linarith [hc_mem.2.1])
  have hcut : C.F (C.a + mMinus C.A c) - C.F C.a ≤ mMinus C.A c := by
    have h := distFn_sub_le C.hA.measurableSet (p := C.a) (q := C.a + mMinus C.A c)
      (by linarith [C.ha_ge_one]) (by linarith)
    simp only [F]; linarith
  have hFI := C.hFI
  have hboost := C.hboost_around_a
  have hwineq := C.hw_ineq
  linarith

/-- Lemma 4.23: `y < 3 + s`. -/
theorem hy_lt_three_add_s : C.y < 3 + C.s := by
  by_contra hge
  push Not at hge
  have hcomp : IsCompact (C.A ∩ Icc 1 (C.y - 2 - C.s)) :=
    (C.hA.inter_Icc 1 (C.y - 2 - C.s)).isCompact
  have hne : (C.A ∩ Icc 1 (C.y - 2 - C.s)).Nonempty := ⟨1, C.h1A, le_rfl, by linarith⟩
  let c := sSup (C.A ∩ Icc 1 (C.y - 2 - C.s))
  have hc_mem : c ∈ C.A ∧ c ∈ Icc 1 (C.y - 2 - C.s) := hcomp.sSup_mem hne
  have hclem := C.hc_lem hc_mem.1 (by linarith [hc_mem.2.2])
  have hdisj_c : Disjoint C.A (Ioo c (C.y - 2 - C.s)) := by
    rw [Set.disjoint_left]
    intro r hrA ⟨hr1, hr2⟩
    have h := le_csSup hcomp.bddAbove ⟨hrA, le_trans hc_mem.2.1 hr1.le, hr2.le⟩
    change r ≤ c at h; linarith
  have htail : C.F (c + C.s) - C.F c ≤ (C.s - C.t) / 2 := by
    by_cases hcs : c + C.s ≤ C.y - 2 - C.s
    · have h0 : C.F (c + C.s) = C.F c :=
        distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [hc_mem.2.1])
          (by simp only [s]; linarith [C.hab]) (hdisj_c.mono_right (Ioo_subset_Ioo_right hcs))
      linarith [C.ht_le_s]
    · push Not at hcs
      have h0 : C.F (C.y - 2 - C.s) = C.F c :=
        distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [hc_mem.2.1]) hc_mem.2.2 hdisj_c
      have hrefl := distFn_reflect_le C.hA.measurableSet C.hSF C.hxm1_mem
        (p := C.y - 2 - C.s) (q := C.y - 2)
        (by linarith) (by simp only [s]; linarith [C.hab])
        (by simp only [y]; linarith [C.ha_gt_two])
      rw [show C.x - 1 - (C.y - 2) = C.a by simp only [y]; ring,
        show C.x - 1 - (C.y - 2 - C.s) = C.b by simp only [y, s]; ring] at hrefl
      have hmono : C.F (c + C.s) ≤ C.F (C.y - 2) := distFn_mono (by linarith [hc_mem.2.2])
      have hFI := C.hFI
      simp only [F] at *
      linarith
  have hmc0 : 0 ≤ mMinus C.A c := mMinus_nonneg C.hA.measure_ne_top c
  have hmc_le_Fc : mMinus C.A c ≤ C.F c := mMinus_le_distFn C.hA C.hA1 (by linarith [hc_mem.2.1])
  have hcut : C.F (C.a + mMinus C.A c) - C.F C.a ≤ mMinus C.A c := by
    have h := distFn_sub_le C.hA.measurableSet (p := C.a) (q := C.a + mMinus C.A c)
      (by linarith [C.ha_ge_one]) (by linarith)
    simp only [F]; linarith
  have hFI := C.hFI
  have hboost := C.hboost_around_a
  have hwineq := C.hw_ineq
  have hFc_gt : C.F (2 - C.w) < C.F c := by linarith
  have hc_gt : 2 - C.w < c := by
    by_contra hle; push Not at hle
    have h := distFn_mono (A := C.A) hle
    simp only [F] at hFc_gt; linarith
  linarith [hc_mem.2.2, C.hy_lt_four_sub_w_add_s]

/-! ### Section 4.8: The gap around `2` -/

/-- `F(b - 2) - F(a - 2) > g + s - t`. -/
theorem hFbm2_sub_Fam2_gt : C.g + C.s - C.t < C.F (C.b - 2) - C.F (C.a - 2) := by
  have htr1 := distFn_translate_le C.hA.measurableSet C.hSF C.h1A
    (by linarith [C.ha_gt_two]) (by linarith [C.hab] : C.a - 1 ≤ C.b - 1)
    (by linarith [C.ha_gt_two])
  rw [show C.a - 1 + 1 = C.a by ring, show C.b - 1 + 1 = C.b by ring] at htr1
  have htr2 := distFn_translate_le C.hA.measurableSet C.hSF C.h1A
    (by linarith [C.ha_gt_two, C.hab])
    (by have hs := C.hs_lt_one; simp only [s] at hs; linarith : C.b - 2 ≤ C.a - 1)
    (by linarith [C.ha_gt_two, C.hab])
  rw [show C.b - 2 + 1 = C.b - 1 by ring, show C.a - 1 + 1 = C.a by ring] at htr2
  have hFI := C.hFI
  have hboost := C.hboost_around_a
  simp only [F, s] at *
  linarith

noncomputable def u'' : ℝ := sSup (C.A ∩ Iic 2)
noncomputable def v'' : ℝ := sInf (C.A ∩ Ici 2)

theorem hu''_mem : C.u'' ∈ C.A ∧ C.u'' ≤ 2 := by
  have hcomp : IsCompact (C.A ∩ Iic 2) := C.hA.isCompact.inter_right isClosed_Iic
  have h1 : (1 : ℝ) ≤ 2 := by norm_num
  exact hcomp.sSup_mem ⟨1, C.h1A, h1⟩

theorem hu''A : C.u'' ∈ C.A := C.hu''_mem.1
theorem hu''_le : C.u'' ≤ 2 := C.hu''_mem.2
theorem hu''_ge_one : 1 ≤ C.u'' := C.hA1 C.hu''A

theorem hv''_mem : C.v'' ∈ C.A ∧ 2 ≤ C.v'' := by
  have hcomp : IsCompact (C.A ∩ Ici 2) := C.hA.isCompact.inter_right isClosed_Ici
  have h2 : (2 : ℝ) ≤ C.a := C.ha_gt_two.le
  exact hcomp.sInf_mem ⟨C.a, C.haA, h2⟩

theorem hv''A : C.v'' ∈ C.A := C.hv''_mem.1
theorem hv''_ge : 2 ≤ C.v'' := C.hv''_mem.2

theorem hdisj_u''v'' : Disjoint C.A (Ioo C.u'' C.v'') := by
  rw [Set.disjoint_left]
  intro r hrA ⟨hr1, hr2⟩
  rcases le_or_gt r 2 with hle | hgt
  · have hbdd : BddAbove (C.A ∩ Iic 2) := (C.hA.isCompact.inter_right isClosed_Iic).bddAbove
    have h := le_csSup hbdd ⟨hrA, hle⟩
    change r ≤ C.u'' at h; linarith
  · have hbdd : BddBelow (C.A ∩ Ici 2) := (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
    have h := csInf_le hbdd ⟨hrA, hgt.le⟩
    change C.v'' ≤ r at h; linarith

/-- Lemma 4.24: `v'' - u'' ≥ s + g`. -/
theorem hv''_sub_u''_ge : C.s + C.g ≤ C.v'' - C.u'' := by
  by_contra hlt
  push Not at hlt
  have h1 := distFn_sub_translate_le C.hA.measurableSet C.hSF C.hu''A
    (by linarith [C.ha_ge_one]) C.hab (by linarith [C.ha_gt_two, C.hu''_le])
  have h2 := distFn_sub_translate_le C.hA.measurableSet C.hSF C.hv''A
    (by linarith [C.ha_ge_one]) C.hab
    (by
      have hv''_le_a : C.v'' ≤ C.a := by
        have hbdd : BddBelow (C.A ∩ Ici 2) := (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
        exact csInf_le hbdd ⟨C.haA, C.ha_gt_two.le⟩
      linarith)
  -- Cover `[a - 2, b - 2]` by `[a - v'', b - v'']`, `[b - v'', a - u'']`, `[a - u'', b - u'']`.
  have hgap : C.F (C.a - C.u'') - C.F (C.b - C.v'') ≤ C.g := by
    by_cases hle : C.b - C.v'' ≤ C.a - C.u''
    · have h := distFn_sub_le C.hA.measurableSet (p := C.b - C.v'') (q := C.a - C.u'')
        (by
          have hv''_le_a : C.v'' ≤ C.a := by
            have hbdd : BddBelow (C.A ∩ Ici 2) :=
              (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
            exact csInf_le hbdd ⟨C.haA, C.ha_gt_two.le⟩
          linarith [C.hab]) hle
      simp only [F, s] at *; linarith
    · push Not at hle
      have h := distFn_mono (A := C.A) hle.le
      have hg := C.hg_nonneg
      simp only [F] at *; linarith
  have hmono1 : C.F (C.a - C.v'') ≤ C.F (C.a - 2) := distFn_mono (by linarith [C.hv''_ge])
  have hmono2 : C.F (C.b - 2) ≤ C.F (C.b - C.u'') := distFn_mono (by linarith [C.hu''_le])
  have hFI := C.hFI
  have hFbm2 := C.hFbm2_sub_Fam2_gt
  simp only [F, s] at *
  linarith

/-! ### Section 4.9: Forcing `u < 2` -/

/-- Lemma 4.25 (`double boost lem`): if `u > 2`, then
`|(A - A) ∩ [1, b - 1]| ≥ 2 F(b - 1) + s + t - F(u)`. -/
theorem double_boost (hu2 : 2 < C.u) :
    2 * C.F (C.b - 1) + C.s + C.t - C.F C.u ≤
      volume.real ((C.A - C.A) ∩ Icc 1 (C.b - 1)) := by
  have hav : C.v ≤ C.a := C.ha_ge_v_of_y_lt C.hy_lt_three_add_s
  have hbm1_ge : C.u + C.s ≤ C.b - 1 := by simp only [s]; linarith [C.hv_sub_u_ge_one]
  have hv''_le_u : C.v'' ≤ C.u := by
    have hbdd : BddBelow (C.A ∩ Ici 2) := (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
    exact csInf_le hbdd ⟨C.huA, hu2.le⟩
  have hu_sub_u'' : C.s ≤ C.u - C.u'' := by linarith [C.hv''_sub_u''_ge, C.hg_nonneg]
  have hs0 : 0 ≤ C.s := by simp only [s]; linarith [C.hab]
  have hFus : C.F (C.u + C.s) = C.F C.u :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu_ge_one]) (by linarith)
      (C.hdisj_uv.mono_right (Ioo_subset_Ioo_right (by linarith [C.hv_sub_u_ge_one, C.hs_lt_one])))
  have hFu''s : C.F (C.u'' + C.s) = C.F C.u'' :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu''_ge_one]) (by linarith)
      (C.hdisj_u''v''.mono_right (Ioo_subset_Ioo_right
        (by linarith [C.hv''_sub_u''_ge, C.hg_nonneg])))
  have hm0 : mMinus C.A (C.b - 1) = 0 :=
    C.hmMinus_zero (by linarith [C.ha_gt_two, C.hab]) (by linarith [C.hb_le])
      (Or.inr (by ring_nf; exact C.h1A))
  have hmu0 : 0 ≤ mMinus C.A C.u := mMinus_nonneg C.hA.measure_ne_top C.u
  have hmu''0 : 0 ≤ mMinus C.A C.u'' := mMinus_nonneg C.hA.measure_ne_top C.u''
  have hmu_le_s : mMinus C.A C.u ≤ C.s :=
    (C.hmMinus_le_t (by have := C.hu_le; simp only [y] at this; linarith [C.ha_ge_one])).trans
      C.ht_le_s
  have hmu''_le_s : mMinus C.A C.u'' ≤ C.s :=
    (C.hmMinus_le_t (by linarith [C.hu''_le, C.ha_gt_two, C.hb_le])).trans C.ht_le_s
  -- Piece 1: `[1, b - u - s]` via `minterv_diff` on `[u + s, b - 1]`.
  have hp1 := minterv_diff C.hA C.hab C.hIsub C.haA C.hmax (by linarith [C.hu_ge_one]) hbm1_ge
    (by linarith [C.hb_le])
  rw [hm0, sub_zero, show C.b - (C.b - 1) = 1 by ring,
    show C.b - (C.u + C.s) = C.b - C.u - C.s by ring,
    ← distFn_sub_eq C.hA.measurableSet (by linarith [C.hu_ge_one]) hbm1_ge] at hp1
  -- Piece 2: `(A ∩ [a, b - m_A^-(u)]) - u ⊆ (A - A) ∩ [b - u - s, b - u - m_A^-(u)]`.
  have hp2 : C.F (C.b - mMinus C.A C.u) - C.F C.a ≤
      volume.real ((C.A - C.A) ∩ Icc (C.b - C.u - C.s) (C.b - C.u - mMinus C.A C.u)) := by
    set S := (· + (-C.u)) '' (C.A ∩ Icc C.a (C.b - mMinus C.A C.u))
    have hsub : S ⊆ (C.A - C.A) ∩ Icc (C.b - C.u - C.s) (C.b - C.u - mMinus C.A C.u) := by
      rintro _ ⟨r, ⟨hrA, hr1, hr2⟩, rfl⟩
      exact ⟨⟨r, hrA, C.u, C.huA, by ring⟩, by simp only [s]; linarith, by linarith⟩
    have hvol : volume.real S = C.F (C.b - mMinus C.A C.u) - C.F C.a := by
      simp only [S, F]
      rw [distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one])
        (by simp only [s] at hmu_le_s; linarith),
        Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
    rw [← hvol]
    exact measureReal_mono hsub
      (lt_of_le_of_lt (measure_mono inter_subset_right)
        (isCompact_Icc.measure_lt_top (μ := volume))).ne
  -- Piece 3: `[b - u - m_A^-(u), b - u'' - s]` via `minterv_diff` on `[u'' + s, u]`.
  have hp3 := minterv_diff C.hA C.hab C.hIsub C.haA C.hmax (by linarith [C.hu''_ge_one])
    (by linarith : C.u'' + C.s ≤ C.u)
    (by have := C.hu_le; simp only [y] at this; linarith [C.ha_ge_one])
  rw [show C.b - (C.u'' + C.s) = C.b - C.u'' - C.s by ring,
    ← distFn_sub_eq C.hA.measurableSet (by linarith [C.hu''_ge_one]) (by linarith)] at hp3
  -- Piece 4: `(A ∩ [a, b - m_A^-(u'')]) - u''` inside `[b - u'' - s, b - u'' - m_A^-(u'')]`.
  have hp4 : C.F (C.b - mMinus C.A C.u'') - C.F C.a ≤
      volume.real ((C.A - C.A) ∩ Icc (C.b - C.u'' - C.s) (C.b - C.u'' - mMinus C.A C.u'')) := by
    set S := (· + (-C.u'')) '' (C.A ∩ Icc C.a (C.b - mMinus C.A C.u''))
    have hsub : S ⊆ (C.A - C.A) ∩ Icc (C.b - C.u'' - C.s) (C.b - C.u'' - mMinus C.A C.u'') := by
      rintro _ ⟨r, ⟨hrA, hr1, hr2⟩, rfl⟩
      exact ⟨⟨r, hrA, C.u'', C.hu''A, by ring⟩, by simp only [s]; linarith, by linarith⟩
    have hvol : volume.real S = C.F (C.b - mMinus C.A C.u'') - C.F C.a := by
      simp only [S, F]
      rw [distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one])
        (by simp only [s] at hmu''_le_s; linarith),
        Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
    rw [← hvol]
    exact measureReal_mono hsub
      (lt_of_le_of_lt (measure_mono inter_subset_right)
        (isCompact_Icc.measure_lt_top (μ := volume))).ne
  -- Piece 5: `[b - u'' - m_A^-(u''), b - 1]` via `minterv_diff` on `[1, u'']`.
  have hp5 := minterv_diff C.hA C.hab C.hIsub C.haA C.hmax zero_le_one C.hu''_ge_one
    (by linarith [C.hu''_le, C.ha_gt_two, C.hb_le])
  rw [← distFn_sub_eq C.hA.measurableSet zero_le_one C.hu''_ge_one,
    distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hp5
  have hAAm : MeasurableSet (C.A - C.A) := by
    have heq : C.A - C.A = (fun xy : ℝ × ℝ => xy.1 - xy.2) '' (C.A ×ˢ C.A) := by
      ext w; simp [Set.mem_sub]
    rw [heq]
    exact ((C.hA.isCompact.prod C.hA.isCompact).image
      (continuous_fst.sub continuous_snd)).measurableSet
  have ha1 := volume_real_inter_Icc_add hAAm (by linarith : 1 ≤ C.b - C.u - C.s)
    (by linarith : C.b - C.u - C.s ≤ C.b - C.u - mMinus C.A C.u)
  have ha2 := volume_real_inter_Icc_add hAAm (by linarith : 1 ≤ C.b - C.u - mMinus C.A C.u)
    (by linarith : C.b - C.u - mMinus C.A C.u ≤ C.b - C.u'' - C.s)
  have ha3 := volume_real_inter_Icc_add hAAm (by linarith : 1 ≤ C.b - C.u'' - C.s)
    (by linarith : C.b - C.u'' - C.s ≤ C.b - C.u'' - mMinus C.A C.u'')
  have ha4 := volume_real_inter_Icc_add hAAm (by linarith : 1 ≤ C.b - C.u'' - mMinus C.A C.u'')
    (by linarith [C.hu''_ge_one] : C.b - C.u'' - mMinus C.A C.u'' ≤ C.b - 1)
  have hcut1 : C.F C.b - C.F (C.b - mMinus C.A C.u) ≤ mMinus C.A C.u := by
    have h := distFn_sub_le C.hA.measurableSet (p := C.b - mMinus C.A C.u) (q := C.b)
      (by simp only [s] at hmu_le_s; linarith [C.ha_ge_one]) (by linarith)
    simp only [F]; linarith
  have hcut2 : C.F C.b - C.F (C.b - mMinus C.A C.u'') ≤ mMinus C.A C.u'' := by
    have h := distFn_sub_le C.hA.measurableSet (p := C.b - mMinus C.A C.u'') (q := C.b)
      (by simp only [s] at hmu''_le_s; linarith [C.ha_ge_one]) (by linarith)
    simp only [F]; linarith
  -- Finally prove `m_A^-(u) + m_A^-(u'') ≤ F(u)`.
  have hmu''_le_F : mMinus C.A C.u'' ≤ C.F C.u'' :=
    mMinus_le_distFn C.hA C.hA1 (by linarith [C.hu''_ge_one])
  have hmu_le_diff : mMinus C.A C.u ≤ C.F C.u - C.F C.u'' := by
    rcases exists_mMinus_of_compact C.hA.isCompact C.u with ⟨r, hru, hr_eq⟩
    rw [← hr_eq]
    by_cases hru'' : C.u'' ≤ r
    · have h1 := distFn_sub_le C.hA.measurableSet (p := r) (q := C.u)
        (by linarith [C.hu''_ge_one]) hru
      have h2 : C.F C.u'' ≤ C.F r := distFn_mono hru''
      have h3 : volume.real (C.A ∩ Icc r C.u) = C.F C.u - C.F r :=
        (distFn_sub_eq C.hA.measurableSet (by linarith [C.hu''_ge_one]) hru).symm
      simp only [disc, F] at *; linarith
    · push Not at hru''
      have hadd1 := disc_add_disc C.hA.measurableSet hru''.le
        (by linarith [C.hu''_le, C.hv''_ge] : C.u'' ≤ C.v'')
      have hadd2 := disc_add_disc C.hA.measurableSet (le_trans hru''.le
        (by linarith [C.hu''_le, C.hv''_ge])) hv''_le_u
      have hd1 : disc C.A r C.u'' ≤ mMinus C.A C.u'' :=
        disc_le_mMinus C.hA.measure_ne_top hru''.le
      have hd2 : disc C.A C.u'' C.v'' = -(C.v'' - C.u'') := by
        have h0 : C.F C.v'' = C.F C.u'' :=
          distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu''_ge_one])
            (by linarith [C.hu''_le, C.hv''_ge]) C.hdisj_u''v''
        have h1 := distFn_sub_eq C.hA.measurableSet (p := C.u'') (q := C.v'')
          (by linarith [C.hu''_ge_one]) (by linarith [C.hu''_le, C.hv''_ge])
        simp only [disc, F] at *; linarith
      have hd3 : disc C.A C.v'' C.u ≤ C.F C.u - C.F C.v'' := by
        have h1 := distFn_sub_le C.hA.measurableSet (p := C.v'') (q := C.u)
          (by linarith [C.hv''_ge]) hv''_le_u
        have h2 := distFn_sub_eq C.hA.measurableSet (by linarith [C.hv''_ge]) hv''_le_u
        simp only [disc, F] at *; linarith
      have hFv''_eq : C.F C.v'' = C.F C.u'' :=
        distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu''_ge_one])
          (by linarith [C.hu''_le, C.hv''_ge]) C.hdisj_u''v''
      linarith [C.hv''_sub_u''_ge, C.hg_nonneg]
  have hFI := C.hFI
  simp only [F] at *
  linarith

/-- Lemma 4.26: `u < 2`. -/
theorem hu_lt_two : C.u < 2 := by
  by_contra hge
  push Not at hge
  have hu2 : 2 < C.u := by
    rcases eq_or_lt_of_le hge with heq | hlt
    · exfalso
      exact C.hSF 1 C.h1A 1 C.h1A
        (by rw [show (1 : ℝ) + 1 = 2 by norm_num, heq]; exact C.huA)
    · exact hlt
  have hdb := C.double_boost hu2
  set S := (C.A - C.A) ∩ Icc 1 (C.b - 1)
  have hSmeas : MeasurableSet S := by
    have heq : C.A - C.A = (fun xy : ℝ × ℝ => xy.1 - xy.2) '' (C.A ×ˢ C.A) := by
      ext w; simp [Set.mem_sub]
    simp only [S]; rw [heq]
    exact (((C.hA.isCompact.prod C.hA.isCompact).image
      (continuous_fst.sub continuous_snd)).measurableSet).inter measurableSet_Icc
  have hle1 := distFn_add_disjoint_le C.hA.measurableSet hSmeas zero_le_one
    (by linarith [C.ha_gt_two, C.hab]) inter_subset_right
    (C.hSF.disjoint_sub.mono_left inter_subset_left)
  rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hle1
  have hlen2 : C.F (C.b + 1) - C.F (C.b - 1) ≤ 1 :=
    distFn_sub_le_one_of_len_le_two C.hA.measurableSet C.hSF C.h1A
      (by linarith [C.ha_gt_two, C.hab]) (by linarith) (by linarith)
  have h3Fbp1 : 3 * C.F (C.b + 1) ≤ C.a + 1 - C.t + C.F C.u := by
    simp only [F, s] at *; linarith
  have hbp1_gt : C.x - 1 < C.b + 1 := by
    have := C.hy_lt_three_add_s; simp only [y, s] at this; linarith
  -- Show `A ∩ [b + 1, x]` is nonempty.
  have hne : (C.A ∩ Icc (C.b + 1) C.x).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hFx_eq : C.F C.x = C.F (C.b + 1) :=
      distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hb_ge_one])
        (by linarith [C.hb_lt_xm1])
        ((Set.disjoint_iff_inter_eq_empty.mpr hempty).mono_right Ioo_subset_Icc_self)
    have hFxm1_le : C.F (C.x - 1) ≤ C.F (C.b + 1) := distFn_mono hbp1_gt.le
    have hFxp1_le : C.F (C.x + 1) - C.F (C.b + 1) ≤ 1 :=
      distFn_sub_le_one_of_len_le_two C.hA.measurableSet C.hSF C.h1A
        (by linarith [C.hb_ge_one]) (by linarith [C.hb_lt_x]) (by linarith)
    have hv''_le_u : C.v'' ≤ C.u := by
      have hbdd : BddBelow (C.A ∩ Ici 2) := (C.hA.isCompact.inter_right isClosed_Ici).bddBelow
      exact csInf_le hbdd ⟨C.huA, hu2.le⟩
    have hFu_le : C.F C.u ≤ C.u - 1 - (C.v'' - C.u'') := by
      have h1 := distFn_sub_le C.hA.measurableSet (p := 1) (q := C.u'') zero_le_one C.hu''_ge_one
      have h2 : C.F C.v'' = C.F C.u'' :=
        distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu''_ge_one])
          (by linarith [C.hu''_le, C.hv''_ge]) C.hdisj_u''v''
      have h3 := distFn_sub_le C.hA.measurableSet (p := C.v'') (q := C.u)
        (by linarith [C.hv''_ge]) hv''_le_u
      rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at h1
      simp only [F] at *; linarith
    have hH := C.hxH
    have hv'' := C.hv''_sub_u''_ge
    have hu_le := C.hu_le
    have ht := C.ht_gt_half
    have hts := C.ht_le_s
    have hg := C.hg_nonneg
    simp only [y] at hu_le
    linarith
  -- Brunn–Minkowski on `(A ∩ [b + 1, x]) - (A ∩ [a, b]) ⊆ [1, y - 1]`.
  set S₁ := C.A ∩ Icc (C.b + 1) C.x
  set S₂ := C.A ∩ Icc C.a C.b
  have hS₁c : IsCompact S₁ := (C.hA.inter_Icc (C.b + 1) C.x).isCompact
  have hS₂c : IsCompact S₂ := (C.hA.inter_Icc C.a C.b).isCompact
  have hS₂ne : S₂.Nonempty := ⟨C.a, C.haA, le_rfl, C.hab⟩
  have hbm := brunn_minkowski_sub hS₁c hS₂c hne hS₂ne
  have hsub_comp : IsCompact (S₁ - S₂) := by
    have heq : S₁ - S₂ = (fun xy : ℝ × ℝ => xy.1 - xy.2) '' (S₁ ×ˢ S₂) := by
      ext w; simp [Set.mem_sub]
    rw [heq]; exact (hS₁c.prod hS₂c).image (continuous_fst.sub continuous_snd)
  have hsub_I : S₁ - S₂ ⊆ Icc 1 (C.y - 1) := by
    rintro _ ⟨p, ⟨_, hp1, hp2⟩, q, ⟨_, hq1, hq2⟩, rfl⟩
    simp only [y]; exact ⟨by linarith, by linarith⟩
  have hsub_disj : Disjoint (S₁ - S₂) C.A :=
    C.hSF.disjoint_sub.mono_left (sub_subset_sub inter_subset_left inter_subset_left)
  have hbm_le := distFn_add_disjoint_le_of_compact C.hA.measurableSet hsub_comp zero_le_one
    (by linarith [C.hy_gt_three]) hsub_I hsub_disj
  rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hbm_le
  have hvolS₁ : volume.real S₁ = C.F C.x - C.F (C.b + 1) :=
    (distFn_sub_eq C.hA.measurableSet (by linarith [C.hb_ge_one]) (by linarith [C.hb_lt_xm1])).symm
  have hvolS₂ : volume.real S₂ = (C.s + C.t) / 2 := by
    rw [← distFn_sub_eq C.hA.measurableSet (by linarith [C.ha_ge_one]) C.hab]; exact C.hFI
  have hFxm1_le : C.F (C.x - 1) ≤ C.F (C.b + 1) := distFn_mono hbp1_gt.le
  have hFxp1_le : C.F (C.x + 1) - C.F (C.b + 1) ≤ 1 :=
    distFn_sub_le_one_of_len_le_two C.hA.measurableSet C.hSF C.h1A
      (by linarith [C.hb_ge_one]) (by linarith [C.hb_lt_x]) (by linarith)
  have hFu_le : C.F C.u ≤ C.F (C.y - 1) := distFn_mono C.hu_le
  have hH := C.hxH
  have ht := C.ht_gt_half
  have hts := C.ht_le_s
  simp only [F, y] at *
  linarith

/-! ### Section 4.10: The final contradiction -/

/-- Equation (eq:prep-u-small): `F(x - 1) + F(a - 2) + F(x + 1) ≤ x + t + F(2) - 3`. -/
theorem hprep_u_small :
    C.F (C.x - 1) + C.F (C.a - 2) + C.F (C.x + 1) ≤ C.x + C.t + C.F 2 - 3 := by
  have hF2_eq : C.F 2 = C.F C.u :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu_ge_one]) C.hu_lt_two.le
      (C.hdisj_uv.mono_right (Ioo_subset_Ioo_right (by linarith [C.hv_ge, C.hy_gt_three])))
  have hdiff := C.hdiff_eq
  by_cases hvy : C.y < C.v
  · -- Case 1: `v > y`.
    have hFy_eq : C.F C.y = C.F C.u :=
      distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hu_ge_one])
        (by linarith [C.hu_le]) (C.hdisj_uv.mono_right (Ioo_subset_Ioo_right hvy.le))
    set S₁ := C.A ∩ Icc C.v' (C.x + 1)
    set S₂ := C.A ∩ Icc (C.x - 1) C.u'
    have hS₁c : IsCompact S₁ := (C.hA.inter_Icc C.v' (C.x + 1)).isCompact
    have hS₂c : IsCompact S₂ := (C.hA.inter_Icc (C.x - 1) C.u').isCompact
    have hS₁ne : S₁.Nonempty := ⟨C.x + 1, C.hxp1_mem, C.hv'_le_xp1, le_rfl⟩
    have hS₂ne : S₂.Nonempty := ⟨C.x - 1, C.hxm1_mem, le_rfl, C.hu'_ge_xm1⟩
    have hbm := brunn_minkowski_sub hS₁c hS₂c hS₁ne hS₂ne
    have hsub_comp : IsCompact (S₁ - S₂) := by
      have heq : S₁ - S₂ = (fun xy : ℝ × ℝ => xy.1 - xy.2) '' (S₁ ×ˢ S₂) := by
        ext w; simp [Set.mem_sub]
      rw [heq]; exact (hS₁c.prod hS₂c).image (continuous_fst.sub continuous_snd)
    have hsub_I : S₁ - S₂ ⊆ Icc 1 2 := by
      rintro _ ⟨p, ⟨_, hp1, hp2⟩, q, ⟨_, hq1, hq2⟩, rfl⟩
      exact ⟨by linarith [C.hv'_sub_u'_ge_one], by linarith⟩
    have hsub_disj : Disjoint (S₁ - S₂) C.A :=
      C.hSF.disjoint_sub.mono_left (sub_subset_sub inter_subset_left inter_subset_left)
    have hbm_le := distFn_add_disjoint_le_of_compact C.hA.measurableSet hsub_comp zero_le_one
      (by norm_num : (1 : ℝ) ≤ 2) hsub_I hsub_disj
    rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hbm_le
    have hvolS₁ : volume.real S₁ = C.F (C.x + 1) - C.F C.v' :=
      (distFn_sub_eq C.hA.measurableSet (by linarith [C.hv'_ge, C.hx1]) C.hv'_le_xp1).symm
    have hvolS₂ : volume.real S₂ = C.F C.u' - C.F (C.x - 1) :=
      (distFn_sub_eq C.hA.measurableSet (by linarith [C.hx1]) C.hu'_ge_xm1).symm
    have hFv' := C.hFv'_eq_Fu'
    have hy3 := C.hy_gt_three
    simp only [F, y] at *
    linarith
  · push Not at hvy
    -- Shared tail for Cases 2 & 3 (`v ≤ y`):
    have hm0 : mMinus C.A C.y = 0 :=
      C.hmMinus_zero (by linarith [C.hy_gt_three]) (by simp only [y]; linarith [C.ha_ge_one])
        (Or.inl (by rw [show C.a + C.y = C.x + 1 by simp only [y]; ring]; exact C.hxp1_mem))
    have hms := minterv_sum C.hA C.hab C.hIsub C.haA C.hmax
      (by linarith [C.hv_ge, C.hy_gt_three]) hvy (by simp only [y]; linarith [C.ha_ge_one])
    rw [hm0, add_zero, show C.a + C.v = C.v + C.a by ring,
      show C.a + C.y = C.x + 1 by simp only [y]; ring,
      ← distFn_sub_eq C.hA.measurableSet (by linarith [C.hv_ge, C.hy_gt_three]) hvy] at hms
    set Ssum := (C.A + C.A) ∩ Icc (C.v + C.a) (C.x + 1)
    have hSsum_m : MeasurableSet Ssum := by
      have heq : C.A + C.A = (fun xy : ℝ × ℝ => xy.1 + xy.2) '' (C.A ×ˢ C.A) := by
        ext w; simp [Set.mem_add]
      simp only [Ssum]; rw [heq]
      exact (((C.hA.isCompact.prod C.hA.isCompact).image
        (continuous_fst.add continuous_snd)).measurableSet).inter measurableSet_Icc
    have hsum_le := distFn_add_disjoint_le C.hA.measurableSet hSsum_m
      (by linarith [C.hv_ge, C.hy_gt_three, C.ha_ge_one])
      (by simp only [y] at hvy; linarith) inter_subset_right
      (C.hSF.disjoint_add.mono_left inter_subset_left)
    have hFv_tail : C.F (C.v - C.y + 2) ≥ C.F 2 - (C.y - 3) := by
      have h1 : C.u - (C.y - 3) ≤ C.v - C.y + 2 := by linarith [C.hv_sub_u_ge_one]
      have hmono : C.F (C.u - (C.y - 3)) ≤ C.F (C.v - C.y + 2) := distFn_mono h1
      by_cases hpos : 0 ≤ C.u - (C.y - 3)
      · have h2 := distFn_sub_le C.hA.measurableSet (p := C.u - (C.y - 3)) (q := C.u)
          hpos (by linarith [C.hy_gt_three])
        simp only [F] at *; linarith
      · push Not at hpos
        have h0 : C.F (C.u - (C.y - 3)) = 0 := distFn_eq_zero_of_le_one C.hA1 (by linarith)
        have h2 := distFn_sub_le C.hA.measurableSet (p := 1) (q := C.u) zero_le_one C.hu_ge_one
        rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at h2
        simp only [F] at *; linarith [C.hu_ge_one]
    have hmain_key : C.F (C.v + C.a) - C.F (C.x - 1) + C.F (C.v - C.y + 2) ≤ C.v + C.a - C.x := by
      by_cases hva : C.v' ≤ C.v + C.a
      · -- Case 2: `v ≤ y` and `v + a ≥ v'`.
        set S₁ := C.A ∩ Icc C.v' (C.v + C.a)
        set S₂ := C.A ∩ Icc (C.x - 1) C.u'
        have hS₁c : IsCompact S₁ := (C.hA.inter_Icc C.v' (C.v + C.a)).isCompact
        have hS₂c : IsCompact S₂ := (C.hA.inter_Icc (C.x - 1) C.u').isCompact
        have hS₁ne : S₁.Nonempty := ⟨C.v', C.hv'A, le_rfl, hva⟩
        have hS₂ne : S₂.Nonempty := ⟨C.x - 1, C.hxm1_mem, le_rfl, C.hu'_ge_xm1⟩
        have hbm := brunn_minkowski_sub hS₁c hS₂c hS₁ne hS₂ne
        have hsub_comp : IsCompact (S₁ - S₂) := by
          have heq : S₁ - S₂ = (fun xy : ℝ × ℝ => xy.1 - xy.2) '' (S₁ ×ˢ S₂) := by
            ext w; simp [Set.mem_sub]
          rw [heq]; exact (hS₁c.prod hS₂c).image (continuous_fst.sub continuous_snd)
        have hsub_I : S₁ - S₂ ⊆ Icc 1 (C.v - C.y + 2) := by
          rintro _ ⟨p, ⟨_, hp1, hp2⟩, q, ⟨_, hq1, hq2⟩, rfl⟩
          simp only [y]; exact ⟨by linarith [C.hv'_sub_u'_ge_one], by linarith⟩
        have hsub_disj : Disjoint (S₁ - S₂) C.A :=
          C.hSF.disjoint_sub.mono_left (sub_subset_sub inter_subset_left inter_subset_left)
        have hbm_le := distFn_add_disjoint_le_of_compact C.hA.measurableSet hsub_comp zero_le_one
          (by linarith [C.hv_ge] : 1 ≤ C.v - C.y + 2) hsub_I hsub_disj
        rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at hbm_le
        have hvolS₁ : volume.real S₁ = C.F (C.v + C.a) - C.F C.v' :=
          (distFn_sub_eq C.hA.measurableSet (by linarith [C.hv'_ge, C.hx1]) hva).symm
        have hvolS₂ : volume.real S₂ = C.F C.u' - C.F (C.x - 1) :=
          (distFn_sub_eq C.hA.measurableSet (by linarith [C.hx1]) C.hu'_ge_xm1).symm
        have hFv' := C.hFv'_eq_Fu'
        simp only [F, y] at *
        linarith
      · -- Case 3: `v ≤ y` and `v + a < v'`.
        push Not at hva
        have hva_ge_x : C.x ≤ C.v + C.a := by
          have h := C.hv_ge; simp only [y] at h; linarith
        have hFva_eq : C.F (C.v + C.a) = C.F C.x :=
          distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hx1]) hva_ge_x
            (C.hdisj_u'v'.mono_right (Ioo_subset_Ioo C.hu'_le hva.le))
        have hy_sub_v_ge : C.s ≤ C.y - C.v := by
          by_contra hlt; push Not at hlt
          have htr := distFn_translate_le C.hA.measurableSet C.hSF C.hvA
            (by linarith [C.ha_ge_one]) (by linarith : C.a ≤ C.a + C.y - C.v)
            (by linarith [C.ha_ge_one, C.hv_ge, C.hy_gt_three])
          rw [show C.a + C.v = C.v + C.a by ring,
            show C.a + C.y - C.v + C.v = C.x + 1 by simp only [y]; ring] at htr
          have hrem := distFn_sub_le C.hA.measurableSet (p := C.a + C.y - C.v) (q := C.b)
            (by linarith [C.ha_ge_one]) (by simp only [s] at hlt; linarith)
          have hFI := C.hFI
          have hFx1 := C.hFx1_sub_Fx
          have hs := C.hs_lt_one
          have ht := C.ht_lt_one
          simp only [F, s] at *
          linarith
        have hu'_le_xm1 : C.u' ≤ C.x - 1 := by
          have := C.hu'_lt_ubm1
          simp only [y, s] at *; linarith [C.hv_sub_u_ge_one]
        have hu'_eq : C.u' = C.x - 1 := le_antisymm hu'_le_xm1 C.hu'_ge_xm1
        have hFx_eq_Fxm1 : C.F C.x = C.F (C.x - 1) := by rw [C.hFx_eq_Fu', hu'_eq]
        have hFvy2_le : C.F (C.v - C.y + 2) ≤ 1 - (C.y - C.v) := by
          have h := distFn_sub_le C.hA.measurableSet (p := 1) (q := C.v - C.y + 2)
            zero_le_one (by linarith [C.hv_ge])
          rw [distFn_eq_zero_of_le_one C.hA1 le_rfl, sub_zero] at h
          simp only [F]; linarith
        simp only [y] at *
        linarith
    have hFv := C.hFv_eq_Fu
    simp only [F, y] at *
    linarith

/-- Final contradiction for `Counterexample`. -/
theorem contradiction (C : Counterexample) : False := by
  have hprep := C.hprep_u_small
  have hwineq := C.hw_ineq
  have htr1 := distFn_translate_le C.hA.measurableSet C.hSF C.hw_mem.1
    (by linarith [C.hw_le_one] : 0 ≤ 2 - C.w) (by linarith [C.hw_nonneg] : 2 - C.w ≤ 2)
    (by linarith [C.ha_gt_two])
  rw [show 2 - C.w + (C.a - 2 + C.w) = C.a by ring,
    show 2 + (C.a - 2 + C.w) = C.a + C.w by ring] at htr1
  -- Translate `(a - 2 + w) + (A ∩ [2 - w, 2]) ⊆ [a, a + 1]`, disjoint from `A`.
  set S := (· + (C.a - 2 + C.w)) '' (C.A ∩ Icc (2 - C.w) 2)
  have hSmeas : MeasurableSet S :=
    (measurableEmbedding_addRight (C.a - 2 + C.w)).measurableSet_image.mpr
      (C.hA.measurableSet.inter measurableSet_Icc)
  have hSsub : S ⊆ Icc C.a (C.a + 1) := by
    rintro _ ⟨r, ⟨_, hr1, hr2⟩, rfl⟩; exact ⟨by linarith, by linarith [C.hw_le_one]⟩
  have hSdisj : Disjoint S C.A := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, ⟨hrA, _⟩, rfl⟩ hA'
    exact C.hSF r hrA (C.a - 2 + C.w) C.hw_mem.1 hA'
  have hSvol : volume.real S = C.F 2 - C.F (2 - C.w) := by
    simp only [S, F]
    rw [distFn_sub_eq C.hA.measurableSet (by linarith [C.hw_le_one]) (by linarith [C.hw_nonneg]),
      Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
  have hle1 := distFn_add_disjoint_le C.hA.measurableSet hSmeas (by linarith [C.ha_ge_one])
    (by linarith) hSsub hSdisj
  have htr2 := distFn_translate_le C.hA.measurableSet C.hSF C.h1A
    (by linarith [C.ha_ge_one]) C.hab (by linarith [C.ha_ge_one])
  have hbp1_gt : C.u + C.b - 1 < C.b + 1 := by linarith [C.hu_lt_two]
  have hbp1_lt : C.b + 1 < C.x := by
    have := C.hy_gt_three; have hs := C.hs_lt_one; simp only [y, s] at this hs; linarith
  have hFx_eq : C.F C.x = C.F (C.b + 1) :=
    distFn_eq_of_disjoint_Ioo C.hA.measurableSet (by linarith [C.hb_ge_one]) hbp1_lt.le
      (C.hgap_x.mono_right (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hbp1_gt.le)))
  have hFI := C.hFI
  have hH := C.hxH
  have hs := C.hs_lt_one
  have ht := C.ht_lt_one
  simp only [F, s] at *
  linarith

end Counterexample

/-- Lemma 2.1 (`key lemma`, FGY26): if `A ⊆ [1, ∞)` is a sum-free finite union of intervals
with `1 ∈ A`, then `F_A(u - 1) + F_A(u) + F_A(u + 1) ≤ u` for all `u ≥ 1`. -/
theorem key_lemma (A : Set ℝ) (hA : IsFinIntervals A) (hSF : SumFree A)
    (hA1 : A ⊆ Ici 1) (h1A : (1 : ℝ) ∈ A) (z : ℝ) (hz1 : 1 ≤ z) :
    volume.real (A ∩ Icc 0 (z - 1)) + volume.real (A ∩ Icc 0 z) +
      volume.real (A ∩ Icc 0 (z + 1)) ≤ z := by
  by_contra hlt
  push Not at hlt
  rcases positive_triple_reduction hA hSF hA1 h1A hz1 hlt with
    ⟨x, ε, hx1, hε, hH, hxm1_sub, hxp1_sub⟩
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hpos_vol : 0 < volume.real (A ∩ Icc 0 (x + 1)) := by
    have hsub : Icc (x - 1 - ε') (x - 1 + ε') ⊆ A ∩ Icc 0 (x + 1) := by
      intro w hw
      have hε'le : ε' ≤ ε := min_le_left _ _
      have hε'1 : ε' ≤ 1 := min_le_right _ _
      have hwA : w ∈ A := hxm1_sub ⟨by linarith [hw.1], by linarith [hw.2]⟩
      exact ⟨hwA, le_trans zero_le_one (hA1 hwA), by linarith [hw.2]⟩
    have hle := measureReal_mono hsub (hA.inter_Icc 0 (x + 1)).measure_ne_top
    rw [Real.volume_real_Icc_of_le (by linarith)] at hle
    linarith
  rcases exists_maxDisc_Icc (hA.inter_Icc 0 (x + 1)) inter_subset_right hpos_vol with
    ⟨a, b, haI, hbI, hab, hIsub, hmax, ht_pos⟩
  have hC : Counterexample := {
    A := A, hA := hA, hSF := hSF, hA1 := hA1, h1A := h1A,
    x := x, ε := ε, hx1 := hx1, hε := hε, hH := hH,
    hxm1_sub := hxm1_sub, hxp1_sub := hxp1_sub,
    a := a, b := b, haA := haI.1, hbA := hbI.1, hab := hab,
    hIsub := hIsub, hmax := hmax, ht_pos := ht_pos
  }
  exact hC.contradiction

end FormalConjecturesProofs.Green3
