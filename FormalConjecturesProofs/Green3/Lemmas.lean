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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Helper Lemmas for Ben Green's Open Problem 3

This file develops the elementary real-analysis and additive-combinatorics infrastructure for
Franchi–Gowers–Yip (2026), *Product-free subsets of $(0,1)$* (arXiv:2607.06073):
- Finite unions of pairwise-disjoint closed intervals (`IsFinIntervals`) and their closure
  properties.
- Interval discrepancy (`disc`, `maxDisc`, `mMinus`, `mPlus`, `discR`, `discL`) and balanced
  intervals (`IsLeftBalanced`, `IsRightBalanced`, `IsBalanced`).
- Section 3.1–3.2 sumset and difference-set lower bounds (`offdiagonal_main2`,
  `diff_self_lower_bound`) and 1D Brunn–Minkowski (`brunn_minkowski_1d`).
- Section 4.1 preparatory lemmas (`discrepancy_maximizer_len_lt_one`, `mMinus_eq_zero_of_mem`,
  `minterv_diff`, `minterv_sum`).
- Reduction of `Green3.green_3` to the key lemma (`green3_of_key_lemma`).
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Pointwise ENNReal

namespace FormalConjecturesProofs.Green3

/-! ### Sum-free sets and finite unions of closed intervals -/

/-- A subset `A ⊆ ℝ` is sum-free if `x + y ∉ A` for all `x, y ∈ A`. -/
def SumFree (A : Set ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A

theorem SumFree.disjoint_add {A : Set ℝ} (h : SumFree A) : Disjoint (A + A) A := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, y, hy, rfl⟩ hz
  exact h x hx y hy hz

theorem SumFree.disjoint_sub {A : Set ℝ} (h : SumFree A) : Disjoint (A - A) A := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, y, hy, rfl⟩ hz
  have h1 : (x - y) + y = x := sub_add_cancel x y
  exact h (x - y) hz y hy (by rwa [h1])

theorem SumFree.disjoint_add_const {A : Set ℝ} (h : SumFree A) {c : ℝ} (hc : c ∈ A) :
    Disjoint A ((· + c) '' A) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨y, hy, rfl⟩
  exact h y hy c hc hx

theorem SumFree.disjoint_sub_const {A : Set ℝ} (h : SumFree A) {c : ℝ} (hc : c ∈ A) :
    Disjoint A ((· - c) '' A) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨y, hy, rfl⟩
  exact h (y - c) hx c hc (by simpa using hy)

/-- A canonical list of pairwise-disjoint nonempty closed intervals, sorted strictly from left
to right. -/
def IsIntervalList : List (ℝ × ℝ) → Prop
  | [] => True
  | [p] => p.1 ≤ p.2
  | p :: q :: rest => p.1 ≤ p.2 ∧ p.2 < q.1 ∧ IsIntervalList (q :: rest)

/-- The union of the closed intervals in a list. -/
def unionIntervals (L : List (ℝ × ℝ)) : Set ℝ :=
  ⋃ p ∈ L, Icc p.1 p.2

/-- `A` is a finite union of pairwise-disjoint nonempty closed intervals. -/
def IsFinIntervals (A : Set ℝ) : Prop :=
  ∃ L : List (ℝ × ℝ), IsIntervalList L ∧ A = unionIntervals L

theorem IsIntervalList.tail {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (h : IsIntervalList (p :: L)) : IsIntervalList L := by
  cases L with
  | nil => trivial
  | cons q rest => exact h.2.2

theorem IsIntervalList.head_le {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (h : IsIntervalList (p :: L)) : p.1 ≤ p.2 := by
  cases L with
  | nil => exact h
  | cons q rest => exact h.1

theorem IsIntervalList.le_of_mem {L : List (ℝ × ℝ)} (h : IsIntervalList L)
    {p : ℝ × ℝ} (hp : p ∈ L) : p.1 ≤ p.2 := by
  induction L with
  | nil => simp at hp
  | cons a rest ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact h.head_le
    · exact ih h.tail hmem

theorem IsIntervalList.lt_of_cons_mem {p : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (h : IsIntervalList (p :: L)) {q : ℝ × ℝ} (hq : q ∈ L) : p.2 < q.1 := by
  induction L generalizing p with
  | nil => simp at hq
  | cons a rest ih =>
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact h.2.1
    · exact lt_trans h.2.1 (lt_of_le_of_lt h.2.2.head_le (ih h.2.2 hmem))

theorem IsIntervalList.pairwise_lt {L : List (ℝ × ℝ)} (h : IsIntervalList L) :
    L.Pairwise (fun p q => p.2 < q.1) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    exact List.Pairwise.cons (fun q hq => h.lt_of_cons_mem hq) (ih h.tail)

theorem isIntervalList_of_pairwise {L : List (ℝ × ℝ)}
    (hle : ∀ p ∈ L, p.1 ≤ p.2) (hpw : L.Pairwise (fun p q => p.2 < q.1)) :
    IsIntervalList L := by
  induction L with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => exact hle a (by simp)
    | cons b tail =>
      refine ⟨hle a (by simp), ?_, ih (fun p hp => hle p (by simp [hp])) hpw.of_cons⟩
      exact (List.pairwise_cons.mp hpw).1 b (by simp)

theorem unionIntervals_nil : unionIntervals [] = ∅ := by
  simp [unionIntervals]

theorem unionIntervals_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    unionIntervals (p :: L) = Icc p.1 p.2 ∪ unionIntervals L := by
  simp [unionIntervals]

theorem unionIntervals_append (L₁ L₂ : List (ℝ × ℝ)) :
    unionIntervals (L₁ ++ L₂) = unionIntervals L₁ ∪ unionIntervals L₂ := by
  ext x
  simp only [unionIntervals, mem_iUnion, mem_union, List.mem_append]
  constructor
  · rintro ⟨p, hp | hp, hx⟩
    · exact Or.inl ⟨p, hp, hx⟩
    · exact Or.inr ⟨p, hp, hx⟩
  · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
    · exact ⟨p, Or.inl hp, hx⟩
    · exact ⟨p, Or.inr hp, hx⟩

theorem unionIntervals_isCompact (L : List (ℝ × ℝ)) : IsCompact (unionIntervals L) := by
  induction L with
  | nil => simp [unionIntervals]
  | cons p rest ih =>
    rw [unionIntervals_cons]
    exact isCompact_Icc.union ih

theorem IsFinIntervals.isCompact {A : Set ℝ} (h : IsFinIntervals A) : IsCompact A := by
  rcases h with ⟨L, _, rfl⟩
  exact unionIntervals_isCompact L

theorem IsFinIntervals.isClosed {A : Set ℝ} (h : IsFinIntervals A) : IsClosed A :=
  h.isCompact.isClosed

theorem IsFinIntervals.measurableSet {A : Set ℝ} (h : IsFinIntervals A) : MeasurableSet A :=
  h.isClosed.measurableSet

theorem IsFinIntervals.measure_ne_top {A : Set ℝ} (h : IsFinIntervals A) : volume A ≠ ⊤ :=
  h.isCompact.measure_lt_top.ne

theorem isFinIntervals_empty : IsFinIntervals ∅ :=
  ⟨[], trivial, by simp [unionIntervals]⟩

theorem isFinIntervals_Icc {a b : ℝ} (h : a ≤ b) : IsFinIntervals (Icc a b) :=
  ⟨[(a, b)], h, by simp [unionIntervals]⟩

/-- Intersect a list of intervals with `Icc u v`. -/
noncomputable def clipIntervalList (u v : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: rest =>
    if max p.1 u ≤ min p.2 v then (max p.1 u, min p.2 v) :: clipIntervalList u v rest
    else clipIntervalList u v rest

theorem mem_clipIntervalList {u v : ℝ} {L : List (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ clipIntervalList u v L ↔
      ∃ p ∈ L, max p.1 u ≤ min p.2 v ∧ q = (max p.1 u, min p.2 v) := by
  induction L with
  | nil => simp [clipIntervalList]
  | cons a rest ih =>
    simp only [clipIntervalList]
    split_ifs with h
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨p, hp, hle, rfl⟩)
        · exact ⟨a, Or.inl rfl, h, rfl⟩
        · exact ⟨p, Or.inr hp, hle, rfl⟩
      · rintro ⟨p, rfl | hp, hle, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨p, hp, hle, rfl⟩
    · simp only [List.mem_cons, ih]
      constructor
      · rintro ⟨p, hp, hle, rfl⟩
        exact ⟨p, Or.inr hp, hle, rfl⟩
      · rintro ⟨p, rfl | hp, hle, rfl⟩
        · exact absurd hle h
        · exact ⟨p, hp, hle, rfl⟩

theorem clipIntervalList_isIntervalList {u v : ℝ} {L : List (ℝ × ℝ)}
    (hL : IsIntervalList L) : IsIntervalList (clipIntervalList u v L) := by
  apply isIntervalList_of_pairwise
  · intro q hq
    rcases mem_clipIntervalList.mp hq with ⟨p, _, hle, rfl⟩
    exact hle
  · induction L with
    | nil => simp [clipIntervalList]
    | cons a rest ih =>
      simp only [clipIntervalList]
      split_ifs with ha
      · refine List.Pairwise.cons ?_ (ih hL.tail)
        intro q hq
        rcases mem_clipIntervalList.mp hq with ⟨p, hp, _, rfl⟩
        exact lt_of_le_of_lt (min_le_left _ _)
          (lt_of_lt_of_le (hL.lt_of_cons_mem hp) (le_max_left _ _))
      · exact ih hL.tail

theorem unionIntervals_clipIntervalList (u v : ℝ) (L : List (ℝ × ℝ)) :
    unionIntervals (clipIntervalList u v L) = unionIntervals L ∩ Icc u v := by
  ext x
  simp only [unionIntervals, mem_iUnion, mem_inter_iff, mem_Icc, mem_clipIntervalList]
  constructor
  · rintro ⟨q, ⟨p, hp, _, rfl⟩, hx1, hx2⟩
    exact ⟨⟨p, hp, (le_max_left _ _).trans hx1, hx2.trans (min_le_left _ _)⟩,
      (le_max_right _ _).trans hx1, hx2.trans (min_le_right _ _)⟩
  · rintro ⟨⟨p, hp, hp1, hp2⟩, hu, hv⟩
    have hle : max p.1 u ≤ min p.2 v := le_trans (max_le hp1 hu) (le_min hp2 hv)
    exact ⟨(max p.1 u, min p.2 v), ⟨p, hp, hle, rfl⟩, max_le hp1 hu, le_min hp2 hv⟩

theorem IsFinIntervals.inter_Icc {A : Set ℝ} (h : IsFinIntervals A) (u v : ℝ) :
    IsFinIntervals (A ∩ Icc u v) := by
  rcases h with ⟨L, hL, rfl⟩
  exact ⟨clipIntervalList u v L, clipIntervalList_isIntervalList hL,
    (unionIntervals_clipIntervalList u v L).symm⟩

theorem IsFinIntervals.inter {A B : Set ℝ} (hA : IsFinIntervals A) (hB : IsFinIntervals B) :
    IsFinIntervals (A ∩ B) := by
  rcases hA with ⟨L₁, hL₁, rfl⟩
  rcases hB with ⟨L₂, hL₂, rfl⟩
  refine ⟨L₂.flatMap (fun q => clipIntervalList q.1 q.2 L₁), ?_, ?_⟩
  · apply isIntervalList_of_pairwise
    · intro r hr
      rcases List.mem_flatMap.mp hr with ⟨q, _, hq⟩
      rcases mem_clipIntervalList.mp hq with ⟨p, _, hle, rfl⟩
      exact hle
    · induction L₂ with
      | nil => simp
      | cons q rest ih =>
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨(clipIntervalList_isIntervalList hL₁).pairwise_lt, ih hL₂.tail, ?_⟩
        intro r₁ hr₁ r₂ hr₂
        rcases mem_clipIntervalList.mp hr₁ with ⟨p₁, _, _, rfl⟩
        rcases List.mem_flatMap.mp hr₂ with ⟨q₂, hq₂, hr₂'⟩
        rcases mem_clipIntervalList.mp hr₂' with ⟨p₂, _, _, rfl⟩
        exact lt_of_le_of_lt (min_le_right _ _)
          (lt_of_lt_of_le (hL₂.lt_of_cons_mem hq₂) (le_max_right _ _))
  · ext x
    simp only [unionIntervals, mem_inter_iff, mem_iUnion, List.mem_flatMap, mem_clipIntervalList]
    constructor
    · rintro ⟨⟨p, hp, hxp⟩, ⟨q, hq, hxq⟩⟩
      have hle : max p.1 q.1 ≤ min p.2 q.2 :=
        le_trans (max_le hxp.1 hxq.1) (le_min hxp.2 hxq.2)
      exact ⟨(max p.1 q.1, min p.2 q.2), ⟨q, hq, p, hp, hle, rfl⟩,
        max_le hxp.1 hxq.1, le_min hxp.2 hxq.2⟩
    · rintro ⟨r, ⟨q, hq, p, hp, _, rfl⟩, hx1, hx2⟩
      exact ⟨⟨p, hp, (le_max_left _ _).trans hx1, hx2.trans (min_le_left _ _)⟩,
        ⟨q, hq, (le_max_right _ _).trans hx1, hx2.trans (min_le_right _ _)⟩⟩

theorem IsFinIntervals.neg {A : Set ℝ} (h : IsFinIntervals A) : IsFinIntervals (-A) := by
  rcases h with ⟨L, hL, rfl⟩
  let L' : List (ℝ × ℝ) := L.reverse.map (fun p => (-p.2, -p.1))
  refine ⟨L', ?_, ?_⟩
  · apply isIntervalList_of_pairwise
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact neg_le_neg (hL.le_of_mem (List.mem_reverse.mp hp))
    · rw [List.pairwise_map]
      have hrev : L.reverse.Pairwise (fun p q => q.2 < p.1) := by
        rw [List.pairwise_reverse]
        exact hL.pairwise_lt
      exact hrev.imp (fun {p q} hpq => neg_lt_neg hpq)
  · ext x
    simp only [Set.mem_neg, unionIntervals, mem_iUnion, mem_Icc, L', List.mem_map,
      List.mem_reverse]
    constructor
    · rintro ⟨p, hp, h1, h2⟩
      exact ⟨(-p.2, -p.1), ⟨p, hp, rfl⟩, by linarith, by linarith⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, h1, h2⟩
      exact ⟨p, hp, by linarith, by linarith⟩

theorem IsFinIntervals.add_const {A : Set ℝ} (h : IsFinIntervals A) (c : ℝ) :
    IsFinIntervals ((· + c) '' A) := by
  rcases h with ⟨L, hL, rfl⟩
  refine ⟨L.map (fun p => (p.1 + c, p.2 + c)), ?_, ?_⟩
  · apply isIntervalList_of_pairwise
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      linarith [hL.le_of_mem hp]
    · rw [List.pairwise_map]
      exact hL.pairwise_lt.imp (fun {p q} hpq => by linarith)
  · ext x
    simp only [mem_image, unionIntervals, mem_iUnion, mem_Icc, List.mem_map]
    constructor
    · rintro ⟨y, ⟨p, hp, h1, h2⟩, rfl⟩
      exact ⟨(p.1 + c, p.2 + c), ⟨p, hp, rfl⟩, by linarith, by linarith⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, h1, h2⟩
      exact ⟨x - c, ⟨p, hp, by linarith, by linarith⟩, by ring⟩

theorem IsFinIntervals.smul_pos {A : Set ℝ} (h : IsFinIntervals A) {c : ℝ} (hc : 0 < c) :
    IsFinIntervals ((c * ·) '' A) := by
  rcases h with ⟨L, hL, rfl⟩
  refine ⟨L.map (fun p => (c * p.1, c * p.2)), ?_, ?_⟩
  · apply isIntervalList_of_pairwise
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact mul_le_mul_of_nonneg_left (hL.le_of_mem hp) hc.le
    · rw [List.pairwise_map]
      exact hL.pairwise_lt.imp (fun {p q} hpq => mul_lt_mul_of_pos_left hpq hc)
  · ext x
    simp only [mem_image, unionIntervals, mem_iUnion, mem_Icc, List.mem_map]
    constructor
    · rintro ⟨y, ⟨p, hp, h1, h2⟩, rfl⟩
      exact ⟨(c * p.1, c * p.2), ⟨p, hp, rfl⟩,
        mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, h1, h2⟩
      refine ⟨x / c, ⟨p, hp, ?_, ?_⟩, mul_div_cancel₀ x hc.ne'⟩
      · exact (le_div_iff₀ hc).mpr (by linarith)
      · exact (div_le_iff₀ hc).mpr (by linarith)

theorem volume_real_unionIntervals {L : List (ℝ × ℝ)} (hL : IsIntervalList L) :
    volume.real (unionIntervals L) = (L.map (fun p => p.2 - p.1)).sum := by
  induction L with
  | nil => simp [unionIntervals]
  | cons p rest ih =>
    have hdisj : Disjoint (Icc p.1 p.2) (unionIntervals rest) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [unionIntervals, mem_iUnion, mem_Icc] at hx2
      rcases hx2 with ⟨q, hq, hq1, _⟩
      have hlt : p.2 < q.1 := hL.lt_of_cons_mem hq
      linarith [hx1.2]
    rw [unionIntervals_cons, List.map_cons, List.sum_cons,
      measureReal_union hdisj (unionIntervals_isCompact rest).isClosed.measurableSet
        isCompact_Icc.measure_lt_top.ne (unionIntervals_isCompact rest).measure_lt_top.ne,
      Real.volume_real_Icc_of_le hL.head_le, ih hL.tail]

theorem IsFinIntervals.exists_Icc_subset_of_volume_pos {A : Set ℝ} (h : IsFinIntervals A)
    (hpos : 0 < volume.real A) :
    ∃ x ε : ℝ, 0 < ε ∧ Icc (x - ε) (x + ε) ⊆ A := by
  rcases h with ⟨L, hL, rfl⟩
  rw [volume_real_unionIntervals hL] at hpos
  have hex : ∃ p ∈ L, 0 < p.2 - p.1 := by
    by_contra hall
    push Not at hall
    have hle : ∀ M : List (ℝ × ℝ), (∀ p ∈ M, p.2 - p.1 ≤ 0) →
        (M.map (fun p => p.2 - p.1)).sum ≤ 0 := by
      intro M hM
      induction M with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons]
        have h1 : a.2 - a.1 ≤ 0 := hM a (by simp)
        have h2 : (rest.map (fun p => p.2 - p.1)).sum ≤ 0 :=
          ih (fun p hp => hM p (by simp [hp]))
        linarith
    linarith [hle L hall]
  rcases hex with ⟨p, hp, hlt⟩
  refine ⟨(p.1 + p.2) / 2, (p.2 - p.1) / 2, by linarith, ?_⟩
  intro y hy
  simp only [unionIntervals, mem_iUnion, mem_Icc]
  exact ⟨p, hp, by linarith [hy.1], by linarith [hy.2]⟩

/-! ### 1D Brunn–Minkowski inequality -/

/-- One-dimensional Brunn–Minkowski inequality for nonempty compact sets `S, T ⊆ ℝ`. -/
theorem brunn_minkowski_1d {S T : Set ℝ} (hS : IsCompact S) (hT : IsCompact T)
    (hSne : S.Nonempty) (hTne : T.Nonempty) :
    volume.real S + volume.real T ≤ volume.real (S + T) := by
  set t₀ := sInf T
  set s₁ := sSup S
  have ht₀ : t₀ ∈ T := hT.sInf_mem hTne
  have hs₁ : s₁ ∈ S := hS.sSup_mem hSne
  let S' : Set ℝ := (· + t₀) '' S
  let T' : Set ℝ := (s₁ + ·) '' (T \ {t₀})
  have hS'sub : S' ⊆ S + T := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hs, t₀, ht₀, rfl⟩
  have hT'sub : T' ⊆ S + T := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨s₁, hs₁, t, ht.1, rfl⟩
  have hdisj : Disjoint S' T' := by
    rw [Set.disjoint_left]
    rintro x ⟨s, hs, rfl⟩ ⟨t, ⟨ht, hne⟩, heq⟩
    have hsle : s ≤ s₁ := le_csSup hS.bddAbove hs
    have htle : t₀ ≤ t := csInf_le hT.bddBelow ht
    have htlt : t₀ < t := lt_of_le_of_ne htle (Ne.symm hne)
    linarith
  have hST_compact : IsCompact (S + T) := hS.add hT
  have hT'_meas : MeasurableSet T' := by
    have hTdiff : MeasurableSet (T \ {t₀}) :=
      hT.isClosed.measurableSet.diff (measurableSet_singleton t₀)
    exact (measurableEmbedding_addLeft s₁).measurableSet_image.mpr hTdiff
  have hS'_ne_top : volume S' ≠ ⊤ :=
    (hS.image (continuous_add_const t₀)).measure_lt_top.ne
  have hT'_ne_top : volume T' ≠ ⊤ := by
    have hsub : T' ⊆ (s₁ + ·) '' T := image_mono sdiff_subset
    exact (lt_of_le_of_lt (measure_mono hsub)
      (hT.image (continuous_const_add s₁)).measure_lt_top).ne
  have hvolS' : volume.real S' = volume.real S := by
    simp [S', Measure.real, image_add_right, measure_preimage_add_right]
  have hvolT' : volume.real T' = volume.real T := by
    have h1 : volume.real (T \ {t₀}) = volume.real T := by
      rw [Measure.real, Measure.real, measure_sdiff_null (measure_singleton t₀)]
    rw [← h1]
    have h2 : T' = ((-s₁) + ·) ⁻¹' (T \ {t₀}) := image_add_left
    rw [Measure.real, Measure.real, h2, measure_preimage_add]
  calc
    volume.real S + volume.real T = volume.real S' + volume.real T' := by
      rw [hvolS', hvolT']
    _ = volume.real (S' ∪ T') :=
      (measureReal_union hdisj hT'_meas hS'_ne_top hT'_ne_top).symm
    _ ≤ volume.real (S + T) :=
      measureReal_mono (union_subset hS'sub hT'sub) hST_compact.measure_lt_top.ne

/-! ### Interval discrepancy and connectedness intersection lemma -/

/-- Positive interval discrepancy of `A` on `[a, b]`: `2 |A ∩ [a, b]| - (b - a)`. -/
noncomputable def disc (A : Set ℝ) (a b : ℝ) : ℝ :=
  2 * volume.real (A ∩ Icc a b) - (b - a)

theorem disc_self (A : Set ℝ) (a : ℝ) : disc A a a = 0 := by
  rw [disc, Icc_self, Measure.real, measure_mono_null inter_subset_right (measure_singleton a)]
  simp

theorem volume_real_inter_Ioc_eq_Icc (A : Set ℝ) (a b : ℝ) :
    volume.real (A ∩ Ioc a b) = volume.real (A ∩ Icc a b) := by
  have hdiff : (A ∩ Icc a b) \ (A ∩ Ioc a b) ⊆ {a} := by
    rintro x ⟨⟨hxA, hx1, hx2⟩, hnot⟩
    by_contra hne
    exact hnot ⟨hxA, lt_of_le_of_ne hx1 (Ne.symm hne), hx2⟩
  have hnull : volume ((A ∩ Icc a b) \ (A ∩ Ioc a b)) = 0 :=
    measure_mono_null hdiff (measure_singleton a)
  have hsub : A ∩ Ioc a b ⊆ A ∩ Icc a b := inter_subset_inter_right A Ioc_subset_Icc_self
  have hunion : (A ∩ Ioc a b) ∪ ((A ∩ Icc a b) \ (A ∩ Ioc a b)) = A ∩ Icc a b :=
    union_sdiff_cancel hsub
  have hvol : volume (A ∩ Ioc a b) = volume (A ∩ Icc a b) :=
    le_antisymm (measure_mono hsub)
      (by rw [← hunion]; exact (measure_union_le _ _).trans (by rw [hnull, add_zero]))
  rw [Measure.real, Measure.real, hvol]

theorem volume_real_inter_Icc_add {A : Set ℝ} (hA : MeasurableSet A)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume.real (A ∩ Icc a b) + volume.real (A ∩ Icc b c) = volume.real (A ∩ Icc a c) := by
  rw [← volume_real_inter_Ioc_eq_Icc A b c]
  have hunion : (A ∩ Icc a b) ∪ (A ∩ Ioc b c) = A ∩ Icc a c := by
    rw [← inter_union_distrib_left, Icc_union_Ioc_eq_Icc hab hbc]
  have hdisj : Disjoint (A ∩ Icc a b) (A ∩ Ioc b c) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, hxb⟩ ⟨_, hbx, _⟩
    linarith
  have hfin1 : volume (A ∩ Icc a b) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have hfin2 : volume (A ∩ Ioc b c) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (inter_subset_right.trans Ioc_subset_Icc_self))
      isCompact_Icc.measure_lt_top).ne
  rw [← hunion, measureReal_union hdisj (hA.inter measurableSet_Ioc) hfin1 hfin2]

theorem disc_add_disc {A : Set ℝ} (hA : MeasurableSet A)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    disc A a b + disc A b c = disc A a c := by
  simp only [disc]
  have h := volume_real_inter_Icc_add hA hab hbc
  linarith

theorem disc_le_len {A : Set ℝ} {a b : ℝ} (hab : a ≤ b) : disc A a b ≤ b - a := by
  have h : volume.real (A ∩ Icc a b) ≤ volume.real (Icc a b) :=
    measureReal_mono inter_subset_right isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_real_Icc_of_le hab] at h
  simp only [disc]
  linarith

theorem neg_len_le_disc {A : Set ℝ} {a b : ℝ} : -(b - a) ≤ disc A a b := by
  simp only [disc]
  have h : 0 ≤ volume.real (A ∩ Icc a b) := measureReal_nonneg
  linarith

theorem disc_mono {A B : Set ℝ} (hAB : A ⊆ B) (a b : ℝ) : disc A a b ≤ disc B a b := by
  simp only [disc]
  have h : volume.real (A ∩ Icc a b) ≤ volume.real (B ∩ Icc a b) :=
    measureReal_mono (inter_subset_inter_left (Icc a b) hAB)
      (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  linarith

theorem disc_eq_neg_len_of_disjoint {A : Set ℝ} {a b : ℝ} (hd : Disjoint A (Icc a b)) :
    disc A a b = -(b - a) := by
  simp [disc, hd.inter_eq]

theorem disc_eq_len_of_subset {A : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ A) :
    disc A a b = b - a := by
  simp only [disc, inter_eq_right.mpr hsub, Real.volume_real_Icc_of_le hab]
  ring

theorem disc_neg (A : Set ℝ) (a b : ℝ) : disc (-A) (-b) (-a) = disc A a b := by
  simp only [disc]
  have hset : (-A) ∩ Icc (-b) (-a) = Neg.neg ⁻¹' (A ∩ Icc a b) := by
    ext x
    simp only [mem_inter_iff, Set.mem_neg, mem_Icc, mem_preimage]
    constructor <;> rintro ⟨hx, h1, h2⟩ <;> exact ⟨hx, by linarith, by linarith⟩
  rw [hset, Measure.real, Measure.real, Measure.measure_preimage_neg]
  ring

theorem disc_add_const (A : Set ℝ) (a b c : ℝ) :
    disc ((· + c) '' A) (a + c) (b + c) = disc A a b := by
  simp only [disc]
  have hset : ((· + c) '' A) ∩ Icc (a + c) (b + c) = (· + (-c)) ⁻¹' (A ∩ Icc a b) := by
    ext x
    simp only [mem_inter_iff, mem_image, mem_Icc, mem_preimage]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h1, h2⟩
      exact ⟨by simpa using hy, by linarith, by linarith⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨x + -c, hx, by ring⟩, by linarith, by linarith⟩
  rw [hset, Measure.real, Measure.real, measure_preimage_add_right]
  ring

theorem exists_nonempty_Ioo_subset_inter_Icc {u v w δ : ℝ} (huv : u < v)
    (hw : w ∈ Icc u v) (hδ : 0 < δ) :
    ∃ p q : ℝ, p < q ∧ Ioo p q ⊆ Ioo (w - δ) (w + δ) ∩ Icc u v := by
  refine ⟨max u (w - δ), min v (w + δ), ?_, ?_⟩
  · simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨huv, by linarith [hw.2]⟩, ⟨by linarith [hw.1], by linarith⟩⟩
  · intro x hx
    exact ⟨⟨lt_of_le_of_lt (le_max_right _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩,
      ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx.1),
        le_of_lt (lt_of_lt_of_le hx.2 (min_le_left _ _))⟩⟩

theorem subset_of_disc_eq_len {A : Set ℝ} (hA : IsClosed A) {a b : ℝ} (hab : a < b)
    (heq : disc A a b = b - a) : Icc a b ⊆ A := by
  intro w hw
  by_contra hwA
  rcases Metric.isOpen_iff.mp hA.isOpen_compl w hwA with ⟨δ, hδ, hball⟩
  rcases exists_nonempty_Ioo_subset_inter_Icc hab hw hδ with ⟨p, q, hpq, hsub⟩
  have hdisj : Disjoint (A ∩ Icc a b) (Ioo p q) := by
    rw [Set.disjoint_left]
    intro x hxA hxI
    have hxw : x ∈ Ioo (w - δ) (w + δ) := (hsub hxI).1
    have hdist : dist x w < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hxw.1], by linarith [hxw.2]⟩
    exact hball hdist hxA.1
  have hunion : (A ∩ Icc a b) ∪ Ioo p q ⊆ Icc a b :=
    union_subset inter_subset_right (hsub.trans inter_subset_right)
  have hfin1 : volume (A ∩ Icc a b) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have hfin2 : volume (Ioo p q) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top).ne
  have hle : volume.real (A ∩ Icc a b) + volume.real (Ioo p q) ≤ volume.real (Icc a b) := by
    rw [← measureReal_union hdisj measurableSet_Ioo hfin1 hfin2]
    exact measureReal_mono hunion isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_real_Ioo_of_le hpq.le, Real.volume_real_Icc_of_le hab.le] at hle
  simp only [disc] at heq
  linarith

/-- Connectedness intersection lemma: if `S, T` are closed, both meet `[u, v]` (`u < v`),
and `disc S u v + disc T u v ≥ 0`, then `S ∩ T ∩ [u, v]` is nonempty. -/
theorem closed_inter_nonempty_of_disc_add_nonneg {S T : Set ℝ} (hS : IsClosed S) (hT : IsClosed T)
    {u v : ℝ} (huv : u < v) (hSne : (S ∩ Icc u v).Nonempty) (hTne : (T ∩ Icc u v).Nonempty)
    (hdisc : 0 ≤ disc S u v + disc T u v) : (S ∩ T ∩ Icc u v).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : Disjoint (S ∩ Icc u v) (T ∩ Icc u v) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hxS, hxu⟩, ⟨hxT, _⟩⟩
    have hx : x ∈ S ∩ T ∩ Icc u v := ⟨⟨hxS, hxT⟩, hxu⟩
    rw [hemp] at hx
    exact hx
  have hnot_cov : ¬ Icc u v ⊆ (S ∩ Icc u v) ∪ (T ∩ Icc u v) := by
    intro hcov
    have hconn := isConnected_Icc huv.le
    have hSo : IsOpen (S ∩ Icc u v)ᶜ := (hS.inter isClosed_Icc).isOpen_compl
    have hTo : IsOpen (T ∩ Icc u v)ᶜ := (hT.inter isClosed_Icc).isOpen_compl
    have hcov' : Icc u v ⊆ (S ∩ Icc u v)ᶜ ∪ (T ∩ Icc u v)ᶜ := by
      intro x _
      by_cases hxS : x ∈ S ∩ Icc u v
      · right; exact fun hxT => Set.disjoint_left.mp hdisj hxS hxT
      · left; exact hxS
    have h1 : (Icc u v ∩ (S ∩ Icc u v)ᶜ).Nonempty := by
      rcases hTne with ⟨x, hxT, hxI⟩
      exact ⟨x, hxI, fun hxS => Set.disjoint_left.mp hdisj hxS ⟨hxT, hxI⟩⟩
    have h2 : (Icc u v ∩ (T ∩ Icc u v)ᶜ).Nonempty := by
      rcases hSne with ⟨x, hxS, hxI⟩
      exact ⟨x, hxI, fun hxT => Set.disjoint_left.mp hdisj ⟨hxS, hxI⟩ hxT⟩
    rcases hconn.isPreconnected _ _ hSo hTo hcov' h1 h2 with ⟨x, hxI, hxnotS, hxnotT⟩
    rcases hcov hxI with hxS | hxT
    · exact hxnotS hxS
    · exact hxnotT hxT
  rw [not_subset] at hnot_cov
  rcases hnot_cov with ⟨w, hwI, hwU⟩
  have hUcl : IsClosed ((S ∩ Icc u v) ∪ (T ∩ Icc u v)) :=
    (hS.inter isClosed_Icc).union (hT.inter isClosed_Icc)
  rcases Metric.isOpen_iff.mp hUcl.isOpen_compl w hwU with ⟨δ, hδ, hball⟩
  rcases exists_nonempty_Ioo_subset_inter_Icc huv hwI hδ with ⟨p, q, hpq, hsub⟩
  have hdisjU : Disjoint ((S ∩ Icc u v) ∪ (T ∩ Icc u v)) (Ioo p q) := by
    rw [Set.disjoint_left]
    intro x hxU hxI
    have hxw : x ∈ Ioo (w - δ) (w + δ) := (hsub hxI).1
    have hdist : dist x w < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hxw.1], by linarith [hxw.2]⟩
    exact hball hdist hxU
  have hfinS : volume (S ∩ Icc u v) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have hfinT : volume (T ∩ Icc u v) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have hfinU : volume ((S ∩ Icc u v) ∪ (T ∩ Icc u v)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (union_subset inter_subset_right inter_subset_right))
      isCompact_Icc.measure_lt_top).ne
  have hfinI : volume (Ioo p q) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top).ne
  have hle : volume.real (S ∩ Icc u v) + volume.real (T ∩ Icc u v) + volume.real (Ioo p q) ≤
      volume.real (Icc u v) := by
    rw [← measureReal_union hdisj (hT.inter isClosed_Icc).measurableSet hfinS hfinT,
      ← measureReal_union hdisjU measurableSet_Ioo hfinU hfinI]
    exact measureReal_mono
      (union_subset (union_subset inter_subset_right inter_subset_right)
        (hsub.trans inter_subset_right))
      isCompact_Icc.measure_lt_top.ne
  rw [Real.volume_real_Ioo_of_le hpq.le, Real.volume_real_Icc_of_le huv.le] at hle
  simp only [disc] at hdisc
  linarith

/-! ### Continuity of `disc`, `maxDisc`, `mMinus`, `mPlus`, `discR`, `discL` -/

theorem volume_real_inter_Icc_diff_le (A : Set ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    |volume.real (A ∩ Icc a₁ b₁) - volume.real (A ∩ Icc a₂ b₂)| ≤
      |a₁ - a₂| + |b₁ - b₂| := by
  have hstep : ∀ x₁ y₁ x₂ y₂ : ℝ,
      volume.real (A ∩ Icc x₁ y₁) - volume.real (A ∩ Icc x₂ y₂) ≤
        |x₁ - x₂| + |y₁ - y₂| := by
    intro x₁ y₁ x₂ y₂
    by_cases hxy : x₁ ≤ y₁
    · have hsub : A ∩ Icc x₁ y₁ ⊆
          (A ∩ Icc x₂ y₂) ∪ Icc (min x₁ x₂) (max x₁ x₂) ∪ Icc (min y₁ y₂) (max
            y₁ y₂) := by
        intro t ⟨htA, ht1, ht2⟩
        by_cases h1 : t < x₂
        · left; right; exact ⟨le_trans (min_le_left _ _) ht1,
          le_trans h1.le (le_max_right _ _)⟩
        · by_cases h2 : y₂ < t
          · right; exact ⟨le_trans (min_le_right _ _) h2.le, le_trans ht2 (le_max_left _ _)⟩
          · left; left; exact ⟨htA, not_lt.mp h1, not_lt.mp h2⟩
      have hfinA : volume (A ∩ Icc x₂ y₂) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
      have hfin1 : volume (Icc (min x₁ x₂) (max x₁ x₂)) ≠ ⊤ :=
        isCompact_Icc.measure_lt_top.ne
      have hfin2 : volume (Icc (min y₁ y₂) (max y₁ y₂)) ≠ ⊤ :=
        isCompact_Icc.measure_lt_top.ne
      have hfinU : volume ((A ∩ Icc x₂ y₂) ∪ Icc (min x₁ x₂) (max x₁ x₂)) ≠ ⊤ :=
        measure_union_ne_top hfinA hfin1
      have hle := measureReal_mono hsub (measure_union_ne_top hfinU hfin2)
      have hu1 := measureReal_union_le (μ := volume)
        ((A ∩ Icc x₂ y₂) ∪ Icc (min x₁ x₂) (max x₁ x₂)) (Icc (min y₁ y₂) (max
          y₁ y₂))
      have hu2 := measureReal_union_le (μ := volume)
        (A ∩ Icc x₂ y₂) (Icc (min x₁ x₂) (max x₁ x₂))
      rw [Real.volume_real_Icc_of_le (min_le_max), max_sub_min_eq_abs, abs_sub_comm] at hu1 hu2
      linarith
    · have hemp : Icc x₁ y₁ = ∅ := Icc_eq_empty hxy
      rw [hemp, inter_empty, measureReal_empty]
      have h0 : 0 ≤ volume.real (A ∩ Icc x₂ y₂) := measureReal_nonneg
      have h1 : 0 ≤ |x₁ - x₂| := abs_nonneg _
      have h2 : 0 ≤ |y₁ - y₂| := abs_nonneg _
      linarith
  rw [abs_le]
  refine ⟨?_, hstep a₁ b₁ a₂ b₂⟩
  have h2 := hstep a₂ b₂ a₁ b₁
  rw [abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁] at h2
  linarith

theorem continuous_disc (A : Set ℝ) : Continuous (fun p : ℝ × ℝ => disc A p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 6, by linarith, fun q hq => ?_⟩
  rw [Real.dist_eq]
  have h1 : |q.1 - p.1| < ε / 6 := lt_of_le_of_lt (le_max_left _ _) hq
  have h2 : |q.2 - p.2| < ε / 6 := lt_of_le_of_lt (le_max_right _ _) hq
  have hvol := volume_real_inter_Icc_diff_le A q.1 q.2 p.1 p.2
  simp only [disc]
  have htri :
      |2 * volume.real (A ∩ Icc q.1 q.2) - (q.2 - q.1) -
        (2 * volume.real (A ∩ Icc p.1 p.2) - (p.2 - p.1))| ≤
      2 * |volume.real (A ∩ Icc q.1 q.2) - volume.real (A ∩ Icc p.1 p.2)| +
        |q.2 - p.2| + |q.1 - p.1| := by
    have heq :
        2 * volume.real (A ∩ Icc q.1 q.2) - (q.2 - q.1) -
          (2 * volume.real (A ∩ Icc p.1 p.2) - (p.2 - p.1)) =
        2 * (volume.real (A ∩ Icc q.1 q.2) - volume.real (A ∩ Icc p.1 p.2)) -
          (q.2 - p.2) + (q.1 - p.1) := by ring
    rw [heq]
    calc
      |2 * (volume.real (A ∩ Icc q.1 q.2) - volume.real (A ∩ Icc p.1 p.2)) -
          (q.2 - p.2) + (q.1 - p.1)|
        ≤ |2 * (volume.real (A ∩ Icc q.1 q.2) - volume.real (A ∩ Icc p.1 p.2)) -
            (q.2 - p.2)| + |q.1 - p.1| := abs_add_le _ _
      _ ≤ |2 * (volume.real (A ∩ Icc q.1 q.2) - volume.real (A ∩ Icc p.1 p.2))| +
            |q.2 - p.2| + |q.1 - p.1| := by
              have hsub :
                  |2 * (volume.real (A ∩ Icc q.1 q.2) - volume.real (A ∩ Icc p.1 p.2)) -
                    (q.2 - p.2)| ≤
                  |2 * (volume.real (A ∩ Icc q.1 q.2) - volume.real (A ∩ Icc p.1 p.2))| +
                    |q.2 - p.2| := by
                rw [sub_eq_add_neg]
                exact (abs_add_le _ _).trans (by rw [abs_neg])
              linarith
      _ = 2 * |volume.real (A ∩ Icc q.1 q.2) - volume.real (A ∩ Icc p.1 p.2)| +
            |q.2 - p.2| + |q.1 - p.1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Maximum interval discrepancy `d(A) = sup_{a ≤ b} disc A a b`. -/
noncomputable def maxDisc (A : Set ℝ) : ℝ :=
  sSup {r : ℝ | ∃ a b, a ≤ b ∧ r = disc A a b}

/-- Left-anchored discrepancy at `z`: `m_A^-(z) = sup_{x ≤ z} disc A x z`. -/
noncomputable def mMinus (A : Set ℝ) (z : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x, x ≤ z ∧ r = disc A x z}

/-- Right-anchored discrepancy at `z`: `m_A^+(z) = sup_{z ≤ x} disc A z x`. -/
noncomputable def mPlus (A : Set ℝ) (z : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x, z ≤ x ∧ r = disc A z x}

/-- Right discrepancy `d_R(A) = m_A^-(sup A)`. -/
noncomputable def discR (A : Set ℝ) : ℝ := mMinus A (sSup A)

/-- Left discrepancy `d_L(A) = m_A^+(inf A)`. -/
noncomputable def discL (A : Set ℝ) : ℝ := mPlus A (sInf A)

theorem bddAbove_disc_set {A : Set ℝ} (hA : volume A ≠ ⊤) :
    BddAbove {r : ℝ | ∃ a b, a ≤ b ∧ r = disc A a b} := by
  refine ⟨2 * volume.real A, ?_⟩
  rintro r ⟨a, b, hab, rfl⟩
  simp only [disc]
  have h : volume.real (A ∩ Icc a b) ≤ volume.real A :=
    measureReal_mono inter_subset_left hA
  linarith

theorem disc_le_maxDisc {A : Set ℝ} (hA : volume A ≠ ⊤) {a b : ℝ} (hab : a ≤ b) :
    disc A a b ≤ maxDisc A :=
  le_csSup (bddAbove_disc_set hA) ⟨a, b, hab, rfl⟩

theorem maxDisc_nonneg {A : Set ℝ} (hA : volume A ≠ ⊤) : 0 ≤ maxDisc A := by
  have h := disc_le_maxDisc hA (le_refl (0 : ℝ))
  rwa [disc_self] at h

theorem maxDisc_mono {A B : Set ℝ} (hB : volume B ≠ ⊤) (hAB : A ⊆ B) :
    maxDisc A ≤ maxDisc B := by
  have hne : {r : ℝ | ∃ a b, a ≤ b ∧ r = disc A a b}.Nonempty :=
    ⟨0, 0, 0, le_refl 0, (disc_self A 0).symm⟩
  refine csSup_le hne ?_
  rintro r ⟨a, b, hab, rfl⟩
  exact (disc_mono hAB a b).trans (disc_le_maxDisc hB hab)

theorem maxDisc_neg (A : Set ℝ) : maxDisc (-A) = maxDisc A := by
  have hset : {r : ℝ | ∃ a b, a ≤ b ∧ r = disc (-A) a b} =
      {r : ℝ | ∃ a b, a ≤ b ∧ r = disc A a b} := by
    ext r
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨-b, -a, neg_le_neg hab, by rw [← disc_neg A (-b) (-a), neg_neg, neg_neg]⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨-b, -a, neg_le_neg hab, (disc_neg A a b).symm⟩
  simp only [maxDisc, hset]

theorem bddAbove_mMinus_set {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    BddAbove {r : ℝ | ∃ x, x ≤ z ∧ r = disc A x z} := by
  refine ⟨2 * volume.real A, ?_⟩
  rintro r ⟨x, hxz, rfl⟩
  simp only [disc]
  have h : volume.real (A ∩ Icc x z) ≤ volume.real A :=
    measureReal_mono inter_subset_left hA
  linarith

theorem disc_le_mMinus {A : Set ℝ} (hA : volume A ≠ ⊤) {x z : ℝ} (hxz : x ≤ z) :
    disc A x z ≤ mMinus A z :=
  le_csSup (bddAbove_mMinus_set hA z) ⟨x, hxz, rfl⟩

theorem mMinus_nonneg {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) : 0 ≤ mMinus A z := by
  have h := disc_le_mMinus hA (le_refl z)
  rwa [disc_self] at h

theorem mMinus_le_maxDisc {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    mMinus A z ≤ maxDisc A := by
  have hne : {r : ℝ | ∃ x, x ≤ z ∧ r = disc A x z}.Nonempty :=
    ⟨0, z, le_refl z, (disc_self A z).symm⟩
  refine csSup_le hne ?_
  rintro r ⟨x, hxz, rfl⟩
  exact disc_le_maxDisc hA hxz

theorem bddAbove_mPlus_set {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    BddAbove {r : ℝ | ∃ x, z ≤ x ∧ r = disc A z x} := by
  refine ⟨2 * volume.real A, ?_⟩
  rintro r ⟨x, hzx, rfl⟩
  simp only [disc]
  have h : volume.real (A ∩ Icc z x) ≤ volume.real A :=
    measureReal_mono inter_subset_left hA
  linarith

theorem disc_le_mPlus {A : Set ℝ} (hA : volume A ≠ ⊤) {z x : ℝ} (hzx : z ≤ x) :
    disc A z x ≤ mPlus A z :=
  le_csSup (bddAbove_mPlus_set hA z) ⟨x, hzx, rfl⟩

theorem mPlus_nonneg {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) : 0 ≤ mPlus A z := by
  have h := disc_le_mPlus hA (le_refl z)
  rwa [disc_self] at h

theorem mPlus_le_maxDisc {A : Set ℝ} (hA : volume A ≠ ⊤) (z : ℝ) :
    mPlus A z ≤ maxDisc A := by
  have hne : {r : ℝ | ∃ x, z ≤ x ∧ r = disc A z x}.Nonempty :=
    ⟨0, z, le_refl z, (disc_self A z).symm⟩
  refine csSup_le hne ?_
  rintro r ⟨x, hzx, rfl⟩
  exact disc_le_maxDisc hA hzx

theorem mMinus_neg (A : Set ℝ) (z : ℝ) : mMinus (-A) (-z) = mPlus A z := by
  have hset : {r : ℝ | ∃ x, x ≤ -z ∧ r = disc (-A) x (-z)} =
      {r : ℝ | ∃ x, z ≤ x ∧ r = disc A z x} := by
    ext r
    constructor
    · rintro ⟨x, hxz, rfl⟩
      exact ⟨-x, by linarith, by rw [← disc_neg A z (-x), neg_neg]⟩
    · rintro ⟨x, hzx, rfl⟩
      exact ⟨-x, by linarith, (disc_neg A z x).symm⟩
  simp only [mMinus, mPlus, hset]

theorem discR_neg {A : Set ℝ} (hA : IsCompact A) (hAne : A.Nonempty) :
    discR (-A) = discL A := by
  have hsup : sSup (-A) = -sInf A := by
    have hbdd : BddBelow A := hA.bddBelow
    have hbdd' : BddAbove (-A) := (hA.neg).bddAbove
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.neg hAne) ?_
      rintro x hx
      have h1 : sInf A ≤ -x := csInf_le hbdd hx
      linarith
    · have hmem : sInf A ∈ A := hA.sInf_mem hAne
      exact le_csSup hbdd' (by simpa using hmem)
  rw [discR, hsup, mMinus_neg, discL]

/-! ### Balanced intervals and attainment of `maxDisc` and `mMinus` -/

/-- `[a, b]` is left balanced with respect to `A`. -/
def IsLeftBalanced (A : Set ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ (a = b → a ∈ A) ∧ ∀ x, a ≤ x → x ≤ b → 0 ≤ disc A a x

/-- `[a, b]` is right balanced with respect to `A`. -/
def IsRightBalanced (A : Set ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ (a = b → a ∈ A) ∧ ∀ x, a ≤ x → x ≤ b → 0 ≤ disc A x b

/-- `[a, b]` is balanced with respect to `A`. -/
def IsBalanced (A : Set ℝ) (a b : ℝ) : Prop :=
  IsLeftBalanced A a b ∧ IsRightBalanced A a b

theorem IsLeftBalanced.neg {A : Set ℝ} {a b : ℝ} (h : IsLeftBalanced A a b) :
    IsRightBalanced (-A) (-b) (-a) := by
  refine ⟨neg_le_neg h.1, fun heq => ?_, fun x h1 h2 => ?_⟩
  · have hab : a = b := by linarith
    have ha : a ∈ A := h.2.1 hab
    simpa [hab] using ha
  · have h3 := h.2.2 (-x) (by linarith) (by linarith)
    rw [← disc_neg A a (-x), neg_neg] at h3
    exact h3

theorem IsRightBalanced.neg {A : Set ℝ} {a b : ℝ} (h : IsRightBalanced A a b) :
    IsLeftBalanced (-A) (-b) (-a) := by
  refine ⟨neg_le_neg h.1, fun heq => ?_, fun x h1 h2 => ?_⟩
  · have hab : a = b := by linarith
    have ha : a ∈ A := h.2.1 hab
    simpa [hab] using ha
  · have h3 := h.2.2 (-x) (by linarith) (by linarith)
    rw [← disc_neg A (-x) b, neg_neg] at h3
    exact h3

theorem IsBalanced.neg {A : Set ℝ} {a b : ℝ} (h : IsBalanced A a b) :
    IsBalanced (-A) (-b) (-a) :=
  ⟨h.2.neg, h.1.neg⟩

theorem IsLeftBalanced.add_const {A : Set ℝ} {a b : ℝ} (h : IsLeftBalanced A a b) (c : ℝ) :
    IsLeftBalanced ((· + c) '' A) (a + c) (b + c) := by
  refine ⟨by linarith [h.1], fun heq => ⟨a, h.2.1 (by linarith), rfl⟩, fun x h1 h2 => ?_⟩
  have h3 := h.2.2 (x - c) (by linarith) (by linarith)
  rw [← disc_add_const A a (x - c) c, sub_add_cancel] at h3
  exact h3

theorem IsRightBalanced.add_const {A : Set ℝ} {a b : ℝ} (h : IsRightBalanced A a b) (c : ℝ) :
    IsRightBalanced ((· + c) '' A) (a + c) (b + c) := by
  refine ⟨by linarith [h.1], fun heq => ⟨a, h.2.1 (by linarith), rfl⟩, fun x h1 h2 => ?_⟩
  have h3 := h.2.2 (x - c) (by linarith) (by linarith)
  rw [← disc_add_const A (x - c) b c, sub_add_cancel] at h3
  exact h3

theorem IsBalanced.add_const {A : Set ℝ} {a b : ℝ} (h : IsBalanced A a b) (c : ℝ) :
    IsBalanced ((· + c) '' A) (a + c) (b + c) :=
  ⟨h.1.add_const c, h.2.add_const c⟩

theorem IsLeftBalanced.left_mem {A : Set ℝ} (hA : IsClosed A) {a b : ℝ}
    (h : IsLeftBalanced A a b) : a ∈ A := by
  rcases eq_or_lt_of_le h.1 with rfl | hlt
  · exact h.2.1 rfl
  · by_contra ha
    rcases Metric.isOpen_iff.mp hA.isOpen_compl a ha with ⟨δ, hδ, hball⟩
    set ε := min (δ / 2) (b - a)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hdisj : Disjoint A (Icc a (a + ε)) := by
      rw [Set.disjoint_left]
      intro x hxA hxI
      have hdist : dist x a < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : ε ≤ δ / 2 := min_le_left _ _
        exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      exact hball hdist hxA
    have h0 := h.2.2 (a + ε) (by linarith) (by linarith [min_le_right (δ / 2) (b - a)])
    rw [disc_eq_neg_len_of_disjoint hdisj] at h0
    linarith

theorem IsRightBalanced.right_mem {A : Set ℝ} (hA : IsClosed A) {a b : ℝ}
    (h : IsRightBalanced A a b) : b ∈ A := by
  have h1 : -b ∈ -A := h.neg.left_mem hA.neg
  simpa using h1

theorem IsBalanced.endpoints_mem {A : Set ℝ} (hA : IsClosed A) {a b : ℝ}
    (h : IsBalanced A a b) : a ∈ A ∧ b ∈ A :=
  ⟨h.1.left_mem hA, h.2.right_mem hA⟩

theorem IsLeftBalanced.disc_nonneg {A : Set ℝ} {a b : ℝ} (h : IsLeftBalanced A a b) :
    0 ≤ disc A a b :=
  h.2.2 b h.1 (le_refl b)

theorem IsRightBalanced.disc_nonneg {A : Set ℝ} {a b : ℝ} (h : IsRightBalanced A a b) :
    0 ≤ disc A a b :=
  h.2.2 a (le_refl a) h.1

theorem IsLeftBalanced.disc_pos_of_lt {A : Set ℝ} (hA : IsFinIntervals A) {a b : ℝ}
    (h : IsLeftBalanced A a b) (hab : a < b) : 0 < maxDisc A := by
  rcases hA with ⟨L, hL, rfl⟩
  have ha : a ∈ unionIntervals L := h.left_mem (unionIntervals_isCompact L).isClosed
  simp only [unionIntervals, mem_iUnion, mem_Icc] at ha
  rcases ha with ⟨p, hp, hp1, hp2⟩
  have hlt : a < p.2 := by
    by_contra hnot
    push Not at hnot
    have heq : a = p.2 := le_antisymm hp2 hnot
    have hgap : ∃ δ > 0, Disjoint (unionIntervals L) (Ioc a (a + δ)) := by
      have hfin : ∀ M : List (ℝ × ℝ), (∀ q ∈ M, q.2 ≤ a ∨ a < q.1) →
          ∃ δ > 0, ∀ q ∈ M, a < q.1 → a + δ < q.1 := by
        intro M hM
        induction M with
        | nil => exact ⟨1, by norm_num, fun _ h => by simp at h⟩
        | cons q rest ih =>
          rcases ih (fun r hr => hM r (by simp [hr])) with ⟨δ₁, hδ₁, hrest⟩
          by_cases hq : a < q.1
          · refine ⟨min δ₁ ((q.1 - a) / 2), lt_min hδ₁ (by linarith), fun r hr hr1 => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hrmem
            · linarith [min_le_right δ₁ ((r.1 - a) / 2)]
            · linarith [hrest r hrmem hr1, min_le_left δ₁ ((q.1 - a) / 2)]
          · refine ⟨δ₁, hδ₁, fun r hr hr1 => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hrmem
            · exact absurd hr1 hq
            · exact hrest r hrmem hr1
      have hcond : ∀ q ∈ L, q.2 ≤ a ∨ a < q.1 := by
        intro q hq
        by_cases hqp : q = p
        · left; subst hqp; exact heq.ge
        · have hpw := hL.pairwise_lt
          rcases List.mem_iff_getElem.mp hp with ⟨i, hi, hpi⟩
          rcases List.mem_iff_getElem.mp hq with ⟨j, hj, hqj⟩
          rcases lt_trichotomy i j with hij | rfl | hji
          · right
            have hlt' : L[i].2 < L[j].1 := List.pairwise_iff_getElem.mp hpw i j hi hj hij
            rw [hpi, hqj] at hlt'
            linarith
          · exact absurd (hqj.symm.trans hpi) hqp
          · left
            have hlt' : L[j].2 < L[i].1 := List.pairwise_iff_getElem.mp hpw j i hj hi hji
            rw [hpi, hqj] at hlt'
            linarith [hL.le_of_mem hp]
      rcases hfin L hcond with ⟨δ, hδ, hδq⟩
      refine ⟨δ, hδ, ?_⟩
      rw [Set.disjoint_left]
      intro x hxU hxI
      simp only [unionIntervals, mem_iUnion, mem_Icc] at hxU
      rcases hxU with ⟨q, hq, hq1, hq2⟩
      rcases hcond q hq with hle | hgt
      · linarith [hxI.1]
      · linarith [hδq q hq hgt, hxI.2]
    rcases hgap with ⟨δ, hδ, hdisj⟩
    set ε := min δ (b - a)
    have hε : 0 < ε := lt_min hδ (by linarith)
    have h0 := h.2.2 (a + ε) (by linarith) (by linarith [min_le_right δ (b - a)])
    have hvol : volume.real (unionIntervals L ∩ Icc a (a + ε)) = 0 := by
      rw [← volume_real_inter_Ioc_eq_Icc]
      have hsub : unionIntervals L ∩ Ioc a (a + ε) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x ⟨hxU, hx1, hx2⟩
        exact Set.disjoint_left.mp hdisj hxU ⟨hx1, hx2.trans (by linarith [min_le_left δ (b -
          a)])⟩
      simp [hsub]
    simp only [disc, hvol] at h0
    linarith
  have hsub : Icc a p.2 ⊆ unionIntervals L := by
    intro x hx
    simp only [unionIntervals, mem_iUnion, mem_Icc]
    exact ⟨p, hp, le_trans hp1 hx.1, hx.2⟩
  have hdisc : disc (unionIntervals L) a p.2 = p.2 - a := disc_eq_len_of_subset hlt.le hsub
  have hle : disc (unionIntervals L) a p.2 ≤ maxDisc (unionIntervals L) :=
    disc_le_maxDisc (unionIntervals_isCompact L).measure_lt_top.ne hlt.le
  linarith

theorem IsBalanced.disc_pos_of_lt {A : Set ℝ} (hA : IsFinIntervals A) {a b : ℝ}
    (h : IsBalanced A a b) (hab : a < b) : 0 < disc A a b := by
  rcases hA with ⟨L, hL, rfl⟩
  have ha : a ∈ unionIntervals L := h.1.left_mem (unionIntervals_isCompact L).isClosed
  simp only [unionIntervals, mem_iUnion, mem_Icc] at ha
  rcases ha with ⟨p, hp, hp1, hp2⟩
  have hlt : a < p.2 := by
    by_contra hnot
    push Not at hnot
    have heq : a = p.2 := le_antisymm hp2 hnot
    have hcond : ∀ q ∈ L, q.2 ≤ a ∨ a < q.1 := by
      intro q hq
      by_cases hqp : q = p
      · left; subst hqp; exact heq.ge
      · have hpw := hL.pairwise_lt
        rcases List.mem_iff_getElem.mp hp with ⟨i, hi, hpi⟩
        rcases List.mem_iff_getElem.mp hq with ⟨j, hj, hqj⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · right
          have hlt' : L[i].2 < L[j].1 := List.pairwise_iff_getElem.mp hpw i j hi hj hij
          rw [hpi, hqj] at hlt'
          linarith
        · exact absurd (hqj.symm.trans hpi) hqp
        · left
          have hlt' : L[j].2 < L[i].1 := List.pairwise_iff_getElem.mp hpw j i hj hi hji
          rw [hpi, hqj] at hlt'
          linarith [hL.le_of_mem hp]
    have hfin : ∀ M : List (ℝ × ℝ), (∀ q ∈ M, q.2 ≤ a ∨ a < q.1) →
        ∃ δ > 0, ∀ q ∈ M, a < q.1 → a + δ < q.1 := by
      intro M hM
      induction M with
      | nil => exact ⟨1, by norm_num, fun _ h => by simp at h⟩
      | cons q rest ih =>
        rcases ih (fun r hr => hM r (by simp [hr])) with ⟨δ₁, hδ₁, hrest⟩
        by_cases hq : a < q.1
        · refine ⟨min δ₁ ((q.1 - a) / 2), lt_min hδ₁ (by linarith), fun r hr hr1 => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrmem
          · linarith [min_le_right δ₁ ((r.1 - a) / 2)]
          · linarith [hrest r hrmem hr1, min_le_left δ₁ ((q.1 - a) / 2)]
        · refine ⟨δ₁, hδ₁, fun r hr hr1 => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hrmem
          · exact absurd hr1 hq
          · exact hrest r hrmem hr1
    rcases hfin L hcond with ⟨δ, hδ, hδq⟩
    set ε := min δ (b - a)
    have hε : 0 < ε := lt_min hδ (by linarith)
    have h0 := h.1.2.2 (a + ε) (by linarith) (by linarith [min_le_right δ (b - a)])
    have hvol : volume.real (unionIntervals L ∩ Icc a (a + ε)) = 0 := by
      rw [← volume_real_inter_Ioc_eq_Icc]
      have hsub : unionIntervals L ∩ Ioc a (a + ε) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x ⟨hxU, hx1, hx2⟩
        simp only [unionIntervals, mem_iUnion, mem_Icc] at hxU
        rcases hxU with ⟨q, hq, hq1, hq2⟩
        rcases hcond q hq with hle | hgt
        · linarith
        · linarith [hδq q hq hgt, min_le_left δ (b - a)]
      simp [hsub]
    simp only [disc, hvol] at h0
    linarith
  set c := min p.2 b
  have hac : a < c := lt_min hlt hab
  have hcb : c ≤ b := min_le_right _ _
  have hsub : Icc a c ⊆ unionIntervals L := by
    intro x hx
    simp only [unionIntervals, mem_iUnion, mem_Icc]
    exact ⟨p, hp, le_trans hp1 hx.1, le_trans hx.2 (min_le_left _ _)⟩
  have h1 : disc (unionIntervals L) a c = c - a := disc_eq_len_of_subset hac.le hsub
  have h2 : 0 ≤ disc (unionIntervals L) c b := h.2.2.2 c hac.le hcb
  have hadd := disc_add_disc (unionIntervals_isCompact L).isClosed.measurableSet hac.le hcb
  linarith

theorem isBalanced_of_disc_eq_maxDisc {A : Set ℝ} (hA : IsClosed A) (hfin : volume A ≠ ⊤)
    {a b : ℝ} (hab : a ≤ b) (hmem : a = b → a ∈ A) (hmax : disc A a b = maxDisc A) :
    IsBalanced A a b := by
  refine ⟨⟨hab, hmem, fun x h1 h2 => ?_⟩, ⟨hab, hmem, fun x h1 h2 => ?_⟩⟩
  · have hadd := disc_add_disc hA.measurableSet h1 h2
    have hle := disc_le_maxDisc hfin h2
    linarith
  · have hadd := disc_add_disc hA.measurableSet h1 h2
    have hle := disc_le_maxDisc hfin h1
    linarith

/-- Attainment of `maxDisc` for a compact subset `A ⊆ Icc M₁ M₂`. -/
theorem exists_maxDisc_of_compact {A : Set ℝ} (hA : IsCompact A) (hAne : A.Nonempty)
    {M₁ M₂ : ℝ} (hsub : A ⊆ Icc M₁ M₂) :
    ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≤ b ∧ Icc a b ⊆
      Icc M₁ M₂ ∧ disc A a b = maxDisc A := by
  have hM : M₁ ≤ M₂ := by
    rcases hAne with ⟨x, hx⟩
    exact le_trans (hsub hx).1 (hsub hx).2
  let K : Set (ℝ × ℝ) := (Icc M₁ M₂ ×ˢ Icc M₁ M₂) ∩ {p | p.1 ≤ p.2}
  have hKcomp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  have hKne : K.Nonempty :=
    ⟨(M₁, M₁), ⟨⟨left_mem_Icc.mpr hM, left_mem_Icc.mpr hM⟩, le_refl M₁⟩⟩
  rcases hKcomp.exists_isMaxOn hKne (continuous_disc A).continuousOn with
    ⟨⟨a, b⟩, habK, hmax⟩
  have hdisc_eq : disc A a b = maxDisc A := by
    apply le_antisymm (disc_le_maxDisc hA.measure_lt_top.ne habK.2)
    have hne : {r : ℝ | ∃ x y, x ≤ y ∧ r = disc A x y}.Nonempty :=
      ⟨0, M₁, M₁, le_refl M₁, (disc_self A M₁).symm⟩
    refine csSup_le hne ?_
    rintro r ⟨x, y, hxy, rfl⟩
    by_cases hdisj : y < M₁ ∨ M₂ < x
    · have hd : Disjoint A (Icc x y) := by
        rw [Set.disjoint_left]
        intro t htA htI
        rcases hdisj with h1 | h2
        · linarith [(hsub htA).1, htI.2]
        · linarith [(hsub htA).2, htI.1]
      rw [disc_eq_neg_len_of_disjoint hd]
      have hM1K : (M₁, M₁) ∈ K :=
        ⟨⟨left_mem_Icc.mpr hM, left_mem_Icc.mpr hM⟩, le_refl M₁⟩
      have h0 : disc A M₁ M₁ ≤ disc A a b := hmax hM1K
      rw [disc_self] at h0
      linarith
    · push Not at hdisj
      set x' := max x M₁
      set y' := min y M₂
      have hxy' : x' ≤ y' := max_le (le_min hxy hdisj.2) (le_min hdisj.1 hM)
      have hmem' : (x', y') ∈ K :=
        ⟨⟨⟨le_max_right _ _, max_le hdisj.2 hM⟩, ⟨le_min hdisj.1 hM,
          min_le_right _ _⟩⟩, hxy'⟩
      have hinter : A ∩ Icc x y = A ∩ Icc x' y' := by
        ext t
        constructor
        · rintro ⟨htA, ht1, ht2⟩
          exact ⟨htA, max_le ht1 (hsub htA).1, le_min ht2 (hsub htA).2⟩
        · rintro ⟨htA, ht1, ht2⟩
          exact ⟨htA, le_trans (le_max_left x M₁) ht1, le_trans ht2 (min_le_left y M₂)⟩
      have hle_disc : disc A x y ≤ disc A x' y' := by
        simp only [disc, hinter]
        linarith [le_max_left x M₁, min_le_left y M₂]
      exact hle_disc.trans (hmax hmem')
  have hab_le : a ≤ b := habK.2
  rcases eq_or_lt_of_le hab_le with rfl | hlt
  · rcases hAne with ⟨x, hx⟩
    rw [disc_self] at hdisc_eq
    refine ⟨x, x, hx, hx, le_refl x, ?_, by rw [disc_self, hdisc_eq]⟩
    intro t ht
    rw [Icc_self, mem_singleton_iff] at ht
    subst ht
    exact hsub hx
  · have hbal : IsBalanced A a b :=
      isBalanced_of_disc_eq_maxDisc hA.isClosed hA.measure_lt_top.ne habK.2
        (fun heq => absurd heq hlt.ne) hdisc_eq
    rcases hbal.endpoints_mem hA.isClosed with ⟨haA, hbA⟩
    refine ⟨a, b, haA, hbA, habK.2, ?_, hdisc_eq⟩
    intro t ht
    exact ⟨le_trans habK.1.1.1 ht.1, le_trans ht.2 habK.1.2.2⟩

theorem exists_maxDisc_Icc {A : Set ℝ} (hA : IsFinIntervals A) {M : ℝ} (hsub : A ⊆ Icc 0 M)
    (hpos : 0 < volume.real A) :
    ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≤ b ∧ Icc a b ⊆ Icc 0 M ∧
      disc A a b = maxDisc A ∧ 0 < maxDisc A := by
  rcases hA.exists_Icc_subset_of_volume_pos hpos with ⟨x, ε, hε, hI⟩
  have hAne : A.Nonempty := ⟨x, hI ⟨by linarith, by linarith⟩⟩
  have hmaxpos : 0 < maxDisc A := by
    have h1 := disc_le_maxDisc hA.measure_ne_top (a := x - ε) (b := x + ε) (by linarith)
    rw [disc_eq_len_of_subset (by linarith) hI] at h1
    linarith
  rcases exists_maxDisc_of_compact hA.isCompact hAne hsub with ⟨a, b, ha, hb, hab, hIcc, hdisc⟩
  exact ⟨a, b, ha, hb, hab, hIcc, hdisc, hmaxpos⟩

/-- Attainment of `mMinus A z` for a compact set `A`. -/
theorem exists_mMinus_of_compact {A : Set ℝ} (hA : IsCompact A) (z : ℝ) :
    ∃ r, r ≤ z ∧ disc A r z = mMinus A z := by
  by_cases hAne : A.Nonempty
  · set M := min (sInf A) z
    have hMz : M ≤ z := min_le_right _ _
    have hcont : ContinuousOn (fun x => disc A x z) (Icc M z) :=
      (continuous_disc A).comp (continuous_id.prodMk continuous_const) |>.continuousOn
    rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hMz) hcont with ⟨r, hrI, hrmax⟩
    refine ⟨r, hrI.2, le_antisymm (disc_le_mMinus hA.measure_lt_top.ne hrI.2) ?_⟩
    have hne : {v : ℝ | ∃ x, x ≤ z ∧ v = disc A x z}.Nonempty :=
      ⟨0, z, le_refl z, (disc_self A z).symm⟩
    refine csSup_le hne ?_
    rintro v ⟨x, hxz, rfl⟩
    by_cases hxM : M ≤ x
    · exact hrmax ⟨hxM, hxz⟩
    · push Not at hxM
      have hinter : A ∩ Icc x z = A ∩ Icc M z := by
        ext t
        simp only [mem_inter_iff, mem_Icc]
        constructor
        · rintro ⟨htA, _, ht2⟩
          exact ⟨htA, le_trans (min_le_left _ _) (csInf_le hA.bddBelow htA), ht2⟩
        · rintro ⟨htA, ht1, ht2⟩
          exact ⟨htA, le_trans hxM.le ht1, ht2⟩
      have hle : disc A x z ≤ disc A M z := by
        simp only [disc, hinter]
        linarith
      exact hle.trans (hrmax ⟨le_refl M, hMz⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    refine ⟨z, le_refl z, ?_⟩
    rw [disc_self]
    symm
    apply le_antisymm
    · refine csSup_le ⟨0, z, le_refl z, (disc_self ∅ z).symm⟩ ?_
      rintro v ⟨x, hxz, rfl⟩
      simp [disc]
      linarith
    · exact mMinus_nonneg (by simp) z

/-! ### Section 3.1: Union and intersection of balanced intervals -/

/-- Lemma 3.3 (`union left balanced`): union of two overlapping left-balanced intervals is
left balanced. -/
theorem union_left_balanced {A : Set ℝ} (hA : MeasurableSet A) {a b c d : ℝ}
    (h1 : IsLeftBalanced A a b) (h2 : IsLeftBalanced A c d)
    (hov : (Icc a b ∩ Icc c d).Nonempty) :
    IsLeftBalanced A (min a c) (max b d) := by
  rcases hov with ⟨w, ⟨hwa, hwb⟩, ⟨hwc, hwd⟩⟩
  have hle : min a c ≤ max b d := le_trans (min_le_left _ _) (le_trans h1.1 (le_max_left _ _))
  have hmem : min a c = max b d → min a c ∈ A := by
    intro heq
    have hab : a = b := by linarith [min_le_left a c, le_max_left b d, h1.1]
    have hac : a = c := by
      linarith [min_le_left a c, min_le_right a c, le_max_left b d, le_max_right b d, h2.1]
    rw [min_eq_left hac.le]
    exact h1.2.1 hab
  refine ⟨hle, hmem, fun x hx1 hx2 => ?_⟩
  rcases le_total a c with hac | hca
  · rw [min_eq_left hac]
    by_cases hxb : x ≤ b
    · exact h1.2.2 x (by rwa [min_eq_left hac] at hx1) hxb
    · push Not at hxb
      have hcb : c ≤ b := le_trans hwc hwb
      have hcx : c ≤ x := le_trans hcb hxb.le
      have hxd : x ≤ d := by
        rcases le_total b d with hbd | hdb
        · rwa [max_eq_right hbd] at hx2
        · linarith [max_eq_left hdb ▸ hx2]
      rw [← disc_add_disc hA hac hcx]
      linarith [h1.2.2 c hac hcb, h2.2.2 x hcx hxd]
  · rw [min_eq_right hca]
    by_cases hxd : x ≤ d
    · exact h2.2.2 x (by rwa [min_eq_right hca] at hx1) hxd
    · push Not at hxd
      have had : a ≤ d := le_trans hwa hwd
      have hax : a ≤ x := le_trans had hxd.le
      have hxb : x ≤ b := by
        rcases le_total b d with hbd | hdb
        · linarith [max_eq_right hbd ▸ hx2]
        · rwa [max_eq_left hdb] at hx2
      rw [← disc_add_disc hA hca hax]
      linarith [h2.2.2 a hca had, h1.2.2 x hax hxb]

theorem union_right_balanced {A : Set ℝ} (hA : MeasurableSet A) {a b c d : ℝ}
    (h1 : IsRightBalanced A a b) (h2 : IsRightBalanced A c d)
    (hov : (Icc a b ∩ Icc c d).Nonempty) :
    IsRightBalanced A (min a c) (max b d) := by
  have hov' : (Icc (-b) (-a) ∩ Icc (-d) (-c)).Nonempty := by
    rcases hov with ⟨w, ⟨hwa, hwb⟩, ⟨hwc, hwd⟩⟩
    exact ⟨-w, ⟨neg_le_neg hwb, neg_le_neg hwa⟩, ⟨neg_le_neg hwd, neg_le_neg hwc⟩⟩
  have h := (union_left_balanced hA.neg h1.neg h2.neg hov').neg
  have hmin : -max (-a) (-c) = min a c := by
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac, max_eq_left (neg_le_neg hac), neg_neg]
    · rw [min_eq_right hca, max_eq_right (neg_le_neg hca), neg_neg]
  have hmax : -min (-b) (-d) = max b d := by
    rcases le_total b d with hbd | hdb
    · rw [max_eq_right hbd, min_eq_right (neg_le_neg hbd), neg_neg]
    · rw [max_eq_left hdb, min_eq_left (neg_le_neg hdb), neg_neg]
  rwa [neg_neg, hmin, hmax] at h

theorem union_balanced {A : Set ℝ} (hA : MeasurableSet A) {a b c d : ℝ}
    (h1 : IsBalanced A a b) (h2 : IsBalanced A c d)
    (hov : (Icc a b ∩ Icc c d).Nonempty) :
    IsBalanced A (min a c) (max b d) :=
  ⟨union_left_balanced hA h1.1 h2.1 hov, union_right_balanced hA h1.2 h2.2 hov⟩

/-- Lemma 3.5 (`intersect balanced`): if `[a, b]` is balanced wrt `A`, `[c, d]` is balanced wrt `B`,
they intersect, and `disc A a b =
  disc B c d`, then `(A ∩ [a, b]) ∩ (B ∩ [c, d])` is nonempty. -/
theorem intersect_balanced {A B : Set ℝ} (hA : IsFinIntervals A) (hB : IsFinIntervals B)
    {a b c d : ℝ} (h1 : IsBalanced A a b) (h2 : IsBalanced B c d)
    (hov : (Icc a b ∩ Icc c d).Nonempty) (heq : disc A a b = disc B c d) :
    ((A ∩ Icc a b) ∩ (B ∩ Icc c d)).Nonempty := by
  have haux : ∀ {A B : Set ℝ}, IsFinIntervals A → IsFinIntervals B →
      ∀ {a b c d : ℝ}, IsBalanced A a b → IsBalanced B c d →
      a ≤ c → c ≤ b → disc A a b = disc B c d →
      ((A ∩ Icc a b) ∩ (B ∩ Icc c d)).Nonempty := by
    intro A B hA hB a b c d h1 h2 hac hcb heq
    rcases eq_or_lt_of_le h2.1.1 with rfl | hcd
    · have h0 : disc A a b = 0 := by rw [heq, disc_self]
      have hab : a = b := by
        rcases eq_or_lt_of_le h1.1.1 with h | hlt
        · exact h
        · linarith [h1.disc_pos_of_lt hA hlt]
      subst hab
      have hca : c = a := le_antisymm hcb hac
      subst hca
      exact ⟨c, ⟨h1.1.2.1 rfl, left_mem_Icc.mpr (le_refl c)⟩,
        ⟨h2.1.2.1 rfl, left_mem_Icc.mpr (le_refl c)⟩⟩
    · by_cases hbd : b ≤ d
      · rcases eq_or_lt_of_le hcb with rfl | hlt
        · exact ⟨c, ⟨h1.2.right_mem hA.isClosed, right_mem_Icc.mpr h1.1.1⟩,
            ⟨h2.1.left_mem hB.isClosed, left_mem_Icc.mpr h2.1.1⟩⟩
        · have hSne : (A ∩ Icc c b).Nonempty :=
            ⟨b, h1.2.right_mem hA.isClosed, right_mem_Icc.mpr hlt.le⟩
          have hTne : (B ∩ Icc c b).Nonempty :=
            ⟨c, h2.1.left_mem hB.isClosed, left_mem_Icc.mpr hlt.le⟩
          have hdisc : 0 ≤ disc A c b + disc B c b := by
            linarith [h1.2.2.2 c hac hlt.le, h2.1.2.2 b hlt.le hbd]
          rcases closed_inter_nonempty_of_disc_add_nonneg hA.isClosed hB.isClosed hlt
            hSne hTne hdisc with ⟨x, ⟨hxA, hxB⟩, hxI⟩
          exact ⟨x, ⟨hxA, le_trans hac hxI.1, hxI.2⟩, ⟨hxB, hxI.1, le_trans hxI.2 hbd⟩⟩
      · push Not at hbd
        have hTne : (B ∩ Icc c d).Nonempty :=
          ⟨c, h2.1.left_mem hB.isClosed, left_mem_Icc.mpr hcd.le⟩
        have hdisc : 0 ≤ disc A c d + disc B c d := by
          have hadd1 := disc_add_disc hA.measurableSet hac hcd.le
          have hadd2 := disc_add_disc hA.measurableSet (le_trans hac hcd.le) hbd.le
          have hadd3 := disc_add_disc hA.measurableSet hcd.le hbd.le
          have hd1 := h1.1.2.2 d (le_trans hac hcd.le) hbd.le
          have hd2 := h1.2.2.2 c hac hcb
          linarith
        have hSne : (A ∩ Icc c d).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hd_disj : Disjoint A (Icc c d) := Set.disjoint_iff_inter_eq_empty.mpr hemp
          have hdA : disc A c d = -(d - c) := disc_eq_neg_len_of_disjoint hd_disj
          have hdB : disc B c d ≤ d - c := disc_le_len hcd.le
          have hadd1 := disc_add_disc hA.measurableSet hac hcd.le
          have hadd2 := disc_add_disc hA.measurableSet (le_trans hac hcd.le) hbd.le
          have hadd3 := disc_add_disc hA.measurableSet hcd.le hbd.le
          have hd1 := h1.1.2.2 d (le_trans hac hcd.le) hbd.le
          have hd2 := h1.2.2.2 c hac hcb
          have hdad0 : disc A a d = 0 := by linarith
          have hd_notA : d ∉ A := fun hdA' =>
            Set.disjoint_left.mp hd_disj hdA' (right_mem_Icc.mpr hcd.le)
          rcases Metric.isOpen_iff.mp hA.isClosed.isOpen_compl d hd_notA with ⟨δ, hδ, hball⟩
          set ε := min (δ / 2) (b - d)
          have hε : 0 < ε := lt_min (by linarith) (by linarith)
          have hdisjε : Disjoint A (Icc d (d + ε)) := by
            rw [Set.disjoint_left]
            intro x hxA hxI
            have hdist : dist x d < δ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [hxI.1], by linarith [hxI.2, min_le_left (δ / 2) (b - d)]⟩
            exact hball hdist hxA
          have hneg : disc A a (d + ε) < 0 := by
            have haddε :=
              disc_add_disc hA.measurableSet (le_trans hac hcd.le) (by linarith : d ≤ d + ε)
            rw [disc_eq_neg_len_of_disjoint hdisjε] at haddε
            linarith
          have hnonneg :=
            h1.1.2.2 (d + ε) (by linarith) (by linarith [min_le_right (δ / 2) (b - d)])
          linarith
        rcases closed_inter_nonempty_of_disc_add_nonneg hA.isClosed hB.isClosed hcd
          hSne hTne hdisc with ⟨x, ⟨hxA, hxB⟩, hxI⟩
        exact ⟨x, ⟨hxA, le_trans hac hxI.1, le_trans hxI.2 hbd.le⟩, ⟨hxB, hxI⟩⟩
  rcases hov with ⟨w, ⟨hwa, hwb⟩, ⟨hwc, hwd⟩⟩
  rcases le_total a c with hac | hca
  · exact haux hA hB h1 h2 hac (le_trans hwc hwb) heq
  · rcases haux hB hA h2 h1 hca (le_trans hwa hwd) heq.symm with ⟨x, hxB, hxA⟩
    exact ⟨x, hxA, hxB⟩

/-! ### Section 3.1: `main_step`, `main_step_sums`, and `key_bound` -/

/-- Lemma 3.8 (`main step`): if `I = [a, b]` is right balanced wrt `A`, `J = [c, d]` is left
balanced wrt `B`, and `disc A a b ≥ maxDisc B`, then
`[c - b, c - b + 2 |B ∩ J|] ⊆ (B ∩ J) - (A ∩ I)`. -/
theorem main_step {A B : Set ℝ} (hA : IsFinIntervals A) (hB : IsFinIntervals B)
    {a b c d : ℝ} (hI : IsRightBalanced A a b) (hJ : IsLeftBalanced B c d)
    (hd : maxDisc B ≤ disc A a b) :
    Icc (c - b) (c - b + 2 * volume.real (B ∩ Icc c d)) ⊆ (B ∩ Icc c d) - (A ∩ Icc a b) :=
      by
  intro x hx
  have hbA : b ∈ A := hI.right_mem hA.isClosed
  have hcB : c ∈ B := hJ.left_mem hB.isClosed
  have hmem_of_inter : ∀ {u v : ℝ}, Icc u v ⊆ Icc c d → Icc (u - x) (v - x) ⊆ Icc a b →
      (((· + x) '' A) ∩ B ∩ Icc u v).Nonempty → x ∈ (B ∩ Icc c d) - (A ∩ Icc a b) := by
    rintro u v huv huv' ⟨y, ⟨⟨z, hzA, rfl⟩, hyB⟩, hyu, hyv⟩
    refine ⟨z + x, ⟨hyB, huv ⟨hyu, hyv⟩⟩, z, ⟨hzA, ?_⟩, by ring⟩
    have hzx : z ∈ Icc (u - x) (v - x) := ⟨by linarith, by linarith⟩
    exact huv' hzx
  by_cases hxdb : x ≤ d - b
  · by_cases hxca : x ≤ c - a
    · -- Case 1: `x ∈ [c - b, d - b]` and `x ≤ c - a`. Interval `[c, b + x]`.
      rcases eq_or_lt_of_le (by linarith [hx.1] : c ≤ b + x) with hcbx | hcbx
      · refine ⟨c, ⟨hcB, left_mem_Icc.mpr hJ.1⟩, b, ⟨hbA, right_mem_Icc.mpr hI.1⟩,
        by linarith⟩
      · have hSne : (((· + x) '' A) ∩ Icc c (b + x)).Nonempty :=
          ⟨b + x, ⟨b, hbA, rfl⟩, hcbx.le, le_refl _⟩
        have hTne : (B ∩ Icc c (b + x)).Nonempty := ⟨c, hcB, le_refl c, hcbx.le⟩
        have hdisc : 0 ≤ disc ((· + x) '' A) c (b + x) + disc B c (b + x) := by
          have h1 : disc ((· + x) '' A) c (b + x) = disc A (c - x) b := by
            rw [← disc_add_const A (c - x) b x, sub_add_cancel]
          rw [h1]
          linarith [hI.2.2 (c - x) (by linarith) (by linarith),
            hJ.2.2 (b + x) hcbx.le (by linarith)]
        have hScl : IsClosed ((· + x) '' A) :=
          (hA.isCompact.image (continuous_add_const x)).isClosed
        exact hmem_of_inter
          (Icc_subset_Icc (le_refl c) (by linarith))
          (Icc_subset_Icc (by linarith) (by linarith))
          (closed_inter_nonempty_of_disc_add_nonneg hScl hB.isClosed hcbx hSne hTne hdisc)
    · -- Case 2: `x ∈ [c - b, d - b]` and `x > c - a`. Interval `[a + x, b + x]`.
      push Not at hxca
      have hcd : c < d := by linarith [hI.1]
      have hmaxB_pos : 0 < maxDisc B := hJ.disc_pos_of_lt hB hcd
      have hab : a < b := by
        rcases eq_or_lt_of_le hI.1 with rfl | hlt
        · rw [disc_self] at hd; linarith
        · exact hlt
      have hax_lt : a + x < b + x := by linarith
      have hSne : (((· + x) '' A) ∩ Icc (a + x) (b + x)).Nonempty :=
        ⟨b + x, ⟨b, hbA, rfl⟩, hax_lt.le, le_refl _⟩
      have hdisc1 : disc ((· + x) '' A) (a + x) (b + x) = disc A a b := disc_add_const A a b x
      have haddB := disc_add_disc hB.measurableSet (by linarith : c ≤ a + x) hax_lt.le
      have hle_max : disc B c (a + x) ≤ maxDisc B :=
        disc_le_maxDisc hB.measure_ne_top (by linarith)
      have hnonnegB : 0 ≤ disc B c (b + x) := hJ.2.2 (b + x) (by linarith) (by linarith)
      have hdisc : 0 ≤ disc ((· + x) '' A) (a + x) (b + x) + disc B (a + x) (b + x) := by
        linarith
      have hTne : (B ∩ Icc (a + x) (b + x)).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hdisj : Disjoint B (Icc (a + x) (b + x)) := Set.disjoint_iff_inter_eq_empty.mpr hemp
        have hBneg : disc B (a + x) (b + x) = -(b - a) := by
          rw [disc_eq_neg_len_of_disjoint hdisj]; ring
        have hAle : disc A a b ≤ b - a := disc_le_len hab.le
        have hBmax_eq : disc B c (a + x) = maxDisc B := by linarith
        have hax_notB : a + x ∉ B := fun hm =>
          Set.disjoint_left.mp hdisj hm (left_mem_Icc.mpr hax_lt.le)
        rcases Metric.isOpen_iff.mp hB.isClosed.isOpen_compl (a + x) hax_notB with
          ⟨δ, hδ, hball⟩
        set ε := min (δ / 2) (a + x - c)
        have hε : 0 < ε := lt_min (by linarith) (by linarith)
        have hdisjε : Disjoint B (Icc (a + x - ε) (a + x)) := by
          rw [Set.disjoint_left]
          intro y hyB hyI
          have hdist : dist y (a + x) < δ := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [hyI.1, min_le_left (δ / 2) (a + x - c)], by linarith [hyI.2]⟩
          exact hball hdist hyB
        have haddε := disc_add_disc hB.measurableSet
          (by linarith [min_le_right (δ / 2) (a + x - c)] : c ≤ a + x - ε)
          (by linarith : a + x - ε ≤ a + x)
        rw [disc_eq_neg_len_of_disjoint hdisjε] at haddε
        have hgt : maxDisc B < disc B c (a + x - ε) := by linarith
        have hle' := disc_le_maxDisc hB.measure_ne_top
          (by linarith [min_le_right (δ / 2) (a + x - c)] : c ≤ a + x - ε)
        linarith
      have hScl : IsClosed ((· + x) '' A) :=
        (hA.isCompact.image (continuous_add_const x)).isClosed
      exact hmem_of_inter
        (Icc_subset_Icc (by linarith) (by linarith))
        (Icc_subset_Icc (by linarith) (by linarith))
        (closed_inter_nonempty_of_disc_add_nonneg hScl hB.isClosed hax_lt hSne hTne hdisc)
  · push Not at hxdb
    have hfirst : x - d + b ≤ disc B c d := by
      simp only [disc]; linarith [hx.2]
    have hdx_le_b : d - x ≤ b := by linarith
    by_cases hxca : x < c - a
    · -- Case 3: `x > d - b` and `x < c - a`. Interval `[c, d]`.
      have hcd : c < d := by
        rcases eq_or_lt_of_le hJ.1 with rfl | hlt
        · have h0 : volume.real (B ∩ Icc c c) = 0 := by
            rw [Icc_self, Measure.real, measure_mono_null inter_subset_right (measure_singleton c)]
            simp
          linarith [hx.2]
        · exact hlt
      have haddA := disc_add_disc hA.measurableSet (by linarith : c - x ≤ d - x) hdx_le_b
      have hA_rb : 0 ≤ disc A (c - x) b := hI.2.2 (c - x) (by linarith) (by linarith)
      have hA_ub : disc A (d - x) b ≤ b - (d - x) := disc_le_len hdx_le_b
      have hA_eq : disc ((· + x) '' A) c d = disc A (c - x) (d - x) := by
        rw [← disc_add_const A (c - x) (d - x) x, sub_add_cancel, sub_add_cancel]
      have hdisc : 0 ≤ disc ((· + x) '' A) c d + disc B c d := by linarith
      have hTne : (B ∩ Icc c d).Nonempty := ⟨c, hcB, left_mem_Icc.mpr hcd.le⟩
      have hSne : (((· + x) '' A) ∩ Icc c d).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hdisjA : Disjoint A (Icc (c - x) (d - x)) := by
          rw [Set.disjoint_left]
          intro y hyA hyI
          have hm : y + x ∈ ((· + x) '' A) ∩ Icc c d :=
            ⟨⟨y, hyA, rfl⟩, by linarith [hyI.1], by linarith [hyI.2]⟩
          rw [hemp] at hm; exact hm
        have hAneg : disc A (c - x) (d - x) = -(d - c) := by
          rw [disc_eq_neg_len_of_disjoint hdisjA]; ring
        have hBle : disc B c d ≤ d - c := disc_le_len hcd.le
        have hA_eq_len : disc A (d - x) b = b - (d - x) := by linarith
        have hdx_in_A : d - x ∈ A := by
          have hsub := subset_of_disc_eq_len hA.isClosed (by linarith : d - x < b) hA_eq_len
          exact hsub (left_mem_Icc.mpr hdx_le_b)
        exact Set.disjoint_left.mp hdisjA hdx_in_A (right_mem_Icc.mpr (by linarith))
      have hScl : IsClosed ((· + x) '' A) :=
        (hA.isCompact.image (continuous_add_const x)).isClosed
      exact hmem_of_inter
        (Subset.refl _)
        (Icc_subset_Icc (by linarith) (by linarith))
        (closed_inter_nonempty_of_disc_add_nonneg hScl hB.isClosed hcd hSne hTne hdisc)
    · -- Case 4: `x > d - b` and `x ≥ c - a`. Interval `[a + x, d]`.
      push Not at hxca
      have hax_le_d : a + x ≤ d := by
        have h1 : disc B c d ≤ maxDisc B := disc_le_maxDisc hB.measure_ne_top hJ.1
        have h2 : disc A a b ≤ b - a := disc_le_len hI.1
        linarith
      rcases eq_or_lt_of_le hax_le_d with hax_eq | hax_lt
      · have h1 : disc B c d ≤ maxDisc B := disc_le_maxDisc hB.measure_ne_top hJ.1
        have h2 : disc A a b ≤ b - a := disc_le_len hI.1
        have hA_eq : disc A a b = b - a := by linarith
        have hB_eq : disc B c d = maxDisc B := by linarith
        have haA : a ∈ A := by
          rcases eq_or_lt_of_le hI.1 with rfl | hlt
          · exact hbA
          · exact subset_of_disc_eq_len hA.isClosed hlt hA_eq (left_mem_Icc.mpr hlt.le)
        have hdB : d ∈ B := by
          rcases eq_or_lt_of_le hJ.1 with rfl | hlt
          · exact hcB
          · by_contra hd_notB
            rcases Metric.isOpen_iff.mp hB.isClosed.isOpen_compl d hd_notB with ⟨δ, hδ, hball⟩
            set ε := min (δ / 2) (d - c)
            have hε : 0 < ε := lt_min (by linarith) (by linarith)
            have hdisjε : Disjoint B (Icc (d - ε) d) := by
              rw [Set.disjoint_left]
              intro y hyB hyI
              have hdist : dist y d < δ := by
                rw [Real.dist_eq, abs_lt]
                exact ⟨by linarith [hyI.1, min_le_left (δ / 2) (d - c)], by linarith [hyI.2]⟩
              exact hball hdist hyB
            have haddε := disc_add_disc hB.measurableSet
              (by linarith [min_le_right (δ / 2) (d - c)] : c ≤ d - ε)
              (by linarith : d - ε ≤ d)
            rw [disc_eq_neg_len_of_disjoint hdisjε] at haddε
            have hle' := disc_le_maxDisc hB.measure_ne_top
              (by linarith [min_le_right (δ / 2) (d - c)] : c ≤ d - ε)
            linarith
        exact ⟨d, ⟨hdB, right_mem_Icc.mpr hJ.1⟩, a, ⟨haA, left_mem_Icc.mpr hI.1⟩,
          by linarith⟩
      · have haddA := disc_add_disc hA.measurableSet (by linarith : a ≤ d - x) hdx_le_b
        have hA_ub : disc A (d - x) b ≤ b - (d - x) := disc_le_len hdx_le_b
        have haddB := disc_add_disc hB.measurableSet (by linarith : c ≤ a + x) hax_lt.le
        have hB_max : disc B c (a + x) ≤ maxDisc B :=
          disc_le_maxDisc hB.measure_ne_top (by linarith)
        have hA_eq : disc ((· + x) '' A) (a + x) d = disc A a (d - x) := by
          rw [← disc_add_const A a (d - x) x, sub_add_cancel]
        have hdisc : 0 ≤ disc ((· + x) '' A) (a + x) d + disc B (a + x) d := by linarith
        have hSne : (((· + x) '' A) ∩ Icc (a + x) d).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hdisjA : Disjoint A (Icc a (d - x)) := by
            rw [Set.disjoint_left]
            intro y hyA hyI
            have hm : y + x ∈ ((· + x) '' A) ∩ Icc (a + x) d :=
              ⟨⟨y, hyA, rfl⟩, by linarith [hyI.1], by linarith [hyI.2]⟩
            rw [hemp] at hm; exact hm
          have hAneg : disc A a (d - x) = -(d - x - a) := disc_eq_neg_len_of_disjoint hdisjA
          have hBle : disc B (a + x) d ≤ d - (a + x) := disc_le_len hax_lt.le
          have hA_eq_len : disc A (d - x) b = b - (d - x) := by linarith
          have hdx_in_A : d - x ∈ A :=
            subset_of_disc_eq_len hA.isClosed (by linarith : d - x < b) hA_eq_len
              (left_mem_Icc.mpr hdx_le_b)
          exact Set.disjoint_left.mp hdisjA hdx_in_A (right_mem_Icc.mpr (by linarith))
        have hTne : (B ∩ Icc (a + x) d).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hdisjB : Disjoint B (Icc (a + x) d) := Set.disjoint_iff_inter_eq_empty.mpr hemp
          have hBneg : disc B (a + x) d = -(d - (a + x)) := disc_eq_neg_len_of_disjoint hdisjB
          have hAle : disc A a (d - x) ≤ d - x - a := disc_le_len (by linarith)
          have hBmax_eq : disc B c (a + x) = maxDisc B := by linarith
          have hax_notB : a + x ∉ B := fun hm =>
            Set.disjoint_left.mp hdisjB hm (left_mem_Icc.mpr hax_lt.le)
          have hca_lt : c < a + x := by
            rcases eq_or_lt_of_le (by linarith : c ≤ a + x) with h | h
            · exact absurd (h ▸ hcB) hax_notB
            · exact h
          rcases Metric.isOpen_iff.mp hB.isClosed.isOpen_compl (a + x) hax_notB with
            ⟨δ, hδ, hball⟩
          set ε := min (δ / 2) (a + x - c)
          have hε : 0 < ε := lt_min (by linarith) (by linarith)
          have hdisjε : Disjoint B (Icc (a + x - ε) (a + x)) := by
            rw [Set.disjoint_left]
            intro y hyB hyI
            have hdist : dist y (a + x) < δ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [hyI.1, min_le_left (δ / 2) (a + x - c)], by linarith [hyI.2]⟩
            exact hball hdist hyB
          have haddε := disc_add_disc hB.measurableSet
            (by linarith [min_le_right (δ / 2) (a + x - c)] : c ≤ a + x - ε)
            (by linarith : a + x - ε ≤ a + x)
          rw [disc_eq_neg_len_of_disjoint hdisjε] at haddε
          have hle' := disc_le_maxDisc hB.measure_ne_top
            (by linarith [min_le_right (δ / 2) (a + x - c)] : c ≤ a + x - ε)
          linarith
        have hScl : IsClosed ((· + x) '' A) :=
          (hA.isCompact.image (continuous_add_const x)).isClosed
        exact hmem_of_inter
          (Icc_subset_Icc (by linarith) (le_refl d))
          (Icc_subset_Icc (by linarith) (by linarith))
          (closed_inter_nonempty_of_disc_add_nonneg hScl hB.isClosed hax_lt hSne hTne hdisc)

/-- Corollary 3.9 (`main step sums`, left-balanced version). -/
theorem main_step_sums_left {A B : Set ℝ} (hA : IsFinIntervals A) (hB : IsFinIntervals B)
    {a b c d : ℝ} (hI : IsLeftBalanced A a b) (hJ : IsLeftBalanced B c d)
    (hd : maxDisc B ≤ disc A a b) :
    Icc (a + c) (a + c + 2 * volume.real (B ∩ Icc c d)) ⊆ (A ∩ Icc a b) + (B ∩ Icc c d) :=
      by
  have hd' : maxDisc B ≤ disc (-A) (-b) (-a) := by rwa [disc_neg]
  have hms := main_step hA.neg hB hI.neg hJ hd'
  intro x hx
  have hx' : x ∈ Icc (c - -a) (c - -a + 2 * volume.real (B ∩ Icc c d)) := by
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rcases hms hx' with ⟨y, hyB, z, ⟨hzA, hz1, hz2⟩, rfl⟩
  refine ⟨-z, ⟨by simpa using hzA, by linarith, by linarith⟩, y, hyB, by ring⟩

/-- Corollary 3.9 (`main step sums`, right-balanced version). -/
theorem main_step_sums_right {A B : Set ℝ} (hA : IsFinIntervals A) (hB : IsFinIntervals B)
    {a b c d : ℝ} (hI : IsRightBalanced A a b) (hJ : IsRightBalanced B c d)
    (hd : maxDisc B ≤ disc A a b) :
    Icc (b + d - 2 * volume.real (B ∩ Icc c d)) (b + d) ⊆ (A ∩ Icc a b) + (B ∩ Icc c d) :=
      by
  have hd' : maxDisc (-B) ≤ disc (-A) (-b) (-a) := by rwa [maxDisc_neg, disc_neg]
  have hms := main_step_sums_left hA.neg hB.neg hI.neg hJ.neg hd'
  have hvol : volume.real ((-B) ∩ Icc (-d) (-c)) = volume.real (B ∩ Icc c d) := by
    have hset : (-B) ∩ Icc (-d) (-c) = Neg.neg ⁻¹' (B ∩ Icc c d) := by
      ext t; simp only [mem_inter_iff, Set.mem_neg, mem_Icc, mem_preimage]
      constructor <;> rintro ⟨ht, h1, h2⟩ <;> exact ⟨ht, by linarith, by linarith⟩
    rw [hset, Measure.real, Measure.real, Measure.measure_preimage_neg]
  intro x hx
  have hx' : -x ∈ Icc (-b + -d) (-b + -d + 2 * volume.real ((-B) ∩ Icc (-d) (-c))) := by
    rw [hvol]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rcases hms hx' with ⟨u, ⟨huA, hu1, hu2⟩, v, ⟨hvB, hv1, hv2⟩, huv⟩
  refine ⟨-u, ⟨by simpa using huA, by linarith, by linarith⟩,
    -v, ⟨by simpa using hvB, by linarith, by linarith⟩, by linarith⟩

/-- Maximal left-balanced right endpoint starting at `c₀ = sInf B` for `B = unionIntervals L`. -/
theorem exists_max_left_balanced_split {L : List (ℝ × ℝ)} (hL : IsIntervalList L)
    (hLne : L ≠ []) :
    let B := unionIntervals L
    let c₀ := sInf B
    ∃ (d₁ : ℝ) (L₁ L₂ : List (ℝ × ℝ)),
      IsLeftBalanced B c₀ d₁ ∧
      IsIntervalList L₁ ∧ IsIntervalList L₂ ∧
      L₁ ≠ [] ∧ L = L₁ ++ L₂ ∧
      unionIntervals L₁ = B ∩ Icc c₀ d₁ ∧
      unionIntervals L₂ = B \ Icc c₀ d₁ ∧
      (∀ q ∈ L₂, c₀ + 2 * volume.real (B ∩ Icc c₀ d₁) < q.1) := by
  intro B c₀
  have hBfin : IsFinIntervals B := ⟨L, hL, rfl⟩
  have hBcomp : IsCompact B := hBfin.isCompact
  rcases List.exists_cons_of_ne_nil hLne with ⟨p₀, rest₀, hL_eq⟩
  have hc₀_eq : c₀ = p₀.1 := by
    apply le_antisymm
    · refine csInf_le hBcomp.bddBelow ?_
      dsimp only [B]; rw [hL_eq, unionIntervals_cons]
      exact Or.inl ⟨le_refl _, (hL_eq ▸ hL).head_le⟩
    · refine le_csInf ⟨p₀.1, ?_⟩ ?_
      · dsimp only [B]; rw [hL_eq, unionIntervals_cons]
        exact Or.inl ⟨le_refl _, (hL_eq ▸ hL).head_le⟩
      · intro x hx
        dsimp only [B] at hx; rw [hL_eq, unionIntervals_cons] at hx
        rcases hx with ⟨h1, _⟩ | hxrest
        · exact h1
        · simp only [unionIntervals, mem_iUnion, mem_Icc] at hxrest
          rcases hxrest with ⟨q, hq, hq1, _⟩
          have hlt := (hL_eq ▸ hL).lt_of_cons_mem hq
          linarith [(hL_eq ▸ hL).head_le]
  have hc₀_mem : c₀ ∈ B := by
    rw [hc₀_eq]; dsimp only [B]; rw [hL_eq, unionIntervals_cons]
    exact Or.inl ⟨le_refl _, (hL_eq ▸ hL).head_le⟩
  let S : Set ℝ := {d | IsLeftBalanced B c₀ d}
  have hc₀_in_S : c₀ ∈ S :=
    ⟨le_refl c₀, fun _ => hc₀_mem, fun x h1 h2 => by
      have : x = c₀ := le_antisymm h2 h1; subst this; rw [disc_self]⟩
  have hSne : S.Nonempty := ⟨c₀, hc₀_in_S⟩
  have hSbdd : BddAbove S := by
    refine ⟨c₀ + 2 * volume.real B, ?_⟩
    intro d hd
    have h0 := hd.disc_nonneg
    simp only [disc] at h0
    have hle : volume.real (B ∩ Icc c₀ d) ≤ volume.real B :=
      measureReal_mono inter_subset_left hBfin.measure_ne_top
    linarith
  set d₁ := sSup S
  have hc₀_le_d₁ : c₀ ≤ d₁ := le_csSup hSbdd hc₀_in_S
  have hd₁_lb : IsLeftBalanced B c₀ d₁ := by
    refine ⟨hc₀_le_d₁, fun _ => hc₀_mem, fun x hx1 hx2 => ?_⟩
    rcases eq_or_lt_of_le hx2 with rfl | hlt
    · by_contra hneg
      push Not at hneg
      have hcont : Continuous (fun t => disc B c₀ t) :=
        (continuous_disc B).comp (continuous_const.prodMk continuous_id)
      rcases Metric.continuous_iff.mp hcont d₁ (-disc B c₀ d₁ / 2) (by linarith) with
        ⟨δ, hδ, hball⟩
      rcases exists_lt_of_lt_csSup hSne (by linarith : d₁ - δ < d₁) with ⟨d', hd'S, hd'gt⟩
      have hd'le : d' ≤ d₁ := le_csSup hSbdd hd'S
      have hdist : dist d' d₁ < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      have hnear := hball d' hdist
      rw [Real.dist_eq, abs_lt] at hnear
      linarith [hd'S.disc_nonneg]
    · rcases exists_lt_of_lt_csSup hSne hlt with ⟨d', hd'S, hd'gt⟩
      exact hd'S.2.2 x hx1 hd'gt.le
  -- Every interval in `L` is either `q.2 ≤ d₁` or `d₁ < q.1`.
  have hsplit_elem : ∀ q ∈ L, q.2 ≤ d₁ ∨ d₁ < q.1 := by
    intro q hq
    by_contra hnot
    push Not at hnot
    have hq_lb : IsLeftBalanced B q.1 q.2 := by
      refine ⟨hL.le_of_mem hq, fun _ => ?_, fun x hx1 hx2 => ?_⟩
      · simp only [B, unionIntervals, mem_iUnion, mem_Icc]
        exact ⟨q, hq, le_refl _, hL.le_of_mem hq⟩
      · have hsub : Icc q.1 x ⊆ B := by
          intro t ht
          simp only [B, unionIntervals, mem_iUnion, mem_Icc]
          exact ⟨q, hq, ht.1, le_trans ht.2 hx2⟩
        rw [disc_eq_len_of_subset hx1 hsub]
        linarith
    have hov : (Icc c₀ d₁ ∩ Icc q.1 q.2).Nonempty := by
      refine ⟨max c₀ q.1, ⟨le_max_left _ _, max_le hc₀_le_d₁ hnot.2⟩,
        ⟨le_max_right _ _, max_le (le_trans hc₀_le_d₁ hnot.1.le) (hL.le_of_mem hq)⟩⟩
    have hunion := union_left_balanced hBfin.measurableSet hd₁_lb hq_lb hov
    have hc₀_le_q : c₀ ≤ q.1 := csInf_le hBcomp.bddBelow (by
      simp only [B, unionIntervals, mem_iUnion, mem_Icc]
      exact ⟨q, hq, le_refl _, hL.le_of_mem hq⟩)
    rw [min_eq_left hc₀_le_q, max_eq_right hnot.1.le] at hunion
    have hle : q.2 ≤ d₁ := le_csSup hSbdd hunion
    linarith [hnot.1]
  -- Split `L` into `L₁ = L.filter (·.2 ≤ d₁)` and `L₂ = L.filter (d₁ < ·.1)`.
  let L₁ := L.takeWhile (fun q => decide (q.2 ≤ d₁))
  let L₂ := L.dropWhile (fun q => decide (q.2 ≤ d₁))
  have hL_app : L = L₁ ++ L₂ := (List.takeWhile_append_dropWhile).symm
  have hL₁_prop : ∀ q ∈ L₁, q.2 ≤ d₁ := by
    have htw : ∀ (M : List (ℝ × ℝ)) (q : ℝ × ℝ),
        q ∈ M.takeWhile (fun r => decide (r.2 ≤ d₁)) → q.2 ≤ d₁ := by
      intro M q hq
      induction M with
      | nil => simp at hq
      | cons a rest ih =>
        simp only [List.takeWhile_cons] at hq
        cases hdec : decide (a.2 ≤ d₁)
        · simp [hdec] at hq
        · simp [hdec] at hq
          rcases hq with rfl | hrest
          · exact of_decide_eq_true hdec
          · exact ih hrest
    exact htw L
  have hL₂_prop : ∀ q ∈ L₂, d₁ < q.1 := by
    intro q hq
    cases hL₂_eq : L₂ with
    | nil => rw [hL₂_eq] at hq; simp at hq
    | cons r tail =>
      have hr_not : ¬ r.2 ≤ d₁ := by
        by_contra hrle
        have h1 : decide (r.2 ≤ d₁) = true := decide_eq_true hrle
        have h2 : (L.dropWhile (fun q => decide (q.2 ≤ d₁))).head? = some r := by
          simp [L₂, hL₂_eq]
        have h3 : ∀ (M : List (ℝ × ℝ)) (x : ℝ × ℝ),
            (M.dropWhile (fun q => decide (q.2 ≤ d₁))).head? = some x →
            decide (x.2 ≤ d₁) = false := by
          intro M x hx
          induction M with
          | nil => simp at hx
          | cons a as ih =>
            simp only [List.dropWhile_cons] at hx
            cases hdec : decide (a.2 ≤ d₁)
            · simp [hdec] at hx; subst hx; exact hdec
            · simp [hdec] at hx; exact ih hx
        exact Bool.noConfusion (h1.symm.trans (h3 L r h2))
      have hr_mem : r ∈ L := by
        rw [hL_app, hL₂_eq]; simp
      have hr_gt : d₁ < r.1 := (hsplit_elem r hr_mem).resolve_left hr_not
      rw [hL₂_eq] at hq
      rcases List.mem_cons.mp hq with rfl | hqtail
      · exact hr_gt
      · have hpw : L₂.Pairwise (fun a b => a.2 < b.1) := by
          have hpwL := hL.pairwise_lt
          rw [hL_app, List.pairwise_append] at hpwL
          exact hpwL.2.1
        rw [hL₂_eq, List.pairwise_cons] at hpw
        have hlt : r.2 < q.1 := hpw.1 q hqtail
        linarith [hL.le_of_mem hr_mem]
  have hL₁_il : IsIntervalList L₁ := by
    apply isIntervalList_of_pairwise (fun q hq => hL.le_of_mem (hL_app ▸ List.mem_append_left _
      hq))
    have hpwL := hL.pairwise_lt
    rw [hL_app, List.pairwise_append] at hpwL
    exact hpwL.1
  have hL₂_il : IsIntervalList L₂ := by
    apply isIntervalList_of_pairwise (fun q hq => hL.le_of_mem (hL_app ▸ List.mem_append_right _
      hq))
    have hpwL := hL.pairwise_lt
    rw [hL_app, List.pairwise_append] at hpwL
    exact hpwL.2.1
  have hL₁_ne : L₁ ≠ [] := by
    have hp₀_le : p₀.2 ≤ d₁ := by
      have hp₀_mem : p₀ ∈ L := by rw [hL_eq]; simp
      rcases hsplit_elem p₀ hp₀_mem with h | h
      · exact h
      · linarith [hc₀_le_d₁, hc₀_eq]
    intro hemp
    have hL₂_eq : L₂ = L := by rw [hL_app, hemp, List.nil_append]
    have hp₀_L₂ : p₀ ∈ L₂ := by rw [hL₂_eq, hL_eq]; simp
    linarith [hL₂_prop p₀ hp₀_L₂, hc₀_le_d₁, hc₀_eq]
  have hu₁ : unionIntervals L₁ = B ∩ Icc c₀ d₁ := by
    ext x
    constructor
    · intro hx
      have hxB : x ∈ B := by
        rw [show B = unionIntervals (L₁ ++ L₂) from congrArg unionIntervals hL_app,
          unionIntervals_append]
        exact Or.inl hx
      simp only [unionIntervals, mem_iUnion, mem_Icc] at hx
      rcases hx with ⟨q, hq, hq1, hq2⟩
      exact ⟨hxB, csInf_le hBcomp.bddBelow hxB, le_trans hq2 (hL₁_prop q hq)⟩
    · rintro ⟨hxB, _, hxd₁⟩
      rw [show B = unionIntervals (L₁ ++ L₂) from congrArg unionIntervals hL_app,
        unionIntervals_append] at hxB
      rcases hxB with hx1 | hx2
      · exact hx1
      · simp only [unionIntervals, mem_iUnion, mem_Icc] at hx2
        rcases hx2 with ⟨q, hq, hq1, _⟩
        linarith [hL₂_prop q hq]
  have hu₂ : unionIntervals L₂ = B \ Icc c₀ d₁ := by
    ext x
    constructor
    · intro hx
      have hxB : x ∈ B := by
        rw [show B = unionIntervals (L₁ ++ L₂) from congrArg unionIntervals hL_app,
          unionIntervals_append]
        exact Or.inr hx
      refine ⟨hxB, fun hxI => ?_⟩
      simp only [unionIntervals, mem_iUnion, mem_Icc] at hx
      rcases hx with ⟨q, hq, hq1, _⟩
      linarith [hL₂_prop q hq, hxI.2]
    · rintro ⟨hxB, hxnot⟩
      rw [show B = unionIntervals (L₁ ++ L₂) from congrArg unionIntervals hL_app,
        unionIntervals_append] at hxB
      rcases hxB with hx1 | hx2
      · exfalso; apply hxnot
        have hxB' : x ∈ B := by
          rw [show B = unionIntervals (L₁ ++ L₂) from congrArg unionIntervals hL_app,
            unionIntervals_append]
          exact Or.inl hx1
        simp only [unionIntervals, mem_iUnion, mem_Icc] at hx1
        rcases hx1 with ⟨q, hq, _, hq2⟩
        exact ⟨csInf_le hBcomp.bddBelow hxB', le_trans hq2 (hL₁_prop q hq)⟩
      · exact hx2
  refine ⟨d₁, L₁, L₂, hd₁_lb, hL₁_il, hL₂_il, hL₁_ne, hL_app, hu₁, hu₂, ?_⟩
  intro q hq
  by_contra hle
  push Not at hle
  have hqL : q ∈ L := hL_app ▸ List.mem_append_right _ hq
  have hd₁_lt_q : d₁ < q.1 := hL₂_prop q hq
  have hlb_q1 : IsLeftBalanced B c₀ q.1 := by
    refine ⟨le_trans hc₀_le_d₁ hd₁_lt_q.le, fun heq => by linarith, fun x hx1 hx2 => ?_⟩
    by_cases hxd₁ : x ≤ d₁
    · exact hd₁_lb.2.2 x hx1 hxd₁
    · push Not at hxd₁
      have hsub : B ∩ Icc c₀ d₁ ⊆ B ∩ Icc c₀ x :=
        inter_subset_inter_right B (Icc_subset_Icc_right hxd₁.le)
      have hvol : volume.real (B ∩ Icc c₀ d₁) ≤ volume.real (B ∩ Icc c₀ x) :=
        measureReal_mono hsub
          (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
      simp only [disc]
      linarith
  have hq_lb : IsLeftBalanced B q.1 q.2 := by
    refine ⟨hL.le_of_mem hqL, fun _ => ?_, fun x hx1 hx2 => ?_⟩
    · simp only [B, unionIntervals, mem_iUnion, mem_Icc]
      exact ⟨q, hqL, le_refl _, hL.le_of_mem hqL⟩
    · have hsub : Icc q.1 x ⊆ B := by
        intro t ht
        simp only [B, unionIntervals, mem_iUnion, mem_Icc]
        exact ⟨q, hqL, ht.1, le_trans ht.2 hx2⟩
      rw [disc_eq_len_of_subset hx1 hsub]
      linarith
  have hunion := union_left_balanced hBfin.measurableSet hlb_q1 hq_lb
    ⟨q.1, right_mem_Icc.mpr (le_trans hc₀_le_d₁ hd₁_lt_q.le),
      left_mem_Icc.mpr (hL.le_of_mem hqL)⟩
  rw [min_eq_left (le_trans hc₀_le_d₁ hd₁_lt_q.le), max_eq_right (hL.le_of_mem hqL)] at hunion
  have hq2_le : q.2 ≤ d₁ := le_csSup hSbdd hunion
  linarith [hL.le_of_mem hqL]

/-- Corollary 3.11 (`key bound`, left-balanced version). -/
theorem key_bound_left {A B : Set ℝ} (hA : IsFinIntervals A) (hB : IsFinIntervals B)
    (hBne : B.Nonempty) {a b : ℝ} (hI : IsLeftBalanced A a b) (hd : maxDisc B ≤ disc A a b) :
    2 * volume.real B ≤
      volume.real ((B + (A ∩ Icc a b)) ∩ Icc (a + sInf B) (a + sSup B + discR B)) := by
  have hmain : ∀ n : ℕ, ∀ L : List (ℝ × ℝ), IsIntervalList L → L ≠ [] →
    L.length ≤ n →
      maxDisc (unionIntervals L) ≤ disc A a b →
      2 * volume.real (unionIntervals L) ≤
        volume.real ((unionIntervals L + (A ∩ Icc a b)) ∩
          Icc (a + sInf (unionIntervals L))
            (a + sSup (unionIntervals L) + discR (unionIntervals L))) := by
    intro n
    induction n with
    | zero =>
      intro L _ hne hlen _
      exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hne
    | succ m ih =>
      intro L hL hLne hlen hdL
      set B₀ := unionIntervals L
      have hB₀fin : IsFinIntervals B₀ := ⟨L, hL, rfl⟩
      have hB₀comp : IsCompact B₀ := hB₀fin.isCompact
      rcases exists_max_left_balanced_split hL hLne with
        ⟨d₁, L₁, L₂, hd₁_lb, hL₁, hL₂, hL₁ne, hL_app, hu₁, hu₂, hgap⟩
      set B₁ := unionIntervals L₁
      set B₂ := unionIntervals L₂
      have hms := main_step_sums_left hA hB₀fin hI hd₁_lb hdL
      rw [add_comm (A ∩ Icc a b)] at hms
      have hB₁_sub : B₁ = B₀ ∩ Icc (sInf B₀) d₁ := hu₁
      have hK₁_sub : Icc (a + sInf B₀) (a + sInf B₀ + 2 * volume.real B₁) ⊆
          B₀ + (A ∩ Icc a b) := by
        rw [hB₁_sub]
        exact hms.trans (add_subset_add_right inter_subset_left)
      cases hL₂_eq : L₂ with
      | nil =>
        have hB₀_eq : B₀ = B₁ := by
          simp only [B₀, B₁, hL_app, hL₂_eq, List.append_nil]
        have hB₀ne : B₀.Nonempty := by
          rcases List.exists_cons_of_ne_nil hLne with ⟨p, _, hp⟩
          refine ⟨p.1, ?_⟩
          rw [show B₀ = unionIntervals L from rfl, hp, unionIntervals_cons]
          exact Or.inl ⟨le_refl _, (hp ▸ hL).head_le⟩
        have hinf_le_sup : sInf B₀ ≤ sSup B₀ :=
          le_csSup hB₀comp.bddAbove (hB₀comp.sInf_mem hB₀ne)
        have hB₀_Icc : B₀ ∩ Icc (sInf B₀) (sSup B₀) = B₀ := by
          ext t; simp only [mem_inter_iff, mem_Icc, and_iff_left_iff_imp]
          intro ht; exact ⟨csInf_le hB₀comp.bddBelow ht, le_csSup hB₀comp.bddAbove ht⟩
        have hdisc_le : disc B₀ (sInf B₀) (sSup B₀) ≤ discR B₀ :=
          disc_le_mMinus hB₀fin.measure_ne_top hinf_le_sup
        have hright_le : a + sInf B₀ + 2 * volume.real B₁ ≤ a + sSup B₀ + discR B₀ := by
          rw [← hB₀_eq]
          simp only [disc, hB₀_Icc] at hdisc_le
          linarith
        have hsub : Icc (a + sInf B₀) (a + sInf B₀ + 2 * volume.real B₁) ⊆
            (B₀ + (A ∩ Icc a b)) ∩ Icc (a + sInf B₀) (a + sSup B₀ + discR B₀) :=
          subset_inter hK₁_sub (Icc_subset_Icc_right hright_le)
        have hfin : volume ((B₀ + (A ∩ Icc a b)) ∩
            Icc (a + sInf B₀) (a + sSup B₀ + discR B₀)) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
        have hvol := measureReal_mono hsub hfin
        rw [Real.volume_real_Icc_of_le (by linarith [measureReal_nonneg (μ := volume) (s :=
          B₁)]),
          ← hB₀_eq] at hvol
        linarith
      | cons q₀ tail =>
        have hL₂ne : L₂ ≠ [] := by rw [hL₂_eq]; simp
        have hL₂_len : L₂.length ≤ m := by
          have hlen_app : L.length = L₁.length + L₂.length := by rw [hL_app, List.length_append]
          have h1 : 1 ≤ L₁.length := List.length_pos_of_ne_nil hL₁ne
          omega
        have hB₂_sub : B₂ ⊆ B₀ := by
          rw [show B₀ = unionIntervals (L₁ ++ L₂) from congrArg unionIntervals hL_app,
            unionIntervals_append]
          exact subset_union_right
        have hdB₂ : maxDisc B₂ ≤ disc A a b :=
          (maxDisc_mono hB₀fin.measure_ne_top hB₂_sub).trans hdL
        have hih := ih L₂ hL₂ hL₂ne hL₂_len hdB₂
        have hB₂comp : IsCompact B₂ := unionIntervals_isCompact L₂
        have hB₂ne : B₂.Nonempty := by
          refine ⟨q₀.1, ?_⟩
          simp only [B₂, hL₂_eq, unionIntervals_cons, mem_union, mem_Icc]
          exact Or.inl ⟨le_refl _, (hL₂_eq ▸ hL₂).head_le⟩
        have hinfB₂ : sInf B₂ = q₀.1 := by
          apply le_antisymm
          · exact csInf_le hB₂comp.bddBelow (by
              simp only [B₂, hL₂_eq, unionIntervals_cons, mem_union, mem_Icc]
              exact Or.inl ⟨le_refl _, (hL₂_eq ▸ hL₂).head_le⟩)
          · refine le_csInf hB₂ne ?_
            intro x hx
            simp only [B₂, hL₂_eq, unionIntervals_cons, mem_union, mem_Icc] at hx
            rcases hx with ⟨h1, _⟩ | hxrest
            · exact h1
            · simp only [unionIntervals, mem_iUnion, mem_Icc] at hxrest
              rcases hxrest with ⟨q, hq, hq1, _⟩
              have hlt := (hL₂_eq ▸ hL₂).lt_of_cons_mem hq
              linarith [(hL₂_eq ▸ hL₂).head_le]
        have hgap₀ : sInf B₀ + 2 * volume.real B₁ < sInf B₂ := by
          rw [hinfB₂, hB₁_sub]
          exact hgap q₀ (by rw [hL₂_eq]; simp)
        have hsupB₂ : sSup B₂ = sSup B₀ := by
          apply le_antisymm
          · exact csSup_le hB₂ne (fun x hx => le_csSup hB₀comp.bddAbove (hB₂_sub hx))
          · refine csSup_le (hB₂ne.mono hB₂_sub) ?_
            intro x hx
            rw [show B₀ = unionIntervals (L₁ ++ L₂) from congrArg unionIntervals hL_app,
              unionIntervals_append] at hx
            rcases hx with hx1 | hx2
            · have hxd₁ : x ≤ d₁ := by
                have hx1' : x ∈ B₀ ∩ Icc (sInf B₀) d₁ := hB₁_sub ▸ hx1
                exact hx1'.2.2
              have hq₀_in : q₀.1 ∈ B₂ := by
                simp only [B₂, hL₂_eq, unionIntervals_cons, mem_union, mem_Icc]
                exact Or.inl ⟨le_refl _, (hL₂_eq ▸ hL₂).head_le⟩
              have h1 : d₁ < q₀.1 := by
                have h2 : sInf B₀ + 2 * volume.real B₁ < q₀.1 := hinfB₂ ▸ hgap₀
                have h3 : 0 ≤ disc B₀ (sInf B₀) d₁ := hd₁_lb.disc_nonneg
                simp only [disc, ← hB₁_sub] at h3
                linarith
              exact le_trans (le_trans hxd₁ h1.le) (le_csSup hB₂comp.bddAbove hq₀_in)
            · exact le_csSup hB₂comp.bddAbove hx2
        have hdiscR_le : discR B₂ ≤ discR B₀ := by
          simp only [discR, hsupB₂]
          refine csSup_le ⟨0, sSup B₀, le_refl _, (disc_self B₂ _).symm⟩ ?_
          rintro r ⟨x, hx, rfl⟩
          exact (disc_mono hB₂_sub x (sSup B₀)).trans (disc_le_mMinus hB₀fin.measure_ne_top
            hx)
        set K₁ := Icc (a + sInf B₀) (a + sInf B₀ + 2 * volume.real B₁)
        set K₂ := (B₂ + (A ∩ Icc a b)) ∩ Icc (a + sInf B₂) (a + sSup B₂ + discR B₂)
        have hK₁_in : K₁ ⊆
          (B₀ + (A ∩ Icc a b)) ∩ Icc (a + sInf B₀) (a + sSup B₀ + discR B₀) := by
          refine subset_inter hK₁_sub (Icc_subset_Icc_right ?_)
          have h1 : sInf B₂ ≤ sSup B₂ :=
            le_csSup hB₂comp.bddAbove (hB₂comp.sInf_mem hB₂ne)
          have h2 : 0 ≤ discR B₀ := mMinus_nonneg hB₀fin.measure_ne_top (sSup B₀)
          linarith
        have hK₂_in : K₂ ⊆
          (B₀ + (A ∩ Icc a b)) ∩ Icc (a + sInf B₀) (a + sSup B₀ + discR B₀) := by
          refine inter_subset_inter (add_subset_add_right hB₂_sub) (Icc_subset_Icc ?_ ?_)
          · linarith [csInf_le hB₀comp.bddBelow (hB₂_sub (hB₂comp.sInf_mem hB₂ne))]
          · linarith
        have hdisjK : Disjoint K₁ K₂ := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          linarith [hx1.2, hx2.2.1]
        have hK₂_meas : MeasurableSet K₂ :=
          ((hB₂comp.add (hA.inter_Icc a b).isCompact).isClosed.measurableSet).inter
            measurableSet_Icc
        have hfinK₁ : volume K₁ ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
        have hfinK₂ : volume K₂ ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
        have hfinTot : volume ((B₀ + (A ∩ Icc a b)) ∩
            Icc (a + sInf B₀) (a + sSup B₀ + discR B₀)) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
        have hvol_union : volume.real K₁ + volume.real K₂ ≤
            volume.real ((B₀ + (A ∩ Icc a b)) ∩
              Icc (a + sInf B₀) (a + sSup B₀ + discR B₀)) := by
          rw [← measureReal_union hdisjK hK₂_meas hfinK₁ hfinK₂]
          exact measureReal_mono (union_subset hK₁_in hK₂_in) hfinTot
        have hvolK₁ : volume.real K₁ = 2 * volume.real B₁ := by
          rw [Real.volume_real_Icc_of_le (by linarith [measureReal_nonneg (μ := volume) (s :=
            B₁)])]
          ring
        have hvolB₀ : volume.real B₀ = volume.real B₁ + volume.real B₂ := by
          have hB_union : B₀ = B₁ ∪ B₂ := by
            rw [show B₀ = unionIntervals (L₁ ++ L₂) from congrArg unionIntervals hL_app,
              unionIntervals_append]
          have hdisjB : Disjoint B₁ B₂ := by
            rw [hu₁, hu₂]
            exact disjoint_sdiff_self_right.mono_left inter_subset_right
          rw [hB_union, measureReal_union hdisjB hB₂comp.isClosed.measurableSet
            (unionIntervals_isCompact L₁).measure_lt_top.ne hB₂comp.measure_lt_top.ne]
        linarith
  rcases hB with ⟨L, hL, rfl⟩
  have hLne : L ≠ [] := by
    intro hemp
    rw [hemp, unionIntervals_nil] at hBne
    exact hBne.ne_empty rfl
  exact hmain L.length L hL hLne (le_refl _) hd

/-- Corollary 3.11 (`key bound`, right-balanced version). -/
theorem key_bound_right {A B : Set ℝ} (hA : IsFinIntervals A) (hB : IsFinIntervals B)
    (hBne : B.Nonempty) {a b : ℝ} (hI : IsRightBalanced A a b) (hd : maxDisc B ≤ disc A a b) :
    2 * volume.real B ≤
      volume.real ((B + (A ∩ Icc a b)) ∩ Icc (b + sInf B - discL B) (b + sSup B)) := by
  have hd' : maxDisc (-B) ≤ disc (-A) (-b) (-a) := by rwa [maxDisc_neg, disc_neg]
  have hkb := key_bound_left hA.neg hB.neg (Set.Nonempty.neg hBne) hI.neg hd'
  have hinf : sInf (-B) = -sSup B := by
    apply le_antisymm
    · exact csInf_le hB.isCompact.neg.bddBelow (by simpa using hB.isCompact.sSup_mem hBne)
    · refine le_csInf (Set.Nonempty.neg hBne) ?_
      intro x hx
      have h1 : -x ≤ sSup B := le_csSup hB.isCompact.bddAbove hx
      linarith
  have hsup : sSup (-B) = -sInf B := by
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.neg hBne) ?_
      intro x hx
      have h1 : sInf B ≤ -x := csInf_le hB.isCompact.bddBelow hx
      linarith
    · exact le_csSup hB.isCompact.neg.bddAbove (by simpa using hB.isCompact.sInf_mem hBne)
  have hvolB : volume.real (-B) = volume.real B := by
    have hpre : -B = Neg.neg ⁻¹' B := rfl
    rw [Measure.real, Measure.real, hpre, Measure.measure_preimage_neg]
  rw [hinf, hsup, discR_neg hB.isCompact hBne, hvolB] at hkb
  have hset : ((-B) + ((-A) ∩ Icc (-b) (-a))) ∩ Icc (-b + -sSup B) (-b + -sInf B + discL B) =
      Neg.neg ⁻¹' ((B + (A ∩ Icc a b)) ∩ Icc (b + sInf B - discL B) (b + sSup B)) := by
    ext x
    simp only [mem_inter_iff, Set.mem_add, Set.mem_neg, mem_Icc, mem_preimage]
    constructor
    · rintro ⟨⟨u, hu, v, ⟨hv, hv1, hv2⟩, huv⟩, hx1, hx2⟩
      exact ⟨⟨-u, hu, -v, ⟨hv, by linarith, by linarith⟩, by linarith⟩,
        by linarith, by linarith⟩
    · rintro ⟨⟨u, hu, v, ⟨hv, hv1, hv2⟩, huv⟩, hx1, hx2⟩
      exact ⟨⟨-u, by simpa using hu, -v, ⟨by simpa using hv, by linarith, by linarith⟩,
        by linarith⟩, by linarith, by linarith⟩
  rw [hset] at hkb
  have hvol_rhs :
      volume.real (Neg.neg ⁻¹' ((B + (A ∩ Icc a b)) ∩ Icc (b + sInf B - discL B) (b +
        sSup B))) =
      volume.real ((B + (A ∩ Icc a b)) ∩ Icc (b + sInf B - discL B) (b + sSup B)) := by
    rw [Measure.real, Measure.real, Measure.measure_preimage_neg]
  rwa [hvol_rhs] at hkb

/-! ### Section 3.2: Theorem 3.12 (`offdiagonal_main2`) and self-difference corollary -/

/-- Maximal balanced right endpoint starting at `sInf A`. -/
theorem exists_max_balanced_left {A : Set ℝ} (hA : IsCompact A) (hAne : A.Nonempty) :
    ∃ b₁, IsBalanced A (sInf A) b₁ ∧ ∀ b, IsBalanced A (sInf A) b → b ≤ b₁ := by
  let S : Set ℝ := {b | IsBalanced A (sInf A) b}
  have ha_mem : sInf A ∈ A := hA.sInf_mem hAne
  have ha_in_S : sInf A ∈ S :=
    ⟨⟨le_refl _, fun _ => ha_mem, fun x h1 h2 => by
        have : x = sInf A := le_antisymm h2 h1; subst this; rw [disc_self]⟩,
      ⟨le_refl _, fun _ => ha_mem, fun x h1 h2 => by
        have : x = sInf A := le_antisymm h2 h1; subst this; rw [disc_self]⟩⟩
  have hSne : S.Nonempty := ⟨sInf A, ha_in_S⟩
  have hSbdd : BddAbove S := by
    refine ⟨sSup A, fun b hb => ?_⟩
    exact le_csSup hA.bddAbove (hb.2.right_mem hA.isClosed)
  set b₁ := sSup S
  have ha_le : sInf A ≤ b₁ := le_csSup hSbdd ha_in_S
  have hbal : IsBalanced A (sInf A) b₁ := by
    refine ⟨⟨ha_le, fun _ => ha_mem, fun x hx1 hx2 => ?_⟩,
      ⟨ha_le, fun _ => ha_mem, fun x hx1 hx2 => ?_⟩⟩
    · rcases eq_or_lt_of_le hx2 with rfl | hlt
      · by_contra hneg
        push Not at hneg
        have hcont : Continuous (fun t => disc A (sInf A) t) :=
          (continuous_disc A).comp (continuous_const.prodMk continuous_id)
        rcases Metric.continuous_iff.mp hcont b₁ (-disc A (sInf A) b₁ / 2) (by linarith) with
          ⟨δ, hδ, hball⟩
        rcases exists_lt_of_lt_csSup hSne (by linarith : b₁ - δ < b₁) with
          ⟨b', hb'S, hb'gt⟩
        have hb'le : b' ≤ b₁ := le_csSup hSbdd hb'S
        have hnear := hball b' (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
        rw [Real.dist_eq, abs_lt] at hnear
        linarith [hb'S.1.disc_nonneg]
      · rcases exists_lt_of_lt_csSup hSne hlt with ⟨b', hb'S, hb'gt⟩
        exact hb'S.1.2.2 x hx1 hb'gt.le
    · rcases eq_or_lt_of_le hx2 with rfl | hlt
      · rw [disc_self]
      · by_contra hneg
        push Not at hneg
        have hcont : Continuous (fun t => disc A x t) :=
          (continuous_disc A).comp (continuous_const.prodMk continuous_id)
        rcases Metric.continuous_iff.mp hcont b₁ (-disc A x b₁ / 2) (by linarith) with
          ⟨δ, hδ, hball⟩
        rcases exists_lt_of_lt_csSup hSne (max_lt hlt (by linarith) : max x (b₁ - δ) < b₁) with
          ⟨b', hb'S, hb'gt⟩
        have hb'le : b' ≤ b₁ := le_csSup hSbdd hb'S
        have hxb' : x ≤ b' := le_trans (le_max_left _ _) hb'gt.le
        have hnear := hball b' (by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right x (b₁ - δ)], by linarith⟩)
        rw [Real.dist_eq, abs_lt] at hnear
        linarith [hb'S.2.2.2 x hx1 hxb']
  exact ⟨b₁, hbal, fun b hb => le_csSup hSbdd hb⟩

/-- Maximal balanced left endpoint ending at `sSup A`. -/
theorem exists_max_balanced_right {A : Set ℝ} (hA : IsCompact A) (hAne : A.Nonempty) :
    ∃ a₁, IsBalanced A a₁ (sSup A) ∧ ∀ a, IsBalanced A a (sSup A) → a₁ ≤ a := by
  rcases exists_max_balanced_left hA.neg (Set.Nonempty.neg hAne) with ⟨b₁, hbal, hmax⟩
  have hinf : sInf (-A) = -sSup A := by
    apply le_antisymm
    · exact csInf_le hA.neg.bddBelow (by simpa using hA.sSup_mem hAne)
    · refine le_csInf (Set.Nonempty.neg hAne) ?_
      intro x hx
      have h1 : -x ≤ sSup A := le_csSup hA.bddAbove hx
      linarith
  rw [hinf] at hbal hmax
  refine ⟨-b₁, ?_, fun a ha => ?_⟩
  · have h := hbal.neg
    rwa [neg_neg, neg_neg] at h
  · have h := hmax (-a) ha.neg
    linarith

/-- Theorem 3.12 (`offdiagonal_main2`): if `A, B` are nonempty finite unions of closed intervals
with `maxDisc A = maxDisc B`, then `|A + B| ≥ 2|A| + 2|B| - d(A) - d(B)`. -/
theorem offdiagonal_main2 {A B : Set ℝ} (hA : IsFinIntervals A) (hB : IsFinIntervals B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hd : maxDisc A = maxDisc B) :
    2 * volume.real A + 2 * volume.real B - maxDisc A - maxDisc B ≤ volume.real (A + B) := by
  have hmain : ∀ n : ℕ, ∀ L₁ L₂ : List (ℝ × ℝ),
      IsIntervalList L₁ → IsIntervalList L₂ → L₁ ≠ [] → L₂ ≠ [] →
      L₁.length + L₂.length ≤ n →
      maxDisc (unionIntervals L₁) = maxDisc (unionIntervals L₂) →
      2 * volume.real (unionIntervals L₁) + 2 * volume.real (unionIntervals L₂) -
        maxDisc (unionIntervals L₁) - maxDisc (unionIntervals L₂) ≤
        volume.real (unionIntervals L₁ + unionIntervals L₂) := by
    intro n
    induction n with
    | zero =>
      intro L₁ _ _ _ h1ne _ hlen _
      have h0 : L₁.length = 0 := by omega
      exact absurd (List.eq_nil_of_length_eq_zero h0) h1ne
    | succ m ih =>
      intro L₁ L₂ hL₁ hL₂ h1ne h2ne hlen hd_eq
      set A₀ := unionIntervals L₁
      set B₀ := unionIntervals L₂
      have hA₀ : IsFinIntervals A₀ := ⟨L₁, hL₁, rfl⟩
      have hB₀ : IsFinIntervals B₀ := ⟨L₂, hL₂, rfl⟩
      have hA₀ne : A₀.Nonempty := by
        rcases List.exists_cons_of_ne_nil h1ne with ⟨p, _, hp⟩
        refine ⟨p.1, ?_⟩
        simp only [A₀, hp, unionIntervals_cons, mem_union, mem_Icc]
        exact Or.inl ⟨le_refl _, (hp ▸ hL₁).head_le⟩
      have hB₀ne : B₀.Nonempty := by
        rcases List.exists_cons_of_ne_nil h2ne with ⟨p, _, hp⟩
        refine ⟨p.1, ?_⟩
        simp only [B₀, hp, unionIntervals_cons, mem_union, mem_Icc]
        exact Or.inl ⟨le_refl _, (hp ▸ hL₂).head_le⟩
      rcases exists_max_balanced_left hA₀.isCompact hA₀ne with ⟨b₁, hI₁, hb₁_max⟩
      rcases exists_max_balanced_right hA₀.isCompact hA₀ne with ⟨aₖ, hIₖ, haₖ_max⟩
      rcases exists_max_balanced_left hB₀.isCompact hB₀ne with ⟨d₁, hJ₁, hd₁_max⟩
      rcases exists_max_balanced_right hB₀.isCompact hB₀ne with ⟨cₗ, hJₗ, hcₗ_max⟩
      -- Case 1: all four boundary maximal balanced intervals attain `maxDisc`.
      by_cases hcase1 :
          disc A₀ (sInf A₀) b₁ = maxDisc A₀ ∧ disc A₀ aₖ (sSup A₀) =
            maxDisc A₀ ∧
          disc B₀ (sInf B₀) d₁ = maxDisc B₀ ∧ disc B₀ cₗ (sSup B₀) = maxDisc B₀
      · have hkb1 := key_bound_left hA₀ hB₀ hB₀ne hI₁.1 (by linarith [hcase1.1, hd_eq])
        have hkb2 := key_bound_right hB₀ hA₀ hA₀ne hJₗ.2 (by linarith [hcase1.2.2.2, hd_eq])
        set S₁ := (B₀ + (A₀ ∩ Icc (sInf A₀) b₁)) ∩
          Icc (sInf A₀ + sInf B₀) (sInf A₀ + sSup B₀ + discR B₀)
        set S₂ := (A₀ + (B₀ ∩ Icc cₗ (sSup B₀))) ∩
          Icc (sSup B₀ + sInf A₀ - discL A₀) (sSup B₀ + sSup A₀)
        have hS₁_sub : S₁ ⊆ A₀ + B₀ := by
          intro x hx
          rw [add_comm]
          exact add_subset_add_left inter_subset_left hx.1
        have hS₂_sub : S₂ ⊆ A₀ + B₀ := by
          intro x hx
          exact add_subset_add_left inter_subset_left hx.1
        have hinter_sub : S₁ ∩ S₂ ⊆
            Icc (sSup B₀ + sInf A₀ - discL A₀) (sInf A₀ + sSup B₀ + discR B₀) :=
          fun x hx => ⟨hx.2.2.1, hx.1.2.2⟩
        have hS₁_meas : MeasurableSet S₁ :=
          ((hB₀.isCompact.add (hA₀.inter_Icc _ _).isCompact).isClosed.measurableSet).inter
            measurableSet_Icc
        have hS₂_meas : MeasurableSet S₂ :=
          ((hA₀.isCompact.add (hB₀.inter_Icc _ _).isCompact).isClosed.measurableSet).inter
            measurableSet_Icc
        have hfinS₁ : volume S₁ ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
        have hfinS₂ : volume S₂ ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
        have hfinAB : volume (A₀ + B₀) ≠ ⊤ :=
          (hA₀.isCompact.add hB₀.isCompact).measure_lt_top.ne
        have hinc_exc : volume.real (S₁ ∪ S₂) + volume.real (S₁ ∩ S₂) =
            volume.real S₁ + volume.real S₂ :=
          measureReal_union_add_inter hS₂_meas hfinS₁ hfinS₂
        have hvol_union : volume.real (S₁ ∪ S₂) ≤ volume.real (A₀ + B₀) :=
          measureReal_mono (union_subset hS₁_sub hS₂_sub) hfinAB
        have hdiscL_nonneg : 0 ≤ discL A₀ := mPlus_nonneg hA₀.measure_ne_top _
        have hdiscR_nonneg : 0 ≤ discR B₀ := mMinus_nonneg hB₀.measure_ne_top _
        have hvol_inter : volume.real (S₁ ∩ S₂) ≤ discL A₀ + discR B₀ := by
          have h1 := measureReal_mono (μ := volume) hinter_sub isCompact_Icc.measure_lt_top.ne
          rw [Real.volume_real_Icc_of_le (by linarith)] at h1
          linarith
        have hdiscL_le : discL A₀ ≤ maxDisc A₀ := mPlus_le_maxDisc hA₀.measure_ne_top _
        have hdiscR_le : discR B₀ ≤ maxDisc B₀ := mMinus_le_maxDisc hB₀.measure_ne_top _
        linarith
      · -- Case 2: one of the four boundary maximal balanced intervals has disc < maxDisc.
        -- Helper for the WLOG orientation: `disc B' (sInf B') d₁' ≤ disc A' (sInf A') b₁'`
        -- and `disc B' (sInf B') d₁' < maxDisc B'`.
        have hstep_wlog : ∀ (M₁ M₂ : List (ℝ × ℝ)),
            IsIntervalList M₁ → IsIntervalList M₂ → M₁ ≠ [] → M₂ ≠ [] →
            M₁.length + M₂.length ≤ m + 1 →
            maxDisc (unionIntervals M₁) = maxDisc (unionIntervals M₂) →
            ∀ b₁' d₁', IsBalanced (unionIntervals M₁) (sInf (unionIntervals M₁)) b₁' →
              IsBalanced (unionIntervals M₂) (sInf (unionIntervals M₂)) d₁' →
              (∀ d, IsBalanced (unionIntervals M₂) (sInf (unionIntervals M₂)) d → d ≤
                d₁') →
              disc (unionIntervals M₂) (sInf (unionIntervals M₂)) d₁' ≤
                disc (unionIntervals M₁) (sInf (unionIntervals M₁)) b₁' →
              disc (unionIntervals M₂) (sInf (unionIntervals M₂)) d₁' <
                maxDisc (unionIntervals M₂) →
              2 * volume.real (unionIntervals M₁) + 2 * volume.real (unionIntervals M₂) -
                maxDisc (unionIntervals M₁) - maxDisc (unionIntervals M₂) ≤
                volume.real (unionIntervals M₁ + unionIntervals M₂) := by
          intro M₁ M₂ hM₁ hM₂ hM1ne hM2ne hMlen hMdeq b₁' d₁' hI₁' hJ₁' hd₁'_max
            hle_d hlt_d
          set A' := unionIntervals M₁
          set B' := unionIntervals M₂
          have hA' : IsFinIntervals A' := ⟨M₁, hM₁, rfl⟩
          have hB' : IsFinIntervals B' := ⟨M₂, hM₂, rfl⟩
          rcases exists_max_left_balanced_split hM₂ hM2ne with
            ⟨dstar, N₁, N₂, hdstar_lb, hN₁, hN₂, hN₁ne, hM₂_app, hu₁, hu₂, hgap⟩
          set B₁' := unionIntervals N₁
          set B₂' := unionIntervals N₂
          have hB₁'fin : IsFinIntervals B₁' := ⟨N₁, hN₁, rfl⟩
          have hB₂'fin : IsFinIntervals B₂' := ⟨N₂, hN₂, rfl⟩
          have hB₁'_eq : B₁' = B' ∩ Icc (sInf B') dstar := hu₁
          -- Fact A: `maxDisc B₁' ≤ disc B' (sInf B') d₁'`.
          have hmaxB₁'_le : maxDisc B₁' ≤ disc B' (sInf B') d₁' := by
            have hB₁'ne : B₁'.Nonempty := by
              rcases List.exists_cons_of_ne_nil hN₁ne with ⟨p, _, hp⟩
              refine ⟨p.1, ?_⟩
              simp only [B₁', hp, unionIntervals_cons, mem_union, mem_Icc]
              exact Or.inl ⟨le_refl _, (hp ▸ hN₁).head_le⟩
            have hB₁'_sub : B₁' ⊆ Icc (sInf B') dstar := by
              rw [hB₁'_eq]; exact inter_subset_right
            rcases exists_maxDisc_of_compact hB₁'fin.isCompact hB₁'ne hB₁'_sub with
              ⟨u, v, _, _, huv, huvI, hdisc_uv⟩
            have hdisc_eq_B' : disc B₁' u v = disc B' u v := by
              simp only [disc, hB₁'_eq, inter_assoc, inter_eq_right.mpr huvI]
            have hle_cv : disc B' u v ≤ disc B' (sInf B') v := by
              have h1 := disc_add_disc hB'.measurableSet (huvI (left_mem_Icc.mpr huv)).1 huv
              have h2 := hdstar_lb.2.2 u (huvI (left_mem_Icc.mpr huv)).1
                (huvI (left_mem_Icc.mpr huv)).2
              linarith
            have hc_le_v : sInf B' ≤ v := (huvI (right_mem_Icc.mpr huv)).1
            have hcont : ContinuousOn (fun t => disc B' (sInf B') t) (Icc (sInf B') v) :=
              ((continuous_disc B').comp (continuous_const.prodMk continuous_id)).continuousOn
            rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc_le_v) hcont with
              ⟨w, hwI, hwmax⟩
            have hbal_w : IsBalanced B' (sInf B') w := by
              have hc_mem : sInf B' ∈ B' := hdstar_lb.left_mem hB'.isClosed
              refine ⟨⟨hwI.1, fun _ => hc_mem, fun x hx1 hx2 =>
                  hdstar_lb.2.2 x hx1 (le_trans hx2 (le_trans hwI.2 (huvI (right_mem_Icc.mpr
                    huv)).2))⟩,
                ⟨hwI.1, fun _ => hc_mem, fun x hx1 hx2 => ?_⟩⟩
              have hadd := disc_add_disc hB'.measurableSet hx1 hx2
              have hxw : disc B' (sInf B') x ≤ disc B' (sInf B') w :=
                hwmax ⟨hx1, le_trans hx2 hwI.2⟩
              linarith
            have hw_le : w ≤ d₁' := hd₁'_max w hbal_w
            have hwd₁ : 0 ≤ disc B' w d₁' := hJ₁'.2.2.2 w hwI.1 hw_le
            have hadd_wd₁ := disc_add_disc hB'.measurableSet hwI.1 hw_le
            have hvw : disc B' (sInf B') v ≤ disc B' (sInf B') w :=
              hwmax (right_mem_Icc.mpr hc_le_v)
            linarith
          -- Fact B: `N₂ ≠ []` and `maxDisc B₂' = maxDisc B'`.
          have hB'ne : B'.Nonempty := ⟨sInf B', hdstar_lb.left_mem hB'.isClosed⟩
          have hB'_sub : B' ⊆ Icc (sInf B') (sSup B') :=
            fun x hx => ⟨csInf_le hB'.isCompact.bddBelow hx, le_csSup hB'.isCompact.bddAbove hx⟩
          rcases exists_maxDisc_of_compact hB'.isCompact hB'ne hB'_sub with
            ⟨r, s, hrB', hsB', hrs, hrsI, hdisc_rs⟩
          have hdstar_lt_r : dstar < r := by
            by_contra hr_le
            push Not at hr_le
            by_cases hs_le : s ≤ dstar
            · have hrs_sub : Icc r s ⊆ Icc (sInf B') dstar :=
                Icc_subset_Icc (hrsI (left_mem_Icc.mpr hrs)).1 hs_le
              have h1 : disc B₁' r s = disc B' r s := by
                simp only [disc, hB₁'_eq, inter_assoc, inter_eq_right.mpr hrs_sub]
              have h2 : disc B₁' r s ≤ maxDisc B₁' :=
                disc_le_maxDisc hB₁'fin.measure_ne_top hrs
              linarith
            · push Not at hs_le
              have hbal_rs : IsBalanced B' r s :=
                isBalanced_of_disc_eq_maxDisc hB'.isClosed hB'.measure_ne_top hrs
                  (fun _ => hrB') hdisc_rs
              have hunion := union_left_balanced hB'.measurableSet hdstar_lb hbal_rs.1
                ⟨r, ⟨(hrsI (left_mem_Icc.mpr hrs)).1, hr_le⟩, left_mem_Icc.mpr hrs⟩
              rw [min_eq_left (hrsI (left_mem_Icc.mpr hrs)).1, max_eq_right hs_le.le] at hunion
              -- Since `s > dstar` and `s ∈ B'`, `s ∈ B₂'`, so `s` is in some `q ∈ N₂`,
              -- contradicting `q.1 > sInf B' + 2 |B₁'|`? Even simpler: `dstar < s` contradicts
              -- that `B' ∩ (dstar, q.1) = ∅`? Wait: `s ∈ B'` and `s > dstar` means `s ∈
              -- B₂'`,
              -- so `q ∈ N₂` with `q.1 ≤ s ≤ q.2`, and `d_B'([sInf B', q.1]) ≥ 0` implies
              -- `q.1 ≤ sInf B' + 2 |B₁'|`, contradicting `hgap q hq`!
              have hs_B₂' : s ∈ B₂' := by
                rw [hu₂]; exact ⟨hsB', fun h => by linarith [h.2]⟩
              simp only [B₂', unionIntervals, mem_iUnion, mem_Icc] at hs_B₂'
              rcases hs_B₂' with ⟨q, hq, hq1, _⟩
              have hq1_le : q.1 ≤ s := hq1
              cases hN₂_eq : N₂ with
              | nil => rw [hN₂_eq] at hq; simp at hq
              | cons q₀ tail =>
                have hq₀_le_q : q₀.1 ≤ q.1 := by
                  rw [hN₂_eq] at hq
                  rcases List.mem_cons.mp hq with rfl | hqt
                  · exact le_refl _
                  · exact le_trans (hN₂_eq ▸ hN₂).head_le ((hN₂_eq ▸
                    hN₂).lt_of_cons_mem hqt).le
                have hq₀_ge : sInf B' ≤ q₀.1 := by
                  refine csInf_le hB'.isCompact.bddBelow ?_
                  rw [show B' =
                    unionIntervals (N₁ ++ N₂) from congrArg unionIntervals hM₂_app,
                    unionIntervals_append]
                  right
                  simp only [hN₂_eq, unionIntervals_cons, mem_union, mem_Icc]
                  exact Or.inl ⟨le_refl _, (hN₂_eq ▸ hN₂).head_le⟩
                have h0' := hunion.2.2 q₀.1 hq₀_ge (le_trans hq₀_le_q hq1_le)
                have hinter_sub : B' ∩ Icc (sInf B') q₀.1 ⊆ B₁' ∪ {q₀.1} := by
                  intro t ⟨htB', _, htq₀⟩
                  rw [show B' =
                    unionIntervals (N₁ ++ N₂) from congrArg unionIntervals hM₂_app,
                    unionIntervals_append] at htB'
                  rcases htB' with ht1 | ht2
                  · exact Or.inl ht1
                  · right
                    simp only [hN₂_eq, unionIntervals_cons, mem_union, mem_Icc] at ht2
                    rcases ht2 with ⟨h1, _⟩ | htrest
                    · exact le_antisymm htq₀ h1
                    · simp only [unionIntervals, mem_iUnion, mem_Icc] at htrest
                      rcases htrest with ⟨q', hq', hq'1, _⟩
                      have hlt' := (hN₂_eq ▸ hN₂).lt_of_cons_mem hq'
                      linarith [(hN₂_eq ▸ hN₂).head_le]
                have hvol_le : volume.real (B' ∩ Icc (sInf B') q₀.1) ≤ volume.real B₁' := by
                  have h1 := measureReal_mono hinter_sub
                    (measure_union_ne_top hB₁'fin.measure_ne_top (by simp))
                  have h2 := measureReal_union_le (μ := volume) B₁' {q₀.1}
                  have h3 : volume.real ({q₀.1} : Set ℝ) = 0 := by simp [Measure.real]
                  linarith
                simp only [disc] at h0'
                have hgap₀ := hgap q₀ (by rw [hN₂_eq]; simp)
                rw [← hB₁'_eq] at hgap₀
                linarith
          have hr_B₂' : r ∈ B₂' := by
            rw [hu₂]; exact ⟨hrB', fun h => by linarith [h.2]⟩
          have hN₂ne : N₂ ≠ [] := by
            intro hemp
            dsimp only [B₂'] at hr_B₂'
            rw [hemp, unionIntervals_nil] at hr_B₂'
            exact hr_B₂'
          have hmaxB₂'_eq : maxDisc B₂' = maxDisc B' := by
            apply le_antisymm
            · refine maxDisc_mono hB'.measure_ne_top ?_
              rw [hu₂]; exact sdiff_subset
            · have hinter_eq : B₂' ∩ Icc r s = B' ∩ Icc r s := by
                ext t
                rw [hu₂]
                constructor
                · rintro ⟨⟨htB', _⟩, htI⟩; exact ⟨htB', htI⟩
                · rintro ⟨htB', htI⟩; exact ⟨⟨htB', fun h => by linarith [htI.1, h.2]⟩,
                  htI⟩
              have h1 : disc B₂' r s = disc B' r s := by simp only [disc, hinter_eq]
              rw [← hdisc_rs, ← h1]
              exact disc_le_maxDisc hB₂'fin.measure_ne_top hrs
          -- Apply `main_step_sums_left` to `A', B₁'` and IH to `A', B₂'`.
          have hB₁'_lb : IsLeftBalanced B₁' (sInf B') dstar := by
            refine ⟨hdstar_lb.1,
              fun heq => by rw [hB₁'_eq]; exact ⟨hdstar_lb.left_mem hB'.isClosed,
              left_mem_Icc.mpr hdstar_lb.1⟩, fun x hx1 hx2 => ?_⟩
            have h1 : disc B₁' (sInf B') x = disc B' (sInf B') x := by
              simp only [disc, hB₁'_eq, inter_assoc,
                inter_eq_right.mpr (Icc_subset_Icc_right hx2)]
            rw [h1]
            exact hdstar_lb.2.2 x hx1 hx2
          have hms :=
            main_step_sums_left hA' hB₁'fin hI₁'.1 hB₁'_lb (le_trans hmaxB₁'_le hle_d)
          have hB₁'_inter : B₁' ∩ Icc (sInf B') dstar = B₁' := by
            rw [hB₁'_eq, inter_assoc, inter_self]
          rw [hB₁'_inter] at hms
          have hK_sub : Icc (sInf A' + sInf B') (sInf A' + sInf B' + 2 * volume.real B₁') ⊆
              A' + B' := by
            refine hms.trans (add_subset_add inter_subset_left ?_)
            rw [hB₁'_eq]; exact inter_subset_left
          have hMlen' : M₁.length + N₂.length ≤ m := by
            have h1 : M₂.length = N₁.length + N₂.length := by
              rw [hM₂_app, List.length_append]
            have h2 : 1 ≤ N₁.length := List.length_pos_of_ne_nil hN₁ne
            omega
          have hih' := ih M₁ N₂ hM₁ hN₂ hM1ne hN₂ne hMlen' (hMdeq.trans hmaxB₂'_eq.symm)
          have hdisj : Disjoint (Icc (sInf A' + sInf B') (sInf A' + sInf B' +
            2 * volume.real B₁'))
              (A' + B₂') := by
            rw [Set.disjoint_left]
            rintro x hx1 ⟨u, huA', v, hvB₂', rfl⟩
            simp only [B₂', unionIntervals, mem_iUnion, mem_Icc] at hvB₂'
            rcases hvB₂' with ⟨q, hq, hq1, _⟩
            have hu_ge : sInf A' ≤ u := csInf_le hA'.isCompact.bddBelow huA'
            have hgap_q := hgap q hq
            rw [← hB₁'_eq] at hgap_q
            linarith [hx1.2]
          have hsub_AB : Icc (sInf A' + sInf B') (sInf A' + sInf B' + 2 * volume.real B₁') ∪
              (A' + B₂') ⊆ A' + B' := by
            refine union_subset hK_sub (add_subset_add_left ?_)
            rw [hu₂]; exact sdiff_subset
          have hAB₂_comp : IsCompact (A' + B₂') := hA'.isCompact.add hB₂'fin.isCompact
          have hAB'_comp : IsCompact (A' + B') := hA'.isCompact.add hB'.isCompact
          have hvol_u : volume.real (Icc (sInf A' + sInf B')
              (sInf A' + sInf B' + 2 * volume.real B₁')) + volume.real (A' + B₂') ≤
              volume.real (A' + B') := by
            rw [← measureReal_union hdisj hAB₂_comp.isClosed.measurableSet
              isCompact_Icc.measure_lt_top.ne hAB₂_comp.measure_lt_top.ne]
            exact measureReal_mono hsub_AB hAB'_comp.measure_lt_top.ne
          rw [Real.volume_real_Icc_of_le (by linarith [measureReal_nonneg (μ := volume) (s :=
            B₁')])]
            at hvol_u
          have hvolB' : volume.real B' = volume.real B₁' + volume.real B₂' := by
            have hB'_u : B' = B₁' ∪ B₂' := by
              rw [show B' = unionIntervals (N₁ ++ N₂) from congrArg unionIntervals hM₂_app,
                unionIntervals_append]
            have hdisjB : Disjoint B₁' B₂' := by
              rw [hu₁, hu₂]
              exact disjoint_sdiff_self_right.mono_left inter_subset_right
            rw [hB'_u, measureReal_union hdisjB hB₂'fin.measurableSet
              hB₁'fin.measure_ne_top hB₂'fin.measure_ne_top]
          linarith
        -- Now dispatch to one of the 4 symmetric orientations!
        have hle1 : disc A₀ (sInf A₀) b₁ ≤ maxDisc A₀ :=
          disc_le_maxDisc hA₀.measure_ne_top hI₁.1.1
        have hle2 : disc A₀ aₖ (sSup A₀) ≤ maxDisc A₀ :=
          disc_le_maxDisc hA₀.measure_ne_top hIₖ.1.1
        have hle3 : disc B₀ (sInf B₀) d₁ ≤ maxDisc B₀ :=
          disc_le_maxDisc hB₀.measure_ne_top hJ₁.1.1
        have hle4 : disc B₀ cₗ (sSup B₀) ≤ maxDisc B₀ :=
          disc_le_maxDisc hB₀.measure_ne_top hJₗ.1.1
        -- Either one of the left ones is < maxDisc, or one of the right ones is < maxDisc.
        by_cases hleft : disc A₀ (sInf A₀) b₁ < maxDisc A₀ ∨
          disc B₀ (sInf B₀) d₁ < maxDisc B₀
        · rcases le_total (disc B₀ (sInf B₀) d₁) (disc A₀ (sInf A₀) b₁) with h | h
          · have hlt : disc B₀ (sInf B₀) d₁ < maxDisc B₀ := by
              rcases hleft with h1 | h2 <;> linarith
            exact hstep_wlog L₁ L₂ hL₁ hL₂ h1ne h2ne hlen hd_eq b₁ d₁ hI₁ hJ₁
              hd₁_max h hlt
          · have hlt : disc A₀ (sInf A₀) b₁ < maxDisc A₀ := by
              rcases hleft with h1 | h2 <;> linarith
            have hres :=
              hstep_wlog L₂ L₁ hL₂ hL₁ h2ne h1ne (by omega) hd_eq.symm d₁ b₁ hJ₁ hI₁
              hb₁_max h hlt
            rw [add_comm B₀ A₀] at hres
            linarith
        · push Not at hleft
          have hright : disc A₀ aₖ (sSup A₀) < maxDisc A₀ ∨
            disc B₀ cₗ (sSup B₀) < maxDisc B₀ := by
            by_contra hnot
            push Not at hnot
            exact hcase1 ⟨le_antisymm hle1 hleft.1, le_antisymm hle2 hnot.1,
              le_antisymm hle3 hleft.2, le_antisymm hle4 hnot.2⟩
          -- Negate both sets!
          let L₁' := L₁.reverse.map (fun p => (-p.2, -p.1))
          let L₂' := L₂.reverse.map (fun p => (-p.2, -p.1))
          have hneg_il : ∀ (M : List (ℝ × ℝ)), IsIntervalList M →
              IsIntervalList (M.reverse.map (fun p => (-p.2, -p.1))) := by
            intro M hM
            apply isIntervalList_of_pairwise
            · intro q hq
              rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
              exact neg_le_neg (hM.le_of_mem (List.mem_reverse.mp hp))
            · rw [List.pairwise_map]
              exact (List.pairwise_reverse.mpr hM.pairwise_lt).imp (fun {p q} hpq => neg_lt_neg hpq)
          have hneg_u : ∀ (M : List (ℝ × ℝ)),
              unionIntervals (M.reverse.map (fun p => (-p.2, -p.1))) = -unionIntervals M := by
            intro M; ext x
            simp only [unionIntervals, mem_iUnion, mem_Icc, Set.mem_neg, List.mem_map,
              List.mem_reverse]
            constructor
            · rintro ⟨q, ⟨p, hp, rfl⟩, h1, h2⟩; exact ⟨p, hp, by linarith, by linarith⟩
            · rintro ⟨p, hp, h1, h2⟩; exact ⟨(-p.2, -p.1), ⟨p, hp, rfl⟩, by linarith,
              by linarith⟩
          have hL₁' : IsIntervalList L₁' := hneg_il L₁ hL₁
          have hL₂' : IsIntervalList L₂' := hneg_il L₂ hL₂
          have hu₁' : unionIntervals L₁' = -A₀ := hneg_u L₁
          have hu₂' : unionIntervals L₂' = -B₀ := hneg_u L₂
          have h1'ne : L₁' ≠ [] := by simp [L₁', h1ne]
          have h2'ne : L₂' ≠ [] := by simp [L₂', h2ne]
          have hlen' : L₁'.length + L₂'.length ≤ m + 1 := by simp [L₁', L₂']; omega
          have hinfA' : sInf (-A₀) = -sSup A₀ := by
            apply le_antisymm
            · refine csInf_le hA₀.isCompact.neg.bddBelow ?_
              simpa using hA₀.isCompact.sSup_mem hA₀ne
            · refine le_csInf (Set.Nonempty.neg hA₀ne) (fun x hx => ?_)
              have h1 : -x ≤ sSup A₀ := le_csSup hA₀.isCompact.bddAbove hx; linarith
          have hinfB' : sInf (-B₀) = -sSup B₀ := by
            apply le_antisymm
            · refine csInf_le hB₀.isCompact.neg.bddBelow ?_
              simpa using hB₀.isCompact.sSup_mem hB₀ne
            · refine le_csInf (Set.Nonempty.neg hB₀ne) (fun x hx => ?_)
              have h1 : -x ≤ sSup B₀ := le_csSup hB₀.isCompact.bddAbove hx; linarith
          have hIₖ' : IsBalanced (-A₀) (sInf (-A₀)) (-aₖ) := by rw [hinfA']; exact hIₖ.neg
          have hJₗ' : IsBalanced (-B₀) (sInf (-B₀)) (-cₗ) := by rw [hinfB']; exact hJₗ.neg
          have haₖ'_max : ∀ d, IsBalanced (-A₀) (sInf (-A₀)) d → d ≤ -aₖ := by
            intro d hd
            rw [hinfA'] at hd
            have h := hd.neg
            rw [neg_neg, neg_neg] at h
            linarith [haₖ_max (-d) h]
          have hcₗ'_max : ∀ d, IsBalanced (-B₀) (sInf (-B₀)) d → d ≤ -cₗ := by
            intro d hd
            rw [hinfB'] at hd
            have h := hd.neg
            rw [neg_neg, neg_neg] at h
            linarith [hcₗ_max (-d) h]
          have hd_neg_A : disc (-A₀) (sInf (-A₀)) (-aₖ) = disc A₀ aₖ (sSup A₀) := by
            rw [hinfA', disc_neg]
          have hd_neg_B : disc (-B₀) (sInf (-B₀)) (-cₗ) = disc B₀ cₗ (sSup B₀) := by
            rw [hinfB', disc_neg]
          have hvol_neg : ∀ S : Set ℝ, volume.real (-S) = volume.real S := fun S => by
            have hpre : -S = Neg.neg ⁻¹' S := rfl
            rw [Measure.real, Measure.real, hpre, Measure.measure_preimage_neg]
          have hneg_add : (-A₀) + (-B₀) = -(A₀ + B₀) := by
            ext x; simp only [Set.mem_add, Set.mem_neg]
            constructor
            · rintro ⟨u, hu, v, hv, huv⟩; exact ⟨-u, hu, -v, hv, by linarith⟩
            · rintro ⟨u, hu, v, hv, huv⟩; exact ⟨-u, by simpa using hu, -v,
              by simpa using hv,
              by linarith⟩
          rcases le_total (disc B₀ cₗ (sSup B₀)) (disc A₀ aₖ (sSup A₀)) with h | h
          · have hlt : disc B₀ cₗ (sSup B₀) < maxDisc B₀ := by
              rcases hright with h1 | h2 <;> linarith
            have hres := hstep_wlog L₁' L₂' hL₁' hL₂' h1'ne h2'ne hlen'
              (by rw [hu₁', hu₂', maxDisc_neg, maxDisc_neg, hd_eq]) (-aₖ) (-cₗ)
              (hu₁'.symm ▸ hIₖ') (hu₂'.symm ▸ hJₗ') (hu₂'.symm ▸ hcₗ'_max)
              (by rw [hu₁', hu₂', hd_neg_A, hd_neg_B]; exact h)
              (by rw [hu₂', hd_neg_B, maxDisc_neg]; exact hlt)
            rw [hu₁', hu₂', hneg_add, hvol_neg, hvol_neg, hvol_neg, maxDisc_neg,
              maxDisc_neg] at hres
            exact hres
          · have hlt : disc A₀ aₖ (sSup A₀) < maxDisc A₀ := by
              rcases hright with h1 | h2 <;> linarith
            have hres := hstep_wlog L₂' L₁' hL₂' hL₁' h2'ne h1'ne (by omega)
              (by rw [hu₁', hu₂', maxDisc_neg, maxDisc_neg, hd_eq]) (-cₗ) (-aₖ)
              (hu₂'.symm ▸ hJₗ') (hu₁'.symm ▸ hIₖ') (hu₁'.symm ▸ haₖ'_max)
              (by rw [hu₁', hu₂', hd_neg_A, hd_neg_B]; exact h)
              (by rw [hu₁', hd_neg_A, maxDisc_neg]; exact hlt)
            rw [hu₁', hu₂', add_comm (-B₀) (-A₀), hneg_add, hvol_neg, hvol_neg, hvol_neg,
              maxDisc_neg, maxDisc_neg] at hres
            linarith
  rcases hA with ⟨L₁, hL₁, rfl⟩
  rcases hB with ⟨L₂, hL₂, rfl⟩
  have h1ne : L₁ ≠ [] := fun h => by rw [h, unionIntervals_nil] at hAne; exact hAne.ne_empty rfl
  have h2ne : L₂ ≠ [] := fun h => by rw [h, unionIntervals_nil] at hBne; exact hBne.ne_empty rfl
  exact hmain (L₁.length + L₂.length) L₁ L₂ hL₁ hL₂ h1ne h2ne (le_refl _) hd

/-- Self-difference lower bound: for `A ⊆ Icc c (c + L)` with `IsFinIntervals A`,
`|(A - A) ∩ [0, L]| ≥ 2|A| - d(A)`. -/
theorem diff_self_lower_bound {A : Set ℝ} (hA : IsFinIntervals A) {c L : ℝ} (_hL : 0 ≤ L)
    (hsub : A ⊆ Icc c (c + L)) :
    2 * volume.real A - maxDisc A ≤ volume.real ((A - A) ∩ Icc 0 L) := by
  by_cases hAne : A.Nonempty
  · have hmain := offdiagonal_main2 hA hA.neg hAne (Set.Nonempty.neg hAne) (maxDisc_neg A).symm
    have hvol_neg : volume.real (-A) = volume.real A := by
      have hpre : -A = Neg.neg ⁻¹' A := rfl
      rw [Measure.real, Measure.real, hpre, Measure.measure_preimage_neg]
    rw [hvol_neg, maxDisc_neg, ← sub_eq_add_neg] at hmain
    have hAA_sub : A - A ⊆ Icc (-L) L := by
      rintro z ⟨x, hx, y, hy, rfl⟩
      exact ⟨by linarith [(hsub hx).1, (hsub hy).2], by linarith [(hsub hx).2, (hsub hy).1]⟩
    have hAA_split : A - A = ((A - A) ∩ Icc (-L) 0) ∪ ((A - A) ∩ Icc 0 L) := by
      ext z
      simp only [mem_union, mem_inter_iff, mem_Icc]
      constructor
      · intro hz
        have h1 := hAA_sub hz
        rcases le_total z 0 with hle | hge
        · exact Or.inl ⟨hz, h1.1, hle⟩
        · exact Or.inr ⟨hz, hge, h1.2⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hsymm : (A - A) ∩ Icc (-L) 0 = Neg.neg ⁻¹' ((A - A) ∩ Icc 0 L) := by
      ext z
      simp only [mem_inter_iff, mem_Icc, mem_preimage, Set.mem_sub]
      constructor
      · rintro ⟨⟨x, hx, y, hy, rfl⟩, h1, h2⟩
        exact ⟨⟨y, hy, x, hx, by ring⟩, by linarith, by linarith⟩
      · rintro ⟨⟨x, hx, y, hy, hxy⟩, h1, h2⟩
        exact ⟨⟨y, hy, x, hx, by linarith⟩, by linarith, by linarith⟩
    have hvol_neg_half : volume.real ((A - A) ∩ Icc (-L) 0) =
        volume.real ((A - A) ∩ Icc 0 L) := by
      rw [hsymm, Measure.real, Measure.real, Measure.measure_preimage_neg]
    have hle_sum : volume.real (A - A) ≤
        volume.real ((A - A) ∩ Icc (-L) 0) + volume.real ((A - A) ∩ Icc 0 L) := by
      conv_lhs => rw [hAA_split]
      exact measureReal_union_le _ _
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have h0 : 0 ≤ maxDisc (∅ : Set ℝ) := maxDisc_nonneg (by simp)
    have h1 : 0 ≤ volume.real (((∅ : Set ℝ) - ∅) ∩ Icc 0 L) := measureReal_nonneg
    simp only [measureReal_empty]
    linarith

/-! ### Section 4.1: Preparatory lemmas for `key_lemma` -/

/-- Lemma 1.3 (`discrepancy observation`): if `A` is disjoint from `A - δ` (`δ > 0`), then
`maxDisc A ≤ δ`. -/
theorem maxDisc_le_of_disjoint_sub_const {A : Set ℝ} (hA : MeasurableSet A) (_hfin : volume A ≠
  ⊤)
    {δ : ℝ} (hδ : 0 < δ) (hdisj : Disjoint A ((· - δ) '' A)) :
    maxDisc A ≤ δ := by
  refine csSup_le ⟨0, 0, 0, le_refl 0, (disc_self A 0).symm⟩ ?_
  rintro r ⟨a, b, hab, rfl⟩
  set A' := A ∩ Icc a b
  set B' := (· - δ) '' A'
  have hdisj' : Disjoint A' B' :=
    hdisj.mono inter_subset_left (image_mono inter_subset_left)
  have hsub : A' ∪ B' ⊆ Icc (a - δ) b := by
    refine union_subset (inter_subset_right.trans (Icc_subset_Icc_left (by linarith))) ?_
    rintro _ ⟨x, ⟨_, hx1, hx2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  have hvolB' : volume.real B' = volume.real A' := by
    have heq : B' = (· + (-δ)) '' A' := by ext x; simp [B', sub_eq_add_neg]
    rw [heq, Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
  have hB'meas : MeasurableSet B' := by
    have heq : B' = (· + (-δ)) '' A' := by ext x; simp [B', sub_eq_add_neg]
    rw [heq]
    exact (measurableEmbedding_addRight (-δ)).measurableSet_image.mpr (hA.inter measurableSet_Icc)
  have hfinA' : volume A' ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have hfinB' : volume B' ≠ ⊤ := by
    have heq : B' = (· + (-δ)) '' A' := by ext x; simp [B', sub_eq_add_neg]
    rw [heq, image_add_right, measure_preimage_add_right]
    exact hfinA'
  have hle : volume.real A' + volume.real B' ≤ volume.real (Icc (a - δ) b) := by
    rw [← measureReal_union hdisj' hB'meas hfinA' hfinB']
    exact measureReal_mono hsub isCompact_Icc.measure_lt_top.ne
  rw [hvolB', Real.volume_real_Icc_of_le (by linarith)] at hle
  simp only [disc]
  linarith

/-- If `A` is disjoint from `A - 1` and `b - a ≤ 2`, then `|A ∩ [a, b]| ≤ 1`. -/
theorem volume_real_inter_Icc_le_one_of_len_le_two {A : Set ℝ} (hA : MeasurableSet A)
    (hdisj : Disjoint A ((· - 1) '' A)) {a b : ℝ} (hlen : b - a ≤ 2) :
    volume.real (A ∩ Icc a b) ≤ 1 := by
  have hsub : A ∩ Icc a b ⊆ A ∩ Icc a (a + 2) :=
    inter_subset_inter_right A (Icc_subset_Icc_right (by linarith))
  have hfin : volume (A ∩ Icc a (a + 2)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have hle1 : volume.real (A ∩ Icc a b) ≤ volume.real (A ∩ Icc a (a + 2)) :=
    measureReal_mono hsub hfin
  have hsplit :=
    volume_real_inter_Icc_add hA (by linarith : a ≤ a + 1) (by linarith : a + 1 ≤ a + 2)
  set S₁ := A ∩ Icc a (a + 1)
  set S₂ := (· - 1) '' (A ∩ Icc (a + 1) (a + 2))
  have hdisj' : Disjoint S₁ S₂ := hdisj.mono inter_subset_left (image_mono inter_subset_left)
  have hsub' : S₁ ∪ S₂ ⊆ Icc a (a + 1) := by
    refine union_subset inter_subset_right ?_
    rintro _ ⟨x, ⟨_, hx1, hx2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  have hvol2 : volume.real S₂ = volume.real (A ∩ Icc (a + 1) (a + 2)) := by
    have heq : S₂ = (· + (-1)) '' (A ∩ Icc (a + 1) (a + 2)) := by
      ext x; simp [S₂, sub_eq_add_neg]
    rw [heq, Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
  have hS₂meas : MeasurableSet S₂ := by
    have heq : S₂ = (· + (-1)) '' (A ∩ Icc (a + 1) (a + 2)) := by
      ext x; simp [S₂, sub_eq_add_neg]
    rw [heq]
    exact (measurableEmbedding_addRight (-1)).measurableSet_image.mpr (hA.inter measurableSet_Icc)
  have hfin1 : volume S₁ ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have hfin2 : volume S₂ ≠ ⊤ := by
    have heq : S₂ = (· + (-1)) '' (A ∩ Icc (a + 1) (a + 2)) := by
      ext x; simp [S₂, sub_eq_add_neg]
    rw [heq, image_add_right, measure_preimage_add_right]
    exact (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
  have hle2 : volume.real S₁ + volume.real S₂ ≤ volume.real (Icc a (a + 1)) := by
    rw [← measureReal_union hdisj' hS₂meas hfin1 hfin2]
    exact measureReal_mono hsub' isCompact_Icc.measure_lt_top.ne
  rw [hvol2, Real.volume_real_Icc_of_le (by linarith)] at hle2
  linarith

/-- Lemma 4.1 (`s < 1`): if `A` is compact and disjoint from `A - 1`, and `[a, b]` maximizes
`disc A`, then `b - a < 1`. -/
theorem discrepancy_maximizer_len_lt_one {A : Set ℝ} (hA : IsCompact A)
    (hdisj : Disjoint A ((· - 1) '' A)) {a b : ℝ} (hab : a ≤ b)
    (hmax : disc A a b = maxDisc A) : b - a < 1 := by
  by_contra hge
  push Not at hge
  have hab_lt : a < b := by linarith
  have hbal : IsBalanced A a b :=
    isBalanced_of_disc_eq_maxDisc hA.isClosed hA.measure_lt_top.ne hab
      (fun heq => absurd heq hab_lt.ne) hmax
  rcases hbal.endpoints_mem hA.isClosed with ⟨haA, hbA⟩
  have hTcl : IsClosed ((· - 1) '' A) := by
    have heq : (· - 1) '' A = (· + (-1)) '' A := by ext x; simp [sub_eq_add_neg]
    rw [heq]
    exact (hA.image (continuous_add_const (-1))).isClosed
  have hdisc_shift : ∀ u v : ℝ, disc ((· - 1) '' A) u v = disc A (u + 1) (v + 1) := by
    intro u v
    have heq : (· - 1) '' A = (· + (-1)) '' A := by ext x; simp [sub_eq_add_neg]
    rw [heq, ← disc_add_const A (u + 1) (v + 1) (-1)]
    ring_nf
  rcases eq_or_lt_of_le hge with hlen_eq | hlen_gt
  · -- Case 1: `b - a = 1`.
    have hb_eq : b - 1 = a := by linarith
    exact Set.disjoint_left.mp hdisj haA ⟨b, hbA, hb_eq⟩
  · by_cases hlen2 : b - a < 2
    · -- Case 2: `1 < b - a < 2`.
      have hSne : (A ∩ Icc a (b - 1)).Nonempty := ⟨a, haA, left_mem_Icc.mpr (by linarith)⟩
      have hTne : (((· - 1) '' A) ∩ Icc a (b - 1)).Nonempty :=
        ⟨b - 1, ⟨b, hbA, rfl⟩, right_mem_Icc.mpr (by linarith)⟩
      have hd1 : 0 ≤ disc A a (b - 1) := hbal.1.2.2 (b - 1) (by linarith) (by linarith)
      have hd2 : 0 ≤ disc ((· - 1) '' A) a (b - 1) := by
        rw [hdisc_shift]
        have h := hbal.2.2.2 (a + 1) (by linarith) (by linarith)
        simpa using h
      rcases closed_inter_nonempty_of_disc_add_nonneg hA.isClosed hTcl (by linarith : a < b - 1)
        hSne hTne (by linarith) with ⟨x, ⟨hxA, hxT⟩, _⟩
      exact Set.disjoint_left.mp hdisj hxA hxT
    · -- Case 3: `b - a ≥ 2`.
      push Not at hlen2
      have hSne : (A ∩ Icc a (a + 1)).Nonempty := ⟨a, haA, left_mem_Icc.mpr (by linarith)⟩
      have hadd := disc_add_disc hA.isClosed.measurableSet (by linarith : a ≤ a + 1)
        (by linarith : a + 1 ≤ a + 2)
      have hlb := hbal.1.2.2 (a + 2) (by linarith) (by linarith)
      by_cases hTne : (((· - 1) '' A) ∩ Icc a (a + 1)).Nonempty
      · have hdisc : 0 ≤ disc A a (a + 1) + disc ((· - 1) '' A) a (a + 1) := by
          rw [hdisc_shift, show a + 1 + 1 = a + 2 by ring]; linarith
        rcases closed_inter_nonempty_of_disc_add_nonneg hA.isClosed hTcl (by linarith : a < a + 1)
          hSne hTne hdisc with ⟨x, ⟨hxA, hxT⟩, _⟩
        exact Set.disjoint_left.mp hdisj hxA hxT
      · rw [Set.not_nonempty_iff_eq_empty] at hTne
        have hdisjT : Disjoint ((· - 1) '' A) (Icc a (a + 1)) :=
          Set.disjoint_iff_inter_eq_empty.mpr hTne
        have hTneg : disc A (a + 1) (a + 2) = -1 := by
          have h1 := disc_eq_neg_len_of_disjoint hdisjT
          rw [hdisc_shift, show a + 1 + 1 = a + 2 by ring] at h1
          linarith
        have hAle : disc A a (a + 1) ≤ 1 := by
          have h1 := disc_le_len (A := A) (by linarith : a ≤ a + 1)
          linarith
        have hAeq : disc A a (a + 1) = 1 := by linarith
        have ha1_in_A : a + 1 ∈ A :=
          subset_of_disc_eq_len hA.isClosed (by linarith : a < a + 1) (by linarith)
            (right_mem_Icc.mpr (by linarith))
        exact Set.disjoint_left.mp hdisjT ⟨a + 1, ha1_in_A, by ring⟩
          (left_mem_Icc.mpr (by linarith))

/-- Lemma 4.2 (`mzero`): if `A ⊆ Ici 0` is a sum-free finite union of closed intervals,
`I = [a, b] ⊆
  [0, M]` maximizes `disc (A ∩ [0, M])`, `0 ≤ z ≤ M`, and `a + z ∈ A` or `b - z ∈ A`,
then `mMinus A z = 0`. -/
theorem mMinus_eq_zero_of_mem {A : Set ℝ} (hA : IsFinIntervals A) (hSF : SumFree A)
    (hA0 : A ⊆ Ici 0) {M a b z : ℝ} (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 M)
    (haA : a ∈ A) (_hbA : b ∈ A)
    (hmax : disc (A ∩ Icc 0 M) a b = maxDisc (A ∩ Icc 0 M))
    (_hz0 : 0 ≤ z) (hzM : z ≤ M) (hmem : a + z ∈ A ∨ b - z ∈ A) :
    mMinus A z = 0 := by
  have hnonneg : 0 ≤ mMinus A z := mMinus_nonneg hA.measure_ne_top z
  by_contra hne
  have hpos : 0 < mMinus A z := lt_of_le_of_ne hnonneg (Ne.symm hne)
  rcases exists_mMinus_of_compact hA.isCompact z with ⟨r, hrz, hr_eq⟩
  have hr_lt_z : r < z := by
    rcases eq_or_lt_of_le hrz with rfl | hlt
    · rw [disc_self] at hr_eq; linarith
    · exact hlt
  have hbalI : IsBalanced (A ∩ Icc 0 M) a b :=
    isBalanced_of_disc_eq_maxDisc (hA.inter_Icc 0 M).isClosed (hA.inter_Icc 0 M).measure_ne_top
      hab (fun _ => ⟨haA, hIsub (left_mem_Icc.mpr hab)⟩) hmax
  have hbalI_A : IsBalanced A a b := by
    have hdisc_eq : ∀ u v, Icc u v ⊆ Icc 0 M → disc (A ∩ Icc 0 M) u v = disc A u v := by
      intro u v huv; simp only [disc, inter_assoc, inter_eq_right.mpr huv]
    refine ⟨⟨hab, fun _ => haA, fun x h1 h2 => ?_⟩, ⟨hab, fun _ => haA,
      fun x h1 h2 => ?_⟩⟩
    · rw [← hdisc_eq a x ((Icc_subset_Icc_right h2).trans hIsub)]
      exact hbalI.1.2.2 x h1 h2
    · rw [← hdisc_eq x b ((Icc_subset_Icc_left h1).trans hIsub)]
      exact hbalI.2.2.2 x h1 h2
  set B := A ∩ Icc r z
  have hBfin : IsFinIntervals B := hA.inter_Icc r z
  have hBsub : B ⊆ A ∩ Icc 0 M := by
    intro t ⟨htA, _, htz⟩
    exact ⟨htA, hA0 htA, le_trans htz hzM⟩
  have hd_le : maxDisc B ≤ disc A a b := by
    have h1 : maxDisc B ≤ maxDisc (A ∩ Icc 0 M) :=
      maxDisc_mono (hA.inter_Icc 0 M).measure_ne_top hBsub
    have h2 : disc (A ∩ Icc 0 M) a b = disc A a b := by
      simp only [disc, inter_assoc, inter_eq_right.mpr hIsub]
    linarith
  have hJ_lb : IsLeftBalanced B r z := by
    refine ⟨hrz, fun heq => absurd heq hr_lt_z.ne, fun t h1 h2 => ?_⟩
    have hdisc_eq : disc B r t = disc A r t := by
      simp only [disc, B, inter_assoc, inter_eq_right.mpr (Icc_subset_Icc_right h2)]
    rw [hdisc_eq]
    have hadd := disc_add_disc hA.measurableSet h1 h2
    have hle := disc_le_mMinus hA.measure_ne_top h2
    linarith
  have hvol_gt : z - r < 2 * volume.real (B ∩ Icc r z) := by
    have h1 : B ∩ Icc r z = A ∩ Icc r z := by simp only [B, inter_assoc, inter_self]
    rw [h1]
    simp only [disc] at hr_eq
    linarith
  rcases hmem with haz | hbz
  · have hms := main_step_sums_left hA hBfin hbalI_A.1 hJ_lb hd_le
    have hmem_Icc : a + z ∈ Icc (a + r) (a + r + 2 * volume.real (B ∩ Icc r z)) :=
      ⟨by linarith, by linarith⟩
    rcases hms hmem_Icc with ⟨u, ⟨huA, _⟩, v, ⟨⟨hvA, _⟩, _⟩, huv⟩
    have huv' : u + v = a + z := huv
    exact hSF u huA v hvA (huv' ▸ haz)
  · have hms := main_step hA hBfin hbalI_A.2 hJ_lb hd_le
    have hmem_Icc : z - b ∈ Icc (r - b) (r - b + 2 * volume.real (B ∩ Icc r z)) :=
      ⟨by linarith, by linarith⟩
    rcases hms hmem_Icc with ⟨v, ⟨⟨hvA, _⟩, _⟩, u, ⟨huA, _⟩, hvu⟩
    have hsub_mem : b - z ∈ A - A := ⟨u, huA, v, hvA, by linarith⟩
    exact Set.disjoint_left.mp hSF.disjoint_sub hsub_mem hbz

/-- Lemma 4.3 (`minterv`, sumset estimate): for `I = [a, b]` maximizing `disc (A ∩ [0, M])` and
`[α, β] ⊆ [0, M]`, `|(A + A) ∩ [a + α, a + β + m_A^-(β)]| ≥ 2 |A ∩ [α, β]|`. -/
theorem minterv_sum {A : Set ℝ} (hA : IsFinIntervals A) {M a b α β : ℝ}
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 M) (haA : a ∈ A)
    (hmax : disc (A ∩ Icc 0 M) a b = maxDisc (A ∩ Icc 0 M))
    (hα0 : 0 ≤ α) (_hαβ : α ≤ β) (hβM : β ≤ M) :
    2 * volume.real (A ∩ Icc α β) ≤
      volume.real ((A + A) ∩ Icc (a + α) (a + β + mMinus A β)) := by
  set B := A ∩ Icc α β
  by_cases hBne : B.Nonempty
  · have hBfin : IsFinIntervals B := hA.inter_Icc α β
    have hBsub : B ⊆ A ∩ Icc 0 M :=
      inter_subset_inter_right A (Icc_subset_Icc hα0 hβM)
    have hbalI : IsBalanced (A ∩ Icc 0 M) a b :=
      isBalanced_of_disc_eq_maxDisc (hA.inter_Icc 0 M).isClosed (hA.inter_Icc 0 M).measure_ne_top
        hab (fun _ => ⟨haA, hIsub (left_mem_Icc.mpr hab)⟩) hmax
    have hI_lb : IsLeftBalanced A a b := by
      refine ⟨hab, fun _ => haA, fun x h1 h2 => ?_⟩
      have hdisc_eq : disc (A ∩ Icc 0 M) a x = disc A a x := by
        simp only [disc, inter_assoc,
          inter_eq_right.mpr ((Icc_subset_Icc_right h2).trans hIsub)]
      rw [← hdisc_eq]
      exact hbalI.1.2.2 x h1 h2
    have hd_le : maxDisc B ≤ disc A a b := by
      have h1 : maxDisc B ≤ maxDisc (A ∩ Icc 0 M) :=
        maxDisc_mono (hA.inter_Icc 0 M).measure_ne_top hBsub
      have h2 : disc (A ∩ Icc 0 M) a b = disc A a b := by
        simp only [disc, inter_assoc, inter_eq_right.mpr hIsub]
      linarith
    have hkb := key_bound_left hA hBfin hBne hI_lb hd_le
    have hinf_ge : α ≤ sInf B := le_csInf hBne (fun x hx => hx.2.1)
    have hsup_le : sSup B ≤ β := csSup_le hBne (fun x hx => hx.2.2)
    have hdiscR_le : discR B ≤ mMinus A β + (β - sSup B) := by
      refine csSup_le ⟨0, sSup B, le_refl _, (disc_self B _).symm⟩ ?_
      rintro r ⟨x, hx, rfl⟩
      have h1 : disc B x (sSup B) ≤ disc A x (sSup B) := disc_mono inter_subset_left x (sSup B)
      have hadd := disc_add_disc hA.measurableSet hx hsup_le
      have h2 : -(β - sSup B) ≤ disc A (sSup B) β := neg_len_le_disc
      have h3 : disc A x β ≤ mMinus A β :=
        disc_le_mMinus hA.measure_ne_top (le_trans hx hsup_le)
      linarith
    have hsub_set : (B + (A ∩ Icc a b)) ∩ Icc (a + sInf B) (a + sSup B + discR B) ⊆
        (A + A) ∩ Icc (a + α) (a + β + mMinus A β) := by
      refine inter_subset_inter (add_subset_add inter_subset_left inter_subset_left) ?_
      exact Icc_subset_Icc (by linarith) (by linarith)
    have hfin : volume ((A + A) ∩ Icc (a + α) (a + β + mMinus A β)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
    exact hkb.trans (measureReal_mono hsub_set hfin)
  · rw [Set.not_nonempty_iff_eq_empty] at hBne
    rw [hBne, measureReal_empty, mul_zero]
    exact measureReal_nonneg

/-- Lemma 4.3 (`minterv`, difference-set estimate): for `I = [a, b]` maximizing `disc (A ∩ [0,
M])`
and `[α, β] ⊆ [0, M]`, `|(A - A) ∩ [b - β - m_A^-(β), b - α]| ≥ 2 |A ∩ [α, β]|`. -/
theorem minterv_diff {A : Set ℝ} (hA : IsFinIntervals A) {M a b α β : ℝ}
    (hab : a ≤ b) (hIsub : Icc a b ⊆ Icc 0 M) (haA : a ∈ A)
    (hmax : disc (A ∩ Icc 0 M) a b = maxDisc (A ∩ Icc 0 M))
    (hα0 : 0 ≤ α) (_hαβ : α ≤ β) (hβM : β ≤ M) :
    2 * volume.real (A ∩ Icc α β) ≤
      volume.real ((A - A) ∩ Icc (b - β - mMinus A β) (b - α)) := by
  set B := A ∩ Icc α β
  by_cases hBne : B.Nonempty
  · have hBfin : IsFinIntervals B := hA.inter_Icc α β
    have hBsub : B ⊆ A ∩ Icc 0 M :=
      inter_subset_inter_right A (Icc_subset_Icc hα0 hβM)
    have hbalI : IsBalanced (A ∩ Icc 0 M) a b :=
      isBalanced_of_disc_eq_maxDisc (hA.inter_Icc 0 M).isClosed (hA.inter_Icc 0 M).measure_ne_top
        hab (fun _ => ⟨haA, hIsub (left_mem_Icc.mpr hab)⟩) hmax
    have hI_rb : IsRightBalanced A a b := by
      refine ⟨hab, fun _ => haA, fun x h1 h2 => ?_⟩
      have hdisc_eq : disc (A ∩ Icc 0 M) x b = disc A x b := by
        simp only [disc, inter_assoc,
          inter_eq_right.mpr ((Icc_subset_Icc_left h1).trans hIsub)]
      rw [← hdisc_eq]
      exact hbalI.2.2.2 x h1 h2
    have hd_le : maxDisc (-B) ≤ disc A a b := by
      rw [maxDisc_neg]
      have h1 : maxDisc B ≤ maxDisc (A ∩ Icc 0 M) :=
        maxDisc_mono (hA.inter_Icc 0 M).measure_ne_top hBsub
      have h2 : disc (A ∩ Icc 0 M) a b = disc A a b := by
        simp only [disc, inter_assoc, inter_eq_right.mpr hIsub]
      linarith
    have hkb := key_bound_right hA hBfin.neg (Set.Nonempty.neg hBne) hI_rb hd_le
    have hvol_neg : volume.real (-B) = volume.real B := by
      have hpre : -B = Neg.neg ⁻¹' B := rfl
      rw [Measure.real, Measure.real, hpre, Measure.measure_preimage_neg]
    rw [hvol_neg] at hkb
    have hinf_neg : sInf (-B) = -sSup B := by
      apply le_antisymm
      · exact csInf_le hBfin.isCompact.neg.bddBelow (by simpa using hBfin.isCompact.sSup_mem hBne)
      · refine le_csInf (Set.Nonempty.neg hBne) (fun x hx => ?_)
        have h1 : -x ≤ sSup B := le_csSup hBfin.isCompact.bddAbove hx; linarith
    have hsup_neg : sSup (-B) = -sInf B := by
      apply le_antisymm
      · refine csSup_le (Set.Nonempty.neg hBne) (fun x hx => ?_)
        have h1 : sInf B ≤ -x := csInf_le hBfin.isCompact.bddBelow hx; linarith
      · exact le_csSup hBfin.isCompact.neg.bddAbove (by simpa using hBfin.isCompact.sInf_mem hBne)
    have hdiscL_neg : discL (-B) = discR B := by
      have h := discR_neg hBfin.isCompact.neg (Set.Nonempty.neg hBne)
      rw [neg_neg] at h
      exact h.symm
    have hinf_ge : α ≤ sInf B := le_csInf hBne (fun x hx => hx.2.1)
    have hsup_le : sSup B ≤ β := csSup_le hBne (fun x hx => hx.2.2)
    have hdiscR_le : discR B ≤ mMinus A β + (β - sSup B) := by
      refine csSup_le ⟨0, sSup B, le_refl _, (disc_self B _).symm⟩ ?_
      rintro r ⟨x, hx, rfl⟩
      have h1 : disc B x (sSup B) ≤ disc A x (sSup B) := disc_mono inter_subset_left x (sSup B)
      have hadd := disc_add_disc hA.measurableSet hx hsup_le
      have h2 : -(β - sSup B) ≤ disc A (sSup B) β := neg_len_le_disc
      have h3 : disc A x β ≤ mMinus A β :=
        disc_le_mMinus hA.measure_ne_top (le_trans hx hsup_le)
      linarith
    have hsub_add : (-B) + (A ∩ Icc a b) ⊆ A - A := by
      rintro z ⟨u, hu, v, ⟨hvA, _⟩, rfl⟩
      exact ⟨v, hvA, -u, (by simpa using hu : -u ∈ B).1, by ring⟩
    have hsub_set : ((-B) + (A ∩ Icc a b)) ∩ Icc (b + sInf (-B) - discL (-B)) (b +
      sSup (-B)) ⊆
        (A - A) ∩ Icc (b - β - mMinus A β) (b - α) := by
      refine inter_subset_inter hsub_add ?_
      rw [hinf_neg, hsup_neg, hdiscL_neg]
      exact Icc_subset_Icc (by linarith) (by linarith)
    have hfin : volume ((A - A) ∩ Icc (b - β - mMinus A β) (b - α)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
    exact hkb.trans (measureReal_mono hsub_set hfin)
  · rw [Set.not_nonempty_iff_eq_empty] at hBne
    rw [hBne, measureReal_empty, mul_zero]
    exact measureReal_nonneg

/-! ### Reduction of `Green3.green_3` to `key_lemma` -/

/-- Any open subset `E ⊆ Icc 0 1` is actually contained in `Ioo 0 1`. -/
theorem isOpen_subset_Ioo_of_subset_Icc {E : Set ℝ} (hE : IsOpen E) (hsub : E ⊆ Icc 0 1) :
    E ⊆ Ioo 0 1 := by
  intro x hx
  rcases Metric.isOpen_iff.mp hE x hx with ⟨δ, hδ, hball⟩
  refine ⟨?_, ?_⟩
  · have hmem : x - δ / 2 ∈ E := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
    linarith [(hsub hmem).1]
  · have hmem : x + δ / 2 ∈ E := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩))
    linarith [(hsub hmem).2]

/-- Inner approximation of an open set `E ⊆ Icc 0 1` by a finite union of strictly separated
closed intervals `F ⊆ E` with `volume.real F > c` whenever `volume.real E > c`. -/
theorem exists_isFinIntervals_subset_of_isOpen {E : Set ℝ} (hE : IsOpen E) (hsub : E ⊆ Icc 0 1)
    {c : ℝ} (hc : c < volume.real E) :
    ∃ L : List (ℝ × ℝ), IsIntervalList L ∧ unionIntervals L ⊆ E ∧
      unionIntervals L ⊆ Ioo 0 1 ∧ c < volume.real (unionIntervals L) := by
  classical
  have hE_Ioo : E ⊆ Ioo 0 1 := isOpen_subset_Ioo_of_subset_Icc hE hsub
  -- Dyadic inner approximations `G m`
  let G : ℕ → Set ℝ := fun m =>
    ⋃ k ∈ (Finset.range (2 ^ m)).filter
      (fun k : ℕ => Icc ((k : ℝ) / (2 ^ m : ℝ)) (((k : ℝ) + 1) / (2 ^ m : ℝ)) ⊆ E),
      Icc ((k : ℝ) / (2 ^ m : ℝ)) (((k : ℝ) + 1) / (2 ^ m : ℝ))
  have hG_sub : ∀ m, G m ⊆ E := by
    intro m x hx
    simp only [G, mem_iUnion, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨k, ⟨_, hksub⟩, hxk⟩
    exact hksub hxk
  have hG_mono : Monotone G := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.refl _
    | @step n _ ih =>
      refine ih.trans ?_
      intro x hx
      simp only [G, mem_iUnion, Finset.mem_filter, Finset.mem_range] at hx ⊢
      rcases hx with ⟨k, ⟨hklt, hksub⟩, hx1, hx2⟩
      have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hpos1 : (0 : ℝ) < (2 ^ (n + 1) : ℝ) := by positivity
      have hpow : (2 ^ (n + 1) : ℝ) = 2 * (2 ^ n : ℝ) := by ring
      by_cases hmid : x ≤ (((2 * k : ℕ) : ℝ) + 1) / (2 ^ (n + 1) : ℝ)
      · refine ⟨2 * k, ⟨by omega, fun t ht => hksub ⟨?_, ?_⟩⟩, ?_, hmid⟩
        · have h1 := (div_le_iff₀ hpos1).mp ht.1
          rw [div_le_iff₀ hpos]; rw [hpow] at h1; push_cast at h1; linarith
        · have h2 := (le_div_iff₀ hpos1).mp ht.2
          rw [le_div_iff₀ hpos]; rw [hpow] at h2; push_cast at h2; linarith
        · rw [div_le_iff₀ hpos1, hpow]
          have h1 := (div_le_iff₀ hpos).mp hx1
          push_cast; linarith
      · push Not at hmid
        refine ⟨2 * k + 1, ⟨by omega, fun t ht => hksub ⟨?_, ?_⟩⟩, ?_, ?_⟩
        · have h1 := (div_le_iff₀ hpos1).mp ht.1
          rw [div_le_iff₀ hpos]; rw [hpow] at h1; push_cast at h1; linarith
        · have h2 := (le_div_iff₀ hpos1).mp ht.2
          rw [le_div_iff₀ hpos]; rw [hpow] at h2; push_cast at h2; linarith
        · push_cast at hmid ⊢; exact hmid.le
        · rw [le_div_iff₀ hpos1, hpow]
          have h2 := (le_div_iff₀ hpos).mp hx2
          push_cast; linarith
  have hG_union : (⋃ m, G m) = E := by
    apply Subset.antisymm (iUnion_subset hG_sub)
    intro x hx
    rcases Metric.isOpen_iff.mp hE x hx with ⟨δ, hδ, hball⟩
    rcases exists_nat_gt (2 / δ) with ⟨m, hm⟩
    have hpow_gt : (2 / δ : ℝ) < (2 ^ m : ℝ) := by
      have h1 : (m : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    have hstep : 1 / (2 ^ m : ℝ) < δ / 2 := by
      rw [div_lt_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 := (div_lt_iff₀ hδ).mp hpow_gt
      linarith
    have hxIoo : x ∈ Ioo 0 1 := hE_Ioo hx
    set k := ⌊x * (2 ^ m : ℝ)⌋₊
    have hk_le : (k : ℝ) ≤ x * (2 ^ m : ℝ) := Nat.floor_le (mul_nonneg hxIoo.1.le hpow_pos.le)
    have hk_lt : x * (2 ^ m : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_range : k < 2 ^ m := by
      have h1 : (k : ℝ) < (2 ^ m : ℝ) := by nlinarith [hxIoo.2]
      exact_mod_cast h1
    rw [mem_iUnion]
    refine ⟨m, ?_⟩
    simp only [G, mem_iUnion, Finset.mem_filter, Finset.mem_range]
    refine ⟨k, ⟨hk_range, fun t ht => hball (Metric.mem_ball.mpr ?_)⟩,
      (div_le_iff₀ hpow_pos).mpr hk_le, (le_div_iff₀ hpow_pos).mpr hk_lt.le⟩
    rw [Real.dist_eq, abs_lt]
    have ht1 : (k : ℝ) ≤ t * (2 ^ m : ℝ) := (div_le_iff₀ hpow_pos).mp ht.1
    have ht2 : t * (2 ^ m : ℝ) ≤ (k : ℝ) + 1 := (le_div_iff₀ hpow_pos).mp ht.2
    have hdiff1 : (x - t) * (2 ^ m : ℝ) ≤ 1 := by linarith
    have hdiff2 : (t - x) * (2 ^ m : ℝ) ≤ 1 := by linarith
    have h1 : x - t ≤ 1 / (2 ^ m : ℝ) := (le_div_iff₀ hpow_pos).mpr hdiff1
    have h2 : t - x ≤ 1 / (2 ^ m : ℝ) := (le_div_iff₀ hpow_pos).mpr hdiff2
    exact ⟨by linarith, by linarith⟩
  have hE_fin : volume E ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  have htend : Tendsto (fun m => volume (G m)) atTop (𝓝 (volume E)) := by
    rw [← hG_union]
    exact tendsto_measure_iUnion_atTop hG_mono
  have htend_real : Tendsto (fun m => volume.real (G m)) atTop (𝓝 (volume.real E)) :=
    (ENNReal.continuousAt_toReal hE_fin).tendsto.comp htend
  have hev : ∀ᶠ m in atTop, c < volume.real (G m) :=
    htend_real.eventually (Ioi_mem_nhds hc)
  rcases hev.exists with ⟨m, hm_gt⟩
  -- Shrink each dyadic interval in `G m` by `η > 0` to get strictly separated closed intervals.
  set N : ℕ := 2 ^ m
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let S : Finset ℕ := (Finset.range N).filter
    (fun k => Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) ⊆ E)
  have hvol_G_le : volume.real (G m) ≤ (S.card : ℝ) / (N : ℝ) := by
    have hG_eq : G m = ⋃ k ∈ S, Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) := by
      simp only [G, S, N, Nat.cast_pow, Nat.cast_ofNat]
    rw [hG_eq]
    have hle : volume.real (⋃ k ∈ S, Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) +
      1) / (N : ℝ))) ≤
        ∑ k ∈ S, volume.real (Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) :=
      measureReal_biUnion_finset_le S _
    have hsum : ∑ k ∈ S, volume.real (Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) +
      1) / (N : ℝ))) =
        (S.card : ℝ) / (N : ℝ) := by
      have hterm : ∀ k ∈ S,
          volume.real (Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))) = 1 / (N : ℝ) :=
            by
        intro k _
        rw [Real.volume_real_Icc_of_le (by rw [div_le_div_iff_of_pos_right hN_pos]; linarith)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  set gap := volume.real (G m) - c
  have hgap_pos : 0 < gap := by linarith
  set η := min (1 / (4 * (N : ℝ))) (gap / (4 * (N : ℝ)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le1 : η ≤ 1 / (4 * (N : ℝ)) := min_le_left _ _
  have hη_le2 : η ≤ gap / (4 * (N : ℝ)) := min_le_right _ _
  let L : List (ℝ × ℝ) := (List.range N).filterMap (fun k : ℕ =>
    if Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) ⊆ E then
      some ((k : ℝ) / (N : ℝ) + η, ((k : ℝ) + 1) / (N : ℝ) - η)
    else none)
  have hL_il : IsIntervalList L := by
    apply isIntervalList_of_pairwise
    · intro p hp
      rcases List.mem_filterMap.mp hp with ⟨k, _, hk⟩
      split_ifs at hk with hsubk
      simp only [Option.some.injEq] at hk
      subst hk
      have h1 : 2 * η ≤ 1 / (2 * (N : ℝ)) := by
        have : 1 / (2 * (N : ℝ)) = 2 * (1 / (4 * (N : ℝ))) := by ring
        linarith
      have h2 : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
      have h3 : 1 / (2 * (N : ℝ)) < 1 / (N : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hN_pos]; linarith
      linarith
    · have hpw_range : (List.range N).Pairwise (· < ·) := List.pairwise_lt_range
      have hpw_fm : ∀ (M : List ℕ), M.Pairwise (· < ·) →
          (M.filterMap (fun k : ℕ =>
            if Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) ⊆ E then
              some ((k : ℝ) / (N : ℝ) + η, ((k : ℝ) + 1) / (N : ℝ) - η)
            else none)).Pairwise (fun p q => p.2 < q.1) := by
        intro M hM
        induction M with
        | nil => simp
        | cons a rest ih =>
          rw [List.filterMap_cons]
          split_ifs with ha
          · refine List.Pairwise.cons ?_ (ih (List.pairwise_cons.mp hM).2)
            intro q hq
            rcases List.mem_filterMap.mp hq with ⟨b, hb, hbq⟩
            split_ifs at hbq with hbsub
            simp only [Option.some.injEq] at hbq
            subst hbq
            have hab : a + 1 ≤ b := (List.pairwise_cons.mp hM).1 b hb
            have hab_r : ((a : ℝ) + 1) / (N : ℝ) ≤ (b : ℝ) / (N : ℝ) := by
              rw [div_le_div_iff_of_pos_right hN_pos]
              exact_mod_cast hab
            linarith
          · exact ih (List.pairwise_cons.mp hM).2
      exact hpw_fm (List.range N) hpw_range
  have hL_sub_E : unionIntervals L ⊆ E := by
    intro x hx
    simp only [unionIntervals, mem_iUnion, mem_Icc] at hx
    rcases hx with ⟨p, hp, hx1, hx2⟩
    rcases List.mem_filterMap.mp hp with ⟨k, _, hk⟩
    split_ifs at hk with hsubk
    simp only [Option.some.injEq] at hk
    subst hk
    exact hsubk ⟨by linarith, by linarith⟩
  have hL_vol : volume.real (unionIntervals L) = (S.card : ℝ) * (1 / (N : ℝ) - 2 * η) := by
    rw [volume_real_unionIntervals hL_il]
    have hlen : L.length = S.card := by
      have h1 : L.length = ((List.range N).filter (fun k : ℕ =>
          decide (Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) ⊆ E))).length := by
        have hfm : ∀ M : List ℕ,
            (M.filterMap (fun k : ℕ =>
              if Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) ⊆ E then
                some ((k : ℝ) / (N : ℝ) + η, ((k : ℝ) + 1) / (N : ℝ) - η)
              else none)).length =
            (M.filter (fun k : ℕ =>
              decide (Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) ⊆ E))).length :=
                by
          intro M
          induction M with
          | nil => simp
          | cons a rest ih =>
            simp only [List.filterMap_cons, List.filter_cons]
            by_cases ha : Icc ((a : ℝ) / (N : ℝ)) (((a : ℝ) + 1) / (N : ℝ)) ⊆ E
            · simp [ha, ih]
            · simp [ha, ih]
        exact hfm (List.range N)
      rw [h1]
      have h2 : S = ((List.range N).filter (fun k : ℕ =>
          decide (Icc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ)) ⊆ E))).toFinset := by
        ext k
        simp [S]
      rw [h2, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hconst : ∀ p ∈ L, p.2 - p.1 = 1 / (N : ℝ) - 2 * η := by
      intro p hp
      rcases List.mem_filterMap.mp hp with ⟨k, _, hk⟩
      split_ifs at hk with hsubk
      simp only [Option.some.injEq] at hk
      subst hk
      ring
    have hsum_const : ∀ (M : List (ℝ × ℝ)) (v : ℝ), (∀ p ∈ M, p.2 - p.1 = v) →
        (M.map (fun p => p.2 - p.1)).sum = (M.length : ℝ) * v := by
      intro M v hM
      induction M with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          hM a (by simp), ih (fun p hp => hM p (by simp [hp]))]
        ring
    rw [hsum_const L (1 / (N : ℝ) - 2 * η) hconst, hlen]
  have hS_le_N : (S.card : ℝ) ≤ (N : ℝ) := by
    have h1 : S.card ≤ N := by
      calc S.card ≤ (Finset.range N).card := Finset.card_filter_le _ _
        _ = N := Finset.card_range N
    exact_mod_cast h1
  have h2Sη : (S.card : ℝ) * (2 * η) ≤ gap / 2 := by
    have h1 : 2 * η ≤ gap / (2 * (N : ℝ)) := by
      have h2 : gap / (2 * (N : ℝ)) = 2 * (gap / (4 * (N : ℝ))) := by ring
      linarith
    calc (S.card : ℝ) * (2 * η)
        ≤ (N : ℝ) * (gap / (2 * (N : ℝ))) :=
          mul_le_mul hS_le_N h1 (by positivity) (by positivity)
      _ = gap / 2 := by field_simp
  refine ⟨L, hL_il, hL_sub_E, hL_sub_E.trans hE_Ioo, ?_⟩
  rw [hL_vol]
  have hmul : (S.card : ℝ) * (1 / (N : ℝ) - 2 * η) =
    (S.card : ℝ) / (N : ℝ) - (S.card : ℝ) * (2 * η) := by
    ring
  linarith

/-- Exponential integral for a single closed interval `[a, b]` with `0 < a ≤ b`:
`∫ u in Ioi 0, exp (-u) * volume.real (Icc a b ∩ Icc 0 u) = exp (-a) - exp (-b)`. -/
theorem integral_exp_neg_mul_volume_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun u => Real.exp (-u) * volume.real (Icc a b ∩ Icc 0 u)) (Ioi 0) volume ∧
    ∫ u in Ioi 0, Real.exp (-u) * volume.real (Icc a b ∩ Icc 0 u) =
      Real.exp (-a) - Real.exp (-b) := by
  let g : ℝ → ℝ := fun u => Real.exp (-u) * volume.real (Icc a b ∩ Icc 0 u)
  have hcont_g : Continuous g := by
    refine (Real.continuous_exp.comp continuous_neg).mul ?_
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε, hε, fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    have h := volume_real_inter_Icc_diff_le (Icc a b) 0 v 0 u
    simp only [sub_self, abs_zero, zero_add] at h
    linarith
  have hint_exp : IntegrableOn (fun u => Real.exp (-u)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0 |>.congr_fun
      (fun u _ => by ring_nf) measurableSet_Ioi
  have hint_g : IntegrableOn g (Ioi 0) volume := by
    refine (hint_exp.const_mul (b - a)).mono' hcont_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
    have hvol : volume.real (Icc a b ∩ Icc 0 u) ≤ b - a := by
      have h := measureReal_mono (μ :=
        volume) (inter_subset_left : Icc a b ∩ Icc 0 u ⊆ Icc a b)
        isCompact_Icc.measure_lt_top.ne
      rwa [Real.volume_real_Icc_of_le hab] at h
    have hexp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    nlinarith
  refine ⟨hint_g, ?_⟩
  -- Split `Ioi 0 = Ioc 0 a ∪ Ioc a b ∪ Ioi b`.
  have hsplit1 : Ioi (0 : ℝ) = Ioc 0 b ∪ Ioi b :=
    (Ioc_union_Ioi_eq_Ioi (lt_of_lt_of_le ha hab).le).symm
  have hsplit2 : Ioc (0 : ℝ) b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha.le hab).symm
  have hdisj1 : Disjoint (Ioc (0 : ℝ) b) (Ioi b) := Ioc_disjoint_Ioi_same
  have hdisj2 : Disjoint (Ioc (0 : ℝ) a) (Ioc a b) :=
    Set.disjoint_left.mpr (fun _ hx1 hx2 => by linarith [hx1.2, hx2.1])
  have hint_0b : IntegrableOn g (Ioc 0 b) volume :=
    hint_g.mono_set (Ioc_subset_Ioi_self)
  have hint_b : IntegrableOn g (Ioi b) volume :=
    hint_g.mono_set (Ioi_subset_Ioi (lt_of_lt_of_le ha hab).le)
  have hint_0a : IntegrableOn g (Ioc 0 a) volume :=
    hint_0b.mono_set (Ioc_subset_Ioc_right hab)
  have hint_ab : IntegrableOn g (Ioc a b) volume :=
    hint_0b.mono_set (Ioc_subset_Ioc_left ha.le)
  rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ioi hint_0b hint_b,
    hsplit2, setIntegral_union hdisj2 measurableSet_Ioc hint_0a hint_ab]
  -- Piece 1: `∫ u in Ioc 0 a, g u = 0`.
  have hpiece1 : ∫ u in Ioc 0 a, g u = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hsub : Icc a b ∩ Icc 0 u ⊆ {a} := by
      rintro t ⟨⟨ht1, _⟩, ⟨_, ht2⟩⟩; exact le_antisymm (le_trans ht2 hu.2) ht1
    have hvol : volume.real (Icc a b ∩ Icc 0 u) = 0 := by
      rw [Measure.real, measure_mono_null hsub (measure_singleton a)]; simp
    simp [g, hvol]
  -- Piece 2: `∫ u in Ioc a b, g u = exp (-a) - (b - a + 1) * exp (-b)`.
  have hpiece2 : ∫ u in Ioc a b, g u = Real.exp (-a) - (b - a + 1) * Real.exp (-b) := by
    rw [← intervalIntegral.integral_of_le hab]
    have hcongr : ∀ u ∈ uIcc a b, g u = Real.exp (-u) * (u - a) := by
      intro u hu
      rw [uIcc_of_le hab] at hu
      have hinter : Icc a b ∩ Icc 0 u = Icc a u := by
        ext t; simp only [mem_inter_iff, mem_Icc]
        constructor
        · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 hu.2⟩, ⟨le_trans ha.le h1, h2⟩⟩
      simp only [g, hinter, Real.volume_real_Icc_of_le hu.1]
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun u => -(u - a + 1) * Real.exp (-u)
    have hderiv : ∀ u ∈ uIcc a b, HasDerivAt F (Real.exp (-u) * (u - a)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => -(t - a + 1)) (-1) u :=
        ((hasDerivAt_id u).sub_const a |>.add_const 1).neg
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
        (hasDerivAt_neg u).exp
      have hmul := h1.mul h2
      have hval : (-1) * Real.exp (-u) + -(u - a + 1) * (Real.exp (-u) * (-1)) =
          Real.exp (-u) * (u - a) := by ring
      rwa [hval] at hmul
    have hint_f : IntervalIntegrable (fun u => Real.exp (-u) * (u - a)) volume a b :=
      ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.sub
        continuous_const)).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f]
    simp only [F]
    ring
  -- Piece 3: `∫ u in Ioi b, g u = (b - a) * exp (-b)`.
  have hpiece3 : ∫ u in Ioi b, g u = (b - a) * Real.exp (-b) := by
    have hcongr : EqOn g (fun u => (b - a) * Real.exp (-u)) (Ioi b) := by
      intro u hu
      have hinter : Icc a b ∩ Icc 0 u = Icc a b := by
        ext t; simp only [mem_inter_iff, mem_Icc, and_iff_left_iff_imp]
        rintro ⟨h1, h2⟩; exact ⟨le_trans ha.le h1, le_trans h2 (le_of_lt hu)⟩
      simp only [g, hinter, Real.volume_real_Icc_of_le hab]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    let F : ℝ → ℝ := fun u => -(b - a) * Real.exp (-u)
    have hderiv : ∀ u ∈ Ici b, HasDerivAt F ((b - a) * Real.exp (-u)) u := by
      intro u _
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
        (hasDerivAt_neg u).exp
      have hmul := h2.const_mul (-(b - a))
      have hval : -(b - a) * (Real.exp (-u) * (-1)) = (b - a) * Real.exp (-u) := by ring
      rwa [hval] at hmul
    have htend : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa [F] using h1.const_mul (-(b - a))
    have hint_c : IntegrableOn (fun u => (b - a) * Real.exp (-u)) (Ioi b) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) b |>.congr_fun
        (fun u _ => by ring_nf) measurableSet_Ioi).const_mul (b - a)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_c htend]
    simp only [F]
    ring
  rw [hpiece1, hpiece2, hpiece3]
  ring

/-- `∫ u in Ioi 0, u * exp (-u) = 1`. -/
theorem integral_mul_exp_neg_Ioi :
    IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi 0) volume ∧
    ∫ u in Ioi 0, u * Real.exp (-u) = 1 := by
  have hint_half : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * u)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0).const_mul 2
  have hint : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi 0) volume := by
    refine hint_half.mono'
      (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le)]
    have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have h2 : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(1 / 2 : ℝ) * u) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    nlinarith
  refine ⟨hint, ?_⟩
  let F : ℝ → ℝ := fun u => -(u + 1) * Real.exp (-u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) u :=
      ((hasDerivAt_id u).add_const 1).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_neg u).exp
    have hmul := h1.mul h2
    have hval : (-1) * Real.exp (-u) + -(u + 1) * (Real.exp (-u) * (-1)) = u * Real.exp (-u) := by
      ring
    rwa [hval] at hmul
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using h
    have h2 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h3 : Tendsto (fun u : ℝ => -(u * Real.exp (-u) + Real.exp (-u))) atTop (𝓝 (-(0 +
      0))) :=
      (h1.add h2).neg
    simp only [add_zero, neg_zero] at h3
    exact h3.congr (fun u => by simp only [F]; ring)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp [F]

theorem integrableOn_comp_add_right_Ioi {g : ℝ → ℝ} {a c : ℝ}
    (hg : IntegrableOn g (Ioi (a + c)) volume) :
    IntegrableOn (fun u => g (u + c)) (Ioi a) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have h1 : Integrable ((Ioi (a + c)).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have h2 : Integrable (fun u => (Ioi (a + c)).indicator g (u + c)) volume :=
    h1.comp_add_right c
  refine h2.congr (ae_of_all _ fun u => ?_)
  by_cases hu : a < u
  · have huc : a + c < u + c := by linarith
    simp [indicator_of_mem (show u ∈ Ioi a from hu),
      indicator_of_mem (show u + c ∈ Ioi (a + c) from huc)]
  · have huc : ¬ a + c < u + c := by linarith
    simp [indicator_of_notMem (show u ∉ Ioi a from hu),
      indicator_of_notMem (show u + c ∉ Ioi (a + c) from huc)]

theorem setIntegral_comp_add_right_Ioi (g : ℝ → ℝ) (a c : ℝ) :
    ∫ u in Ioi a, g (u + c) = ∫ v in Ioi (a + c), g v := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have heq : (Ioi a).indicator (fun u => g (u + c)) =
      fun u => (Ioi (a + c)).indicator g (u + c) := by
    ext u
    by_cases hu : a < u
    · have huc : a + c < u + c := by linarith
      simp [indicator_of_mem (show u ∈ Ioi a from hu),
        indicator_of_mem (show u + c ∈ Ioi (a + c) from huc)]
    · have huc : ¬ a + c < u + c := by linarith
      simp [indicator_of_notMem (show u ∉ Ioi a from hu),
        indicator_of_notMem (show u + c ∉ Ioi (a + c) from huc)]
  rw [heq, integral_add_right_eq_self]

/-- Reduction of Ben Green's Open Problem 3 (`Green3.green_3`) to `key_lemma`. -/
theorem green3_of_key_lemma
    (hkey : ∀ A : Set ℝ, IsFinIntervals A → SumFree A → A ⊆ Ici 1 → (1 : ℝ) ∈ A →
      ∀ u : ℝ, 1 ≤ u →
        volume.real (A ∩ Icc 0 (u - 1)) + volume.real (A ∩ Icc 0 u) +
          volume.real (A ∩ Icc 0 (u + 1)) ≤ u) :
    ∀ E : Set ℝ, IsOpen E → E ⊆ Icc 0 1 → volume E > 1 / 3 →
      ∃ x y z, x ∈ E ∧ y ∈ E ∧ z ∈ E ∧ x * y = z := by
  intro E hE hEsub hEvol
  by_contra hPF
  push Not at hPF
  have hE_fin : volume E ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hEsub) isCompact_Icc.measure_lt_top).ne
  have hE_real : (1 / 3 : ℝ) < volume.real E := by
    have h1 : ((1 / 3 : ℝ≥0∞)).toReal < (volume E).toReal :=
      ENNReal.toReal_strict_mono hE_fin hEvol
    have h2 : ((1 / 3 : ℝ≥0∞)).toReal = (1 / 3 : ℝ) := by norm_num
    rwa [Measure.real, ← h2]
  rcases exists_isFinIntervals_subset_of_isOpen hE hEsub hE_real with
    ⟨L, hL, hLsubE, hLsubIoo, hLvol⟩
  -- Transform `F = unionIntervals L ⊆ Ioo 0 1` via `x ↦ -log x` to `A = unionIntervals L_A ⊆
  -- Ioi
  -- 0`.
  let L_A : List (ℝ × ℝ) := L.reverse.map (fun p => (-Real.log p.2, -Real.log p.1))
  have hL_Ioo : ∀ p ∈ L, 0 < p.1 ∧ p.2 < 1 := by
    intro p hp
    have h1 : p.1 ∈ unionIntervals L := by
      simp only [unionIntervals, mem_iUnion, mem_Icc]; exact ⟨p, hp, le_refl _, hL.le_of_mem hp⟩
    have h2 : p.2 ∈ unionIntervals L := by
      simp only [unionIntervals, mem_iUnion, mem_Icc]; exact ⟨p, hp, hL.le_of_mem hp, le_refl _⟩
    exact ⟨(hLsubIoo h1).1, (hLsubIoo h2).2⟩
  have hLA_il : IsIntervalList L_A := by
    apply isIntervalList_of_pairwise
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      have hpL := List.mem_reverse.mp hp
      have hp1 := (hL_Ioo p hpL).1
      exact neg_le_neg (Real.log_le_log hp1 (hL.le_of_mem hpL))
    · rw [List.pairwise_map]
      have hrev : L.reverse.Pairwise (fun p q => q.2 < p.1) :=
        List.pairwise_reverse.mpr hL.pairwise_lt
      refine List.Pairwise.imp_of_mem (fun {p q} hp hq hpq => ?_) hrev
      have hqL := List.mem_reverse.mp hq
      have hq2_pos : 0 < q.2 := lt_of_lt_of_le (hL_Ioo q hqL).1 (hL.le_of_mem hqL)
      exact neg_lt_neg (Real.log_lt_log hq2_pos hpq)
  set A := unionIntervals L_A
  have hAfin : IsFinIntervals A := ⟨L_A, hLA_il, rfl⟩
  have hLA_pos : ∀ q ∈ L_A, 0 < q.1 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    have hpL := List.mem_reverse.mp hp
    have hp2_pos : 0 < p.2 := lt_of_lt_of_le (hL_Ioo p hpL).1 (hL.le_of_mem hpL)
    have hlog : Real.log p.2 < 0 := Real.log_neg hp2_pos (hL_Ioo p hpL).2
    linarith
  have hA_eq_img : A = (fun x => -Real.log x) '' unionIntervals L := by
    ext u
    simp only [A, unionIntervals, mem_iUnion, mem_Icc, mem_image, L_A, List.mem_map,
      List.mem_reverse]
    constructor
    · rintro ⟨q, ⟨p, hp, rfl⟩, hu1, hu2⟩
      refine ⟨Real.exp (-u), ⟨p, hp, ?_, ?_⟩, by simp⟩
      · have hp1 := (hL_Ioo p hp).1
        rw [← Real.log_le_iff_le_exp hp1]; linarith
      · have hp2 : 0 < p.2 := lt_of_lt_of_le (hL_Ioo p hp).1 (hL.le_of_mem hp)
        rw [← Real.le_log_iff_exp_le hp2]; linarith
    · rintro ⟨x, ⟨p, hp, hx1, hx2⟩, rfl⟩
      have hp1 := (hL_Ioo p hp).1
      have hx_pos : 0 < x := lt_of_lt_of_le hp1 hx1
      exact ⟨(-Real.log p.2, -Real.log p.1), ⟨p, hp, rfl⟩,
        neg_le_neg (Real.log_le_log hx_pos hx2), neg_le_neg (Real.log_le_log hp1 hx1)⟩
  have hA_SF : SumFree A := by
    intro u hu v hv huv
    rw [hA_eq_img] at hu hv huv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    rcases huv with ⟨z, hz, hxyz⟩
    have hx_pos : 0 < x := (hLsubIoo hx).1
    have hy_pos : 0 < y := (hLsubIoo hy).1
    have hz_pos : 0 < z := (hLsubIoo hz).1
    have hlog : Real.log (x * y) = Real.log z := by
      rw [Real.log_mul hx_pos.ne' hy_pos.ne']
      linarith
    have hmul : x * y = z := Real.log_injOn_pos (mul_pos hx_pos hy_pos) hz_pos hlog
    exact hPF x y z (hLsubE hx) (hLsubE hy) (hLsubE hz) hmul
  have hAne : A.Nonempty := by
    have hLfin : IsFinIntervals (unionIntervals L) := ⟨L, hL, rfl⟩
    rcases hLfin.exists_Icc_subset_of_volume_pos (by linarith) with ⟨x, ε, hε, hI⟩
    rw [hA_eq_img]
    exact ⟨-Real.log x, x, hI ⟨by linarith, by linarith⟩, rfl⟩
  set δ := sInf A
  have hδ_mem : δ ∈ A := hAfin.isCompact.sInf_mem hAne
  have hδ_pos : 0 < δ := by
    simp only [A, unionIntervals, mem_iUnion, mem_Icc] at hδ_mem
    rcases hδ_mem with ⟨q, hq, hq1, _⟩
    exact lt_of_lt_of_le (hLA_pos q hq) hq1
  have hA_sub_Ici : A ⊆ Ici δ := fun u hu => csInf_le hAfin.isCompact.bddBelow hu
  -- Rescaled `key_lemma`: `F(u - δ) + F(u) + F(u + δ) ≤ u` for all `u ≥ 0`.
  let f : ℝ → ℝ := fun u => volume.real (A ∩ Icc 0 u)
  have hf_zero : ∀ u ≤ δ, f u = 0 := by
    intro u hu
    have hsub : A ∩ Icc 0 u ⊆ {δ} := by
      rintro t ⟨htA, _, htu⟩
      exact le_antisymm (le_trans htu hu) (hA_sub_Ici htA)
    rw [show f u = volume.real (A ∩ Icc 0 u) from rfl, Measure.real,
      measure_mono_null hsub (measure_singleton δ)]
    simp
  have hf_key : ∀ u : ℝ, 0 ≤ u → f (u - δ) + f u + f (u + δ) ≤ u := by
    intro u hu
    by_cases huδ : δ ≤ u
    · set A' := ((1 / δ) * ·) '' A
      have hA'fin : IsFinIntervals A' := hAfin.smul_pos (by positivity)
      have hA'SF : SumFree A' := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨z, hz, hxyz⟩
        have hsum : x + y = z := by
          have h1 : (1 / δ) * (x + y) = (1 / δ) * z := by linarith
          exact mul_left_cancel₀ (by positivity : (1 / δ : ℝ) ≠ 0) h1
        exact hA_SF x hx y hy (hsum ▸ hz)
      have hA'sub : A' ⊆ Ici 1 := by
        rintro _ ⟨x, hx, rfl⟩
        have h1 : δ ≤ x := hA_sub_Ici hx
        rw [mem_Ici]
        dsimp only
        rw [one_div_mul_eq_div, le_div_iff₀ hδ_pos]
        linarith
      have h1_mem : (1 : ℝ) ∈ A' := ⟨δ, hδ_mem, by field_simp⟩
      have hku := hkey A' hA'fin hA'SF hA'sub h1_mem (u / δ)
        ((one_le_div hδ_pos).mpr huδ)
      have hscale : ∀ t : ℝ, volume.real (A' ∩ Icc 0 (t / δ)) = (1 / δ) * f t := by
        intro t
        have hset : A' ∩ Icc 0 (t / δ) = (δ * ·) ⁻¹' (A ∩ Icc 0 t) := by
          ext s
          simp only [mem_inter_iff, mem_image, mem_Icc, mem_preimage, A']
          constructor
          · rintro ⟨⟨x, hx, hxs⟩, h1, h2⟩
            have hds : δ * s = x := by
              have h3 : δ * (1 / δ * x) = x := by field_simp
              rw [← hxs, h3]
            rw [hds]
            refine ⟨hx, ?_, ?_⟩
            · rw [← hds]; exact mul_nonneg hδ_pos.le h1
            · rw [← hds]
              have h3 : s * δ ≤ t := (le_div_iff₀ hδ_pos).mp h2
              linarith
          · rintro ⟨hx, h1, h2⟩
            refine ⟨⟨δ * s, hx, by field_simp⟩, ?_, ?_⟩
            · exact nonneg_of_mul_nonneg_right h1 hδ_pos
            · rw [le_div_iff₀ hδ_pos]; linarith
        rw [hset, Measure.real, Real.volume_preimage_mul_left hδ_pos.ne', ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hδ_pos), one_div]
        rfl
      have h1 : u / δ - 1 = (u - δ) / δ := by field_simp
      have h2 : u / δ + 1 = (u + δ) / δ := by field_simp
      rw [h1, h2, hscale (u - δ), hscale u, hscale (u + δ)] at hku
      have h3 : (1 / δ) * (f (u - δ) + f u + f (u + δ)) ≤ (1 / δ) * u := by
        have : u / δ = (1 / δ) * u := by ring
        linarith
      exact le_of_mul_le_mul_left h3 (by positivity : (0 : ℝ) < 1 / δ)
    · push Not at huδ
      have h1 : f (u - δ) = 0 := hf_zero (u - δ) (by linarith)
      have h2 : f u = 0 := hf_zero u huδ.le
      have h3 : f (u + δ) ≤ u := by
        have hsub : A ∩ Icc 0 (u + δ) ⊆ Icc δ (u + δ) :=
          fun t ⟨htA, _, ht2⟩ => ⟨hA_sub_Ici htA, ht2⟩
        have h := measureReal_mono (μ := volume) hsub isCompact_Icc.measure_lt_top.ne
        rw [Real.volume_real_Icc_of_le (by linarith)] at h
        linarith
      linarith
  -- Compute `I = ∫ u in Ioi 0, exp (-u) * f u = volume.real (unionIntervals L)`.
  have hI_eq : IntegrableOn (fun u => Real.exp (-u) * f u) (Ioi 0) volume ∧
      ∫ u in Ioi 0, Real.exp (-u) * f u = volume.real (unionIntervals L) := by
    have hlist_int : ∀ M : List (ℝ × ℝ), IsIntervalList M → (∀ q ∈ M, 0 < q.1) →
        IntegrableOn (fun u => Real.exp (-u) * volume.real (unionIntervals M ∩ Icc 0 u))
          (Ioi 0) volume ∧
        ∫ u in Ioi 0, Real.exp (-u) * volume.real (unionIntervals M ∩ Icc 0 u) =
          (M.map (fun q => Real.exp (-q.1) - Real.exp (-q.2))).sum := by
      intro M hM hMpos
      induction M with
      | nil =>
        refine ⟨by simp [unionIntervals_nil], by simp [unionIntervals_nil]⟩
      | cons q rest ih =>
        rcases ih hM.tail (fun r hr => hMpos r (by simp [hr])) with ⟨hint_rest, heq_rest⟩
        rcases integral_exp_neg_mul_volume_Icc (hMpos q (by simp)) hM.head_le with
          ⟨hint_q, heq_q⟩
        have hadd_fn : ∀ u : ℝ,
            Real.exp (-u) * volume.real (unionIntervals (q :: rest) ∩ Icc 0 u) =
            Real.exp (-u) * volume.real (Icc q.1 q.2 ∩ Icc 0 u) +
            Real.exp (-u) * volume.real (unionIntervals rest ∩ Icc 0 u) := by
          intro u
          rw [unionIntervals_cons, union_inter_distrib_right]
          have hdisj : Disjoint (Icc q.1 q.2 ∩ Icc 0 u) (unionIntervals rest ∩ Icc 0 u) := by
            rw [Set.disjoint_left]
            rintro x ⟨⟨_, hx2⟩, _⟩ ⟨hxrest, _⟩
            simp only [unionIntervals, mem_iUnion, mem_Icc] at hxrest
            rcases hxrest with ⟨r, hr, hr1, _⟩
            linarith [hM.lt_of_cons_mem hr]
          have hmeas : MeasurableSet (unionIntervals rest ∩ Icc 0 u) :=
            (unionIntervals_isCompact rest).isClosed.measurableSet.inter measurableSet_Icc
          have hfin1 : volume (Icc q.1 q.2 ∩ Icc 0 u) ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
          have hfin2 : volume (unionIntervals rest ∩ Icc 0 u) ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono inter_subset_right) isCompact_Icc.measure_lt_top).ne
          rw [measureReal_union hdisj hmeas hfin1 hfin2, mul_add]
        refine ⟨(hint_q.add hint_rest).congr_fun (fun u _ => (hadd_fn u).symm) measurableSet_Ioi,
          ?_⟩
        rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => hadd_fn u),
          integral_add hint_q hint_rest, heq_q, heq_rest, List.map_cons, List.sum_cons]
    rcases hlist_int L_A hLA_il hLA_pos with ⟨hint_A, heq_A⟩
    refine ⟨hint_A, ?_⟩
    rw [heq_A, volume_real_unionIntervals hL]
    have hmap : L_A.map (fun q => Real.exp (-q.1) - Real.exp (-q.2)) =
        (L.map (fun p => p.2 - p.1)).reverse := by
      simp only [L_A, List.map_map, ← List.map_reverse]
      refine List.map_congr_left fun p hp => ?_
      have hpL := List.mem_reverse.mp hp
      have hp1 := (hL_Ioo p hpL).1
      have hp2 : 0 < p.2 := lt_of_lt_of_le hp1 (hL.le_of_mem hpL)
      simp only [Function.comp_apply, neg_neg, Real.exp_log hp2, Real.exp_log hp1]
    rw [hmap, List.sum_reverse]
  rcases hI_eq with ⟨hint_f, hI_val⟩
  -- Compute shifted integrals `∫_{Ioi 0} exp (-u) * f (u - δ)` and `∫_{Ioi 0} exp (-u) * f (u
  -- +
  -- δ)`.
  have hshift_minus :
      IntegrableOn (fun u => Real.exp (-u) * f (u - δ)) (Ioi 0) volume ∧
      ∫ u in Ioi 0, Real.exp (-u) * f (u - δ) =
        Real.exp (-δ) * volume.real (unionIntervals L) := by
    have heq_fn : ∀ u : ℝ, Real.exp (-u) * f (u - δ) =
        Real.exp (-δ) * (Real.exp (-(u - δ)) * f (u - δ)) := by
      intro u; rw [← mul_assoc, ← Real.exp_add]; ring_nf
    have hint_shifted : IntegrableOn (fun u => Real.exp (-(u - δ)) * f (u - δ)) (Ioi δ) volume :=
      by
      have h := integrableOn_comp_add_right_Ioi (a := δ) (c := -δ) (by simpa using hint_f)
      exact h.congr_fun (fun u _ => by simp [sub_eq_add_neg]) measurableSet_Ioi
    have hint_0δ : IntegrableOn (fun u => Real.exp (-(u - δ)) * f (u - δ)) (Ioc 0 δ) volume :=
      by
      have h0 : EqOn (fun u => Real.exp (-(u - δ)) * f (u - δ)) (fun _ => 0) (Ioc 0 δ) := by
        intro u hu; dsimp only; rw [hf_zero (u - δ) (by linarith [hu.2]), mul_zero]
      exact (integrableOn_zero (μ := volume) (s := Ioc 0 δ)).congr_fun h0.symm measurableSet_Ioc
    have hint_all : IntegrableOn (fun u => Real.exp (-(u - δ)) * f (u - δ)) (Ioi 0) volume := by
      rw [← Ioc_union_Ioi_eq_Ioi hδ_pos.le]
      exact hint_0δ.union hint_shifted
    refine ⟨IntegrableOn.congr_fun (hint_all.const_mul (Real.exp (-δ)))
      (fun u _ => (heq_fn u).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => heq_fn u), integral_const_mul,
      ← Ioc_union_Ioi_eq_Ioi hδ_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_0δ hint_shifted]
    have h0 : ∫ u in Ioc 0 δ, Real.exp (-(u - δ)) * f (u - δ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
        rw [hf_zero (u - δ) (by linarith [hu.2]), mul_zero]
    have hsub_int : ∫ u in Ioi δ, Real.exp (-(u - δ)) * f (u - δ) =
        ∫ v in Ioi 0, Real.exp (-v) * f v := by
      have h := setIntegral_comp_add_right_Ioi (fun v => Real.exp (-v) * f v) δ (-δ)
      simpa [sub_eq_add_neg] using h
    rw [h0, zero_add, hsub_int, hI_val]
  have hshift_plus :
      IntegrableOn (fun u => Real.exp (-u) * f (u + δ)) (Ioi 0) volume ∧
      ∫ u in Ioi 0, Real.exp (-u) * f (u + δ) = Real.exp δ * volume.real (unionIntervals L) :=
        by
    have heq_fn : ∀ u : ℝ, Real.exp (-u) * f (u + δ) =
        Real.exp δ * (Real.exp (-(u + δ)) * f (u + δ)) := by
      intro u; rw [← mul_assoc, ← Real.exp_add]; ring_nf
    have hint_Ioi_δ : IntegrableOn (fun v => Real.exp (-v) * f v) (Ioi δ) volume :=
      hint_f.mono_set (Ioi_subset_Ioi hδ_pos.le)
    have hint_shifted : IntegrableOn (fun u => Real.exp (-(u + δ)) * f (u + δ)) (Ioi 0) volume :=
      integrableOn_comp_add_right_Ioi (a := 0) (c := δ) (by simpa using hint_Ioi_δ)
    refine ⟨IntegrableOn.congr_fun (hint_shifted.const_mul (Real.exp δ))
      (fun u _ => (heq_fn u).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ => heq_fn u), integral_const_mul]
    have hadd_int : ∫ u in Ioi 0, Real.exp (-(u + δ)) * f (u + δ) =
        ∫ v in Ioi δ, Real.exp (-v) * f v := by
      have h := setIntegral_comp_add_right_Ioi (fun v => Real.exp (-v) * f v) 0 δ
      simpa using h
    have h0δ : ∫ v in Ioc 0 δ, Real.exp (-v) * f v = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun v hv => by
        rw [hf_zero v hv.2, mul_zero]
    have hint_0δ : IntegrableOn (fun v => Real.exp (-v) * f v) (Ioc 0 δ) volume :=
      hint_f.mono_set Ioc_subset_Ioi_self
    have hfull : ∫ v in Ioi 0, Real.exp (-v) * f v = ∫ v in Ioi δ, Real.exp (-v) * f v := by
      rw [← Ioc_union_Ioi_eq_Ioi hδ_pos.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_0δ hint_Ioi_δ,
        h0δ, zero_add]
    rw [hadd_int, ← hfull, hI_val]
  -- Combine via integral monotonicity!
  rcases hshift_minus with ⟨hint_m, heq_m⟩
  rcases hshift_plus with ⟨hint_p, heq_p⟩
  rcases integral_mul_exp_neg_Ioi with ⟨hint_rhs, heq_rhs⟩
  have hle_int :
      ∫ u in Ioi 0, (Real.exp (-u) * f (u - δ) + Real.exp (-u) * f u + Real.exp (-u) * f (u +
        δ)) ≤
      ∫ u in Ioi 0, u * Real.exp (-u) := by
    refine setIntegral_mono_on ((hint_m.add hint_f).add hint_p) hint_rhs measurableSet_Ioi ?_
    intro u hu
    have h1 := hf_key u (le_of_lt hu)
    have hexp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    nlinarith
  have hsplit_int1 :
      ∫ u in Ioi 0,
        ((Real.exp (-u) * f (u - δ) + Real.exp (-u) * f u) + Real.exp (-u) * f (u + δ)) =
      (∫ u in Ioi 0, (Real.exp (-u) * f (u - δ) + Real.exp (-u) * f u)) +
        ∫ u in Ioi 0, Real.exp (-u) * f (u + δ) :=
    integral_add (hint_m.add hint_f) hint_p
  have hsplit_int2 :
      ∫ u in Ioi 0, (Real.exp (-u) * f (u - δ) + Real.exp (-u) * f u) =
      (∫ u in Ioi 0, Real.exp (-u) * f (u - δ)) + ∫ u in Ioi 0, Real.exp (-u) * f u :=
    integral_add hint_m hint_f
  rw [hsplit_int1, hsplit_int2, heq_m, hI_val, heq_p, heq_rhs] at hle_int
  have hcosh : 2 ≤ Real.exp (-δ) + Real.exp δ := by
    have hsq : 0 ≤ (Real.exp (δ / 2) - Real.exp (-(δ / 2))) ^ 2 := sq_nonneg _
    have h1 : Real.exp (δ / 2) * Real.exp (δ / 2) = Real.exp δ := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(δ / 2)) * Real.exp (-(δ / 2)) = Real.exp (-δ) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (δ / 2) * Real.exp (-(δ / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hvol_pos : 0 < volume.real (unionIntervals L) := by linarith
  nlinarith

end FormalConjecturesProofs.Green3
