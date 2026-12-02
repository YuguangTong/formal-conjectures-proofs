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

public import FormalConjecturesProofs.EuclideanRamseyCircle.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Euclidean Ramsey Theorem for Five Points on a Circle — Proof (Sections 5–6)

This file formalizes the Ramsey path criterion (Section 5), the coordinate-permutation
reduction to equal path endpoints (Section 6), and the final assembly of
`at_most_five_circle_points_ramsey`.
-/

@[expose] public section

open Filter Set Topology

namespace FormalConjecturesProofs.EuclideanRamseyCircle

/-! ## Section 0: Ambient infinite-dimensional Euclidean space `EInf` -/

/-- Ambient finitely-supported real sequences, serving as `ℝ^(ℕ)`. -/
abbrev EInf := ℕ →₀ ℝ

/-- Squared Euclidean distance on `EInf`. -/
noncomputable def sqDist (x y : EInf) : ℝ :=
  (x - y).sum fun _ t => t ^ 2

lemma sqDist_eq_sum (x y : EInf) (F : Finset ℕ) (hF : (x - y).support ⊆ F) :
    sqDist x y = ∑ n ∈ F, (x n - y n) ^ 2 := by
  rw [sqDist, Finsupp.sum]
  have hcongr : ∑ n ∈ (x - y).support, ((x - y) n) ^ 2 =
      ∑ n ∈ (x - y).support, (x n - y n) ^ 2 :=
    Finset.sum_congr rfl fun n _ => by simp [Finsupp.sub_apply]
  rw [hcongr]
  refine Finset.sum_subset hF fun n _ hn => ?_
  rw [Finsupp.notMem_support_iff, Finsupp.sub_apply] at hn
  simp [hn]

lemma sqDist_nonneg (x y : EInf) : 0 ≤ sqDist x y := by
  rw [sqDist, Finsupp.sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqDist_self (x : EInf) : sqDist x x = 0 := by
  simp [sqDist]

lemma sqDist_comm (x y : EInf) : sqDist x y = sqDist y x := by
  have hsub : (y - x).support ⊆ (x - y).support := by
    intro n hn
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero] at hn ⊢
    exact hn.symm
  rw [sqDist_eq_sum x y (x - y).support Subset.rfl,
      sqDist_eq_sum y x (x - y).support hsub]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

lemma sqDist_add_right (x y z : EInf) : sqDist (x + z) (y + z) = sqDist x y := by
  simp [sqDist]

lemma sqDist_smul (c : ℝ) (x y : EInf) : sqDist (c • x) (c • y) = c ^ 2 * sqDist x y := by
  let F := (x - y).support ∪ (c • x - c • y).support
  rw [sqDist_eq_sum (c • x) (c • y) F Finset.subset_union_right,
      sqDist_eq_sum x y F Finset.subset_union_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Embed `Fin ℓ → ℝ` into `EInf` in coordinates `0, ..., ℓ - 1`. -/
noncomputable def embed {ℓ : ℕ} (v : Fin ℓ → ℝ) : EInf :=
  ∑ m : Fin ℓ, Finsupp.single (m : ℕ) (v m)

lemma embed_apply {ℓ : ℕ} (v : Fin ℓ → ℝ) (n : ℕ) :
    embed v n = if h : n < ℓ then v ⟨n, h⟩ else 0 := by
  classical
  rw [embed, Finsupp.finsetSum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      have hne : n ≠ (b : ℕ) := fun h' => hb (Fin.ext h'.symm)
      exact Finsupp.single_eq_of_ne hne
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : n ≠ (b : ℕ) := fun h' => h (h' ▸ b.isLt)
    exact Finsupp.single_eq_of_ne hne

lemma sqDist_embed {ℓ : ℕ} (u v : Fin ℓ → ℝ) :
    sqDist (embed u) (embed v) = ∑ m : Fin ℓ, (u m - v m) ^ 2 := by
  have hsupp : (embed u - embed v).support ⊆ Finset.range ℓ := by
    intro n hn
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, embed_apply, embed_apply] at hn
    by_contra h
    rw [Finset.mem_range, not_lt] at h
    have hlt : ¬ n < ℓ := not_lt.mpr h
    simp [hlt] at hn
  rw [sqDist_eq_sum (embed u) (embed v) (Finset.range ℓ) hsupp]
  rw [← Fin.sum_univ_eq_sum_range (fun n => (embed u n - embed v n) ^ 2) ℓ]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [embed_apply, m.isLt]

/-- Project `EInf` to `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def toEuclid (D : ℕ) (x : EInf) : EuclideanSpace ℝ (Fin D) :=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun i => x i)

lemma dist_toEuclid_sq (D : ℕ) (x y : EInf)
    (hx : ∀ n ∈ x.support, n < D) (hy : ∀ n ∈ y.support, n < D) :
    dist (toEuclid D x) (toEuclid D y) ^ 2 = sqDist x y := by
  rw [EuclideanSpace.dist_sq_eq]
  have hsub : (x - y).support ⊆ Finset.range D := by
    intro n hn
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp (Finsupp.support_sub hn) with h | h
    · exact hx n h
    · exact hy n h
  rw [sqDist_eq_sum x y (Finset.range D) hsub]
  rw [← Fin.sum_univ_eq_sum_range (fun n => (x n - y n) ^ 2) D]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toEuclid, Real.dist_eq, sq_abs]

/-- Disjoint coordinate block `j` in `EInf` via `Nat.pair`. -/
noncomputable def block (j : ℕ) (x : EInf) : EInf :=
  x.mapDomain (Nat.pair j)

lemma block_sub (j : ℕ) (x y : EInf) : block j (x - y) = block j x - block j y :=
  (Finsupp.mapDomain.addMonoidHom (Nat.pair j)).map_sub x y

lemma sqDist_block (j : ℕ) (x y : EInf) : sqDist (block j x) (block j y) = sqDist x y := by
  have hinj : Function.Injective (Nat.pair j) := fun a b h => (Nat.pair_eq_pair.mp h).2
  rw [sqDist, sqDist, ← block_sub, block]
  exact Finsupp.sum_mapDomain_index_inj hinj

lemma sqDist_disjoint_add {x₁ y₁ x₂ y₂ : EInf}
    (h : Disjoint (x₁ - y₁).support (x₂ - y₂).support) :
    sqDist (x₁ + x₂) (y₁ + y₂) = sqDist x₁ y₁ + sqDist x₂ y₂ := by
  have h1 : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by abel
  rw [sqDist, sqDist, sqDist, h1]
  rw [Finsupp.sum_add_index_of_disjoint h]

lemma support_block_subset (j : ℕ) (x : EInf) :
    ∀ n ∈ (block j x).support, (Nat.unpair n).1 = j := by
  intro n hn
  have h := Finsupp.mapDomain_support hn
  rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
  simp [Nat.unpair_pair]

/-- Evaluate a list of points in `EInf` into disjoint coordinate blocks (indexed from the right). -/
noncomputable def vec : List EInf → EInf
  | [] => 0
  | z :: zs => block zs.length z + vec zs

lemma support_vec_lt : ∀ (zs : List EInf) (n : ℕ),
    n ∈ (vec zs).support → (Nat.unpair n).1 < zs.length
  | [], n, hn => by simp [vec] at hn
  | z :: zs, n, hn => by
    simp only [vec, List.length_cons] at hn ⊢
    rcases Finset.mem_union.mp (Finsupp.support_add hn) with h | h
    · have := support_block_subset zs.length z n h
      omega
    · exact Nat.lt_succ_of_lt (support_vec_lt zs n h)

lemma sqDist_vec_cons {z₁ z₂ : EInf} {y₁ y₂ : List EInf}
    (hlen : y₁.length = y₂.length) :
    sqDist (vec (z₁ :: y₁)) (vec (z₂ :: y₂)) =
      sqDist z₁ z₂ + sqDist (vec y₁) (vec y₂) := by
  simp only [vec, hlen]
  have hdisj : Disjoint (block y₂.length z₁ - block y₂.length z₂).support
      (vec y₁ - vec y₂).support := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [← block_sub] at hn₁
    have h1 := support_block_subset y₂.length (z₁ - z₂) n hn₁
    rcases Finset.mem_union.mp (Finsupp.support_sub hn₂) with h | h
    · have := support_vec_lt y₁ n h
      omega
    · have := support_vec_lt y₂ n h
      omega
  rw [sqDist_disjoint_add hdisj, sqDist_block]

lemma sqDist_vec_append (x : List EInf) {y₁ y₂ : List EInf} (hlen : y₁.length = y₂.length) :
    sqDist (vec (x ++ y₁)) (vec (x ++ y₂)) = sqDist (vec y₁) (vec y₂) := by
  induction x with
  | nil => rfl
  | cons z xs ih =>
    simp only [List.cons_append]
    have hlen' : (xs ++ y₁).length = (xs ++ y₂).length := by simp [hlen]
    rw [sqDist_vec_cons hlen', sqDist_self, zero_add, ih]

/-! ## Section 5: Path Criterion (Prop 5.1, Lemmas 5.2–5.5) -/

/-- `b` is a scaled congruent copy of `a` with squared-scale `u ≥ 0`. -/
def IsScaledCopy {s : ℕ} (a : Fin s → EInf) (u : ℝ) (b : Fin s → EInf) : Prop :=
  0 ≤ u ∧ ∀ i j, sqDist (b i) (b j) = u * sqDist (a i) (a j)

/-- Free group on `EInf`. -/
abbrev FreeE := FreeGroup EInf

/-- `HasPath a w g` means `g : Fin s → FreeE` is the endpoint of a path of weight `w`
built from diagonal factors (weight `0`) and scaled copies of `a`. -/
inductive HasPath {s : ℕ} (a : Fin s → EInf) : ℝ → (Fin s → FreeE) → Prop
  | diag (k : FreeE) : HasPath a 0 (fun _ => k)
  | copy (u : ℝ) (b : Fin s → EInf) (hb : IsScaledCopy a u b) :
      HasPath a u (fun i => FreeGroup.of (b i))
  | mul {w₁ w₂ : ℝ} {g₁ g₂ : Fin s → FreeE} :
      HasPath a w₁ g₁ → HasPath a w₂ g₂ → HasPath a (w₁ + w₂) (g₁ * g₂)

lemma HasPath.weight_nonneg {s : ℕ} {a : Fin s → EInf} {w : ℝ} {g : Fin s → FreeE}
    (h : HasPath a w g) : 0 ≤ w := by
  induction h with
  | diag _ => exact le_refl 0
  | copy _ _ hb => exact hb.1
  | mul _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂

lemma HasPath.scale {s : ℕ} {a : Fin s → EInf} {w : ℝ} {g : Fin s → FreeE}
    (c : ℝ) (h : HasPath a w g) :
    HasPath a (c ^ 2 * w) (fun i => FreeGroup.map (fun z => c • z) (g i)) := by
  induction h with
  | diag k =>
    simpa using HasPath.diag (a := a) (FreeGroup.map (fun z => c • z) k)
  | copy u b hb =>
    have hb' : IsScaledCopy a (c ^ 2 * u) (fun i => c • b i) := by
      refine ⟨mul_nonneg (sq_nonneg c) hb.1, fun i j => ?_⟩
      rw [sqDist_smul, hb.2 i j, mul_assoc]
    simpa [FreeGroup.map.of] using HasPath.copy (c ^ 2 * u) (fun i => c • b i) hb'
  | @mul w₁ w₂ g₁ g₂ _ _ ih₁ ih₂ =>
    have hmul : (fun i => FreeGroup.map (fun z => c • z) ((g₁ * g₂) i)) =
        (fun i => FreeGroup.map (fun z => c • z) (g₁ i)) *
        (fun i => FreeGroup.map (fun z => c • z) (g₂ i)) := by
      ext i
      simp [Pi.mul_apply, map_mul]
    rw [mul_add, hmul]
    exact HasPath.mul ih₁ ih₂

/-- **Lemma 5.2 (Compactness)**: Ramsey property in `EInf` implies Ramsey property in some
finite-dimensional `EuclideanSpace ℝ (Fin D)` (`D ≥ 1`). -/
lemma compactness_reduce_to_EInf {s : ℕ} (a : Fin s → EInf) (colors : ℕ)
    (hInf : ∀ c : EInf → Fin colors, ∃ b : Fin s → EInf,
      (∀ i j, sqDist (b i) (b j) = sqDist (a i) (a j)) ∧ ∃ k, ∀ i, c (b i) = k) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ c : EuclideanSpace ℝ (Fin D) → Fin colors,
      ∃ b : Fin s → EuclideanSpace ℝ (Fin D),
        (∀ i j, dist (b i) (b j) ^ 2 = sqDist (a i) (a j)) ∧ ∃ k, ∀ i, c (b i) = k := by
  by_contra hno
  push Not at hno
  let _ : TopologicalSpace (Fin colors) := ⊥
  have _ : DiscreteTopology (Fin colors) := ⟨rfl⟩
  let S : ℕ → Set (EInf → Fin colors) := fun D =>
    {f | ∀ b : Fin s → EInf, (∀ i, ∀ n ∈ (b i).support, n < D + 1) →
      (∀ i j, sqDist (b i) (b j) = sqDist (a i) (a j)) → ¬ ∃ k, ∀ i, f (b i) = k}
  have hS_closed : ∀ D, IsClosed (S D) := by
    intro D
    have hEq : S D = ⋂ (b : {b : Fin s → EInf //
        (∀ i, ∀ n ∈ (b i).support, n < D + 1) ∧
        (∀ i j, sqDist (b i) (b j) = sqDist (a i) (a j))}),
        {f : EInf → Fin colors | ¬ ∃ k, ∀ i, f (b.1 i) = k} := by
      ext f
      simp [S]
    rw [hEq]
    refine isClosed_iInter fun b => ?_
    have hEq' : {f : EInf → Fin colors | ¬ ∃ k, ∀ i, f (b.1 i) = k} =
        (⋃ k : Fin colors,
          ⋂ i : Fin s, (fun f : EInf → Fin colors => f (b.1 i)) ⁻¹' {k})ᶜ := by
      ext f
      simp
    rw [hEq', isClosed_compl_iff]
    refine isOpen_iUnion fun k => isOpen_iInter_of_finite fun i => ?_
    exact (isOpen_discrete ({k} : Set (Fin colors))).preimage (continuous_apply (b.1 i))
  have hS_nonempty : ∀ D, (S D).Nonempty := by
    intro D
    obtain ⟨c, hc⟩ := hno (D + 1) (Nat.succ_pos D)
    refine ⟨fun x => c (toEuclid (D + 1) x), fun b hb hdist ⟨k, hk⟩ => ?_⟩
    obtain ⟨i, hi⟩ := hc (fun i => toEuclid (D + 1) (b i)) (fun i j => by
      rw [dist_toEuclid_sq (D + 1) (b i) (b j) (hb i) (hb j), hdist i j]) k
    exact hi (hk i)
  have hS_anti : Antitone S := by
    intro D₁ D₂ hle f hf b hb hdist
    exact hf b (fun i n hn => lt_of_lt_of_le (hb i n hn) (Nat.add_le_add_right hle 1)) hdist
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (t := S) (fun D => hS_anti (Nat.le_succ D)) hS_nonempty
    (hS_closed 0).isCompact hS_closed
  obtain ⟨b, hdist, hk⟩ := hInf f
  let D := (Finset.univ.biUnion fun i => (b i).support).sup id
  have hfD : f ∈ S D := Set.mem_iInter.mp hf D
  refine hfD b (fun i n hn => ?_) hdist hk
  have hmem : n ∈ Finset.univ.biUnion fun j => (b j).support :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hn⟩
  have hle : n ≤ D := Finset.le_sup (f := id) hmem
  omega

/-- Auxiliary telescoping sum on `Finset.Ico`. -/
lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (f r - f (r + 1)) = f a - f b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero h
    subst ha
    simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hab : a ≤ b := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hab, ih hab]
      ring

/-- **Lemma 5.3 (Harmonic weights)**: Given a single tuple `g` with two paths of weights `wP > 0`
and `wQ < wP / N` (`N ≥ 1`), construct a single tuple `h` that has paths of weight `1 / t` for
every `1 ≤ t ≤ N`. -/
lemma exists_harmonic_paths {s : ℕ} (a : Fin s → EInf) {N : ℕ} (hN : 1 ≤ N)
    {g : Fin s → FreeE} {wP wQ : ℝ} (hwP : 0 < wP) (hP : HasPath a wP g)
    (hQ : HasPath a wQ g) (hratio : wQ < wP / N) :
    ∃ h : Fin s → FreeE, ∀ t : ℕ, 1 ≤ t → t ≤ N → HasPath a (1 / (t : ℝ)) h := by
  have hwQ : 0 ≤ wQ := hQ.weight_nonneg
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  set ρ : ℝ := wQ / wP
  have hρ_lt : ρ < 1 / (N : ℝ) := by
    rw [div_lt_div_iff₀ hwP hNpos, one_mul]
    have := (lt_div_iff₀ hNpos).mp hratio
    linarith
  have h1_le_N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hρ_lt_one : ρ < 1 := lt_of_lt_of_le hρ_lt (div_le_one_of_le₀ h1_le_N hNpos.le)
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt_one
  let α : ℕ → ℝ := fun r => if r < N then (1 / ((r + 1 : ℕ) : ℝ) - ρ) / (1 - ρ) else 0
  have hα_nonneg : ∀ r, 0 ≤ α r := by
    intro r
    simp only [α]
    split_ifs with hr
    · refine div_nonneg (sub_nonneg.mpr ?_) h1mρ.le
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr
      have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      exact le_trans hρ_lt.le (one_div_le_one_div_of_le hrpos hr1)
    · exact le_refl 0
  have hα_anti : ∀ r, α (r + 1) ≤ α r := by
    intro r
    by_cases h1 : r + 1 < N
    · have h2 : r < N := Nat.lt_of_succ_lt h1
      simp only [α, h1, h2, ↓reduceIte]
      refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ ρ) h1mρ.le
      have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hle : ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact one_div_le_one_div_of_le hrpos hle
    · simp only [α, h1, ↓reduceIte]
      exact hα_nonneg r
  let c : ℕ → ℝ := fun r => α r - α (r + 1)
  have hc_nonneg : ∀ r, 0 ≤ c r := fun r => sub_nonneg.mpr (hα_anti r)
  let factor : ℕ → Fin s → FreeE := fun r i =>
    FreeGroup.map (fun z => Real.sqrt (c r / wP) • z) (g i)
  have hfactorP : ∀ r, HasPath a (c r) (factor r) := by
    intro r
    have hsc := hP.scale (Real.sqrt (c r / wP))
    have hsq : Real.sqrt (c r / wP) ^ 2 * wP = c r := by
      rw [Real.sq_sqrt (div_nonneg (hc_nonneg r) hwP.le), div_mul_cancel₀ _ hwP.ne']
    simpa [factor, hsq] using hsc
  have hfactorQ : ∀ r, HasPath a (c r * ρ) (factor r) := by
    intro r
    have hsc := hQ.scale (Real.sqrt (c r / wP))
    have hsq : Real.sqrt (c r / wP) ^ 2 * wQ = c r * ρ := by
      rw [Real.sq_sqrt (div_nonneg (hc_nonneg r) hwP.le)]
      simp only [ρ]
      ring
    simpa [factor, hsq] using hsc
  let prodUpTo : ℕ → Fin s → FreeE := fun m =>
    (List.range m).foldl (fun acc r => acc * factor r) 1
  have hprod_zero : prodUpTo 0 = fun _ => 1 := rfl
  have hprod_succ : ∀ m, prodUpTo (m + 1) = prodUpTo m * factor m := fun m => by
    simp [prodUpTo, List.range_succ]
  refine ⟨prodUpTo N, fun t ht1 htN => ?_⟩
  have hbuild : ∀ m, HasPath a
      (∑ r ∈ Finset.range m, if t - 1 ≤ r then c r else c r * ρ) (prodUpTo m) := by
    intro m
    induction m with
    | zero =>
      simpa [hprod_zero] using HasPath.diag (a := a) 1
    | succ r ih =>
      rw [Finset.sum_range_succ, hprod_succ]
      split_ifs with htr
      · exact HasPath.mul ih (hfactorP r)
      · exact HasPath.mul ih (hfactorQ r)
  have hsum :
      (∑ r ∈ Finset.range N, if t - 1 ≤ r then c r else c r * ρ) = 1 / (t : ℝ) := by
    have hsplit : ∀ r ∈ Finset.range N,
        (if t - 1 ≤ r then c r else c r * ρ) =
          c r * ρ + (1 - ρ) * (if t - 1 ≤ r then c r else 0) := by
      intro r _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have htel1 : ∑ r ∈ Finset.range N, c r = α 0 - α N := by
      rw [← Nat.Ico_zero_eq_range]
      exact sum_Ico_sub_succ α (Nat.zero_le N)
    have hα0 : α 0 = 1 := by
      have h0N : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
      simp only [α, h0N, ↓reduceIte, zero_add, Nat.cast_one, div_one]
      exact div_self h1mρ.ne'
    have hαN : α N = 0 := by simp [α]
    have htel2 :
        ∑ r ∈ Finset.range N, (if t - 1 ≤ r then c r else 0) = α (t - 1) - α N := by
      have hlt : t - 1 ≤ N := Nat.le_trans (Nat.sub_le t 1) htN
      rw [← Finset.sum_range_add_sum_Ico _ hlt]
      have hzero : ∑ r ∈ Finset.range (t - 1), (if t - 1 ≤ r then c r else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          rw [Finset.mem_range] at hr
          simp [not_le.mpr hr]
      have hico : ∑ r ∈ Finset.Ico (t - 1) N, (if t - 1 ≤ r then c r else 0) =
          ∑ r ∈ Finset.Ico (t - 1) N, (α r - α (r + 1)) :=
        Finset.sum_congr rfl fun r hr => by
          rw [Finset.mem_Ico] at hr
          simp [hr.1, c]
      rw [hzero, zero_add, hico, sum_Ico_sub_succ α hlt]
    have ht_lt : t - 1 < N := by omega
    have ht_eq : (t - 1 + 1 : ℕ) = t := Nat.sub_add_cancel ht1
    rw [htel1, htel2, hα0, hαN, sub_zero, sub_zero]
    simp only [α, ht_lt, ↓reduceIte, ht_eq]
    rw [mul_div_cancel₀ _ h1mρ.ne']
    ring
  rw [← hsum]
  exact hbuild N

/-! ### Lemma 5.4: Corner group in `β(List EInf)` -/

/-- Stone-Čech compactification of `List EInf`. -/
abbrev BetaList := Ultrafilter (List EInf)

/-- Semigroup multiplication on `Ultrafilter (List EInf)` extending list concatenation. -/
noncomputable def uMul (u v : BetaList) : BetaList :=
  u.bind fun x => v.map (x ++ ·)

lemma mem_uMul_iff (u v : BetaList) (A : Set (List EInf)) :
    A ∈ uMul u v ↔ {x : List EInf | {y : List EInf | x ++ y ∈ A} ∈ v} ∈ u :=
  Iff.rfl

lemma uMul_assoc (u v w : BetaList) : uMul (uMul u v) w = uMul u (uMul v w) := by
  ext A
  simp only [mem_uMul_iff]
  have h1 : ∀ x : List EInf,
      {y : List EInf | {t : List EInf | (x ++ y) ++ t ∈ A} ∈ w} =
      {y : List EInf | {t : List EInf | x ++ (y ++ t) ∈ A} ∈ w} := fun x => by
    ext y
    simp only [Set.mem_ofPred_eq, List.append_assoc]
  have h2 : {x : List EInf | {y : List EInf | {t : List EInf | (x ++ y) ++ t ∈ A} ∈ w} ∈ v} =
      {x : List EInf | {y : List EInf | {t : List EInf | x ++ (y ++ t) ∈ A} ∈ w} ∈ v} := by
    ext x
    simp only [Set.mem_ofPred_eq, h1 x]
  exact (congrArg (· ∈ u) h2).to_iff

lemma uMul_pure_left (x : List EInf) (v : BetaList) : uMul (pure x) v = v.map (x ++ ·) := by
  ext A
  simp only [mem_uMul_iff, Ultrafilter.mem_pure, Ultrafilter.mem_map]
  rfl

lemma uMul_pure_nil_right (u : BetaList) : uMul u (pure []) = u := by
  ext A
  simp [mem_uMul_iff]

lemma continuous_uMul_left (v : BetaList) : Continuous (fun u : BetaList => uMul u v) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨A, rfl⟩
  exact ultrafilter_isOpen_basic {x : List EInf | {y : List EInf | x ++ y ∈ A} ∈ v}

/-- Every nonempty closed subsemigroup of `BetaList` contains an idempotent (Ellis–Numakura). -/
lemma exists_idempotent_of_closed_subsemigroup (T : Set BetaList) (hTne : T.Nonempty)
    (hTcl : IsClosed T) (hTmul : ∀ x ∈ T, ∀ y ∈ T, uMul x y ∈ T) :
    ∃ p ∈ T, uMul p p = p := by
  let 𝒮 : Set (Set BetaList) :=
    {K | K.Nonempty ∧ IsClosed K ∧ K ⊆ T ∧ ∀ x ∈ K, ∀ y ∈ K, uMul x y ∈ K}
  have hTmem : T ∈ 𝒮 := ⟨hTne, hTcl, Subset.rfl, hTmul⟩
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ 𝒮, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hch hcne
    refine ⟨⋂ K ∈ c, K, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.biInter_subset_of_mem hs⟩
    · have _ : Nonempty c := hcne.to_subtype
      have hdir : Directed (· ⊇ ·) (fun s : c => (s : Set BetaList)) := by
        intro s₁ s₂
        rcases hch.total s₁.2 s₂.2 with h | h
        · exact ⟨s₁, Subset.rfl, h⟩
        · exact ⟨s₂, h, Subset.rfl⟩
      have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c => (s : Set BetaList)) hdir (fun s => (hc s.2).1)
        (fun s => (hc s.2).2.1.isCompact) (fun s => (hc s.2).2.1)
      simpa [Set.iInter_subtype] using hne
    · exact isClosed_biInter fun K hK => (hc hK).2.1
    · obtain ⟨K, hK⟩ := hcne
      exact (Set.biInter_subset_of_mem hK).trans (hc hK).2.2.1
    · intro x hx y hy
      rw [Set.mem_iInter₂] at hx hy ⊢
      intro K hK
      exact (hc hK).2.2.2 x (hx K hK) y (hy K hK)
  obtain ⟨K, _, hKmin⟩ := zorn_superset_nonempty 𝒮 hchain T hTmem
  have hK : K ∈ 𝒮 := hKmin.prop
  obtain ⟨p, hpK⟩ := hK.1
  let K₁ : Set BetaList := (fun u => uMul u p) '' K
  have hK₁_mem : K₁ ∈ 𝒮 := by
    refine ⟨⟨uMul p p, p, hpK, rfl⟩,
      (hK.2.1.isCompact.image (continuous_uMul_left p)).isClosed, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hK.2.2.1 (hK.2.2.2 x hx p hpK)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine ⟨uMul (uMul x p) y, hK.2.2.2 (uMul x p) (hK.2.2.2 x hx p hpK) y hy, ?_⟩
      simp [uMul_assoc]
  have hK₁_sub : K₁ ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩
    exact hK.2.2.2 x hx p hpK
  have hK₁_eq : K₁ = K := hKmin.eq_of_subset hK₁_mem hK₁_sub
  have hp_in_K₁ : p ∈ K₁ := hK₁_eq.symm ▸ hpK
  obtain ⟨x₀, hx₀K, hx₀p⟩ := hp_in_K₁
  let K₂ : Set BetaList := {x ∈ K | uMul x p = p}
  have hK₂_mem : K₂ ∈ 𝒮 := by
    refine ⟨⟨x₀, hx₀K, hx₀p⟩, ?_, fun x hx => hK.2.2.1 hx.1, ?_⟩
    · have hEq : K₂ = K ∩ (fun u => uMul u p) ⁻¹' {p} := rfl
      rw [hEq]
      exact hK.2.1.inter (isClosed_singleton.preimage (continuous_uMul_left p))
    · intro x hx y hy
      exact ⟨hK.2.2.2 x hx.1 y hy.1, by rw [uMul_assoc, hy.2, hx.2]⟩
  have hK₂_eq : K₂ = K := hKmin.eq_of_subset hK₂_mem (fun _ hx => hx.1)
  have hp_in_K₂ : p ∈ K₂ := hK₂_eq.symm ▸ hpK
  exact ⟨p, hK.2.2.1 hpK, hp_in_K₂.2⟩

/-- Minimal closed left ideal data in `BetaList`. -/
structure MinIdealData where
  L : Set BetaList
  p : BetaList
  isClosed_L : IsClosed L
  isLeftIdeal : ∀ u, ∀ x ∈ L, uMul u x ∈ L
  isMin : ∀ L' : Set BetaList, L'.Nonempty → IsClosed L' →
    (∀ u, ∀ x ∈ L', uMul u x ∈ L') → L' ⊆ L → L' = L
  p_mem : p ∈ L
  p_idem : uMul p p = p

lemma exists_minIdealData : Nonempty MinIdealData := by
  let ℒ : Set (Set BetaList) :=
    {L | L.Nonempty ∧ IsClosed L ∧ ∀ u : BetaList, ∀ x ∈ L, uMul u x ∈ L}
  have huniv : (Set.univ : Set BetaList) ∈ ℒ :=
    ⟨⟨pure [], Set.mem_univ _⟩, isClosed_univ, fun _ _ _ => Set.mem_univ _⟩
  have hchain : ∀ c ⊆ ℒ, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ ℒ, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hch hcne
    refine ⟨⋂ L ∈ c, L, ⟨?_, ?_, ?_⟩, fun s hs => Set.biInter_subset_of_mem hs⟩
    · have _ : Nonempty c := hcne.to_subtype
      have hdir : Directed (· ⊇ ·) (fun s : c => (s : Set BetaList)) := by
        intro s₁ s₂
        rcases hch.total s₁.2 s₂.2 with h | h
        · exact ⟨s₁, Subset.rfl, h⟩
        · exact ⟨s₂, h, Subset.rfl⟩
      have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c => (s : Set BetaList)) hdir (fun s => (hc s.2).1)
        (fun s => (hc s.2).2.1.isCompact) (fun s => (hc s.2).2.1)
      simpa [Set.iInter_subtype] using hne
    · exact isClosed_biInter fun L hL => (hc hL).2.1
    · intro u x hx
      rw [Set.mem_iInter₂] at hx ⊢
      intro L hL
      exact (hc hL).2.2 u x (hx L hL)
  obtain ⟨L, _, hLmin⟩ := zorn_superset_nonempty ℒ hchain Set.univ huniv
  have hL : L ∈ ℒ := hLmin.prop
  obtain ⟨p, hpL, hpp⟩ := exists_idempotent_of_closed_subsemigroup L hL.1 hL.2.1
    (fun x _ y hy => hL.2.2 x y hy)
  exact ⟨⟨L, p, hL.2.1, hL.2.2,
    fun L' hne hcl hid hsub => hLmin.eq_of_subset ⟨hne, hcl, hid⟩ hsub, hpL, hpp⟩⟩

/-- Corner group `p (βS) p` for a minimal left ideal `d.L` and idempotent `d.p`. -/
structure CornerElem (d : MinIdealData) where
  val : BetaList
  mem_L : val ∈ d.L
  left_id : uMul d.p val = val
  right_id : uMul val d.p = val

lemma CornerElem.ext {d : MinIdealData} {a b : CornerElem d} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

noncomputable instance (d : MinIdealData) : Mul (CornerElem d) where
  mul a b := ⟨uMul a.val b.val, d.isLeftIdeal a.val b.val b.mem_L,
    by rw [← uMul_assoc, a.left_id], by rw [uMul_assoc, b.right_id]⟩

noncomputable instance (d : MinIdealData) : One (CornerElem d) where
  one := ⟨d.p, d.p_mem, d.p_idem, d.p_idem⟩

lemma CornerElem.mul_val {d : MinIdealData} (a b : CornerElem d) :
    (a * b).val = uMul a.val b.val := rfl

lemma CornerElem.one_val (d : MinIdealData) : (1 : CornerElem d).val = d.p := rfl

lemma CornerElem.exists_left_inv {d : MinIdealData} (a : CornerElem d) :
    ∃ b : CornerElem d, b * a = 1 := by
  let L' : Set BetaList := (fun u => uMul u a.val) '' Set.univ
  have hL'_ne : L'.Nonempty := ⟨uMul d.p a.val, d.p, Set.mem_univ d.p, rfl⟩
  have hL'_cl : IsClosed L' := (isCompact_univ.image (continuous_uMul_left a.val)).isClosed
  have hL'_id : ∀ u, ∀ x ∈ L', uMul u x ∈ L' := by
    rintro u _ ⟨y, _, rfl⟩
    exact ⟨uMul u y, Set.mem_univ _, uMul_assoc u y a.val⟩
  have hL'_sub : L' ⊆ d.L := by
    rintro _ ⟨y, _, rfl⟩
    exact d.isLeftIdeal y a.val a.mem_L
  have hL'_eq : L' = d.L := d.isMin L' hL'_ne hL'_cl hL'_id hL'_sub
  have hp_in : d.p ∈ L' := hL'_eq.symm ▸ d.p_mem
  obtain ⟨y, _, hy⟩ := hp_in
  let b : CornerElem d :=
    ⟨uMul d.p (uMul y d.p), d.isLeftIdeal d.p (uMul y d.p) (d.isLeftIdeal y d.p d.p_mem),
      by rw [← uMul_assoc, d.p_idem], by rw [uMul_assoc, uMul_assoc, d.p_idem]⟩
  refine ⟨b, CornerElem.ext ?_⟩
  change uMul (uMul d.p (uMul y d.p)) a.val = d.p
  have hy' : uMul y a.val = d.p := hy
  rw [uMul_assoc, uMul_assoc, a.left_id, hy', d.p_idem]

noncomputable instance (d : MinIdealData) : Inv (CornerElem d) where
  inv a := Classical.choose (CornerElem.exists_left_inv a)

noncomputable instance (d : MinIdealData) : Group (CornerElem d) where
  mul_assoc a b c := CornerElem.ext (uMul_assoc a.val b.val c.val)
  one_mul a := CornerElem.ext a.left_id
  mul_one a := CornerElem.ext a.right_id
  inv_mul_cancel a := Classical.choose_spec (CornerElem.exists_left_inv a)

/-- Homomorphism `FreeE →* CornerElem d` sending `x ↦ p * [x] * p`. -/
noncomputable def cornerHom (d : MinIdealData) : FreeE →* CornerElem d :=
  FreeGroup.lift fun x =>
    ⟨uMul d.p (uMul (pure [x]) d.p), d.isLeftIdeal d.p _ (d.isLeftIdeal _ d.p d.p_mem),
      by rw [← uMul_assoc, d.p_idem], by rw [uMul_assoc, uMul_assoc, d.p_idem]⟩

lemma cornerHom_of (d : MinIdealData) (x : EInf) :
    (cornerHom d (FreeGroup.of x)).val = uMul d.p (uMul (pure [x]) d.p) := by
  simp [cornerHom]

/-! ### Lemma 5.5: Simultaneous realization of column lists -/

/-- A column in the ultrafilter realization: either a common ultrafilter `u` (weight `0`)
or a principal singleton `[b i]` from a scaled copy `b` of `a` (weight `w`). -/
inductive RealizeCol {s : ℕ} (a : Fin s → EInf)
  | common (u : BetaList)
  | copy (w : ℝ) (b : Fin s → EInf) (hb : IsScaledCopy a w b)

/-- Total weight of a list of realization columns. -/
noncomputable def RealizeCol.weight {s : ℕ} {a : Fin s → EInf} : List (RealizeCol a) → ℝ
  | [] => 0
  | .common _ :: cs => RealizeCol.weight cs
  | .copy w _ _ :: cs => w + RealizeCol.weight cs

/-- Product ultrafilter in `BetaList` for coordinate `i` along a list of columns. -/
noncomputable def RealizeCol.eval {s : ℕ} {a : Fin s → EInf} :
    List (RealizeCol a) → Fin s → BetaList
  | [], _ => pure []
  | .common u :: cs, i => uMul u (RealizeCol.eval cs i)
  | .copy _ b _ :: cs, i => uMul (pure [b i]) (RealizeCol.eval cs i)

lemma RealizeCol.weight_append {s : ℕ} {a : Fin s → EInf}
    (cs₁ cs₂ : List (RealizeCol a)) :
    RealizeCol.weight (cs₁ ++ cs₂) = RealizeCol.weight cs₁ + RealizeCol.weight cs₂ := by
  induction cs₁ with
  | nil => simp [RealizeCol.weight]
  | cons c cs ih =>
    cases c <;> simp [RealizeCol.weight, ih, add_assoc]

lemma RealizeCol.eval_append {s : ℕ} {a : Fin s → EInf}
    (cs₁ cs₂ : List (RealizeCol a)) (i : Fin s) :
    RealizeCol.eval (cs₁ ++ cs₂) i =
      uMul (RealizeCol.eval cs₁ i) (RealizeCol.eval cs₂ i) := by
  induction cs₁ with
  | nil =>
    simp [RealizeCol.eval, uMul_pure_left]
  | cons c cs ih =>
    cases c <;> simp [RealizeCol.eval, ih, uMul_assoc]

/-- **Lemma 5.5 (Simultaneous realization)**: if `A i ∈ eval cs i` for every `i : Fin s`, then
there exist strings `σ i ∈ A i` of a common length whose `vec` images form a scaled copy of `a`
with squared-scale `weight cs`. -/
lemma simultaneous_realization {s : ℕ} (a : Fin s → EInf) (cs : List (RealizeCol a))
    (A : Fin s → Set (List EInf)) (hA : ∀ i, A i ∈ RealizeCol.eval cs i) :
    ∃ (L : ℕ) (σ : Fin s → List EInf),
      (∀ i, (σ i).length = L) ∧ (∀ i, σ i ∈ A i) ∧
      ∀ i j, sqDist (vec (σ i)) (vec (σ j)) = RealizeCol.weight cs * sqDist (a i) (a j) := by
  induction cs generalizing A with
  | nil =>
    refine ⟨0, fun _ => [], fun _ => rfl, fun i => ?_, fun i j => ?_⟩
    · simpa [RealizeCol.eval] using hA i
    · simp [vec, sqDist_self, RealizeCol.weight]
  | cons c cs ih =>
    cases c with
    | common u =>
      have hmem : ∀ i,
          {x : List EInf | {y : List EInf | x ++ y ∈ A i} ∈ RealizeCol.eval cs i} ∈ u :=
        fun i => (mem_uMul_iff u (RealizeCol.eval cs i) (A i)).mp (hA i)
      have hinter : (⋂ i ∈ (Finset.univ : Finset (Fin s)),
          {x : List EInf | {y : List EInf | x ++ y ∈ A i} ∈ RealizeCol.eval cs i}) ∈ u :=
        (Filter.biInter_finset_mem Finset.univ).mpr fun i _ => hmem i
      obtain ⟨x, hx⟩ := u.nonempty_of_mem hinter
      have hx' : ∀ i, {y : List EInf | x ++ y ∈ A i} ∈ RealizeCol.eval cs i := fun i =>
        Set.mem_iInter₂.mp hx i (Finset.mem_univ i)
      obtain ⟨L, y, hlen, hyA, hdist⟩ := ih (fun i => {y | x ++ y ∈ A i}) hx'
      refine ⟨x.length + L, fun i => x ++ y i, fun i => by simp [hlen i],
        fun i => hyA i, fun i j => ?_⟩
      rw [sqDist_vec_append x ((hlen i).trans (hlen j).symm), hdist i j]
      rfl
    | copy w b hb =>
      have hmem : ∀ i, {y : List EInf | b i :: y ∈ A i} ∈ RealizeCol.eval cs i := by
        intro i
        have h := hA i
        rw [RealizeCol.eval, uMul_pure_left, Ultrafilter.mem_map] at h
        exact h
      obtain ⟨L, y, hlen, hyA, hdist⟩ := ih (fun i => {y | b i :: y ∈ A i}) hmem
      refine ⟨L + 1, fun i => b i :: y i, fun i => by simp [hlen i],
        fun i => hyA i, fun i j => ?_⟩
      rw [sqDist_vec_cons ((hlen i).trans (hlen j).symm), hb.2 i j, hdist i j]
      simp only [RealizeCol.weight]
      ring

/-! ### Proposition 5.1: Path criterion implies Euclidean Ramsey -/

/-- Convert a `HasPath` into a `RealizeCol` list whose `eval` equals `cornerHom d (g i)`. -/
lemma hasPath_to_realizeCol {s : ℕ} (a : Fin s → EInf) (d : MinIdealData)
    {w : ℝ} {g : Fin s → FreeE} (hg : HasPath a w g) :
    ∃ cs : List (RealizeCol a),
      RealizeCol.weight cs = w ∧ ∀ i, RealizeCol.eval cs i = (cornerHom d (g i)).val := by
  induction hg with
  | diag k =>
    refine ⟨[.common (cornerHom d k).val], rfl, fun _ => ?_⟩
    simp [RealizeCol.eval, uMul_pure_nil_right]
  | copy u b hb =>
    refine ⟨[.common d.p, .copy u b hb, .common d.p], ?_, fun i => ?_⟩
    · simp [RealizeCol.weight]
    · simp [RealizeCol.eval, uMul_pure_nil_right, cornerHom_of]
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨cs₁, hw₁, hev₁⟩ := ih₁
    obtain ⟨cs₂, hw₂, hev₂⟩ := ih₂
    refine ⟨cs₁ ++ cs₂, by rw [RealizeCol.weight_append, hw₁, hw₂], fun i => ?_⟩
    rw [RealizeCol.eval_append, hev₁ i, hev₂ i]
    simp only [Pi.mul_apply, map_mul, CornerElem.mul_val]

/-- **Proposition 5.1 (Path criterion)**: If for every `N ≥ 1` there exists `g : Fin s → FreeE`
admitting two paths of weights `wP > 0` and `wQ < wP / N`, then `a` is Euclidean Ramsey. -/
theorem path_criterion_ramsey {s : ℕ} (a : Fin s → EInf)
    (hpaths : ∀ N : ℕ, 1 ≤ N → ∃ (g : Fin s → FreeE) (wP wQ : ℝ),
      0 < wP ∧ HasPath a wP g ∧ HasPath a wQ g ∧ wQ < wP / N)
    (colors : ℕ) (hcolors : 1 ≤ colors) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ c : EuclideanSpace ℝ (Fin D) → Fin colors,
      ∃ b : Fin s → EuclideanSpace ℝ (Fin D),
        (∀ i j, dist (b i) (b j) ^ 2 = sqDist (a i) (a j)) ∧ ∃ k, ∀ i, c (b i) = k := by
  refine compactness_reduce_to_EInf a colors fun χ => ?_
  obtain ⟨ι, hιfin, hHJ⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin s) (Fin colors)
  let N := Fintype.card ι
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hN0
    have _ : Nonempty (Fin colors) := ⟨⟨0, hcolors⟩⟩
    obtain ⟨l, _⟩ := hHJ (fun _ => ⟨0, hcolors⟩)
    obtain ⟨i, _⟩ := l.proper
    exact IsEmpty.false i
  obtain ⟨g, wP, wQ, hwP, hP, hQ, hratio⟩ := hpaths N hN1
  obtain ⟨h, hh⟩ := exists_harmonic_paths a hN1 hwP hP hQ hratio
  obtain ⟨d⟩ := exists_minIdealData
  have hcolor : ∀ v : BetaList, ∃ k : Fin colors, {σ : List EInf | χ (vec σ) = k} ∈ v := by
    intro v
    have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin colors)),
        {σ : List EInf | χ (vec σ) = k}) ∈ v := by
      have hEq : (⋃ k ∈ (Finset.univ : Finset (Fin colors)),
          {σ : List EInf | χ (vec σ) = k}) = Set.univ := by
        ext σ
        simp
      rw [hEq]
      exact Filter.univ_mem
    obtain ⟨k, _, hk⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff (Finset.univ : Finset (Fin colors)).finite_toSet).mp
        hunion
    exact ⟨k, hk⟩
  let uColor : BetaList → Fin colors := fun v => Classical.choose (hcolor v)
  have huColor : ∀ v, {σ : List EInf | χ (vec σ) = uColor v} ∈ v := fun v =>
    Classical.choose_spec (hcolor v)
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let prodLine : (ι → Fin s) → CornerElem d := fun x =>
    (List.finRange N).foldl (fun acc r => acc * cornerHom d (h (x (e r)))) 1
  obtain ⟨l, k, hl⟩ := hHJ (fun x => uColor (prodLine x).val)
  let wild : Finset (Fin N) := Finset.univ.filter fun r => l.idxFun (e r) = none
  have hwild_pos : 1 ≤ wild.card := by
    obtain ⟨i₀, hi₀⟩ := l.proper
    refine Finset.card_pos.mpr ⟨e.symm i₀, ?_⟩
    simp [wild, hi₀]
  have hwild_le : wild.card ≤ N := by
    simpa using Finset.card_le_univ wild
  obtain ⟨csWild, hwWild, hevWild⟩ :=
    hasPath_to_realizeCol a d (hh wild.card hwild_pos hwild_le)
  let colFor : Fin N → List (RealizeCol a) := fun r =>
    match l.idxFun (e r) with
    | none => csWild
    | some c => [.common (cornerHom d (h c)).val]
  let csAll : List (RealizeCol a) := .common d.p :: (List.finRange N).flatMap colFor
  have hweight_all : RealizeCol.weight csAll = 1 := by
    have hflat : ∀ (rs : List (Fin N)),
        RealizeCol.weight (rs.flatMap colFor) =
          (rs.map fun r => if l.idxFun (e r) = none then (1 / (wild.card : ℝ)) else 0).sum := by
      intro rs
      induction rs with
      | nil => simp [RealizeCol.weight]
      | cons r rs ih =>
        simp only [List.flatMap_cons, RealizeCol.weight_append, ih, List.map_cons, List.sum_cons]
        cases hcase : l.idxFun (e r) with
        | none => simp [colFor, hcase, hwWild]
        | some c => simp [colFor, hcase, RealizeCol.weight]
    simp only [csAll, RealizeCol.weight, hflat]
    have hsum : ((List.finRange N).map fun r =>
        if l.idxFun (e r) = none then (1 / (wild.card : ℝ)) else 0).sum =
        ∑ r : Fin N, if l.idxFun (e r) = none then (1 / (wild.card : ℝ)) else 0 := by
      rw [← Fin.sum_univ_def]
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < (wild.card : ℝ) := by exact_mod_cast hwild_pos
    exact mul_one_div_cancel hcard_pos.ne'
  have heval_all : ∀ i : Fin s, RealizeCol.eval csAll i = (prodLine (l i)).val := by
    intro i
    have hfold : ∀ (rs : List (Fin N)) (acc : CornerElem d),
        uMul acc.val (RealizeCol.eval (rs.flatMap colFor) i) =
          (rs.foldl (fun a' r => a' * cornerHom d (h (l i (e r)))) acc).val := by
      intro rs
      induction rs with
      | nil =>
        intro acc
        simp [RealizeCol.eval, uMul_pure_nil_right]
      | cons r rs ih =>
        intro acc
        simp only [List.flatMap_cons, RealizeCol.eval_append, ← uMul_assoc, List.foldl_cons]
        have hstep : uMul acc.val (RealizeCol.eval (colFor r) i) =
            (acc * cornerHom d (h (l i (e r)))).val := by
          cases hcase : l.idxFun (e r) with
          | none =>
            have hlir : l i (e r) = i := by simp [hcase]
            rw [hlir]
            simp only [colFor, hcase, hevWild i, CornerElem.mul_val]
          | some c =>
            have hlir : l i (e r) = c := by simp [hcase]
            rw [hlir]
            simp only [colFor, hcase, RealizeCol.eval, uMul_pure_nil_right, CornerElem.mul_val]
        rw [hstep, ih]
    simpa [csAll, RealizeCol.eval, prodLine, CornerElem.one_val] using
      hfold (List.finRange N) 1
  have hA : ∀ i : Fin s, {σ : List EInf | χ (vec σ) = k} ∈ RealizeCol.eval csAll i := by
    intro i
    rw [heval_all i, ← hl i]
    exact huColor (prodLine (l i)).val
  obtain ⟨_, σ, _, hσA, hσdist⟩ := simultaneous_realization a csAll _ hA
  refine ⟨fun i => vec (σ i), fun i j => ?_, k, fun i => hσA i⟩
  rw [hσdist i j, hweight_all, one_mul]

/-! ## Section 6: Coordinate Permutations → Equal Path Endpoints (Lemmas 6.1–6.3, Prop 6.4) -/

/-- Degree homomorphism `FreeE →* Multiplicative ℤ` sending each generator to `1`. -/
noncomputable def degHom : FreeE →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)

/-- Degree-zero normal subgroup `N = ker(degHom)` of `FreeE`. -/
noncomputable def degZeroSubgroup : Subgroup FreeE := degHom.ker

instance : degZeroSubgroup.Normal := degHom.normal_ker

/-- Derived series of `N = degZeroSubgroup`: `derivedN 0 = N`, `derivedN (r+1) = [N^(r), N^(r)]`. -/
noncomputable def derivedN : ℕ → Subgroup FreeE
  | 0 => degZeroSubgroup
  | r + 1 => ⁅derivedN r, derivedN r⁆

instance derivedN_normal : ∀ r, (derivedN r).Normal
  | 0 => degHom.normal_ker
  | r + 1 => by
    have _ : (derivedN r).Normal := derivedN_normal r
    exact Subgroup.commutator_normal (derivedN r) (derivedN r)

lemma derivedN_succ_le (r : ℕ) : derivedN (r + 1) ≤ derivedN r := by
  rw [derivedN, Subgroup.commutator_le]
  intro g₁ hg₁ g₂ hg₂
  exact (derivedN r).mul_mem ((derivedN r).mul_mem ((derivedN r).mul_mem hg₁ hg₂)
    ((derivedN r).inv_mem hg₁)) ((derivedN r).inv_mem hg₂)

lemma derivedN_antitone {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    derivedN r₂ ≤ derivedN r₁ := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans (derivedN_succ_le _) ih

/-- Unit-weight paths built from diagonals (cost `0`) and congruent copies of `a` (cost `1`). -/
inductive HasUnitPath {s : ℕ} (a : Fin s → EInf) : ℕ → (Fin s → FreeE) → Prop
  | diag (k : FreeE) : HasUnitPath a 0 (fun _ => k)
  | copy (b : Fin s → EInf) (hb : ∀ i j, sqDist (b i) (b j) = sqDist (a i) (a j)) :
      HasUnitPath a 1 (fun i => FreeGroup.of (b i))
  | mul {c₁ c₂ : ℕ} {g₁ g₂ : Fin s → FreeE} :
      HasUnitPath a c₁ g₁ → HasUnitPath a c₂ g₂ →
        HasUnitPath a (c₁ + c₂) (g₁ * g₂)

lemma HasUnitPath.toHasPath {s : ℕ} {a : Fin s → EInf} {c : ℕ} {g : Fin s → FreeE}
    (h : HasUnitPath a c g) : HasPath a (c : ℝ) g := by
  induction h with
  | diag k => simpa using HasPath.diag (a := a) k
  | copy b hb =>
    have hsc : IsScaledCopy a 1 b := ⟨zero_le_one, fun i j => by rw [one_mul, hb i j]⟩
    simpa using HasPath.copy 1 b hsc
  | mul _ _ ih₁ ih₂ =>
    simpa [Nat.cast_add] using HasPath.mul ih₁ ih₂

lemma HasUnitPath.deg_eq {s : ℕ} {a : Fin s → EInf} {c : ℕ} {g : Fin s → FreeE}
    (h : HasUnitPath a c g) (i j : Fin s) : degHom (g i) = degHom (g j) := by
  induction h with
  | diag _ => rfl
  | copy _ _ => simp [degHom]
  | mul _ _ ih₁ ih₂ => simp [Pi.mul_apply, map_mul, ih₁, ih₂]

/-- Submonoid `M` of endpoints of unit-weight paths. -/
def unitMonoid {s : ℕ} (a : Fin s → EInf) : Submonoid (Fin s → FreeE) where
  carrier := {g | ∃ c, HasUnitPath a c g}
  one_mem' := ⟨0, HasUnitPath.diag 1⟩
  mul_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, HasUnitPath.mul h₁ h₂⟩

/-! ### Lemma 6.1: Pair projections of `unitMonoid` contain `N × N` -/

/-- Fresh coordinate strictly greater than all elements in `F`. -/
def freshCoord (F : Finset ℕ) : ℕ := F.sup id + 1

lemma freshCoord_notMem (F : Finset ℕ) : freshCoord F ∉ F := by
  intro h
  have := Finset.le_sup (f := id) h
  simp only [freshCoord, id_eq] at this
  omega

/-- Extend any pair `(z, z')` in `EInf` at squared distance `dist (a i) (a j) ^ 2` to a congruent
copy of `a : Fin s → EuclideanSpace ℝ (Fin 2)` in `EInf`. -/
lemma exists_copy_of_pair {s : ℕ} (a : Fin s → EuclideanSpace ℝ (Fin 2))
    (ha : Function.Injective a) {i j : Fin s} (hij : i ≠ j) {z z' : EInf}
    (hdist : sqDist z z' = dist (a i) (a j) ^ 2) :
    ∃ b : Fin s → EInf, b i = z ∧ b j = z' ∧
      ∀ k l, sqDist (b k) (b l) = dist (a k) (a l) ^ 2 := by
  have hr_pos : 0 < dist (a i) (a j) := dist_pos.mpr fun h => hij (ha h)
  set r : ℝ := dist (a i) (a j)
  have hr_sq : (a j 0 - a i 0) ^ 2 + (a j 1 - a i 1) ^ 2 = r ^ 2 := by
    have h := EuclideanSpace.dist_sq_eq (a j) (a i)
    rw [dist_comm] at h
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at h
    exact h.symm
  let u₁0 : ℝ := (a j 0 - a i 0) / r
  let u₁1 : ℝ := (a j 1 - a i 1) / r
  let u₂0 : ℝ := -u₁1
  let u₂1 : ℝ := u₁0
  have hu_norm : u₁0 ^ 2 + u₁1 ^ 2 = 1 := by
    have hr0 : r ≠ 0 := hr_pos.ne'
    simp only [u₁0, u₁1]
    field_simp
    linarith
  let α : Fin s → ℝ := fun k => (a k 0 - a i 0) * u₁0 + (a k 1 - a i 1) * u₁1
  let β : Fin s → ℝ := fun k => (a k 0 - a i 0) * u₂0 + (a k 1 - a i 1) * u₂1
  let m : ℕ := freshCoord (z.support ∪ z'.support)
  have hm_not : m ∉ (z' - z).support := by
    intro hm
    have hm' := Finsupp.support_sub hm
    rw [Finset.union_comm] at hm'
    exact freshCoord_notMem (z.support ∪ z'.support) hm'
  let b : Fin s → EInf := fun k => z + (α k / r) • (z' - z) + β k • Finsupp.single m 1
  refine ⟨b, ?_, ?_, ?_⟩
  · simp [b, α, β]
  · have hαj : α j = r := by
      have hr0 : r ≠ 0 := hr_pos.ne'
      simp only [α, u₁0, u₁1]
      field_simp
      linarith
    have hβj : β j = 0 := by
      simp only [β, u₂0, u₂1, u₁0, u₁1]
      ring
    simp [b, hαj, hβj, div_self hr_pos.ne']
  · intro k l
    have hdiff : b k - b l =
        ((α k - α l) / r) • (z' - z) + (β k - β l) • Finsupp.single m 1 := by
      simp only [b]
      ext n
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hdisj : Disjoint (((α k - α l) / r) • (z' - z)).support
        ((β k - β l) • Finsupp.single m (1 : ℝ)).support := by
      rw [Finset.disjoint_right]
      intro n hn₁ hn₂
      have hnm : n = m := by
        have := Finsupp.support_smul hn₁
        exact Finset.mem_singleton.mp (Finsupp.support_single_subset this)
      subst hnm
      exact hm_not (Finsupp.support_smul hn₂)
    have hsq : sqDist (b k) (b l) =
        ((α k - α l) / r) ^ 2 * sqDist z' z + (β k - β l) ^ 2 := by
      have h1 : sqDist (b k) (b l) = (b k - b l).sum fun _ t => t ^ 2 := rfl
      rw [h1, hdiff, Finsupp.sum_add_index_of_disjoint hdisj]
      have hterm1 : (((α k - α l) / r) • (z' - z)).sum (fun _ t => t ^ 2) =
          ((α k - α l) / r) ^ 2 * sqDist z' z := by
        have := sqDist_smul ((α k - α l) / r) z' z
        simpa [sqDist, smul_sub] using this
      have hterm2 : ((β k - β l) • Finsupp.single m (1 : ℝ)).sum (fun _ t => t ^ 2) =
          (β k - β l) ^ 2 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
      rw [hterm1, hterm2]
    rw [hsq, sqDist_comm z' z, hdist]
    have hr0 : r ≠ 0 := hr_pos.ne'
    have hkl : dist (a k) (a l) ^ 2 = (a k 0 - a l 0) ^ 2 + (a k 1 - a l 1) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    rw [hkl]
    have halg : (α k - α l) ^ 2 + (β k - β l) ^ 2 =
        (u₁0 ^ 2 + u₁1 ^ 2) * ((a k 0 - a l 0) ^ 2 + (a k 1 - a l 1) ^ 2) := by
      simp only [α, β, u₂0, u₂1]
      ring
    have hdiv : ((α k - α l) / r) ^ 2 * r ^ 2 = (α k - α l) ^ 2 := by
      field_simp
    rw [hdiv, halg, hu_norm, one_mul]

/-- Any two points in `EInf` at squared distance `≤ 4 * r ^ 2` (`r > 0`) have a common point
at squared distance `r ^ 2` from both. -/
lemma exists_midpoint_at_dist {r : ℝ} {x y : EInf}
    (hle : sqDist x y ≤ 4 * r ^ 2) :
    ∃ p : EInf, sqDist x p = r ^ 2 ∧ sqDist p y = r ^ 2 := by
  let m : ℕ := freshCoord (x.support ∪ y.support)
  have hm_xy : m ∉ (x - y).support := by
    intro hm
    exact freshCoord_notMem (x.support ∪ y.support) (Finsupp.support_sub hm)
  let h : ℝ := Real.sqrt (r ^ 2 - sqDist x y / 4)
  have hh_nonneg : 0 ≤ r ^ 2 - sqDist x y / 4 := by linarith
  let p : EInf := (1 / 2 : ℝ) • (x + y) + h • Finsupp.single m 1
  have hsub1 : x - p = (1 / 2 : ℝ) • (x - y) + (-h) • Finsupp.single m 1 := by
    ext n
    simp only [p, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hsub2 : p - y = (1 / 2 : ℝ) • (x - y) + h • Finsupp.single m 1 := by
    ext n
    simp only [p, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hcalc : ∀ c : ℝ, c ^ 2 = r ^ 2 - sqDist x y / 4 →
      ((1 / 2 : ℝ) • (x - y) + c • Finsupp.single m (1 : ℝ)).sum
        (fun _ t => t ^ 2) = r ^ 2 := by
    intro c hc
    have hdisj : Disjoint ((1 / 2 : ℝ) • (x - y)).support
        (c • Finsupp.single m (1 : ℝ)).support := by
      rw [Finset.disjoint_right]
      intro n hn₁ hn₂
      have hnm : n = m := Finset.mem_singleton.mp
        (Finsupp.support_single_subset (Finsupp.support_smul hn₁))
      subst hnm
      exact hm_xy (Finsupp.support_smul hn₂)
    rw [Finsupp.sum_add_index_of_disjoint hdisj]
    have h1 : ((1 / 2 : ℝ) • (x - y)).sum (fun _ t => t ^ 2) = sqDist x y / 4 := by
      have h2 := sqDist_smul (1 / 2 : ℝ) x y
      rw [smul_sub]
      change sqDist ((1 / 2 : ℝ) • x) ((1 / 2 : ℝ) • y) = sqDist x y / 4
      rw [h2]
      ring
    have h2 : (c • Finsupp.single m (1 : ℝ)).sum (fun _ t => t ^ 2) = c ^ 2 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
    rw [h1, h2, hc]
    ring
  refine ⟨p, ?_, ?_⟩
  · change (x - p).sum (fun _ t => t ^ 2) = r ^ 2
    rw [hsub1]
    exact hcalc (-h) (by rw [neg_sq, Real.sq_sqrt hh_nonneg])
  · change (p - y).sum (fun _ t => t ^ 2) = r ^ 2
    rw [hsub2]
    exact hcalc h (Real.sq_sqrt hh_nonneg)

/-- **Lemma 6.1**: For injective `a : Fin s → EuclideanSpace ℝ (Fin 2)` (`aInf i = embed (a i)`)
and `i ≠ j`, every pair `(x, y)` of equal degree lies in the `(i, j)`-projection of
`unitMonoid aInf`. -/
lemma unitMonoid_pair_surj {s : ℕ} (a : Fin s → EuclideanSpace ℝ (Fin 2))
    (ha : Function.Injective a) {i j : Fin s} (hij : i ≠ j) :
    ∀ x y : FreeE, degHom x = degHom y →
      ∃ g ∈ unitMonoid (fun k => embed (a k)), g i = x ∧ g j = y := by
  let aInf : Fin s → EInf := fun k => embed (a k)
  have hsq_a : ∀ k l, sqDist (aInf k) (aInf l) = dist (a k) (a l) ^ 2 := fun k l => by
    rw [sqDist_embed, EuclideanSpace.dist_sq_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Real.dist_eq, sq_abs]
  set r : ℝ := dist (a i) (a j)
  have hr : 0 < r := dist_pos.mpr fun h => hij (ha h)
  -- `H1` = `{u | ∃ g ∈ unitMonoid aInf, g i = u ∧ g j = 1}`
  let H1 : Set FreeE := {u | ∃ g ∈ unitMonoid aInf, g i = u ∧ g j = 1}
  have hH1_one : (1 : FreeE) ∈ H1 := ⟨1, (unitMonoid aInf).one_mem, rfl, rfl⟩
  have hH1_mul : ∀ u ∈ H1, ∀ v ∈ H1, u * v ∈ H1 := by
    rintro u ⟨g₁, hg₁, h1i, h1j⟩ v ⟨g₂, hg₂, h2i, h2j⟩
    exact ⟨g₁ * g₂, (unitMonoid aInf).mul_mem hg₁ hg₂,
      by simp [h1i, h2i], by simp [h1j, h2j]⟩
  have hH1_conj : ∀ (k : FreeE) {u}, u ∈ H1 → k * u * k⁻¹ ∈ H1 := by
    rintro k u ⟨g, hg, hgi, hgj⟩
    have hk : (fun _ : Fin s => k) ∈ unitMonoid aInf := ⟨0, HasUnitPath.diag k⟩
    have hki : (fun _ : Fin s => k⁻¹) ∈ unitMonoid aInf := ⟨0, HasUnitPath.diag k⁻¹⟩
    refine ⟨(fun _ => k) * g * (fun _ => k⁻¹),
      (unitMonoid aInf).mul_mem ((unitMonoid aInf).mul_mem hk hg) hki, ?_, ?_⟩
    · simp [hgi]
    · simp [hgj]
  have hH1_step : ∀ z z' : EInf, sqDist z z' = r ^ 2 →
      FreeGroup.of z * (FreeGroup.of z')⁻¹ ∈ H1 := by
    intro z z' hzz'
    obtain ⟨b, hbi, hbj, hbd⟩ := exists_copy_of_pair a ha hij hzz'
    have hb : (fun k => FreeGroup.of (b k)) ∈ unitMonoid aInf :=
      ⟨1, HasUnitPath.copy b fun k l => by rw [hbd k l, hsq_a k l]⟩
    have hdiag : (fun _ : Fin s => (FreeGroup.of z')⁻¹) ∈ unitMonoid aInf :=
      ⟨0, HasUnitPath.diag _⟩
    refine ⟨(fun k => FreeGroup.of (b k)) * (fun _ => (FreeGroup.of z')⁻¹),
      (unitMonoid aInf).mul_mem hb hdiag, ?_, ?_⟩
    · simp [hbi]
    · simp [hbj]
  have hH1_any : ∀ z w : EInf, FreeGroup.of z * (FreeGroup.of w)⁻¹ ∈ H1 := by
    intro z w
    obtain ⟨k, hk⟩ := exists_nat_gt (sqDist z w / (4 * r ^ 2))
    let m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hstep_le : sqDist z w / (m : ℝ) ^ 2 ≤ 4 * r ^ 2 := by
      have h1 : sqDist z w ≤ 4 * r ^ 2 * (m : ℝ) := by
        have hlt : sqDist z w / (4 * r ^ 2) < (m : ℝ) :=
          lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
        have h4r : 0 < 4 * r ^ 2 := by positivity
        linarith [(div_lt_iff₀ h4r).mp hlt]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
      nlinarith [sqDist_nonneg z w, sq_nonneg r]
    let pt : ℕ → EInf := fun t => z + ((t : ℝ) / (m : ℝ)) • (w - z)
    have hpt0 : pt 0 = z := by simp [pt]
    have hptm : pt m = w := by simp [pt]
    have hchain : ∀ t : ℕ, FreeGroup.of (pt 0) * (FreeGroup.of (pt t))⁻¹ ∈ H1 := by
      intro t
      induction t with
      | zero => simpa using hH1_one
      | succ t ih =>
        have hdiff : pt t - pt (t + 1) = (-1 / (m : ℝ)) • (w - z) := by
          ext n
          simp only [pt, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
          ring
        have hsq_step : sqDist (pt t) (pt (t + 1)) ≤ 4 * r ^ 2 := by
          have h1 : sqDist (pt t) (pt (t + 1)) = (pt t - pt (t + 1)).sum fun _ v => v ^ 2 := rfl
          rw [h1, hdiff, smul_sub]
          change sqDist ((-1 / (m : ℝ)) • w) ((-1 / (m : ℝ)) • z) ≤ 4 * r ^ 2
          rw [sqDist_smul, sqDist_comm w z]
          have h3 : (-1 / (m : ℝ)) ^ 2 * sqDist z w = sqDist z w / (m : ℝ) ^ 2 := by ring
          rw [h3]
          exact hstep_le
        obtain ⟨p, hp1, hp2⟩ := exists_midpoint_at_dist hsq_step
        have hstep1 := hH1_step (pt t) p hp1
        have hstep2 := hH1_step p (pt (t + 1)) hp2
        have hcomb := hH1_mul _ ih _ (hH1_mul _ hstep1 _ hstep2)
        simpa [mul_assoc] using hcomb
    simpa [hpt0, hptm] using hchain m
  have hH1_N : ∀ u : FreeE, u ∈ degZeroSubgroup → u ∈ H1 := by
    have hgen : ∀ u : FreeE,
        u * (FreeGroup.of (0 : EInf)) ^ (-Multiplicative.toAdd (degHom u)) ∈ H1 := by
      intro u
      refine FreeGroup.induction_on u ?_ ?_ ?_ ?_
      · simpa [degHom] using hH1_one
      · intro z
        simpa [degHom, zpow_neg_one] using hH1_any z 0
      · intro z _
        have h1 : (FreeGroup.of z)⁻¹ * FreeGroup.of (0 : EInf) =
            (FreeGroup.of z)⁻¹ * (FreeGroup.of (0 : EInf) * (FreeGroup.of z)⁻¹) *
              ((FreeGroup.of z)⁻¹)⁻¹ := by group
        have h2 := hH1_conj (FreeGroup.of z)⁻¹ (hH1_any 0 z)
        rw [← h1] at h2
        simpa [degHom] using h2
      · intro u₁ u₂ ih₁ ih₂
        set d₁ : ℤ := Multiplicative.toAdd (degHom u₁)
        set d₂ : ℤ := Multiplicative.toAdd (degHom u₂)
        have hdeg : Multiplicative.toAdd (degHom (u₁ * u₂)) = d₁ + d₂ := by
          simp [d₁, d₂, map_mul]
        rw [hdeg, neg_add]
        have hEq : u₁ * u₂ * FreeGroup.of (0 : EInf) ^ (-d₁ + -d₂) =
            (u₁ * FreeGroup.of (0 : EInf) ^ (-d₁)) *
              (FreeGroup.of (0 : EInf) ^ d₁ * (u₂ * FreeGroup.of (0 : EInf) ^ (-d₂)) *
                (FreeGroup.of (0 : EInf) ^ d₁)⁻¹) := by
          rw [zpow_add]
          group
        rw [hEq]
        exact hH1_mul _ ih₁ _ (hH1_conj _ ih₂)
    intro u hu
    have hdeg0 : Multiplicative.toAdd (degHom u) = 0 := by
      rw [degZeroSubgroup, MonoidHom.mem_ker] at hu
      simp [hu]
    simpa [hdeg0] using hgen u
  intro x y hxy
  have hmem : x * y⁻¹ ∈ degZeroSubgroup := by
    rw [degZeroSubgroup, MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  obtain ⟨g, hg, hgi, hgj⟩ := hH1_N (x * y⁻¹) hmem
  have hdy : (fun _ : Fin s => y) ∈ unitMonoid aInf := ⟨0, HasUnitPath.diag y⟩
  refine ⟨g * (fun _ => y), (unitMonoid aInf).mul_mem hg hdy, ?_, ?_⟩
  · simp [hgi]
  · simp [hgj]

/-! ### Lemma 6.2: Right fractions `L_i`, cost `c_i`, and `N^{(s-2)} ≤ L_i` -/

/-- Right-fraction membership at coordinate `i`: `Pi.mulSingle i g = u * v⁻¹` (`u, v ∈ M`). -/
def InLi {s : ℕ} (a : Fin s → EInf) (i : Fin s) (g : FreeE) : Prop :=
  ∃ (c₁ c₂ : ℕ) (u v : Fin s → FreeE),
    HasUnitPath a c₁ u ∧ HasUnitPath a c₂ v ∧ Pi.mulSingle i g = u * v⁻¹

/-- Minimum total unit-path cost of representing `Pi.mulSingle i g` as a right fraction. -/
noncomputable def costLi {s : ℕ} (a : Fin s → EInf) (i : Fin s) (g : FreeE) : ℕ :=
  open Classical in
  if h : InLi a i g then
    Nat.find (show ∃ C, ∃ c₁ c₂ u v, c₁ + c₂ = C ∧
      HasUnitPath a c₁ u ∧ HasUnitPath a c₂ v ∧ Pi.mulSingle i g = u * v⁻¹ from
      let ⟨c₁, c₂, u, v, hu, hv, heq⟩ := h
      ⟨c₁ + c₂, c₁, c₂, u, v, rfl, hu, hv, heq⟩)
  else 0

lemma costLi_le {s : ℕ} {a : Fin s → EInf} {i : Fin s} {g : FreeE}
    {c₁ c₂ : ℕ} {u v : Fin s → FreeE}
    (hu : HasUnitPath a c₁ u) (hv : HasUnitPath a c₂ v) (heq : Pi.mulSingle i g = u * v⁻¹) :
    costLi a i g ≤ c₁ + c₂ := by
  classical
  have h : InLi a i g := ⟨c₁, c₂, u, v, hu, hv, heq⟩
  simp only [costLi, h, ↓reduceDIte]
  exact Nat.find_min' _ ⟨c₁, c₂, u, v, rfl, hu, hv, heq⟩

lemma exists_of_inLi {s : ℕ} {a : Fin s → EInf} {i : Fin s} {g : FreeE} (h : InLi a i g) :
    ∃ (c₁ c₂ : ℕ) (u v : Fin s → FreeE), c₁ + c₂ = costLi a i g ∧
      HasUnitPath a c₁ u ∧ HasUnitPath a c₂ v ∧ Pi.mulSingle i g = u * v⁻¹ := by
  classical
  simp only [costLi, h, ↓reduceDIte]
  exact Nat.find_spec (show ∃ C, ∃ c₁ c₂ u v, c₁ + c₂ = C ∧
    HasUnitPath a c₁ u ∧ HasUnitPath a c₂ v ∧ Pi.mulSingle i g = u * v⁻¹ from
    let ⟨c₁, c₂, u, v, hu, hv, heq⟩ := h
    ⟨c₁ + c₂, c₁, c₂, u, v, rfl, hu, hv, heq⟩)

lemma inLi_one {s : ℕ} (a : Fin s → EInf) (i : Fin s) : InLi a i 1 :=
  ⟨0, 0, 1, 1, HasUnitPath.diag 1, HasUnitPath.diag 1, by ext j; simp [Pi.mulSingle_apply]⟩

lemma costLi_one {s : ℕ} (a : Fin s → EInf) (i : Fin s) : costLi a i 1 = 0 :=
  Nat.eq_zero_of_le_zero (costLi_le (HasUnitPath.diag 1) (HasUnitPath.diag 1)
    (by ext j; simp [Pi.mulSingle_apply]))

lemma inLi_inv {s : ℕ} {a : Fin s → EInf} {i : Fin s} {g : FreeE} (h : InLi a i g) :
    InLi a i g⁻¹ := by
  obtain ⟨c₁, c₂, u, v, hu, hv, heq⟩ := h
  refine ⟨c₂, c₁, v, u, hv, hu, ?_⟩
  ext j
  have hj := congrFun heq j
  simp only [Pi.mulSingle_apply, Pi.mul_apply, Pi.inv_apply] at hj ⊢
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte] at hj ⊢; rw [hj, mul_inv_rev, inv_inv]
  · simp only [hji, ↓reduceIte] at hj ⊢; rw [← inv_one, hj, mul_inv_rev, inv_inv]

lemma costLi_inv {s : ℕ} {a : Fin s → EInf} {i : Fin s} {g : FreeE} (h : InLi a i g) :
    costLi a i g⁻¹ = costLi a i g := by
  apply le_antisymm
  · obtain ⟨c₁, c₂, u, v, hsum, hu, hv, heq⟩ := exists_of_inLi h
    have heq' : Pi.mulSingle i g⁻¹ = v * u⁻¹ := by
      ext j
      have hj := congrFun heq j
      simp only [Pi.mulSingle_apply, Pi.mul_apply, Pi.inv_apply] at hj ⊢
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hj ⊢; rw [hj, mul_inv_rev, inv_inv]
      · simp only [hji, ↓reduceIte] at hj ⊢; rw [← inv_one, hj, mul_inv_rev, inv_inv]
    calc costLi a i g⁻¹ ≤ c₂ + c₁ := costLi_le hv hu heq'
      _ = costLi a i g := by omega
  · obtain ⟨c₁, c₂, u, v, hsum, hu, hv, heq⟩ := exists_of_inLi (inLi_inv h)
    have heq' : Pi.mulSingle i g = v * u⁻¹ := by
      ext j
      have hj := congrFun heq j
      simp only [Pi.mulSingle_apply, Pi.mul_apply, Pi.inv_apply] at hj ⊢
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hj ⊢; rw [← inv_inv g, hj, mul_inv_rev, inv_inv]
      · simp only [hji, ↓reduceIte] at hj ⊢; rw [← inv_one, hj, mul_inv_rev, inv_inv]
    calc costLi a i g ≤ c₂ + c₁ := costLi_le hv hu heq'
      _ = costLi a i g⁻¹ := by omega

lemma inLi_conj {s : ℕ} {a : Fin s → EInf} {i : Fin s} {g : FreeE} (k : FreeE)
    (h : InLi a i g) : InLi a i (k * g * k⁻¹) := by
  obtain ⟨c₁, c₂, u, v, hu, hv, heq⟩ := h
  refine ⟨0 + c₁, 0 + c₂, (fun _ => k) * u, (fun _ => k) * v,
    HasUnitPath.mul (HasUnitPath.diag k) hu, HasUnitPath.mul (HasUnitPath.diag k) hv, ?_⟩
  ext j
  have hj := congrFun heq j
  simp only [Pi.mulSingle_apply, Pi.mul_apply, Pi.inv_apply] at hj ⊢
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte] at hj ⊢; rw [hj]; group
  · simp only [hji, ↓reduceIte] at hj ⊢
    rw [mul_inv_rev, ← mul_assoc, mul_assoc k (u j), ← hj, mul_one, mul_inv_cancel]

lemma costLi_conj {s : ℕ} {a : Fin s → EInf} {i : Fin s} {g : FreeE} (k : FreeE)
    (h : InLi a i g) : costLi a i (k * g * k⁻¹) = costLi a i g := by
  have hle : ∀ (k' : FreeE) (g' : FreeE), InLi a i g' →
      costLi a i (k' * g' * k'⁻¹) ≤ costLi a i g' := by
    intro k' g' hg'
    obtain ⟨c₁, c₂, u, v, hsum, hu, hv, heq⟩ := exists_of_inLi hg'
    have heq' : Pi.mulSingle i (k' * g' * k'⁻¹) =
        ((fun _ => k') * u) * ((fun _ => k') * v)⁻¹ := by
      ext j
      have hj := congrFun heq j
      simp only [Pi.mulSingle_apply, Pi.mul_apply, Pi.inv_apply] at hj ⊢
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hj ⊢; rw [hj]; group
      · simp only [hji, ↓reduceIte] at hj ⊢
        rw [mul_inv_rev, ← mul_assoc, mul_assoc k' (u j), ← hj, mul_one, mul_inv_cancel]
    calc costLi a i (k' * g' * k'⁻¹) ≤ (0 + c₁) + (0 + c₂) :=
          costLi_le (HasUnitPath.mul (HasUnitPath.diag k') hu)
            (HasUnitPath.mul (HasUnitPath.diag k') hv) heq'
      _ = costLi a i g' := by omega
  apply le_antisymm (hle k g h)
  have hback : k⁻¹ * (k * g * k⁻¹) * (k⁻¹)⁻¹ = g := by group
  have h2 := hle k⁻¹ (k * g * k⁻¹) (inLi_conj k h)
  rwa [hback] at h2

/-- Multiplying any right fraction `u * v⁻¹` by `Pi.mulSingle i g` (`g ∈ L_i`) produces a right
fraction of cost at most `c₁ + c₂ + costLi a i g`. -/
lemma right_frac_mul_single {s : ℕ} {a : Fin s → EInf} {c₁ c₂ : ℕ} {u v : Fin s → FreeE}
    (hu : HasUnitPath a c₁ u) (hv : HasUnitPath a c₂ v) {i : Fin s} {g : FreeE}
    (hg : InLi a i g) :
    ∃ (d₁ d₂ : ℕ) (u' v' : Fin s → FreeE),
      d₁ + d₂ = c₁ + c₂ + costLi a i g ∧
      HasUnitPath a d₁ u' ∧ HasUnitPath a d₂ v' ∧
      u * v⁻¹ * Pi.mulSingle i g = u' * v'⁻¹ := by
  let h : FreeE := (v i)⁻¹ * g * ((v i)⁻¹)⁻¹
  have hh : InLi a i h := inLi_conj (v i)⁻¹ hg
  have hcost : costLi a i h = costLi a i g := costLi_conj (v i)⁻¹ hg
  obtain ⟨e₁, e₂, p, q, hesum, hp, hq, hpeq⟩ := exists_of_inLi hh
  refine ⟨c₁ + e₁, c₂ + e₂, u * p, v * q, by omega,
    HasUnitPath.mul hu hp, HasUnitPath.mul hv hq, ?_⟩
  ext j
  have hj := congrFun hpeq j
  simp only [Pi.mulSingle_apply, Pi.mul_apply, Pi.inv_apply] at hj ⊢
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, h, inv_inv] at hj ⊢
    rw [mul_inv_rev, ← mul_assoc (u j * p j), mul_assoc (u j) (p j) (q j)⁻¹, ← hj]
    group
  · simp only [hji, ↓reduceIte] at hj ⊢
    rw [mul_inv_rev, mul_one, ← mul_assoc (u j * p j), mul_assoc (u j) (p j) (q j)⁻¹, ← hj,
      mul_one]

lemma inLi_mul {s : ℕ} {a : Fin s → EInf} {i : Fin s} {g₁ g₂ : FreeE}
    (h₁ : InLi a i g₁) (h₂ : InLi a i g₂) : InLi a i (g₁ * g₂) := by
  obtain ⟨c₁, c₂, u, v, _, hu, hv, heq⟩ := exists_of_inLi h₁
  obtain ⟨d₁, d₂, u', v', _, hu', hv', heq'⟩ := right_frac_mul_single hu hv h₂
  refine ⟨d₁, d₂, u', v', hu', hv', ?_⟩
  rw [← heq', ← heq]
  ext j
  simp [Pi.mulSingle_apply]
  split_ifs <;> simp

lemma costLi_mul_le {s : ℕ} {a : Fin s → EInf} {i : Fin s} {g₁ g₂ : FreeE}
    (h₁ : InLi a i g₁) (h₂ : InLi a i g₂) :
    costLi a i (g₁ * g₂) ≤ costLi a i g₁ + costLi a i g₂ := by
  obtain ⟨c₁, c₂, u, v, hsum, hu, hv, heq⟩ := exists_of_inLi h₁
  obtain ⟨d₁, d₂, u', v', hdsum, hu', hv', heq'⟩ := right_frac_mul_single hu hv h₂
  have hmul : Pi.mulSingle i (g₁ * g₂) = u' * v'⁻¹ := by
    rw [← heq', ← heq]
    ext j
    simp [Pi.mulSingle_apply]
    split_ifs <;> simp
  calc costLi a i (g₁ * g₂) ≤ d₁ + d₂ := costLi_le hu' hv' hmul
    _ = costLi a i g₁ + costLi a i g₂ := by omega

/-- **Tuple right-fraction bound**: any tuple `g : Fin s → FreeE` with `g i ∈ L_i` for all `i`
is a right fraction `u * v⁻¹` of total cost `≤ ∑ i, costLi a i (g i)`. -/
lemma tuple_right_frac {s : ℕ} {a : Fin s → EInf} (g : Fin s → FreeE)
    (hg : ∀ i, InLi a i (g i)) :
    ∃ (c₁ c₂ : ℕ) (u v : Fin s → FreeE),
      c₁ + c₂ ≤ ∑ i : Fin s, costLi a i (g i) ∧
      HasUnitPath a c₁ u ∧ HasUnitPath a c₂ v ∧ g = u * v⁻¹ := by
  have hfold : ∀ (S : Finset (Fin s)),
      ∃ (c₁ c₂ : ℕ) (u v : Fin s → FreeE),
        c₁ + c₂ ≤ ∑ i ∈ S, costLi a i (g i) ∧
        HasUnitPath a c₁ u ∧ HasUnitPath a c₂ v ∧
        (fun j => if j ∈ S then g j else 1) = u * v⁻¹ := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, 0, 1, 1, by simp, HasUnitPath.diag 1, HasUnitPath.diag 1, ?_⟩
      ext j; simp
    | @insert i S hi ih =>
      obtain ⟨c₁, c₂, u, v, hle, hu, hv, heq⟩ := ih
      obtain ⟨d₁, d₂, u', v', hdsum, hu', hv', heq'⟩ := right_frac_mul_single hu hv (hg i)
      refine ⟨d₁, d₂, u', v', ?_, hu', hv', ?_⟩
      · rw [Finset.sum_insert hi]
        omega
      · rw [← heq', ← heq]
        ext j
        simp only [Finset.mem_insert, Pi.mul_apply, Pi.mulSingle_apply]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [hji]
  obtain ⟨c₁, c₂, u, v, hle, hu, hv, heq⟩ := hfold Finset.univ
  refine ⟨c₁, c₂, u, v, hle, hu, hv, ?_⟩
  simpa using heq

/-- Abstract right-fraction inclusion `derivedN (s - 2) ≤ L_i` for any submonoid
`M ⊆ (Fin s → FreeE)` containing all diagonals and having equal-degree pair projections. -/
lemma derivedN_le_rightFrac :
    ∀ (s : ℕ), 2 ≤ s → ∀ (M : Submonoid (Fin s → FreeE)),
      (∀ k : FreeE, (fun _ => k) ∈ M) →
      (∀ g ∈ M, ∀ i j : Fin s, degHom (g i) = degHom (g j)) →
      (∀ i j : Fin s, i ≠ j → ∀ x y : FreeE, degHom x = degHom y →
        ∃ g ∈ M, g i = x ∧ g j = y) →
      ∀ (i : Fin s) (g : FreeE), g ∈ derivedN (s - 2) →
        ∃ u ∈ M, ∃ v ∈ M, Pi.mulSingle i g = u * v⁻¹ := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    intro M hdiag hdeg hpair i g hg
    by_cases hs2 : s = 1
    · subst hs2
      -- Base case `Fin 2`: `derivedN 0 = degZeroSubgroup`
      have hdeg_g : degHom g = degHom 1 := by
        rw [Nat.sub_self, derivedN, degZeroSubgroup, MonoidHom.mem_ker] at hg
        simp [hg]
      let j : Fin 2 := ⟨1 - i.1, by omega⟩
      have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
      obtain ⟨u, huM, hui, huj⟩ := hpair i j hij g 1 hdeg_g
      refine ⟨u, huM, 1, M.one_mem, ?_⟩
      ext l
      simp only [Pi.mulSingle_apply, Pi.mul_apply, Pi.one_apply, inv_one, mul_one]
      by_cases hli : l = i
      · subst hli; simp [hui]
      · have hlj : l = j := by ext; dsimp [j]; omega
        subst hlj; simp [hli, huj]
    · -- Inductive step `s + 1 ≥ 3`
      have hs_ge2 : 2 ≤ s := by omega
      -- Right-fraction set `RF`
      let RF : Set (Fin (s + 1) → FreeE) := {z | ∃ u ∈ M, ∃ v ∈ M, z = u * v⁻¹}
      have hRF_inv : ∀ {z}, z ∈ RF → z⁻¹ ∈ RF := by
        rintro z ⟨u, hu, v, hv, rfl⟩
        exact ⟨v, hv, u, hu, by ext l; simp [mul_inv_rev]⟩
      -- Pair-supported multiplication rule
      have hRF_mul_pair : ∀ {w z : Fin (s + 1) → FreeE} {p q : Fin (s + 1)}, p ≠ q →
          w ∈ RF → z ∈ RF → (∀ l, l ≠ p → l ≠ q → z l = 1) → w * z ∈ RF := by
        rintro w z p q hpq ⟨u, hu, v, hv, rfl⟩ ⟨c, hc, d, hd, rfl⟩ hsupp
        have hdeg_v : degHom (v p)⁻¹ = degHom (v q)⁻¹ := by
          rw [map_inv, map_inv, hdeg v hv p q]
        obtain ⟨b, hbM, hbp, hbq⟩ := hpair p q hpq (v p)⁻¹ (v q)⁻¹ hdeg_v
        refine ⟨u * b * c, M.mul_mem (M.mul_mem hu hbM) hc,
          v * b * d, M.mul_mem (M.mul_mem hv hbM) hd, ?_⟩
        ext l
        simp only [Pi.mul_apply, Pi.inv_apply]
        by_cases hlp : l = p
        · subst hlp
          rw [hbp]
          group
        · by_cases hlq : l = q
          · subst hlq
            rw [hbq]
            group
          · have hzl : c l * (d l)⁻¹ = 1 := hsupp l hlp hlq
            rw [hzl, mul_one, mul_inv_rev, mul_inv_rev]
            have hcd : c l = d l := mul_inv_eq_one.mp hzl
            rw [hcd]
            group
      -- `{x | Pi.mulSingle i x ∈ RF}` is a subgroup of `FreeE`
      let Li : Subgroup FreeE :=
        { carrier := {x | Pi.mulSingle i x ∈ RF}
          one_mem' := ⟨1, M.one_mem, 1, M.one_mem, by ext l; simp [Pi.mulSingle_apply]⟩
          inv_mem' := fun {x} hx => by
            change Pi.mulSingle i x⁻¹ ∈ RF
            have h := hRF_inv hx
            convert h using 1
            ext l; simp [Pi.mulSingle_apply]; split_ifs <;> simp
          mul_mem' := fun {x y} hx hy => by
            change Pi.mulSingle i (x * y) ∈ RF
            let j0 : Fin (s + 1) := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
            have hij0 : i ≠ j0 := by
              intro h; have := congrArg Fin.val h; dsimp [j0] at this; split_ifs at this <;> omega
            have hsupp : ∀ l, l ≠ i → l ≠ j0 →
                (Pi.mulSingle (M := fun _ => FreeE) i y) l = 1 := fun l hli _ => by
              simp [hli]
            have h := hRF_mul_pair hij0 hx hy hsupp
            convert h using 1
            ext l; simp [Pi.mulSingle_apply]; split_ifs <;> simp }
      -- Show `derivedN (s - 1) ≤ Li`
      have hsub_eq : s + 1 - 2 = (s - 2) + 1 := by omega
      rw [hsub_eq, derivedN] at hg
      have hle : ⁅derivedN (s - 2), derivedN (s - 2)⁆ ≤ Li := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        -- Pick two distinct indices `j, k` both `≠ i`
        have hex_jk : ∃ j k : Fin (s + 1), j ≠ i ∧ k ≠ i ∧ j ≠ k := by
          let j : Fin (s + 1) := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
          let k : Fin (s + 1) :=
            ⟨if i.1 = 0 then 2 else if i.1 = 1 then 2 else 1, by split_ifs <;> omega⟩
          refine ⟨j, k, ?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp [j] at this; split_ifs at this <;> omega
          · intro h; have := congrArg Fin.val h; dsimp [k] at this; split_ifs at this <;> omega
          · intro h; have := congrArg Fin.val h; dsimp [j, k] at this
            split_ifs at this; all_goals omega
        obtain ⟨j, k, hji, hki, hjk⟩ := hex_jk
        -- Helper: projecting away a coordinate `q ≠ i` lifts any `a ∈ derivedN (s - 2)` to
        -- a pair-supported right fraction on `{i, q}`
        have hlift : ∀ (q : Fin (s + 1)), q ≠ i → ∀ a ∈ derivedN (s - 2),
            ∃ z ∈ RF, z i = a ∧ ∀ l, l ≠ i → l ≠ q → z l = 1 := by
          intro q hqi a ha
          let proj : (Fin (s + 1) → FreeE) →* (Fin s → FreeE) :=
            { toFun := fun f r => f (q.succAbove r)
              map_one' := rfl
              map_mul' := fun _ _ => rfl }
          let Mq : Submonoid (Fin s → FreeE) := M.map proj
          have hMq_diag : ∀ c : FreeE, (fun _ => c) ∈ Mq := fun c =>
            ⟨fun _ => c, hdiag c, rfl⟩
          have hMq_deg : ∀ f ∈ Mq, ∀ r₁ r₂ : Fin s,
              degHom (f r₁) = degHom (f r₂) := by
            rintro _ ⟨f, hf, rfl⟩ r₁ r₂
            exact hdeg f hf (q.succAbove r₁) (q.succAbove r₂)
          have hMq_pair : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → ∀ x' y' : FreeE,
              degHom x' = degHom y' → ∃ f ∈ Mq, f r₁ = x' ∧ f r₂ = y' := by
            intro r₁ r₂ hr x' y' hxy
            have hne : q.succAbove r₁ ≠ q.succAbove r₂ :=
              fun h => hr (q.succAbove_right_injective h)
            obtain ⟨f, hf, hf1, hf2⟩ := hpair _ _ hne x' y' hxy
            exact ⟨proj f, ⟨f, hf, rfl⟩, hf1, hf2⟩
          obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hqi.symm
          obtain ⟨u', ⟨u, huM, rfl⟩, v', ⟨v, hvM, rfl⟩, heq⟩ :=
            ih hs_ge2 Mq hMq_diag hMq_deg hMq_pair i₀ a ha
          refine ⟨u * v⁻¹, ⟨u, huM, v, hvM, rfl⟩, ?_, ?_⟩
          · have h1 := congrFun heq i₀
            simp only [Pi.mulSingle_eq_same, Pi.mul_apply, Pi.inv_apply, proj,
              MonoidHom.coe_mk, OneHom.coe_mk, hi₀] at h1
            exact h1.symm
          · intro l hli hlq
            obtain ⟨l₀, hl₀⟩ := Fin.exists_succAbove_eq hlq
            have hl₀_ne : l₀ ≠ i₀ := fun h => hli (by rw [← hl₀, h, hi₀])
            have h1 := congrFun heq l₀
            simp only [Pi.mulSingle_eq_of_ne hl₀_ne, Pi.mul_apply, Pi.inv_apply, proj,
              MonoidHom.coe_mk, OneHom.coe_mk, hl₀] at h1
            exact h1.symm
        obtain ⟨z₁, hz₁RF, hz₁i, hz₁supp⟩ := hlift j hji x hx
        obtain ⟨z₂, hz₂RF, hz₂i, hz₂supp⟩ := hlift k hki y hy
        have hz₁i_supp : ∀ l, l ≠ i → l ≠ j → z₁⁻¹ l = 1 := fun l hli hlj => by
          simp [hz₁supp l hli hlj]
        have hz₂i_supp : ∀ l, l ≠ i → l ≠ k → z₂⁻¹ l = 1 := fun l hli hlk => by
          simp [hz₂supp l hli hlk]
        have h12 : z₁ * z₂ ∈ RF := hRF_mul_pair hki.symm hz₁RF hz₂RF hz₂supp
        have h123 : z₁ * z₂ * z₁⁻¹ ∈ RF :=
          hRF_mul_pair hji.symm h12 (hRF_inv hz₁RF) hz₁i_supp
        have h1234 : z₁ * z₂ * z₁⁻¹ * z₂⁻¹ ∈ RF :=
          hRF_mul_pair hki.symm h123 (hRF_inv hz₂RF) hz₂i_supp
        change Pi.mulSingle i (x * y * x⁻¹ * y⁻¹) ∈ RF
        convert h1234 using 1
        ext l
        simp only [Pi.mulSingle_apply, Pi.mul_apply, Pi.inv_apply]
        by_cases hli : l = i
        · subst hli; simp [hz₁i, hz₂i]
        · simp only [hli, ↓reduceIte]
          by_cases hlj : l = j
          · subst hlj
            rw [hz₂supp l hji hjk]
            group
          · by_cases hlk : l = k
            · subst hlk
              rw [hz₁supp l hki hjk.symm]
              group
            · rw [hz₁supp l hli hlj, hz₂supp l hli hlk]
              group
      exact hle hg

/-- **Lemma 6.2**: For injective `a : Fin s → EuclideanSpace ℝ (Fin 2)` (`2 ≤ s`), every
element of `derivedN (s - 2)` belongs to `InLi (fun k => embed (a k)) i`. -/
lemma derivedN_le_inLi {s : ℕ} (hs : 2 ≤ s) (a : Fin s → EuclideanSpace ℝ (Fin 2))
    (ha : Function.Injective a) (i : Fin s) {g : FreeE} (hg : g ∈ derivedN (s - 2)) :
    InLi (fun k => embed (a k)) i g := by
  let aInf : Fin s → EInf := fun k => embed (a k)
  obtain ⟨u, ⟨c₁, hu⟩, v, ⟨c₂, hv⟩, heq⟩ :=
    derivedN_le_rightFrac s hs (unitMonoid aInf)
      (fun k => ⟨0, HasUnitPath.diag k⟩)
      (fun _ ⟨_, h⟩ p q => h.deg_eq p q)
      (fun p q hpq => unitMonoid_pair_surj a ha hpq) i g hg
  exact ⟨c₁, c₂, u, v, hu, hv, heq⟩

/-! ### Lemma 6.3: Coordinate-permutation averaging -/

/-- Coordinate permutation action of `Equiv.Perm (Fin ℓ)` on `EInf`. -/
noncomputable def permAct {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) (x : EInf) : EInf :=
  x.mapDomain fun n => if h : n < ℓ then (σ ⟨n, h⟩ : ℕ) else n

lemma permAct_fn_injective {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) :
    Function.Injective (fun n : ℕ => if h : n < ℓ then (σ ⟨n, h⟩ : ℕ) else n) := by
  intro m n hmn
  by_cases hm : m < ℓ <;> by_cases hn : n < ℓ
  · simp only [hm, hn, ↓reduceDIte] at hmn
    have hfin : σ ⟨m, hm⟩ = σ ⟨n, hn⟩ := Fin.ext hmn
    exact congrArg Fin.val (σ.injective hfin)
  · simp only [hm, hn, ↓reduceDIte] at hmn
    have hlt := (σ ⟨m, hm⟩).isLt
    omega
  · simp only [hm, hn, ↓reduceDIte] at hmn
    have hlt := (σ ⟨n, hn⟩).isLt
    omega
  · simpa [hm, hn] using hmn

lemma permAct_one {ℓ : ℕ} (x : EInf) : permAct (1 : Equiv.Perm (Fin ℓ)) x = x := by
  have hid : (fun n : ℕ =>
      if h : n < ℓ then ((1 : Equiv.Perm (Fin ℓ)) ⟨n, h⟩ : ℕ) else n) = id := by
    ext n; split_ifs <;> simp
  rw [permAct, hid, Finsupp.mapDomain_id]

lemma permAct_mul {ℓ : ℕ} (σ τ : Equiv.Perm (Fin ℓ)) (x : EInf) :
    permAct (σ * τ) x = permAct σ (permAct τ x) := by
  rw [permAct, permAct, permAct, ← Finsupp.mapDomain_comp]
  congr 1
  ext n
  simp only [Function.comp_apply]
  by_cases hn : n < ℓ
  · simp only [hn, ↓reduceDIte, Fin.is_lt, Equiv.Perm.mul_apply]
  · simp [hn]

lemma sqDist_permAct {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) (x y : EInf) :
    sqDist (permAct σ x) (permAct σ y) = sqDist x y := by
  let f : ℕ → ℕ := fun n => if h : n < ℓ then (σ ⟨n, h⟩ : ℕ) else n
  have hsub : permAct σ (x - y) = permAct σ x - permAct σ y :=
    (Finsupp.mapDomain.addMonoidHom f).map_sub x y
  rw [sqDist, sqDist, ← hsub, permAct]
  exact Finsupp.sum_mapDomain_index_inj (permAct_fn_injective σ)

lemma permAct_embed {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) (v : Fin ℓ → ℝ) :
    permAct σ (embed v) = embed (fun m => v (σ.symm m)) := by
  let f : ℕ → ℕ := fun n => if h : n < ℓ then (σ ⟨n, h⟩ : ℕ) else n
  have hmap : permAct σ (embed v) =
      ∑ m : Fin ℓ, Finsupp.single (σ m : ℕ) (v m) := by
    rw [permAct, embed, Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.mapDomain_single]
    simp [m.isLt]
  rw [hmap, embed]
  refine Fintype.sum_equiv σ _ _ fun m => ?_
  simp

/-- Maximum right-fraction cost across all coordinates `i : Fin s`. -/
noncomputable def maxCost {s : ℕ} (a : Fin s → EInf) (g : FreeE) : ℕ :=
  Finset.univ.sup fun i => costLi a i g

lemma maxCost_one {s : ℕ} (a : Fin s → EInf) : maxCost a 1 = 0 := by
  simp [maxCost, costLi_one]

lemma maxCost_inv {s : ℕ} {a : Fin s → EInf} {g : FreeE} (hg : ∀ i, InLi a i g) :
    maxCost a g⁻¹ = maxCost a g := by
  simp only [maxCost]
  congr 1
  ext i
  exact costLi_inv (hg i)

lemma maxCost_conj {s : ℕ} {a : Fin s → EInf} {g : FreeE} (k : FreeE)
    (hg : ∀ i, InLi a i g) : maxCost a (k * g * k⁻¹) = maxCost a g := by
  simp only [maxCost]
  congr 1
  ext i
  exact costLi_conj k (hg i)

lemma maxCost_mul_le {s : ℕ} {a : Fin s → EInf} {g₁ g₂ : FreeE}
    (h₁ : ∀ i, InLi a i g₁) (h₂ : ∀ i, InLi a i g₂) :
    maxCost a (g₁ * g₂) ≤ maxCost a g₁ + maxCost a g₂ := by
  refine Finset.sup_le fun i _ => ?_
  calc costLi a i (g₁ * g₂)
      ≤ costLi a i g₁ + costLi a i g₂ := costLi_mul_le (h₁ i) (h₂ i)
    _ ≤ maxCost a g₁ + maxCost a g₂ :=
      Nat.add_le_add (Finset.le_sup (f := fun j => costLi a j g₁) (Finset.mem_univ i))
        (Finset.le_sup (f := fun j => costLi a j g₂) (Finset.mem_univ i))

lemma maxCost_list_prod_le {s : ℕ} {a : Fin s → EInf} (l : List FreeE)
    (hl : ∀ x ∈ l, ∀ i, InLi a i x) :
    (∀ i, InLi a i l.prod) ∧ maxCost a l.prod ≤ (l.map (maxCost a)).sum := by
  induction l with
  | nil =>
    exact ⟨fun i => inLi_one a i, by simp [maxCost_one]⟩
  | cons x xs ih =>
    have hx : ∀ i, InLi a i x := hl x List.mem_cons_self
    have ⟨hxs_in, hxs_cost⟩ := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
    refine ⟨fun i => inLi_mul (hx i) (hxs_in i), ?_⟩
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact le_trans (maxCost_mul_le hx hxs_in) (Nat.add_le_add_left hxs_cost _)

lemma maxCost_list_prod_mul_inv_le {s : ℕ} {a : Fin s → EInf} {α : Type*}
    (l : List α) (f g : α → FreeE)
    (hl : ∀ x ∈ l, ∀ i, InLi a i (f x * (g x)⁻¹)) :
    (∀ i, InLi a i ((l.map f).prod * (l.map g).prod⁻¹)) ∧
    maxCost a ((l.map f).prod * (l.map g).prod⁻¹) ≤
      (l.map fun x => maxCost a (f x * (g x)⁻¹)).sum := by
  induction l with
  | nil =>
    exact ⟨fun i => by simpa using inLi_one a i, by simp [maxCost_one]⟩
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    have ⟨hxs_in, hxs_cost⟩ := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
    have hEq : (f x * (xs.map f).prod) * (g x * (xs.map g).prod)⁻¹ =
        (f x * (g x)⁻¹) * (g x * ((xs.map f).prod * (xs.map g).prod⁻¹) * (g x)⁻¹) := by
      group
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [hEq]
    have hconj_in : ∀ i, InLi a i (g x * ((xs.map f).prod * (xs.map g).prod⁻¹) * (g x)⁻¹) :=
      fun i => inLi_conj (g x) (hxs_in i)
    refine ⟨fun i => inLi_mul (hx i) (hconj_in i), ?_⟩
    calc maxCost a ((f x * (g x)⁻¹) *
            (g x * ((xs.map f).prod * (xs.map g).prod⁻¹) * (g x)⁻¹))
        ≤ maxCost a (f x * (g x)⁻¹) +
            maxCost a (g x * ((xs.map f).prod * (xs.map g).prod⁻¹) * (g x)⁻¹) :=
          maxCost_mul_le hx hconj_in
      _ = maxCost a (f x * (g x)⁻¹) + maxCost a ((xs.map f).prod * (xs.map g).prod⁻¹) := by
          rw [maxCost_conj (g x) hxs_in]
      _ ≤ maxCost a (f x * (g x)⁻¹) + (xs.map fun y => maxCost a (f y * (g y)⁻¹)).sum :=
          Nat.add_le_add_left hxs_cost _

/-- If `l₁, l₂` are permutations of each other with all entries in `H` (`H` normal), then
`l₁.prod * l₂.prod⁻¹ ∈ ⁅H, H⁆`. -/
lemma list_perm_prod_mul_inv_mem_comm_subgroup {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    {l₁ l₂ : List G} (h : l₁.Perm l₂) (hl₁ : ∀ x ∈ l₁, x ∈ H) :
    l₁.prod * l₂.prod⁻¹ ∈ ⁅H, H⁆ := by
  induction h with
  | nil => simp
  | @cons x l₁ l₂ _ ih =>
    simp only [List.prod_cons]
    have hEq : (x * l₁.prod) * (x * l₂.prod)⁻¹ =
        x * (l₁.prod * l₂.prod⁻¹) * x⁻¹ := by group
    rw [hEq]
    have _ : (⁅H, H⁆ : Subgroup G).Normal := Subgroup.commutator_normal H H
    exact Subgroup.Normal.conj_mem inferInstance _
      (ih fun y hy => hl₁ y (List.mem_cons_of_mem x hy)) x
  | @swap x y l =>
    simp only [List.prod_cons]
    have hEq : (y * (x * l.prod)) * (x * (y * l.prod))⁻¹ = y * x * y⁻¹ * x⁻¹ := by group
    rw [hEq]
    have hy : y ∈ H := hl₁ y List.mem_cons_self
    have hx : x ∈ H := hl₁ x (List.mem_cons_of_mem y List.mem_cons_self)
    exact Subgroup.commutator_mem_commutator hy hx
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    have hl₂ : ∀ x ∈ l₂, x ∈ H := fun x hx => hl₁ x (h₁₂.mem_iff.mpr hx)
    have hEq : l₁.prod * l₃.prod⁻¹ =
        (l₁.prod * l₂.prod⁻¹) * (l₂.prod * l₃.prod⁻¹) := by group
    rw [hEq]
    exact Subgroup.mul_mem _ (ih₁ hl₁) (ih₂ hl₂)

/-- If `N` is normal and `f x * (g x)⁻¹ ∈ N` for all `x ∈ l`, then
`(l.map f).prod * (l.map g).prod⁻¹ ∈ N`. -/
lemma list_prod_mul_inv_mem_normal {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {α : Type*} (l : List α) (f g : α → G) (hl : ∀ x ∈ l, f x * (g x)⁻¹ ∈ N) :
    (l.map f).prod * (l.map g).prod⁻¹ ∈ N := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hEq : (f x * (xs.map f).prod) * (g x * (xs.map g).prod)⁻¹ =
        (f x * (g x)⁻¹) * (g x * ((xs.map f).prod * (xs.map g).prod⁻¹) * (g x)⁻¹) := by
      group
    rw [hEq]
    exact N.mul_mem (hl x List.mem_cons_self)
      (Subgroup.Normal.conj_mem inferInstance _
        (ih fun y hy => hl y (List.mem_cons_of_mem x hy)) (g x))

/-- `IsHPath a d w` means `w : EInf → FreeE` turns every `q`-scaled copy of `a` into the
endpoint of a path of weight `d * q`. -/
def IsHPath {s : ℕ} (a : Fin s → EInf) (d : ℕ) (w : EInf → FreeE) : Prop :=
  ∀ (q : ℝ) (b : Fin s → EInf), IsScaledCopy a q b →
    HasPath a ((d : ℝ) * q) (fun i => w (b i))

lemma isHPath_of {s : ℕ} (a : Fin s → EInf) :
    IsHPath a 1 (fun x => FreeGroup.of x) := by
  intro q b hb
  simpa using HasPath.copy q b hb

lemma isHPath_mul_const {s : ℕ} {a : Fin s → EInf} {d : ℕ} {w : EInf → FreeE}
    (hw : IsHPath a d w) (k : FreeE) : IsHPath a d (fun x => w x * k) := by
  intro q b hb
  simpa [Pi.mul_def] using HasPath.mul (hw q b hb) (HasPath.diag (a := a) k)

lemma isHPath_list_prod {s : ℕ} {a : Fin s → EInf} {H : Type*}
    (act : H → EInf → EInf) (hiso : ∀ h x y, sqDist (act h x) (act h y) = sqDist x y)
    (L : List H) {d : ℕ} {w : EInf → FreeE} (hw : IsHPath a d w) :
    IsHPath a (L.length * d) (fun x => (L.map fun h => w (act h x)).prod) := by
  intro q b hb
  induction L with
  | nil =>
    simpa using HasPath.diag (a := a) 1
  | cons h hs ih =>
    have hb' : IsScaledCopy a q (fun i => act h (b i)) :=
      ⟨hb.1, fun i j => by rw [hiso, hb.2 i j]⟩
    have h1 := hw q (fun i => act h (b i)) hb'
    have hmul := HasPath.mul h1 ih
    have hwt : (d : ℝ) * q + ((hs.length * d : ℕ) : ℝ) * q =
        (((h :: hs).length * d : ℕ) : ℝ) * q := by
      simp [Nat.cast_mul, Nat.cast_add]
      ring
    rw [hwt] at hmul
    simpa [Pi.mul_def] using hmul

/-- **Lemma 6.3, Phase A**: Raise derived depth on all `H`-orbits inside finite `H`-invariant `Z`
from `0` to `R`. -/
lemma perm_averaging_phaseA {s : ℕ} (a : Fin s → EInf)
    {H : Type*} [Group H] [Fintype H]
    (act : H → EInf → EInf)
    (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (hiso : ∀ h x y, sqDist (act h x) (act h y) = sqDist x y)
    (Z : Finset EInf) (hZ : ∀ h : H, ∀ x ∈ Z, act h x ∈ Z) :
    ∀ R : ℕ, ∃ (d : ℕ) (w : EInf → FreeE),
      1 ≤ d ∧ IsHPath a d w ∧
      ∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) → w x * (w y)⁻¹ ∈ derivedN R := by
  intro R
  induction R with
  | zero =>
    refine ⟨1, fun x => FreeGroup.of x, le_rfl, isHPath_of a, fun x _ y _ _ => ?_⟩
    rw [derivedN, degZeroSubgroup, MonoidHom.mem_ker, map_mul, map_inv]
    simp [degHom]
  | succ r ih =>
    obtain ⟨d₀, w₀, hd₀, hw₀, hrel₀⟩ := ih
    -- Orbit-by-orbit induction on the number of remaining points in `Z \ P`
    have horbit : ∀ n : ℕ, ∀ (P : Finset EInf), P ⊆ Z →
        (∀ h : H, ∀ x ∈ P, act h x ∈ P) → (Z \ P).card ≤ n →
        ∀ (d : ℕ) (w : EInf → FreeE), 1 ≤ d → IsHPath a d w →
        (∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) → w x * (w y)⁻¹ ∈ derivedN r) →
        (∀ x ∈ P, ∀ y ∈ P, (∃ h : H, act h x = y) →
          w x * (w y)⁻¹ ∈ derivedN (r + 1)) →
        ∃ (d' : ℕ) (w' : EInf → FreeE), 1 ≤ d' ∧ IsHPath a d' w' ∧
          ∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) →
            w' x * (w' y)⁻¹ ∈ derivedN (r + 1) := by
      intro n
      induction n with
      | zero =>
        intro P hPZ _ hcard d w hd hw _ hP
        have hEq : Z = P := by
          have hemp : Z \ P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
          exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hPZ
        subst hEq
        exact ⟨d, w, hd, hw, hP⟩
      | succ n ihn =>
        intro P hPZ hPinv hcard d w hd hw hr_all hP_all
        by_cases hemp : (Z \ P).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hemp
          have hx₀Z : x₀ ∈ Z := (Finset.mem_sdiff.mp hx₀).1
          have hx₀nP : x₀ ∉ P := (Finset.mem_sdiff.mp hx₀).2
          let O : Finset EInf := Finset.univ.image fun h : H => act h x₀
          have hOZ : O ⊆ Z := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨h, _, rfl⟩
            exact hZ h x₀ hx₀Z
          have hOinv : ∀ h : H, ∀ x ∈ O, act h x ∈ O := by
            intro h x hx
            rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
            exact Finset.mem_image.mpr ⟨h * g, Finset.mem_univ _, hact_mul h g x₀⟩
          have hx₀O : x₀ ∈ O := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hact_one x₀⟩
          -- Right-normalize `w` at `x₀` and average over `L = univ.toList`
          let u : EInf → FreeE := fun x => w x * (w x₀)⁻¹
          have hu_path : IsHPath a d u := isHPath_mul_const hw (w x₀)⁻¹
          have hu_diff : ∀ x y, u x * (u y)⁻¹ = w x * (w y)⁻¹ := fun x y => by simp [u]
          let L : List H := Finset.univ.toList
          have hL_len : 1 ≤ L.length := by
            have : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
            simpa [L] using this
          let w₁ : EInf → FreeE := fun x => (L.map fun h => u (act h x)).prod
          have hw₁_path : IsHPath a (L.length * d) w₁ := isHPath_list_prod act hiso L hu_path
          have hd₁ : 1 ≤ L.length * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hw₁_pres : ∀ (G : Subgroup FreeE) [G.Normal] (S : Finset EInf),
              (∀ h : H, ∀ x ∈ S, act h x ∈ S) →
              (∀ x ∈ S, ∀ y ∈ S, (∃ h : H, act h x = y) → w x * (w y)⁻¹ ∈ G) →
              ∀ x ∈ S, ∀ y ∈ S, (∃ h : H, act h x = y) →
                w₁ x * (w₁ y)⁻¹ ∈ G := by
            intro G _ S hSinv hS x hx y hy ⟨g₀, hg₀⟩
            refine list_prod_mul_inv_mem_normal G L (fun h => u (act h x))
              (fun h => u (act h y)) fun h _ => ?_
            rw [hu_diff]
            refine hS (act h x) (hSinv h x hx) (act h y) (hSinv h y hy) ⟨h * g₀ * h⁻¹, ?_⟩
            rw [← hact_mul, show h * g₀ * h⁻¹ * h = h * g₀ by group, hact_mul, hg₀]
          have hw₁_r : ∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) →
              w₁ x * (w₁ y)⁻¹ ∈ derivedN r :=
            hw₁_pres (derivedN r) Z hZ hr_all
          have hw₁_P : ∀ x ∈ P, ∀ y ∈ P, (∃ h : H, act h x = y) →
              w₁ x * (w₁ y)⁻¹ ∈ derivedN (r + 1) :=
            hw₁_pres (derivedN (r + 1)) P hPinv hP_all
          have hw₁_O : ∀ x ∈ O, ∀ y ∈ O, w₁ x * (w₁ y)⁻¹ ∈ derivedN (r + 1) := by
            intro x hx y hy
            rcases Finset.mem_image.mp hx with ⟨gx, _, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨gy, _, rfl⟩
            let g₀ : H := gy * gx⁻¹
            have hg₀ : act g₀ (act gx x₀) = act gy x₀ := by
              rw [← hact_mul, mul_assoc, inv_mul_cancel, mul_one]
            have hLperm : L.Perm (L.map (· * g₀)) := by
              refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun h => ?_
              · exact (Finset.nodup_toList _).map (mul_left_injective g₀)
              · simp only [L, Finset.mem_toList, Finset.mem_univ, List.mem_map, true_and, true_iff]
                exact ⟨h * g₀⁻¹, by simp⟩
            have hperm_vals : (L.map fun h => u (act h (act gx x₀))).Perm
                (L.map fun h => u (act h (act gy x₀))) := by
              have h1 := hLperm.map (fun h => u (act h (act gx x₀)))
              rw [List.map_map] at h1
              convert h1 using 1
              refine List.map_congr_left fun h _ => ?_
              simp only [Function.comp_apply, hact_mul, hg₀]
            have hmem_r : ∀ v ∈ L.map (fun h => u (act h (act gx x₀))), v ∈ derivedN r := by
              intro v hv
              rcases List.mem_map.mp hv with ⟨h, _, rfl⟩
              have hu_eq : u (act h (act gx x₀)) = w (act (h * gx) x₀) * (w x₀)⁻¹ := by
                rw [← hact_mul]
              rw [hu_eq]
              exact hr_all (act (h * gx) x₀) (hZ (h * gx) x₀ hx₀Z) x₀ hx₀Z
                ⟨(h * gx)⁻¹, by rw [← hact_mul, inv_mul_cancel, hact_one]⟩
            exact list_perm_prod_mul_inv_mem_comm_subgroup (derivedN r) hperm_vals hmem_r
          -- Combine `P ∪ O`
          have hPO_sub : P ∪ O ⊆ Z := Finset.union_subset hPZ hOZ
          have hPO_inv : ∀ h : H, ∀ x ∈ P ∪ O, act h x ∈ P ∪ O := by
            intro h x hx
            rcases Finset.mem_union.mp hx with hxP | hxO
            · exact Finset.mem_union_left O (hPinv h x hxP)
            · exact Finset.mem_union_right P (hOinv h x hxO)
          have hPO_card : (Z \ (P ∪ O)).card ≤ n := by
            have hssub : Z \ (P ∪ O) ⊂ Z \ P := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left, ?_⟩
              intro heq
              have hmem : x₀ ∈ Z \ (P ∪ O) := heq ▸ hx₀
              exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right P hx₀O)
            have hlt := Finset.card_lt_card hssub
            omega
          have hPO_rel : ∀ x ∈ P ∪ O, ∀ y ∈ P ∪ O, (∃ h : H, act h x = y) →
              w₁ x * (w₁ y)⁻¹ ∈ derivedN (r + 1) := by
            intro x hx y hy ⟨h, hh⟩
            rcases Finset.mem_union.mp hx with hxP | hxO
            · exact hw₁_P x hxP y (hh ▸ hPinv h x hxP) ⟨h, hh⟩
            · exact hw₁_O x hxO y (hh ▸ hOinv h x hxO)
          exact ihn (P ∪ O) hPO_sub hPO_inv hPO_card (L.length * d) w₁ hd₁ hw₁_path
            hw₁_r hPO_rel
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hEq : Z = P := Finset.Subset.antisymm
            (Finset.sdiff_eq_empty_iff_subset.mp hemp) hPZ
          subst hEq
          exact ⟨d, w, hd, hw, hP_all⟩
    exact horbit Z.card ∅ (Finset.empty_subset Z) (fun _ _ h => absurd h (Finset.notMem_empty _))
      (by simp) d₀ w₀ hd₀ hw₀ hrel₀ (fun _ h => absurd h (Finset.notMem_empty _))

/-- **Lemma 6.3, Phase B**: Starting from `w₀` with orbit differences in `derivedN (s - 2)`
(hence in `InLi a i` for every `i`), reduce `maxCost a (w x * (w y)⁻¹) / d ≤ δ` on all
`H`-orbits in `Z`. -/
lemma perm_averaging_phaseB {s : ℕ} (a : Fin s → EInf)
    (hL : ∀ i : Fin s, ∀ g ∈ derivedN (s - 2), InLi a i g)
    {H : Type*} [Group H] [Fintype H]
    (act : H → EInf → EInf)
    (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (hiso : ∀ h x y, sqDist (act h x) (act h y) = sqDist x y)
    (Z : Finset EInf) (hZ : ∀ h : H, ∀ x ∈ Z, act h x ∈ Z)
    {d₀ : ℕ} {w₀ : EInf → FreeE} (hd₀ : 1 ≤ d₀) (hw₀ : IsHPath a d₀ w₀)
    (hrel₀ : ∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) →
      w₀ x * (w₀ y)⁻¹ ∈ derivedN (s - 2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : ℕ) (w : EInf → FreeE), 1 ≤ d ∧ IsHPath a d w ∧
      (∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) →
        w x * (w y)⁻¹ ∈ derivedN (s - 2) ∧
        (maxCost a (w x * (w y)⁻¹) : ℝ) ≤ δ * (d : ℝ)) := by
  by_cases hH1 : Fintype.card H = 1
  · refine ⟨d₀, w₀, hd₀, hw₀, fun x hx y hy ⟨h, hh⟩ => ?_⟩
    have h1 : h = 1 := by
      have _ : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp hH1.le
      exact Subsingleton.elim h 1
    subst h1
    rw [hact_one] at hh
    subst hh
    refine ⟨by simp, ?_⟩
    simp only [mul_inv_cancel, maxCost_one, Nat.cast_zero]
    positivity
  · have hH_ge2 : 2 ≤ Fintype.card H := by
      have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
      omega
    let L : List H := Finset.univ.toList
    have hL_len : L.length = Fintype.card H := by simp [L]
    have hL_ge2 : 2 ≤ L.length := hL_len ▸ hH_ge2
    have horbit : ∀ n : ℕ, ∀ (P : Finset EInf), P ⊆ Z →
        (∀ h : H, ∀ x ∈ P, act h x ∈ P) → (Z \ P).card ≤ n →
        ∀ (d : ℕ) (w : EInf → FreeE), 1 ≤ d → IsHPath a d w →
        (∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) →
          w x * (w y)⁻¹ ∈ derivedN (s - 2)) →
        (∀ x ∈ P, ∀ y ∈ P, (∃ h : H, act h x = y) →
          (maxCost a (w x * (w y)⁻¹) : ℝ) ≤ δ * (d : ℝ)) →
        ∃ (d' : ℕ) (w' : EInf → FreeE), 1 ≤ d' ∧ IsHPath a d' w' ∧
          ∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) →
            w' x * (w' y)⁻¹ ∈ derivedN (s - 2) ∧
            (maxCost a (w' x * (w' y)⁻¹) : ℝ) ≤ δ * (d' : ℝ) := by
      intro n
      induction n with
      | zero =>
        intro P hPZ _ hcard d w hd hw hZrel hPcost
        have hemp : Z \ P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        have hEq : Z = P := Finset.Subset.antisymm
          (Finset.sdiff_eq_empty_iff_subset.mp hemp) hPZ
        subst hEq
        exact ⟨d, w, hd, hw, fun x hx y hy ho => ⟨hZrel x hx y hy ho, hPcost x hx y hy ho⟩⟩
      | succ n ihn =>
        intro P hPZ hPinv hcard d w hd hw hZrel hPcost
        by_cases hemp : (Z \ P).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hemp
          have hx₀Z : x₀ ∈ Z := (Finset.mem_sdiff.mp hx₀).1
          let O : Finset EInf := Finset.univ.image fun h : H => act h x₀
          have hOZ : O ⊆ Z := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨h, _, rfl⟩
            exact hZ h x₀ hx₀Z
          have hOinv : ∀ h : H, ∀ x ∈ O, act h x ∈ O := by
            intro h x hx
            rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
            exact Finset.mem_image.mpr ⟨h * g, Finset.mem_univ _, hact_mul h g x₀⟩
          have hx₀O : x₀ ∈ O := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hact_one x₀⟩
          -- Define iterated averaging `u_k`
          let step : (EInf → FreeE) → (EInf → FreeE) := fun u x =>
            (L.map fun h => u (act h x)).prod * (u x₀)⁻¹
          let uSeq : ℕ → (EInf → FreeE) := fun k =>
            Nat.rec (fun x => w x * (w x₀)⁻¹) (fun _ u => step u) k
          let B : ℕ := O.sup fun x => maxCost a (uSeq 0 x)
          have hseq_prop : ∀ k : ℕ,
              IsHPath a (L.length ^ k * d) (uSeq k) ∧
              (∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) →
                uSeq k x * (uSeq k y)⁻¹ ∈ derivedN (s - 2)) ∧
              (∀ x ∈ O, uSeq k x ∈ derivedN (s - 2) ∧
                maxCost a (uSeq k x) ≤ (L.length - 1) ^ k * B) ∧
              (∀ x ∈ P, ∀ y ∈ P, (∃ h : H, act h x = y) →
                (maxCost a (uSeq k x * (uSeq k y)⁻¹) : ℝ) ≤
                  δ * ((L.length ^ k * d : ℕ) : ℝ)) := by
            intro k
            induction k with
            | zero =>
              refine ⟨by simpa [uSeq] using isHPath_mul_const hw (w x₀)⁻¹,
                fun x hx y hy ho => by simpa [uSeq] using hZrel x hx y hy ho,
                fun x hxO => ⟨?_, ?_⟩,
                fun x hxP y hyP ho => by simpa [uSeq] using hPcost x hxP y hyP ho⟩
              · rcases Finset.mem_image.mp hxO with ⟨g, _, rfl⟩
                exact hZrel (act g x₀) (hZ g x₀ hx₀Z) x₀ hx₀Z
                  ⟨g⁻¹, by rw [← hact_mul, inv_mul_cancel, hact_one]⟩
              · simpa [B] using Finset.le_sup (f := fun y => maxCost a (uSeq 0 y)) hxO
            | succ k ihk =>
              obtain ⟨hpath_k, hZ_k, hO_k, hP_k⟩ := ihk
              have hpath_s : IsHPath a (L.length ^ (k + 1) * d) (uSeq (k + 1)) := by
                have h1 := isHPath_mul_const
                  (isHPath_list_prod act hiso L hpath_k) (uSeq k x₀)⁻¹
                have heq : L.length * (L.length ^ k * d) = L.length ^ (k + 1) * d := by
                  rw [pow_succ']; ring
                rwa [heq] at h1
              have hdiff_s : ∀ x y, uSeq (k + 1) x * (uSeq (k + 1) y)⁻¹ =
                  (L.map fun h => uSeq k (act h x)).prod *
                  (L.map fun h => uSeq k (act h y)).prod⁻¹ := fun x y => by
                simp only [uSeq, step]
                group
              have hZ_s : ∀ x ∈ Z, ∀ y ∈ Z, (∃ h : H, act h x = y) →
                  uSeq (k + 1) x * (uSeq (k + 1) y)⁻¹ ∈ derivedN (s - 2) := by
                intro x hx y hy ⟨g₀, hg₀⟩
                rw [hdiff_s]
                refine list_prod_mul_inv_mem_normal (derivedN (s - 2)) L
                  (fun h => uSeq k (act h x)) (fun h => uSeq k (act h y)) fun h _ => ?_
                refine hZ_k (act h x) (hZ h x hx) (act h y) (hZ h y hy) ⟨h * g₀ * h⁻¹, ?_⟩
                rw [← hact_mul, show h * g₀ * h⁻¹ * h = h * g₀ by group, hact_mul, hg₀]
              have hO_s : ∀ x ∈ O, uSeq (k + 1) x ∈ derivedN (s - 2) ∧
                  maxCost a (uSeq (k + 1) x) ≤ (L.length - 1) ^ (k + 1) * B := by
                intro x hxO
                rcases Finset.mem_image.mp hxO with ⟨g, _, rfl⟩
                have hg_inv_mem : g⁻¹ ∈ L := by simp [L]
                obtain ⟨L₁, L₂, hLsplit⟩ := List.append_of_mem hg_inv_mem
                have hlen12 : L₁.length + L₂.length = L.length - 1 := by
                  have h := congrArg List.length hLsplit
                  simp only [List.length_append, List.length_cons] at h
                  omega
                have hact_eq : act g⁻¹ (act g x₀) = x₀ := by
                  rw [← hact_mul, inv_mul_cancel, hact_one]
                let P₁ : FreeE := (L₁.map fun h => uSeq k (act h (act g x₀))).prod
                let Q₁ : FreeE := (L₂.map fun h => uSeq k (act h (act g x₀))).prod
                let a₀ : FreeE := uSeq k x₀
                have hsplit_val : uSeq (k + 1) (act g x₀) = P₁ * (a₀ * Q₁ * a₀⁻¹) := by
                  have hdef : uSeq (k + 1) (act g x₀) =
                      (L.map fun h => uSeq k (act h (act g x₀))).prod * a₀⁻¹ := rfl
                  rw [hdef, hLsplit, List.map_append, List.map_cons, List.prod_append,
                    List.prod_cons, hact_eq]
                  simp only [P₁, Q₁, a₀]
                  group
                have hP₁_mem : P₁ ∈ derivedN (s - 2) :=
                  Subgroup.list_prod_mem _ fun v hv => by
                    rcases List.mem_map.mp hv with ⟨h, _, rfl⟩
                    exact (hO_k _ (hOinv h _ hxO)).1
                have hQ₁_mem : Q₁ ∈ derivedN (s - 2) :=
                  Subgroup.list_prod_mem _ fun v hv => by
                    rcases List.mem_map.mp hv with ⟨h, _, rfl⟩
                    exact (hO_k _ (hOinv h _ hxO)).1
                have ha₀_mem : a₀ ∈ derivedN (s - 2) := (hO_k x₀ hx₀O).1
                have hmem_s : uSeq (k + 1) (act g x₀) ∈ derivedN (s - 2) := by
                  rw [hsplit_val]
                  exact (derivedN (s - 2)).mul_mem hP₁_mem
                    (Subgroup.Normal.conj_mem inferInstance _ hQ₁_mem a₀)
                have hP₁_cost : maxCost a P₁ ≤ L₁.length * ((L.length - 1) ^ k * B) := by
                  have ⟨_, hle⟩ := maxCost_list_prod_le (a := a)
                    (L₁.map fun h => uSeq k (act h (act g x₀)))
                    fun v hv i => by
                      rcases List.mem_map.mp hv with ⟨h, _, rfl⟩
                      exact hL i _ (hO_k _ (hOinv h _ hxO)).1
                  calc maxCost a P₁
                      ≤ ((L₁.map fun h => uSeq k (act h (act g x₀))).map
                          (maxCost a)).sum := hle
                    _ ≤ ((L₁.map fun h => uSeq k (act h (act g x₀))).map (maxCost a)).length *
                          ((L.length - 1) ^ k * B) := by
                        refine List.sum_le_card_nsmul _ _ fun m hm => ?_
                        rcases List.mem_map.mp hm with ⟨v, hv, rfl⟩
                        rcases List.mem_map.mp hv with ⟨h, _, rfl⟩
                        exact (hO_k _ (hOinv h _ hxO)).2
                    _ = L₁.length * ((L.length - 1) ^ k * B) := by simp
                have hQ₁_cost : maxCost a Q₁ ≤ L₂.length * ((L.length - 1) ^ k * B) := by
                  have ⟨_, hle⟩ := maxCost_list_prod_le (a := a)
                    (L₂.map fun h => uSeq k (act h (act g x₀)))
                    fun v hv i => by
                      rcases List.mem_map.mp hv with ⟨h, _, rfl⟩
                      exact hL i _ (hO_k _ (hOinv h _ hxO)).1
                  calc maxCost a Q₁
                      ≤ ((L₂.map fun h => uSeq k (act h (act g x₀))).map
                          (maxCost a)).sum := hle
                    _ ≤ ((L₂.map fun h => uSeq k (act h (act g x₀))).map (maxCost a)).length *
                          ((L.length - 1) ^ k * B) := by
                        refine List.sum_le_card_nsmul _ _ fun m hm => ?_
                        rcases List.mem_map.mp hm with ⟨v, hv, rfl⟩
                        rcases List.mem_map.mp hv with ⟨h, _, rfl⟩
                        exact (hO_k _ (hOinv h _ hxO)).2
                    _ = L₂.length * ((L.length - 1) ^ k * B) := by simp
                refine ⟨hmem_s, ?_⟩
                rw [hsplit_val]
                have hP₁_in : ∀ i, InLi a i P₁ := fun i => hL i _ hP₁_mem
                have hQ₁_in : ∀ i, InLi a i Q₁ := fun i => hL i _ hQ₁_mem
                have hconj_in : ∀ i, InLi a i (a₀ * Q₁ * a₀⁻¹) :=
                  fun i => inLi_conj a₀ (hQ₁_in i)
                calc maxCost a (P₁ * (a₀ * Q₁ * a₀⁻¹))
                    ≤ maxCost a P₁ + maxCost a (a₀ * Q₁ * a₀⁻¹) :=
                        maxCost_mul_le hP₁_in hconj_in
                  _ = maxCost a P₁ + maxCost a Q₁ := by rw [maxCost_conj a₀ hQ₁_in]
                  _ ≤ L₁.length * ((L.length - 1) ^ k * B) +
                        L₂.length * ((L.length - 1) ^ k * B) :=
                        Nat.add_le_add hP₁_cost hQ₁_cost
                  _ = (L₁.length + L₂.length) * ((L.length - 1) ^ k * B) := by ring
                  _ = (L.length - 1) ^ (k + 1) * B := by rw [hlen12, pow_succ']; ring
              have hP_s : ∀ x ∈ P, ∀ y ∈ P, (∃ h : H, act h x = y) →
                  (maxCost a (uSeq (k + 1) x * (uSeq (k + 1) y)⁻¹) : ℝ) ≤
                    δ * ((L.length ^ (k + 1) * d : ℕ) : ℝ) := by
                intro x hxP y hyP ⟨g₀, hg₀⟩
                rw [hdiff_s]
                have hin : ∀ h ∈ L, ∀ i,
                    InLi a i (uSeq k (act h x) * (uSeq k (act h y))⁻¹) := by
                  intro h _ i
                  refine hL i _ (hZ_k _ (hZ h x (hPZ hxP)) _ (hZ h y (hPZ hyP))
                    ⟨h * g₀ * h⁻¹, ?_⟩)
                  rw [← hact_mul, show h * g₀ * h⁻¹ * h = h * g₀ by group, hact_mul, hg₀]
                have ⟨_, hle⟩ := maxCost_list_prod_mul_inv_le L
                  (fun h => uSeq k (act h x)) (fun h => uSeq k (act h y)) hin
                have hsum_le : ((L.map fun h =>
                    maxCost a (uSeq k (act h x) * (uSeq k (act h y))⁻¹)).sum : ℝ) ≤
                    (L.length : ℝ) * (δ * ((L.length ^ k * d : ℕ) : ℝ)) := by
                  have hmap : ∀ h ∈ L,
                      (maxCost a (uSeq k (act h x) * (uSeq k (act h y))⁻¹) : ℝ) ≤
                        δ * ((L.length ^ k * d : ℕ) : ℝ) := by
                    intro h _
                    refine hP_k (act h x) (hPinv h x hxP) (act h y) (hPinv h y hyP)
                      ⟨h * g₀ * h⁻¹, ?_⟩
                    rw [← hact_mul, show h * g₀ * h⁻¹ * h = h * g₀ by group,
                      hact_mul, hg₀]
                  have hgen : ∀ (M : List H), (∀ h ∈ M,
                      (maxCost a (uSeq k (act h x) * (uSeq k (act h y))⁻¹) : ℝ) ≤
                        δ * ((L.length ^ k * d : ℕ) : ℝ)) →
                      ((M.map fun h =>
                        maxCost a (uSeq k (act h x) * (uSeq k (act h y))⁻¹)).sum : ℝ) ≤
                      (M.length : ℝ) * (δ * ((L.length ^ k * d : ℕ) : ℝ)) := by
                    intro M hM
                    induction M with
                    | nil => simp
                    | cons h ms ihm =>
                      simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons]
                      have h1 := hM h List.mem_cons_self
                      have h2 := ihm fun m hm => hM m (List.mem_cons_of_mem h hm)
                      linarith
                  exact hgen L hmap
                have hcast : (L.length : ℝ) * (δ * ((L.length ^ k * d : ℕ) : ℝ)) =
                    δ * ((L.length ^ (k + 1) * d : ℕ) : ℝ) := by
                  simp [Nat.cast_mul, Nat.cast_pow, pow_succ']
                  ring
                exact le_trans (by exact_mod_cast hle) (hcast ▸ hsum_le)
              exact ⟨hpath_s, hZ_s, hO_s, hP_s⟩
          -- Pick `k` large enough that `2 * B * ((L.length - 1)/L.length)^k ≤ δ * d`
          have hLpos : (0 : ℝ) < (L.length : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hL_ge2)
          have hratio_lt : ((L.length - 1 : ℕ) : ℝ) / (L.length : ℝ) < 1 := by
            rw [div_lt_one hLpos]
            have : L.length - 1 < L.length := by omega
            exact_mod_cast this
          have hex_k : ∃ k : ℕ,
              ((2 * ((L.length - 1) ^ k * B) : ℕ) : ℝ) ≤
                δ * ((L.length ^ k * d : ℕ) : ℝ) := by
            by_cases hB0 : B = 0
            · refine ⟨0, ?_⟩
              simp [hB0]
              positivity
            · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB0
              have hdpos : (0 : ℝ) < (d : ℝ) := by
                exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
              obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
                (div_pos (mul_pos hδ hdpos) (by positivity : 0 < 2 * (B : ℝ))) hratio_lt
              refine ⟨k, ?_⟩
              rw [div_pow, lt_div_iff₀ (by positivity : 0 < 2 * (B : ℝ))] at hk
              have hLk : (0 : ℝ) < (L.length : ℝ) ^ k := pow_pos hLpos k
              have h1 :
                  (((L.length - 1 : ℕ) : ℝ) ^ k / (L.length : ℝ) ^ k) * (2 * (B : ℝ)) <
                    δ * (d : ℝ) := hk
              have h2 : (((L.length - 1 : ℕ) : ℝ) ^ k * (2 * (B : ℝ))) <
                  δ * (d : ℝ) * (L.length : ℝ) ^ k := by
                rwa [div_mul_eq_mul_div, div_lt_iff₀ hLk] at h1
              simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              linarith
          obtain ⟨k, hk⟩ := hex_k
          obtain ⟨hpath_k, hZ_k, hO_k, hP_k⟩ := hseq_prop k
          have hdk : 1 ≤ L.length ^ k * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hPO_sub : P ∪ O ⊆ Z := Finset.union_subset hPZ hOZ
          have hPO_inv : ∀ h : H, ∀ x ∈ P ∪ O, act h x ∈ P ∪ O := by
            intro h x hx
            rcases Finset.mem_union.mp hx with hxP | hxO
            · exact Finset.mem_union_left O (hPinv h x hxP)
            · exact Finset.mem_union_right P (hOinv h x hxO)
          have hPO_card : (Z \ (P ∪ O)).card ≤ n := by
            have hssub : Z \ (P ∪ O) ⊂ Z \ P := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left, ?_⟩
              intro heq
              have hmem : x₀ ∈ Z \ (P ∪ O) := heq ▸ hx₀
              exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right P hx₀O)
            have hlt := Finset.card_lt_card hssub
            omega
          have hPO_cost : ∀ x ∈ P ∪ O, ∀ y ∈ P ∪ O, (∃ h : H, act h x = y) →
              (maxCost a (uSeq k x * (uSeq k y)⁻¹) : ℝ) ≤
                δ * ((L.length ^ k * d : ℕ) : ℝ) := by
            intro x hx y hy ⟨h, hh⟩
            rcases Finset.mem_union.mp hx with hxP | hxO
            · exact hP_k x hxP y (hh ▸ hPinv h x hxP) ⟨h, hh⟩
            · have hyO : y ∈ O := hh ▸ hOinv h x hxO
              have hx_in : ∀ i, InLi a i (uSeq k x) := fun i => hL i _ (hO_k x hxO).1
              have hy_in : ∀ i, InLi a i (uSeq k y) := fun i => hL i _ (hO_k y hyO).1
              have hle :
                  maxCost a (uSeq k x * (uSeq k y)⁻¹) ≤ 2 * ((L.length - 1) ^ k * B) := by
                calc maxCost a (uSeq k x * (uSeq k y)⁻¹)
                    ≤ maxCost a (uSeq k x) + maxCost a (uSeq k y)⁻¹ :=
                      maxCost_mul_le hx_in (fun i => inLi_inv (hy_in i))
                  _ = maxCost a (uSeq k x) + maxCost a (uSeq k y) := by rw [maxCost_inv hy_in]
                  _ ≤ (L.length - 1) ^ k * B + (L.length - 1) ^ k * B :=
                      Nat.add_le_add (hO_k x hxO).2 (hO_k y hyO).2
                  _ = 2 * ((L.length - 1) ^ k * B) := by ring
              exact le_trans (by exact_mod_cast hle) hk
          exact ihn (P ∪ O) hPO_sub hPO_inv hPO_card (L.length ^ k * d) (uSeq k) hdk
            hpath_k hZ_k hPO_cost
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hEq : Z = P := Finset.Subset.antisymm
            (Finset.sdiff_eq_empty_iff_subset.mp hemp) hPZ
          subst hEq
          exact ⟨d, w, hd, hw,
            fun x hx y hy ho => ⟨hZrel x hx y hy ho, hPcost x hx y hy ho⟩⟩
    exact horbit Z.card ∅ (Finset.empty_subset Z) (fun _ _ h => absurd h (Finset.notMem_empty _))
      (by simp) d₀ w₀ hd₀ hw₀ hrel₀ (fun _ h => absurd h (Finset.notMem_empty _))

/-! ### Proposition 6.4: Two-scale permutation configs → equal-endpoint paths -/

/-- **Proposition 6.4**: Given injective `a : Fin s → EuclideanSpace ℝ (Fin 2)` (`2 ≤ s`) and
two configurations `f, g : Fin s → (Fin ℓ → ℝ)` that are coordinate-wise permutations of
each other with squared-distance scales `1` and `q ≥ 0`, for any `δ > 0` there exist two paths
with the same endpoint and weights `wP > 0`, `wQ ≤ (q + s * δ) * wP`. -/
theorem two_scale_perm_to_equal_paths {s ℓ : ℕ} (hs : 2 ≤ s)
    (a : Fin s → EuclideanSpace ℝ (Fin 2)) (ha : Function.Injective a)
    {q : ℝ} (hq : 0 ≤ q) (f g : Fin s → (Fin ℓ → ℝ))
    (hperm : ∀ i, ∃ σ : Equiv.Perm (Fin ℓ), ∀ m, g i m = f i (σ m))
    (hf : ∀ i j, ∑ m : Fin ℓ, (f i m - f j m) ^ 2 = dist (a i) (a j) ^ 2)
    (hg : ∀ i j, ∑ m : Fin ℓ, (g i m - g j m) ^ 2 = q * dist (a i) (a j) ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (endpoint : Fin s → FreeE) (wP wQ : ℝ),
      0 < wP ∧
      HasPath (fun k => embed (a k)) wP endpoint ∧
      HasPath (fun k => embed (a k)) wQ endpoint ∧
      wQ ≤ (q + (s : ℝ) * δ) * wP := by
  let aInf : Fin s → EInf := fun k => embed (a k)
  have hsq_a : ∀ i j, sqDist (aInf i) (aInf j) = dist (a i) (a j) ^ 2 := fun i j => by
    rw [sqDist_embed, EuclideanSpace.dist_sq_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Real.dist_eq, sq_abs]
  let Z : Finset EInf := Finset.univ.biUnion fun i : Fin s =>
    Finset.univ.image fun σ : Equiv.Perm (Fin ℓ) => permAct σ (embed (f i))
  have hZ_inv : ∀ σ : Equiv.Perm (Fin ℓ), ∀ x ∈ Z, permAct σ x ∈ Z := by
    intro σ x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hx'⟩
    rcases Finset.mem_image.mp hx' with ⟨τ, _, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨σ * τ,
      Finset.mem_univ _, ?_⟩⟩
    rw [permAct_mul]
  have hf_mem : ∀ i : Fin s, embed (f i) ∈ Z := fun i =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, permAct_one _⟩⟩
  have hg_orbit : ∀ i : Fin s,
      ∃ σ : Equiv.Perm (Fin ℓ), permAct σ (embed (f i)) = embed (g i) := by
    intro i
    obtain ⟨σ, hσ⟩ := hperm i
    refine ⟨σ⁻¹, ?_⟩
    rw [permAct_embed]
    congr 1
    ext m
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
    exact (hσ m).symm
  have hg_mem : ∀ i : Fin s, embed (g i) ∈ Z := fun i => by
    obtain ⟨σ, hσ⟩ := hg_orbit i
    rw [← hσ]
    exact hZ_inv σ _ (hf_mem i)
  obtain ⟨d₀, w₀, hd₀, hw₀, hrel₀⟩ := perm_averaging_phaseA aInf permAct permAct_one
    permAct_mul sqDist_permAct Z hZ_inv (s - 2)
  obtain ⟨d, w, hd, hw, hcost⟩ := perm_averaging_phaseB aInf
    (fun i g hg => derivedN_le_inLi hs a ha i hg) permAct permAct_one permAct_mul sqDist_permAct
    Z hZ_inv hd₀ hw₀ hrel₀ hδ
  let F : Fin s → FreeE := fun i => w (embed (f i))
  let G : Fin s → FreeE := fun i => w (embed (g i))
  have hF_path : HasPath aInf (d : ℝ) F := by
    have hf_copy : IsScaledCopy aInf 1 (fun i => embed (f i)) :=
      ⟨zero_le_one, fun i j => by rw [one_mul, sqDist_embed, hf i j, hsq_a i j]⟩
    simpa using hw 1 (fun i => embed (f i)) hf_copy
  have hG_path : HasPath aInf ((d : ℝ) * q) G := by
    have hg_copy : IsScaledCopy aInf q (fun i => embed (g i)) :=
      ⟨hq, fun i j => by rw [sqDist_embed, hg i j, hsq_a i j]⟩
    exact hw q (fun i => embed (g i)) hg_copy
  -- For each `i`, `G i⁻¹ * F i = (G i)⁻¹ * (F i * (G i)⁻¹) * G i ∈ derivedN (s - 2)`
  -- with `costLi aInf i (G i⁻¹ * F i) = costLi aInf i (F i * (G i)⁻¹) ≤ maxCost ≤ δ * d`
  let D : Fin s → FreeE := fun i => (G i)⁻¹ * F i
  have hD_in : ∀ i, InLi aInf i (D i) := by
    intro i
    obtain ⟨hmem, _⟩ := hcost (embed (f i)) (hf_mem i) (embed (g i)) (hg_mem i) (hg_orbit i)
    have hconj : D i = (G i)⁻¹ * (F i * (G i)⁻¹) * ((G i)⁻¹)⁻¹ := by
      simp only [D]; group
    rw [hconj]
    exact inLi_conj (G i)⁻¹ (derivedN_le_inLi hs a ha i hmem)
  have hD_cost : ∀ i, (costLi aInf i (D i) : ℝ) ≤ δ * (d : ℝ) := by
    intro i
    obtain ⟨hmem, hle⟩ := hcost (embed (f i)) (hf_mem i) (embed (g i)) (hg_mem i) (hg_orbit i)
    have hconj : D i = (G i)⁻¹ * (F i * (G i)⁻¹) * ((G i)⁻¹)⁻¹ := by
      simp only [D]; group
    have hceq : costLi aInf i (D i) = costLi aInf i (F i * (G i)⁻¹) := by
      rw [hconj]
      exact costLi_conj (G i)⁻¹ (derivedN_le_inLi hs a ha i hmem)
    have hle_max : costLi aInf i (F i * (G i)⁻¹) ≤ maxCost aInf (F i * (G i)⁻¹) :=
      Finset.le_sup (f := fun j => costLi aInf j (F i * (G i)⁻¹)) (Finset.mem_univ i)
    rw [hceq]
    exact le_trans (by exact_mod_cast hle_max) hle
  obtain ⟨c₁, c₂, u, v, hcsum, hu, hv, hDeq⟩ := tuple_right_frac D hD_in
  have hFV_eq_GU : F * v = G * u := by
    ext i
    have hi := congrFun hDeq i
    simp only [D, Pi.mul_apply, Pi.inv_apply] at hi ⊢
    calc F i * v i = G i * ((G i)⁻¹ * F i) * v i := by group
      _ = G i * (u i * (v i)⁻¹) * v i := by rw [hi]
      _ = G i * u i := by group
  have hP : HasPath aInf ((d : ℝ) + (c₂ : ℝ)) (F * v) := HasPath.mul hF_path hv.toHasPath
  have hQ : HasPath aInf ((d : ℝ) * q + (c₁ : ℝ)) (F * v) := by
    rw [hFV_eq_GU]
    exact HasPath.mul hG_path hu.toHasPath
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hwP_pos : 0 < (d : ℝ) + (c₂ : ℝ) := by positivity
  have hc₁_le : (c₁ : ℝ) ≤ (s : ℝ) * (δ * (d : ℝ)) := by
    have h1 : (c₁ : ℝ) ≤ ∑ i : Fin s, (costLi aInf i (D i) : ℝ) := by
      have hle' : c₁ ≤ ∑ i : Fin s, costLi aInf i (D i) :=
        le_trans (Nat.le_add_right c₁ c₂) hcsum
      exact_mod_cast hle'
    have h2 : ∑ i : Fin s, (costLi aInf i (D i) : ℝ) ≤ ∑ _i : Fin s, (δ * (d : ℝ)) :=
      Finset.sum_le_sum fun i _ => hD_cost i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    exact le_trans h1 h2
  refine ⟨F * v, (d : ℝ) + (c₂ : ℝ), (d : ℝ) * q + (c₁ : ℝ), hwP_pos, hP, hQ, ?_⟩
  have hc₂_nonneg : (0 : ℝ) ≤ (c₂ : ℝ) := Nat.cast_nonneg c₂
  have hqs_nonneg : 0 ≤ q + (s : ℝ) * δ := by positivity
  nlinarith

/-- Combining Propositions 5.1 and 6.4: if an injective 5-point planar configuration admits
two-scale permutation-equivalent embeddings for every `η > 0`, then it is Euclidean Ramsey. -/
theorem ramsey_of_two_scale_perm (a : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (ha : Function.Injective a)
    (htwo : ∀ η : ℝ, 0 < η →
      ∃ (ℓ : ℕ) (_ : 0 < ℓ) (f g : Fin 5 → (Fin ℓ → ℝ)),
      (∀ i, ∃ σ : Equiv.Perm (Fin ℓ), ∀ m, g i m = f i (σ m)) ∧
      (∀ i j, ∑ m : Fin ℓ, (f i m - f j m) ^ 2 = dist (a i) (a j) ^ 2) ∧
      (∀ i j, ∑ m : Fin ℓ, (g i m - g j m) ^ 2 = (η / (1 + η)) * dist (a i) (a j) ^ 2))
    (colors : ℕ) (hcolors : 1 ≤ colors) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ c : EuclideanSpace ℝ (Fin D) → Fin colors,
      ∃ b : Fin 5 → EuclideanSpace ℝ (Fin D),
        (∀ i j, dist (b i) (b j) = dist (a i) (a j)) ∧ ∃ k, ∀ i, c (b i) = k := by
  let aInf : Fin 5 → EInf := fun k => embed (a k)
  have hsq_a : ∀ i j, sqDist (aInf i) (aInf j) = dist (a i) (a j) ^ 2 := fun i j => by
    rw [sqDist_embed, EuclideanSpace.dist_sq_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Real.dist_eq, sq_abs]
  have hpaths : ∀ N : ℕ, 1 ≤ N → ∃ (g : Fin 5 → FreeE) (wP wQ : ℝ),
      0 < wP ∧ HasPath aInf wP g ∧ HasPath aInf wQ g ∧ wQ < wP / N := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    let η : ℝ := 1 / (2 * (N : ℝ))
    have hη : 0 < η := by positivity
    obtain ⟨ℓ, _, f, g, hperm, hf, hg⟩ := htwo η hη
    let δ : ℝ := 1 / (10 * (N : ℝ))
    have hδ : 0 < δ := by positivity
    have hq_nonneg : 0 ≤ η / (1 + η) := by positivity
    obtain ⟨ep, wP, wQ, hwP, hP, hQ, hratio⟩ :=
      two_scale_perm_to_equal_paths (by decide : 2 ≤ 5) a ha hq_nonneg f g hperm hf hg hδ
    have hlt : η / (1 + η) + (5 : ℝ) * δ < 1 / (N : ℝ) := by
      have h1 : η / (1 + η) < η := by
        rw [div_lt_iff₀ (by positivity : 0 < 1 + η)]
        nlinarith
      have h2 : η + (5 : ℝ) * δ = 1 / (N : ℝ) := by
        simp only [η, δ]
        field_simp
        ring
      linarith
    refine ⟨ep, wP, wQ, hwP, hP, hQ, ?_⟩
    calc wQ ≤ (η / (1 + η) + (5 : ℝ) * δ) * wP := hratio
      _ < (1 / (N : ℝ)) * wP := mul_lt_mul_of_pos_right hlt hwP
      _ = wP / (N : ℝ) := by ring
  obtain ⟨D, hD, hcol⟩ := path_criterion_ramsey aInf hpaths colors hcolors
  refine ⟨D, hD, fun c => ?_⟩
  obtain ⟨b, hdist_sq, hk⟩ := hcol c
  refine ⟨b, fun i j => ?_, hk⟩
  have hsq : dist (b i) (b j) ^ 2 = dist (a i) (a j) ^ 2 := by
    rw [hdist_sq i j, hsq_a i j]
  have h1 : 0 ≤ dist (b i) (b j) := dist_nonneg
  have h2 : 0 ≤ dist (a i) (a j) := dist_nonneg
  nlinarith

/-- Main theorem (Sections 1–6 combined): every nonempty configuration of at most five
distinct points on a circle in `ℝ²` is Euclidean Ramsey. -/
theorem at_most_five_circle_points_ramsey_proof {s : ℕ}
    (a : Fin s → EuclideanSpace ℝ (Fin 2))
    (hs : 0 < s) (hs5 : s ≤ 5) (ha : Function.Injective a)
    (hsphere : ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, ∀ i, dist (a i) c = r) :
    ∀ colors : ℕ, 2 ≤ colors → ∃ D : ℕ, 1 ≤ D ∧
      ∀ c : EuclideanSpace ℝ (Fin D) → Fin colors,
        ∃ b : Fin s → EuclideanSpace ℝ (Fin D),
          (∀ i j, dist (b i) (b j) = dist (a i) (a j)) ∧
            ∃ k : Fin colors, ∀ i, c (b i) = k := by
  intro colors hcolors
  by_cases hs1 : s = 1
  · refine ⟨1, le_rfl, fun c => ⟨fun _ => 0, fun i j => ?_, c 0, fun _ => rfl⟩⟩
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp
  · have hs2 : 2 ≤ s := by omega
    obtain ⟨c₀, r, hr_eq⟩ := hsphere
    let a' : Fin s → EuclideanSpace ℝ (Fin 2) := fun i => a i - c₀
    have ha'_dist : ∀ i j, dist (a' i) (a' j) = dist (a i) (a j) := fun i j =>
      dist_sub_right (a i) (a j) c₀
    have ha'_circ : ∀ i, dist (a' i) 0 = r := fun i => by
      simpa [a', dist_eq_norm] using hr_eq i
    have ha'_inj : Function.Injective a' := fun i j hij =>
      ha (sub_left_injective hij)
    have hr_pos : 0 < r := by
      let i0 : Fin s := ⟨0, by omega⟩
      let i1 : Fin s := ⟨1, by omega⟩
      have hne : i0 ≠ i1 := by
        intro h
        have := congrArg Fin.val h
        dsimp [i0, i1] at this
        omega
      have hpos : 0 < dist (a' i0) (a' i1) := dist_pos.mpr fun h => hne (ha'_inj h)
      have htri : dist (a' i0) (a' i1) ≤ dist (a' i0) 0 + dist 0 (a' i1) :=
        dist_triangle (a' i0) 0 (a' i1)
      rw [dist_comm 0 (a' i1), ha'_circ i0, ha'_circ i1] at htri
      linarith
    obtain ⟨a₅, ha₅_inj, ha₅_circ, ha₅_ext⟩ :=
      extend_circle_points_to_five hs2 hs5 a' ha'_inj hr_pos ha'_circ
    obtain ⟨D, hD, hcol⟩ := ramsey_of_two_scale_perm a₅ ha₅_inj
      (fun η hη => exists_two_scale_perm_configs a₅ r hr_pos ha₅_circ ha₅_inj η hη)
      colors (by omega)
    refine ⟨D, hD, fun c => ?_⟩
    obtain ⟨b₅, hb₅_dist, k, hk⟩ := hcol c
    refine ⟨fun i => b₅ (Fin.castLE hs5 i), fun i j => ?_, k, fun i => hk (Fin.castLE hs5 i)⟩
    rw [hb₅_dist, ha₅_ext i, ha₅_ext j, ha'_dist i j]

end FormalConjecturesProofs.EuclideanRamseyCircle
