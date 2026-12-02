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

public import FormalConjectures.Paper.HallRatioConjecture
public import FormalConjecturesProofs.HallRatio.Lemmas

/-!
# Hall Ratio Conjecture — Join Construction and Main Proof

This file defines the graph join `sigmaJoin` of a family of finite graphs and proves:
1. `sigmaJoin_fractionalChromaticNumber_ge`: the fractional chromatic number of `sigmaJoin G`
   is at least `∑ i, |V(G i)| / α(G i)`.
2. `sigmaJoin_hallRatio_le_of_indep`: if each `G i` has large independent sets on small vertex
   subsets (from high girth) and on arbitrary subsets (from bounded degree), then
   `hallRatio (sigmaJoin G) ≤ 4 * Δ`.
3. `hall_ratio_unbounded_of_exists`: combines the two bounds with the existence of high-girth,
   bounded-degree graphs of small independence ratio.
-/

@[expose] public section

open SimpleGraph Finset

namespace FormalConjecturesProofs.HallRatio

/-- The join of a family of graphs `G i` indexed by `ι`: vertices in the same fiber keep
their adjacency in `G i`, while vertices in distinct fibers are always adjacent. -/
def sigmaJoin {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj x y := ∀ h : x.1 = y.1, (G x.1).Adj x.2 (h ▸ y.2)
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ hxy h
    dsimp only at h
    subst h
    exact (G _).symm.symm _ _ (hxy rfl)⟩
  loopless := ⟨fun x hx => (G x.1).loopless.irrefl x.2 (hx rfl)⟩

lemma sigmaJoin_adj_same {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    {i : ι} {u v : V i} :
    (sigmaJoin G).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v :=
  ⟨fun h => by exact h rfl, fun h => by intro h'; cases h'; exact h⟩

lemma sigmaJoin_adj_ne {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    {x y : Σ i, V i} (h : x.1 ≠ y.1) :
    (sigmaJoin G).Adj x y := by
  intro h'
  exact absurd h' h

lemma sigmaJoin_isIndepSet_fst_eq {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    {S : Set (Σ i, V i)} (hS : (sigmaJoin G).IsIndepSet S)
    {x y : Σ i, V i} (hx : x ∈ S) (hy : y ∈ S) :
    x.1 = y.1 := by
  by_contra hne
  have hxy : x ≠ y := fun h => hne (congrArg Sigma.fst h)
  exact hS hx hy hxy (sigmaJoin_adj_ne G hne)

lemma indepNum_pos_of_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) [Nonempty V] :
    0 < G.indepNum := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : G.IsIndepSet (({v} : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  have hle : ({v} : Finset V).card ≤ G.indepNum := h1.card_le_indepNum
  simp only [Finset.card_singleton] at hle
  exact hle

lemma hallRatio_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    0 ≤ HallRatioConjecture.hallRatio G := by
  unfold HallRatioConjecture.hallRatio
  apply Real.sSup_nonneg
  rintro r ⟨S, _, rfl⟩
  positivity

/-- Lower bound on the fractional chromatic number of `sigmaJoin G`:
`∑ i, (m i : ℝ) / ((G i).indepNum : ℝ) ≤ (sigmaJoin G).fractionalChromaticNumber`. -/
theorem sigmaJoin_fractionalChromaticNumber_ge {Δ : ℕ} {m : Fin Δ → ℕ}
    (hm : ∀ i, 1 ≤ m i) (G : ∀ i : Fin Δ, SimpleGraph (Fin (m i))) :
    ∑ i : Fin Δ, (m i : ℝ) / ((G i).indepNum : ℝ) ≤
      (sigmaJoin G).fractionalChromaticNumber := by
  apply le_csInf (sigmaJoin G).fractionalColoringWeights_nonempty
  rintro t ⟨w, hw, rfl⟩
  let ℱ : Fin Δ → Finset (Finset (Σ j, Fin (m j))) := fun i =>
    Finset.univ.filter fun S => S.Nonempty ∧ ∀ x ∈ S, x.1 = i
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ))) ℱ := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hSi hSj
    obtain ⟨x, hx⟩ := hSi.1
    exact hij ((hSi.2 x hx).symm.trans (hSj.2 x hx))
  have hsum_le : ∑ i : Fin Δ, ∑ S ∈ ℱ i, w S ≤ ∑ S, w S := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg hw.nonneg
  refine le_trans ?_ hsum_le
  apply Finset.sum_le_sum
  intro i _
  have : Nonempty (Fin (m i)) := ⟨⟨0, hm i⟩⟩
  have hα_pos : (0 : ℝ) < ((G i).indepNum : ℝ) :=
    Nat.cast_pos.mpr (indepNum_pos_of_nonempty (G i))
  rw [div_le_iff₀ hα_pos, mul_comm]
  have hcover : (m i : ℝ) ≤ ∑ u : Fin (m i),
      ∑ S ∈ (ℱ i).filter (fun S => (⟨i, u⟩ : Σ j, Fin (m j)) ∈ S), w S := by
    calc (m i : ℝ) = ∑ _u : Fin (m i), (1 : ℝ) := by simp
      _ ≤ ∑ u : Fin (m i),
          ∑ S ∈ Finset.univ.filter (fun S => (⟨i, u⟩ : Σ j, Fin (m j)) ∈ S), w S :=
        Finset.sum_le_sum fun u _ => hw.cover ⟨i, u⟩
      _ = ∑ u : Fin (m i),
          ∑ S ∈ (ℱ i).filter (fun S => (⟨i, u⟩ : Σ j, Fin (m j)) ∈ S), w S := by
        apply Finset.sum_congr rfl
        intro u _
        symm
        apply Finset.sum_subset
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          exact hS.2
        · intro S hS hnot
          by_contra hwS
          apply hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨⟨⟨i, u⟩, hS⟩, fun x hx => ?_⟩, hS⟩
          exact sigmaJoin_isIndepSet_fst_eq G (hw.indep S hwS) hx hS
  refine le_trans hcover ?_
  have hswap :
      (∑ u : Fin (m i),
        ∑ S ∈ (ℱ i).filter (fun S => (⟨i, u⟩ : Σ j, Fin (m j)) ∈ S), w S) =
      ∑ S ∈ ℱ i,
        ((Finset.univ.filter fun u : Fin (m i) =>
          (⟨i, u⟩ : Σ j, Fin (m j)) ∈ S).card : ℝ) * w S := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hwS : w S = 0
  · simp [hwS]
  · have hind : (G i).IsIndepSet
        ((Finset.univ.filter fun u : Fin (m i) =>
          (⟨i, u⟩ : Σ j, Fin (m j)) ∈ S : Finset (Fin (m i))) : Set (Fin (m i))) := by
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have hne : (⟨i, u⟩ : Σ j, Fin (m j)) ≠ ⟨i, v⟩ := fun h => by
        apply huv
        cases h
        rfl
      have hna : ¬ (sigmaJoin G).Adj ⟨i, u⟩ ⟨i, v⟩ := hw.indep S hwS hu hv hne
      rwa [sigmaJoin_adj_same] at hna
    have hcard : (Finset.univ.filter fun u : Fin (m i) =>
        (⟨i, u⟩ : Σ j, Fin (m j)) ∈ S).card ≤ (G i).indepNum := hind.card_le_indepNum
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hw.nonneg S)

/-- Upper bound on the Hall ratio of `sigmaJoin G` from small-subset and bounded-degree
independence guarantees on each fiber. -/
theorem sigmaJoin_hallRatio_le_of_indep {Δ : ℕ} {m : Fin Δ → ℕ} {T : Fin Δ → ℕ}
    (hT : ∀ i : Fin Δ, ∑ j ∈ Finset.univ.filter (· < i), m j ≤ T i)
    (G : ∀ i : Fin Δ, SimpleGraph (Fin (m i)))
    (h_small : ∀ i : Fin Δ, ∀ S : Finset (Fin (m i)), S.card ≤ T i →
      ∃ I ⊆ S, (G i).IsIndepSet (I : Set (Fin (m i))) ∧ S.card ≤ 2 * I.card)
    (h_deg : ∀ i : Fin Δ, ∀ S : Finset (Fin (m i)),
      ∃ I ⊆ S, (G i).IsIndepSet (I : Set (Fin (m i))) ∧ S.card ≤ Δ * I.card) :
    HallRatioConjecture.hallRatio (sigmaJoin G) ≤ 4 * (Δ : ℝ) := by
  unfold HallRatioConjecture.hallRatio
  apply Real.sSup_le _ (by positivity)
  rintro r ⟨X, hXne, rfl⟩
  have : Nonempty (X : Set (Σ i, Fin (m i))) :=
    ⟨⟨hXne.choose, Finset.mem_coe.mpr hXne.choose_spec⟩⟩
  have hα_pos : (0 : ℝ) < (((sigmaJoin G).induce (X : Set _)).indepNum : ℝ) :=
    Nat.cast_pos.mpr (indepNum_pos_of_nonempty _)
  rw [div_le_iff₀ hα_pos]
  -- Helper: any independent set `I ⊆ X_i` in fiber `i` has `I.card ≤ indepNum` of `X`.
  let fiber (i : Fin Δ) : Finset (Fin (m i)) :=
    Finset.univ.filter fun u => (⟨i, u⟩ : Σ j, Fin (m j)) ∈ X
  let emb (i : Fin Δ) : Fin (m i) ↪ Σ j, Fin (m j) :=
    ⟨fun u => ⟨i, u⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  have h_fiber_indep : ∀ (i : Fin Δ) (I : Finset (Fin (m i))),
      I ⊆ fiber i → (G i).IsIndepSet (I : Set (Fin (m i))) →
      I.card ≤ ((sigmaJoin G).induce (X : Set _)).indepNum := by
    intro i I hIsub hIind
    let J : Finset (X : Set (Σ j, Fin (m j))) :=
      I.attach.map
        ⟨fun u => ⟨⟨i, u.1⟩, Finset.mem_coe.mpr (by
            have hu := hIsub u.2
            simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hu)⟩,
         fun u v h => by
          apply Subtype.ext
          exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2⟩
    have hJcard : J.card = I.card := by simp [J]
    have hJind : ((sigmaJoin G).induce (X : Set _)).IsIndepSet (J : Set _) := by
      intro x hx y hy hxy
      simp only [J, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hxy (by subst h; rfl)
      show ¬ (sigmaJoin G).Adj ⟨i, u⟩ ⟨i, v⟩
      rw [sigmaJoin_adj_same]
      exact hIind hu hv huv
    rw [← hJcard]
    exact hJind.card_le_indepNum
  -- Express `X.card` as the sum of fiber sizes.
  have hXcard : X.card = ∑ i : Fin Δ, (fiber i).card := by
    have hXeq : X = Finset.univ.biUnion (fun i : Fin Δ => (fiber i).map (emb i)) := by
      ext ⟨i, u⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, emb,
        fiber, Finset.mem_filter]
      constructor
      · intro h
        exact ⟨i, u, h, rfl⟩
      · rintro ⟨j, v, hv, hEq⟩
        cases hEq
        exact hv
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin Δ)))
        (fun i : Fin Δ => (fiber i).map (emb i)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      simp only [Finset.mem_map, emb] at hxi hxj
      rcases hxi with ⟨u, _, rfl⟩
      rcases hxj with ⟨v, _, h⟩
      exact hij (congrArg Sigma.fst h).symm
    conv_lhs => rw [hXeq]
    rw [Finset.card_biUnion hdisj]
    simp
  -- Split indices into small fibers (`|X_i| ≤ T i`) and big fibers (`T i < |X_i|`).
  let S_idx : Finset (Fin Δ) := Finset.univ.filter fun i => (fiber i).card ≤ T i
  let B_idx : Finset (Fin Δ) := Finset.univ.filter fun i => T i < (fiber i).card
  let v_s : ℕ := ∑ i ∈ S_idx, (fiber i).card
  let v_b : ℕ := ∑ i ∈ B_idx, (fiber i).card
  have hsplit : X.card = v_s + v_b := by
    rw [hXcard]
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin Δ))
      (fun i => (fiber i).card ≤ T i) (fun i => (fiber i).card)
    rw [← h]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp [B_idx, not_le]
  have h_nat : X.card ≤ 4 * Δ * ((sigmaJoin G).induce (X : Set _)).indepNum := by
    by_cases hcase : X.card ≤ 2 * v_s
    · have hS_ne : S_idx.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hv0 : v_s = 0 := by simp [v_s, h]
        have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
        omega
      obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S_idx (fun j => (fiber j).card) hS_ne
      have hvs_le : v_s ≤ Δ * (fiber i).card := by
        calc v_s = ∑ j ∈ S_idx, (fiber j).card := rfl
          _ ≤ ∑ _j ∈ S_idx, (fiber i).card := Finset.sum_le_sum himax
          _ = S_idx.card * (fiber i).card := by simp
          _ ≤ Δ * (fiber i).card := by
            apply Nat.mul_le_mul_right
            calc S_idx.card ≤ (Finset.univ : Finset (Fin Δ)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = Δ := by simp
      have hiT : (fiber i).card ≤ T i := (Finset.mem_filter.mp hiS).2
      obtain ⟨I, hIsub, hIind, hIcard⟩ := h_small i (fiber i) hiT
      have hIα := h_fiber_indep i I hIsub hIind
      calc X.card ≤ 2 * v_s := hcase
        _ ≤ 2 * (Δ * (fiber i).card) := Nat.mul_le_mul_left 2 hvs_le
        _ ≤ 2 * (Δ * (2 * I.card)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Δ hIcard)
        _ = 4 * Δ * I.card := by ring
        _ ≤ 4 * Δ * ((sigmaJoin G).induce (X : Set _)).indepNum :=
          Nat.mul_le_mul_left (4 * Δ) hIα
    · have hcase2 : X.card ≤ 2 * v_b := by omega
      have hB_ne : B_idx.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hv0 : v_b = 0 := by simp [v_b, h]
        have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
        omega
      let k := B_idx.max' hB_ne
      have hkB : k ∈ B_idx := Finset.max'_mem B_idx hB_ne
      have hkT : T k < (fiber k).card := (Finset.mem_filter.mp hkB).2
      have herase_sub : B_idx.erase k ⊆ Finset.univ.filter (· < k) := by
        intro j hj
        rw [Finset.mem_erase] at hj
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ j, lt_of_le_of_ne (Finset.le_max' B_idx j hj.2) hj.1⟩
      have hvb_le : v_b ≤ 2 * (fiber k).card := by
        have hsum_er : v_b = (fiber k).card + ∑ j ∈ B_idx.erase k, (fiber j).card := by
          dsimp only [v_b]
          rw [← Finset.add_sum_erase B_idx (fun j => (fiber j).card) hkB]
        have hrest : ∑ j ∈ B_idx.erase k, (fiber j).card ≤ T k := by
          calc ∑ j ∈ B_idx.erase k, (fiber j).card
              ≤ ∑ j ∈ B_idx.erase k, m j := by
                apply Finset.sum_le_sum
                intro j _
                calc (fiber j).card ≤ (Finset.univ : Finset (Fin (m j))).card :=
                      Finset.card_le_card (Finset.subset_univ _)
                  _ = m j := by simp
            _ ≤ ∑ j ∈ Finset.univ.filter (· < k), m j :=
                Finset.sum_le_sum_of_subset herase_sub
            _ ≤ T k := hT k
        omega
      obtain ⟨I, hIsub, hIind, hIcard⟩ := h_deg k (fiber k)
      have hIα := h_fiber_indep k I hIsub hIind
      calc X.card ≤ 2 * v_b := hcase2
        _ ≤ 2 * (2 * (fiber k).card) := Nat.mul_le_mul_left 2 hvb_le
        _ ≤ 2 * (2 * (Δ * I.card)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hIcard)
        _ = 4 * Δ * I.card := by ring
        _ ≤ 4 * Δ * ((sigmaJoin G).induce (X : Set _)).indepNum :=
          Nat.mul_le_mul_left (4 * Δ) hIα
  have h_real : (X.card : ℝ) ≤
      (4 * Δ : ℝ) * (((sigmaJoin G).induce (X : Set _)).indepNum : ℝ) := by
    exact_mod_cast h_nat
  exact h_real

private lemma seqT_ge_two (step : ℕ → ℕ) :
    ∀ n : ℕ, 2 ≤ Nat.rec 2 (fun _ prev => prev + step prev) n
  | 0 => le_rfl
  | n + 1 => le_trans (seqT_ge_two step n) (Nat.le_add_right _ _)

private lemma seqT_sum_le (step : ℕ → ℕ) :
    ∀ n : ℕ,
      ∑ j ∈ Finset.range n, step (Nat.rec 2 (fun _ prev => prev + step prev) j) ≤
        Nat.rec 2 (fun _ prev => prev + step prev) n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    exact Nat.add_le_add_right (seqT_sum_le step n) _

/-- Given a constant `Δ ≥ 1`, `K` with `4 * C < K`, and for every `T ≥ 2` a nonempty graph `H`
with `α(H) * K < |V(H)|`, independence ratio `≤ 2` on subsets of size `≤ T`, and independence
ratio `≤ Δ` on all subsets, the join of `Δ` recursively chosen such graphs satisfies
`C * hallRatio G < G.fractionalChromaticNumber`. -/
theorem hall_ratio_unbounded_of_exists (C : ℝ) {K Δ : ℕ}
    (hK : 4 * C < (K : ℝ)) (hKpos : 1 ≤ K) (hΔ : 1 ≤ Δ)
    (h_ex : ∀ T : ℕ, 2 ≤ T →
      ∃ (m : ℕ) (_ : 1 ≤ m) (H : SimpleGraph (Fin m)),
        H.indepNum * K < m ∧
        (∀ S : Finset (Fin m), S.card ≤ T →
          ∃ I ⊆ S, H.IsIndepSet (I : Set (Fin m)) ∧ S.card ≤ 2 * I.card) ∧
        (∀ S : Finset (Fin m),
          ∃ I ⊆ S, H.IsIndepSet (I : Set (Fin m)) ∧ S.card ≤ Δ * I.card)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      C * HallRatioConjecture.hallRatio G < G.fractionalChromaticNumber := by
  let nextM (T : ℕ) : ℕ := if h : 2 ≤ T then (h_ex T h).choose else 1
  let seqT (n : ℕ) : ℕ := Nat.rec 2 (fun _ prev => prev + nextM prev) n
  have hseqT_ge : ∀ n, 2 ≤ seqT n := seqT_ge_two nextM
  have hseqT_sum : ∀ n, ∑ j ∈ Finset.range n, nextM (seqT j) ≤ seqT n := seqT_sum_le nextM
  let m (i : Fin Δ) : ℕ := (h_ex (seqT i.1) (hseqT_ge i.1)).choose
  have hm_eq : ∀ i : Fin Δ, m i = nextM (seqT i.1) := fun i => by
    dsimp only [m, nextM]
    rw [dif_pos (hseqT_ge i.1)]
  have hm_pos : ∀ i : Fin Δ, 1 ≤ m i := fun i =>
    (h_ex (seqT i.1) (hseqT_ge i.1)).choose_spec.choose
  let G (i : Fin Δ) : SimpleGraph (Fin (m i)) :=
    (h_ex (seqT i.1) (hseqT_ge i.1)).choose_spec.choose_spec.choose
  have hG_spec : ∀ i : Fin Δ,
      (G i).indepNum * K < m i ∧
      (∀ S : Finset (Fin (m i)), S.card ≤ seqT i.1 →
        ∃ I ⊆ S, (G i).IsIndepSet (I : Set (Fin (m i))) ∧ S.card ≤ 2 * I.card) ∧
      (∀ S : Finset (Fin (m i)),
        ∃ I ⊆ S, (G i).IsIndepSet (I : Set (Fin (m i))) ∧ S.card ≤ Δ * I.card) := fun i =>
    (h_ex (seqT i.1) (hseqT_ge i.1)).choose_spec.choose_spec.choose_spec
  have hT_bound : ∀ i : Fin Δ, ∑ j ∈ Finset.univ.filter (· < i), m j ≤ seqT i.1 := by
    intro i
    calc ∑ j ∈ Finset.univ.filter (· < i), m j
        = ∑ j ∈ Finset.univ.filter (· < i), nextM (seqT j.1) := by
          apply Finset.sum_congr rfl
          intro j _
          exact hm_eq j
      _ = ∑ j ∈ Finset.range i.1, nextM (seqT j) := by
          refine Finset.sum_nbij Fin.val ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro j₁ _ j₂ _ h
            exact Fin.ext h
          · intro n hn
            have hn' : n < i.1 := Finset.mem_range.mp hn
            refine ⟨⟨n, lt_trans hn' i.2⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hn'
          · intro _ _
            rfl
      _ ≤ seqT i.1 := hseqT_sum i.1
  let G_join := sigmaJoin G
  refine ⟨Σ i : Fin Δ, Fin (m i), inferInstance, inferInstance, G_join, ?_⟩
  have hρ_le : HallRatioConjecture.hallRatio G_join ≤ 4 * (Δ : ℝ) :=
    sigmaJoin_hallRatio_le_of_indep hT_bound G (fun i => (hG_spec i).2.1)
      (fun i => (hG_spec i).2.2)
  have hρ_nonneg : 0 ≤ HallRatioConjecture.hallRatio G_join := hallRatio_nonneg G_join
  have hχ_ge : ∑ i : Fin Δ, (m i : ℝ) / (((G i).indepNum : ℝ)) ≤
      G_join.fractionalChromaticNumber :=
    sigmaJoin_fractionalChromaticNumber_ge hm_pos G
  have hχ_gt : (Δ : ℝ) * (K : ℝ) < G_join.fractionalChromaticNumber := by
    have hsum_gt : (Δ : ℝ) * (K : ℝ) <
        ∑ i : Fin Δ, (m i : ℝ) / (((G i).indepNum : ℝ)) := by
      have hΔ_ne : (Finset.univ : Finset (Fin Δ)).Nonempty :=
        ⟨⟨0, hΔ⟩, Finset.mem_univ _⟩
      calc (Δ : ℝ) * (K : ℝ) = ∑ _i : Fin Δ, (K : ℝ) := by simp
        _ < ∑ i : Fin Δ, (m i : ℝ) / (((G i).indepNum : ℝ)) := by
          apply Finset.sum_lt_sum_of_nonempty hΔ_ne
          intro i _
          have : Nonempty (Fin (m i)) := ⟨⟨0, hm_pos i⟩⟩
          have hα_pos : (0 : ℝ) < ((G i).indepNum : ℝ) :=
            Nat.cast_pos.mpr (indepNum_pos_of_nonempty (G i))
          rw [lt_div_iff₀ hα_pos, mul_comm]
          exact_mod_cast (hG_spec i).1
    exact lt_of_lt_of_le hsum_gt hχ_ge
  by_cases hC : C ≤ 0
  · have hmul : C * HallRatioConjecture.hallRatio G_join ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC hρ_nonneg
    have hΔK_pos : (0 : ℝ) < (Δ : ℝ) * (K : ℝ) := by
      have hΔp : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
      have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
      exact mul_pos hΔp hKp
    linarith
  · have hCpos : 0 < C := lt_of_not_ge hC
    have hΔp : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
    calc C * HallRatioConjecture.hallRatio G_join
        ≤ C * (4 * (Δ : ℝ)) := mul_le_mul_of_nonneg_left hρ_le (le_of_lt hCpos)
      _ = (Δ : ℝ) * (4 * C) := by ring
      _ < (Δ : ℝ) * (K : ℝ) := mul_lt_mul_of_pos_left hK hΔp
      _ < G_join.fractionalChromaticNumber := hχ_gt

/-- For every real `C`, there is a finite graph `G` with `C * hallRatio G < χ_f(G)`. -/
theorem hall_ratio_unbounded (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      C * HallRatioConjecture.hallRatio G < G.fractionalChromaticNumber := by
  let K : ℕ := max (⌈4 * C⌉₊ + 1) 2
  have hK2 : 2 ≤ K := le_max_right _ _
  have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK2
  have hKC : 4 * C < (K : ℝ) := by
    have h1 : 4 * C ≤ (⌈4 * C⌉₊ : ℝ) := Nat.le_ceil (4 * C)
    have h2 : ((⌈4 * C⌉₊ + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_left (⌈4 * C⌉₊ + 1) 2
    push_cast at h2
    linarith
  obtain ⟨Δ, hΔ, hgraphs⟩ := exists_high_girth_bounded_deg_graph K hK2
  refine hall_ratio_unbounded_of_exists C hKC hK1 hΔ ?_
  intro T hT
  obtain ⟨m, hm, H, hdec, hα, hdeg, hcyc⟩ := hgraphs T hT
  refine ⟨m, hm, H, hα, ?_, ?_⟩
  · intro S hS
    exact indep_of_no_short_cycle H hcyc S hS
  · intro S
    exact indep_of_max_deg H hΔ hdeg S

end FormalConjecturesProofs.HallRatio
