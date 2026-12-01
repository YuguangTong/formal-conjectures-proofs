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

public import FormalConjectures.ErdosProblems.«23»

/-!
# Erdős Problem 23 — Small Cases (`n = 1` and `blowupC5_tight`)

This file proves two test theorems from `FormalConjectures.ErdosProblems.«23»`:
1. `Erdos23.erdos_23.variants.n1`: every triangle-free graph on 5 vertices can be made bipartite
   by removing at most 1 edge.
2. `Erdos23.blowupC5_tight`: any bipartite subgraph of the balanced blow-up of $C_5$ with parts
   of size $n$ omits at least $n^2$ edges.
-/


@[expose] public section

namespace FormalConjecturesProofs.Erdos23

open SimpleGraph BigOperators
open _root_.Erdos23

open scoped Classical in
/-- Every triangle-free graph on `5` vertices can be made bipartite by removing at most `1` edge. -/
theorem erdos_23_variants_n1 :
    ∀ (G : SimpleGraph (Fin 5)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 5)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 1 := by
  intro G hcf
  by_cases hdeg : ∃ v : Fin 5, 2 ≤ (G.neighborFinset v).card
  · obtain ⟨v, hv⟩ := hdeg
    let c : Fin 5 → Fin 2 := fun w => if G.Adj v w then 1 else 0
    let H : SimpleGraph (Fin 5) :=
      { Adj := fun x y => G.Adj x y ∧ c x ≠ c y
        symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨h.symm, hc.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩ }
    refine ⟨H, fun _ _ h => h.1, ⟨SimpleGraph.Coloring.mk c fun h => h.2⟩, ?_⟩
    -- Any removed edge `s(x, y)` lies in `T = univ \ insert v (N v)`, which has `≤ 2` vertices.
    let T : Finset (Fin 5) := Finset.univ \ insert v (G.neighborFinset v)
    have hTcard : T.card ≤ 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem (by simp)]
      omega
    have hmemT : ∀ {x y : Fin 5}, G.Adj x y → c x = c y → x ∈ T ∧ y ∈ T := by
      intro x y hxy hc
      by_cases hux : G.Adj v x <;> by_cases huy : G.Adj v y
      · exfalso; refine hcf {v, x, y} ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
            simp_all [SimpleGraph.adj_comm]
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [G.ne_of_adj hxy]
          · simp [G.ne_of_adj hux, G.ne_of_adj huy]
      · simp [c, hux, huy] at hc
      · simp [c, hux, huy] at hc
      · refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            by simp [hux, show x ≠ v from fun h => huy (h ▸ hxy)]⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            by simp [huy, show y ≠ v from fun h => hux (h ▸ hxy.symm)]⟩⟩
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, H, not_and, not_not] at he₁ he₂
    have ⟨hx₁, hy₁⟩ := hmemT he₁.1 (he₁.2 he₁.1)
    have ⟨hx₂, hy₂⟩ := hmemT he₂.1 (he₂.2 he₂.1)
    have hT1 : ({x₁, y₁} : Finset (Fin 5)) = T := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hx₁ (Finset.singleton_subset_iff.mpr hy₁))
      (by rw [Finset.card_pair (G.ne_of_adj he₁.1)]; exact hTcard)
    have h2 : x₂ ∈ ({x₁, y₁} : Finset (Fin 5)) ∧
        y₂ ∈ ({x₁, y₁} : Finset (Fin 5)) := by
      rw [hT1]; exact ⟨hx₂, hy₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    have hne₂ := G.ne_of_adj he₂.1
    rcases h2 with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all [Sym2.eq_swap]
  · -- Every vertex has degree `≤ 1`, so `G` itself is bipartite.
    push Not at hdeg
    refine ⟨G, le_rfl, ⟨SimpleGraph.Coloring.mk
      (fun x => if ∃ y < x, G.Adj x y then 1 else 0) fun {x y} hxy => ?_⟩, by simp⟩
    have hlt : ∀ {a b : Fin 5}, a < b → G.Adj a b → ¬ ∃ w < a, G.Adj a w := by
      rintro a b hab hadj ⟨w, hwa, haw⟩
      have hsub : ({w, b} : Finset (Fin 5)) ⊆ G.neighborFinset a :=
        Finset.insert_subset ((G.mem_neighborFinset a w).mpr haw)
          (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset a b).mpr hadj))
      have := (Finset.card_pair (ne_of_lt (hwa.trans hab))).symm.trans_le (Finset.card_le_card hsub)
      have := hdeg a; omega
    rcases lt_or_gt_of_ne (G.ne_of_adj hxy) with h | h
    · simp [hlt h hxy, show ∃ w < y, G.Adj y w from ⟨x, h, hxy.symm⟩]
    · simp [hlt h hxy.symm, show ∃ w < x, G.Adj x w from ⟨y, h, hxy⟩]

open scoped Classical in
/-- Any bipartite subgraph of `blowupC5 n` omits at least `n ^ 2` edges. -/
theorem blowupC5_tight (n : ℕ) (_hn : 0 < n) (H : SimpleGraph (ZMod 5 × Fin n))
    (hH : H ≤ blowupC5 n) (hBip : H.IsBipartite) :
    n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card := by
  have _ := hH
  obtain ⟨c⟩ := hBip
  let A (i : ZMod 5) (k : Fin 2) : Finset (Fin n) := Finset.univ.filter fun x => c (i, x) = k
  let bad (i : ZMod 5) : Finset (Sym2 (ZMod 5 × Fin n)) :=
    (Finset.univ.filter fun p : Fin n × Fin n => c (i, p.1) = c (i + 1, p.2)).image
      fun p => s((i, p.1), (i + 1, p.2))
  have hinj : ∀ {i j : ZMod 5} {x y x' y' : Fin n},
      s((i, x), (i + 1, y)) = s((j, x'), (j + 1, y')) → i = j ∧ x = x' ∧ y = y' := by
    intro i j x y x' y' h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.snd h2⟩
    · have hi : i = j + 1 := congrArg Prod.fst h1
      have hj : i + 1 = j := congrArg Prod.fst h2
      have h20 : (1 + 1 : ZMod 5) = 0 := by
        simpa [add_assoc] using congrArg (· - j) (show j + 1 + 1 = j by rw [← hi, hj])
      exact absurd h20 (by decide)
  have hsub : Finset.univ.biUnion bad ⊆ (blowupC5 n).edgeFinset \ H.edgeFinset := by
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr ⟨fun hEq =>
      absurd (by simpa using congrArg (fun q => q.1 - i) hEq : (0 : ZMod 5) = 1) (by decide),
      Or.inl (Or.inl rfl)⟩,
      fun hadj => c.valid (mem_edgeFinset.mp hadj) (Finset.mem_filter.mp hp).2⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod 5)) bad := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun e hi hj => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hj
      exact hij (hinj hq.symm).1
  have hbad_card (i : ZMod 5) :
      (bad i).card = (A i 0).card * (A (i + 1) 0).card + (A i 1).card * (A (i + 1) 1).card := by
    rw [Finset.card_image_of_injective _ fun p q h => Prod.ext (hinj h).2.1 (hinj h).2.2]
    have heq : (Finset.univ.filter fun p : Fin n × Fin n => c (i, p.1) = c (i + 1, p.2)) =
        (A i 0 ×ˢ A (i + 1) 0) ∪ (A i 1 ×ˢ A (i + 1) 1) := by
      ext ⟨x, y⟩
      simp only [A, Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
        true_and]; omega
    rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h0 h1 => by
      have := (Finset.mem_filter.mp (Finset.mem_product.mp h0).1).2
      have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2; omega),
      Finset.card_product, Finset.card_product]
  have hab (i : ZMod 5) : ((A i 0).card : ℤ) + (A i 1).card = n := by
    have : A i 1 = Finset.univ.filter fun x => ¬ c (i, x) = 0 := by ext x; simp [A]; omega
    exact_mod_cast (by
      rw [this, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin] :
      (A i 0).card + (A i 1).card = n)
  have hle :
      ∑ i : ZMod 5, ((A i 0).card * (A (i + 1) 0).card + (A i 1).card * (A (i + 1) 1).card) ≤
        ((blowupC5 n).edgeFinset \ H.edgeFinset).card := by
    simpa only [Finset.card_biUnion hdisj, hbad_card] using Finset.card_le_card hsub
  suffices h : (n : ℤ) ^ 2 ≤ ∑ i : ZMod 5,
      (((A i 0).card : ℤ) * (A (i + 1) 0).card + (A i 1).card * (A (i + 1) 1).card) by
    have hnat : n ^ 2 ≤ ∑ i : ZMod 5,
        ((A i 0).card * (A (i + 1) 0).card + (A i 1).card * (A (i + 1) 1).card) := by
      exact_mod_cast h
    exact hnat.trans hle
  have hsum5 : ∀ f : ZMod 5 → ℤ,
      ∑ i : ZMod 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by
    rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [hsum5, show (0 : ZMod 5) + 1 = 1 by decide, show (1 : ZMod 5) + 1 = 2 by decide,
    show (2 : ZMod 5) + 1 = 3 by decide, show (3 : ZMod 5) + 1 = 4 by decide,
    show (4 : ZMod 5) + 1 = 0 by decide]
  have := hab 0; have := hab 1; have := hab 2; have := hab 3; have := hab 4
  rcases le_total (n : ℤ) ((A 2 0).card + (A 4 0).card) with _ | _ <;> nlinarith

/-- Explicit type-equivalence check for `erdos_23.variants.n1`. -/
example : @erdos_23_variants_n1 = @_root_.Erdos23.erdos_23.variants.n1 := rfl

/-- Explicit type-equivalence check for `blowupC5_tight`. -/
example : @blowupC5_tight = @_root_.Erdos23.blowupC5_tight := rfl

end FormalConjecturesProofs.Erdos23
