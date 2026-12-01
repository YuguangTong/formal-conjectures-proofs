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

public import FormalConjectures.Arxiv.«2604.08040».Conjecture5_5

/-!
# Cyclic Subgroup Count of $A_5$

This file proves `Arxiv.«2604.08040».cyc_alternatingGroup_five` from
`FormalConjectures.Arxiv.«2604.08040».Conjecture5_5`:

The alternating group $A_5$ has exactly $32$ cyclic subgroups: the trivial subgroup,
$15$ of order $2$, $10$ of order $3$, and $6$ of order $5$.
-/


@[expose] public section

namespace FormalConjecturesProofs.Arxiv2604_08040

open Arxiv.«2604.08040»

/-- The alternating group on five letters has exactly `32` cyclic subgroups. -/
theorem cyc_alternatingGroup_five : cyc (alternatingGroup (Fin 5)) = 32 := by
  open scoped Classical in
  let A5 := alternatingGroup (Fin 5)
  let ofCT (m : Multiset ℕ) : Finset A5 :=
    Finset.univ.filter fun g : A5 => (g : Equiv.Perm (Fin 5)).cycleType = m
  have hcard (m : Multiset ℕ) (hm : (-(1 : ℤˣ)) ^ (m.sum + Multiset.card m) = 1) :
      (ofCT m).card = (Finset.univ.filter fun σ : Equiv.Perm (Fin 5) => σ.cycleType = m).card :=
    Finset.card_bij (fun g _ => (g : Equiv.Perm (Fin 5))) (by simp [ofCT])
      (fun _ _ _ _ => Subtype.ext) fun σ hσ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hmem : σ ∈ A5 := by
          rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hσ]; exact hm
        exact ⟨⟨σ, hmem⟩, by simp [ofCT, hσ], rfl⟩
  have hcards : (ofCT 0).card = 1 ∧ (ofCT {2, 2}).card = 15 ∧
      (ofCT {3}).card = 20 ∧ (ofCT {5}).card = 24 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [hcard _ (by decide), Equiv.Perm.card_of_cycleType, if_pos (by decide)]; decide
  let cts : Finset (Multiset ℕ) := {0, {2, 2}, {3}, {5}}
  have hdisj : Set.PairwiseDisjoint (cts : Set (Multiset ℕ)) ofCT :=
    fun _ _ _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hunion : cts.biUnion ofCT = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_biUnion hdisj, Finset.card_univ, card_alternatingGroup_fin_five]
    dsimp only [cts]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  let w (g : A5) : ℕ := if orderOf g = 1 then 4 else 4 / (orderOf g - 1)
  have hsum_g : ∑ g : A5, w g = 128 := by
    rw [← hunion, Finset.sum_biUnion hdisj, Finset.sum_congr rfl fun m _ => show
        ∑ g ∈ ofCT m, w g = (ofCT m).card * (if m.lcm = 1 then 4 else 4 / (m.lcm - 1)) by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun g hg => ?_
      have ho : orderOf g = m.lcm := by
        rw [← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType, (Finset.mem_filter.mp hg).2]
      simp only [w, ho]]
    dsimp only [cts]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2]
    decide
  have hsum_H :
      ∑ g : A5, w g = ∑ _H ∈ Finset.univ.filter (fun H : Subgroup A5 => IsCyclic H), 4 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Subgroup.zpowers)
      (t := Finset.univ.filter (fun H : Subgroup A5 => IsCyclic H))
      (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance⟩)]
    refine Finset.sum_congr rfl fun H hH => ?_
    obtain ⟨⟨x, hx⟩⟩ := (Finset.mem_filter.mp hH).2
    have hH' : Subgroup.zpowers (x : A5) = H := le_antisymm (Subgroup.zpowers_le.mpr x.2)
      fun y hy => let ⟨k, hk⟩ := hx ⟨y, hy⟩; ⟨k, congrArg Subtype.val hk⟩
    have hcardH : Nat.card H ∈ ({1, 2, 3, 5} : Finset ℕ) := by
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ (x : A5))
      rw [← hH', Nat.card_zpowers, ← Subgroup.orderOf_coe, ← Equiv.Perm.lcm_cycleType,
        (Finset.mem_filter.mp hxm).2]
      exact (by decide : ∀ m ∈ cts, m.lcm ∈ ({1, 2, 3, 5} : Finset ℕ)) m hm
    rcases (by simpa using hcardH :
        Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 5) with h1 | hp
    · have hbot : H = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr fun y hy =>
        have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
        congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : H) 1)
      have hfib : Finset.univ.filter (fun g : A5 => Subgroup.zpowers g = H) = {1} := by
        ext g; simp [hbot, Subgroup.zpowers_eq_bot]
      simp [hfib, w]
    · have hprime : (Nat.card H).Prime := by rcases hp with h | h | h <;> rw [h] <;> decide
      have hfib : Finset.univ.filter (fun g : A5 => Subgroup.zpowers g = H) =
          (H : Set A5).toFinset.erase 1 := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Set.mem_toFinset, SetLike.mem_coe]
        refine ⟨fun h => ⟨fun h1 =>
            hprime.ne_one (by rw [← h, h1, Subgroup.zpowers_one_eq_bot]; simp),
          h ▸ Subgroup.mem_zpowers g⟩, fun ⟨hg1, hgH⟩ => ?_⟩
        have hord_g : orderOf g = Nat.card H := (hprime.eq_one_or_self_of_dvd _
          (by simpa [Subgroup.orderOf_coe] using orderOf_dvd_natCard (⟨g, hgH⟩ : H))).resolve_left
          fun h1 => hg1 (orderOf_eq_one_iff.mp h1)
        exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgH)
          (by rw [Nat.card_zpowers, hord_g])
      rw [Finset.sum_congr rfl (g := fun _ => 4 / (Nat.card H - 1)) fun g hg => by
        have hord_g : orderOf g = Nat.card H := by
          rw [← Nat.card_zpowers, (Finset.mem_filter.mp hg).2]
        simp only [w, hord_g, hprime.ne_one, ↓reduceIte],
        hfib, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (by simp [H.one_mem]),
        Set.toFinset_card, show Fintype.card (H : Set A5) = Nat.card H from
          (Nat.card_eq_fintype_card (α := H)).symm]
      rcases hp with h | h | h <;> rw [h]
  rw [cyc, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_const, smul_eq_mul, hsum_g] at hsum_H
  dsimp only [A5] at hsum_H
  omega

/-- Explicit type-equivalence check verifying that `cyc_alternatingGroup_five` has the exact same
statement as upstream `Arxiv.«2604.08040».cyc_alternatingGroup_five`. -/
example : @cyc_alternatingGroup_five = @Arxiv.«2604.08040».cyc_alternatingGroup_five := rfl

end FormalConjecturesProofs.Arxiv2604_08040
