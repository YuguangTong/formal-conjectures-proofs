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

public import FormalConjectures.Paper.DegreeSequencesTriangleFree

/-!
# Degree Sequences in Triangle-Free Graphs — Lemma 3

This file proves `SimpleGraph.lemma3` from
`FormalConjectures.Paper.DegreeSequencesTriangleFree` (Erdős–Fajtlowicz–Staton,
*Discrete Mathematics* 92 (1991), 85–88, Lemma 3, p. 87):

For every positive integer `n`, there exists a bipartite graph on `8 * n` vertices with
minimum degree `n + 1` and degree-sequence multiplicity `f = 3`.

## Proof summary

Partition `Fin (8 * n)` into two bipartite sides `A ⊕ B` of four `n`-vertex blocks each,
with block adjacency matrix `[L 0 0 J; 0 L 0 J; J J L J; J J J L]` where `L` is the
lower-triangular matrix `j ≤ i` and `J` is the all-ones block. Counting row and column sums
yields degrees in `[n + 1, 2n]` with multiplicity 3, `[2n + 1, 3n]` with multiplicity 2,
and `[3n + 1, 4n]` with multiplicity 3, with minimum degree `n + 1` attained.
-/


@[expose] public section

namespace FormalConjecturesProofs.DegreeSeqTriangleFree

open SimpleGraph

/-- **Lemma 3** (Erdős–Fajtlowicz–Staton, 1991): For every `n > 0` there exists a bipartite
graph with `8 * n` vertices, minimum degree `n + 1`, and degree-sequence multiplicity `3`. -/
theorem lemma3 (n : ℕ) (hn : 0 < n) :
    ∃ (G : SimpleGraph (Fin (8 * n))) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ G.minDegree = n + 1 ∧ degreeSequenceMultiplicity G = 3 := by
  -- Bijection `Fin (8 * n) ≃ (Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)` into bipartite sides `A ⊕ B`.
  let e8 : Fin 8 ≃ Fin 4 ⊕ Fin 4 :=
    (Equiv.cast (by rfl : Fin 8 = Fin (4 + 4))).trans finSumFinEquiv.symm
  let e : Fin (8 * n) ≃ (Fin 4 × Fin n) ⊕ (Fin 4 × Fin n) :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongrLeft fun _ => e8)).trans
      (Equiv.sumProdDistrib (Fin 4) (Fin 4) (Fin n))
  -- Block bipartite adjacency between `A` and `B` (`L`: `j ≤ i`, `J`: `true`):
  --   [ L 0 0 J ; 0 L 0 J ; J J L J ; J J J L ]
  let M (a : Fin 4) (i : Fin n) (b : Fin 4) (j : Fin n) : Bool :=
    if a = b then decide (j.val ≤ i.val)
    else decide (a.val = 2 ∨ a.val = 3 ∨ b.val = 3)
  let adjB (u v : Fin (8 * n)) : Bool :=
    match e u, e v with
    | .inl (a, i), .inr (b, j) => M a i b j
    | .inr (b, j), .inl (a, i) => M a i b j
    | _, _ => false
  let G : SimpleGraph (Fin (8 * n)) :=
    { Adj := fun u v => adjB u v = true
      symm := ⟨fun u v h => by
        dsimp only [adjB] at h ⊢
        cases hu : e u <;> cases hv : e v <;> simp only [hu, hv] at h ⊢ <;> exact h⟩
      loopless := ⟨fun u h => by
        dsimp only [adjB] at h; cases hu : e u <;> simp only [hu] at h <;> simp at h⟩ }
  have hdec : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))
  -- Split any sum over `Fin (8 * n)` into the two sides and four blocks.
  have hsum_split : ∀ (f : Fin (8 * n) → ℕ), ∑ v : Fin (8 * n), f v =
      (∑ b : Fin 4, ∑ i : Fin n, f (e.symm (.inl (b, i)))) +
      (∑ b : Fin 4, ∑ i : Fin n, f (e.symm (.inr (b, i)))) := fun f => by
    rw [← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcard_le : ∀ i : Fin n,
      (Finset.univ.filter fun j : Fin n => j.val ≤ i.val).card = i.val + 1 := fun i => by
    rw [← Nat.card_Iic i.val]
    exact Finset.card_bij (fun j _ => j.val)
      (fun j hj => Finset.mem_Iic.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, by have := Finset.mem_Iic.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iic.mp hk⟩, rfl⟩)
  have hcard_ge : ∀ j : Fin n,
      (Finset.univ.filter fun i : Fin n => j.val ≤ i.val).card = n - j.val := fun j => by
    rw [← Nat.card_Ico j.val n]
    exact Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
  let degL (b : Fin 4) (i : Fin n) : ℕ :=
    match b with
    | 0 | 1 => n + (i.val + 1)
    | 2 | 3 => 3 * n + (i.val + 1)
  let degR (b : Fin 4) (j : Fin n) : ℕ :=
    match b with
    | 0 | 1 => 2 * n + (n - j.val)
    | 2 => n + (n - j.val)
    | 3 => 3 * n + (n - j.val)
  have hrow : ∀ (a b : Fin 4) (i : Fin n),
      (∑ j : Fin n, if M a i b j = true then 1 else 0) =
        if a = b then i.val + 1 else if a.val = 2 ∨ a.val = 3 ∨ b.val = 3 then n else 0 := by
    intro a b i
    rw [← Finset.card_filter]
    by_cases hab : a = b
    · simp only [M, hab, ↓reduceIte, decide_eq_true_eq]; exact hcard_le i
    · by_cases hJ : a.val = 2 ∨ a.val = 3 ∨ b.val = 3
      · simp [M, hab, hJ]
      · simp [M, hab, hJ]
  have hcol : ∀ (a b : Fin 4) (j : Fin n),
      (∑ i : Fin n, if M a i b j = true then 1 else 0) =
        if a = b then n - j.val else if a.val = 2 ∨ a.val = 3 ∨ b.val = 3 then n else 0 := by
    intro a b j
    rw [← Finset.card_filter]
    by_cases hab : a = b
    · simp only [M, hab, ↓reduceIte, decide_eq_true_eq]; exact hcard_ge j
    · by_cases hJ : a.val = 2 ∨ a.val = 3 ∨ b.val = 3
      · simp [M, hab, hJ]
      · simp [M, hab, hJ]
  have hdeg : ∀ v : Fin (8 * n), G.degree v = (e v).elim (fun p => degL p.1 p.2)
      (fun p => degR p.1 p.2) := by
    intro v
    rw [SimpleGraph.degree, show G.neighborFinset v = Finset.univ.filter (G.Adj v) by
      ext w; simp [SimpleGraph.mem_neighborFinset], Finset.card_filter, hsum_split]
    cases hv : e v with
    | inl p =>
      rcases p with ⟨a, i⟩
      simp only [Sum.elim_inl, G, adjB, hv, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_const_zero, zero_add, hrow]
      fin_cases a <;> simp [Fin.sum_univ_four, degL] <;> omega
    | inr p =>
      rcases p with ⟨b, j⟩
      simp only [Sum.elim_inr, G, adjB, hv, Equiv.apply_symm_apply, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_const_zero, add_zero, hcol]
      fin_cases b <;> simp [Fin.sum_univ_four, degR] <;> omega
  refine ⟨G, hdec, ?_, ?_, ?_⟩
  · -- `G.IsBipartite`
    refine ⟨SimpleGraph.Coloring.mk (fun v => (e v).elim (fun _ => 0) (fun _ => 1)) fun {u v} h => ?_⟩
    dsimp only [G, adjB] at h
    cases hu : e u <;> cases hv : e v <;> rw [hu, hv] at h <;> simp at h ⊢
  · -- `G.minDegree = n + 1`
    have hge_all : ∀ v : Fin (8 * n), n + 1 ≤ G.degree v := fun v => by
      rw [hdeg v]
      cases e v with
      | inl p => rcases p with ⟨a, i⟩; fin_cases a <;> dsimp [degL] <;> omega
      | inr p => rcases p with ⟨b, j⟩; fin_cases b <;> dsimp [degR] <;> omega
    have hv0 : G.degree (e.symm (.inl (0, ⟨0, hn⟩))) = n + 1 := by
      rw [hdeg, Equiv.apply_symm_apply]; rfl
    have : Nonempty (Fin (8 * n)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    exact le_antisymm (hv0 ▸ G.minDegree_le_degree _) (hv ▸ hge_all v)
  · -- `degreeSequenceMultiplicity G = 3`
    have hcnt : ∀ (c d : ℕ),
        (∑ i : Fin n, if c + (i.val + 1) = d then 1 else 0) =
          if c + 1 ≤ d ∧ d ≤ c + n then 1 else 0 := fun c d => by
      rw [← Finset.card_filter]
      split_ifs with h
      · refine Finset.card_eq_one.mpr ⟨⟨d - c - 1, by omega⟩, ?_⟩
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => by omega)
    have hcnt_dn : ∀ (c d : ℕ),
        (∑ i : Fin n, if c + (n - i.val) = d then 1 else 0) =
          if c + 1 ≤ d ∧ d ≤ c + n then 1 else 0 := fun c d => by
      rw [← Finset.card_filter]
      split_ifs with h
      · refine Finset.card_eq_one.mpr ⟨⟨c + n - d, by omega⟩, ?_⟩
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => by omega)
    have hcount_formula : ∀ d : ℕ, (degreeSequence G).count d =
        3 * (if n + 1 ≤ d ∧ d ≤ 2 * n then 1 else 0) +
        2 * (if 2 * n + 1 ≤ d ∧ d ≤ 3 * n then 1 else 0) +
        3 * (if 3 * n + 1 ≤ d ∧ d ≤ 4 * n then 1 else 0) := fun d => by
      have h1 : (degreeSequence G).count d =
          (Finset.univ.filter fun v : Fin (8 * n) => G.degree v = d).card := by
        rw [degreeSequence, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_map,
          ← Finset.filter_val]
        simp only [Finset.card_def, eq_comm]
      rw [h1, Finset.card_filter, hsum_split]
      simp only [hdeg, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
        Fin.sum_univ_four, degL, degR, hcnt, hcnt_dn]
      have h2n : n + n = 2 * n := by omega
      have h3n : 2 * n + n = 3 * n := by omega
      have h4n : 3 * n + n = 4 * n := by omega
      rw [h2n, h3n, h4n]
      ring
    have hcount_le : ∀ d : ℕ, (degreeSequence G).count d ≤ 3 := fun d => by
      rw [hcount_formula d]; split_ifs <;> omega
    have hcount_n1 : (degreeSequence G).count (n + 1) = 3 := by
      rw [hcount_formula (n + 1)]; split_ifs <;> omega
    unfold degreeSequenceMultiplicity
    set L := (degreeSequence G).map (fun d => (degreeSequence G).count d)
    have hmax : L.max? = some 3 := List.max?_eq_some_iff.mpr
      ⟨List.mem_map.mpr ⟨n + 1, List.count_pos_iff.mp (by omega), hcount_n1⟩,
       fun x hx => let ⟨d, _, hd⟩ := List.mem_map.mp hx; hd ▸ hcount_le d⟩
    rw [hmax]; rfl

/-- Explicit type-equivalence check verifying that `lemma3` has the exact same statement as
upstream `SimpleGraph.lemma3`. -/
example : @lemma3 = @SimpleGraph.lemma3 := rfl

end FormalConjecturesProofs.DegreeSeqTriangleFree
