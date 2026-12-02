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

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.Linarith

/-!
# Helper Lemmas for Erdős Problem 800

This file develops the elementary graph-theoretic infrastructure for Alon (1994),
*Subdivided graphs have linear Ramsey numbers* (J. Graph Theory 1994, pp. 343–347):
- Maximal independent set decomposition (`exists_maximal_indep_decomp`) separating
  high-degree vertices from degree-≤ 2 vertices.
- The auxiliary graph on the independent set `A` (`auxGraph`) and its edge-count bound
  (`auxGraph_card_edges_le`).
- Majority high-degree color existence in 2-edge-colorings of `K_{12n}`
  (`exists_majority_degree_color`).
- The bad-pair graph on high-degree vertices (`badPairGraph`) and its triangle-freeness
  (`badPairGraph_triangleFree`).
- Packing a sparse graph into the complement of a triangle-free graph
  (`pack_into_compl_triangleFree`).
-/

@[expose] public section

open Finset SimpleGraph

namespace FormalConjecturesProofs.Erdos800

/-! ### 1. Maximal independent set decomposition -/

/-- Every graph with no two adjacent vertices of degree `≥ 3` admits an independent set `A`
containing all vertices of degree `≥ 3` such that every vertex outside `A` has degree `≤ 2`,
has at least one neighbor in `A`, and has at most one neighbor outside `A`. -/
theorem exists_maximal_indep_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) :
    ∃ A : Finset V,
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
      (∀ b ∉ A, G.degree b ≤ 2) ∧
      (∀ b ∉ A, ∃ a ∈ A, G.Adj b a) ∧
      (∀ b ∉ A, (G.neighborFinset b \ A).card ≤ 1) := by
  let H : Finset V := univ.filter (fun v => 3 ≤ G.degree v)
  let cands : Finset (Finset V) :=
    univ.powerset.filter (fun S => H ⊆ S ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)
  have hH_mem : H ∈ cands := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), subset_rfl, ?_⟩
    intro u hu v hv hadj
    exact hG u v hadj ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2⟩
  obtain ⟨A, hA_mem, hA_max⟩ := exists_max_image cands Finset.card ⟨H, hH_mem⟩
  have hA_prop := (mem_filter.mp hA_mem).2
  have hA_sub : H ⊆ A := hA_prop.1
  have hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := hA_prop.2
  have hA_deg : ∀ b ∉ A, G.degree b ≤ 2 := by
    intro b hb
    have hbH : b ∉ H := fun h => hb (hA_sub h)
    have hnot : ¬(3 ≤ G.degree b) := fun h => hbH (mem_filter.mpr ⟨mem_univ b, h⟩)
    omega
  have hA_dom : ∀ b ∉ A, ∃ a ∈ A, G.Adj b a := by
    intro b hb
    by_contra hno
    push Not at hno
    have hins_mem : insert b A ∈ cands := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        hA_sub.trans (subset_insert b A), ?_⟩
      intro u hu v hv hadj
      rcases mem_insert.mp hu with rfl | huA <;> rcases mem_insert.mp hv with rfl | hvA
      · exact G.loopless.irrefl _ hadj
      · exact hno v hvA hadj
      · exact hno u huA hadj.symm
      · exact hA_indep u huA v hvA hadj
    have hle := hA_max (insert b A) hins_mem
    rw [card_insert_of_notMem hb] at hle
    omega
  refine ⟨A, hA_indep, hA_deg, hA_dom, ?_⟩
  intro b hb
  obtain ⟨a, haA, hab⟩ := hA_dom b hb
  have ha_inter : a ∈ G.neighborFinset b ∩ A :=
    mem_inter.mpr ⟨(mem_neighborFinset G b a).mpr hab, haA⟩
  have hpos : 1 ≤ (G.neighborFinset b ∩ A).card := card_pos.mpr ⟨a, ha_inter⟩
  have hsplit : (G.neighborFinset b \ A).card + (G.neighborFinset b ∩ A).card =
      (G.neighborFinset b).card := card_sdiff_add_card_inter _ _
  have hdeg : (G.neighborFinset b).card = G.degree b := G.card_neighborFinset_eq_degree b
  have hle2 : G.degree b ≤ 2 := hA_deg b hb
  omega

/-! ### 2. Auxiliary graph on `A` and edge-count bound -/

/-- The auxiliary graph on `A`: distinct `u, v ∈ A` are adjacent iff they share a common neighbor
outside `A`, or are adjacent to the two endpoints of an edge outside `A`. -/
def auxGraph {V : Type*} (G : SimpleGraph V) (A : Finset V) : SimpleGraph A where
  Adj u v := u ≠ v ∧
    ((∃ b, b ∉ A ∧ G.Adj b u.1 ∧ G.Adj b v.1) ∨
     (∃ b₁, b₁ ∉ A ∧ ∃ b₂, b₂ ∉ A ∧
        G.Adj b₁ b₂ ∧ G.Adj b₁ u.1 ∧ G.Adj b₂ v.1))
  symm := ⟨fun u v h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨b, hb, hbu, hbv⟩ | ⟨b₁, hb₁, b₂, hb₂, h12, h1u, h2v⟩
    · exact Or.inl ⟨b, hb, hbv, hbu⟩
    · exact Or.inr ⟨b₂, hb₂, b₁, hb₁, h12.symm, h2v, h1u⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Witness relation associating an edge `e` of `auxGraph G A` with a vertex `b ∉ A`. -/
private def AuxWitness {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (e : Sym2 A) (b : V) : Prop :=
  b ∉ A ∧ ∃ u v : A, e = s(u, v) ∧ u ≠ v ∧
    ((G.Adj b u.1 ∧ G.Adj b v.1) ∨
     (∃ b', b' ∉ A ∧ G.Adj b b' ∧ G.Adj b u.1 ∧ G.Adj b' v.1))

private lemma card_pair_eq_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b x y : V}
    (hdeg : G.degree b ≤ 2) (hxy : x ≠ y) (hx : G.Adj b x) (hy : G.Adj b y) :
    G.neighborFinset b = {x, y} := by
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset b := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact (mem_neighborFinset G b z).mpr hx
    · rw [mem_singleton.mp hz']
      exact (mem_neighborFinset G b y).mpr hy
  have hcard_le : (G.neighborFinset b).card ≤ ({x, y} : Finset V).card := by
    rw [G.card_neighborFinset_eq_degree, card_pair hxy]
    exact hdeg
  exact (eq_of_subset_of_card_le hsub hcard_le).symm

private lemma auxWitness_unique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    (hdeg : ∀ b ∉ A, G.degree b ≤ 2) {e₁ e₂ : Sym2 A} {b : V}
    (h1 : AuxWitness G A e₁ b) (h2 : AuxWitness G A e₂ b) : e₁ = e₂ := by
  rcases h1 with ⟨hb, u₁, v₁, rfl, huv₁, hc₁⟩
  rcases h2 with ⟨_, u₂, v₂, rfl, huv₂, hc₂⟩
  have hne₁ : u₁.1 ≠ v₁.1 := fun h => huv₁ (Subtype.ext h)
  have hne₂ : u₂.1 ≠ v₂.1 := fun h => huv₂ (Subtype.ext h)
  rcases hc₁ with ⟨hbu₁, hbv₁⟩ | ⟨b₁', hb₁', hbb₁', hbu₁, hb₁'v₁⟩
  · have hNb := card_pair_eq_neighborFinset G (hdeg b hb) hne₁ hbu₁ hbv₁
    rcases hc₂ with ⟨hbu₂, hbv₂⟩ | ⟨b₂', hb₂', hbb₂', _, _⟩
    · have hu₂ : u₂.1 ∈ ({u₁.1, v₁.1} : Finset V) :=
        hNb ▸ (mem_neighborFinset G b u₂.1).mpr hbu₂
      have hv₂ : v₂.1 ∈ ({u₁.1, v₁.1} : Finset V) :=
        hNb ▸ (mem_neighborFinset G b v₂.1).mpr hbv₂
      simp only [mem_insert, mem_singleton] at hu₂ hv₂
      rcases hu₂ with hu₂ | hu₂ <;> rcases hv₂ with hv₂ | hv₂
      · exact absurd (hu₂.trans hv₂.symm) hne₂
      · rw [Subtype.ext hu₂, Subtype.ext hv₂]
      · rw [Subtype.ext hu₂, Subtype.ext hv₂, Sym2.eq_swap]
      · exact absurd (hu₂.trans hv₂.symm) hne₂
    · have hb₂'_mem : b₂' ∈ ({u₁.1, v₁.1} : Finset V) :=
        hNb ▸ (mem_neighborFinset G b b₂').mpr hbb₂'
      simp only [mem_insert, mem_singleton] at hb₂'_mem
      rcases hb₂'_mem with rfl | rfl
      · exact absurd u₁.2 hb₂'
      · exact absurd v₁.2 hb₂'
  · have hb₁'_ne_u₁ : b₁' ≠ u₁.1 := fun h => hb₁' (h ▸ u₁.2)
    have hNb := card_pair_eq_neighborFinset G (hdeg b hb) hb₁'_ne_u₁ hbb₁' hbu₁
    rcases hc₂ with ⟨hbu₂, hbv₂⟩ | ⟨b₂', hb₂', hbb₂', hbu₂, hb₂'v₂⟩
    · have hu₂ : u₂.1 ∈ ({b₁', u₁.1} : Finset V) :=
        hNb ▸ (mem_neighborFinset G b u₂.1).mpr hbu₂
      have hv₂ : v₂.1 ∈ ({b₁', u₁.1} : Finset V) :=
        hNb ▸ (mem_neighborFinset G b v₂.1).mpr hbv₂
      simp only [mem_insert, mem_singleton] at hu₂ hv₂
      have hu₂' : u₂.1 = u₁.1 := hu₂.resolve_left (fun h => hb₁' (h ▸ u₂.2))
      have hv₂' : v₂.1 = u₁.1 := hv₂.resolve_left (fun h => hb₁' (h ▸ v₂.2))
      exact absurd (hu₂'.trans hv₂'.symm) hne₂
    · have hb₂'_mem : b₂' ∈ ({b₁', u₁.1} : Finset V) :=
        hNb ▸ (mem_neighborFinset G b b₂').mpr hbb₂'
      have hu₂_mem : u₂.1 ∈ ({b₁', u₁.1} : Finset V) :=
        hNb ▸ (mem_neighborFinset G b u₂.1).mpr hbu₂
      simp only [mem_insert, mem_singleton] at hb₂'_mem hu₂_mem
      have hb'_eq : b₂' = b₁' := hb₂'_mem.resolve_right (fun h => hb₂' (h ▸ u₁.2))
      have hu_eq : u₂.1 = u₁.1 := hu₂_mem.resolve_left (fun h => hb₁' (h ▸ u₂.2))
      rw [hb'_eq] at hb₂'v₂
      have hb_ne_v₁ : b ≠ v₁.1 := fun h => hb (h ▸ v₁.2)
      have hNb' :=
        card_pair_eq_neighborFinset G (hdeg b₁' hb₁') hb_ne_v₁ hbb₁'.symm hb₁'v₁
      have hv₂_mem : v₂.1 ∈ ({b, v₁.1} : Finset V) :=
        hNb' ▸ (mem_neighborFinset G b₁' v₂.1).mpr hb₂'v₂
      simp only [mem_insert, mem_singleton] at hv₂_mem
      have hv_eq : v₂.1 = v₁.1 := hv₂_mem.resolve_left (fun h => hb (h ▸ v₂.2))
      rw [Subtype.ext hu_eq, Subtype.ext hv_eq]

/-- The number of edges of `auxGraph G A` is at most `(univ \ A).card`. -/
theorem auxGraph_card_edges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    [DecidableRel (auxGraph G A).Adj]
    (hdeg : ∀ b ∉ A, G.degree b ≤ 2) :
    (auxGraph G A).edgeFinset.card ≤ (univ \ A).card := by
  classical
  by_cases hne : (auxGraph G A).edgeFinset.Nonempty
  · have hex : ∀ e ∈ (auxGraph G A).edgeFinset, ∃ b ∈ univ \ A, AuxWitness G A e b := by
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (auxGraph G A).Adj u v := he
        rcases hadj.2 with ⟨b, hb, hbu, hbv⟩ | ⟨b₁, hb₁, b₂, hb₂, h12, h1u, h2v⟩
        · exact ⟨b, mem_sdiff.mpr ⟨mem_univ b, hb⟩,
            hb, u, v, rfl, hadj.1, Or.inl ⟨hbu, hbv⟩⟩
        · exact ⟨b₁, mem_sdiff.mpr ⟨mem_univ b₁, hb₁⟩,
            hb₁, u, v, rfl, hadj.1, Or.inr ⟨b₂, hb₂, h12, h1u, h2v⟩⟩
    choose f hf_mem hf_wit using hex
    obtain ⟨e₀, he₀⟩ := hne
    let g : Sym2 A → V := fun e =>
      if h : e ∈ (auxGraph G A).edgeFinset then f e h else f e₀ he₀
    refine card_le_card_of_injOn g ?_ ?_
    · intro e he
      have he' : e ∈ (auxGraph G A).edgeFinset := mem_coe.mp he
      simp only [g, he', ↓reduceDIte]
      exact hf_mem e he'
    · intro e₁ he₁ e₂ he₂ heq
      have he₁' : e₁ ∈ (auxGraph G A).edgeFinset := mem_coe.mp he₁
      have he₂' : e₂ ∈ (auxGraph G A).edgeFinset := mem_coe.mp he₂
      simp only [g, he₁', he₂', ↓reduceDIte] at heq
      exact auxWitness_unique G hdeg (hf_wit e₁ he₁') (heq ▸ hf_wit e₂ he₂')
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- Convenience corollary: `(auxGraph G A).edgeFinset.card ≤ Fintype.card V`. -/
theorem auxGraph_card_edges_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V}
    [DecidableRel (auxGraph G A).Adj]
    (hdeg : ∀ b ∉ A, G.degree b ≤ 2) :
    (auxGraph G A).edgeFinset.card ≤ Fintype.card V :=
  (auxGraph_card_edges_le G hdeg).trans ((card_le_card sdiff_subset).trans (by simp))

/-! ### 3. Majority high-degree color -/

/-- In any 2-coloring of the edges of `K_{12n}` (`n ≥ 1`), one of the two colors has at least
`6n` vertices of degree at least `6n`. -/
theorem exists_majority_degree_color {n : ℕ}
    (C : SimpleGraph (Fin (12 * n))) [DecidableRel C.Adj] :
    6 * n ≤ (univ.filter (fun v => 6 * n ≤ C.degree v)).card ∨
    6 * n ≤ (univ.filter (fun v => 6 * n ≤ Cᶜ.degree v)).card := by
  let S₁ : Finset (Fin (12 * n)) := univ.filter (fun v => 6 * n ≤ C.degree v)
  let S₂ : Finset (Fin (12 * n)) := univ.filter (fun v => 6 * n ≤ Cᶜ.degree v)
  have hcover : (univ : Finset (Fin (12 * n))) ⊆ S₁ ∪ S₂ := by
    intro v _
    have hcomp : Cᶜ.degree v = Fintype.card (Fin (12 * n)) - 1 - C.degree v :=
      C.degree_compl v
    have hlt : C.degree v < Fintype.card (Fin (12 * n)) := C.degree_lt_card_verts v
    rw [Fintype.card_fin] at hcomp hlt
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : 6 * n ≤ C.degree v
    · exact Or.inl ⟨mem_univ v, h⟩
    · exact Or.inr ⟨mem_univ v, by omega⟩
  have hcard : 12 * n ≤ S₁.card + S₂.card := by
    calc 12 * n = (univ : Finset (Fin (12 * n))).card := by simp
      _ ≤ (S₁ ∪ S₂).card := card_le_card hcover
      _ ≤ S₁.card + S₂.card := card_union_le S₁ S₂
  change 6 * n ≤ S₁.card ∨ 6 * n ≤ S₂.card
  omega

/-! ### 4. Bad-pair graph and triangle-freeness -/

/-- The set of vertices of degree at least `6n` in `R`. -/
def highDegSet {n : ℕ} (R : SimpleGraph (Fin (12 * n))) [DecidableRel R.Adj] :
    Finset (Fin (12 * n)) :=
  univ.filter (fun v => 6 * n ≤ R.degree v)

/-- The bad-pair graph on `highDegSet R`: distinct high-degree vertices `u, v` are adjacent
iff they have fewer than `2n` common neighbors in `R`. -/
def badPairGraph {n : ℕ} (R : SimpleGraph (Fin (12 * n))) [DecidableRel R.Adj] :
    SimpleGraph (highDegSet R) where
  Adj u v := u ≠ v ∧ (R.neighborFinset u.1 ∩ R.neighborFinset v.1).card < 2 * n
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The bad-pair graph on `highDegSet R` is triangle-free for `n ≥ 1`. -/
theorem badPairGraph_triangleFree {n : ℕ}
    (R : SimpleGraph (Fin (12 * n))) [DecidableRel R.Adj] :
    ∀ u v w : highDegSet R,
      (badPairGraph R).Adj u v → (badPairGraph R).Adj u w → ¬ (badPairGraph R).Adj v w := by
  intro u v w huv huw hvw
  set Nu := R.neighborFinset u.1
  set Nv := R.neighborFinset v.1
  set Nw := R.neighborFinset w.1
  have hdu : 6 * n ≤ Nu.card := by
    rw [R.card_neighborFinset_eq_degree]
    exact (mem_filter.mp u.2).2
  have hdv : 6 * n ≤ Nv.card := by
    rw [R.card_neighborFinset_eq_degree]
    exact (mem_filter.mp v.2).2
  have hdw : 6 * n ≤ Nw.card := by
    rw [R.card_neighborFinset_eq_degree]
    exact (mem_filter.mp w.2).2
  set Sv := Nv \ Nu
  set Sw := Nw \ Nu
  have hSv_add : Sv.card + (Nv ∩ Nu).card = Nv.card := card_sdiff_add_card_inter Nv Nu
  have hSw_add : Sw.card + (Nw ∩ Nu).card = Nw.card := card_sdiff_add_card_inter Nw Nu
  have huv_card : (Nv ∩ Nu).card < 2 * n := by rw [inter_comm]; exact huv.2
  have huw_card : (Nw ∩ Nu).card < 2 * n := by rw [inter_comm]; exact huw.2
  have hsub_compl : Sv ∪ Sw ⊆ univ \ Nu := by
    intro x hx
    rw [mem_sdiff]
    rcases mem_union.mp hx with hx | hx
    · exact ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
    · exact ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
  have hcompl_add : (univ \ Nu).card + (univ ∩ Nu).card = (univ : Finset (Fin (12 * n))).card :=
    card_sdiff_add_card_inter univ Nu
  have hcompl_card : (univ \ Nu).card + Nu.card = 12 * n := by
    simpa [univ_inter] using hcompl_add
  have hunion_le : (Sv ∪ Sw).card ≤ (univ \ Nu).card := card_le_card hsub_compl
  have hunion_inter : (Sv ∪ Sw).card + (Sv ∩ Sw).card = Sv.card + Sw.card :=
    card_union_add_card_inter Sv Sw
  have hinter_sub : Sv ∩ Sw ⊆ Nv ∩ Nw :=
    inter_subset_inter sdiff_subset sdiff_subset
  have hinter_le : (Sv ∩ Sw).card ≤ (Nv ∩ Nw).card := card_le_card hinter_sub
  have hvw_card : (Nv ∩ Nw).card < 2 * n := hvw.2
  omega

/-! ### 5. Packing a sparse graph into the complement of a triangle-free graph -/

/-- Greedy extension step for `pack_into_compl_triangleFree`: given a partial injective map `φ`
on `S ⊇ X` avoiding `H₀`-edges on `Gstar`-adjacent pairs, extend `φ` to all of `α`. -/
private lemma extend_packing {U α : Type*} [Fintype U] [DecidableEq U]
    [Fintype α] [DecidableEq α]
    (H₀ : SimpleGraph U) [DecidableRel H₀.Adj]
    (Gstar : SimpleGraph α) [DecidableRel Gstar.Adj]
    {n t : ℕ} (hα : Fintype.card α ≤ n) (hU : 3 * n ≤ Fintype.card U)
    (hmaxdeg : ∀ u : U, H₀.degree u ≤ t)
    (X : Finset α) (hX_deg : ∀ a ∉ X, t * Gstar.degree a ≤ 2 * n) :
    ∀ (k : ℕ) (S : Finset α) (φ : α → U),
      (univ \ S).card = k →
      X ⊆ S →
      Set.InjOn φ S →
      (∀ a₁ ∈ S, ∀ a₂ ∈ S, Gstar.Adj a₁ a₂ → ¬ H₀.Adj (φ a₁) (φ a₂)) →
      ∃ ψ : α → U, Function.Injective ψ ∧
        ∀ a₁ a₂, Gstar.Adj a₁ a₂ → ¬ H₀.Adj (ψ a₁) (ψ a₂) := by
  intro k
  induction k with
  | zero =>
    intro S φ hk _ hinj hfree
    have hS : S = univ := by
      ext a
      simp only [mem_univ, iff_true]
      by_contra ha
      have hpos : 0 < (univ \ S).card := card_pos.mpr ⟨a, mem_sdiff.mpr ⟨mem_univ a, ha⟩⟩
      omega
    subst hS
    refine ⟨φ, fun a₁ a₂ h => hinj (mem_univ a₁) (mem_univ a₂) h, ?_⟩
    intro a₁ a₂ hadj
    exact hfree a₁ (mem_univ a₁) a₂ (mem_univ a₂) hadj
  | succ k ih =>
    intro S φ hk hXS hinj hfree
    have hne : (univ \ S).Nonempty := card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hne
    have hyS : y ∉ S := (mem_sdiff.mp hy).2
    have hyX : y ∉ X := fun h => hyS (hXS h)
    have hydeg : t * Gstar.degree y ≤ 2 * n := hX_deg y hyX
    have hS_lt : S.card < Fintype.card α := by
      have hsub : S ⊂ univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S, fun h => hyS (h ▸ mem_univ y)⟩
      exact (card_lt_card hsub).trans_eq (card_univ)
    let N_S : Finset α := S.filter (Gstar.Adj y)
    let forb : Finset U := S.image φ ∪ N_S.biUnion (fun a => H₀.neighborFinset (φ a))
    have hNS_sub : N_S ⊆ Gstar.neighborFinset y := by
      intro a ha
      exact (mem_neighborFinset Gstar y a).mpr (mem_filter.mp ha).2
    have hNS_card : N_S.card ≤ Gstar.degree y := by
      calc N_S.card ≤ (Gstar.neighborFinset y).card := card_le_card hNS_sub
        _ = Gstar.degree y := Gstar.card_neighborFinset_eq_degree y
    have hbi_le : (N_S.biUnion (fun a => H₀.neighborFinset (φ a))).card ≤ 2 * n := by
      calc (N_S.biUnion (fun a => H₀.neighborFinset (φ a))).card
          ≤ ∑ a ∈ N_S, (H₀.neighborFinset (φ a)).card := card_biUnion_le
        _ ≤ ∑ _a ∈ N_S, t := sum_le_sum (fun a _ => by
            rw [H₀.card_neighborFinset_eq_degree]
            exact hmaxdeg (φ a))
        _ = N_S.card * t := by simp
        _ ≤ Gstar.degree y * t := Nat.mul_le_mul_right t hNS_card
        _ = t * Gstar.degree y := Nat.mul_comm _ _
        _ ≤ 2 * n := hydeg
    have hforb_lt : forb.card < (univ : Finset U).card := by
      have h1 : forb.card ≤ (S.image φ).card +
          (N_S.biUnion (fun a => H₀.neighborFinset (φ a))).card := card_union_le _ _
      have h2 : (S.image φ).card ≤ S.card := card_image_le
      have h3 : (univ : Finset U).card = Fintype.card U := card_univ
      omega
    have havail : (univ \ forb).Nonempty := by
      rw [← card_pos]
      have hadd := card_sdiff_add_card_inter univ forb
      rw [univ_inter] at hadd
      omega
    obtain ⟨u, hu⟩ := havail
    have hu_not_forb : u ∉ forb := (mem_sdiff.mp hu).2
    have hu_not_img : u ∉ S.image φ := fun h => hu_not_forb (mem_union_left _ h)
    have hu_not_bi : u ∉ N_S.biUnion (fun a => H₀.neighborFinset (φ a)) :=
      fun h => hu_not_forb (mem_union_right _ h)
    let φ' : α → U := Function.update φ y u
    have hcard' : (univ \ insert y S).card = k := by
      have h1 : insert y (univ \ insert y S) = univ \ S := by
        ext a
        simp only [mem_insert, mem_sdiff, mem_univ, true_and]
        by_cases hay : a = y
        · subst hay; simp [hyS]
        · simp [hay]
      have hy_not : y ∉ univ \ insert y S := by simp
      have h2 := card_insert_of_notMem hy_not
      rw [h1, hk] at h2
      omega
    refine ih (insert y S) φ' hcard' (hXS.trans (subset_insert y S)) ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [mem_coe, mem_insert] at ha₁ ha₂
      rcases ha₁ with rfl | ha₁ <;> rcases ha₂ with rfl | ha₂
      · rfl
      · have hne : a₂ ≠ a₁ := fun h => hyS (h ▸ ha₂)
        simp only [φ', Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₂, ha₂, heq.symm⟩) hu_not_img
      · have hne : a₁ ≠ a₂ := fun h => hyS (h ▸ ha₁)
        simp only [φ', Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₁, ha₁, heq⟩) hu_not_img
      · have hne₁ : a₁ ≠ y := fun h => hyS (h ▸ ha₁)
        have hne₂ : a₂ ≠ y := fun h => hyS (h ▸ ha₂)
        simp only [φ', Function.update_of_ne hne₁, Function.update_of_ne hne₂] at heq
        exact hinj ha₁ ha₂ heq
    · intro a₁ ha₁ a₂ ha₂ hadj
      rcases mem_insert.mp ha₁ with rfl | ha₁S
      · rcases mem_insert.mp ha₂ with rfl | ha₂S
        · exact absurd hadj (Gstar.loopless.irrefl _)
        · have hne : a₂ ≠ a₁ := fun h => hyS (h ▸ ha₂S)
          simp only [φ', Function.update_self, Function.update_of_ne hne]
          intro hH
          apply hu_not_bi
          refine mem_biUnion.mpr ⟨a₂, mem_filter.mpr ⟨ha₂S, hadj⟩, ?_⟩
          exact (mem_neighborFinset H₀ (φ a₂) u).mpr hH.symm
      · rcases mem_insert.mp ha₂ with rfl | ha₂S
        · have hne : a₁ ≠ a₂ := fun h => hyS (h ▸ ha₁S)
          simp only [φ', Function.update_self, Function.update_of_ne hne]
          intro hH
          apply hu_not_bi
          refine mem_biUnion.mpr ⟨a₁, mem_filter.mpr ⟨ha₁S, hadj.symm⟩, ?_⟩
          exact (mem_neighborFinset H₀ (φ a₁) u).mpr hH
        · have hne₁ : a₁ ≠ y := fun h => hyS (h ▸ ha₁S)
          have hne₂ : a₂ ≠ y := fun h => hyS (h ▸ ha₂S)
          simp only [φ', Function.update_of_ne hne₁, Function.update_of_ne hne₂]
          exact hfree a₁ ha₁S a₂ ha₂S hadj

/-- Any graph `Gstar` on at most `n` vertices with at most `n` edges embeds into the complement
of any triangle-free graph `H₀` on at least `3n` vertices (`n ≥ 1`). -/
theorem pack_into_compl_triangleFree {U α : Type*} [Fintype U] [DecidableEq U]
    [Fintype α] [DecidableEq α]
    (H₀ : SimpleGraph U) [DecidableRel H₀.Adj]
    (Gstar : SimpleGraph α) [DecidableRel Gstar.Adj]
    {n : ℕ} (hn : 1 ≤ n)
    (hH₀ : ∀ u v w : U, H₀.Adj u v → H₀.Adj u w → ¬ H₀.Adj v w)
    (hα : Fintype.card α ≤ n)
    (hE : Gstar.edgeFinset.card ≤ n)
    (hU : 3 * n ≤ Fintype.card U) :
    ∃ φ : α → U, Function.Injective φ ∧
      ∀ a₁ a₂, Gstar.Adj a₁ a₂ → ¬ H₀.Adj (φ a₁) (φ a₂) := by
  have hUne : (univ : Finset U).Nonempty := by
    rw [← card_pos, card_univ]
    omega
  obtain ⟨v₀, _, hv₀_max⟩ :=
    exists_max_image (univ : Finset U) (fun u => H₀.degree u) hUne
  let t : ℕ := H₀.degree v₀
  have hmaxdeg : ∀ u : U, H₀.degree u ≤ t := fun u => hv₀_max u (mem_univ u)
  let N₀ : Finset U := H₀.neighborFinset v₀
  have hN₀_card : N₀.card = t := H₀.card_neighborFinset_eq_degree v₀
  have hN₀_indep : ∀ u ∈ N₀, ∀ w ∈ N₀, ¬ H₀.Adj u w := by
    intro u hu w hw
    exact hH₀ v₀ u w
      ((mem_neighborFinset H₀ v₀ u).mp hu) ((mem_neighborFinset H₀ v₀ w).mp hw)
  by_cases ht0 : t = 0
  · have hle : Fintype.card α ≤ Fintype.card U := by omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨f, f.injective, ?_⟩
    intro a₁ a₂ _ hH
    have hdeg_pos : 0 < H₀.degree (f a₁) := by
      rw [← H₀.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨f a₂, (mem_neighborFinset H₀ (f a₁) (f a₂)).mpr hH⟩
    have hle0 := hmaxdeg (f a₁)
    omega
  · by_cases hαt : Fintype.card α ≤ t
    · have hle : Fintype.card α ≤ Fintype.card N₀ := by
        rw [Fintype.card_coe, hN₀_card]
        exact hαt
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
      refine ⟨fun a => (f a).1, fun a₁ a₂ h => f.injective (Subtype.ext h), ?_⟩
      intro a₁ a₂ _
      exact hN₀_indep (f a₁).1 (f a₁).2 (f a₂).1 (f a₂).2
    · let X : Finset α := univ.filter (fun a => 2 * n < t * Gstar.degree a)
      have hX_le_t : X.card ≤ t := by
        have hsum1 : (2 * n + 1) * X.card ≤ ∑ a ∈ X, t * Gstar.degree a := by
          calc (2 * n + 1) * X.card
              = ∑ _a ∈ X, (2 * n + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ a ∈ X, t * Gstar.degree a := sum_le_sum (fun a ha => (mem_filter.mp ha).2)
        have hsum2 : ∑ a ∈ X, t * Gstar.degree a ≤ 2 * n * t := by
          calc ∑ a ∈ X, t * Gstar.degree a
              ≤ ∑ a : α, t * Gstar.degree a :=
                sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            _ = t * ∑ a : α, Gstar.degree a := (mul_sum univ _ t).symm
            _ = t * (2 * Gstar.edgeFinset.card) := by rw [Gstar.sum_degrees_eq_twice_card_edges]
            _ ≤ t * (2 * n) := Nat.mul_le_mul_left t (Nat.mul_le_mul_left 2 hE)
            _ = 2 * n * t := Nat.mul_comm _ _
        nlinarith
      have hle_XN₀ : Fintype.card X ≤ Fintype.card N₀ := by
        rw [Fintype.card_coe, Fintype.card_coe, hN₀_card]
        exact hX_le_t
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle_XN₀
      let φ₀ : α → U := fun a => if h : a ∈ X then (f ⟨a, h⟩).1 else v₀
      have hφ₀_inj : Set.InjOn φ₀ X := by
        intro a₁ ha₁ a₂ ha₂ heq
        simp only [mem_coe] at ha₁ ha₂
        simp only [φ₀, ha₁, ha₂, ↓reduceDIte] at heq
        have hsub := f.injective (Subtype.ext heq)
        exact congrArg Subtype.val hsub
      have hφ₀_free : ∀ a₁ ∈ X, ∀ a₂ ∈ X,
          Gstar.Adj a₁ a₂ → ¬ H₀.Adj (φ₀ a₁) (φ₀ a₂) := by
        intro a₁ ha₁ a₂ ha₂ _
        simp only [φ₀, ha₁, ha₂, ↓reduceDIte]
        exact hN₀_indep (f ⟨a₁, ha₁⟩).1 (f ⟨a₁, ha₁⟩).2
          (f ⟨a₂, ha₂⟩).1 (f ⟨a₂, ha₂⟩).2
      have hX_deg : ∀ a ∉ X, t * Gstar.degree a ≤ 2 * n := by
        intro a ha
        have hnot : ¬(2 * n < t * Gstar.degree a) :=
          fun h => ha (mem_filter.mpr ⟨mem_univ a, h⟩)
        omega
      exact extend_packing H₀ Gstar hα hU hmaxdeg X hX_deg
        (univ \ X).card X φ₀ rfl subset_rfl hφ₀_inj hφ₀_free

end FormalConjecturesProofs.Erdos800
