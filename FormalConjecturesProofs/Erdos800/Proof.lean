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

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
public import FormalConjecturesProofs.Erdos800.Lemmas

/-!
# Main Proof of Erdős Problem 800

This file completes the proof of Alon's theorem (1994), *Subdivided graphs have linear Ramsey
numbers* (J. Graph Theory 1994, pp. 343–347), showing that if a graph `G` on `n` vertices has no
two adjacent vertices of degree `≥ 3`, then `R(G, G) ≤ 12 * n`.

## Outline
- `exists_edge_of_not_isContained_compl`: if `¬ G.IsContained Rᶜ`, every vertex subset of size
  `≥ |V|` contains an `R`-edge.
- `embed_from_aux_rec`: greedy extension of a good embedding of the maximal independent set `A`
  to a full copy of `G` in `R`, adding isolated outside vertices one at a time and matched
  outside pairs two at a time.
- `embed_of_majority`: combines `exists_maximal_indep_decomp`, `auxGraph_card_edges_le_card`,
  `badPairGraph_triangleFree`, `pack_into_compl_triangleFree`, and `embed_from_aux_rec`.
- `ramsey_le_twelve_mul`: handles `n = 0` and applies `exists_majority_degree_color` for `n ≥ 1`.
-/

@[expose] public section

open Finset SimpleGraph

namespace FormalConjecturesProofs.Erdos800

private lemma exists_edge_of_not_isContained_compl
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    {N : ℕ} (R : SimpleGraph (Fin N))
    (hno : ¬ G.IsContained Rᶜ)
    (W : Finset (Fin N)) (hW : Fintype.card V ≤ W.card) :
    ∃ x ∈ W, ∃ y ∈ W, R.Adj x y := by
  by_contra h
  push Not at h
  apply hno
  have hle : Fintype.card V ≤ Fintype.card W := by
    rw [Fintype.card_coe]
    exact hW
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨⟨⟨fun v => (f v).1, ?_⟩, fun u v huv => f.injective (Subtype.ext huv)⟩⟩
  intro u v huv
  have hne : (f u).1 ≠ (f v).1 := fun heq =>
    G.ne_of_adj huv (f.injective (Subtype.ext heq))
  exact ⟨hne, h (f u).1 (f u).2 (f v).1 (f v).2⟩

private lemma neighborFinset_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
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

private lemma card_sdiff_image_ge {V α : Type*} [DecidableEq α]
    (S : Finset α) (D : Finset V) (φ : V → α) :
    S.card - D.card ≤ (S \ D.image φ).card := by
  have h1 : S.card - (D.image φ).card ≤ (S \ D.image φ).card := le_card_sdiff _ _
  have h2 : (D.image φ).card ≤ D.card := card_image_le
  omega

/-- Greedy extension of a good partial embedding on `D ⊇ A` to a full copy of `G` in `R`. -/
private lemma embed_from_aux_rec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 1 ≤ n)
    {A : Finset V}
    (hA_deg : ∀ b ∉ A, G.degree b ≤ 2)
    (hA_dom : ∀ b ∉ A, ∃ a ∈ A, G.Adj b a)
    (R : SimpleGraph (Fin (12 * n))) [DecidableRel R.Adj]
    (hno : ¬ G.IsContained Rᶜ)
    (φ₀ : V → Fin (12 * n))
    (hdegR : ∀ a ∈ A, 2 * n ≤ R.degree (φ₀ a))
    (hcomm : ∀ a₁ : A, ∀ a₂ : A, (auxGraph G A).Adj a₁ a₂ →
      2 * n ≤ (R.neighborFinset (φ₀ a₁.1) ∩ R.neighborFinset (φ₀ a₂.1)).card) :
    ∀ (k : ℕ) (D : Finset V) (φ : V → Fin (12 * n)),
      (univ \ D).card = k →
      A ⊆ D →
      (∀ a ∈ A, φ a = φ₀ a) →
      (∀ b₁ ∈ D, b₁ ∉ A → ∀ b₂, b₂ ∉ A → G.Adj b₁ b₂ → b₂ ∈ D) →
      Set.InjOn φ D →
      (∀ u ∈ D, ∀ v ∈ D, G.Adj u v → R.Adj (φ u) (φ v)) →
      G.IsContained R := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D φ hk hAD hφA hclosed hinj hhom
    by_cases hk0 : k = 0
    · have hD : D = univ := by
        ext v
        simp only [mem_univ, iff_true]
        by_contra hv
        have hpos : 0 < (univ \ D).card := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hv⟩⟩
        omega
      subst hD
      refine ⟨⟨⟨φ, fun {u v} huv => hhom u (mem_univ u) v (mem_univ v) huv⟩, ?_⟩⟩
      intro u v huv
      exact hinj (mem_univ u) (mem_univ v) huv
    · have hne : (univ \ D).Nonempty := card_pos.mp (by omega)
      obtain ⟨b₁, hb₁⟩ := hne
      have hb₁D : b₁ ∉ D := (mem_sdiff.mp hb₁).2
      have hb₁A : b₁ ∉ A := fun h => hb₁D (hAD h)
      have hD_lt : D.card < n := by
        have hsub : D ⊂ univ :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨subset_univ D, fun h => hb₁D (h ▸ mem_univ b₁)⟩
        have hlt := card_lt_card hsub
        rw [card_univ, hcard] at hlt
        exact hlt
      obtain ⟨a₁, ha₁A, hb₁a₁⟩ := hA_dom b₁ hb₁A
      by_cases hex_out : ∃ b₂, b₂ ∉ A ∧ G.Adj b₁ b₂
      · obtain ⟨b₂, hb₂A, hb₁b₂⟩ := hex_out
        have hb₂_ne : b₂ ≠ b₁ := (G.ne_of_adj hb₁b₂).symm
        have hb₂D : b₂ ∉ D :=
          fun h => hb₁D (hclosed b₂ h hb₂A b₁ hb₁A hb₁b₂.symm)
        have hD_le : D.card + 2 ≤ n := by
          have hsub : insert b₁ (insert b₂ D) ⊆ univ := subset_univ _
          have hle := card_le_card hsub
          have hb₁_not : b₁ ∉ insert b₂ D := by
            simp [hb₂_ne.symm, hb₁D]
          rw [card_insert_of_notMem hb₁_not, card_insert_of_notMem hb₂D,
            card_univ, hcard] at hle
          exact hle
        obtain ⟨a₂, ha₂A, hb₂a₂⟩ := hA_dom b₂ hb₂A
        have ha₁_ne_b₂ : a₁ ≠ b₂ := fun h => hb₂A (h ▸ ha₁A)
        have ha₂_ne_b₁ : a₂ ≠ b₁ := fun h => hb₁A (h ▸ ha₂A)
        have hNb₁ : G.neighborFinset b₁ = {a₁, b₂} :=
          neighborFinset_eq_pair G (hA_deg b₁ hb₁A) ha₁_ne_b₂ hb₁a₁ hb₁b₂
        have hNb₂ : G.neighborFinset b₂ = {a₂, b₁} :=
          neighborFinset_eq_pair G (hA_deg b₂ hb₂A) ha₂_ne_b₁ hb₂a₂ hb₁b₂.symm
        have hxy_ex : ∃ x y : Fin (12 * n),
            x ∉ D.image φ ∧ y ∉ D.image φ ∧ R.Adj x y ∧
            R.Adj (φ a₁) x ∧ R.Adj (φ a₂) y := by
          by_cases ha_eq : a₁ = a₂
          · subst ha_eq
            set W := R.neighborFinset (φ a₁) \ D.image φ
            have hW_card : Fintype.card V ≤ W.card := by
              have h1 : (R.neighborFinset (φ a₁)).card - D.card ≤ W.card :=
                card_sdiff_image_ge (R.neighborFinset (φ a₁)) D φ
              have h2 : (R.neighborFinset (φ a₁)).card = R.degree (φ₀ a₁) := by
                rw [hφA a₁ ha₁A, R.card_neighborFinset_eq_degree]
              have h3 := hdegR a₁ ha₁A
              omega
            obtain ⟨x, hxW, y, hyW, hxy⟩ :=
              exists_edge_of_not_isContained_compl G R hno W hW_card
            exact ⟨x, y, (mem_sdiff.mp hxW).2, (mem_sdiff.mp hyW).2, hxy,
              (mem_neighborFinset R (φ a₁) x).mp (mem_sdiff.mp hxW).1,
              (mem_neighborFinset R (φ a₁) y).mp (mem_sdiff.mp hyW).1⟩
          · have haux : (auxGraph G A).Adj ⟨a₁, ha₁A⟩ ⟨a₂, ha₂A⟩ :=
              ⟨fun h => ha_eq (congrArg Subtype.val h),
                Or.inr ⟨b₁, hb₁A, b₂, hb₂A, hb₁b₂, hb₁a₁, hb₂a₂⟩⟩
            set W := (R.neighborFinset (φ a₁) ∩ R.neighborFinset (φ a₂)) \ D.image φ
            have hW_card : Fintype.card V ≤ W.card := by
              have h1 :
                  (R.neighborFinset (φ a₁) ∩ R.neighborFinset (φ a₂)).card - D.card ≤
                  W.card :=
                card_sdiff_image_ge
                  (R.neighborFinset (φ a₁) ∩ R.neighborFinset (φ a₂)) D φ
              have h2 := hcomm ⟨a₁, ha₁A⟩ ⟨a₂, ha₂A⟩ haux
              rw [← hφA a₁ ha₁A, ← hφA a₂ ha₂A] at h2
              omega
            obtain ⟨x, hxW, y, hyW, hxy⟩ :=
              exists_edge_of_not_isContained_compl G R hno W hW_card
            have hx_inter := mem_inter.mp (mem_sdiff.mp hxW).1
            have hy_inter := mem_inter.mp (mem_sdiff.mp hyW).1
            exact ⟨x, y, (mem_sdiff.mp hxW).2, (mem_sdiff.mp hyW).2, hxy,
              (mem_neighborFinset R (φ a₁) x).mp hx_inter.1,
              (mem_neighborFinset R (φ a₂) y).mp hy_inter.2⟩
        obtain ⟨x, y, hxD, hyD, hxy, ha₁x, ha₂y⟩ := hxy_ex
        have hxy_ne : x ≠ y := R.ne_of_adj hxy
        let D' : Finset V := insert b₁ (insert b₂ D)
        let φ' : V → Fin (12 * n) := Function.update (Function.update φ b₂ y) b₁ x
        have hφ'_b₁ : φ' b₁ = x := by simp [φ']
        have hφ'_b₂ : φ' b₂ = y := by simp [φ', hb₂_ne]
        have hφ'_D : ∀ v ∈ D, φ' v = φ v := by
          intro v hv
          have hv1 : v ≠ b₁ := fun h => hb₁D (h ▸ hv)
          have hv2 : v ≠ b₂ := fun h => hb₂D (h ▸ hv)
          simp [φ', hv1, hv2]
        have hD'_card : (univ \ D').card < k := by
          have h1 : insert b₁ (insert b₂ (univ \ D')) = univ \ D := by
            ext v
            simp only [D', mem_insert, mem_sdiff, mem_univ, true_and]
            by_cases h1 : v = b₁ <;> by_cases h2 : v = b₂ <;> simp [h1, h2, hb₁D, hb₂D]
          have hb₂_not : b₂ ∉ univ \ D' := by simp [D']
          have hb₁_not : b₁ ∉ insert b₂ (univ \ D') := by simp [D', hb₂_ne.symm]
          have h2 := card_insert_of_notMem hb₁_not
          rw [card_insert_of_notMem hb₂_not, h1, hk] at h2
          omega
        refine ih (univ \ D').card hD'_card D' φ' rfl
          (hAD.trans ((subset_insert b₂ D).trans (subset_insert b₁ _))) ?_ ?_ ?_ ?_
        · intro a ha
          rw [hφ'_D a (hAD ha)]
          exact hφA a ha
        · intro u hu huA v hvA huv
          rcases mem_insert.mp hu with hu1 | hu'
          · rw [hu1] at huv
            have hv_mem : v ∈ ({a₁, b₂} : Finset V) :=
              hNb₁ ▸ (mem_neighborFinset G b₁ v).mpr huv
            simp only [mem_insert, mem_singleton] at hv_mem
            have hvb₂ : v = b₂ := hv_mem.resolve_left (fun h => hvA (h ▸ ha₁A))
            rw [hvb₂]
            exact mem_insert_of_mem (mem_insert_self b₂ D)
          · rcases mem_insert.mp hu' with hu2 | huD
            · rw [hu2] at huv
              have hv_mem : v ∈ ({a₂, b₁} : Finset V) :=
                hNb₂ ▸ (mem_neighborFinset G b₂ v).mpr huv
              simp only [mem_insert, mem_singleton] at hv_mem
              have hvb₁ : v = b₁ := hv_mem.resolve_left (fun h => hvA (h ▸ ha₂A))
              rw [hvb₁]
              exact mem_insert_self b₁ _
            · exact mem_insert_of_mem (mem_insert_of_mem (hclosed u huD huA v hvA huv))
        · intro u hu v hv heq
          simp only [D', mem_coe, mem_insert] at hu hv
          rcases hu with hu1 | hu2 | huD <;> rcases hv with hv1 | hv2 | hvD
          · exact hu1.trans hv1.symm
          · rw [hu1, hv2, hφ'_b₁, hφ'_b₂] at heq
            exact absurd heq hxy_ne
          · rw [hu1, hφ'_b₁, hφ'_D v hvD] at heq
            exact absurd (mem_image.mpr ⟨v, hvD, heq.symm⟩) hxD
          · rw [hu2, hv1, hφ'_b₂, hφ'_b₁] at heq
            exact absurd heq.symm hxy_ne
          · exact hu2.trans hv2.symm
          · rw [hu2, hφ'_b₂, hφ'_D v hvD] at heq
            exact absurd (mem_image.mpr ⟨v, hvD, heq.symm⟩) hyD
          · rw [hv1, hφ'_b₁, hφ'_D u huD] at heq
            exact absurd (mem_image.mpr ⟨u, huD, heq⟩) hxD
          · rw [hv2, hφ'_b₂, hφ'_D u huD] at heq
            exact absurd (mem_image.mpr ⟨u, huD, heq⟩) hyD
          · rw [hφ'_D u huD, hφ'_D v hvD] at heq
            exact hinj huD hvD heq
        · intro u hu v hv huv
          simp only [D', mem_insert] at hu hv
          rcases hu with hu1 | hu2 | huD <;> rcases hv with hv1 | hv2 | hvD
          · rw [hu1, hv1] at huv
            exact absurd huv (G.loopless.irrefl _)
          · rw [hu1, hv2, hφ'_b₁, hφ'_b₂]
            exact hxy
          · rw [hu1] at huv ⊢
            rw [hφ'_b₁, hφ'_D v hvD]
            have hv_ne2 : v ≠ b₂ := fun h => hb₂D (h ▸ hvD)
            have hv_mem : v ∈ ({a₁, b₂} : Finset V) :=
              hNb₁ ▸ (mem_neighborFinset G b₁ v).mpr huv
            simp only [mem_insert, mem_singleton] at hv_mem
            rw [hv_mem.resolve_right hv_ne2]
            exact ha₁x.symm
          · rw [hu2, hv1, hφ'_b₂, hφ'_b₁]
            exact hxy.symm
          · rw [hu2, hv2] at huv
            exact absurd huv (G.loopless.irrefl _)
          · rw [hu2] at huv ⊢
            rw [hφ'_b₂, hφ'_D v hvD]
            have hv_ne1 : v ≠ b₁ := fun h => hb₁D (h ▸ hvD)
            have hv_mem : v ∈ ({a₂, b₁} : Finset V) :=
              hNb₂ ▸ (mem_neighborFinset G b₂ v).mpr huv
            simp only [mem_insert, mem_singleton] at hv_mem
            rw [hv_mem.resolve_right hv_ne1]
            exact ha₂y.symm
          · rw [hv1] at huv ⊢
            rw [hφ'_b₁, hφ'_D u huD]
            have hu_ne2 : u ≠ b₂ := fun h => hb₂D (h ▸ huD)
            have hu_mem : u ∈ ({a₁, b₂} : Finset V) :=
              hNb₁ ▸ (mem_neighborFinset G b₁ u).mpr huv.symm
            simp only [mem_insert, mem_singleton] at hu_mem
            rw [hu_mem.resolve_right hu_ne2]
            exact ha₁x
          · rw [hv2] at huv ⊢
            rw [hφ'_b₂, hφ'_D u huD]
            have hu_ne1 : u ≠ b₁ := fun h => hb₁D (h ▸ huD)
            have hu_mem : u ∈ ({a₂, b₁} : Finset V) :=
              hNb₂ ▸ (mem_neighborFinset G b₂ u).mpr huv.symm
            simp only [mem_insert, mem_singleton] at hu_mem
            rw [hu_mem.resolve_right hu_ne1]
            exact ha₂y
          · rw [hφ'_D u huD, hφ'_D v hvD]
            exact hhom u huD v hvD huv
      · push Not at hex_out
        have hx_ex : ∃ x : Fin (12 * n),
            x ∉ D.image φ ∧ ∀ z, G.Adj b₁ z → R.Adj x (φ z) := by
          by_cases hex2 : ∃ a₂ ∈ A, a₂ ≠ a₁ ∧ G.Adj b₁ a₂
          · obtain ⟨a₂, ha₂A, ha₂_ne, hb₁a₂⟩ := hex2
            have hNb₁ : G.neighborFinset b₁ = {a₁, a₂} :=
              neighborFinset_eq_pair G (hA_deg b₁ hb₁A) ha₂_ne.symm hb₁a₁ hb₁a₂
            have haux : (auxGraph G A).Adj ⟨a₁, ha₁A⟩ ⟨a₂, ha₂A⟩ :=
              ⟨fun h => ha₂_ne (congrArg Subtype.val h).symm,
                Or.inl ⟨b₁, hb₁A, hb₁a₁, hb₁a₂⟩⟩
            set W := (R.neighborFinset (φ a₁) ∩ R.neighborFinset (φ a₂)) \ D.image φ
            have hW_pos : 0 < W.card := by
              have h1 :
                  (R.neighborFinset (φ a₁) ∩ R.neighborFinset (φ a₂)).card - D.card ≤
                  W.card :=
                card_sdiff_image_ge
                  (R.neighborFinset (φ a₁) ∩ R.neighborFinset (φ a₂)) D φ
              have h2 := hcomm ⟨a₁, ha₁A⟩ ⟨a₂, ha₂A⟩ haux
              rw [← hφA a₁ ha₁A, ← hφA a₂ ha₂A] at h2
              omega
            obtain ⟨x, hxW⟩ := card_pos.mp hW_pos
            have hx_inter := mem_inter.mp (mem_sdiff.mp hxW).1
            refine ⟨x, (mem_sdiff.mp hxW).2, fun z hz => ?_⟩
            have hz_mem : z ∈ ({a₁, a₂} : Finset V) :=
              hNb₁ ▸ (mem_neighborFinset G b₁ z).mpr hz
            simp only [mem_insert, mem_singleton] at hz_mem
            rcases hz_mem with hza₁ | hza₂
            · rw [hza₁]
              exact ((mem_neighborFinset R (φ a₁) x).mp hx_inter.1).symm
            · rw [hza₂]
              exact ((mem_neighborFinset R (φ a₂) x).mp hx_inter.2).symm
          · push Not at hex2
            set W := R.neighborFinset (φ a₁) \ D.image φ
            have hW_pos : 0 < W.card := by
              have h1 : (R.neighborFinset (φ a₁)).card - D.card ≤ W.card :=
                card_sdiff_image_ge (R.neighborFinset (φ a₁)) D φ
              have h2 : (R.neighborFinset (φ a₁)).card = R.degree (φ₀ a₁) := by
                rw [hφA a₁ ha₁A, R.card_neighborFinset_eq_degree]
              have h3 := hdegR a₁ ha₁A
              omega
            obtain ⟨x, hxW⟩ := card_pos.mp hW_pos
            refine ⟨x, (mem_sdiff.mp hxW).2, fun z hz => ?_⟩
            have hzA : z ∈ A := by
              by_contra hznotA
              exact hex_out z hznotA hz
            have hza₁ : z = a₁ := by
              by_contra hne
              exact hex2 z hzA hne hz
            rw [hza₁]
            exact ((mem_neighborFinset R (φ a₁) x).mp (mem_sdiff.mp hxW).1).symm
        obtain ⟨x, hxD, hxadj⟩ := hx_ex
        let D' : Finset V := insert b₁ D
        let φ' : V → Fin (12 * n) := Function.update φ b₁ x
        have hφ'_b₁ : φ' b₁ = x := by simp [φ']
        have hφ'_D : ∀ v ∈ D, φ' v = φ v := by
          intro v hv
          have hv1 : v ≠ b₁ := fun h => hb₁D (h ▸ hv)
          simp [φ', hv1]
        have hD'_card : (univ \ D').card < k := by
          have h1 : insert b₁ (univ \ D') = univ \ D := by
            ext v
            simp only [D', mem_insert, mem_sdiff, mem_univ, true_and]
            by_cases h1 : v = b₁ <;> simp [h1, hb₁D]
          have hb₁_not : b₁ ∉ univ \ D' := by simp [D']
          have h2 := card_insert_of_notMem hb₁_not
          rw [h1, hk] at h2
          omega
        refine ih (univ \ D').card hD'_card D' φ' rfl
          (hAD.trans (subset_insert b₁ D)) ?_ ?_ ?_ ?_
        · intro a ha
          rw [hφ'_D a (hAD ha)]
          exact hφA a ha
        · intro u hu huA v hvA huv
          rcases mem_insert.mp hu with hu1 | huD
          · rw [hu1] at huv
            exact absurd huv (hex_out v hvA)
          · exact mem_insert_of_mem (hclosed u huD huA v hvA huv)
        · intro u hu v hv heq
          simp only [D', mem_coe, mem_insert] at hu hv
          rcases hu with hu1 | huD <;> rcases hv with hv1 | hvD
          · exact hu1.trans hv1.symm
          · rw [hu1, hφ'_b₁, hφ'_D v hvD] at heq
            exact absurd (mem_image.mpr ⟨v, hvD, heq.symm⟩) hxD
          · rw [hv1, hφ'_b₁, hφ'_D u huD] at heq
            exact absurd (mem_image.mpr ⟨u, huD, heq⟩) hxD
          · rw [hφ'_D u huD, hφ'_D v hvD] at heq
            exact hinj huD hvD heq
        · intro u hu v hv huv
          simp only [D', mem_insert] at hu hv
          rcases hu with hu1 | huD <;> rcases hv with hv1 | hvD
          · rw [hu1, hv1] at huv
            exact absurd huv (G.loopless.irrefl _)
          · rw [hu1] at huv ⊢
            rw [hφ'_b₁, hφ'_D v hvD]
            exact hxadj v huv
          · rw [hv1] at huv ⊢
            rw [hφ'_b₁, hφ'_D u huD]
            exact (hxadj u huv.symm).symm
          · rw [hφ'_D u huD, hφ'_D v hvD]
            exact hhom u huD v hvD huv

/-- If a graph `R` on `12n` vertices (`n ≥ 1`) has at least `6n` vertices of degree `≥ 6n`,
then `G` embeds into `R` or into `Rᶜ`. -/
theorem embed_of_majority {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 1 ≤ n)
    (hG : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v))
    (R : SimpleGraph (Fin (12 * n))) [DecidableRel R.Adj]
    (hmaj : 6 * n ≤ (highDegSet R).card) :
    G.IsContained R ∨ G.IsContained Rᶜ := by
  by_cases hno : G.IsContained Rᶜ
  · exact Or.inr hno
  · left
    let _ : DecidableEq V := Classical.decEq V
    obtain ⟨A, hA_indep, hA_deg, hA_dom, _⟩ := exists_maximal_indep_decomp G hG
    let _ : DecidableRel (auxGraph G A).Adj := Classical.decRel _
    let _ : DecidableRel (badPairGraph R).Adj := Classical.decRel _
    have hA_card : Fintype.card A ≤ n := by
      rw [Fintype.card_coe, ← hcard]
      exact card_le_univ A
    have hE_card : (auxGraph G A).edgeFinset.card ≤ n := by
      rw [← hcard]
      exact auxGraph_card_edges_le_card G hA_deg
    have hU_card : 3 * n ≤ Fintype.card (highDegSet R) := by
      rw [Fintype.card_coe]
      omega
    obtain ⟨φA, hφA_inj, hφA_free⟩ :=
      pack_into_compl_triangleFree (badPairGraph R) (auxGraph G A) hn
        (badPairGraph_triangleFree R) hA_card hE_card hU_card
    let φ₀ : V → Fin (12 * n) := fun v =>
      if h : v ∈ A then (φA ⟨v, h⟩).1 else ⟨0, by omega⟩
    have hφ₀_eq : ∀ (a : V) (ha : a ∈ A), φ₀ a = (φA ⟨a, ha⟩).1 :=
      fun a ha => dif_pos ha
    have hdegR : ∀ a ∈ A, 2 * n ≤ R.degree (φ₀ a) := by
      intro a ha
      rw [hφ₀_eq a ha]
      have h6 := (mem_filter.mp (φA ⟨a, ha⟩).2).2
      omega
    have hcomm : ∀ a₁ : A, ∀ a₂ : A, (auxGraph G A).Adj a₁ a₂ →
        2 * n ≤ (R.neighborFinset (φ₀ a₁.1) ∩ R.neighborFinset (φ₀ a₂.1)).card := by
      intro a₁ a₂ hadj
      rw [hφ₀_eq a₁.1 a₁.2, hφ₀_eq a₂.1 a₂.2, Subtype.coe_eta, Subtype.coe_eta]
      have hnotbad := hφA_free a₁ a₂ hadj
      have hne : φA a₁ ≠ φA a₂ := fun h => hadj.1 (hφA_inj h)
      have hnotlt :
          ¬ (R.neighborFinset (φA a₁).1 ∩ R.neighborFinset (φA a₂).1).card < 2 * n :=
        fun hlt => hnotbad ⟨hne, hlt⟩
      exact Nat.le_of_not_lt hnotlt
    have hinjA : Set.InjOn φ₀ A := by
      intro a₁ ha₁ a₂ ha₂ heq
      simp only [mem_coe] at ha₁ ha₂
      rw [hφ₀_eq a₁ ha₁, hφ₀_eq a₂ ha₂] at heq
      exact congrArg Subtype.val (hφA_inj (Subtype.ext heq))
    have hhomA : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → R.Adj (φ₀ u) (φ₀ v) :=
      fun u hu v hv huv => absurd huv (hA_indep u hu v hv)
    exact embed_from_aux_rec G hcard hn hA_deg hA_dom R hno φ₀ hdegR hcomm
      (univ \ A).card A φ₀ rfl subset_rfl (fun _ _ => rfl)
      (fun b₁ hb₁ hb₁A => absurd hb₁ hb₁A) hinjA hhomA

/-- Alon (1994): every graph `G` on `n` vertices with no two adjacent vertices of degree `≥ 3`
satisfies `R(G, G) ≤ 12 * n`. -/
theorem ramsey_le_twelve_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n)
    (hG : ∀ u v, G.Adj u v → ¬(3 ≤ G.degree u ∧ 3 ≤ G.degree v)) :
    SimpleGraph.diagonalGraphRamsey G ≤ 12 * n := by
  apply Nat.sInf_le
  intro C
  by_cases hn0 : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
    exact Or.inl SimpleGraph.IsContained.of_isEmpty
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let _ : DecidableRel C.Adj := Classical.decRel C.Adj
    rcases exists_majority_degree_color C with h1 | h2
    · exact embed_of_majority G hcard hn hG C h1
    · rcases embed_of_majority G hcard hn hG Cᶜ h2 with h | h
      · exact Or.inr h
      · rw [compl_compl] at h
        exact Or.inl h

end FormalConjecturesProofs.Erdos800
