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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Helper Lemmas for the Hall Ratio Conjecture

This file provides elementary graph-theoretic and finite probabilistic-method lemmas used to
disprove the Hall Ratio Conjecture (following the join construction of
Blumenthal–Lidický–Martin–Norin–Pfender–Volec 2022 with an elementary Erdős–Rényi
deletion argument):
- `HasSimpleCycle`: existence of a simple cycle of length `k ≥ 3`.
- `greedy_indep_of_degenerate`, `exists_deg_le_one_of_no_short_cycle`,
  `indep_of_no_short_cycle`, `indep_of_max_deg`: independent set lower bounds in
  high-girth and bounded-degree graphs.
- `exists_high_girth_bounded_deg_graph`: for every `K ≥ 2`, there exists `Δ ≥ 1` such that
  for every `T ≥ 2`, there is a nonempty graph `H` on `Fin m` with `H.indepNum * K < m`,
  max degree `< Δ`, and no simple cycles of length `3 ≤ k ≤ T`.
-/

@[expose] public section

namespace FormalConjecturesProofs.HallRatio

open Finset SimpleGraph

/-! ### Simple cycles and degenerate independent sets -/

/-- A simple graph `G` has a simple cycle of length `k` if `k ≥ 3` and there is an injective
map `f : Fin k → V` such that consecutive vertices (modulo `k`) are adjacent. -/
def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ f : Fin k → V, Function.Injective f ∧
    ∀ i : Fin k, G.Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)

/-- Greedy independent set bound for `d`-degenerate subsets: if `1 ≤ d` and every nonempty
subset `S' ⊆ S` contains a vertex with fewer than `d` neighbors in `S'`, then `S` contains
an independent set `I` with `S.card ≤ d * I.card`. -/
lemma greedy_indep_of_degenerate {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (_hd : 1 ≤ d) (S : Finset V)
    (hdeg : ∀ S' ⊆ S, S'.Nonempty → ∃ v ∈ S', (S'.filter (G.Adj v)).card < d) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ d * I.card := by
  induction hcard : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Subset.rfl, by simp, by simp [← hcard]⟩
    · obtain ⟨v, hvS, hvdeg⟩ := hdeg S Subset.rfl hne
      let S' : Finset V := S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
      have hS'sub : S' ⊆ S := filter_subset _ S
      have hv_not_S' : v ∉ S' := by simp [S']
      have hS'lt : S'.card < n := by
        rw [← hcard]
        exact card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hS'sub, fun h => hv_not_S' (h ▸ hvS)⟩)
      have hS_sub : S ⊆ insert v (S.filter (G.Adj v) ∪ S') := by
        intro u hu
        by_cases huv : u = v
        · simp [huv]
        · by_cases hadj : G.Adj v u
          · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hu, hadj⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hu, huv, hadj⟩))
      have hcard_le : S.card ≤ d + S'.card := by
        have h1 := card_le_card hS_sub
        have h2 := card_insert_le v (S.filter (G.Adj v) ∪ S')
        have h3 := card_union_le (S.filter (G.Adj v)) S'
        omega
      obtain ⟨I', hI'sub, hI'indep, hI'card⟩ :=
        ih S'.card hS'lt S' (fun T hT hTne => hdeg T (hT.trans hS'sub) hTne) rfl
      refine ⟨insert v I', insert_subset hvS (hI'sub.trans hS'sub), ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · exact (mem_filter.mp (hI'sub hy)).2.2
        · exact fun h => (mem_filter.mp (hI'sub hx)).2.2 (G.adj_symm h)
        · exact hI'indep hx hy hxy
      · have hv_not_I' : v ∉ I' := fun h => hv_not_S' (hI'sub h)
        rw [card_insert_of_notMem hv_not_I', mul_add, mul_one]
        omega

/-- If `G` has no simple cycles of length `3 ≤ k ≤ T` and `S` is a nonempty vertex set with
`S.card ≤ T`, then some vertex in `S` has at most one neighbor in `S`. -/
lemma exists_deg_le_one_of_no_short_cycle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T : ℕ}
    (hcyc : ∀ k, 3 ≤ k → k ≤ T → ¬ HasSimpleCycle G k)
    (S : Finset V) (hne : S.Nonempty) (hS : S.card ≤ T) :
    ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 1 := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ L : List V, L.length = m ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ S) ∧ L.IsChain G.Adj
  have hP1 : P 1 := by
    obtain ⟨v₀, hv₀⟩ := hne
    exact ⟨[v₀], rfl, List.nodup_singleton v₀, by simp [hv₀], List.isChain_singleton v₀⟩
  have hP_le : ∀ m, P m → m ≤ S.card := by
    rintro m ⟨L, rfl, hnd, hmem, _⟩
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ S.card := card_le_card (fun x hx => hmem x (List.mem_toFinset.mp hx))
  let m := Nat.findGreatest P S.card
  have hm_ge : 1 ≤ m := Nat.le_findGreatest (by have := hP_le 1 hP1; omega) hP1
  have hPm : P m := Nat.findGreatest_spec (m := 1) (by have := hP_le 1 hP1; omega) hP1
  obtain ⟨L, hLlen, hLnd, hLmem, hLch⟩ := hPm
  have hLpos : 0 < L.length := by omega
  let v : V := L[0]'hLpos
  have hvS : v ∈ S := hLmem v (List.getElem_mem hLpos)
  refine ⟨v, hvS, ?_⟩
  have hnbr_mem : ∀ u ∈ S, G.Adj v u → u ∈ L := by
    intro u huS huv
    by_contra huL
    have hPsucc : P (m + 1) := by
      refine ⟨u :: L, by simp [hLlen], List.nodup_cons.mpr ⟨huL, hLnd⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact huS
        · exact hLmem x hx
      · cases hL : L with
        | nil => simp [hL] at hLpos
        | cons a tl =>
          have hv_eq : v = a := by simp [v, hL]
          rw [List.isChain_cons_cons]
          exact ⟨G.adj_symm (hv_eq ▸ huv), hL ▸ hLch⟩
    have hm_le := hP_le (m + 1) hPsucc
    have hgt := Nat.le_findGreatest hm_le hPsucc
    omega
  have hnbr_eq : ∀ u ∈ S.filter (G.Adj v), ∀ j : Fin L.length, L[j.1] = u → j.1 = 1 := by
    intro u hu j hj
    have huv : G.Adj v u := (mem_filter.mp hu).2
    by_cases hj0 : j.1 = 0
    · exfalso
      have : u = v := by rw [← hj]; simp [v, hj0]
      exact G.loopless.irrefl v (this ▸ huv)
    · by_contra hj1
      have hj2 : 2 ≤ j.1 := by omega
      let k := j.1 + 1
      have hk3 : 3 ≤ k := by omega
      have hkT : k ≤ T := by
        have := hP_le m ⟨L, hLlen, hLnd, hLmem, hLch⟩
        omega
      refine hcyc k hk3 hkT ⟨hk3, ?_⟩
      refine ⟨fun i => L[i.1]'(by omega), ?_, ?_⟩
      · intro a b hab
        exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp hab)
      · intro i
        by_cases hi : i.1 + 1 < k
        · have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hi
          simp only [hmod]
          exact List.isChain_iff_getElem.mp hLch i.1 (by omega)
        · have hi_eq : i.1 = j.1 := by omega
          have hmod : (i.1 + 1) % k = 0 := by
            have : i.1 + 1 = k := by omega
            rw [this, Nat.mod_self]
          simp only [hmod]
          have h1 : L[i.1]'(by omega) = u := by simpa [hi_eq] using hj
          rw [h1]
          exact G.adj_symm huv
  rw [Finset.card_le_one]
  intro u₁ hu₁ u₂ hu₂
  obtain ⟨hu₁S, huv₁⟩ := mem_filter.mp hu₁
  obtain ⟨hu₂S, huv₂⟩ := mem_filter.mp hu₂
  obtain ⟨j₁, hj₁lt, hj₁eq⟩ := List.mem_iff_getElem.mp (hnbr_mem u₁ hu₁S huv₁)
  obtain ⟨j₂, hj₂lt, hj₂eq⟩ := List.mem_iff_getElem.mp (hnbr_mem u₂ hu₂S huv₂)
  have h1 := hnbr_eq u₁ hu₁ ⟨j₁, hj₁lt⟩ hj₁eq
  have h2 := hnbr_eq u₂ hu₂ ⟨j₂, hj₂lt⟩ hj₂eq
  dsimp only at h1 h2
  rw [← hj₁eq, ← hj₂eq]
  congr 1
  omega

/-- If `G` has no simple cycles of length `3 ≤ k ≤ T` and `S.card ≤ T`, then `S` contains an
independent set `I` with `S.card ≤ 2 * I.card`. -/
theorem indep_of_no_short_cycle {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T : ℕ}
    (hcyc : ∀ k, 3 ≤ k → k ≤ T → ¬ HasSimpleCycle G k)
    (S : Finset V) (hS : S.card ≤ T) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ 2 * I.card := by
  refine greedy_indep_of_degenerate G (d := 2) (by omega) S ?_
  intro S' hS' hS'ne
  obtain ⟨v, hvS', hvdeg⟩ :=
    exists_deg_le_one_of_no_short_cycle G hcyc S' hS'ne ((card_le_card hS').trans hS)
  exact ⟨v, hvS', by omega⟩

/-- If every vertex of `G` has degree `< Δ` (with `1 ≤ Δ`), then any subset `S` contains an
independent set `I` with `S.card ≤ Δ * I.card`. -/
theorem indep_of_max_deg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v < Δ)
    (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ S.card ≤ Δ * I.card := by
  refine greedy_indep_of_degenerate G hΔ S ?_
  intro S' _ hS'ne
  obtain ⟨v, hvS'⟩ := hS'ne
  refine ⟨v, hvS', lt_of_le_of_lt ?_ (hdeg v)⟩
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card (fun u hu => (G.mem_neighborFinset v u).mpr (mem_filter.mp hu).2)

/-! ### Finite Erdős–Rényi product space and first-moment method -/

/-- Ordered pairs `u < v` in `Fin n`, representing potential edges of a graph on `Fin n`. -/
abbrev Pair (n : ℕ) := { e : Fin n × Fin n // e.1 < e.2 }

/-- A Boolean edge configuration on `Fin n`. -/
abbrev GraphConfig (n : ℕ) := Pair n → Bool

/-- Product Bernoulli weight of an edge configuration `ω` with edge probability `p`. -/
def edgeWeight {n : ℕ} (p : ℝ) (ω : GraphConfig n) : ℝ :=
  ∏ e : Pair n, if ω e then p else 1 - p

lemma edgeWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : GraphConfig n) :
    0 ≤ edgeWeight p ω := by
  apply Finset.prod_nonneg
  intro e _
  cases ω e <;> simp <;> linarith

lemma sum_edgeWeight_eq_one {n : ℕ} (p : ℝ) :
    ∑ ω : GraphConfig n, edgeWeight p ω = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Pair n) (b : Bool) => if b then p else 1 - p)).symm
  simpa [edgeWeight] using h

lemma sum_edgeWeight_filter_eq {n : ℕ} (p : ℝ) (E : Finset (Pair n)) (b₀ : Bool) :
    ∑ ω : GraphConfig n, (if ∀ e ∈ E, ω e = b₀ then edgeWeight p ω else 0) =
      (if b₀ then p else 1 - p) ^ E.card := by
  let g : Pair n → Bool → ℝ := fun e b =>
    if e ∈ E then (if b = b₀ then (if b₀ then p else 1 - p) else 0)
    else (if b then p else 1 - p)
  have hterm : ∀ ω : GraphConfig n,
      (if ∀ e ∈ E, ω e = b₀ then edgeWeight p ω else 0) = ∏ e : Pair n, g e (ω e) := by
    intro ω
    by_cases h : ∀ e ∈ E, ω e = b₀
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ E
      · simp [g, he, h e he]
      · simp [g, he]
    · rw [if_neg h]
      push Not at h
      obtain ⟨e₀, he₀E, he₀ne⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [g, he₀E, he₀ne])
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsum : ∀ e : Pair n, ∑ b : Bool, g e b =
      if e ∈ E then (if b₀ then p else 1 - p) else 1 := by
    intro e
    by_cases he : e ∈ E
    · cases b₀ <;> simp [g, he]
    · simp [g, he]
  simp_rw [hsum]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  simp

lemma exists_lt_of_expectation_lt {n : ℕ} {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : GraphConfig n → ℝ) (hF : ∑ ω : GraphConfig n, edgeWeight p ω * F ω < c) :
    ∃ ω : GraphConfig n, F ω < c := by
  by_contra h
  push Not at h
  have hge : c ≤ ∑ ω : GraphConfig n, edgeWeight p ω * F ω := by
    calc c = ∑ ω : GraphConfig n, edgeWeight p ω * c := by
          rw [← Finset.sum_mul, sum_edgeWeight_eq_one, one_mul]
      _ ≤ ∑ ω : GraphConfig n, edgeWeight p ω * F ω :=
          Finset.sum_le_sum (fun ω _ =>
            mul_le_mul_of_nonneg_left (h ω) (edgeWeight_nonneg hp0 hp1 ω))
  linarith

/-- The `SimpleGraph (Fin n)` determined by an edge configuration `ω`. -/
def configGraph {n : ℕ} (ω : GraphConfig n) : SimpleGraph (Fin n) where
  Adj u v :=
    if h : u < v then ω ⟨(u, v), h⟩ = true
    else if h' : v < u then ω ⟨(v, u), h'⟩ = true
    else False
  symm := ⟨by
    intro u v huv
    by_cases h : u < v
    · have h' : ¬ v < u := not_lt.mpr h.le
      simp only [h, h', dite_true, dite_false] at huv ⊢
      exact huv
    · by_cases h' : v < u
      · simp only [h, h', dite_true, dite_false] at huv ⊢
        exact huv
      · simp [h, h'] at huv⟩
  loopless := ⟨fun v hv => by simp at hv⟩

instance {n : ℕ} (ω : GraphConfig n) : DecidableRel (configGraph ω).Adj :=
  fun u v => by
    unfold configGraph
    dsimp only
    infer_instance

/-- Canonical unordered edge in `Pair n` for two distinct vertices `u ≠ v`. -/
def mkPair {n : ℕ} (u v : Fin n) (h : u ≠ v) : Pair n :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

lemma configGraph_adj_iff {n : ℕ} (ω : GraphConfig n) {u v : Fin n} (h : u ≠ v) :
    (configGraph ω).Adj u v ↔ ω (mkPair u v h) = true := by
  unfold configGraph mkPair
  dsimp only
  by_cases hlt : u < v
  · simp [hlt]
  · have hlt' : v < u := lt_of_le_of_ne (le_of_not_gt hlt) h.symm
    simp [hlt, hlt']

lemma mkPair_eq_iff {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n} (h₁ : u₁ ≠ v₁)
    (h₂ : u₂ ≠ v₂) :
    mkPair u₁ v₁ h₁ = mkPair u₂ v₂ h₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  unfold mkPair
  split_ifs with hlt₁ hlt₂ hlt₂ <;> simp only [Subtype.mk.injEq, Prod.mk.injEq]
  · constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨rfl, rfl⟩)
      · exact h
      · exact (lt_asymm hlt₁ hlt₂).elim
  · have hlt₂' : v₂ < u₂ := lt_of_le_of_ne (le_of_not_gt hlt₂) h₂.symm
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨rfl, rfl⟩ | h)
      · exact (lt_asymm hlt₁ hlt₂').elim
      · exact h
  · have hlt₁' : v₁ < u₁ := lt_of_le_of_ne (le_of_not_gt hlt₁) h₁.symm
    constructor
    · intro h; exact Or.inr ⟨h.2, h.1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (lt_asymm hlt₁' hlt₂).elim
      · exact ⟨rfl, rfl⟩
  · have hlt₁' : v₁ < u₁ := lt_of_le_of_ne (le_of_not_gt hlt₁) h₁.symm
    have hlt₂' : v₂ < u₂ := lt_of_le_of_ne (le_of_not_gt hlt₂) h₂.symm
    constructor
    · intro h; exact Or.inl ⟨h.2, h.1⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact (lt_asymm hlt₁' hlt₂').elim

/-- Pairs inside a vertex subset `A`. -/
def pairsIn {n : ℕ} (A : Finset (Fin n)) : Finset (Pair n) :=
  Finset.univ.filter (fun e => e.1.1 ∈ A ∧ e.1.2 ∈ A)

lemma two_mul_card_pairsIn {n : ℕ} (A : Finset (Fin n)) :
    2 * (pairsIn A).card = A.card * (A.card - 1) := by
  have hdisj : Disjoint
      ((pairsIn A).image (fun e => e.1))
      ((pairsIn A).image (fun e => (e.1.2, e.1.1))) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨e₂, _, he₂⟩ := Finset.mem_image.mp hx₂
    have h1 : e₁.1.1 < e₁.1.2 := e₁.2
    have h2 : e₂.1.1 < e₂.1.2 := e₂.2
    have h3 : e₂.1.2 = e₁.1.1 := congr_arg Prod.fst he₂
    have h4 : e₂.1.1 = e₁.1.2 := congr_arg Prod.snd he₂
    omega
  have hunion :
      (pairsIn A).image (fun e => e.1) ∪ (pairsIn A).image (fun e => (e.1.2, e.1.1)) =
      A.offDiag := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_offDiag, pairsIn,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨⟨⟨a, b⟩, hab⟩, ⟨h1, h2⟩, he⟩ |
        ⟨⟨⟨a, b⟩, hab⟩, ⟨h1, h2⟩, he⟩)
      · simp only [Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        exact ⟨h1, h2, ne_of_lt hab⟩
      · simp only [Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        exact ⟨h2, h1, ne_of_gt hab⟩
    · rintro ⟨hu, hv, huv⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact Or.inl ⟨⟨(u, v), hlt⟩, ⟨hu, hv⟩, rfl⟩
      · exact Or.inr ⟨⟨(v, u), hgt⟩, ⟨hv, hu⟩, rfl⟩
  have hinj1 : Function.Injective (fun e : Pair n => e.1) := Subtype.val_injective
  have hinj2 : Function.Injective (fun e : Pair n => (e.1.2, e.1.1)) := by
    intro e₁ e₂ h
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.2 h.1)
  have hcard : A.offDiag.card = 2 * (pairsIn A).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
    omega
  rw [← hcard, Finset.offDiag_card]
  have hmul : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  exact hmul.symm

lemma card_pairsIn {n : ℕ} (A : Finset (Fin n)) :
    (pairsIn A).card = A.card * (A.card - 1) / 2 := by
  have h := two_mul_card_pairsIn A
  omega

/-- Elementary factorial tail bound: for `D ≥ 1`, taking `Δ = 2 * D + 8 * D ^ (2 * D)` gives
`D ^ Δ / Δ! < 1 / 8`. -/
lemma exists_delta_pow_div_factorial_le (D : ℕ) (hD : 1 ≤ D) :
    let Δ := 2 * D + 8 * D ^ (2 * D)
    (D : ℝ) ^ Δ / (Δ.factorial : ℝ) < 1 / 8 := by
  intro Δ
  have hstep : ∀ m : ℕ,
      (D : ℝ) ^ (2 * D + m) / ((2 * D + m).factorial : ℝ) ≤
        (D : ℝ) ^ (2 * D) / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, pow_zero, div_one]
      have hfac : (1 : ℝ) ≤ ((2 * D).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (2 * D)
      exact div_le_self (by positivity) hfac
    | succ m ih =>
      have h1 : 2 * D + (m + 1) = (2 * D + m) + 1 := by omega
      rw [h1, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hpos_den : (0 : ℝ) < ((2 * D + m + 1 : ℕ) : ℝ) := by positivity
      have hfrac : (D : ℝ) / ((2 * D + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos_den (by positivity)]
        have hle : (2 * D : ℝ) ≤ ((2 * D + m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * D ≤ 2 * D + m + 1)
        linarith
      calc (D : ℝ) ^ (2 * D + m) * (D : ℝ) /
              (((2 * D + m + 1 : ℕ) : ℝ) * ((2 * D + m).factorial : ℝ))
          = ((D : ℝ) / ((2 * D + m + 1 : ℕ) : ℝ)) *
              ((D : ℝ) ^ (2 * D + m) / ((2 * D + m).factorial : ℝ)) := by ring
        _ ≤ (1 / 2) * ((D : ℝ) ^ (2 * D) / (2 : ℝ) ^ m) :=
            mul_le_mul hfrac ih (by positivity) (by positivity)
        _ = (D : ℝ) ^ (2 * D) / (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hlt : (8 * D ^ (2 * D) : ℝ) < (2 : ℝ) ^ (8 * D ^ (2 * D)) := by
    exact_mod_cast Nat.lt_two_pow_self
  have hDpos : (0 : ℝ) < (D : ℝ) ^ (2 * D) := by positivity
  calc (D : ℝ) ^ Δ / (Δ.factorial : ℝ)
      ≤ (D : ℝ) ^ (2 * D) / (2 : ℝ) ^ (8 * D ^ (2 * D)) := hstep (8 * D ^ (2 * D))
    _ < (D : ℝ) ^ (2 * D) / (8 * (D : ℝ) ^ (2 * D)) := by
        apply div_lt_div_of_pos_left hDpos (by positivity)
        simpa [Nat.cast_pow] using hlt
    _ = 1 / 8 := by
        have hne : (D : ℝ) ^ (2 * D) ≠ 0 := ne_of_gt hDpos
        field_simp

/-- Cycle embeddings of length `k` present in `configGraph ω`. -/
def cycList {n : ℕ} (k : ℕ) (ω : GraphConfig n) : Finset (Fin k → Fin n) :=
  if _hk : 3 ≤ k then
    Finset.univ.filter (fun f : Fin k → Fin n =>
      Function.Injective f ∧
      ∀ i : Fin k,
        (configGraph ω).Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
  else ∅

/-- Expectation bound for the number of independent sets of size `q`. -/
private lemma expectation_ind_lt {K D q n : ℕ} (hK : 2 ≤ K) (hq : 6 * K + 3 ≤ q)
    (hD : D = 12 * K ^ 2) (hn : n = 2 * K * q) :
    let p : ℝ := (D : ℝ) / (n : ℝ)
    let indSets : Finset (Finset (Fin n)) := Finset.powersetCard q Finset.univ
    ∑ ω : GraphConfig n,
      edgeWeight p ω * ((indSets.filter (fun A => ∀ e ∈ pairsIn A, ω e = false)).card : ℝ) <
      1 / 4 := by
  intro p indSets
  have hn_pos : 0 < n := by rw [hn]; nlinarith
  have hn_ge_D : D ≤ n := by rw [hD, hn]; nlinarith
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hn_pos)]
    exact_mod_cast hn_ge_D
  have hsum :
      ∑ ω : GraphConfig n,
        edgeWeight p ω *
          ((indSets.filter (fun A => ∀ e ∈ pairsIn A, ω e = false)).card : ℝ) =
      ∑ A ∈ indSets, (1 - p) ^ (pairsIn A).card := by
    calc ∑ ω : GraphConfig n,
            edgeWeight p ω *
              ((indSets.filter (fun A => ∀ e ∈ pairsIn A, ω e = false)).card : ℝ)
        = ∑ ω : GraphConfig n, ∑ A ∈ indSets,
            (if ∀ e ∈ pairsIn A, ω e = false then edgeWeight p ω else 0) := by
          apply Finset.sum_congr rfl
          intro ω _
          simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro A _
          split_ifs <;> simp
      _ = ∑ A ∈ indSets, ∑ ω : GraphConfig n,
            (if ∀ e ∈ pairsIn A, ω e = false then edgeWeight p ω else 0) := Finset.sum_comm
      _ = ∑ A ∈ indSets, (1 - p) ^ (pairsIn A).card := by
          apply Finset.sum_congr rfl
          intro A _
          simpa using sum_edgeWeight_filter_eq p (pairsIn A) false
  rw [hsum]
  have hcard_eq : ∀ A ∈ indSets, (pairsIn A).card = q * (q - 1) / 2 := by
    intro A hA
    rw [card_pairsIn, (Finset.mem_powersetCard.mp hA).2]
  rw [Finset.sum_congr rfl (fun A hA => by rw [hcard_eq A hA]), Finset.sum_const, nsmul_eq_mul]
  have hchoose : (indSets.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have : indSets.card = n.choose q := by simp [indSets]
    rw [this]
    exact_mod_cast Nat.choose_le_two_pow n q
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow_le : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2_le_e n
      _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have h1mp_le :
      (1 - p) ^ (q * (q - 1) / 2) ≤ Real.exp (-p * ((q * (q - 1) / 2 : ℕ) : ℝ)) := by
    have hbase : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p)
      linarith
    calc (1 - p) ^ (q * (q - 1) / 2)
        ≤ (Real.exp (-p)) ^ (q * (q - 1) / 2) :=
          pow_le_pow_left₀ (by linarith) hbase _
      _ = Real.exp (-p * ((q * (q - 1) / 2 : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hdiv2 : ((q * (q - 1) / 2 : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
    have heven : 2 ∣ q * (q - 1) := (Nat.even_mul_pred_self q).two_dvd
    have hq1' : 1 ≤ q := by omega
    have hcast : ((q * (q - 1) / 2 : ℕ) : ℝ) * 2 = ((q * (q - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel heven
    have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hq1'
    rw [Nat.cast_mul, hsub] at hcast
    linarith
  have hexp_le : (n : ℝ) + -p * ((q * (q - 1) / 2 : ℕ) : ℝ) ≤ -3 := by
    rw [hdiv2]
    have hn_cast : (n : ℝ) = 2 * (K : ℝ) * (q : ℝ) := by rw [hn]; push_cast; ring
    have hD_cast : (D : ℝ) = 12 * (K : ℝ) ^ 2 := by rw [hD]; push_cast; ring
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hqpos : (0 : ℝ) < (q : ℝ) := by
      have : 0 < q := by omega
      positivity
    have hp_eq : p * ((q : ℝ) * ((q : ℝ) - 1) / 2) = 3 * (K : ℝ) * ((q : ℝ) - 1) := by
      dsimp only [p]
      rw [hn_cast, hD_cast]
      field_simp
      ring
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hq9 : (9 : ℝ) ≤ (q : ℝ) := by
      have : 9 ≤ q := by omega
      exact_mod_cast this
    nlinarith
  have hexp3 : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
    rw [Real.exp_neg]
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2_le_e 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h8
  calc (indSets.card : ℝ) * (1 - p) ^ (q * (q - 1) / 2)
      ≤ Real.exp (n : ℝ) * Real.exp (-p * ((q * (q - 1) / 2 : ℕ) : ℝ)) :=
        mul_le_mul (hchoose.trans hpow_le) h1mp_le (by positivity) (by positivity)
    _ = Real.exp ((n : ℝ) + -p * ((q * (q - 1) / 2 : ℕ) : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-3 : ℝ) := Real.exp_le_exp.mpr hexp_le
    _ ≤ 1 / 8 := hexp3
    _ < 1 / 4 := by norm_num

/-- Expectation bound for the number of short cycles of length `3 ≤ k ≤ T`. -/
private lemma expectation_cyc_le {D T n : ℕ} (hD1 : 1 ≤ D) (_hT : 2 ≤ T) (hn_pos : 0 < n)
    (hn_ge : 8 * T * D ^ T ≤ n) :
    let p : ℝ := (D : ℝ) / (n : ℝ)
    (2 / (n : ℝ)) *
      (∑ ω : GraphConfig n,
        edgeWeight p ω *
          ((∑ k ∈ Finset.Icc 3 T, (cycList k ω).card : ℕ) : ℝ)) ≤ 1 / 4 := by
  intro p
  have hp0 : 0 ≤ p := by positivity
  have hterm : ∀ k ∈ Finset.Icc 3 T,
      ∑ ω : GraphConfig n, edgeWeight p ω * ((cycList k ω).card : ℝ) ≤ (D : ℝ) ^ k := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    let injMaps : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
    let next (i : Fin k) : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
    have hnext_ne : ∀ i : Fin k, next i ≠ i := by
      intro i hi
      have h1 : (i.1 + 1) % k = i.1 := congr_arg Fin.val hi
      by_cases hlt : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have : i.1 + 1 = k := by omega
        rw [this, Nat.mod_self] at h1; omega
    have hsum_k : ∑ ω : GraphConfig n, edgeWeight p ω * ((cycList k ω).card : ℝ) =
        ∑ _f ∈ injMaps, p ^ k := by
      calc ∑ ω : GraphConfig n, edgeWeight p ω * ((cycList k ω).card : ℝ)
          = ∑ ω : GraphConfig n, ∑ f ∈ injMaps,
              (if ∀ i : Fin k, (configGraph ω).Adj (f i) (f (next i))
               then edgeWeight p ω else 0) := by
            apply Finset.sum_congr rfl
            intro ω _
            simp only [cycList, hk3, dite_true, Finset.card_filter, Nat.cast_sum,
              Finset.mul_sum, injMaps]
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro f _
            by_cases hf : Function.Injective f
            · simp only [hf, true_and, if_true]
              change edgeWeight p ω *
                  ((if ∀ i : Fin k, (configGraph ω).Adj (f i) (f (next i)) then 1 else 0 : ℕ) :
                    ℝ) = _
              split_ifs <;> simp
            · simp [hf]
        _ = ∑ f ∈ injMaps, ∑ ω : GraphConfig n,
              (if ∀ i : Fin k, (configGraph ω).Adj (f i) (f (next i))
               then edgeWeight p ω else 0) := Finset.sum_comm
        _ = ∑ _f ∈ injMaps, p ^ k := by
            apply Finset.sum_congr rfl
            intro f hf
            have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
            let edgeOf (i : Fin k) : Pair n :=
              mkPair (f i) (f (next i)) (fun h => hnext_ne i (hfinj h).symm)
            let E : Finset (Pair n) := Finset.univ.image edgeOf
            have hedge_inj : Function.Injective edgeOf := by
              intro i j hij
              rw [mkPair_eq_iff] at hij
              rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact hfinj h1
              · have hi : i = next j := hfinj h1
                have hj : next i = j := hfinj h2
                have h1' : i.1 = (j.1 + 1) % k := congr_arg Fin.val hi
                have h2' : (i.1 + 1) % k = j.1 := congr_arg Fin.val hj
                have hi_lt := i.2
                have hj_lt := j.2
                by_cases hi1 : i.1 + 1 < k <;> by_cases hj1 : j.1 + 1 < k
                · rw [Nat.mod_eq_of_lt hj1] at h1'
                  rw [Nat.mod_eq_of_lt hi1] at h2'
                  omega
                · have hj_eq : j.1 + 1 = k := by omega
                  rw [hj_eq, Nat.mod_self] at h1'
                  rw [Nat.mod_eq_of_lt hi1] at h2'
                  omega
                · have hi_eq : i.1 + 1 = k := by omega
                  rw [Nat.mod_eq_of_lt hj1] at h1'
                  rw [hi_eq, Nat.mod_self] at h2'
                  omega
                · have hi_eq : i.1 + 1 = k := by omega
                  have hj_eq : j.1 + 1 = k := by omega
                  rw [hj_eq, Nat.mod_self] at h1'
                  rw [hi_eq, Nat.mod_self] at h2'
                  omega
            have hEcard : E.card = k := by
              rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
            have hiff : ∀ ω : GraphConfig n,
                (∀ i : Fin k, (configGraph ω).Adj (f i) (f (next i))) ↔
                (∀ e ∈ E, ω e = true) := by
              intro ω
              constructor
              · intro h e he
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
                exact (configGraph_adj_iff ω _).mp (h i)
              · intro h i
                exact (configGraph_adj_iff ω _).mpr
                  (h (edgeOf i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            simp_rw [hiff]
            simpa [hEcard] using sum_edgeWeight_filter_eq p E true
    rw [hsum_k, Finset.sum_const, nsmul_eq_mul]
    have hinj_le : (injMaps.card : ℝ) ≤ (n : ℝ) ^ k := by
      have h1 : injMaps.card ≤ Fintype.card (Fin k → Fin n) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    calc (injMaps.card : ℝ) * p ^ k
        ≤ (n : ℝ) ^ k * p ^ k := mul_le_mul_of_nonneg_right hinj_le (by positivity)
      _ = ((n : ℝ) * p) ^ k := (mul_pow _ _ _).symm
      _ = (D : ℝ) ^ k := by
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          simp [p, mul_div_cancel₀ _ hn_ne]
  have hsum_all :
      ∑ ω : GraphConfig n,
        edgeWeight p ω * ((∑ k ∈ Finset.Icc 3 T, (cycList k ω).card : ℕ) : ℝ) ≤
      (T : ℝ) * (D : ℝ) ^ T := by
    calc ∑ ω : GraphConfig n,
            edgeWeight p ω * ((∑ k ∈ Finset.Icc 3 T, (cycList k ω).card : ℕ) : ℝ)
        = ∑ k ∈ Finset.Icc 3 T,
            ∑ ω : GraphConfig n, edgeWeight p ω * ((cycList k ω).card : ℝ) := by
          simp_rw [Nat.cast_sum, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.Icc 3 T, (D : ℝ) ^ k := Finset.sum_le_sum hterm
      _ ≤ ∑ _k ∈ Finset.Icc 3 T, (D : ℝ) ^ T := by
          apply Finset.sum_le_sum
          intro k hk
          exact pow_le_pow_right₀ (by exact_mod_cast hD1) (Finset.mem_Icc.mp hk).2
      _ = ((Finset.Icc 3 T).card : ℝ) * (D : ℝ) ^ T := by simp
      _ ≤ (T : ℝ) * (D : ℝ) ^ T := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.Icc 3 T).card ≤ T := by simp
          exact_mod_cast this
  have hn_pos' : (0 : ℝ) < (n : ℝ) := by positivity
  calc (2 / (n : ℝ)) *
        (∑ ω : GraphConfig n,
          edgeWeight p ω * ((∑ k ∈ Finset.Icc 3 T, (cycList k ω).card : ℕ) : ℝ))
      ≤ (2 / (n : ℝ)) * ((T : ℝ) * (D : ℝ) ^ T) :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ ≤ 1 / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hn_pos' (by norm_num)]
        have : (8 * T * D ^ T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        linarith

/-- Expectation bound for the number of vertices of degree `≥ Δ`. -/
private lemma expectation_deg_lt {D Δ n : ℕ} (hn_pos : 0 < n) (hn_ge_D : D ≤ n)
    (htail : (D : ℝ) ^ Δ / (Δ.factorial : ℝ) < 1 / 8) :
    let p : ℝ := (D : ℝ) / (n : ℝ)
    (2 / (n : ℝ)) *
      (∑ ω : GraphConfig n,
        edgeWeight p ω *
          ((Finset.univ.filter (fun v : Fin n => Δ ≤ (configGraph ω).degree v)).card : ℝ)) <
      1 / 4 := by
  intro p
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hn_pos)]
    exact_mod_cast hn_ge_D
  have hX_le : ∀ ω : GraphConfig n,
      ((Finset.univ.filter (fun v : Fin n => Δ ≤ (configGraph ω).degree v)).card : ℝ) ≤
      ∑ v : Fin n,
        ((((Finset.univ.erase v).powersetCard Δ).filter
          (fun S => ∀ u ∈ S, (configGraph ω).Adj v u)).card : ℝ) := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro v _
    split_ifs with hv
    · rw [← (configGraph ω).card_neighborFinset_eq_degree] at hv
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hv
      have hSmem : S ∈ ((Finset.univ.erase v).powersetCard Δ).filter
          (fun S => ∀ u ∈ S, (configGraph ω).Adj v u) := by
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, hScard⟩, fun u hu =>
          ((configGraph ω).mem_neighborFinset v u).mp (hSsub hu)⟩
        intro u hu
        rw [Finset.mem_erase]
        refine ⟨fun h => (configGraph ω).loopless.irrefl v ?_, Finset.mem_univ u⟩
        exact h ▸ ((configGraph ω).mem_neighborFinset v u).mp (hSsub hu)
      have hpos : 1 ≤ (((Finset.univ.erase v).powersetCard Δ).filter
          (fun S => ∀ u ∈ S, (configGraph ω).Adj v u)).card :=
        Finset.card_pos.mpr ⟨S, hSmem⟩
      exact_mod_cast hpos
    · simp
  have hE_le :
      ∑ ω : GraphConfig n,
        edgeWeight p ω *
          ((Finset.univ.filter (fun v : Fin n => Δ ≤ (configGraph ω).degree v)).card : ℝ) ≤
      (n : ℝ) * (((n - 1).choose Δ : ℝ) * p ^ Δ) := by
    calc ∑ ω : GraphConfig n,
            edgeWeight p ω *
              ((Finset.univ.filter (fun v : Fin n => Δ ≤ (configGraph ω).degree v)).card : ℝ)
        ≤ ∑ ω : GraphConfig n, edgeWeight p ω *
            (∑ v : Fin n, ((((Finset.univ.erase v).powersetCard Δ).filter
              (fun S => ∀ u ∈ S, (configGraph ω).Adj v u)).card : ℝ)) := by
          apply Finset.sum_le_sum
          intro ω _
          exact mul_le_mul_of_nonneg_left (hX_le ω) (edgeWeight_nonneg hp0 hp1 ω)
      _ = ∑ v : Fin n, ∑ S ∈ (Finset.univ.erase v).powersetCard Δ,
            ∑ ω : GraphConfig n,
              (if ∀ u ∈ S, (configGraph ω).Adj v u then edgeWeight p ω else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          have hinner : ∀ ω : GraphConfig n,
              edgeWeight p ω * ((((Finset.univ.erase v).powersetCard Δ).filter
                (fun S => ∀ u ∈ S, (configGraph ω).Adj v u)).card : ℝ) =
              ∑ S ∈ (Finset.univ.erase v).powersetCard Δ,
                (if ∀ u ∈ S, (configGraph ω).Adj v u then edgeWeight p ω else 0) := by
            intro ω
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro S _
            split_ifs <;> simp
          simp_rw [hinner]
          exact Finset.sum_comm
      _ = ∑ v : Fin n, ∑ _S ∈ (Finset.univ.erase v).powersetCard Δ, p ^ Δ := by
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro S hS
          have hSsub : S ⊆ Finset.univ.erase v := (Finset.mem_powersetCard.mp hS).1
          have hScard : S.card = Δ := (Finset.mem_powersetCard.mp hS).2
          have hv_not_S : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
          let edgeOf : { u : Fin n // u ∈ S } → Pair n :=
            fun u => mkPair v u.1 (fun h => hv_not_S (h ▸ u.2))
          let E : Finset (Pair n) := S.attach.image edgeOf
          have hedge_inj : Function.Injective edgeOf := by
            intro u₁ u₂ h
            rw [mkPair_eq_iff] at h
            rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Subtype.ext h2
            · exact (hv_not_S (h1 ▸ u₂.2)).elim
          have hEcard : E.card = Δ := by
            rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_attach, hScard]
          have hiff : ∀ ω : GraphConfig n,
              (∀ u ∈ S, (configGraph ω).Adj v u) ↔ (∀ e ∈ E, ω e = true) := by
            intro ω
            constructor
            · intro h e he
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
              exact (configGraph_adj_iff ω _).mp (h u.1 u.2)
            · intro h u hu
              exact (configGraph_adj_iff ω _).mpr
                (h (edgeOf ⟨u, hu⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)))
          simp_rw [hiff]
          simpa [hEcard] using sum_edgeWeight_filter_eq p E true
      _ = (n : ℝ) * (((n - 1).choose Δ : ℝ) * p ^ Δ) := by
          simp [Finset.card_erase_of_mem]
  have hchoose_le :
      ((n - 1).choose Δ : ℝ) * p ^ Δ ≤ (D : ℝ) ^ Δ / (Δ.factorial : ℝ) := by
    have h1 : (n - 1).choose Δ * Δ.factorial ≤ n ^ Δ := by
      calc (n - 1).choose Δ * Δ.factorial
          = (n - 1).descFactorial Δ := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ (n - 1) ^ Δ := Nat.descFactorial_le_pow (n - 1) Δ
        _ ≤ n ^ Δ := Nat.pow_le_pow_left (Nat.sub_le n 1) Δ
    have h1' : ((n - 1).choose Δ : ℝ) * (Δ.factorial : ℝ) ≤ (n : ℝ) ^ Δ := by
      exact_mod_cast h1
    have hfac_pos : (0 : ℝ) < (Δ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos Δ
    have h2 : ((n - 1).choose Δ : ℝ) ≤ (n : ℝ) ^ Δ / (Δ.factorial : ℝ) :=
      (le_div_iff₀ hfac_pos).mpr h1'
    calc ((n - 1).choose Δ : ℝ) * p ^ Δ
        ≤ ((n : ℝ) ^ Δ / (Δ.factorial : ℝ)) * p ^ Δ :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((n : ℝ) * p) ^ Δ / (Δ.factorial : ℝ) := by rw [div_mul_eq_mul_div, ← mul_pow]
      _ = (D : ℝ) ^ Δ / (Δ.factorial : ℝ) := by
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          simp [p, mul_div_cancel₀ _ hn_ne]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  calc (2 / (n : ℝ)) *
        (∑ ω : GraphConfig n,
          edgeWeight p ω *
            ((Finset.univ.filter (fun v : Fin n => Δ ≤ (configGraph ω).degree v)).card : ℝ))
      ≤ (2 / (n : ℝ)) * ((n : ℝ) * (((n - 1).choose Δ : ℝ) * p ^ Δ)) :=
        mul_le_mul_of_nonneg_left hE_le (by positivity)
    _ = 2 * (((n - 1).choose Δ : ℝ) * p ^ Δ) := by field_simp
    _ ≤ 2 * ((D : ℝ) ^ Δ / (Δ.factorial : ℝ)) := by linarith
    _ < 2 * (1 / 8) := by linarith
    _ = 1 / 4 := by norm_num

/-- Given parameters `(K, D, Δ, T, q, n)` satisfying the probabilistic bounds, extract a
nonempty graph `H` on `Fin m` with `H.indepNum * K < m`, max degree `< Δ`, and no simple
cycles of length `3 ≤ k ≤ T`. -/
private lemma extract_graph_from_params {K D Δ T q n : ℕ}
    (hK : 2 ≤ K) (hD1 : 1 ≤ D) (hT : 2 ≤ T) (hq1 : 6 * K + 3 ≤ q)
    (hD_def : D = 12 * K ^ 2) (hn_def : n = 2 * K * q)
    (hn_ge_cyc : 8 * T * D ^ T ≤ n)
    (htail : (D : ℝ) ^ Δ / (Δ.factorial : ℝ) < 1 / 8) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      H.indepNum * K < m ∧
      (∀ v : Fin m, H.degree v < Δ) ∧
      (∀ k, 3 ≤ k → k ≤ T → ¬ HasSimpleCycle H k) := by
  have hn_pos : 0 < n := by rw [hn_def]; nlinarith
  have hn_ge_D : D ≤ n := by rw [hD_def, hn_def]; nlinarith
  let p : ℝ := (D : ℝ) / (n : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hn_pos)]
    exact_mod_cast hn_ge_D
  let indSets : Finset (Finset (Fin n)) := Finset.powersetCard q Finset.univ
  let X_ind : GraphConfig n → ℕ := fun ω =>
    (indSets.filter (fun A => ∀ e ∈ pairsIn A, ω e = false)).card
  let X_cyc : GraphConfig n → ℕ := fun ω =>
    ∑ k ∈ Finset.Icc 3 T, (cycList k ω).card
  let X_deg : GraphConfig n → ℕ := fun ω =>
    (Finset.univ.filter (fun v : Fin n => Δ ≤ (configGraph ω).degree v)).card
  have hE_ind : ∑ ω : GraphConfig n, edgeWeight p ω * (X_ind ω : ℝ) < 1 / 4 :=
    expectation_ind_lt hK hq1 hD_def hn_def
  have hE_cyc :
      (2 / (n : ℝ)) * (∑ ω : GraphConfig n, edgeWeight p ω * (X_cyc ω : ℝ)) ≤ 1 / 4 :=
    expectation_cyc_le hD1 hT hn_pos hn_ge_cyc
  have hE_deg :
      (2 / (n : ℝ)) * (∑ ω : GraphConfig n, edgeWeight p ω * (X_deg ω : ℝ)) < 1 / 4 :=
    expectation_deg_lt hn_pos hn_ge_D htail
  let F : GraphConfig n → ℝ := fun ω =>
    (X_ind ω : ℝ) + (2 / (n : ℝ)) * (X_cyc ω : ℝ) + (2 / (n : ℝ)) * (X_deg ω : ℝ)
  have hEF : ∑ ω : GraphConfig n, edgeWeight p ω * F ω < 1 := by
    have hsplit : ∑ ω : GraphConfig n, edgeWeight p ω * F ω =
        (∑ ω : GraphConfig n, edgeWeight p ω * (X_ind ω : ℝ)) +
        (2 / (n : ℝ)) * (∑ ω : GraphConfig n, edgeWeight p ω * (X_cyc ω : ℝ)) +
        (2 / (n : ℝ)) * (∑ ω : GraphConfig n, edgeWeight p ω * (X_deg ω : ℝ)) := by
      simp only [F, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl; intro ω _; ring
      · apply Finset.sum_congr rfl; intro ω _; ring
    rw [hsplit]
    linarith
  obtain ⟨ω, hω⟩ := exists_lt_of_expectation_lt hp0 hp1 F hEF
  have hXind0 : X_ind ω = 0 := by
    have h1 : (X_ind ω : ℝ) < 1 := by
      have : 0 ≤ (2 / (n : ℝ)) * (X_cyc ω : ℝ) := by positivity
      have : 0 ≤ (2 / (n : ℝ)) * (X_deg ω : ℝ) := by positivity
      dsimp only [F] at hω
      linarith
    have h2 : X_ind ω < 1 := by exact_mod_cast h1
    omega
  have hXsum : X_cyc ω + X_deg ω < K * q := by
    have h1 : (2 / (n : ℝ)) * ((X_cyc ω : ℝ) + (X_deg ω : ℝ)) < 1 := by
      have : (0 : ℝ) ≤ (X_ind ω : ℝ) := by positivity
      dsimp only [F] at hω
      linarith
    have hn_pos' : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_lt_one hn_pos'] at h1
    have h2 : 2 * (X_cyc ω + X_deg ω) < n := by exact_mod_cast h1
    rw [hn_def, mul_assoc] at h2
    omega
  let badDeg : Finset (Fin n) :=
    Finset.univ.filter (fun v : Fin n => Δ ≤ (configGraph ω).degree v)
  let badCycK (k : ℕ) : Finset (Fin n) :=
    if hk : 3 ≤ k then (cycList k ω).image (fun f => f ⟨0, by omega⟩) else ∅
  let badCyc : Finset (Fin n) := (Finset.Icc 3 T).biUnion badCycK
  have hbad_card : (badDeg ∪ badCyc).card ≤ X_deg ω + X_cyc ω := by
    have h1 : (badDeg ∪ badCyc).card ≤ badDeg.card + badCyc.card := Finset.card_union_le _ _
    have h2 : badCyc.card ≤ X_cyc ω := by
      calc badCyc.card ≤ ∑ k ∈ Finset.Icc 3 T, (badCycK k).card := Finset.card_biUnion_le
        _ ≤ ∑ k ∈ Finset.Icc 3 T, (cycList k ω).card := by
            apply Finset.sum_le_sum
            intro k hk
            have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
            simp only [badCycK, hk3, dite_true]
            exact Finset.card_image_le
    exact h1.trans (Nat.add_le_add_left h2 _)
  let U : Finset (Fin n) := Finset.univ \ (badDeg ∪ badCyc)
  have hU_card : K * q < U.card := by
    have h1 : U.card = n - (badDeg ∪ badCyc).card := by
      simp [U, Finset.card_sdiff, Finset.inter_univ]
    have hn2 : n = 2 * (K * q) := by rw [hn_def, mul_assoc]
    omega
  let m : ℕ := U.card
  have hm1 : 1 ≤ m := by
    have : 1 ≤ K * q := by nlinarith
    omega
  let e : Fin m ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let g : Fin m → Fin n := fun i => (e i).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp e.injective
  let H : SimpleGraph (Fin m) := (configGraph ω).comap g
  have hdec : DecidableRel H.Adj :=
    fun u v => show Decidable ((configGraph ω).Adj (g u) (g v)) from inferInstance
  let _ : DecidableRel H.Adj := hdec
  refine ⟨m, hm1, H, hdec, ?_, ?_, ?_⟩
  · have hind_lt : H.indepNum < q := by
      by_contra hge
      push Not at hge
      obtain ⟨I, hImax⟩ := H.maximumIndepSet_exists
      have hIcard : I.card = H.indepNum := H.maximumIndepSet_card_eq_indepNum I hImax
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (hIcard ▸ hge)
      let A : Finset (Fin n) := J.image g
      have hA_mem : A ∈ indSets.filter (fun A => ∀ e ∈ pairsIn A, ω e = false) := by
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ hg_inj, hJcard]
        · intro pe hpe
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hpe).2
          obtain ⟨i, hiJ, hi⟩ := Finset.mem_image.mp h1
          obtain ⟨j, hjJ, hj⟩ := Finset.mem_image.mp h2
          have hij : i ≠ j := by
            intro heq
            have : pe.1.1 = pe.1.2 := by rw [← hi, ← hj, heq]
            exact (ne_of_lt pe.2) this
          have hnotadj : ¬ H.Adj i j := hImax.1 (hJsub hiJ) (hJsub hjJ) hij
          have hnotadj' : ¬ (configGraph ω).Adj pe.1.1 pe.1.2 := by
            simpa [H, hi, hj] using hnotadj
          rw [configGraph_adj_iff ω (ne_of_lt pe.2)] at hnotadj'
          have hmk : mkPair pe.1.1 pe.1.2 (ne_of_lt pe.2) = pe := by
            unfold mkPair
            simp [pe.2]
          rw [hmk] at hnotadj'
          cases hval : ω pe
          · rfl
          · exact (hnotadj' hval).elim
      have hpos : 0 < X_ind ω := Finset.card_pos.mpr ⟨A, hA_mem⟩
      omega
    have hmul : H.indepNum * K ≤ q * K := Nat.mul_le_mul_right K hind_lt.le
    have : q * K = K * q := mul_comm q K
    omega
  · intro v
    have hvU : g v ∈ U := (e v).2
    have hv_not_deg : g v ∉ badDeg := by
      intro h
      exact (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left _ h)
    have hdeg_lt : (configGraph ω).degree (g v) < Δ := by
      simp only [badDeg, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv_not_deg
      exact hv_not_deg
    have hle : H.degree v ≤ (configGraph ω).degree (g v) := by
      rw [← H.card_neighborFinset_eq_degree, ← (configGraph ω).card_neighborFinset_eq_degree]
      calc (H.neighborFinset v).card
          = ((H.neighborFinset v).image g).card :=
            (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ ((configGraph ω).neighborFinset (g v)).card := by
            apply Finset.card_le_card
            intro x hx
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
            exact ((configGraph ω).mem_neighborFinset (g v) (g u)).mpr
              ((H.mem_neighborFinset v u).mp hu)
    exact lt_of_le_of_lt hle hdeg_lt
  · intro k hk3 hkT ⟨_, f, hfinj, hfadj⟩
    have hgf_mem : g ∘ f ∈ cycList k ω := by
      simp only [cycList, hk3, dite_true, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hg_inj.comp hfinj, fun i => hfadj i⟩
    have hbad : g (f ⟨0, by omega⟩) ∈ badCyc := by
      rw [Finset.mem_biUnion]
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk3, hkT⟩, ?_⟩
      simp only [badCycK, hk3, dite_true]
      exact Finset.mem_image_of_mem (fun fn : Fin k → Fin n => fn ⟨0, by omega⟩) hgf_mem
    have hvU : g (f ⟨0, by omega⟩) ∈ U := (e (f ⟨0, by omega⟩)).2
    exact (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_right _ hbad)

/-- Main probabilistic existence theorem: for every `K ≥ 2`, there exists `Δ ≥ 1` such that
for every `T ≥ 2`, there is a nonempty graph `H` on `Fin m` with `H.indepNum * K < m`,
every vertex of degree `< Δ`, and no simple cycle of length `3 ≤ k ≤ T`. -/
theorem exists_high_girth_bounded_deg_graph (K : ℕ) (hK : 2 ≤ K) :
    ∃ Δ ≥ 1, ∀ T : ℕ, 2 ≤ T →
      ∃ (m : ℕ) (_ : 1 ≤ m) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
        H.indepNum * K < m ∧
        (∀ v : Fin m, H.degree v < Δ) ∧
        (∀ k, 3 ≤ k → k ≤ T → ¬ HasSimpleCycle H k) := by
  let D : ℕ := 12 * K ^ 2
  have hD1 : 1 ≤ D := by dsimp [D]; nlinarith
  let Δ : ℕ := 2 * D + 8 * D ^ (2 * D)
  have hΔ1 : 1 ≤ Δ := by dsimp [Δ]; omega
  refine ⟨Δ, hΔ1, ?_⟩
  intro T hT
  let q : ℕ := max (6 * K + 3) (4 * T * D ^ T)
  have hq1 : 6 * K + 3 ≤ q := le_max_left _ _
  have hq2 : 4 * T * D ^ T ≤ q := le_max_right _ _
  let n : ℕ := 2 * K * q
  have hn_ge_cyc : 8 * T * D ^ T ≤ n := by
    have h0 : 8 * T * D ^ T ≤ 4 * (4 * T * D ^ T) := by
      have : 4 * (4 * T * D ^ T) = 16 * (T * D ^ T) := by ring
      have : 8 * T * D ^ T = 8 * (T * D ^ T) := by ring
      omega
    have h1 : 4 * (4 * T * D ^ T) ≤ 2 * K * q := by nlinarith
    exact h0.trans h1
  exact extract_graph_from_params hK hD1 hT hq1 rfl rfl hn_ge_cyc
    (exists_delta_pow_div_factorial_le D hD1)

end FormalConjecturesProofs.HallRatio
