module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2610_21036.CompleteBipartite
public import Papers.arxiv_2610_21036.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.EdgeColoring.Factorization
import PaperLib.Combinatorics.EdgeColoring.Vizing
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Papers.arxiv_2610_21036.CompleteGraphEqual
import Papers.arxiv_2610_21036.CompleteGraphEvenLeaves
import Papers.arxiv_2610_21036.CompleteGraphOddLeaves
import Papers.arxiv_2610_21036.CompleteGraphStructure
import Papers.arxiv_2610_21036.CompleteGraphTwoStars
import Papers.arxiv_2610_21036.LinearBound

/-!
# Main Theorems and Concluding Results for `arXiv:2610.21036`

Assembles the headline theorems and concluding verifications from Sections 1, 3, and 4 of Jiangxu
Kong, "Linear bounds for rich-neighbor edge-colorings" (`arXiv:2610.21036`), on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

1. **Basic comparison and extremal range (`\eqref{a-basic-comparison}`,
   `\eqref{a-extremal-range}`)**: `basic_comparison_simple`,
   `extremalRichNeighborIndex_le_three_mul_add_three`, and `extremalRichNeighborIndex_range`.
2. **Complete graphs (`\label{a-main-complete}`)**:
   `richNeighborChromaticIndex_completeGraph` and `richNeighborChromaticIndex_completeGraph_fintype`
   proving `rn(K_n) = 2 * n - 2` for `n ∈ {4, 6}` and `rn(K_n) = 2 * n - 3` for all other `n ≥ 3`.
3. **Optimal rich-edge structure (`\label{a-main-structure}`)**:
   `optimal_richEdgeSubgraph_completeGraph_structure` and `minOptimalRichComponents_completeGraph`
   proving that for `n ≥ 7`, the rich-edge graph of every optimal rich-neighbor edge-coloring of
   `K_n` is a star forest with at most one isolated vertex and at least two edges in each
   nontrivial component, and determining `s(n)` (`1`, `2`, `3` according to parity and `n mod 4`).
4. **Concluding remarks (`\label{a-factor-two}`)**: verification of
   `SimpleGraph.RichNeighborTwoChromaticConjecture` on all finite complete bipartite graphs and
   complete graphs, exact equalities `rn = 2χ'` on `K_{2,2}`, `K_4`, and `K_6`, asymptotic ratio
   `rn(K_{Δ,Δ}) / χ'(K_{Δ,Δ}) = 2 - 1 / Δ`, and binary refinement from bipartite monochromatic
   conflict graphs.
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open scoped Graph
open SimpleGraph (completeGraph)

/-! ### 1. Basic Comparison and Extremal Range
(`\eqref{a-basic-comparison}`, `\eqref{a-extremal-range}`) -/

section ComparisonAndExtremal

/-- Two-sided comparison `χ'(G) ≤ rn(G) ≤ χ'_s(G)` for every simple graph `G`. -/
theorem basic_comparison_simple {V : Type*} (G : SimpleGraph V) :
    G.lineGraph.chromaticNumber ≤ G.richNeighborChromaticIndex ∧
      G.richNeighborChromaticIndex ≤ G.strongChromaticIndex :=
  ⟨G.chromaticNumber_lineGraph_le_richNeighborChromaticIndex,
    G.richNeighborChromaticIndex_le_strongChromaticIndex⟩

/-- Linear upper bound `R(Δ) ≤ 3 * Δ + 3` from Vizing's theorem and the general `3χ'` bound. -/
theorem extremalRichNeighborIndex_le_three_mul_add_three (Δ : ℕ) :
    extremalRichNeighborIndex Δ ≤ 3 * Δ + 3 := by
  rw [extremalRichNeighborIndex_le_iff]
  intro n G _ hΔ
  have h1 := richNeighborChromaticIndex_simple_le_three_mul_maxDegree_add_one G
  have hmax : (G.maxDegree + 1 : ℕ∞) ≤ (Δ + 1 : ℕ∞) := by
    norm_cast
    omega
  refine h1.trans ((mul_le_mul_right hmax 3).trans_eq ?_)
  norm_cast

/-- Two-sided linear bounds `2 * Δ - 1 ≤ R(Δ) ≤ 3 * Δ + 3` for all `Δ : ℕ` (including `Δ ≥ 3`
as in `\eqref{a-extremal-range}`). -/
theorem extremalRichNeighborIndex_range (Δ : ℕ) :
    2 * Δ - 1 ≤ extremalRichNeighborIndex Δ ∧ extremalRichNeighborIndex Δ ≤ 3 * Δ + 3 :=
  ⟨two_mul_sub_one_le_extremalRichNeighborIndex Δ,
    extremalRichNeighborIndex_le_three_mul_add_three Δ⟩

end ComparisonAndExtremal

/-! ### 2. Exact Rich-Neighbor Chromatic Index of Complete Graphs (`\label{a-main-complete}`) -/

section MainComplete

private lemma richNeighborChromaticIndex_completeGraph_mod_four_eq_two {n : ℕ} (hn : 10 ≤ n)
    (hmod : n % 4 = 2) :
    (completeGraph (Fin n)).richNeighborChromaticIndex = ((2 * n - 3 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (two_mul_sub_three_le_richNeighborChromaticIndex_completeGraph (by omega))
  have hm12 : n % 12 = 2 ∨ n % 12 = 6 ∨ n % 12 = 10 := by omega
  rcases hm12 with h2 | h6 | h10
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨(n - 2) / 3, by omega⟩
    have hle := richNeighborChromaticIndex_completeGraph_oddLeaves (k := k) (by omega)
      ⟨k / 2, by omega⟩
    exact hle.trans_eq (congrArg Nat.cast (by omega))
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have hle := richNeighborChromaticIndex_completeGraph_evenLeaves (k := k) (by omega) (by omega)
    exact hle.trans_eq (congrArg Nat.cast (by omega))
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 4 := ⟨(n - 4) / 3, by omega⟩
    have hle := richNeighborChromaticIndex_completeGraph_equalLeaves (k := k) (by omega)
      ⟨k / 2, by omega⟩
    exact hle.trans_eq (congrArg Nat.cast (by omega))

/-- Exact rich-neighbor chromatic index of `K_n` for `n ≥ 3`:
`rn(K_n) = 2 * n - 2` if `n ∈ {4, 6}`, and `rn(K_n) = 2 * n - 3` otherwise. -/
theorem richNeighborChromaticIndex_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    (completeGraph (Fin n)).richNeighborChromaticIndex =
      if n = 4 ∨ n = 6 then ((2 * n - 2 : ℕ) : ℕ∞) else ((2 * n - 3 : ℕ) : ℕ∞) := by
  by_cases h4 : n = 4
  · subst h4
    simp [richNeighborChromaticIndex_completeGraph_four]
  · by_cases h6 : n = 6
    · subst h6
      simp [richNeighborChromaticIndex_completeGraph_six]
    · have hnot : ¬ (n = 4 ∨ n = 6) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      rcases Nat.even_or_odd n with heven | hodd
      · have hmod : n % 4 = 0 ∨ n % 4 = 2 := by obtain ⟨m, rfl⟩ := heven; omega
        rcases hmod with h0 | h2
        · exact richNeighborChromaticIndex_completeGraph_of_four_dvd (by omega) h0
        · exact richNeighborChromaticIndex_completeGraph_mod_four_eq_two (by omega) h2
      · exact richNeighborChromaticIndex_completeGraph_of_odd hn hodd

/-- Arbitrary finite-vertex formulation of the exact complete-graph theorem. -/
theorem richNeighborChromaticIndex_completeGraph_fintype {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) :
    (completeGraph V).richNeighborChromaticIndex =
      if Fintype.card V = 4 ∨ Fintype.card V = 6 then ((2 * Fintype.card V - 2 : ℕ) : ℕ∞)
      else ((2 * Fintype.card V - 3 : ℕ) : ℕ∞) := by
  let iso : completeGraph V ≃g completeGraph (Fin (Fintype.card V)) :=
    SimpleGraph.Iso.completeGraph (Fintype.equivFin V)
  rw [SimpleGraph.richNeighborChromaticIndex_congr iso]
  exact richNeighborChromaticIndex_completeGraph hV

end MainComplete

/-! ### 3. Structure and Component Count of Optimal Rich-Edge Subgraphs
(`\label{a-main-structure}`) -/

section MainStructure

private lemma two_le_card_edgeSet_of_star_component {V : Type*} [Finite V] {R : SimpleGraph V}
    {K : R.ConnectedComponent}
    (hstar : ∃ c ∈ K.supp, ∀ x ∈ K.supp, ∀ y ∈ K.supp, R.Adj x y → x = c ∨ y = c)
    (hcard3 : 3 ≤ Nat.card K.supp) :
    2 ≤ Nat.card (R.induce K.supp).edgeSet := by
  classical
  have : Fintype K.supp := Fintype.ofFinite _
  have : Fintype (R.induce K.supp).edgeSet := Fintype.ofFinite _
  obtain ⟨c, hcK, hcenter⟩ := hstar
  have hne_sdiff : 2 ≤ (K.supp.toFinset.erase c).card := by
    have h1 := Finset.card_erase_of_mem (Set.mem_toFinset.mpr hcK)
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at h1
    omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hne_sdiff)
  obtain ⟨hx₁c, hx₁K⟩ := Finset.mem_erase.mp hx₁
  obtain ⟨hx₂c, hx₂K⟩ := Finset.mem_erase.mp hx₂
  rw [Set.mem_toFinset] at hx₁K hx₂K
  have hadj₁ : R.Adj c x₁ := adj_center_of_star_component hcK hcenter hx₁K hx₁c
  have hadj₂ : R.Adj c x₂ := adj_center_of_star_component hcK hcenter hx₂K hx₂c
  let vc : ↥K.supp := ⟨c, hcK⟩
  let vx₁ : ↥K.supp := ⟨x₁, hx₁K⟩
  let vx₂ : ↥K.supp := ⟨x₂, hx₂K⟩
  let e₁ : (R.induce K.supp).edgeSet := ⟨s(vc, vx₁), hadj₁⟩
  let e₂ : (R.induce K.supp).edgeSet := ⟨s(vc, vx₂), hadj₂⟩
  have he12 : e₁ ≠ e₂ := fun heq ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨_, h2⟩
    · exact hx12 (congrArg Subtype.val h)
    · exact hx₁c (congrArg Subtype.val h2)
  have hsub : ({e₁, e₂} : Finset (R.induce K.supp).edgeSet) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair he12, Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
  exact hle

/-- Optimal rich-edge subgraph structure on `K_n` for `n ≥ 7`: for every optimal rich-neighbor
edge-coloring `φ` of `K_n`, `R = (completeGraph (Fin n)).richEdgeSubgraph φ` is acyclic, every
nontrivial component is a star with at least `3` vertices and at least `2` edges, and `R` has at
most one isolated vertex. -/
theorem optimal_richEdgeSubgraph_completeGraph_structure {n : ℕ} {C : Type*} [Finite C]
    (hn : 7 ≤ n)
    (hcard : Nat.card C = (completeGraph (Fin n)).richNeighborChromaticIndex.toNat)
    {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ) :
    let R := (completeGraph (Fin n)).richEdgeSubgraph φ
    R.IsAcyclic ∧
      (∀ K : R.ConnectedComponent, K.IsNontrivial →
        (∃ c ∈ K.supp, ∀ x ∈ K.supp, ∀ y ∈ K.supp, R.Adj x y → x = c ∨ y = c) ∧
        3 ≤ Nat.card K.supp ∧ 2 ≤ Nat.card (R.induce K.supp).edgeSet) ∧
      (∀ u v : Fin n, (∀ w : Fin n, ¬ R.Adj u w) → (∀ w : Fin n, ¬ R.Adj v w) → u = v) := by
  intro R
  have hrn : (completeGraph (Fin n)).richNeighborChromaticIndex = ((2 * n - 3 : ℕ) : ℕ∞) := by
    rw [richNeighborChromaticIndex_completeGraph (by omega)]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hcard_n : Nat.card C = 2 * n - 3 := by
    rw [hcard, hrn, ENat.toNat_natCast]
  have hprop := hφ.isProperEdgeColoring
  refine ⟨richEdgeSubgraph_completeGraph_isAcyclic (by omega) hcard_n hprop, ?_,
    not_adj_richEdgeSubgraph_unique (by omega) hφ⟩
  intro K hK
  have hstar := richEdgeSubgraph_completeGraph_component_isStar (by omega) hcard_n hprop K hK
  have hcard3 := three_le_ncard_supp_richEdgeSubgraph (by omega) hφ K hK
  exact ⟨hstar, hcard3, two_le_card_edgeSet_of_star_component hstar hcard3⟩

private lemma nontrivialComponentCount_pos_completeGraph {n : ℕ} {C : Type*}
    (hn : 3 ≤ n) {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ) :
    0 < nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ) := by
  let R := (completeGraph (Fin n)).richEdgeSubgraph φ
  let e : (completeGraph (Fin n)).edgeSet :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  let e₀ : (completeGraph (Fin n)).edgeSet :=
    ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩
  have he_ne : e ≠ e₀ := fun heq ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩ <;>
      have := congrArg Fin.val h <;> simp at this
  have hlg : (completeGraph (Fin n)).lineGraph.Adj e e₀ :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨he_ne, ⟨0, by omega⟩, by simp [e], by simp [e₀]⟩
  obtain ⟨⟨s, hs⟩, _, hfrich⟩ := (SimpleGraph.isRichNeighborEdgeColoring_iff.mp hφ).2 e ⟨e₀, hlg⟩
  induction s using Sym2.inductionOn with
  | hf u v =>
    exact nontrivialComponentCount_pos_of_adj (R := R)
      (SimpleGraph.richEdgeSubgraph_adj.mpr ⟨(completeGraph (Fin n)).mem_edgeSet.mp hs, hfrich⟩)

private lemma nontrivialComponentCount_le_three_of_threeStars {n : ℕ} {C : Type*}
    (hn : 4 ≤ n) (a b c x : Fin n) (A B C_set : Finset (Fin n))
    {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ)
    (huniv : ({a, b, c, x} : Finset (Fin n)) ∪ A ∪ B ∪ C_set = Finset.univ)
    (hRa : ∀ t ∈ A, ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj a t)
    (hRb : ∀ t ∈ B, ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj b t)
    (hRc : ∀ t ∈ C_set, ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj c t) :
    nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ) ≤ 3 := by
  classical
  let R := (completeGraph (Fin n)).richEdgeSubgraph φ
  have hmem3 : ∀ K : R.ConnectedComponent, K.IsNontrivial →
      K = R.connectedComponentMk a ∨ K = R.connectedComponentMk b ∨
        K = R.connectedComponentMk c := by
    intro K hK
    have hcard3 := three_le_ncard_supp_richEdgeSubgraph hn hφ K hK
    have hnot_sub : ¬ K.supp ⊆ ({x} : Set (Fin n)) := fun hsub ↦ by
      have hle := Set.ncard_le_ncard hsub (Set.finite_singleton x)
      rw [Set.ncard_singleton, ← Nat.card_coe_set_eq] at hle
      omega
    rw [Set.not_subset] at hnot_sub
    obtain ⟨v, hvK, hvx⟩ := hnot_sub
    have hKv : K = R.connectedComponentMk v :=
      ((SimpleGraph.ConnectedComponent.mem_supp_iff K v).mp hvK).symm
    have hv_univ : v ∈ ({a, b, c, x} : Finset (Fin n)) ∪ A ∪ B ∪ C_set := by
      rw [huniv]
      exact Finset.mem_univ v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv_univ
    rcases hv_univ with (((rfl | rfl | rfl | rfl) | hvA) | hvB) | hvC
    · exact Or.inl hKv
    · exact Or.inr (Or.inl hKv)
    · exact Or.inr (Or.inr hKv)
    · exact (hvx rfl).elim
    · exact Or.inl (hKv.trans (SimpleGraph.ConnectedComponent.sound (hRa v hvA).symm.reachable))
    · exact Or.inr (Or.inl (hKv.trans
        (SimpleGraph.ConnectedComponent.sound (hRb v hvB).symm.reachable)))
    · exact Or.inr (Or.inr (hKv.trans
        (SimpleGraph.ConnectedComponent.sound (hRc v hvC).symm.reachable)))
  let S : Finset R.ConnectedComponent := Finset.univ.filter fun K ↦ K.IsNontrivial
  have hsub : S ⊆ {R.connectedComponentMk a, R.connectedComponentMk b,
      R.connectedComponentMk c} := by
    intro K hK
    rcases hmem3 K (Finset.mem_filter.mp hK).2 with rfl | rfl | rfl <;> simp
  have hcardS : nontrivialComponentCount R = S.card := by
    rw [nontrivialComponentCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcardS]
  refine (Finset.card_le_card hsub).trans ?_
  exact (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

private lemma minOptimalRichComponents_le_three_of_mod_four_eq_two {n : ℕ} (hn : 10 ≤ n)
    (hmod : n % 4 = 2) :
    minOptimalRichComponents n ≤ 3 := by
  have hrn : ∀ m : ℕ, 7 ≤ m →
      (completeGraph (Fin m)).richNeighborChromaticIndex.toNat = 2 * m - 3 := fun m hm ↦ by
    have h1 := richNeighborChromaticIndex_completeGraph (by omega : 3 ≤ m)
    rw [ite_eq_right_iff.mpr fun h ↦ by omega] at h1
    rw [h1, ENat.toNat_natCast]
  have hm12 : n % 12 = 2 ∨ n % 12 = 6 ∨ n % 12 = 10 := by omega
  rcases hm12 with h2 | h6 | h10
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨(n - 2) / 3, by omega⟩
    obtain ⟨a, b, c, x, A, B, C_set, φ, _, _, _, _, _, _, hdA, hdB, hdC, _, _, _,
        huniv, _, _, _, hφ, hrA, hrB, hrC⟩ :=
      exists_richNeighbor_threeStars_oddLeaves (k := k) (by omega) ⟨k / 2, by omega⟩
    have haA : ∀ t ∈ A, a ≠ t := fun t ht h ↦
      Finset.disjoint_left.mp hdA (by simp) (h ▸ ht)
    have hbB : ∀ t ∈ B, b ≠ t := fun t ht h ↦
      Finset.disjoint_left.mp hdB (by simp) (h ▸ ht)
    have hcC : ∀ t ∈ C_set, c ≠ t := fun t ht h ↦
      Finset.disjoint_left.mp hdC (by simp) (h ▸ ht)
    have hle := nontrivialComponentCount_le_three_of_threeStars (by omega) a b c x A B C_set hφ
      huniv (fun t ht ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨haA t ht, hrA t ht (haA t ht)⟩)
      (fun t ht ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨hbB t ht, hrB t ht (hbB t ht)⟩)
      (fun t ht ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨hcC t ht, hrC t ht (hcC t ht)⟩)
    have hcardC : Nat.card (Fin (6 * k + 1)) =
        (completeGraph (Fin (3 * k + 2))).richNeighborChromaticIndex.toNat := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hrn _ (by omega)]; omega
    exact (minOptimalRichComponents_le_of_card_eq hcardC hφ).trans hle
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    obtain ⟨a, b, c, x, A, B, C_set, φ, _, _, _, _, _, _, hdA, hdB, hdC, _, _, _,
        huniv, _, _, _, hφ, hrA, hrB, hrC⟩ :=
      exists_richNeighbor_threeStars_evenLeaves (k := k) (by omega) (by omega)
    have haA : ∀ t ∈ A, a ≠ t := fun t ht h ↦
      Finset.disjoint_left.mp hdA (by simp) (h ▸ ht)
    have hbB : ∀ t ∈ B, b ≠ t := fun t ht h ↦
      Finset.disjoint_left.mp hdB (by simp) (h ▸ ht)
    have hcC : ∀ t ∈ C_set, c ≠ t := fun t ht h ↦
      Finset.disjoint_left.mp hdC (by simp) (h ▸ ht)
    have hle := nontrivialComponentCount_le_three_of_threeStars (by omega) a b c x A B C_set hφ
      huniv (fun t ht ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨haA t ht, hrA t ht (haA t ht)⟩)
      (fun t ht ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨hbB t ht, hrB t ht (hbB t ht)⟩)
      (fun t ht ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨hcC t ht, hrC t ht (hcC t ht)⟩)
    have hcardC : Nat.card (Fin (6 * k - 3)) =
        (completeGraph (Fin (3 * k))).richNeighborChromaticIndex.toNat := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hrn _ (by omega)]; omega
    exact (minOptimalRichComponents_le_of_card_eq hcardC hφ).trans hle
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 4 := ⟨(n - 4) / 3, by omega⟩
    obtain ⟨a, b, c, x, A, B, C_set, φ, _, _, _, _, _, _, hdA, hdB, hdC, _, _, _,
        huniv, _, _, _, hφ, hrA, hrB, hrC⟩ :=
      exists_richNeighbor_threeStars_equalLeaves (k := k) (by omega) ⟨k / 2, by omega⟩
    have haA : ∀ t ∈ A, a ≠ t := fun t ht h ↦
      Finset.disjoint_left.mp hdA (by simp) (h ▸ ht)
    have hbB : ∀ t ∈ B, b ≠ t := fun t ht h ↦
      Finset.disjoint_left.mp hdB (by simp) (h ▸ ht)
    have hcC : ∀ t ∈ C_set, c ≠ t := fun t ht h ↦
      Finset.disjoint_left.mp hdC (by simp) (h ▸ ht)
    have hle := nontrivialComponentCount_le_three_of_threeStars (by omega) a b c x A B C_set hφ
      huniv (fun t ht ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨haA t ht, hrA t ht (haA t ht)⟩)
      (fun t ht ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨hbB t ht, hrB t ht (hbB t ht)⟩)
      (fun t ht ↦ SimpleGraph.richEdgeSubgraph_adj.mpr ⟨hcC t ht, hrC t ht (hcC t ht)⟩)
    have hcardC : Nat.card (Fin (6 * k + 5)) =
        (completeGraph (Fin (3 * k + 4))).richNeighborChromaticIndex.toNat := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hrn _ (by omega)]; omega
    exact (minOptimalRichComponents_le_of_card_eq hcardC hφ).trans hle

/-- Exact value of `s(n) = minOptimalRichComponents n` for `n ≥ 7`:
`1` if `n` is odd, `2` if `n ≡ 0 (mod 4)`, and `3` if `n ≡ 2 (mod 4)`. -/
theorem minOptimalRichComponents_completeGraph {n : ℕ} (hn : 7 ≤ n) :
    minOptimalRichComponents n =
      if Odd n then 1 else if n % 4 = 0 then 2 else 3 := by
  have hrn : (completeGraph (Fin n)).richNeighborChromaticIndex = ((2 * n - 3 : ℕ) : ℕ∞) := by
    rw [richNeighborChromaticIndex_completeGraph (by omega)]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  have htoNat : (completeGraph (Fin n)).richNeighborChromaticIndex.toNat = 2 * n - 3 := by
    rw [hrn, ENat.toNat_natCast]
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr heven)]
    have hmod : n % 4 = 0 ∨ n % 4 = 2 := by obtain ⟨m, rfl⟩ := heven; omega
    rcases hmod with h0 | h2
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim]
      refine le_antisymm ?_ (le_minOptimalRichComponents_iff.mpr fun φ hφ ↦ ?_)
      · obtain ⟨φ, hφ, hcnt⟩ := exists_optimal_twoStars_of_four_dvd (by omega) h0
        exact (minOptimalRichComponents_le_of_card_eq (by
          rw [Nat.card_eq_fintype_card, Fintype.card_fin, htoNat]) hφ).trans hcnt
      · exact two_le_nontrivialComponentCount_richEdgeSubgraph (by omega) heven (by
          rw [Nat.card_eq_fintype_card, Fintype.card_fin, htoNat]) hφ
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      refine le_antisymm (minOptimalRichComponents_le_three_of_mod_four_eq_two (by omega) h2)
        (le_minOptimalRichComponents_iff.mpr fun φ hφ ↦ ?_)
      exact three_le_nontrivialComponentCount_richEdgeSubgraph_of_mod_four_eq_two (by omega) h2
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin, htoNat]) hφ
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hodd).elim]
    refine le_antisymm ?_ (le_minOptimalRichComponents_iff.mpr fun φ hφ ↦
      nontrivialComponentCount_pos_completeGraph (by omega) hφ)
    obtain ⟨φ, hφ, _, hcnt⟩ := exists_richNeighbor_oneStar_of_odd (by omega) hodd
    exact (minOptimalRichComponents_le_of_card_eq (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, htoNat]) hφ).trans hcnt

end MainStructure

/-! ### 4. Concluding Remarks (`\label{a-factor-two}`, Sharpness, and Special Families) -/

section ConcludingRemarks

/-- Chromatic index of `K_6`: `χ'(K_6) = 5`. -/
theorem chromaticNumber_lineGraph_completeGraph_six :
    (completeGraph (Fin 6)).lineGraph.chromaticNumber = 5 := by
  classical
  have heven : Even (Fintype.card (Fin 6)) := by decide
  obtain ⟨H, hH⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card heven
  have hcol : (completeGraph (Fin 6)).lineGraph.Colorable 5 := ⟨hH.lineGraphColoring⟩
  have hle : (completeGraph (Fin 6)).lineGraph.chromaticNumber ≤ 5 := hcol.chromaticNumber_le
  have hge := (completeGraph (Fin 6)).maxDegree_le_chromaticNumber_lineGraph
  rw [SimpleGraph.maxDegree_top, Fintype.card_fin] at hge
  exact le_antisymm hle hge

/-- Equality `rn(K_{2,2}) = 2 * χ'(K_{2,2})` (`4 = 2 * 2`). -/
theorem richNeighborChromaticIndex_eq_two_mul_chromaticNumber_completeBipartite_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).richNeighborChromaticIndex =
      2 * (completeBipartiteGraph (Fin 2) (Fin 2)).lineGraph.chromaticNumber := by
  rw [SimpleGraph.richNeighborChromaticIndex_completeBipartiteGraph_fin_two,
    SimpleGraph.chromaticNumber_lineGraph_completeBipartiteGraph_fin_two]
  norm_num

/-- Equality `rn(K_4) = 2 * χ'(K_4)` (`6 = 2 * 3`). -/
theorem richNeighborChromaticIndex_eq_two_mul_chromaticNumber_completeGraph_four :
    (completeGraph (Fin 4)).richNeighborChromaticIndex =
      2 * (completeGraph (Fin 4)).lineGraph.chromaticNumber := by
  rw [richNeighborChromaticIndex_completeGraph_four,
    SimpleGraph.chromaticNumber_lineGraph_top_fin_four]
  norm_num

/-- Equality `rn(K_6) = 2 * χ'(K_6)` (`10 = 2 * 5`). -/
theorem richNeighborChromaticIndex_eq_two_mul_chromaticNumber_completeGraph_six :
    (completeGraph (Fin 6)).richNeighborChromaticIndex =
      2 * (completeGraph (Fin 6)).lineGraph.chromaticNumber := by
  rw [richNeighborChromaticIndex_completeGraph_six, chromaticNumber_lineGraph_completeGraph_six]
  norm_num

/-- Asymptotic sharpness ratio: for `Δ ≥ 3`,
`rn(K_{Δ,Δ}) / χ'(K_{Δ,Δ}) = 2 - 1 / Δ`. -/
theorem richNeighbor_div_chromaticIndex_completeBipartite_diag {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ((completeBipartiteGraph (Fin Δ) (Fin Δ)).richNeighborChromaticIndex.toNat : ℝ) /
      ((completeBipartiteGraph (Fin Δ) (Fin Δ)).lineGraph.chromaticNumber.toNat : ℝ) =
      2 - 1 / (Δ : ℝ) := by
  have hrn : (completeBipartiteGraph (Fin Δ) (Fin Δ)).richNeighborChromaticIndex.toNat =
      2 * Δ - 1 := by
    rw [richNeighborChromaticIndex_completeBipartiteGraph_fin_diag hΔ, ENat.toNat_natCast]
  have hchi : (completeBipartiteGraph (Fin Δ) (Fin Δ)).lineGraph.chromaticNumber.toNat = Δ := by
    rw [chromaticNumber_lineGraph_completeBipartiteGraph_fin (by omega) (by omega), max_self,
      ENat.toNat_natCast]
  rw [hrn, hchi]
  have h1 : 1 ≤ 2 * Δ := by omega
  have hΔ0 : (Δ : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp

/-- Verification of the `2χ'` conjecture (`rn(G) ≤ 2 * χ'(G)`) for all complete bipartite graphs
`K_{m, n}` (`1 ≤ m`, `1 ≤ n`). -/
theorem richNeighborChromaticIndex_completeBipartiteGraph_fin_le_two_mul_chromaticNumber
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).richNeighborChromaticIndex ≤
      2 * (completeBipartiteGraph (Fin m) (Fin n)).lineGraph.chromaticNumber := by
  rw [richNeighborChromaticIndex_completeBipartiteGraph_fin m n hm hn,
    chromaticNumber_lineGraph_completeBipartiteGraph_fin hm hn]
  split_ifs with h22
  · rcases h22 with ⟨rfl, rfl⟩
    norm_num
  · have hle : m + n - 1 ≤ 2 * max m n := by omega
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℕ∞)).mpr hle

/-- Verification of the `2χ'` conjecture (`rn(G) ≤ 2 * χ'(G)`) for all finite complete bipartite
graphs `completeBipartiteGraph V W`. -/
theorem richNeighborChromaticIndex_completeBipartiteGraph_le_two_mul_chromaticNumber
    {V W : Type*} [Finite V] [Finite W] :
    (completeBipartiteGraph V W).richNeighborChromaticIndex ≤
      2 * (completeBipartiteGraph V W).lineGraph.chromaticNumber := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · let iso : completeBipartiteGraph V W ≃g
          completeBipartiteGraph (Fin (Fintype.card V)) (Fin (Fintype.card W)) :=
        SimpleGraph.completeBipartiteGraphCongr (Fintype.equivFin V) (Fintype.equivFin W)
      rw [SimpleGraph.richNeighborChromaticIndex_congr iso,
        SimpleGraph.chromaticNumber_congr iso.lineGraph]
      exact richNeighborChromaticIndex_completeBipartiteGraph_fin_le_two_mul_chromaticNumber
        Fintype.card_pos Fintype.card_pos
    · have : IsEmpty W := not_nonempty_iff.mp hW
      have hbot : completeBipartiteGraph V W = ⊥ := by
        ext u v
        rcases u with _ | w <;> rcases v with _ | w'
        · simp
        · exact (IsEmpty.false w').elim
        · exact (IsEmpty.false w).elim
        · exact (IsEmpty.false w).elim
      rw [hbot, SimpleGraph.richNeighborChromaticIndex_bot]
      exact bot_le
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hbot : completeBipartiteGraph V W = ⊥ := by
      ext u v
      rcases u with u₁ | _ <;> rcases v with v₁ | _
      · exact (IsEmpty.false u₁).elim
      · exact (IsEmpty.false u₁).elim
      · exact (IsEmpty.false v₁).elim
      · simp
    rw [hbot, SimpleGraph.richNeighborChromaticIndex_bot]
    exact bot_le

/-- Verification of the `2χ'` conjecture (`rn(G) ≤ 2 * χ'(G)`) for all complete graphs `K_n`. -/
theorem richNeighborChromaticIndex_completeGraph_fin_le_two_mul_chromaticNumber (n : ℕ) :
    (completeGraph (Fin n)).richNeighborChromaticIndex ≤
      2 * (completeGraph (Fin n)).lineGraph.chromaticNumber := by
  classical
  rcases Nat.lt_trichotomy n 2 with h01 | rfl | hn3
  · have hbot : completeGraph (Fin n) = ⊥ := by
      ext u v
      simp only [SimpleGraph.top_adj, SimpleGraph.bot_adj, iff_false, not_ne_iff]
      exact Fin.ext (by omega)
    rw [hbot, SimpleGraph.richNeighborChromaticIndex_bot]
    exact bot_le
  · rw [SimpleGraph.richNeighborChromaticIndex_top_fin_two,
      SimpleGraph.chromaticNumber_lineGraph_top_fin_two]
    norm_num
  · by_cases h4 : n = 4
    · subst h4
      exact richNeighborChromaticIndex_eq_two_mul_chromaticNumber_completeGraph_four.le
    · by_cases h6 : n = 6
      · subst h6
        exact richNeighborChromaticIndex_eq_two_mul_chromaticNumber_completeGraph_six.le
      · have hrn : (completeGraph (Fin n)).richNeighborChromaticIndex =
            ((2 * n - 3 : ℕ) : ℕ∞) := by
          rw [richNeighborChromaticIndex_completeGraph (by omega)]
          exact ite_eq_right_iff.mpr fun h ↦ by omega
        have hdeg := (completeGraph (Fin n)).maxDegree_le_chromaticNumber_lineGraph
        rw [SimpleGraph.maxDegree_top, Fintype.card_fin] at hdeg
        have h1 : ((2 * n - 3 : ℕ) : ℕ∞) ≤ 2 * ((n - 1 : ℕ) : ℕ∞) := by
          have h0 : 2 * n - 3 ≤ 2 * (n - 1) := by omega
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℕ∞)).mpr h0
        exact hrn.le.trans (h1.trans (mul_le_mul_right hdeg 2))

/-- Verification of the `2χ'` conjecture (`rn(G) ≤ 2 * χ'(G)`) for every finite complete graph
`completeGraph V`. -/
theorem richNeighborChromaticIndex_completeGraph_le_two_mul_chromaticNumber
    (V : Type*) [Finite V] :
    (completeGraph V).richNeighborChromaticIndex ≤
      2 * (completeGraph V).lineGraph.chromaticNumber := by
  have : Fintype V := Fintype.ofFinite V
  let iso : completeGraph V ≃g completeGraph (Fin (Fintype.card V)) :=
    SimpleGraph.Iso.completeGraph (Fintype.equivFin V)
  rw [SimpleGraph.richNeighborChromaticIndex_congr iso,
    SimpleGraph.chromaticNumber_congr iso.lineGraph]
  exact richNeighborChromaticIndex_completeGraph_fin_le_two_mul_chromaticNumber (Fintype.card V)

/-- Binary-refinement criterion (Section 4): if `F ≤ G` is total edge-dominating and every
monochromatic conflict graph `monoConflictGraph G F ψ i` of a proper `k`-edge-coloring `ψ` is
`2`-colorable, then `ψ` refines to a rich-neighbor `(2 * k)`-edge-coloring. -/
theorem exists_isRichNeighbor_binary_refinement_of_colorable_two {α β : Type*} {G F : Graph α β}
    {k : ℕ} (hdom : IsTotalEdgeDominating G F) (ψ : G.EdgeColoring (Fin k))
    (hbip : ∀ i : Fin k, (monoConflictGraph G F ψ i).Colorable 2) :
    ∃ φ : G.EdgeColoring (Fin (2 * k)),
      G.IsRichNeighborEdgeColoring φ ∧ IsEdgeColoringRefinement φ ψ := by
  let σ : ∀ i : Fin k, (monoConflictGraph G F ψ i).Coloring (Fin 2) :=
    fun i ↦ Classical.choice (hbip i)
  let φ₀ : G.EdgeColoring (Fin k × Fin 2) :=
    Graph.EdgeColoring.mk (fun e ↦ (ψ e, σ (ψ e) ⟨e, rfl⟩)) fun e f x hne he hf hcol ↦
      ψ.ne_of_inc hne he hf (congrArg Prod.fst hcol)
  have hφ₀ : ∀ e : E(G), φ₀ e = (ψ e, σ (ψ e) ⟨e, rfl⟩) :=
    fun e ↦ congrFun (Graph.EdgeColoring.coe_mk _ _) e
  have hrich₀ : G.IsRichNeighborEdgeColoring φ₀ := by
    refine hdom.isRichNeighbor_of_forall_rich fun h hhF ↦ ?_
    rw [Graph.isRichEdge_iff]
    intro e₁ he₁ e₂ he₂ hcol
    by_contra hne
    rw [hφ₀, hφ₀] at hcol
    have hpsi : ψ e₁ = ψ e₂ := congrArg Prod.fst hcol
    have hsnd : σ (ψ e₁) ⟨e₁, rfl⟩ = σ (ψ e₂) ⟨e₂, rfl⟩ := congrArg Prod.snd hcol
    have hcast : ∀ {c₁ c₂ : Fin k} (hc : c₁ = c₂) (h1 : ψ e₂ = c₁) (h2 : ψ e₂ = c₂),
        σ c₁ ⟨e₂, h1⟩ = σ c₂ ⟨e₂, h2⟩ := by rintro c₁ _ rfl _ _; rfl
    have hsnd' : σ (ψ e₁) ⟨e₁, rfl⟩ = σ (ψ e₁) ⟨e₂, hpsi.symm⟩ :=
      hsnd.trans (hcast hpsi.symm rfl hpsi.symm)
    have hadjB : (monoConflictGraph G F ψ (ψ e₁)).Adj ⟨e₁, rfl⟩ ⟨e₂, hpsi.symm⟩ := by
      rw [monoConflictGraph_adj_iff_common_adj hdom.le ψ (ψ e₁)]
      exact ⟨fun h ↦ hne (congrArg Subtype.val h), ⟨h, hhF⟩, he₁.symm, he₂.symm⟩
    exact (σ (ψ e₁)).valid hadjB hsnd'
  let eEquiv : Fin k × Fin 2 ≃ Fin (2 * k) :=
    finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm k 2)).toEquiv
  let φ : G.EdgeColoring (Fin (2 * k)) :=
    G.lineGraph.recolorOfEmbedding eEquiv.toEmbedding φ₀
  refine ⟨φ, hrich₀.comp_of_injective eEquiv.injective, ?_⟩
  rw [isEdgeColoringRefinement_iff]
  intro c₁
  refine ⟨(eEquiv.symm c₁).1, fun e he ↦ ?_⟩
  have he' : φ₀ e = eEquiv.symm c₁ := eEquiv.injective (he.trans (eEquiv.apply_symm_apply c₁).symm)
  rw [hφ₀] at he'
  exact congrArg Prod.fst he'

end ConcludingRemarks

end Papers.arxiv_2610_21036
