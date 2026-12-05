module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs
public import Papers.arxiv_2606_11992.SmallProperties

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Papers.arxiv_2606_11992.HittingTimeWindow
import Papers.arxiv_2606_11992.Inequalities
import Papers.arxiv_2606_11992.RandomModels
import Papers.arxiv_2606_11992.SmallPropertiesWindow
import Papers.arxiv_2606_11992.TwoFactors
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Connected Sparse Expanders in the Hitting-Time Graph `G_{τ_2}`

Formalizes Claims 3.7 and 3.8 and the conditional deduction of Lemma 3.5 of arXiv:2606.11992v1.

## Main declarations
* `Papers.«arxiv-2606.11992».union_small_is_bipartite_expander`: Claim 3.7.
* `Papers.«arxiv-2606.11992».exists_merging_edges_of_cut_edges`,
  `Papers.«arxiv-2606.11992».whp_balanced_cut_edges`,
  `Papers.«arxiv-2606.11992».exists_component_merging_edges`: Claim 3.8.
* `Papers.«arxiv-2606.11992».sparse_expander_exists_of_sampled`: conditional Lemma 3.5.

## Source correspondence
* `arxiv__1_.tex` (Section 3.3, lines 493–495 and 538–584).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinSparse {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-! ### 1. Spanning Subgraph and High-Probability Helpers -/
private lemma edgeCount_sup_le {V : Type*} [Fintype V] (H₁ H₂ : SimpleGraph V) :
    edgeCount (H₁ ⊔ H₂) ≤ edgeCount H₁ + edgeCount H₂ := by
  classical
  rw [edgeCount_def, edgeCount_def, edgeCount_def]
  refine (card_le_card fun e he ↦ ?_).trans (card_union_le _ _)
  induction e using Sym2.ind with | _ u v =>
  rw [mem_union, mem_edgeFin_iff, mem_edgeFin_iff]
  rwa [mem_edgeFin_iff, mem_edgeSet, SimpleGraph.sup_adj] at he
private lemma edgeCount_fromEdgeSet_le {V : Type*} [Fintype V] (T : Finset (Sym2 V)) :
    edgeCount (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))) ≤ #T := by
  rw [edgeCount_def]
  exact card_le_card fun _ he ↦ ((edgeSet_fromEdgeSet _).subset (mem_edgeFin_iff.mp he)).1
private lemma whp_eventually_mono {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (G : ∀ n, SimpleGraph (W n)) {E₁ E₂ : ∀ n, Set (Equiv.Perm (edgeFin (G n)))}
    (h1 : Whp (fun n ↦ edgeOrderMeasure (G n)) E₁) (hsub : ∀ᶠ n in atTop, E₁ n ⊆ E₂ n) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) E₂ := by
  have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n); rw [whp_def] at h1 ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hsub] with _ hn using measureReal_mono hn (measure_ne_top _ _)
private lemma whp_inter_edgeOrder {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (G : ∀ n, SimpleGraph (W n)) {E₁ E₂ : ∀ n, Set (Equiv.Perm (edgeFin (G n)))}
    (h1 : Whp (fun n ↦ edgeOrderMeasure (G n)) E₁)
    (h2 : Whp (fun n ↦ edgeOrderMeasure (G n)) E₂) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ E₁ n ∩ E₂ n) := by
  have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n); rw [whp_def] at h1 h2 ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n ↦ (edgeOrderMeasure (G n)).real (E₁ n) + (edgeOrderMeasure (G n)).real (E₂ n) - 1)
    (by have h := (h1.add h2).sub_const (1 : ℝ); norm_num at h; exact h) tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  have hadd := measureReal_inter_add_sdiff (μ := edgeOrderMeasure (G n)) (s := E₁ n) (t := E₂ n)
    (Set.toFinite _).measurableSet
  have hdiff : (edgeOrderMeasure (G n)).real (E₁ n \ E₂ n) ≤
      (edgeOrderMeasure (G n)).real (E₂ n)ᶜ :=
    measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
  have hcompl := measureReal_add_measureReal_compl (μ := edgeOrderMeasure (G n)) (s := E₂ n)
    (Set.toFinite _).measurableSet
  rw [probReal_univ] at hcompl; linarith only [hadd, hdiff, hcompl]
section FiniteGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isBalancedBipartite_mono {G H : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G) : IsBalancedBipartite H A B n := by
  rw [isBalancedBipartite_def] at hbal ⊢
  exact ⟨⟨hbal.1.disjoint, fun _ _ hadj ↦ hbal.1.mem_of_adj (hHG hadj)⟩, hbal.2⟩
private lemma extNeighbors_mono_graph {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) (S : Finset V) :
    extNeighbors H₁ S ⊆ extNeighbors H₂ S := fun _ hv ↦ by
  rw [mem_extNeighbors_iff] at hv ⊢
  exact ⟨hv.1, hv.2.choose, hv.2.choose_spec.1, h hv.2.choose_spec.2⟩
private lemma isBipartiteExpander_mono {H₁ H₂ : SimpleGraph V} {A B : Finset V} {α : ℝ} {n : ℕ}
    (h : H₁ ≤ H₂) (hexp : IsBipartiteExpander H₁ A B α n) : IsBipartiteExpander H₂ A B α n := by
  rw [isBipartiteExpander_def] at hexp ⊢
  exact ⟨fun X hXA hX ↦ (hexp.1 X hXA hX).trans (card_le_card (extNeighbors_mono_graph h X)),
    fun Y hYB hY ↦ (hexp.2 Y hYB hY).trans (card_le_card (extNeighbors_mono_graph h Y))⟩
private lemma card_extNeighbors_singleton (G₀ : SimpleGraph V) (u : V) :
    #(extNeighbors G₀ {u}) = deg G₀ u := by
  classical
  rw [deg_eq_degree, ← G₀.card_neighborFinset_eq_degree]; congr 1; ext w
  simp only [mem_extNeighbors_iff, G₀.mem_neighborFinset, mem_singleton, exists_eq_left]
  exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨hadj.ne.symm, hadj⟩⟩
private lemma card_incidentFilter_le_deg (H : SimpleGraph V) (u : V) :
    #((edgeFin H).filter fun e ↦ u ∈ e) ≤ deg H u := by
  rw [← card_extNeighbors_singleton H u]
  refine (card_le_card (t := (extNeighbors H {u}).image fun w ↦ s(u, w))
    fun e he ↦ ?_).trans card_image_le
  obtain ⟨heH, hue⟩ := mem_filter.mp he; obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
  have hadj : H.Adj u w := mem_edgeFin_iff.mp heH
  refine mem_image.mpr ⟨w, mem_extNeighbors_iff.mpr ?_, rfl⟩
  exact ⟨by rw [mem_singleton]; exact hadj.ne.symm, u, mem_singleton_self u, hadj⟩

/-! ### 2. Claim 3.7: Bipartite Expansion of `G₁ ⊔ G₂` -/
private lemma mem_extNeighbors_left_iff {H₀ : SimpleGraph V} {A B S : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite H₀ A B n) (hSA : S ⊆ A) {w : V} :
    w ∈ extNeighbors H₀ S ↔ ∃ u ∈ S, H₀.Adj u w := by
  rw [mem_extNeighbors_iff]
  refine ⟨fun h ↦ h.2, fun ⟨u, huS, hadj⟩ ↦ ⟨fun hwS ↦ ?_, u, huS, hadj⟩⟩
  have hdisj : Disjoint A B := disjoint_coe.mp
    (by rw [isBalancedBipartite_def] at hbal; exact hbal.1.disjoint)
  exact disjoint_left.mp hdisj (hSA hwS) (hbal.mem_right_of_adj_left (hSA huS) hadj)

private lemma union_small_one_side {G H G₁ G₂ : SimpleGraph V} {A B : Finset V} {n : ℕ} {ε ξ : ℝ}
    (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G) (hG₁H : G₁ ≤ H) (hG₂H : G₂ ≤ H)
    (hmin : 2 ≤ minDeg H) (hsmall : HasSmallProperties H n ε ξ)
    (hexpA : ∀ S ⊆ A \ smallVertices H ξ n, (#S : ℝ) ≤ (1 / 10) * (n : ℝ) →
      4 * #S ≤ #(extNeighbors G₁ S))
    (hinc₂ : ∀ u ∈ smallVertices H ξ n, ∀ v : V, H.Adj u v → G₂.Adj u v) :
    ∀ S ⊆ A, (#S : ℝ) ≤ (1 / 10) * (n : ℝ) → 2 * #S ≤ #(extNeighbors (G₁ ⊔ G₂) S) := by
  intro S hSA hScard
  let H₀ := G₁ ⊔ G₂
  have hH₀H : H₀ ≤ H := sup_le hG₁H hG₂H
  have hbalH : IsBalancedBipartite H A B n := isBalancedBipartite_mono hbal hHG
  have hbalH₀ : IsBalancedBipartite H₀ A B n := isBalancedBipartite_mono hbalH hH₀H
  have hdisjAB : Disjoint A B := disjoint_coe.mp
    (by rw [isBalancedBipartite_def] at hbal; exact hbal.1.disjoint)
  let S₁ := S ∩ smallVertices H ξ n
  let S₂ := S \ smallVertices H ξ n
  have hS₁A : S₁ ⊆ A := inter_subset_left.trans hSA
  have hS₂A : S₂ ⊆ A := sdiff_subset.trans hSA
  have hcard_split : #S₁ + #S₂ = #S := card_inter_add_card_sdiff S (smallVertices H ξ n)
  have hext_union : extNeighbors H₀ S₁ ∪ extNeighbors H₀ S₂ = extNeighbors H₀ S := by
    ext w; rw [mem_union, mem_extNeighbors_left_iff hbalH₀ hS₁A,
      mem_extNeighbors_left_iff hbalH₀ hS₂A, mem_extNeighbors_left_iff hbalH₀ hSA]
    refine ⟨fun h ↦ h.elim (fun ⟨u, hu, ha⟩ ↦ ⟨u, inter_subset_left hu, ha⟩)
      (fun ⟨u, hu, ha⟩ ↦ ⟨u, sdiff_subset hu, ha⟩), fun ⟨u, huS, ha⟩ ↦ ?_⟩
    exact (em (u ∈ smallVertices H ξ n)).elim (fun h ↦ Or.inl ⟨u, mem_inter.mpr ⟨huS, h⟩, ha⟩)
      (fun h ↦ Or.inr ⟨u, mem_sdiff.mpr ⟨huS, h⟩, ha⟩)
  have hbound₁ : 2 * #S₁ ≤ #(extNeighbors H₀ S₁) := by
    have hsub_biU : S₁.biUnion (fun u ↦ extNeighbors H {u}) ⊆ extNeighbors H₀ S₁ := fun w hw ↦ by
      obtain ⟨u, huS₁, hwu⟩ := mem_biUnion.mp hw
      obtain ⟨_, x, hx, hadjH⟩ := mem_extNeighbors_iff.mp hwu
      rw [mem_singleton] at hx; subst x
      have hadjH₀ : H₀.Adj u w := by
        dsimp only [H₀]; rw [SimpleGraph.sup_adj]
        exact Or.inr (hinc₂ u (mem_inter.mp huS₁).2 w hadjH)
      exact (mem_extNeighbors_left_iff hbalH₀ hS₁A).mpr ⟨u, huS₁, hadjH₀⟩
    have hdisj_nbhd : Set.PairwiseDisjoint (S₁ : Set V) (fun u ↦ extNeighbors H {u}) := by
      intro u₁ hu₁ u₂ hu₂ hu_ne; rw [Function.onFun, Finset.disjoint_left]; intro w hw₁ hw₂
      obtain ⟨_, x₁, hx₁, hadj₁⟩ := mem_extNeighbors_iff.mp hw₁
      obtain ⟨_, x₂, hx₂, hadj₂⟩ := mem_extNeighbors_iff.mp hw₂
      rw [mem_singleton] at hx₁ hx₂; subst x₁; subst x₂
      let p : H.Walk u₁ u₂ := Walk.cons hadj₁ (Walk.cons hadj₂.symm Walk.nil)
      have hp_path : p.IsPath := Walk.IsPath.mk' (by
        simp only [p, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hadj₁.ne, hu_ne⟩, hadj₂.symm.ne⟩)
      exact hsmall.2.2.2 u₁ (mem_inter.mp hu₁).2 u₂ (mem_inter.mp hu₂).2 hu_ne p hp_path
        (by simp [p])
    calc 2 * #S₁ = ∑ _u ∈ S₁, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S₁, #(extNeighbors H {u}) := sum_le_sum fun u _ ↦ by
          classical
          rw [card_extNeighbors_singleton, deg_eq_degree]
          exact hmin.trans (by rw [minDeg_eq_minDegree]; exact H.minDegree_le_degree u)
      _ = #(S₁.biUnion fun u ↦ extNeighbors H {u}) := (card_biUnion hdisj_nbhd).symm
      _ ≤ #(extNeighbors H₀ S₁) := card_le_card hsub_biU
  have hbound₂ : 4 * #S₂ ≤ #(extNeighbors H₀ S₂) :=
    (hexpA S₂ (sdiff_subset_sdiff hSA Subset.rfl)
      ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hScard)).trans
      (card_le_card (extNeighbors_mono_graph le_sup_left S₂))
  have hbound₃ : #(extNeighbors H₀ S₁ ∩ extNeighbors H₀ S₂) ≤ #S₂ := by
    have hsub_inter : extNeighbors H₀ S₁ ∩ extNeighbors H₀ S₂ ⊆
        S₂.biUnion fun v ↦ extNeighbors H₀ S₁ ∩ extNeighbors H₀ {v} := fun w hw ↦ by
      obtain ⟨hw₁, hw₂⟩ := mem_inter.mp hw
      obtain ⟨v, hvS₂, hadj⟩ := (mem_extNeighbors_left_iff hbalH₀ hS₂A).mp hw₂
      exact mem_biUnion.mpr ⟨v, hvS₂, mem_inter.mpr ⟨hw₁, mem_extNeighbors_iff.mpr
        ⟨by rw [mem_singleton]; exact hadj.symm.ne, v, mem_singleton_self v, hadj⟩⟩⟩
    have hle_one : ∀ v ∈ S₂, #(extNeighbors H₀ S₁ ∩ extNeighbors H₀ {v}) ≤ 1 := by
      intro v hvS₂; rw [card_le_one_iff]; intro w₁ w₂ hw₁ hw₂; by_contra hw_ne
      obtain ⟨u₁, hu₁S₁, hadj_u₁w₁₀⟩ :=
        (mem_extNeighbors_left_iff hbalH₀ hS₁A).mp (mem_inter.mp hw₁).1
      obtain ⟨u₂, hu₂S₁, hadj_u₂w₂₀⟩ :=
        (mem_extNeighbors_left_iff hbalH₀ hS₁A).mp (mem_inter.mp hw₂).1
      obtain ⟨_, x₁, hx₁, hadj_vw₁₀⟩ := mem_extNeighbors_iff.mp (mem_inter.mp hw₁).2
      obtain ⟨_, x₂, hx₂, hadj_vw₂₀⟩ := mem_extNeighbors_iff.mp (mem_inter.mp hw₂).2
      rw [mem_singleton] at hx₁ hx₂; subst x₁; subst x₂
      have hadj_u₁w₁ : H.Adj u₁ w₁ := hH₀H hadj_u₁w₁₀
      have hadj_u₂w₂ : H.Adj u₂ w₂ := hH₀H hadj_u₂w₂₀
      have hadj_vw₁ : H.Adj v w₁ := hH₀H hadj_vw₁₀
      have hadj_vw₂ : H.Adj v w₂ := hH₀H hadj_vw₂₀
      have hu₁_sm := (mem_inter.mp hu₁S₁).2; have hu₂_sm := (mem_inter.mp hu₂S₁).2
      have hv_ne_u₁ : v ≠ u₁ := fun h ↦ (mem_sdiff.mp hvS₂).2 (h ▸ hu₁_sm)
      have hv_ne_u₂ : v ≠ u₂ := fun h ↦ (mem_sdiff.mp hvS₂).2 (h ▸ hu₂_sm)
      have hw₁B : w₁ ∈ B := hbalH.mem_right_of_adj_left (hS₂A hvS₂) hadj_vw₁
      have hw₂B : w₂ ∈ B := hbalH.mem_right_of_adj_left (hS₂A hvS₂) hadj_vw₂
      have ne_AB : ∀ {a b : V}, a ∈ A → b ∈ B → a ≠ b :=
        fun ha hb h ↦ Finset.disjoint_left.mp hdisjAB ha (h ▸ hb)
      let q : H.Walk w₁ u₂ :=
        Walk.cons hadj_vw₁.symm (Walk.cons hadj_vw₂ (Walk.cons hadj_u₂w₂.symm Walk.nil))
      have hq_path : q.IsPath := Walk.IsPath.mk' (by
        simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨(ne_AB (hS₂A hvS₂) hw₁B).symm, hw_ne, (ne_AB (hS₁A hu₂S₁) hw₁B).symm⟩,
          ⟨ne_AB (hS₂A hvS₂) hw₂B, hv_ne_u₂⟩, (ne_AB (hS₁A hu₂S₁) hw₂B).symm⟩)
      by_cases hu_eq : u₁ = u₂
      · subst u₂
        have hnot_mem : s(u₁, w₁) ∉ q.edges := by
          simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
            or_false, Sym2.eq_iff, not_or]
          exact ⟨⟨fun h ↦ ne_AB (hS₁A hu₁S₁) hw₁B h.1, fun h ↦ hv_ne_u₁.symm h.1⟩,
            ⟨fun h ↦ hv_ne_u₁.symm h.1, fun h ↦ ne_AB (hS₁A hu₁S₁) hw₂B h.1⟩,
            ⟨fun h ↦ ne_AB (hS₁A hu₁S₁) hw₂B h.1, fun h ↦ hw_ne h.2⟩⟩
        exact hsmall.2.2.1 u₁ hu₁_sm (Walk.cons hadj_u₁w₁ q)
          ((Walk.cons_isCycle_iff q hadj_u₁w₁).mpr ⟨hq_path, hnot_mem⟩) (by simp [q])
      · have hp_path : (Walk.cons hadj_u₁w₁ q).IsPath :=
          (Walk.cons_isPath_iff hadj_u₁w₁ q).mpr ⟨hq_path, by
            simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false, not_or]
            exact ⟨ne_AB (hS₁A hu₁S₁) hw₁B, hv_ne_u₁.symm, ne_AB (hS₁A hu₁S₁) hw₂B, hu_eq⟩⟩
        exact hsmall.2.2.2 u₁ hu₁_sm u₂ hu₂_sm hu_eq (Walk.cons hadj_u₁w₁ q) hp_path (by simp [q])
    calc #(extNeighbors H₀ S₁ ∩ extNeighbors H₀ S₂)
        ≤ #(S₂.biUnion fun v ↦ extNeighbors H₀ S₁ ∩ extNeighbors H₀ {v}) := card_le_card hsub_inter
      _ ≤ ∑ v ∈ S₂, #(extNeighbors H₀ S₁ ∩ extNeighbors H₀ {v}) := card_biUnion_le
      _ ≤ ∑ _v ∈ S₂, 1 := sum_le_sum hle_one
      _ = #S₂ := by rw [sum_const, smul_eq_mul, mul_one]
  have hunion_inter := card_union_add_card_inter (extNeighbors H₀ S₁) (extNeighbors H₀ S₂)
  rw [hext_union] at hunion_inter; dsimp only [H₀] at hunion_inter hbound₁ hbound₂ hbound₃; omega

/-- Joining `G₁ ≤ H` (`4`-expanding outside `SMALL(H)`) with `G₂ ≤ H` (covering all `H`-edges
incident to `SMALL(H)`) yields a bipartite `(n / 10, 2)`-expander. -/
theorem union_small_is_bipartite_expander {G H G₁ G₂ : SimpleGraph V} {A B : Finset V}
    {n : ℕ} {ε ξ : ℝ} (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G) (hG₁H : G₁ ≤ H)
    (hG₂H : G₂ ≤ H) (hmin : 2 ≤ minDeg H) (hsmall : HasSmallProperties H n ε ξ)
    (hexp₁ : (∀ S ⊆ A \ smallVertices H ξ n, (#S : ℝ) ≤ (1 / 10) * (n : ℝ) →
        4 * #S ≤ #(extNeighbors G₁ S)) ∧
      (∀ S ⊆ B \ smallVertices H ξ n, (#S : ℝ) ≤ (1 / 10) * (n : ℝ) →
        4 * #S ≤ #(extNeighbors G₁ S)))
    (hinc₂ : ∀ u ∈ smallVertices H ξ n, ∀ v : V, H.Adj u v → G₂.Adj u v) :
    IsBipartiteExpander (G₁ ⊔ G₂) A B (1 / 10) n := by
  rw [isBipartiteExpander_def]
  exact ⟨union_small_one_side hbal hHG hG₁H hG₂H hmin hsmall hexp₁.1 hinc₂,
    union_small_one_side hbal.symm hHG hG₁H hG₂H hmin hsmall hexp₁.2 hinc₂⟩

/-! ### 3. Claim 3.8 (Deterministic): Component Sizes and Merging Edges -/
private lemma extNeighbors_component_subset {H' : SimpleGraph V}
    [DecidableEq H'.ConnectedComponent] {A B : Finset V} {n : ℕ}
    (hbal' : IsBalancedBipartite H' A B n) (C : H'.ConnectedComponent)
    {S : Finset V} (hS : S ⊆ A.filter fun v ↦ H'.connectedComponentMk v = C) :
    extNeighbors H' S ⊆ B.filter fun v ↦ H'.connectedComponentMk v = C := fun _ hw ↦ by
  obtain ⟨_, u, huS, hadj⟩ := mem_extNeighbors_iff.mp hw
  obtain ⟨huA, huC⟩ := mem_filter.mp (hS huS)
  exact mem_filter.mpr ⟨hbal'.mem_right_of_adj_left huA hadj,
    (ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm).trans huC⟩
private lemma step_component_part_ge {H' : SimpleGraph V} [DecidableEq H'.ConnectedComponent]
    {A B : Finset V} {n : ℕ} (hbal' : IsBalancedBipartite H' A B n)
    (hexpA : ∀ X ⊆ A, (#X : ℝ) ≤ (1 / 10) * (n : ℝ) → 2 * #X ≤ #(extNeighbors H' X))
    (C : H'.ConnectedComponent)
    (hgt : (1 / 10) * (n : ℝ) < (#(A.filter fun v ↦ H'.connectedComponentMk v = C) : ℝ)) :
    2 * (n / 10) ≤ #(B.filter fun v ↦ H'.connectedComponentMk v = C) := by
  have ht_le : ((n / 10 : ℕ) : ℝ) ≤ (1 / 10) * (n : ℝ) := by
    have hcast : (10 : ℝ) * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 10
    linarith only [hcast]
  obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq (Nat.cast_lt.mp (ht_le.trans_lt hgt)).le
  exact (hS_card ▸ hexpA S (hS_sub.trans (filter_subset _ _)) (hS_card ▸ ht_le)).trans
    (card_le_card (extNeighbors_component_subset hbal' C hS_sub))
private lemma component_part_card_ge {G H' : SimpleGraph V} [DecidableEq H'.ConnectedComponent]
    {A B : Finset V} {n : ℕ} (hn : 55 ≤ n) (hbal : IsBalancedBipartite G A B n) (hH'G : H' ≤ G)
    (hexp : IsBipartiteExpander H' A B (1 / 10) n) (C : H'.ConnectedComponent) :
    2 * (n / 10) ≤ #(A.filter fun v ↦ H'.connectedComponentMk v = C) ∧
      2 * (n / 10) ≤ #(B.filter fun v ↦ H'.connectedComponentMk v = C) := by
  have hbal' : IsBalancedBipartite H' A B n := isBalancedBipartite_mono hbal hH'G
  rw [isBipartiteExpander_def] at hexp
  let XC := A.filter fun v ↦ H'.connectedComponentMk v = C
  let YC := B.filter fun v ↦ H'.connectedComponentMk v = C
  have hXC_ne : XC.Nonempty := by
    induction C using ConnectedComponent.ind with | _ v₀ =>
    have hv₀_univ : v₀ ∈ A ∪ B :=
      (by rw [isBalancedBipartite_def] at hbal; exact hbal.2.1) ▸ mem_univ v₀
    rcases mem_union.mp hv₀_univ with hv₀A | hv₀B
    · exact ⟨v₀, mem_filter.mpr ⟨hv₀A, rfl⟩⟩
    · have h55 : (55 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hexp_v₀ := hexp.2 {v₀} (singleton_subset_iff.mpr hv₀B)
        (by rw [card_singleton, Nat.cast_one]; linarith only [h55])
      rw [card_singleton] at hexp_v₀
      exact (card_pos.mp (by omega)).mono (extNeighbors_component_subset hbal'.symm _
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv₀B, rfl⟩)))
  have htwo_t_gt : (1 / 10) * (n : ℝ) < ((2 * (n / 10) : ℕ) : ℝ) := by
    have hcast : (n : ℝ) < (10 : ℝ) * ((2 * (n / 10) : ℕ) : ℝ) :=
      mod_cast (show n < 10 * (2 * (n / 10)) by omega)
    linarith only [hcast]
  by_cases hXbig : (1 / 10) * (n : ℝ) < (#XC : ℝ)
  · have hYC_ge := step_component_part_ge hbal' hexp.1 C hXbig
    exact ⟨step_component_part_ge hbal'.symm hexp.2 C
      (htwo_t_gt.trans_le (Nat.cast_le.mpr hYC_ge)), hYC_ge⟩
  · have hYbig : (1 / 10) * (n : ℝ) < (#YC : ℝ) := by
      by_contra hYle; push Not at hXbig hYle
      have h1 := (hexp.1 XC (filter_subset _ _) hXbig).trans
        (card_le_card (extNeighbors_component_subset hbal' C Subset.rfl))
      have h2 := (hexp.2 YC (filter_subset _ _) hYle).trans
        (card_le_card (extNeighbors_component_subset hbal'.symm C Subset.rfl))
      have hpos : 0 < #XC := card_pos.mpr hXC_ne; dsimp only [XC, YC] at h1 h2 hpos; omega
    have hXC_ge := step_component_part_ge hbal'.symm hexp.2 C hYbig
    exact ⟨hXC_ge, step_component_part_ge hbal' hexp.1 C
      (htwo_t_gt.trans_le (Nat.cast_le.mpr hXC_ge))⟩

/-- Deterministic component-merging lemma: for `n ≥ 55`, if `H₀ ≤ H ≤ G` is a bipartite
`(n / 10, 2)`-expander and every balanced cut `(X, Y)` has an `H`-edge across `E_H(X, B \ Y) ∪
E_H(A \ X, Y)`, then at most `5` edges of `H` merge all connected components of `H₀`. -/
theorem exists_merging_edges_of_cut_edges {G H H₀ : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hn : 55 ≤ n) (hbal : IsBalancedBipartite G A B n) (hH₀H : H₀ ≤ H) (hHG : H ≤ G)
    (hexp : IsBipartiteExpander H₀ A B (1 / 10) n)
    (hcut : ∀ X ⊆ A, ∀ Y ⊆ B, n / 6 ≤ #X → n / 6 ≤ #(A \ X) → n / 6 ≤ #Y → n / 6 ≤ #(B \ Y) →
      (edgeBetween H X (B \ Y) ∪ edgeBetween H (A \ X) Y).Nonempty) :
    ∃ T : Finset (Sym2 V), T ⊆ edgeFin H ∧ #T ≤ 5 ∧
      (addEdges H₀ (T : Set (Sym2 V))).Connected := by
  classical
  have hA_card : #A = n := by rw [isBalancedBipartite_def] at hbal; exact hbal.2.2.1
  have hneV : Nonempty V := ⟨(card_pos.mp (show 0 < #A by omega)).choose⟩
  have hcomp_le5 : Fintype.card H₀.ConnectedComponent ≤ 5 := by
    have hpart : A = univ.biUnion
        (fun C : H₀.ConnectedComponent ↦ A.filter fun v ↦ H₀.connectedComponentMk v = C) := by
      ext v; simp
    have hdisj : Set.PairwiseDisjoint (univ : Finset H₀.ConnectedComponent)
        (fun C : H₀.ConnectedComponent ↦ A.filter fun v ↦ H₀.connectedComponentMk v = C) := by
      intro C₁ _ C₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      exact fun _ hv₁ hv₂ ↦ hne ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
    have hsum_le : Fintype.card H₀.ConnectedComponent * (2 * (n / 10)) ≤ n := calc
      Fintype.card H₀.ConnectedComponent * (2 * (n / 10))
          = ∑ _C : H₀.ConnectedComponent, 2 * (n / 10) := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ C : H₀.ConnectedComponent, #(A.filter fun v ↦ H₀.connectedComponentMk v = C) :=
            sum_le_sum fun C _ ↦ (component_part_card_ge hn hbal (hH₀H.trans hHG) hexp C).1
      _ = n := by rw [← card_biUnion hdisj, ← hpart, hA_card]
    by_contra hgt5
    have h6 := Nat.mul_le_mul_right (2 * (n / 10))
      (show 6 ≤ Fintype.card H₀.ConnectedComponent by omega)
    omega
  have hind : ∀ (m : ℕ) (H' : SimpleGraph V), H₀ ≤ H' → H' ≤ H →
      Fintype.card H'.ConnectedComponent ≤ m + 1 →
      ∃ T : Finset (Sym2 V), T ⊆ edgeFin H ∧ #T ≤ m ∧
        (addEdges H' (T : Set (Sym2 V))).Connected := by
    intro m; induction m with
    | zero =>
      intro H' _ _ hcard; refine ⟨∅, empty_subset _, le_rfl, ?_⟩
      have hpos : 0 < Fintype.card H'.ConnectedComponent := Fintype.card_pos
      have hcard1 : Nat.card H'.ConnectedComponent = 1 := by rw [Nat.card_eq_fintype_card]; omega
      rw [addEdges_def, coe_empty, SimpleGraph.fromEdgeSet_empty, sup_bot_eq]
      exact SimpleGraph.card_connectedComponent_eq_one_iff.mp hcard1
    | succ m ih =>
      intro H' hH₀H' hH'H hcard
      by_cases hle : Fintype.card H'.ConnectedComponent ≤ m + 1
      · obtain ⟨T, hTH, hTm, hconn⟩ := ih H' hH₀H' hH'H hle
        exact ⟨T, hTH, hTm.trans (Nat.le_succ m), hconn⟩
      · obtain ⟨C₁, C₂, hC_ne⟩ :=
          Fintype.one_lt_card_iff.mp (show 1 < Fintype.card H'.ConnectedComponent by omega)
        have hexp' := isBipartiteExpander_mono hH₀H' hexp
        let X := A.filter fun v ↦ H'.connectedComponentMk v = C₁
        let Y := B.filter fun v ↦ H'.connectedComponentMk v = C₁
        have hC₁ := component_part_card_ge hn hbal (hH'H.trans hHG) hexp' C₁
        have hC₂ := component_part_card_ge hn hbal (hH'H.trans hHG) hexp' C₂
        have hn6 : n / 6 ≤ 2 * (n / 10) := by omega
        have sdiff_sub : ∀ (U : Finset V),
            (U.filter fun v ↦ H'.connectedComponentMk v = C₂) ⊆
              U \ (U.filter fun v ↦ H'.connectedComponentMk v = C₁) := fun U _ hv ↦
          mem_sdiff.mpr ⟨(mem_filter.mp hv).1,
            fun hv₁ ↦ hC_ne ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv).2)⟩
        obtain ⟨e, he_mem⟩ := hcut X (filter_subset _ _) Y (filter_subset _ _)
          (hn6.trans hC₁.1) ((hn6.trans hC₂.1).trans (card_le_card (sdiff_sub A)))
          (hn6.trans hC₁.2) ((hn6.trans hC₂.2).trans (card_le_card (sdiff_sub B)))
        obtain ⟨heH, u, w, he_eq, hadjH, huC₁, hw_neC₁⟩ :
            e ∈ edgeFin H ∧ ∃ u w : V, e = s(u, w) ∧ H.Adj u w ∧
              H'.connectedComponentMk u = C₁ ∧ H'.connectedComponentMk w ≠ C₁ := by
          rcases mem_union.mp he_mem with he₁ | he₂
          · obtain ⟨heH, u, huX, w, hwBY, rfl⟩ := mem_edgeBetween_iff.mp he₁
            exact ⟨mem_edgeFin_iff.mpr heH, u, w, rfl, heH, (mem_filter.mp huX).2,
              fun hwC₁ ↦ (mem_sdiff.mp hwBY).2 (mem_filter.mpr ⟨(mem_sdiff.mp hwBY).1, hwC₁⟩)⟩
          · obtain ⟨heH, w, hwAX, u, huY, rfl⟩ := mem_edgeBetween_iff.mp he₂
            exact ⟨mem_edgeFin_iff.mpr heH, u, w, Sym2.eq_swap, heH.symm, (mem_filter.mp huY).2,
              fun hwC₁ ↦ (mem_sdiff.mp hwAX).2 (mem_filter.mpr ⟨(mem_sdiff.mp hwAX).1, hwC₁⟩)⟩
        let H'' := addEdges H' ({e} : Set (Sym2 V))
        have hH'H'' : H' ≤ H'' := by dsimp only [H'']; rw [addEdges_def]; exact le_sup_left
        have hH''H : H'' ≤ H := by
          dsimp only [H'']; rw [addEdges_def]; refine sup_le hH'H fun _ _ hxy ↦ ?_
          rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hxy
          exact mem_edgeFin_iff.mp (hxy.1 ▸ heH)
        have hadjH'' : H''.Adj u w := by
          dsimp only [H'']; rw [addEdges_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
          exact Or.inr ⟨Set.mem_singleton_iff.mpr he_eq.symm, hadjH.ne⟩
        have hmap_eq : ConnectedComponent.map (Hom.ofLE hH'H'') (H'.connectedComponentMk u) =
            ConnectedComponent.map (Hom.ofLE hH'H'') (H'.connectedComponentMk w) :=
          ConnectedComponent.connectedComponentMk_eq_of_adj hadjH''
        have hlt : Fintype.card H''.ConnectedComponent < Fintype.card H'.ConnectedComponent :=
          Fintype.card_lt_of_surjective_not_injective (ConnectedComponent.map (Hom.ofLE hH'H''))
            (ConnectedComponent.surjective_map_ofLE hH'H'') fun hinj ↦
              hw_neC₁ ((hinj hmap_eq).symm.trans huC₁)
        obtain ⟨T', hT'H, hT'm, hconn''⟩ := ih H'' (hH₀H'.trans hH'H'') hH''H (by omega)
        refine ⟨insert e T', insert_subset_iff.mpr ⟨heH, hT'H⟩,
          (card_insert_le e T').trans (Nat.add_le_add_right hT'm 1), ?_⟩
        have hgraph_eq : addEdges H' (↑(insert e T') : Set (Sym2 V)) =
            addEdges H'' (T' : Set (Sym2 V)) := by
          ext x y; simp only [H'', addEdges_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
            coe_insert, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [hgraph_eq]
  obtain ⟨T, hTH, hT4, hconn⟩ := hind 4 H₀ le_rfl hH₀H hcomp_le5
  exact ⟨T, hTH, hT4.trans (by decide), hconn⟩

/-! ### 4. Claim 3.8 (Probabilistic): High-Probability Balanced Cut Edges -/

private lemma card_edgeBetween_ge_of_compl_le {G₀ : SimpleGraph V} {A B S T C : Finset V}
    {n : ℕ} {ε : ℝ} (hbal : IsBalancedBipartite G₀ A B n) (hdirac : HasBipartiteDiracMargin G₀ n ε)
    (hSA : S ⊆ A) (hTB : T ⊆ B) (hcover : B ⊆ T ∪ C) (hC_half : (#C : ℝ) ≤ (1 / 2) * (n : ℝ)) :
    (#S : ℝ) * (ε * (n : ℝ)) ≤ (#(edgeBetween G₀ S T) : ℝ) := by
  rw [hasBipartiteDiracMargin_def] at hdirac
  have hdisj : Disjoint A B := disjoint_coe.mp
    (by rw [isBalancedBipartite_def] at hbal; exact hbal.1.disjoint)
  have hsigma_le : ∑ u ∈ S, #(extNeighbors G₀ {u} ∩ T) ≤ #(edgeBetween G₀ S T) := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p : Σ _ : V, V ↦ s(p.1, p.2)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · obtain ⟨hpS, hpT⟩ := mem_sigma.mp hp; obtain ⟨hext, hmemT⟩ := mem_inter.mp hpT
      obtain ⟨_, x, hx, hadj⟩ := mem_extNeighbors_iff.mp hext; rw [mem_singleton] at hx; subst x
      exact mem_edgeBetween_iff.mpr ⟨hadj, p.1, hpS, p.2, hmemT, rfl⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exact (Finset.disjoint_left.mp hdisj (hSA (mem_sigma.mp hp₁).1)
          (h1 ▸ hTB (mem_inter.mp (mem_sigma.mp hp₂).2).2)).elim
  have hdeg_lb : ∀ u ∈ S, ε * (n : ℝ) ≤ (#(extNeighbors G₀ {u} ∩ T) : ℝ) := fun u huS ↦ by
    have hsub : extNeighbors G₀ {u} ⊆ (extNeighbors G₀ {u} ∩ T) ∪ C := fun w hw ↦ by
      obtain ⟨_, x, hx, hadj⟩ := mem_extNeighbors_iff.mp hw; rw [mem_singleton] at hx; subst x
      exact (mem_union.mp (hcover (hbal.mem_right_of_adj_left (hSA huS) hadj))).elim
        (fun hwT ↦ mem_union_left _ (mem_inter.mpr ⟨hw, hwT⟩)) (mem_union_right _)
    have hcard_r : (deg G₀ u : ℝ) ≤ (#(extNeighbors G₀ {u} ∩ T) : ℝ) + (#C : ℝ) := by
      exact_mod_cast (card_extNeighbors_singleton G₀ u ▸ card_le_card hsub).trans
        (card_union_le _ _)
    have hdu := hdirac u; linarith only [hcard_r, hdu, hC_half]
  calc (#S : ℝ) * (ε * (n : ℝ)) = ∑ _u ∈ S, (ε * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ S, (#(extNeighbors G₀ {u} ∩ T) : ℝ) := sum_le_sum hdeg_lb
    _ = ((∑ u ∈ S, #(extNeighbors G₀ {u} ∩ T) : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    _ ≤ (#(edgeBetween G₀ S T) : ℝ) := Nat.cast_le.mpr hsigma_le
private lemma dense_cut_edges_card_ge {G₀ : SimpleGraph V} {A B X Y : Finset V} {n : ℕ} {ε : ℝ}
    (hn12 : 12 ≤ n) (hε : 0 < ε) (hbal : IsBalancedBipartite G₀ A B n)
    (hdirac : HasBipartiteDiracMargin G₀ n ε) (hXA : X ⊆ A) (hYB : Y ⊆ B)
    (hX : n / 6 ≤ #X) (hAX : n / 6 ≤ #(A \ X)) :
    (ε / 12) * (n : ℝ) ^ 2 ≤ (#(edgeBetween G₀ X (B \ Y) ∪ edgeBetween G₀ (A \ X) Y) : ℝ) := by
  have hB_card : #B = n := by rw [isBalancedBipartite_def] at hbal; exact hbal.2.2.2
  have hn6_lb : (n : ℝ) / 12 ≤ ((n / 6 : ℕ) : ℝ) := by
    have hcast : (n : ℝ) ≤ (12 : ℝ) * ((n / 6 : ℕ) : ℝ) :=
      mod_cast (show n ≤ 12 * (n / 6) by omega)
    linarith only [hcast]
  have hεn_nn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg n)
  by_cases hY_half : (#Y : ℝ) ≤ (1 / 2) * (n : ℝ)
  · have hcov : B ⊆ (B \ Y) ∪ Y := fun w hw ↦ by by_cases h : w ∈ Y <;> simp [hw, h]
    have h1 := card_edgeBetween_ge_of_compl_le hbal hdirac hXA sdiff_subset hcov hY_half
    have h2 : (#(edgeBetween G₀ X (B \ Y)) : ℝ) ≤
        (#(edgeBetween G₀ X (B \ Y) ∪ edgeBetween G₀ (A \ X) Y) : ℝ) :=
      Nat.cast_le.mpr (card_le_card subset_union_left)
    calc (ε / 12) * (n : ℝ) ^ 2 = ((n : ℝ) / 12) * (ε * (n : ℝ)) := by ring
      _ ≤ (#X : ℝ) * (ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hn6_lb.trans (Nat.cast_le.mpr hX)) hεn_nn
      _ ≤ _ := h1.trans h2
  · push Not at hY_half
    have hBY_half : (#(B \ Y) : ℝ) ≤ (1 / 2) * (n : ℝ) := by
      have hcast : (#(B \ Y) : ℝ) + (#Y : ℝ) = (n : ℝ) :=
        mod_cast (card_sdiff_add_card_eq_card hYB).trans hB_card
      linarith only [hcast, hY_half]
    have hcov : B ⊆ Y ∪ (B \ Y) := fun w hw ↦ by by_cases h : w ∈ Y <;> simp [hw, h]
    have h1 := card_edgeBetween_ge_of_compl_le (S := A \ X) hbal hdirac sdiff_subset hYB hcov
      hBY_half
    have h2 : (#(edgeBetween G₀ (A \ X) Y) : ℝ) ≤
        (#(edgeBetween G₀ X (B \ Y) ∪ edgeBetween G₀ (A \ X) Y) : ℝ) :=
      Nat.cast_le.mpr (card_le_card subset_union_right)
    calc (ε / 12) * (n : ℝ) ^ 2 = ((n : ℝ) / 12) * (ε * (n : ℝ)) := by ring
      _ ≤ (#(A \ X) : ℝ) * (ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hn6_lb.trans (Nat.cast_le.mpr hAX)) hεn_nn
      _ ≤ _ := h1.trans h2
private lemma subgraphBinomial_empty_cut_le_exp (G₀ : SimpleGraph V) (p : unitInterval)
    (X B_sub A_sub Y : Finset V) :
    (subgraphBinomial G₀ p).real
      {H : SimpleGraph V | ¬ (edgeBetween H X B_sub ∪ edgeBetween H A_sub Y).Nonempty} ≤
      Real.exp (-(p : ℝ) * (#(edgeBetween G₀ X B_sub ∪ edgeBetween G₀ A_sub Y) : ℝ)) := by
  have : Countable V := inferInstance
  let F := edgeBetween G₀ X B_sub ∪ edgeBetween G₀ A_sub Y
  have hFG : (F : Set (Sym2 V)) ⊆ G₀.edgeSet := fun _ he ↦
    (mem_union.mp (mem_coe.mp he)).elim
      (fun h ↦ (mem_edgeBetween_iff.mp h).1) (fun h ↦ (mem_edgeBetween_iff.mp h).1)
  have hpre : SimpleGraph.fromEdgeSet ⁻¹'
      {H : SimpleGraph V | ¬ (edgeBetween H X B_sub ∪ edgeBetween H A_sub Y).Nonempty} ⊆
      {E : Set (Sym2 V) | Disjoint (F : Set (Sym2 V)) E} := fun E hE ↦ by
    rw [Set.mem_ofPred_eq, Set.disjoint_left]; intro e heF heE
    have he_edge : e ∈ (SimpleGraph.fromEdgeSet E).edgeSet :=
      (edgeSet_fromEdgeSet E).symm ▸ ⟨heE, G₀.not_isDiag_of_mem_edgeSet (hFG heF)⟩
    refine hE ((mem_union.mp (mem_coe.mp heF)).elim (fun he₁ ↦ ?_) (fun he₂ ↦ ?_))
    · obtain ⟨_, u, hu, v, hv, rfl⟩ := mem_edgeBetween_iff.mp he₁
      exact ⟨s(u, v), mem_union_left _ (mem_edgeBetween_iff.mpr ⟨he_edge, u, hu, v, hv, rfl⟩)⟩
    · obtain ⟨_, u, hu, v, hv, rfl⟩ := mem_edgeBetween_iff.mp he₂
      exact ⟨s(u, v), mem_union_right _ (mem_edgeBetween_iff.mpr ⟨he_edge, u, hu, v, hv, rfl⟩)⟩
  rw [subgraphBinomial_def, measureReal_def,
    Measure.map_apply measurable_fromEdgeSet (Set.toFinite _).measurableSet, ← measureReal_def]
  refine ((measureReal_mono hpre (measure_ne_top _ _)).trans_eq
    (ProbabilityTheory.setBernoulli_real_disjoint_finset p hFG)).trans ?_
  exact (pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (one_sub_le_exp_neg (p : ℝ)) #F).trans_eq
    (by rw [← Real.exp_nat_mul]; congr 1; ring)
private lemma two_le_minDeg_processGraph_tauTwo {G₀ : SimpleGraph V} {A B : Finset V}
    {n : ℕ} {ε : ℝ} (hn4 : 4 ≤ n) (hε : 0 < ε) (hbal : IsBalancedBipartite G₀ A B n)
    (hdirac : HasBipartiteDiracMargin G₀ n ε) (σ : Equiv.Perm (edgeFin G₀)) :
    2 ≤ minDeg (processGraph G₀ σ (tauTwo G₀ σ)) := by
  classical
  rw [hasBipartiteDiracMargin_def] at hdirac
  have hA_card : #A = n := by rw [isBalancedBipartite_def] at hbal; exact hbal.2.2.1
  have hneV : Nonempty V := ⟨(card_pos.mp (show 0 < #A by omega)).choose⟩
  have hminG : 2 ≤ minDeg G₀ := by
    rw [minDeg_eq_minDegree]; obtain ⟨v, hv⟩ := G₀.exists_minimal_degree_vertex
    rw [hv, ← deg_eq_degree]; have hdv := hdirac v; have hn4_r : (4 : ℝ) ≤ (n : ℝ) := mod_cast hn4
    exact_mod_cast (Nat.cast_lt.mp (show (2 : ℝ) < (deg G₀ v : ℝ) by
      nlinarith only [hdv, hn4_r, hε])).le
  have hfull : processGraph G₀ σ (edgeCount G₀) = G₀ := by
    ext u v; rw [processGraph_def, SimpleGraph.fromEdgeSet_adj]
    refine ⟨fun ⟨⟨i, _, he⟩, _⟩ ↦ ?_, fun hadj ↦ ?_⟩
    · have hmem : (σ ((edgeFinEquiv G₀).symm i) : Sym2 V) ∈ edgeFin G₀ := Subtype.coe_prop _
      rwa [he, mem_edgeFin_iff, mem_edgeSet] at hmem
    · let e : edgeFin G₀ := ⟨s(u, v), mem_edgeFin_iff.mpr hadj⟩
      exact ⟨⟨edgeFinEquiv G₀ (σ.symm e), (edgeFinEquiv G₀ (σ.symm e)).isLt, by simp [e]⟩,
        G₀.ne_of_adj hadj⟩
  let decP : DecidablePred (fun t ↦ t ≤ edgeCount G₀ ∧ 2 ≤ minDeg (processGraph G₀ σ t)) :=
    fun a ↦ @instDecidableAnd _ _ (a.decLe _) (Classical.propDecidable _)
  rw [tauTwo_def, hittingTime_def]; split_ifs with hex
  · exact (@Nat.find_spec _ decP hex).2
  · exact (hex ⟨edgeCount G₀, le_rfl, hfull.symm ▸ hminG⟩).elim
end FiniteGraph

/-- For `ε > 0`, with high probability in `G_{τ_2}`, every balanced vertex cut `(X, Y)` with
`#X, #(A n \ X), #Y, #(B n \ Y) ≥ n / 6` has an edge in
`E_{G_{τ_2}}(X, B n \ Y) ∪ E_{G_{τ_2}}(A n \ X, Y)`. -/
theorem whp_balanced_cut_edges {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n)) {ε : ℝ} (hε : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
      let H := processGraph (G n) σ (tauTwo (G n) σ)
      ∀ X ⊆ A n, ∀ Y ⊆ B n, n / 6 ≤ #X → n / 6 ≤ #(A n \ X) → n / 6 ≤ #Y → n / 6 ≤ #(B n \ Y) →
        (edgeBetween H X (B n \ Y) ∪ edgeBetween H (A n \ X) Y).Nonempty}) := by
  let Q : ∀ n, SimpleGraph (V n) → Prop := fun n H ↦
    ∀ X ⊆ A n, ∀ Y ⊆ B n, n / 6 ≤ #X → n / 6 ≤ #(A n \ X) → n / 6 ≤ #Y → n / 6 ≤ #(B n \ Y) →
      (edgeBetween H X (B n \ Y) ∪ edgeBetween H (A n \ X) Y).Nonempty
  have heb : ∀ {n} {H₁ H₂ : SimpleGraph (V n)} {S T}, H₁ ≤ H₂ →
      edgeBetween H₁ S T ⊆ edgeBetween H₂ S T := fun h _ he ↦
    mem_edgeBetween_iff.mpr ⟨SimpleGraph.edgeSet_mono h (mem_edgeBetween_iff.mp he).1,
      (mem_edgeBetween_iff.mp he).2⟩
  have hQ_mono : ∀ n, Monotone (Q n) := fun _ _ _ h12 hQ₁ X hXA Y hYB hX hAX hY hBY ↦
    (hQ₁ X hXA Y hYB hX hAX hY hBY).mono (union_subset_union (heb h12) (heb h12))
  let mMinus : ℕ → ℕ := fun n ↦ Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (edgeCount (G n) : ℝ))
  let pMinus : ℕ → unitInterval := fun n ↦
    ⟨min ((mMinus n : ℝ) / (edgeCount (G n) : ℝ)) 1,
      Set.mem_Icc.mpr ⟨by positivity, min_le_right _ _⟩⟩
  obtain ⟨hG_pos, hmMinus_le, _⟩ :=
    eventually_edgeBounds_and_window_thresholds G A B hε hbal hdirac
  have hG_edges_lb : ∀ᶠ n : ℕ in atTop, ((1 / 2 + ε) * (n : ℝ) ^ 2) ≤ (edgeCount (G n) : ℝ) := by
    filter_upwards [hbal, hdirac] with n hbn hdn
      using (balanced_bipartite_deg_le_and_edges hbn hdn).2.1
  have hpMinus_eq : ∀ᶠ n : ℕ in atTop,
      (pMinus n : ℝ) = (mMinus n : ℝ) / (edgeCount (G n) : ℝ) := by
    filter_upwards [hG_pos, hmMinus_le] with n hpos hle
      using min_eq_left ((div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hle))
  refine whp_processGraph_tauTwo_of_monotone G pMinus mMinus Q hQ_mono hG_pos hmMinus_le hpMinus_eq
    (whp_eventually_mono G (hitting_time_window_nat G A B hε hbal hdirac)
      (Eventually.of_forall fun _ _ h ↦ h.1)) ?_
  have hprob_inst : ∀ n, IsProbabilityMeasure (subgraphBinomial (G n) (pMinus n)) := fun n ↦ by
    have : Countable (V n) := inferInstance; exact isProbabilityMeasure_subgraphBinomial (G n) _
  have hbad_zero : Tendsto (fun n ↦
      (subgraphBinomial (G n) (pMinus n)).real {H : SimpleGraph (V n) | ¬ Q n H})
      atTop (nhds 0) := by
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hlog_large : ∀ᶠ n : ℕ in atTop,
        max 2 ((24 / ε) * (Real.log 4 + 1)) ≤ Real.log (n : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hbal, hdirac, hG_edges_lb, hpMinus_eq, hlog_large,
      eventually_ge_atTop 12] with n hbn hdn hec_lb hp_eq hlog_max hn12
    have _ := hprob_inst n
    obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, edgeCount (G n) = M := ⟨_, rfl⟩
    obtain ⟨p₁, hp₁_eq⟩ : ∃ p₁ : ℝ, (pMinus n : ℝ) = p₁ := ⟨_, rfl⟩
    have hn_r : (12 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn12
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_r]
    have hlog_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_max
    have hlog_n : (24 / ε) * (Real.log 4 + 1) ≤ Real.log (n : ℝ) :=
      (le_max_right _ _).trans hlog_max
    have hp_lb : Real.log (n : ℝ) / (2 * (n : ℝ)) ≤ p₁ := by
      have hM_lb : (1 / 2) * (n : ℝ) ^ 2 ≤ (M : ℝ) := by
        rw [← hM_eq]; nlinarith only [hec_lb, hε, hn_r]
      have hM_pos : (0 : ℝ) < (M : ℝ) := by nlinarith only [hM_lb, hn_r]
      have hfl := (Nat.sub_one_lt_floor ((Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ))).le
      have hprod_ge2 : (2 : ℝ) ≤ (Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; nlinarith only [hlog_ge2, hM_lb, hn_r]
      rw [show p₁ = (mMinus n : ℝ) / (M : ℝ) by rw [← hp₁_eq, ← hM_eq, hp_eq],
        show mMinus n = Nat.floor ((Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ)) by simp [mMinus, hM_eq],
        le_div_iff₀ hM_pos]
      have hrew : Real.log (n : ℝ) / (2 * (n : ℝ)) * (M : ℝ) =
          (1 / 2) * ((Real.log (n : ℝ) / (n : ℝ)) * (M : ℝ)) := by ring
      linarith only [hfl, hprod_ge2, hrew]
    let validPairs : Finset (Finset (V n) × Finset (V n)) :=
      ((A n).powerset ×ˢ (B n).powerset).filter fun P ↦
        n / 6 ≤ #P.1 ∧ n / 6 ≤ #(A n \ P.1) ∧ n / 6 ≤ #P.2 ∧ n / 6 ≤ #(B n \ P.2)
    have hsub_union : {H : SimpleGraph (V n) | ¬ Q n H} ⊆ ⋃ P ∈ validPairs, {H |
          ¬ (edgeBetween H P.1 (B n \ P.2) ∪ edgeBetween H (A n \ P.1) P.2).Nonempty} := by
      intro H hH; rw [Set.mem_ofPred_eq] at hH; dsimp only [Q] at hH; push Not at hH
      obtain ⟨X, hXA, Y, hYB, hX, hAX, hY, hBY, hempty⟩ := hH
      exact Set.mem_biUnion (x := (X, Y)) (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powerset.mpr hXA, mem_powerset.mpr hYB⟩, hX, hAX, hY, hBY⟩)
        (not_nonempty_iff_eq_empty.mpr hempty)
    have hcard_pairs : (#validPairs : ℝ) ≤ (4 : ℝ) ^ n := by
      have hAB : #(A n) = n ∧ #(B n) = n := by rw [isBalancedBipartite_def] at hbn; exact hbn.2.2
      exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq
        (by rw [card_product, card_powerset, card_powerset, hAB.1, hAB.2, ← mul_pow]; norm_num)
    have hterm_le : ∀ P ∈ validPairs, (subgraphBinomial (G n) (pMinus n)).real {H |
          ¬ (edgeBetween H P.1 (B n \ P.2) ∪ edgeBetween H (A n \ P.1) P.2).Nonempty} ≤
        Real.exp (-((ε / 24) * (n : ℝ) * Real.log (n : ℝ))) := fun P hP ↦ by
      obtain ⟨hprod, hX, hAX, _, _⟩ := mem_filter.mp hP
      obtain ⟨hXA_p, hYB_p⟩ := mem_product.mp hprod
      have hF_lb := dense_cut_edges_card_ge hn12 hε hbn hdn
        (mem_powerset.mp hXA_p) (mem_powerset.mp hYB_p) hX hAX
      obtain ⟨cF, hcF⟩ : ∃ cF : ℝ,
          (#(edgeBetween (G n) P.1 (B n \ P.2) ∪ edgeBetween (G n) (A n \ P.1) P.2) : ℝ) = cF :=
        ⟨_, rfl⟩
      rw [hcF] at hF_lb
      have hprob := subgraphBinomial_empty_cut_le_exp (G n) (pMinus n) P.1 (B n \ P.2)
        (A n \ P.1) P.2
      rw [hp₁_eq, hcF] at hprob; refine hprob.trans (Real.exp_le_exp.mpr ?_)
      have hp₁_nn : 0 ≤ p₁ :=
        (div_nonneg (by linarith only [hlog_ge2]) (by linarith only [hn_pos])).trans hp_lb
      have hmul1 := mul_le_mul hp_lb hF_lb (by positivity) hp₁_nn
      have hsimp : (Real.log (n : ℝ) / (2 * (n : ℝ))) * ((ε / 12) * (n : ℝ) ^ 2) =
          (ε / 24) * (n : ℝ) * Real.log (n : ℝ) := by field_simp [hn_pos.ne']; ring
      linarith only [hmul1, hsimp]
    have hunion_le : (subgraphBinomial (G n) (pMinus n)).real {H : SimpleGraph (V n) | ¬ Q n H} ≤
        (4 : ℝ) ^ n * Real.exp (-((ε / 24) * (n : ℝ) * Real.log (n : ℝ))) := by
      have h1 := ((measureReal_mono hsub_union (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le validPairs _)).trans (sum_le_sum hterm_le)
      rw [sum_const, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hcard_pairs (Real.exp_nonneg _))
    refine hunion_le.trans ?_
    rw [show (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)], ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hlog_n (by positivity : 0 ≤ ε / 24)
    have h2 : (ε / 24) * ((24 / ε) * (Real.log 4 + 1)) = Real.log 4 + 1 := by field_simp [hε.ne']
    nlinarith only [h1, h2, hn_pos]
  rw [whp_def]
  have hcompl := (tendsto_const_nhds (x := (1 : ℝ))).sub hbad_zero
  rw [sub_zero] at hcompl; refine hcompl.congr' (Eventually.of_forall fun n ↦ ?_)
  have _ := hprob_inst n
  have hadd := measureReal_add_measureReal_compl (μ := subgraphBinomial (G n) (pMinus n))
    (s := {H : SimpleGraph (V n) | Q n H}) (Set.toFinite _).measurableSet
  rw [probReal_univ] at hadd
  change (subgraphBinomial (G n) (pMinus n)).real {H | Q n H} +
    (subgraphBinomial (G n) (pMinus n)).real {H | ¬ Q n H} = 1 at hadd
  linarith only [hadd]

/-- With high probability in `G_{τ_2}`, every bipartite `(n / 10, 2)`-expander `H₀ ≤ G_{τ_2}`
admits a set `T ⊆ E(G_{τ_2})` of at most `5` edges such that `H₀ ∪ T` is connected. -/
theorem exists_component_merging_edges {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε : 0 < ε) (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
      let H := processGraph (G n) σ (tauTwo (G n) σ)
      ∀ H₀ : SimpleGraph (V n), H₀ ≤ H → IsBipartiteExpander H₀ (A n) (B n) (1 / 10) n →
        ∃ T : Finset (Sym2 (V n)), T ⊆ edgeFin H ∧ #T ≤ 5 ∧
          (addEdges H₀ (T : Set (Sym2 (V n)))).Connected}) := by
  refine whp_eventually_mono G (whp_balanced_cut_edges G A B hε hbal hdirac) ?_
  filter_upwards [hbal, eventually_ge_atTop 55] with n hbn hn55 σ hcut H₀ hH₀H hexp
  exact exists_merging_edges_of_cut_edges hn55 hbn hH₀H
    (processGraph_le (G n) σ (tauTwo (G n) σ)) hexp hcut

/-! ### 5. Conditional Deduction of Lemma 3.5 (`sparse_expander_exists_of_sampled`) -/

/-- Given a spanning subgraph `G₁ ≤ G_{τ_2}` with `e(G₁) ≤ 2 ξ n log n + 2 n` that `4`-expands
subsets outside `SMALL(G_{τ_2})` of size `≤ n / 10`, with high probability `G_{τ_2}` contains a
connected `(n / 10, 2)`-expander `R` with `e(R) ≤ 3 ξ n log n`. -/
theorem sparse_expander_exists_of_sampled {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁)
    (hsampled : ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₁,
      Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        let H := processGraph (G n) σ (tauTwo (G n) σ)
        ∃ G₁ : SimpleGraph (V n), G₁ ≤ H ∧
          (edgeCount G₁ : ℝ) ≤ 2 * ξ * (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) ∧
          (∀ S ⊆ A n \ smallVertices H ξ n, (#S : ℝ) ≤ (1 / 10) * (n : ℝ) →
            4 * #S ≤ #(extNeighbors G₁ S)) ∧
          (∀ S ⊆ B n \ smallVertices H ξ n, (#S : ℝ) ≤ (1 / 10) * (n : ℝ) →
            4 * #S ≤ #(extNeighbors G₁ S))})) :
    ∃ ξ₀ > 0, ∀ ξ ∈ Set.Ioo (0 : ℝ) ξ₀,
      Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) |
        ∃ R : SimpleGraph (V n), R ≤ processGraph (G n) σ (tauTwo (G n) σ) ∧ R.Connected ∧
          IsBipartiteExpander R (A n) (B n) (1 / 10) n ∧
          (edgeCount R : ℝ) ≤ 3 * ξ * (n : ℝ) * Real.log (n : ℝ)}) := by
  obtain ⟨ξ₂, hξ₂, hsm_all⟩ := small_property G A B hε0 hbal hdirac
  refine ⟨min ξ₁ ξ₂, lt_min hξ₁ hξ₂, fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ξ := hξ.1
  have hwhp₁₂₃ := whp_inter_edgeOrder G
    (whp_inter_edgeOrder G (hsampled ξ ⟨hξ.1, hξ.2.trans_le (min_le_left _ _)⟩)
      (hsm_all ξ ⟨hξ.1, hξ.2.trans_le (min_le_right _ _)⟩))
    (exists_component_merging_edges G A B hε0 hbal hdirac)
  have hlog_ev : ∀ᶠ n : ℕ in atTop, 20 / ξ ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hrpow_ev : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ (n : ℝ) ^ ((1 + ε) / 2) :=
    ((_root_.tendsto_rpow_atTop (by linarith only [hε0] : 0 < (1 + ε) / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine whp_eventually_mono G hwhp₁₂₃ ?_
  filter_upwards [hbal, hdirac, hlog_ev, hrpow_ev, eventually_ge_atTop 55] with
    n hbn hdn hlog_n hrpow_n hn55 σ ⟨⟨⟨G₁, hG₁H, hec₁, hexp₁A, hexp₁B⟩, hsmall⟩, hmerge⟩
  let H := processGraph (G n) σ (tauTwo (G n) σ)
  let E₂ : Finset (Sym2 (V n)) :=
    (smallVertices H ξ n).biUnion fun u ↦ (edgeFin H).filter fun e ↦ u ∈ e
  let G₂ : SimpleGraph (V n) := SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 (V n)))
  have hHG : H ≤ G n := processGraph_le (G n) σ (tauTwo (G n) σ)
  have hG₂H : G₂ ≤ H := fun x y hadj ↦ by
    dsimp only [G₂] at hadj; rw [SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨_, _, he_filt⟩ := mem_biUnion.mp (mem_coe.mp hadj.1)
    exact mem_edgeFin_iff.mp (mem_filter.mp he_filt).1
  have hinc₂ : ∀ u ∈ smallVertices H ξ n, ∀ v : V n, H.Adj u v → G₂.Adj u v := by
    intro u hu v hadj; dsimp only [G₂]; rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨mem_coe.mpr (mem_biUnion.mpr ⟨u, hu,
      mem_filter.mpr ⟨mem_edgeFin_iff.mpr hadj, Sym2.mem_mk_left u v⟩⟩), H.ne_of_adj hadj⟩
  have hexpH₀ : IsBipartiteExpander (G₁ ⊔ G₂) (A n) (B n) (1 / 10) n :=
    union_small_is_bipartite_expander hbn hHG hG₁H hG₂H
      (two_le_minDeg_processGraph_tauTwo (by omega) hε0 hbn hdn σ) hsmall ⟨hexp₁A, hexp₁B⟩ hinc₂
  obtain ⟨T, hTH, hT5, hconnR⟩ := hmerge (G₁ ⊔ G₂) (sup_le hG₁H hG₂H) hexpH₀
  let R := addEdges (G₁ ⊔ G₂) (T : Set (Sym2 (V n)))
  have hRH : R ≤ H := by
    dsimp only [R]; rw [addEdges_def]; refine sup_le (sup_le hG₁H hG₂H) fun x y hxy ↦ ?_
    rw [SimpleGraph.fromEdgeSet_adj] at hxy; exact mem_edgeFin_iff.mp (hTH (mem_coe.mp hxy.1))
  have hexpR : IsBipartiteExpander R (A n) (B n) (1 / 10) n :=
    isBipartiteExpander_mono (by dsimp only [R]; rw [addEdges_def]; exact le_sup_left) hexpH₀
  have hec₂ : (edgeCount G₂ : ℝ) ≤ ξ * Real.log (n : ℝ) * (n : ℝ) ^ ((1 - ε) / 2) := by
    have hbiU : (#E₂ : ℝ) ≤ ∑ u ∈ smallVertices H ξ n, (deg H u : ℝ) := by
      exact_mod_cast card_biUnion_le.trans (sum_le_sum fun u _ ↦ card_incidentFilter_le_deg H u)
    have hsum_sm : ∑ u ∈ smallVertices H ξ n, (deg H u : ℝ) ≤
        (#(smallVertices H ξ n) : ℝ) * (ξ * Real.log (n : ℝ)) :=
      (sum_le_sum fun _ hu ↦ mem_smallVertices_iff.mp hu).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    have hlog_nn : 0 ≤ ξ * Real.log (n : ℝ) :=
      mul_nonneg hξ_pos.le ((show (0 : ℝ) ≤ 20 / ξ by positivity).trans hlog_n)
    exact ((((Nat.cast_le.mpr (edgeCount_fromEdgeSet_le E₂)).trans hbiU).trans hsum_sm).trans
      (mul_le_mul_of_nonneg_right hsmall.2.1 hlog_nn)).trans_eq (by ring)
  have hecR_sum : (edgeCount R : ℝ) ≤ (edgeCount G₁ : ℝ) + (edgeCount G₂ : ℝ) + 5 := by
    exact_mod_cast (by dsimp only [R]; rw [addEdges_def]; exact
      (edgeCount_sup_le _ _).trans (Nat.add_le_add (edgeCount_sup_le G₁ G₂)
        ((edgeCount_fromEdgeSet_le T).trans hT5)))
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_ge1]
  have hξlog_ge20 : 20 ≤ ξ * Real.log (n : ℝ) :=
    (mul_div_cancel₀ 20 hξ_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlog_n hξ_pos.le)
  have hrpow_bound : 4 * (n : ℝ) ^ ((1 - ε) / 2) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right hrpow_n (Real.rpow_nonneg hn_pos.le _)).trans_eq
      (by rw [← Real.rpow_add hn_pos, show (1 + ε) / 2 + (1 - ε) / 2 = 1 by ring, Real.rpow_one])
  obtain ⟨cR, hcR⟩ : ∃ cR : ℝ, (edgeCount R : ℝ) = cR := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, (edgeCount G₁ : ℝ) = c₁ := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, (edgeCount G₂ : ℝ) = c₂ := ⟨_, rfl⟩
  obtain ⟨rsm, hrsm⟩ : ∃ rsm : ℝ, (n : ℝ) ^ ((1 - ε) / 2) = rsm := ⟨_, rfl⟩
  rw [hcR, hc₁, hc₂] at hecR_sum; rw [hc₁] at hec₁; rw [hc₂, hrsm] at hec₂
  rw [hrsm] at hrpow_bound; refine ⟨R, hRH, hconnR, hexpR, ?_⟩
  rw [hcR]; nlinarith only [hecR_sum, hec₁, hec₂, hn_ge1, hξlog_ge20, hrpow_bound]

end Papers.arxiv_2606_11992
