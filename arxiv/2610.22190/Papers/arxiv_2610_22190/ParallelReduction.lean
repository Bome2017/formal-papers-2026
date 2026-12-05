module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Connectivity Bounds for GHZ Graphs", arXiv:2610.22190 (v1),
   https://arxiv.org/abs/2610.22190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2610_22190.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Matching.Basic

/-!
# Contributing Edges, Parallel-Edge Reduction, and Degree Bounds

This module formalizes contributing edges, the parallel-edge reduction for GHZ multigraphs, and
the elementary degree observations (`obs:contri_edges`, `min_degree_bound`, and
`obs:hat_min_degree`) from L. Sunil Chandran and Rishikesh Gajjala, "Connectivity Bounds for GHZ
Graphs" (arXiv:2610.22190v1).

## Main declarations

* Contributing edges:
  `IsContributingEdge`, `isContributingEdge_def`,
  `isContributingEdge_iff_inducedColoringWeight_ne_zero`, `exists_isContributingEdge_of_feasible`.
* Parallel-edge reduction:
  `bundleWeight`, `bundleWeight_def`, `parallelReduceGraph`, `parallelReduceGraph_def`,
  `parallelReduceColor`, `parallelReduceColor_def`, `parallelReduceWeight`,
  `parallelReduceWeight_def`, `parallelReduceGraph_loopless`,
  `parallelReduceGraph_finite_edges`, `parallelReduceGraph_unique_color`,
  `parallelReduce_coloringWeight_eq`, `parallelReduce_isGhzGraph`,
  `parallelReduce_ghzDimension`, `parallelReduce_neighborDegree_le`,
  `parallelReduce_maxNeighborDegree_le`, `parallelReduce_minNeighborDegree_le`.
* Degree and parallel-edge observations:
  `not_isContributingEdge_of_parallel_diff_color`, `matchingIndex_le_minNeighborDegree`,
  `obs_hat_min_degree`.

All proofs use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_22190

open Set Finset
open scoped Graph

universe u v

/-! ### 1. Contributing Edges -/

section ContributingEdges

variable {V : Type u} {E : Type v}

/-- An edge `e ∈ E(G)` is contributing in `(G, c, w)` if the sum of weights of monochromatic
perfect matchings of color `c e` containing `e` is nonzero. -/
def IsContributingEdge (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (e : E) : Prop :=
  ∃ he : e ∈ E(G),
    (∑ M ∈ (Set.toFinite {M ∈ G.matchingsOfColoring c (fun _ ↦ c e) |
      (⟨e, he⟩ : E(G)) ∈ M}).toFinset, G.matchingWeight w M) ≠ 0

/-- Definitional unfolding of `IsContributingEdge`. -/
theorem isContributingEdge_def (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (e : E) :
    IsContributingEdge G c w e ↔
      ∃ he : e ∈ E(G),
        (∑ M ∈ (Set.toFinite {M ∈ G.matchingsOfColoring c (fun _ ↦ c e) |
          (⟨e, he⟩ : E(G)) ∈ M}).toFinset, G.matchingWeight w M) ≠ 0 := by
  rfl

/-- Every contributing edge belongs to `E(G)`. -/
theorem IsContributingEdge.edge_mem {G : Graph V E} [Finite E(G)] {c : E → ℕ} {w : E → ℂ}
    {e : E} (h : IsContributingEdge G c w e) : e ∈ E(G) :=
  h.1

private theorem matchingsOfColoring_insert_eq {G : Graph V E} (c : E → ℕ) {e : E}
    {u v : V} (huv : u ≠ v) (hlink : G.IsLink e u v) :
    let e' : E(G) := ⟨e, hlink.edge_mem⟩
    let i := c e
    let S' := V(G) \ {u, v}
    let ι := Set.inclusion (G.induce_le (Set.sdiff_subset (s := V(G)) (t := {u, v}))).edgeSet_mono
    (fun M' : Set E(G.induce S') ↦ insert e' (ι '' M')) ''
        (G.induce S').matchingsOfColoring c (fun _ ↦ i) =
      {M ∈ G.matchingsOfColoring c (fun _ ↦ i) | e' ∈ M} := by
  classical
  intro e' i S' ι
  have hS' : S' ⊆ V(G) := Set.sdiff_subset
  ext M
  refine ⟨?_, fun ⟨hM, heM⟩ ↦ ?_⟩
  · rintro ⟨M', hM', rfl⟩
    rw [Graph.mem_matchingsOfColoring_iff] at hM'
    have hI' : G.IsMatching (ι '' M') :=
      (Graph.isPerfectMatching_def.1 hM'.1).1.image_inclusion (G.induce_le hS')
    have hnot_inc_u : ∀ f ∈ ι '' M', ¬ G.Inc f.1 u := by
      rintro _ ⟨f, _, rfl⟩ ⟨y, hy⟩
      obtain ⟨a, b, hab, haS, hbS⟩ := (Graph.edgeSet_induce G S').subset f.2
      rcases hy.left_eq_or_eq hab with rfl | rfl
      · exact haS.2 (Or.inl rfl)
      · exact hbS.2 (Or.inl rfl)
    have hnot_inc_v : ∀ f ∈ ι '' M', ¬ G.Inc f.1 v := by
      rintro _ ⟨f, _, rfl⟩ ⟨y, hy⟩
      obtain ⟨a, b, hab, haS, hbS⟩ := (Graph.edgeSet_induce G S').subset f.2
      rcases hy.left_eq_or_eq hab with rfl | rfl
      · exact haS.2 (Or.inr rfl)
      · exact hbS.2 (Or.inr rfl)
    have hM_match : G.IsMatching (insert e' (ι '' M')) := by
      rw [Graph.isMatching_def]
      refine ⟨fun f hf x hx ↦ ?_, fun f hf g hg hfg x ⟨hfx, hgx⟩ ↦ ?_⟩
      · rcases Set.mem_insert_iff.1 hf with rfl | hf'
        · rcases hlink.left_eq_or_eq hx with rfl | rfl <;>
            exact huv (hlink.right_unique hx).symm
        · exact (Graph.isMatching_def.1 hI').1 f hf' x hx
      · rcases Set.mem_insert_iff.1 hf with rfl | hf' <;>
          rcases Set.mem_insert_iff.1 hg with rfl | hg'
        · exact (hfg rfl).elim
        · rcases hfx.eq_or_eq_of_isLink hlink with rfl | rfl
          · exact hnot_inc_u g hg' hgx
          · exact hnot_inc_v g hg' hgx
        · rcases hgx.eq_or_eq_of_isLink hlink with rfl | rfl
          · exact hnot_inc_u f hf' hfx
          · exact hnot_inc_v f hf' hfx
        · exact (Graph.isMatching_def.1 hI').2 f hf' g hg' hfg x ⟨hfx, hgx⟩
    have hcov (x : V(G)) :
        ∃ f ∈ insert e' (ι '' M'), G.Inc f.1 x.1 ∧ c f.1 = i := by
      by_cases hxu : x.1 = u
      · exact ⟨e', Set.mem_insert _ _, hxu ▸ hlink.inc_left, rfl⟩
      · by_cases hxv : x.1 = v
        · exact ⟨e', Set.mem_insert _ _, hxv ▸ hlink.inc_right, rfl⟩
        · have hxS : x.1 ∈ S' := ⟨x.2, fun h ↦ h.elim hxu hxv⟩
          obtain ⟨f, hfM', ⟨y, hy⟩, hfc⟩ := hM'.2 ⟨x.1, hxS⟩
          exact ⟨ι f, Set.mem_insert_of_mem _ ⟨f, hfM', rfl⟩, ⟨y, hy.1⟩, hfc⟩
    refine ⟨(Graph.mem_matchingsOfColoring_iff _ _ _ _).2
      ⟨Graph.isPerfectMatching_def.2 ⟨hM_match, fun x ↦
        let ⟨f, hf, hfx, _⟩ := hcov x; ⟨f, hf, hfx⟩⟩, hcov⟩,
      Set.mem_insert _ _⟩
  · have hM' := (Graph.mem_matchingsOfColoring_iff _ _ _ _).1 hM
    have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
    let M' : Set E(G.induce S') := {f | ι f ∈ M}
    have hf_in_S' {f : E(G)} (hfM : f ∈ M) (hfe : f ≠ e') : f.1 ∈ E(G.induce S') := by
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet f.2
      have hxS : x ∈ S' := ⟨hxy.left_mem, fun h ↦ by
        rcases h with rfl | rfl
        · exact hfe (hmatch.eq_of_inc hfM heM hxy.inc_left hlink.inc_left)
        · exact hfe (hmatch.eq_of_inc hfM heM hxy.inc_left hlink.inc_right)⟩
      have hyS : y ∈ S' := ⟨hxy.right_mem, fun h ↦ by
        rcases h with rfl | rfl
        · exact hfe (hmatch.eq_of_inc hfM heM hxy.inc_right hlink.inc_left)
        · exact hfe (hmatch.eq_of_inc hfM heM hxy.inc_right hlink.inc_right)⟩
      exact (Graph.edgeSet_induce G S').symm ▸ ⟨x, y, hxy, hxS, hyS⟩
    have hM'_mem : M' ∈ (G.induce S').matchingsOfColoring c (fun _ ↦ i) := by
      have hcov' (x : V(G.induce S')) :
          ∃ f ∈ M', (G.induce S').Inc f.1 x.1 ∧ c f.1 = i := by
        obtain ⟨f, hfM, ⟨y, hy⟩, hfc⟩ := hM'.2 ⟨x.1, hS' x.2⟩
        have hfe : f ≠ e' := by
          rintro rfl
          rcases hy.left_eq_or_eq hlink with h | h
          · exact x.2.2 (Or.inl h)
          · exact x.2.2 (Or.inr h)
        have hfS := hf_in_S' hfM hfe
        obtain ⟨a, b, hab, haS, hbS⟩ := (Graph.edgeSet_induce G S').subset hfS
        have hyS : y ∈ S' := (hy.symm.left_eq_or_eq hab).elim (· ▸ haS) (· ▸ hbS)
        exact ⟨⟨f.1, hfS⟩, hfM, ⟨y, hy, x.2, hyS⟩, hfc⟩
      rw [Graph.mem_matchingsOfColoring_iff]
      refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun x ↦
        let ⟨f, hf, hfx, _⟩ := hcov' x; ⟨f, hf, hfx⟩⟩, hcov'⟩
      · intro f hf x hx; exact hmatch.not_isLoopAt hf x hx.1
      · intro f hf g hg hfg x ⟨hfx, hgx⟩
        exact hfg (Set.inclusion_injective _ (hmatch.eq_of_inc hf hg
          (Graph.Inc.mono (G.induce_le hS') hfx) (Graph.Inc.mono (G.induce_le hS') hgx)))
    refine ⟨M', hM'_mem, ?_⟩
    ext f
    refine ⟨fun hf ↦ ?_, fun hfM ↦ ?_⟩
    · rcases Set.mem_insert_iff.1 hf with rfl | ⟨g, hg, rfl⟩
      · exact heM
      · exact hg
    · by_cases hfe : f = e'
      · exact hfe ▸ Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨⟨f.1, hf_in_S' hfM hfe⟩, hfM, rfl⟩

/-- When `G` is loopless and `e` links `u` and `v`, `e` is contributing iff
`w e * inducedColoringWeight G c w (V(G) \ {u, v}) (c e) ≠ 0`. -/
theorem isContributingEdge_iff_inducedColoringWeight_ne_zero (G : Graph V E) [G.Loopless]
    [Finite E(G)] (c : E → ℕ) (w : E → ℂ) {e : E} {u v : V} (hlink : G.IsLink e u v) :
    IsContributingEdge G c w e ↔
      w e * inducedColoringWeight G c w (V(G) \ {u, v}) (c e) ≠ 0 := by
  classical
  have huv : u ≠ v := hlink.ne
  have he : e ∈ E(G) := hlink.edge_mem
  let e' : E(G) := ⟨e, he⟩
  let i := c e
  let S' := V(G) \ {u, v}
  have hS' : S' ⊆ V(G) := Set.sdiff_subset
  let ι := Set.inclusion (G.induce_le hS').edgeSet_mono
  have := finite_edgeSet_induce G S'
  have himg := matchingsOfColoring_insert_eq c huv hlink
  have hnot_mem : ∀ M' : Set E(G.induce S'), e' ∉ ι '' M' := by
    rintro M' ⟨f, -, hf⟩
    obtain ⟨a, b, hab, haS, hbS⟩ := (Graph.edgeSet_induce G S').subset f.2
    have hfe : f.1 = e := congrArg Subtype.val hf
    have hae : G.IsLink e a b := hfe ▸ hab
    rcases hlink.left_eq_or_eq hae with rfl | rfl
    · exact haS.2 (Or.inl rfl)
    · exact hbS.2 (Or.inl rfl)
  have hinj : Function.Injective (fun M' : Set E(G.induce S') ↦ insert e' (ι '' M')) := by
    intro M₁ M₂ heq
    have h1 : ι '' M₁ = (insert e' (ι '' M₁)) \ {e'} :=
      (Set.insert_sdiff_self_of_notMem (hnot_mem M₁)).symm
    have h2 : ι '' M₂ = (insert e' (ι '' M₂)) \ {e'} :=
      (Set.insert_sdiff_self_of_notMem (hnot_mem M₂)).symm
    have h12 : (insert e' (ι '' M₁)) \ {e'} = (insert e' (ι '' M₂)) \ {e'} :=
      congrArg (· \ {e'}) heq
    exact (Set.inclusion_injective _).image_injective (h1.trans (h12.trans h2.symm))
  have hsum : (∑ M ∈ (Set.toFinite {M ∈ G.matchingsOfColoring c (fun _ ↦ i) |
      e' ∈ M}).toFinset, G.matchingWeight w M) =
      w e * inducedColoringWeight G c w S' i := by
    have hfin : (Set.toFinite {M ∈ G.matchingsOfColoring c (fun _ ↦ i) | e' ∈ M}).toFinset =
        (Set.toFinite ((G.induce S').matchingsOfColoring c (fun _ ↦ i))).toFinset.image
          (fun M' ↦ insert e' (ι '' M')) := by
      ext M
      simp only [Set.Finite.mem_toFinset, Finset.mem_image]
      exact (Set.ext_iff.1 himg M).symm
    rw [inducedColoringWeight_def, Graph.coloringWeight_def, hfin,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun M' _ ↦ ?_
    rw [G.matchingWeight_insert w (hnot_mem M'), Graph.matchingWeight_def, Graph.matchingWeight_def]
    have hfinM : (Set.toFinite (ι '' M')).toFinset = (Set.toFinite M').toFinset.image ι := by
      ext f; simp
    rw [hfinM, Finset.prod_image (fun _ _ _ _ h ↦ Set.inclusion_injective _ h)]
  rw [isContributingEdge_def]
  exact ⟨fun ⟨he', hne⟩ ↦ by rwa [Subsingleton.elim he' he, hsum] at hne,
    fun hne ↦ ⟨he, by rwa [hsum]⟩⟩

/-- In a finite GHZ graph `(G, c, w)`, for every feasible monochromatic color `i` and every
vertex `v ∈ V(G)`, there exists a contributing edge `e ∈ E(G)` of color `i` incident to `v`. -/
theorem exists_isContributingEdge_of_feasible (G : Graph V E) [Finite E(G)]
    {c : E → ℕ} {w : E → ℂ} (hghz : G.IsGhzGraph c w) {i : ℕ}
    (hfeas : (G.matchingsOfColoring c (fun _ ↦ i)).Nonempty) {v : V} (hv : v ∈ V(G)) :
    ∃ e ∈ E(G), G.Inc e v ∧ c e = i ∧ IsContributingEdge G c w e := by
  classical
  have hcw1 : G.coloringWeight c w (fun _ ↦ i) = 1 :=
    hghz.monochromatic_weight_eq_one hfeas (Graph.isMonochromaticColoring_const _ i)
  have hcw_ne : G.coloringWeight c w (fun _ ↦ i) ≠ 0 := hcw1 ▸ one_ne_zero
  let S : Finset (Set E(G)) := (Set.toFinite (G.matchingsOfColoring c (fun _ ↦ i))).toFinset
  let T : Finset E(G) := (Set.toFinite {e : E(G) | G.Inc e.1 v ∧ c e.1 = i}).toFinset
  have hmap : ∀ M ∈ S, ∃ e ∈ T, e ∈ M := by
    intro M hM
    have hM' := (G.mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1
      ((Set.Finite.mem_toFinset _).1 hM)
    obtain ⟨e, heM, hev, hec⟩ := hM'.2 ⟨v, hv⟩
    exact ⟨e, (Set.Finite.mem_toFinset _).2 ⟨hev, hec⟩, heM⟩
  have huniq : ∀ M ∈ S, ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ∈ M → e₂ ∈ M → e₁ = e₂ := by
    intro M hM e₁ he₁ e₂ he₂ h1 h2
    have hpm := ((G.mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1
      ((Set.Finite.mem_toFinset _).1 hM)).1
    exact (Graph.isPerfectMatching_def.1 hpm).1.eq_of_inc h1 h2
      ((Set.Finite.mem_toFinset _).1 he₁).1 ((Set.Finite.mem_toFinset _).1 he₂).1
  have hpart : S = T.biUnion (fun e ↦ {M ∈ S | e ∈ M}) := by
    ext M
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hM ↦ let ⟨e, heT, heM⟩ := hmap M hM; ⟨e, heT, hM, heM⟩,
      fun ⟨_, _, hM, _⟩ ↦ hM⟩
  have hdisj : Set.PairwiseDisjoint (T : Set E(G)) (fun e ↦ {M ∈ S | e ∈ M}) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro M h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (huniq M h1.1 e₁ he₁ e₂ he₂ h1.2 h2.2)
  have hsum : G.coloringWeight c w (fun _ ↦ i) =
      ∑ e ∈ T, ∑ M ∈ {M ∈ S | e ∈ M}, G.matchingWeight w M := by
    rw [Graph.coloringWeight_def]
    change ∑ M ∈ S, G.matchingWeight w M = _
    conv_lhs => rw [hpart]
    exact Finset.sum_biUnion hdisj
  rw [hsum] at hcw_ne
  obtain ⟨e, heT, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcw_ne
  obtain ⟨hev, hec⟩ := (Set.Finite.mem_toFinset _).1 heT
  refine ⟨e.1, e.2, hev, hec, e.2, ?_⟩
  have hfil : (Set.toFinite {M ∈ G.matchingsOfColoring c (fun _ ↦ c e.1) | e ∈ M}).toFinset =
      {M ∈ S | e ∈ M} := by
    ext M
    simp only [Set.Finite.mem_toFinset, Set.mem_sep_iff, Finset.mem_filter, S]
    rw [hec]
  rwa [hfil]

end ContributingEdges

/-! ### 2. Parallel-Edge Reduction -/

section ParallelReduction

variable {V : Type u} {E : Type v}

/-- The total weight of all edges of color `i` linking the unordered vertex pair `p` in `G`. -/
noncomputable def bundleWeight (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (p : Sym2 V) (i : ℕ) : ℂ :=
  ∑ e ∈ ((Set.toFinite E(G)).subset
    (fun (_ : E) (h : _ ∈ {e ∈ E(G) | ∃ u v, p = s(u, v) ∧ G.IsLink e u v ∧ c e = i}) ↦
      h.1)).toFinset, w e

/-- Definitional unfolding of `bundleWeight`. -/
theorem bundleWeight_def (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (p : Sym2 V) (i : ℕ) :
    bundleWeight G c w p i =
      ∑ e ∈ ((Set.toFinite E(G)).subset
        (fun (_ : E) (h : _ ∈ {e ∈ E(G) | ∃ u v, p = s(u, v) ∧ G.IsLink e u v ∧ c e = i}) ↦
          h.1)).toFinset, w e := by
  rfl

private theorem bundleWeight_eq_sum_pair (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (u v : V) (i : ℕ) :
    bundleWeight G c w s(u, v) i =
      ∑ e ∈ ((Set.toFinite E(G)).subset
        (fun (_ : E) (h : _ ∈ {e : E | G.IsLink e u v ∧ c e = i}) ↦
          h.1.edge_mem)).toFinset, w e := by
  classical
  rw [bundleWeight_def]
  congr 1
  ext e
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, x, y, hp, hxy, hc⟩ ↦ ⟨?_, hc⟩, fun ⟨huv, hc⟩ ↦ ⟨huv.edge_mem, u, v, rfl, huv, hc⟩⟩
  rcases Sym2.eq_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxy
  · exact hxy.symm

/-- The parallel-edge-reduced multigraph on `V(G)` with edge type `Sym2 V × ℕ`, keeping one edge
`(s(x, y), i)` for each pair of distinct vertices `x, y ∈ V(G)` and each color `i` whose bundle
weight in `(G, c, w)` is nonzero. -/
@[expose]
noncomputable def parallelReduceGraph (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ) :
    Graph V (Sym2 V × ℕ) where
  vertexSet := V(G)
  IsLink e x y :=
    x ∈ V(G) ∧ y ∈ V(G) ∧ x ≠ y ∧ e.1 = s(x, y) ∧ bundleWeight G c w e.1 e.2 ≠ 0
  edgeSet :=
    {e : Sym2 V × ℕ | ∃ x y, x ∈ V(G) ∧ y ∈ V(G) ∧ x ≠ y ∧ e.1 = s(x, y) ∧
      bundleWeight G c w e.1 e.2 ≠ 0}
  isLink_symm _ _ := ⟨fun _ _ h ↦
    ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.trans Sym2.eq_swap, h.2.2.2.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ x y v w' h1 h2 := by
    have hxy : s(x, y) = s(v, w') := h1.2.2.2.1.symm.trans h2.2.2.2.1
    rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink _ := Iff.rfl

/-- Definitional unfolding of `parallelReduceGraph`. -/
theorem parallelReduceGraph_def (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ) :
    parallelReduceGraph G c w =
      { vertexSet := V(G)
        IsLink := fun e x y ↦
          x ∈ V(G) ∧ y ∈ V(G) ∧ x ≠ y ∧ e.1 = s(x, y) ∧ bundleWeight G c w e.1 e.2 ≠ 0
        edgeSet := {e : Sym2 V × ℕ | ∃ x y, x ∈ V(G) ∧ y ∈ V(G) ∧ x ≠ y ∧ e.1 = s(x, y) ∧
          bundleWeight G c w e.1 e.2 ≠ 0}
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦
          ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.trans Sym2.eq_swap, h.2.2.2.2⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun _ x y v w' h1 h2 ↦ by
          have hxy : s(x, y) = s(v, w') := h1.2.2.2.1.symm.trans h2.2.2.2.1
          rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        edge_mem_iff_exists_isLink := fun _ ↦ Iff.rfl } := by
  rfl

/-- The vertex set of `parallelReduceGraph G c w` is `V(G)`. -/
@[simp]
theorem vertexSet_parallelReduceGraph (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ) :
    V(parallelReduceGraph G c w) = V(G) := by
  rfl

/-- Link characterization in `parallelReduceGraph G c w`. -/
@[simp]
theorem parallelReduceGraph_isLink (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (e : Sym2 V × ℕ) (x y : V) :
    (parallelReduceGraph G c w).IsLink e x y ↔
      x ∈ V(G) ∧ y ∈ V(G) ∧ x ≠ y ∧ e.1 = s(x, y) ∧ bundleWeight G c w e.1 e.2 ≠ 0 := by
  rfl

/-- The edge coloring on `parallelReduceGraph G c w`. -/
def parallelReduceColor : Sym2 V × ℕ → ℕ := Prod.snd

/-- Definitional unfolding of `parallelReduceColor`. -/
theorem parallelReduceColor_def : (parallelReduceColor : Sym2 V × ℕ → ℕ) = Prod.snd := by
  rfl

/-- Evaluation of `parallelReduceColor`. -/
@[simp]
theorem parallelReduceColor_apply (e : Sym2 V × ℕ) : parallelReduceColor e = e.2 := by
  rfl

/-- The edge weight function on `parallelReduceGraph G c w`. -/
noncomputable def parallelReduceWeight (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ) :
    Sym2 V × ℕ → ℂ :=
  fun e ↦ bundleWeight G c w e.1 e.2

/-- Definitional unfolding of `parallelReduceWeight`. -/
theorem parallelReduceWeight_def (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ) :
    parallelReduceWeight G c w = fun e ↦ bundleWeight G c w e.1 e.2 := by
  rfl

/-- Evaluation of `parallelReduceWeight`. -/
@[simp]
theorem parallelReduceWeight_apply (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (e : Sym2 V × ℕ) :
    parallelReduceWeight G c w e = bundleWeight G c w e.1 e.2 := by
  rfl

/-- `parallelReduceGraph G c w` is loopless. -/
instance parallelReduceGraph_loopless (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ) :
    (parallelReduceGraph G c w).Loopless :=
  ⟨fun _ _ h ↦ h.2.2.1 rfl⟩

/-- `parallelReduceGraph G c w` has finitely many vertices when `G` does. -/
instance parallelReduceGraph_finite_vertices (G : Graph V E) [Finite V(G)] [Finite E(G)]
    (c : E → ℕ) (w : E → ℂ) :
    Finite V(parallelReduceGraph G c w) :=
  ‹Finite V(G)›

/-- `parallelReduceGraph G c w` has finitely many edges. -/
instance parallelReduceGraph_finite_edges (G : Graph V E) [Finite E(G)]
    (c : E → ℕ) (w : E → ℂ) :
    Finite E(parallelReduceGraph G c w) := by
  classical
  let f : E(G) → Sym2 V × ℕ := fun e ↦
    let x := Classical.choose (G.exists_isLink_of_mem_edgeSet e.2)
    let y := Classical.choose (Classical.choose_spec (G.exists_isLink_of_mem_edgeSet e.2))
    (s(x, y), c e.1)
  have hsub : E(parallelReduceGraph G c w) ⊆ f '' Set.univ := by
    rintro ⟨p, i⟩ ⟨x, y, _, _, _, rfl, hbw⟩
    rw [bundleWeight_eq_sum_pair] at hbw
    obtain ⟨e, he, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbw
    obtain ⟨hlink, hce⟩ := (Set.Finite.mem_toFinset _).1 he
    refine ⟨⟨e, hlink.edge_mem⟩, trivial, ?_⟩
    have hspec := Classical.choose_spec (Classical.choose_spec
      (G.exists_isLink_of_mem_edgeSet hlink.edge_mem))
    exact Prod.ext (hspec.isLink_iff_sym2_eq.1 hlink) hce
  exact (Set.Finite.image f (Set.finite_univ (α := E(G))) |>.subset hsub).to_subtype

/-- `parallelReduceGraph G c w` has at most one edge of each color between any two vertices. -/
theorem parallelReduceGraph_unique_color (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    {e₁ e₂ : Sym2 V × ℕ} {x y : V}
    (h1 : (parallelReduceGraph G c w).IsLink e₁ x y)
    (h2 : (parallelReduceGraph G c w).IsLink e₂ x y)
    (hc : parallelReduceColor e₁ = parallelReduceColor e₂) :
    e₁ = e₂ :=
  Prod.ext (h1.2.2.2.1.trans h2.2.2.2.1.symm) hc

private noncomputable def edgePair {F : Type*} (K : Graph V F) (e : E(K)) : Sym2 V :=
  let x := Classical.choose (K.exists_isLink_of_mem_edgeSet e.2)
  let y := Classical.choose (Classical.choose_spec (K.exists_isLink_of_mem_edgeSet e.2))
  s(x, y)

private theorem edgePair_eq_iff {F : Type*} (K : Graph V F) (e : E(K)) (x y : V) :
    edgePair K e = s(x, y) ↔ K.IsLink e.1 x y := by
  have hspec := Classical.choose_spec (Classical.choose_spec
    (K.exists_isLink_of_mem_edgeSet e.2))
  exact (hspec.isLink_iff_sym2_eq).symm

private theorem mem_edgePair_iff {F : Type*} (K : Graph V F) (e : E(K)) (x : V) :
    x ∈ edgePair K e ↔ K.Inc e.1 x := by
  have hspec := Classical.choose_spec (Classical.choose_spec
    (K.exists_isLink_of_mem_edgeSet e.2))
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact hspec.inc_left
    · exact hspec.inc_right
  · rw [(edgePair_eq_iff K e x y).2 hy]
    exact Sym2.mem_mk_left x y

private noncomputable def pairSet {F : Type*} (K : Graph V F) [Finite E(K)]
    (M : Set E(K)) : Finset (Sym2 V) := by
  classical
  exact (Set.toFinite M).toFinset.image (edgePair K)

private theorem mem_pairSet_iff {F : Type*} (K : Graph V F) [Finite E(K)]
    (M : Set E(K)) (p : Sym2 V) :
    p ∈ pairSet K M ↔ ∃ e ∈ M, edgePair K e = p := by
  classical
  simp [pairSet]

private def ValidPairing (G : Graph V E) (vc : V(G) → ℕ) (P : Finset (Sym2 V)) : Prop :=
  (∀ p ∈ P, ∃ x y, ∃ (hx : x ∈ V(G)) (hy : y ∈ V(G)),
    x ≠ y ∧ p = s(x, y) ∧ vc ⟨x, hx⟩ = vc ⟨y, hy⟩) ∧
  (∀ v : V(G), ∃! p ∈ P, v.1 ∈ p)

private noncomputable def pairingColor {G : Graph V E} (vc : V(G) → ℕ) (p : Sym2 V) : ℕ := by
  classical
  exact if h : ∃ x : V(G), x.1 ∈ p then vc (Classical.choose h) else 0

private theorem pairingColor_eq {G : Graph V E} {vc : V(G) → ℕ}
    {P : Finset (Sym2 V)} (hP : ValidPairing G vc P) {p : Sym2 V} (hp : p ∈ P)
    (v : V(G)) (hvp : v.1 ∈ p) :
    pairingColor vc p = vc v := by
  classical
  have hex : ∃ y : V(G), y.1 ∈ p := ⟨v, hvp⟩
  rw [pairingColor, dite_eq_left hex]
  set y := Classical.choose hex
  have hyp : y.1 ∈ p := Classical.choose_spec hex
  obtain ⟨a, b, ha, hb, _, rfl, hab_col⟩ := hP.1 p hp
  have hv_eq : vc v = vc ⟨a, ha⟩ := by
    rcases Sym2.mem_iff.1 hvp with h | h
    · exact congrArg vc (Subtype.ext h)
    · exact (congrArg vc (Subtype.ext h)).trans hab_col.symm
  have hy_eq : vc y = vc ⟨a, ha⟩ := by
    rcases Sym2.mem_iff.1 hyp with h | h
    · exact congrArg vc (Subtype.ext h)
    · exact (congrArg vc (Subtype.ext h)).trans hab_col.symm
  exact hy_eq.trans hv_eq.symm

private theorem validPairing_of_mem_matchingsOfColoring {F : Type*} (K : Graph V F) [Finite E(K)]
    (col : F → ℕ) (vc : V(K) → ℕ) {M : Set E(K)} (hM : M ∈ K.matchingsOfColoring col vc) :
    (∀ p ∈ pairSet K M, ∃ x y, ∃ (hx : x ∈ V(K)) (hy : y ∈ V(K)),
      x ≠ y ∧ p = s(x, y) ∧ vc ⟨x, hx⟩ = vc ⟨y, hy⟩) ∧
    (∀ v : V(K), ∃! p ∈ pairSet K M, v.1 ∈ p) := by
  obtain ⟨hpm, hcov⟩ := (K.mem_matchingsOfColoring_iff col vc M).1 hM
  have hmatch := (Graph.isPerfectMatching_def.1 hpm).1
  refine ⟨fun p hp ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨e, heM, rfl⟩ := (mem_pairSet_iff K M p).1 hp
    obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet e.2
    have hne : x ≠ y := fun h ↦ hmatch.not_isLoopAt heM x (h ▸ hxy)
    obtain ⟨ex, hexM, hex_inc, hex_col⟩ := hcov ⟨x, hxy.left_mem⟩
    obtain ⟨ey, heyM, hey_inc, hey_col⟩ := hcov ⟨y, hxy.right_mem⟩
    have hx_eq : e = ex := hmatch.eq_of_inc heM hexM hxy.inc_left hex_inc
    have hy_eq : e = ey := hmatch.eq_of_inc heM heyM hxy.inc_right hey_inc
    have hcx : col e.1 = vc ⟨x, hxy.left_mem⟩ :=
      (congrArg (fun g : E(K) ↦ col g.1) hx_eq).trans hex_col
    have hcy : col e.1 = vc ⟨y, hxy.right_mem⟩ :=
      (congrArg (fun g : E(K) ↦ col g.1) hy_eq).trans hey_col
    exact ⟨x, y, hxy.left_mem, hxy.right_mem, hne, (edgePair_eq_iff K e x y).2 hxy,
      hcx.symm.trans hcy⟩
  · obtain ⟨e, heM, hev, _⟩ := hcov v
    refine ⟨edgePair K e, ⟨(mem_pairSet_iff K M _).2 ⟨e, heM, rfl⟩,
      (mem_edgePair_iff K e v.1).2 hev⟩, fun q ⟨hqP, hvq⟩ ↦ ?_⟩
    obtain ⟨f, hfM, rfl⟩ := (mem_pairSet_iff K M q).1 hqP
    have hfv : K.Inc f.1 v.1 := (mem_edgePair_iff K f v.1).1 hvq
    exact congrArg (edgePair K) (hmatch.eq_of_inc hfM heM hfv hev)

private theorem edgePair_injOn_of_mem_matchings {F : Type*} (K : Graph V F)
    (col : F → ℕ) (vc : V(K) → ℕ) {M : Set E(K)} (hM : M ∈ K.matchingsOfColoring col vc) :
    Set.InjOn (edgePair K) M := by
  intro e₁ he₁ e₂ he₂ heq
  obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet e₁.2
  have hxy₂ : K.IsLink e₂.1 x y :=
    (edgePair_eq_iff K e₂ x y).1 (heq.symm.trans ((edgePair_eq_iff K e₁ x y).2 hxy))
  exact (Graph.isPerfectMatching_def.1
    ((K.mem_matchingsOfColoring_iff col vc M).1 hM).1).1.eq_of_inc
    he₁ he₂ hxy.inc_left hxy₂.inc_left

private theorem isMatching_range_of_validPairing {F : Type*} (K : Graph V F)
    (vc : V(K) → ℕ) {P : Finset (Sym2 V)} (hP : ValidPairing K vc P)
    (g : P → E(K)) (hg : ∀ p : P, ∃ u v, p.1 = s(u, v) ∧ K.IsLink (g p).1 u v) :
    K.IsMatching (Set.range g) := by
  rw [Graph.isMatching_def]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ x hx
    obtain ⟨u, v, hp, hlink⟩ := hg p
    obtain ⟨a, b, _, _, hab, hp_ab, _⟩ := hP.1 p.1 p.2
    have hab_link : K.IsLink (g p).1 a b :=
      hlink.isLink_iff_sym2_eq.2 (hp.symm.trans hp_ab)
    rcases hab_link.left_eq_or_eq hx with rfl | rfl <;>
      exact hab (hab_link.right_unique hx).symm
  · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne x ⟨hx₁, hx₂⟩
    apply hne
    congr 1
    obtain ⟨u₁, v₁, hp₁, hlink₁⟩ := hg p₁
    obtain ⟨u₂, v₂, hp₂, hlink₂⟩ := hg p₂
    have hxp₁ : x ∈ p₁.1 := hp₁ ▸ (hx₁.eq_or_eq_of_isLink hlink₁).elim
      (· ▸ Sym2.mem_mk_left u₁ v₁) (· ▸ Sym2.mem_mk_right u₁ v₁)
    have hxp₂ : x ∈ p₂.1 := hp₂ ▸ (hx₂.eq_or_eq_of_isLink hlink₂).elim
      (· ▸ Sym2.mem_mk_left u₂ v₂) (· ▸ Sym2.mem_mk_right u₂ v₂)
    exact Subtype.ext ((hP.2 ⟨x, hx₁.vertex_mem⟩).unique ⟨p₁.2, hxp₁⟩ ⟨p₂.2, hxp₂⟩)

private theorem sum_fiber_G_eq_prod [DecidableEq V] (G : Graph V E) [Finite E(G)]
    (c : E → ℕ) (w : E → ℂ) (vc : V(G) → ℕ) {P : Finset (Sym2 V)} (hP : ValidPairing G vc P) :
    ∑ M ∈ (Set.toFinite (G.matchingsOfColoring c vc)).toFinset with pairSet G M = P,
      G.matchingWeight w M =
      ∏ p ∈ P, bundleWeight G c w p (pairingColor vc p) := by
  classical
  let MG := (Set.toFinite (G.matchingsOfColoring c vc)).toFinset
  let B : Sym2 V → Finset E := fun p ↦ ((Set.toFinite E(G)).subset
    (fun (_ : E) (h : _ ∈ {e ∈ E(G) | ∃ u v, p = s(u, v) ∧ G.IsLink e u v ∧
      c e = pairingColor vc p}) ↦ h.1)).toFinset
  have hB_mem {p : Sym2 V} {e : E} (he : e ∈ B p) :
      e ∈ E(G) ∧ ∃ u v, p = s(u, v) ∧ G.IsLink e u v ∧ c e = pairingColor vc p := by
    simpa [B] using he
  let toM : ∀ (f : ∀ p ∈ P, E), f ∈ P.pi B → Set E(G) := fun f hf ↦
    Set.range (fun p : P ↦ ⟨f p.1 p.2, (hB_mem (Finset.mem_pi.1 hf p.1 p.2)).1⟩)
  have htoM_inj_on_P : ∀ (f : ∀ p ∈ P, E) (hf : f ∈ P.pi B),
      Function.Injective (fun p : P ↦
        (⟨f p.1 p.2, (hB_mem (Finset.mem_pi.1 hf p.1 p.2)).1⟩ : E(G))) := by
    intro f hf p₁ p₂ heq
    obtain ⟨u₁, v₁, hp₁, hlink₁, _⟩ := (hB_mem (Finset.mem_pi.1 hf p₁.1 p₁.2)).2
    obtain ⟨u₂, v₂, hp₂, hlink₂, _⟩ := (hB_mem (Finset.mem_pi.1 hf p₂.1 p₂.2)).2
    have hf_eq : f p₁.1 p₁.2 = f p₂.1 p₂.2 := congrArg Subtype.val heq
    have hlink₁' : G.IsLink (f p₂.1 p₂.2) u₁ v₁ := hf_eq ▸ hlink₁
    have hp_eq : p₁.1 = p₂.1 :=
      hp₁.trans ((hlink₁'.isLink_iff_sym2_eq.1 hlink₂).trans hp₂.symm)
    exact Subtype.ext hp_eq
  have htoM_mem : ∀ (f : ∀ p ∈ P, E) (hf : f ∈ P.pi B),
      toM f hf ∈ MG.filter (fun M ↦ pairSet G M = P) := by
    intro f hf
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Graph.mem_matchingsOfColoring_iff]
    have hmatch : G.IsMatching (toM f hf) :=
      isMatching_range_of_validPairing G vc hP _ fun p ↦ by
        obtain ⟨u, v, hp, hlink, _⟩ := (hB_mem (Finset.mem_pi.1 hf p.1 p.2)).2
        exact ⟨u, v, hp, hlink⟩
    have hcov (v : V(G)) : ∃ e ∈ toM f hf, G.Inc e.1 v.1 ∧ c e.1 = vc v := by
      obtain ⟨p, ⟨hpP, hvp⟩, _⟩ := hP.2 v
      obtain ⟨u, w', hp_eq, hlink, hcol⟩ := (hB_mem (Finset.mem_pi.1 hf p hpP)).2
      have hvw : v.1 ∈ s(u, w') := hp_eq ▸ hvp
      have hinc : G.Inc (f p hpP) v.1 := by
        rcases Sym2.mem_iff.1 hvw with rfl | rfl
        exacts [hlink.inc_left, hlink.inc_right]
      exact ⟨⟨f p hpP, (hB_mem (Finset.mem_pi.1 hf p hpP)).1⟩,
        ⟨⟨p, hpP⟩, rfl⟩, hinc, hcol.trans (pairingColor_eq hP hpP v hvp)⟩
    have hpair : pairSet G (toM f hf) = P := by
      ext p
      rw [mem_pairSet_iff]
      refine ⟨?_, fun hpP ↦ ?_⟩
      · rintro ⟨_, ⟨⟨q, hqP⟩, rfl⟩, rfl⟩
        obtain ⟨u, w', hq_eq, hlink, _⟩ := (hB_mem (Finset.mem_pi.1 hf q hqP)).2
        have he_eq : edgePair G ⟨f q hqP, (hB_mem (Finset.mem_pi.1 hf q hqP)).1⟩ = q :=
          ((edgePair_eq_iff G ⟨f q hqP, (hB_mem (Finset.mem_pi.1 hf q hqP)).1⟩ u w').2 hlink).trans
            hq_eq.symm
        rw [he_eq]
        exact hqP
      · obtain ⟨u, w', hp_eq, hlink, _⟩ := (hB_mem (Finset.mem_pi.1 hf p hpP)).2
        exact ⟨⟨f p hpP, (hB_mem (Finset.mem_pi.1 hf p hpP)).1⟩, ⟨⟨p, hpP⟩, rfl⟩,
          ((edgePair_eq_iff G _ u w').2 hlink).trans hp_eq.symm⟩
    exact ⟨⟨Graph.isPerfectMatching_def.2 ⟨hmatch, fun v ↦
      let ⟨e, he, hev, _⟩ := hcov v; ⟨e, he, hev⟩⟩, hcov⟩, hpair⟩
  have hsum_eq : ∑ M ∈ MG with pairSet G M = P, G.matchingWeight w M =
      ∑ f ∈ P.pi B, ∏ p ∈ P.attach, w (f p.1 p.2) := by
    symm
    refine Finset.sum_bij (fun f hf ↦ toM f hf) htoM_mem ?_ ?_ ?_
    · intro f₁ hf₁ f₂ hf₂ heq
      ext p hp
      have hmem : (⟨f₁ p hp, (hB_mem (Finset.mem_pi.1 hf₁ p hp)).1⟩ : E(G)) ∈ toM f₂ hf₂ := by
        rw [← heq]; exact ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨⟨q, hq⟩, hq_eq⟩ := hmem
      obtain ⟨u₁, v₁, hp₁, hlink₁, _⟩ := (hB_mem (Finset.mem_pi.1 hf₁ p hp)).2
      obtain ⟨u₂, v₂, hp₂, hlink₂, _⟩ := (hB_mem (Finset.mem_pi.1 hf₂ q hq)).2
      have hval : f₂ q hq = f₁ p hp := congrArg Subtype.val hq_eq
      have hlink₂' : G.IsLink (f₁ p hp) u₂ v₂ := hval ▸ hlink₂
      have hpq : p = q := hp₁.trans ((hlink₁.isLink_iff_sym2_eq.1 hlink₂').trans hp₂.symm)
      subst hpq
      exact hval.symm
    · intro M hM
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hM
      obtain ⟨hM_mem, hpair⟩ := hM
      have hex_e : ∀ p ∈ P, ∃ e ∈ M, edgePair G e = p := fun p hp ↦
        (mem_pairSet_iff G M p).1 (hpair.symm ▸ hp)
      let f : ∀ p ∈ P, E := fun p hp ↦ (Classical.choose (hex_e p hp)).1
      have hf_pi : f ∈ P.pi B := by
        rw [Finset.mem_pi]
        intro p hp
        set e := Classical.choose (hex_e p hp)
        have he_spec : e ∈ M ∧ edgePair G e = p := Classical.choose_spec (hex_e p hp)
        obtain ⟨u, w', hlink⟩ := G.exists_isLink_of_mem_edgeSet e.2
        have hp_eq : p = s(u, w') := he_spec.2.symm.trans ((edgePair_eq_iff G e u w').2 hlink)
        have hM_cov := ((G.mem_matchingsOfColoring_iff c vc M).1 hM_mem).2
        have hmatch := (Graph.isPerfectMatching_def.1
          ((G.mem_matchingsOfColoring_iff c vc M).1 hM_mem).1).1
        obtain ⟨eu, heuM, heu_inc, heu_col⟩ := hM_cov ⟨u, hlink.left_mem⟩
        have he_eq : e = eu := hmatch.eq_of_inc he_spec.1 heuM hlink.inc_left heu_inc
        have hup : u ∈ p := hp_eq ▸ Sym2.mem_mk_left u w'
        have hcol : c e.1 = pairingColor vc p :=
          (congrArg (fun g : E(G) ↦ c g.1) he_eq).trans
            (heu_col.trans (pairingColor_eq hP hp ⟨u, hlink.left_mem⟩ hup).symm)
        exact (Set.Finite.mem_toFinset _).2 ⟨e.2, u, w', hp_eq, hlink, hcol⟩
      refine ⟨f, hf_pi, ?_⟩
      ext e
      refine ⟨?_, fun heM ↦ ?_⟩
      · rintro ⟨⟨p, hp⟩, rfl⟩
        exact (Classical.choose_spec (hex_e p hp)).1
      · have hp : edgePair G e ∈ P := hpair ▸ (mem_pairSet_iff G M _).2 ⟨e, heM, rfl⟩
        refine ⟨⟨edgePair G e, hp⟩, ?_⟩
        have hinj := edgePair_injOn_of_mem_matchings G c vc hM_mem
        exact hinj (Classical.choose_spec (hex_e (edgePair G e) hp)).1 heM
          (Classical.choose_spec (hex_e (edgePair G e) hp)).2
    · intro f hf
      rw [Graph.matchingWeight_def]
      have hfin : (Set.toFinite (toM f hf)).toFinset =
          P.attach.image (fun p : P ↦
            (⟨f p.1 p.2, (hB_mem (Finset.mem_pi.1 hf p.1 p.2)).1⟩ : E(G))) := by
        ext e
        simp [toM]
      rw [hfin, Finset.prod_image (fun p₁ _ p₂ _ h ↦ htoM_inj_on_P f hf h)]
  rw [hsum_eq, ← Finset.prod_sum P B (fun _ e ↦ w e)]
  rfl

private theorem sum_fiber_H_eq_prod [DecidableEq V] (G : Graph V E) [Finite E(G)]
    (c : E → ℕ) (w : E → ℂ) (vc : V(G) → ℕ) {P : Finset (Sym2 V)} (hP : ValidPairing G vc P) :
    ∑ N ∈ (Set.toFinite ((parallelReduceGraph G c w).matchingsOfColoring
        parallelReduceColor vc)).toFinset with pairSet (parallelReduceGraph G c w) N = P,
      (parallelReduceGraph G c w).matchingWeight (parallelReduceWeight G c w) N =
      ∏ p ∈ P, bundleWeight G c w p (pairingColor vc p) := by
  classical
  let H := parallelReduceGraph G c w
  let c' := parallelReduceColor (V := V)
  let w' := parallelReduceWeight G c w
  let MH := (Set.toFinite (H.matchingsOfColoring c' vc)).toFinset
  by_cases hnz : ∀ p ∈ P, bundleWeight G c w p (pairingColor vc p) ≠ 0
  · have hp_edge : ∀ p : P, (p.1, pairingColor vc p.1) ∈ E(H) := by
      intro p
      obtain ⟨x, y, hx, hy, hxy, hp_eq, _⟩ := hP.1 p.1 p.2
      exact ⟨x, y, hx, hy, hxy, hp_eq, hnz p.1 p.2⟩
    let N₀ : Set E(H) := Set.range (fun p : P ↦ ⟨(p.1, pairingColor vc p.1), hp_edge p⟩)
    have hinj_N₀ :
        Function.Injective (fun p : P ↦ (⟨(p.1, pairingColor vc p.1), hp_edge p⟩ : E(H))) :=
      fun p₁ p₂ h ↦ Subtype.ext (congrArg (fun e : E(H) ↦ e.1.1) h)
    have hN₀_mem : N₀ ∈ MH ∧ pairSet H N₀ = P := by
      refine ⟨(Set.Finite.mem_toFinset _).2 ?_, ?_⟩
      · refine (H.mem_matchingsOfColoring_iff c' vc N₀).2 ?_
        have hmatch : H.IsMatching N₀ :=
          isMatching_range_of_validPairing H vc hP _ fun p ↦ by
            obtain ⟨u, v, hu, hv, huv, hp, _⟩ := hP.1 p.1 p.2
            exact ⟨u, v, hp, ⟨hu, hv, huv, hp, hnz p.1 p.2⟩⟩
        have hcov (v : V(H)) : ∃ e ∈ N₀, H.Inc e.1 v.1 ∧ c' e.1 = vc v := by
          obtain ⟨p, ⟨hpP, hvp⟩, _⟩ := hP.2 v
          obtain ⟨x, y, hx, hy, hxy, hp_eq, _⟩ := hP.1 p hpP
          have hlink : H.IsLink (p, pairingColor vc p) x y :=
            ⟨hx, hy, hxy, hp_eq, hnz p hpP⟩
          have hv_xy : v.1 ∈ s(x, y) := hp_eq ▸ hvp
          have hinc : H.Inc (p, pairingColor vc p) v.1 := by
            rcases Sym2.mem_iff.1 hv_xy with rfl | rfl
            exacts [hlink.inc_left, hlink.inc_right]
          exact ⟨⟨(p, pairingColor vc p), hp_edge ⟨p, hpP⟩⟩, ⟨⟨p, hpP⟩, rfl⟩, hinc,
            pairingColor_eq hP hpP v hvp⟩
        exact ⟨Graph.isPerfectMatching_def.2 ⟨hmatch, fun v ↦
          let ⟨e, he, hev, _⟩ := hcov v; ⟨e, he, hev⟩⟩, hcov⟩
      · ext p
        rw [mem_pairSet_iff]
        refine ⟨?_, fun hpP ↦ ?_⟩
        · rintro ⟨_, ⟨⟨q, hqP⟩, rfl⟩, rfl⟩
          obtain ⟨x, y, hx, hy, hxy, hq_eq, _⟩ := hP.1 q hqP
          have hlink : H.IsLink (q, pairingColor vc q) x y :=
            ⟨hx, hy, hxy, hq_eq, hnz q hqP⟩
          have he_eq : edgePair H ⟨(q, pairingColor vc q), hp_edge ⟨q, hqP⟩⟩ = q :=
            ((edgePair_eq_iff H ⟨(q, pairingColor vc q), hp_edge ⟨q, hqP⟩⟩ x y).2 hlink).trans
              hq_eq.symm
          rw [he_eq]
          exact hqP
        · obtain ⟨x, y, hx, hy, hxy, hp_eq, _⟩ := hP.1 p hpP
          have hlink : H.IsLink (p, pairingColor vc p) x y :=
            ⟨hx, hy, hxy, hp_eq, hnz p hpP⟩
          exact ⟨⟨(p, pairingColor vc p), hp_edge ⟨p, hpP⟩⟩, ⟨⟨p, hpP⟩, rfl⟩,
            ((edgePair_eq_iff H _ x y).2 hlink).trans hp_eq.symm⟩
    have huniq_N : MH.filter (fun N ↦ pairSet H N = P) = {N₀} := by
      ext N
      rw [Finset.mem_singleton, Finset.mem_filter]
      refine ⟨fun ⟨hN, hpair⟩ ↦ ?_, fun h ↦ h ▸ hN₀_mem⟩
      have hN' : N ∈ H.matchingsOfColoring c' vc := (Set.Finite.mem_toFinset _).1 hN
      ext e
      refine ⟨fun heN ↦ ?_, ?_⟩
      · have hpP : edgePair H e ∈ P := hpair ▸ (mem_pairSet_iff H N _).2 ⟨e, heN, rfl⟩
        obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet e.2
        have he_pair : e.1.1 = edgePair H e :=
          hxy.2.2.2.1.trans ((edgePair_eq_iff H e x y).2 hxy).symm
        obtain ⟨ex, hexN, hex_inc, hex_col⟩ :=
          ((H.mem_matchingsOfColoring_iff c' vc N).1 hN').2 ⟨x, hxy.1⟩
        have he_eq : e = ex := (Graph.isPerfectMatching_def.1
          ((H.mem_matchingsOfColoring_iff c' vc N).1 hN').1).1.eq_of_inc
          heN hexN hxy.inc_left hex_inc
        have hxp : x ∈ edgePair H e :=
          ((edgePair_eq_iff H e x y).2 hxy).symm ▸ Sym2.mem_mk_left x y
        have he_col : e.1.2 = pairingColor vc (edgePair H e) :=
          (congrArg (fun g : E(H) ↦ c' g.1) he_eq).trans
            (hex_col.trans (pairingColor_eq hP hpP ⟨x, hxy.1⟩ hxp).symm)
        refine ⟨⟨edgePair H e, hpP⟩, Subtype.ext (Prod.ext he_pair.symm he_col.symm)⟩
      · rintro ⟨⟨p, hpP⟩, rfl⟩
        have hp_in : p ∈ pairSet H N := hpair.symm ▸ hpP
        obtain ⟨e, heN, hep⟩ := (mem_pairSet_iff H N p).1 hp_in
        obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet e.2
        have he_pair : e.1.1 = p :=
          hxy.2.2.2.1.trans (((edgePair_eq_iff H e x y).2 hxy).symm.trans hep)
        obtain ⟨ex, hexN, hex_inc, hex_col⟩ :=
          ((H.mem_matchingsOfColoring_iff c' vc N).1 hN').2 ⟨x, hxy.1⟩
        have he_eq : e = ex := (Graph.isPerfectMatching_def.1
          ((H.mem_matchingsOfColoring_iff c' vc N).1 hN').1).1.eq_of_inc
          heN hexN hxy.inc_left hex_inc
        have hxp : x ∈ p := hep ▸ (((edgePair_eq_iff H e x y).2 hxy).symm ▸ Sym2.mem_mk_left x y)
        have he_col : e.1.2 = pairingColor vc p :=
          (congrArg (fun g : E(H) ↦ c' g.1) he_eq).trans
            (hex_col.trans (pairingColor_eq hP hpP ⟨x, hxy.1⟩ hxp).symm)
        have he_full : e = ⟨(p, pairingColor vc p), hp_edge ⟨p, hpP⟩⟩ :=
          Subtype.ext (Prod.ext he_pair he_col)
        dsimp only
        exact he_full ▸ heN
    rw [huniq_N, Finset.sum_singleton, Graph.matchingWeight_def]
    have hfin : (Set.toFinite N₀).toFinset =
        P.attach.image (fun p : P ↦ (⟨(p.1, pairingColor vc p.1), hp_edge p⟩ : E(H))) := by
      ext e; simp [N₀]
    rw [hfin, Finset.prod_image (fun p₁ _ p₂ _ h ↦ hinj_N₀ h)]
    simpa [w'] using Finset.prod_attach P (fun p ↦ bundleWeight G c w p (pairingColor vc p))
  · push Not at hnz
    obtain ⟨p, hpP, hbw0⟩ := hnz
    have hemp : MH.filter (fun N ↦ pairSet H N = P) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro N hN
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hN
      obtain ⟨hN_mem, hpair⟩ := hN
      have hp_in : p ∈ pairSet H N := hpair.symm ▸ hpP
      obtain ⟨e, heN, hep⟩ := (mem_pairSet_iff H N p).1 hp_in
      obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet e.2
      have he_pair : e.1.1 = p :=
        hxy.2.2.2.1.trans (((edgePair_eq_iff H e x y).2 hxy).symm.trans hep)
      obtain ⟨ex, hexN, hex_inc, hex_col⟩ :=
        ((H.mem_matchingsOfColoring_iff c' vc N).1 hN_mem).2 ⟨x, hxy.1⟩
      have he_eq : e = ex := (Graph.isPerfectMatching_def.1
        ((H.mem_matchingsOfColoring_iff c' vc N).1 hN_mem).1).1.eq_of_inc
        heN hexN hxy.inc_left hex_inc
      have hxp : x ∈ p := hep ▸ (((edgePair_eq_iff H e x y).2 hxy).symm ▸ Sym2.mem_mk_left x y)
      have he_col : e.1.2 = pairingColor vc p :=
        (congrArg (fun g : E(H) ↦ c' g.1) he_eq).trans
          (hex_col.trans (pairingColor_eq hP hpP ⟨x, hxy.1⟩ hxp).symm)
      have hne := hxy.2.2.2.2
      rw [he_pair, he_col] at hne
      exact hne hbw0
    rw [hemp, Finset.sum_empty, Finset.prod_eq_zero hpP hbw0]

/-- Parallel-edge reduction preserves the weight of every vertex coloring `vc : V(G) → ℕ`. -/
theorem parallelReduce_coloringWeight_eq (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (vc : V(G) → ℕ) :
    (parallelReduceGraph G c w).coloringWeight parallelReduceColor
        (parallelReduceWeight G c w) vc = G.coloringWeight c w vc := by
  classical
  let H := parallelReduceGraph G c w
  let c' := parallelReduceColor (V := V)
  let w' := parallelReduceWeight G c w
  let MG := (Set.toFinite (G.matchingsOfColoring c vc)).toFinset
  let MH := (Set.toFinite (H.matchingsOfColoring c' vc)).toFinset
  let PP : Finset (Finset (Sym2 V)) := MG.image (pairSet G) ∪ MH.image (pairSet H)
  have hvalid : ∀ P ∈ PP, ValidPairing G vc P := by
    intro P hP
    rcases Finset.mem_union.1 hP with hG | hH
    · obtain ⟨M, hM, rfl⟩ := Finset.mem_image.1 hG
      exact validPairing_of_mem_matchingsOfColoring G c vc ((Set.Finite.mem_toFinset _).1 hM)
    · obtain ⟨N, hN, rfl⟩ := Finset.mem_image.1 hH
      exact validPairing_of_mem_matchingsOfColoring H c' vc ((Set.Finite.mem_toFinset _).1 hN)
  have hG_part : G.coloringWeight c w vc =
      ∑ P ∈ PP, ∑ M ∈ MG with pairSet G M = P, G.matchingWeight w M := by
    rw [Graph.coloringWeight_def]
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun M hM ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hM)) _
  have hH_part : H.coloringWeight c' w' vc =
      ∑ P ∈ PP, ∑ N ∈ MH with pairSet H N = P, H.matchingWeight w' N := by
    refine (H.coloringWeight_def c' w' vc).trans ?_
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun N hN ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hN)) _
  rw [hH_part, hG_part]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  exact (sum_fiber_H_eq_prod G c w vc (hvalid P hP)).trans
    (sum_fiber_G_eq_prod G c w vc (hvalid P hP)).symm

private theorem exists_matching_of_parallelReduce_matching (G : Graph V E) [Finite E(G)]
    (c : E → ℕ) (w : E → ℂ) (vc : V(G) → ℕ)
    (hne : ((parallelReduceGraph G c w).matchingsOfColoring parallelReduceColor vc).Nonempty) :
    (G.matchingsOfColoring c vc).Nonempty := by
  classical
  let H := parallelReduceGraph G c w
  let c' := parallelReduceColor (V := V)
  obtain ⟨N, hN⟩ := hne
  let P := pairSet H N
  have hP : ValidPairing G vc P := validPairing_of_mem_matchingsOfColoring H c' vc hN
  let B : Sym2 V → Finset E := fun p ↦ ((Set.toFinite E(G)).subset
    (fun (_ : E) (h : _ ∈ {e ∈ E(G) | ∃ u v, p = s(u, v) ∧ G.IsLink e u v ∧
      c e = pairingColor vc p}) ↦ h.1)).toFinset
  have hB_ne : ∀ p ∈ P, (B p).Nonempty := by
    intro p hpP
    obtain ⟨e, heN, hep⟩ := (mem_pairSet_iff H N p).1 hpP
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet e.2
    have he_pair : e.1.1 = p :=
      hxy.2.2.2.1.trans (((edgePair_eq_iff H e x y).2 hxy).symm.trans hep)
    obtain ⟨ex, hexN, hex_inc, hex_col⟩ :=
      ((H.mem_matchingsOfColoring_iff c' vc N).1 hN).2 ⟨x, hxy.1⟩
    have he_eq : e = ex := (Graph.isPerfectMatching_def.1
      ((H.mem_matchingsOfColoring_iff c' vc N).1 hN).1).1.eq_of_inc
      heN hexN hxy.inc_left hex_inc
    have hxp : x ∈ p := hep ▸ (((edgePair_eq_iff H e x y).2 hxy).symm ▸ Sym2.mem_mk_left x y)
    have he_col : e.1.2 = pairingColor vc p :=
      (congrArg (fun g : E(H) ↦ c' g.1) he_eq).trans
        (hex_col.trans (pairingColor_eq hP hpP ⟨x, hxy.1⟩ hxp).symm)
    have hbw : bundleWeight G c w p (pairingColor vc p) ≠ 0 := by
      have hne_bw := hxy.2.2.2.2
      rwa [he_pair, he_col] at hne_bw
    exact Finset.nonempty_of_ne_empty fun hemp ↦ hbw (by simp [bundleWeight, B, hemp])
  let f : ∀ p ∈ P, E := fun p hp ↦ (hB_ne p hp).choose
  have hf : f ∈ P.pi B := Finset.mem_pi.2 fun p hp ↦ (hB_ne p hp).choose_spec
  have hB_mem {p : Sym2 V} {e : E} (he : e ∈ B p) :
      e ∈ E(G) ∧ ∃ u v, p = s(u, v) ∧ G.IsLink e u v ∧ c e = pairingColor vc p := by
    simpa [B] using he
  let M : Set E(G) := Set.range (fun p : P ↦ ⟨f p.1 p.2, (hB_mem (Finset.mem_pi.1 hf p.1 p.2)).1⟩)
  refine ⟨M, (G.mem_matchingsOfColoring_iff c vc M).2 ⟨Graph.isPerfectMatching_def.2 ⟨
    isMatching_range_of_validPairing G vc hP _ fun p ↦ by
      obtain ⟨u, v, hp, hlink, _⟩ := (hB_mem (Finset.mem_pi.1 hf p.1 p.2)).2
      exact ⟨u, v, hp, hlink⟩, ?_⟩, ?_⟩⟩
  · intro v
    obtain ⟨p, ⟨hpP, hvp⟩, _⟩ := hP.2 v
    obtain ⟨u, w', hp_eq, hlink, _⟩ := (hB_mem (Finset.mem_pi.1 hf p hpP)).2
    have hvw : v.1 ∈ s(u, w') := hp_eq ▸ hvp
    have hinc : G.Inc (f p hpP) v.1 := by
      rcases Sym2.mem_iff.1 hvw with rfl | rfl
      exacts [hlink.inc_left, hlink.inc_right]
    exact ⟨⟨f p hpP, (hB_mem (Finset.mem_pi.1 hf p hpP)).1⟩, ⟨⟨p, hpP⟩, rfl⟩, hinc⟩
  · intro v
    obtain ⟨p, ⟨hpP, hvp⟩, _⟩ := hP.2 v
    obtain ⟨u, w', hp_eq, hlink, hcol⟩ := (hB_mem (Finset.mem_pi.1 hf p hpP)).2
    have hvw : v.1 ∈ s(u, w') := hp_eq ▸ hvp
    have hinc : G.Inc (f p hpP) v.1 := by
      rcases Sym2.mem_iff.1 hvw with rfl | rfl
      exacts [hlink.inc_left, hlink.inc_right]
    exact ⟨⟨f p hpP, (hB_mem (Finset.mem_pi.1 hf p hpP)).1⟩,
      ⟨⟨p, hpP⟩, rfl⟩, hinc, hcol.trans (pairingColor_eq hP hpP v hvp)⟩

/-- Parallel-edge reduction preserves the GHZ graph property. -/
theorem parallelReduce_isGhzGraph (G : Graph V E) [Finite E(G)] {c : E → ℕ} {w : E → ℂ}
    (hghz : G.IsGhzGraph c w) :
    (parallelReduceGraph G c w).IsGhzGraph parallelReduceColor (parallelReduceWeight G c w) := by
  refine (Graph.isGhzGraph_def _ _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨p, i⟩ ⟨x, y, _, _, _, _, hbw⟩
    exact hbw
  · intro vc hne hmono
    rw [parallelReduce_coloringWeight_eq G c w vc]
    exact hghz.monochromatic_weight_eq_one
      (exists_matching_of_parallelReduce_matching G c w vc hne) hmono
  · intro vc hnon
    rw [parallelReduce_coloringWeight_eq G c w vc]
    exact hghz.nonmonochromatic_weight_eq_zero hnon

/-- Parallel-edge reduction preserves the GHZ dimension. -/
theorem parallelReduce_ghzDimension (G : Graph V E) [Finite E(G)] {c : E → ℕ} {w : E → ℂ}
    (hghz : G.IsGhzGraph c w) :
    (parallelReduceGraph G c w).ghzDimension parallelReduceColor = G.ghzDimension c := by
  have hfeq : (parallelReduceGraph G c w).feasibleMonochromaticColorings parallelReduceColor =
      G.feasibleMonochromaticColorings c := by
    ext vc
    have h1 := (parallelReduceGraph G c w).mem_feasibleMonochromaticColorings_iff
      parallelReduceColor vc
    have h2 := G.mem_feasibleMonochromaticColorings_iff c vc
    refine h1.trans (Iff.trans ?_ h2.symm)
    refine ⟨fun ⟨hne, hmono⟩ ↦
      ⟨exists_matching_of_parallelReduce_matching G c w vc hne, hmono⟩,
      fun ⟨hne, hmono⟩ ↦ ⟨?_, hmono⟩⟩
    have hcw : (parallelReduceGraph G c w).coloringWeight parallelReduceColor
        (parallelReduceWeight G c w) vc = 1 :=
      (parallelReduce_coloringWeight_eq G c w vc).trans
        (hghz.monochromatic_weight_eq_one hne hmono)
    exact Set.nonempty_iff_ne_empty.2 fun hemp ↦
      one_ne_zero (hcw.symm.trans
        ((parallelReduceGraph G c w).coloringWeight_eq_zero_of_empty parallelReduceColor
          (parallelReduceWeight G c w) hemp))
  rw [Graph.ghzDimension_def (parallelReduceGraph G c w), Graph.ghzDimension_def, hfeq]
  rfl

/-- Parallel-edge reduction does not increase the neighbor degree of any vertex. -/
theorem parallelReduce_neighborDegree_le (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ)
    (v : V) :
    neighborDegree (parallelReduceGraph G c w) v ≤ neighborDegree G v := by
  classical
  rw [neighborDegree_def, neighborDegree_def]
  have hsub : {u | (parallelReduceGraph G c w).Adj v u} ⊆ {u | G.Adj v u} := by
    rintro u ⟨⟨p, i⟩, _, _, _, rfl, hbw⟩
    rw [bundleWeight_eq_sum_pair] at hbw
    obtain ⟨e, he, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbw
    exact ⟨e, ((Set.Finite.mem_toFinset _).1 he).1⟩
  have hfin : {u | G.Adj v u}.Finite := by
    let f : G.incidenceSet v → V := fun e ↦ Classical.choose (show G.Inc e.1 v from e.2)
    have hsub' : {u | G.Adj v u} ⊆ f '' Set.univ := by
      rintro u ⟨e, he⟩
      have hspec : G.IsLink e v (f ⟨e, he.inc_left⟩) := Classical.choose_spec he.inc_left
      exact ⟨⟨e, he.inc_left⟩, trivial, hspec.right_unique he⟩
    have := (G.finite_incidenceSet v).to_subtype
    exact (Set.Finite.image f (Set.finite_univ (α := G.incidenceSet v))).subset hsub'
  exact Set.ncard_le_ncard hsub hfin

/-- Parallel-edge reduction does not increase the maximum neighbor degree. -/
theorem parallelReduce_maxNeighborDegree_le (G : Graph V E) [Finite V(G)] [Finite E(G)]
    (c : E → ℕ) (w : E → ℂ) :
    maxNeighborDegree (parallelReduceGraph G c w) ≤ maxNeighborDegree G := by
  by_cases hV : V(G).Nonempty
  · have hVH : V(parallelReduceGraph G c w).Nonempty := hV
    obtain ⟨v, hv, hdv⟩ :=
      exists_neighborDegree_eq_maxNeighborDegree (parallelReduceGraph G c w) hVH
    exact hdv ▸ (parallelReduce_neighborDegree_le G c w v).trans
      (neighborDegree_le_maxNeighborDegree G hv)
  · rw [maxNeighborDegree_def, maxNeighborDegree_def, vertexSet_parallelReduceGraph,
      Set.not_nonempty_iff_eq_empty.1 hV, Set.image_empty, csSup_empty]
    exact Nat.zero_le _

/-- Parallel-edge reduction does not increase the minimum neighbor degree. -/
theorem parallelReduce_minNeighborDegree_le (G : Graph V E) [Finite E(G)] (c : E → ℕ) (w : E → ℂ) :
    minNeighborDegree (parallelReduceGraph G c w) ≤ minNeighborDegree G := by
  by_cases hV : V(G).Nonempty
  · obtain ⟨v, hv, hdv⟩ := exists_neighborDegree_eq_minNeighborDegree G hV
    exact hdv ▸ (minNeighborDegree_le_neighborDegree (parallelReduceGraph G c w) hv).trans
      (parallelReduce_neighborDegree_le G c w v)
  · rw [minNeighborDegree_def, minNeighborDegree_def, vertexSet_parallelReduceGraph,
      Set.not_nonempty_iff_eq_empty.1 hV, Set.image_empty, Nat.sInf_empty]
    exact Nat.zero_le _

end ParallelReduction

/-! ### 3. Parallel-Edge Observation (`obs:contri_edges`) -/

section ParallelObservation

variable {V : Type u} {E : Type v}

private theorem not_isContributingEdge_left_of_parallel_diff_color (G : Graph V E) [G.Loopless]
    [Finite E(G)] {c : E → ℕ} {w : E → ℂ} (hcard : 4 ≤ V(G).ncard)
    (hghz : G.IsGhzGraph c w)
    (huniq : ∀ e₁ e₂ u v, G.IsLink e₁ u v → G.IsLink e₂ u v → c e₁ = c e₂ → e₁ = e₂)
    {e₁ e₂ : E} {u v : V} (h1 : G.IsLink e₁ u v) (h2 : G.IsLink e₂ u v) (hc : c e₁ ≠ c e₂) :
    ¬ IsContributingEdge G c w e₁ := by
  classical
  intro hcont
  have huv : u ≠ v := h1.ne
  have hind : inducedColoringWeight G c w (V(G) \ {u, v}) (c e₁) ≠ 0 :=
    right_ne_zero_of_mul ((isContributingEdge_iff_inducedColoringWeight_ne_zero G c w h1).1 hcont)
  have hw2 : w e₂ ≠ 0 := hghz.weight_ne_zero h2.edge_mem
  have hpair : inducedColoringWeight G c w {u, v} (c e₂) = w e₂ :=
    inducedColoringWeight_pair_of_unique G c w huv h2 rfl
      (fun f hf hfc ↦ huniq f e₂ u v hf h2 hfc)
  have hsub : ({u, v} : Set V) ⊆ V(G) := Set.pair_subset h1.left_mem h1.right_mem
  let vc : V(G) → ℕ := fun x ↦ if x.1 ∈ ({u, v} : Set V) then c e₂ else c e₁
  have hcw : G.coloringWeight c w vc =
      w e₂ * inducedColoringWeight G c w (V(G) \ {u, v}) (c e₁) := by
    rw [coloringWeight_eq_mul_of_ite G c w hsub hc.symm, hpair]
  have hnonempty : (V(G) \ {u, v}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hV_sub : V(G) ⊆ {u, v} := Set.sdiff_eq_empty.1 hemp
    have hle : V(G).ncard ≤ ({u, v} : Set V).ncard :=
      Set.ncard_le_ncard hV_sub (Set.toFinite {u, v})
    rw [Set.ncard_pair huv] at hle
    omega
  obtain ⟨z, hzV, hz_not⟩ := hnonempty
  have hnonmono : ¬ Graph.IsMonochromaticColoring vc := by
    intro hmono
    have heq := (Graph.isMonochromaticColoring_def vc).1 hmono ⟨u, h1.left_mem⟩ ⟨z, hzV⟩
    have hu_in : u ∈ ({u, v} : Set V) := Set.mem_insert u {v}
    simp only [vc, hu_in, hz_not, ↓reduceIte] at heq
    exact hc heq.symm
  have hcw0 : G.coloringWeight c w vc = 0 := hghz.nonmonochromatic_weight_eq_zero hnonmono
  exact mul_ne_zero hw2 hind (hcw.symm.trans hcw0)

/-- Observation (`obs:contri_edges`): In a finite loopless GHZ multigraph with at least four
vertices and at most one edge of each color between any two vertices, any two parallel edges of
distinct colors are both non-contributing. -/
theorem not_isContributingEdge_of_parallel_diff_color (G : Graph V E) [G.Loopless]
    [Finite E(G)] {c : E → ℕ} {w : E → ℂ} (hcard : 4 ≤ V(G).ncard)
    (hghz : G.IsGhzGraph c w)
    (huniq : ∀ e₁ e₂ u v, G.IsLink e₁ u v → G.IsLink e₂ u v → c e₁ = c e₂ → e₁ = e₂)
    {e₁ e₂ : E} {u v : V} (h1 : G.IsLink e₁ u v) (h2 : G.IsLink e₂ u v) (hc : c e₁ ≠ c e₂) :
    ¬ IsContributingEdge G c w e₁ ∧ ¬ IsContributingEdge G c w e₂ :=
  ⟨not_isContributingEdge_left_of_parallel_diff_color G hcard hghz huniq h1 h2 hc,
   not_isContributingEdge_left_of_parallel_diff_color G hcard hghz huniq h2 h1 hc.symm⟩

end ParallelObservation

/-! ### 4. Minimum Neighbor-Degree Bound (`min_degree_bound`) -/

section MinDegreeBound

variable {V : Type u} {E : Type v}

/-- Observation (`min_degree_bound`): For every finite loopless multigraph `G` with at least four
vertices, `G.matchingIndex ≤ minNeighborDegree G`. -/
theorem matchingIndex_le_minNeighborDegree (G : Graph V E) [Finite V(G)]
    [Finite E(G)] (hcard : 4 ≤ V(G).ncard) :
    G.matchingIndex ≤ minNeighborDegree G := by
  classical
  by_cases h0 : G.matchingIndex = 0
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨c, w, hghz, hc⟩ := G.exists_isGhzGraph_ghzDimension_eq_matchingIndex
  let H := parallelReduceGraph G c w
  let c' := parallelReduceColor (V := V)
  let w' := parallelReduceWeight G c w
  have hghzH : H.IsGhzGraph c' w' := parallelReduce_isGhzGraph G hghz
  have hdimH : H.ghzDimension c' = G.matchingIndex :=
    (parallelReduce_ghzDimension G hghz).trans hc
  have hV_ne : V(H).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [vertexSet_parallelReduceGraph]; omega)
  obtain ⟨v, hvH, hdv⟩ := exists_neighborDegree_eq_minNeighborDegree H hV_ne
  suffices hle : G.matchingIndex ≤ minNeighborDegree H by
    exact hle.trans (parallelReduce_minNeighborDegree_le G c w)
  by_contra hlt
  push Not at hlt
  let C_set : Set ℕ := {i : ℕ | (H.matchingsOfColoring c' (fun _ ↦ i)).Nonempty}
  have hC_sub : C_set ⊆ Set.range (fun e : H.incidenceSet v ↦ c' e.1) := by
    rintro i ⟨M, hM⟩
    obtain ⟨e, _, hev, hec⟩ := ((H.mem_matchingsOfColoring_iff c' (fun _ ↦ i) M).1 hM).2 ⟨v, hvH⟩
    exact ⟨⟨e.1, (H.mem_incidenceSet v e.1).2 hev⟩, hec⟩
  have := (H.finite_incidenceSet v).to_subtype
  have hC_fin : C_set.Finite :=
    (Set.finite_range _).subset hC_sub
  let C : Finset ℕ := hC_fin.toFinset
  have hC_card : C.card = G.matchingIndex := by
    rw [← hdimH, H.ghzDimension_eq_ncard_colors c' hV_ne, Set.ncard_eq_toFinset_card C_set hC_fin]
  have hN_fin : {u | H.Adj v u}.Finite :=
    (Set.toFinite V(H)).subset fun _ hu ↦ hu.right_mem
  let N : Finset V := hN_fin.toFinset
  have hN_card : N.card = minNeighborDegree H := by
    rw [← hdv, neighborDegree_def, Set.ncard_eq_toFinset_card {u | H.Adj v u} hN_fin]
  have hex_edge : ∀ i ∈ C, ∃ e ∈ E(H), H.Inc e v ∧ c' e = i ∧ IsContributingEdge H c' w' e := by
    intro i hi
    exact exists_isContributingEdge_of_feasible H hghzH (hC_fin.mem_toFinset.1 hi) hvH
  let edgeOf : ℕ → Sym2 V × ℕ := fun i ↦
    if hi : i ∈ C then Classical.choose (hex_edge i hi) else (Sym2.diag v, 0)
  have hedgeOf_spec : ∀ i (hi : i ∈ C),
      edgeOf i ∈ E(H) ∧ H.Inc (edgeOf i) v ∧ c' (edgeOf i) = i ∧
        IsContributingEdge H c' w' (edgeOf i) := by
    intro i hi
    simp only [edgeOf, dite_eq_left hi]
    exact Classical.choose_spec (hex_edge i hi)
  let nbrOf : ℕ → V := fun i ↦
    if hi : i ∈ C then Classical.choose (hedgeOf_spec i hi).2.1 else v
  have hnbrOf_spec : ∀ i (hi : i ∈ C), H.IsLink (edgeOf i) v (nbrOf i) := by
    intro i hi
    simp only [nbrOf, dite_eq_left hi]
    exact Classical.choose_spec (hedgeOf_spec i hi).2.1
  have hmaps : ∀ i ∈ C, nbrOf i ∈ N := by
    intro i hi
    exact hN_fin.mem_toFinset.2 (hnbrOf_spec i hi).adj
  have hlt_card : N.card < C.card := by omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne_i, heq_nbr⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
  have hlink₁ : H.IsLink (edgeOf i₁) v (nbrOf i₁) := hnbrOf_spec i₁ hi₁
  have hlink₂ : H.IsLink (edgeOf i₂) v (nbrOf i₁) := heq_nbr ▸ hnbrOf_spec i₂ hi₂
  have hc_ne : c' (edgeOf i₁) ≠ c' (edgeOf i₂) := by
    rw [(hedgeOf_spec i₁ hi₁).2.2.1, (hedgeOf_spec i₂ hi₂).2.2.1]
    exact hne_i
  have hnot := (not_isContributingEdge_of_parallel_diff_color H hcard hghzH
    (fun _ _ _ _ h1 h2 hc ↦ parallelReduceGraph_unique_color G c w h1 h2 hc)
    hlink₁ hlink₂ hc_ne).1
  exact hnot (hedgeOf_spec i₁ hi₁).2.2.2

end MinDegreeBound

/-! ### 5. Simple-Graph Minimum-Degree Observation (`obs:hat_min_degree`) -/

section SimpleMinDegree

private theorem even_ncard_of_isPerfectMatching {V : Type u} {E : Type v} (G : Graph V E)
    [G.Loopless] [Finite V(G)] [Finite E(G)] {M : Set E(G)} (hM : G.IsPerfectMatching M) :
    Even V(G).ncard := by
  classical
  have := Fintype.ofFinite V(G)
  let Vfin : Finset V(G) := Finset.univ
  let Mfin : Finset E(G) := (Set.toFinite M).toFinset
  let f : V(G) → E(G) := fun v ↦ Classical.choose (hM.existsUnique_inc v)
  have hmaps : ∀ v ∈ Vfin, f v ∈ Mfin := by
    intro v _
    exact (Set.Finite.mem_toFinset _).2 (Classical.choose_spec (hM.existsUnique_inc v)).1.1
  have hfiber : ∀ e ∈ Mfin, #{v ∈ Vfin | f v = e} = 2 := by
    intro e he
    have heM : e ∈ M := (Set.Finite.mem_toFinset _).1 he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hne : (⟨x, hxy.left_mem⟩ : V(G)) ≠ ⟨y, hxy.right_mem⟩ :=
      fun h ↦ hxy.ne (congrArg Subtype.val h)
    have hset : {v ∈ Vfin | f v = e} = ({⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩} : Finset V(G)) := by
      ext v
      simp only [Vfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hfv ↦ ?_, fun hv ↦ ?_⟩
      · have hinc : G.Inc e.1 v.1 := hfv ▸ (Classical.choose_spec (hM.existsUnique_inc v)).1.2
        rcases hinc.eq_or_eq_of_isLink hxy with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      · have hinc : G.Inc e.1 v.1 := by
          rcases hv with rfl | rfl
          exacts [hxy.inc_left, hxy.inc_right]
        exact (hM.existsUnique_inc v).unique
          (Classical.choose_spec (hM.existsUnique_inc v)).1 ⟨heM, hinc⟩
    rw [hset, Finset.card_pair hne]
  have hcard : Vfin.card = Mfin.card * 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul]
  have hV_eq : V(G).ncard = Vfin.card := by
    change V(G).ncard = Finset.univ.card
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Finset.card_univ]
  exact ⟨Mfin.card, by omega⟩

/-- Observation (`obs:hat_min_degree`): For every finite connected simple graph `G`,
`G.matchingIndex ≤ G.minDegree`. -/
theorem obs_hat_min_degree {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) :
    G.matchingIndex ≤ G.minDegree := by
  classical
  let G' := Graph.ofSimpleGraph G
  have : Finite V(G') := Subtype.finite
  have : Finite E(G') := Subtype.finite
  have hV_ncard : V(G').ncard = Fintype.card V := by
    rw [Graph.vertexSet_ofSimpleGraph, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hpos : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hconn.nonempty
  by_cases h4 : 4 ≤ Fintype.card V
  · rw [G.matchingIndex_def, ← minNeighborDegree_ofSimpleGraph G]
    exact matchingIndex_le_minNeighborDegree G' (hV_ncard.symm ▸ h4)
  · have hcases : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      have hno : ¬ ∃ M : Set E(G'), G'.IsPerfectMatching M := by
        rintro ⟨M, hM⟩
        obtain ⟨v⟩ := hconn.nonempty
        obtain ⟨e, _, y, hy⟩ := (Graph.isPerfectMatching_def.1 hM).2 ⟨v, trivial⟩
        have hadj : G.Adj v y := (Graph.ofSimpleGraph_adj_iff v y).1 ⟨e.1, hy⟩
        exact hadj.ne (Subsingleton.elim v y)
      rw [G.matchingIndex_def, G'.matchingIndex_eq_zero_of_no_perfectMatching hno]
      exact Nat.zero_le _
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      have hdeg_pos : 1 ≤ G.minDegree := hconn.preconnected.minDegree_pos_of_nontrivial
      obtain ⟨c, w, _, hc⟩ := G'.exists_isGhzGraph_ghzDimension_eq_matchingIndex
      have hV_ne : V(G').Nonempty := let ⟨v⟩ := hconn.nonempty; ⟨v, trivial⟩
      obtain ⟨v₀, hv₀⟩ := hV_ne
      have hdim_le : G'.ghzDimension c ≤ 1 := by
        rw [G'.ghzDimension_eq_ncard_colors c ⟨v₀, hv₀⟩]
        have hsub : {k : ℕ | (G'.matchingsOfColoring c (fun _ ↦ k)).Nonempty} ⊆
            Set.range (fun e : E(G') ↦ c e.1) := by
          rintro k ⟨M, hM⟩
          obtain ⟨e, _, _, hec⟩ :=
            ((G'.mem_matchingsOfColoring_iff c (fun _ ↦ k) M).1 hM).2 ⟨v₀, hv₀⟩
          exact ⟨e, hec⟩
        have hcard_E : Nat.card E(G') ≤ 1 := by
          rw [Nat.card_coe_set_eq]
          have hE : E(G').ncard = G.edgeFinset.card := by
            rw [Graph.edgeSet_ofSimpleGraph G, ← G.coe_edgeFinset, Set.ncard_coe_finset]
          have hle := G.card_edgeFinset_le_card_choose_two
          rw [h2] at hle
          rw [hE]
          exact hle.trans (by decide)
        refine (Set.ncard_le_ncard hsub (Set.finite_range _)).trans ?_
        rw [← Set.image_univ]
        exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_univ]; exact hcard_E)
      rw [G.matchingIndex_def, ← hc]
      exact hdim_le.trans hdeg_pos
    · have hno : ¬ ∃ M : Set E(G'), G'.IsPerfectMatching M := by
        rintro ⟨M, hM⟩
        have heven := even_ncard_of_isPerfectMatching G' hM
        rw [hV_ncard, h3] at heven
        exact absurd heven (by decide)
      rw [G.matchingIndex_def, G'.matchingIndex_eq_zero_of_no_perfectMatching hno]
      exact Nat.zero_le _

end SimpleMinDegree

end Papers.arxiv_2610_22190
