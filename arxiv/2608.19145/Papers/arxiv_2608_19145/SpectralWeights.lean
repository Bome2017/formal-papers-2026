module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Patryk Morawski, Yuval
   Wigderson, "The critical probability for percolation on finite graphs", arXiv:2608.19145,
   https://arxiv.org/abs/2608.19145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.Nosal
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SimpleGraph.Energetic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Spectral Weight Vectors, Expansion, and Stability under Vertex Deletion

This module formalizes the notation and spectral-weight preliminaries from Sections 1.3 and 2.1
of Christoph–Morawski–Wigderson (`arXiv:2608.19145`) under standard Lean axioms, reusing the
canonical `SimpleGraph.adjSpectralRadius`, `SimpleGraph.averageDegree`,
`SimpleGraph.l2_opNorm_adjMatrix_eq_spectralRadius`, and
`SimpleGraph.adjMatrix_pow_apply_eq_card_walk` APIs.

## Main declarations

- **Vertex weights & induced-subgraph bridges (Section 1.3)**:
  `weightSum` (with `weightSum_def` and `@[simp]` API), `inducedGraph` (with
  `inducedGraph_def` and `inducedGraph_adj`), `degree_induce_le`, `degree_induce_compl_eq`,
  `maxDegree_induce_le`, `maxDegree_induce_compl_le`, `adjSpectralRadius_induce_compl_le`,
  `averageDegree_le_adjSpectralRadius`, `card_edgeFinset_le_induce_compl_add_sum_degree`,
  `card_edgeFinset_induce_compl_ge`, `two_mul_card_edgeFinset_sub_le_induce_compl`,
  `card_edgeFinset_induce_union_compl_ge`, `card_edgeFinset_induce_union_compl_ge'`,
  `card_edgeFinset_induce_seq_ge`, `card_induce_compl_le`.
- **Perron–Frobenius and Rayleigh quotient (Proposition `prop:perron_frobenius`)**:
  `neighbor_sum_eq_of_adjMatrix_mulVec`, `rayleighQuotient_le_adjSpectralRadius`,
  `exists_rayleighQuotient_eq_adjSpectralRadius`, `adjSpectralRadius_eq_sSup_rayleighQuotient`,
  `exists_linf_unit_nonneg_eigenvector_adjSpectralRadius`.
- **Small sets expand in weight (`lemma:small_sets_expand`)**: `small_sets_expand_weight`.
- **Spectral radius stability (`lemma:spectral_radius_stability`)**:
  `adjSpectralRadius_induce_compl_ge_dotProduct`, `adjSpectralRadius_induce_compl_ge`.
- **Subcritical walk-count weight vector (`lemma:weight_subcritical`)**:
  `sum_sq_adjMatrix_mulVec_le`, `sum_sq_adjMatrix_pow_mulVec_le`,
  `adjMatrix_pow_mulVec_ones_apply_le`, `sum_adjMatrix_pow_mulVec_ones_le`,
  `exists_subcritical_weight_vector`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2608_19145

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with
    | _ a₂ b₂ =>
      change s(f a₁, f b₁) = s(f a₂, f b₂) at h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf h1, hf h2]
      · rw [hf h1, hf h2, Sym2.eq_swap]

/-! ### 1. Vertex Weight Sums and Induced Subgraph Bridges -/

section NotationHelpers

variable {V : Type*}

/-- The total vertex weight `w(S) = ∑ x ∈ S, w x` on a finite vertex subset `S`. -/
def weightSum (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, w x

/-- Definitional unfolding of `weightSum`. -/
theorem weightSum_def (w : V → ℝ) (S : Finset V) :
    weightSum w S = ∑ x ∈ S, w x :=
  (rfl)

/-- The weight of the empty vertex set is `0`. -/
@[simp]
theorem weightSum_empty (w : V → ℝ) :
    weightSum w ∅ = 0 := by
  simp [weightSum_def]

/-- The weight of a singleton vertex set `{x}` is `w x`. -/
@[simp]
theorem weightSum_singleton (w : V → ℝ) (x : V) :
    weightSum w {x} = w x := by
  simp [weightSum_def]

/-- Inserting a fresh vertex adds its weight to `weightSum`. -/
@[simp]
theorem weightSum_insert [DecidableEq V] (w : V → ℝ) {x : V} {S : Finset V} (hx : x ∉ S) :
    weightSum w (insert x S) = w x + weightSum w S := by
  simp [weightSum_def, Finset.sum_insert hx]

/-- Additivity of `weightSum` over disjoint finsets. -/
theorem weightSum_union_disjoint [DecidableEq V] (w : V → ℝ) {S T : Finset V}
    (hST : Disjoint S T) :
    weightSum w (S ∪ T) = weightSum w S + weightSum w T := by
  simp [weightSum_def, Finset.sum_union hST]

/-- Weight sum of a set difference `T \ S` when `S ⊆ T`. -/
theorem weightSum_sdiff [DecidableEq V] (w : V → ℝ) {S T : Finset V} (hST : S ⊆ T) :
    weightSum w (T \ S) = weightSum w T - weightSum w S := by
  simp [weightSum_def, Finset.sum_sdiff_eq_sub hST]

/-- Nonnegativity of `weightSum` when all vertex weights in `S` are nonnegative. -/
theorem weightSum_nonneg {w : V → ℝ} {S : Finset V} (hw : ∀ x ∈ S, 0 ≤ w x) :
    0 ≤ weightSum w S :=
  Finset.sum_nonneg hw

/-- Monotonicity of `weightSum` under inclusion when weights are nonnegative on the larger set. -/
theorem weightSum_mono_on {w : V → ℝ} {S T : Finset V} (hw : ∀ x ∈ T, 0 ≤ w x)
    (hST : S ⊆ T) :
    weightSum w S ≤ weightSum w T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun x hx _ ↦ hw x hx

/-- Monotonicity of `weightSum` under inclusion for globally nonnegative weights. -/
theorem weightSum_mono {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) {S T : Finset V} (hST : S ⊆ T) :
    weightSum w S ≤ weightSum w T :=
  weightSum_mono_on (fun x _ ↦ hw x) hST

/-- If `w x ≤ 1` on `S`, then `weightSum w S ≤ S.card`. -/
theorem weightSum_le_card {w : V → ℝ} {S : Finset V} (hw : ∀ x ∈ S, w x ≤ 1) :
    weightSum w S ≤ (S.card : ℝ) := by
  simpa [weightSum_def] using Finset.sum_le_sum hw

/-- Complement weight identity `w(V \ S) = w(V) - w(S)` on a finite vertex type. -/
theorem weightSum_univ_sub_sdiff [Fintype V] [DecidableEq V] (w : V → ℝ) (S : Finset V) :
    weightSum w (Finset.univ \ S) = weightSum w Finset.univ - weightSum w S :=
  weightSum_sdiff w (Finset.subset_univ S)

/-- Additivity of `weightSum` in the weight function. -/
theorem weightSum_add (w₁ w₂ : V → ℝ) (S : Finset V) :
    weightSum (fun x ↦ w₁ x + w₂ x) S = weightSum w₁ S + weightSum w₂ S := by
  simp [weightSum_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `weightSum` in the weight function. -/
theorem weightSum_smul (c : ℝ) (w : V → ℝ) (S : Finset V) :
    weightSum (fun x ↦ c * w x) S = c * weightSum w S := by
  simp [weightSum_def, Finset.mul_sum]

/-- Pointwise comparison on `S` lifts to `weightSum`. -/
theorem weightSum_le_sum_of_le {w₁ w₂ : V → ℝ} {S : Finset V} (h : ∀ x ∈ S, w₁ x ≤ w₂ x) :
    weightSum w₁ S ≤ weightSum w₂ S :=
  Finset.sum_le_sum h

/-- A single nonnegative-weighted member contributes at most the total `weightSum`. -/
theorem le_weightSum_of_mem {w : V → ℝ} {S : Finset V} (hw : ∀ x ∈ S, 0 ≤ w x) {v : V}
    (hv : v ∈ S) :
    w v ≤ weightSum w S :=
  Finset.single_le_sum hw hv

/-- Uniform lower bound on `w` over `S` yields `S.card * c ≤ weightSum w S`. -/
theorem card_mul_le_weightSum {w : V → ℝ} {S : Finset V} {c : ℝ} (hc : ∀ x ∈ S, c ≤ w x) :
    (S.card : ℝ) * c ≤ weightSum w S := by
  simpa [weightSum_def, nsmul_eq_mul] using Finset.sum_le_sum hc

/-- The vertex-deleted induced subgraph `G - S`, defined as `G.induce (Sᶜ : Set V)`. -/
abbrev inducedGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph ↥(Sᶜ : Set V) :=
  G.induce (Sᶜ : Set V)

/-- Definitional unfolding of `inducedGraph`. -/
theorem inducedGraph_def (G : SimpleGraph V) (S : Finset V) :
    inducedGraph G S = G.induce (Sᶜ : Set V) :=
  rfl

/-- Adjacency characterization for `inducedGraph G S`. -/
theorem inducedGraph_adj (G : SimpleGraph V) (S : Finset V) (u v : ↥(Sᶜ : Set V)) :
    (inducedGraph G S).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

/-- Degree of a vertex in an induced subgraph is at most its ambient degree in `G`. -/
theorem degree_induce_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [Fintype S] [DecidableRel (G.induce S).Adj] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
  intro u hu
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu
  exact (Finset.mem_coe).mpr ((G.mem_neighborFinset v.1 u.1).mpr hu)

/-- Degree of `v ∉ S` in `G - S` equals the number of neighbors of `v` in `G` outside `S`. -/
theorem degree_induce_compl_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) [Fintype ↥(Sᶜ : Set V)]
    [DecidableRel (G.induce (Sᶜ : Set V)).Adj] (v : ↥(Sᶜ : Set V)) :
    (G.induce (Sᶜ : Set V)).degree v = (G.neighborFinset v.1 \ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v.1 u.1).mpr hu, u.2⟩
  · intro u hu
    obtain ⟨huN, huS⟩ := Finset.mem_sdiff.mp hu
    exact ⟨⟨u, huS⟩, ((G.induce (Sᶜ : Set V)).mem_neighborFinset v _).mpr
      ((G.mem_neighborFinset v.1 u).mp huN), rfl⟩

/-- Maximum degree of an induced subgraph is at most `G.maxDegree`. -/
theorem maxDegree_induce_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [SimpleGraph.maxDegree]
  · obtain ⟨v, hv⟩ := (G.induce S).exists_maximal_degree_vertex
    rw [hv]
    exact (degree_induce_le G S v).trans (G.degree_le_maxDegree v.1)

/-- Maximum degree of `G - S` is at most `G.maxDegree`. -/
theorem maxDegree_induce_compl_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    (G.induce (Sᶜ : Set V)).maxDegree ≤ G.maxDegree :=
  maxDegree_induce_le G (Sᶜ : Set V)

/-- Vertex deletion `G - S` cannot increase the adjacency spectral radius. -/
theorem adjSpectralRadius_induce_compl_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    (G.induce (Sᶜ : Set V)).adjSpectralRadius ≤ G.adjSpectralRadius :=
  G.adjSpectralRadius_induce_le (Sᶜ : Set V)

/-- The average degree `G.averageDegree` is at most `G.adjSpectralRadius`. -/
theorem averageDegree_le_adjSpectralRadius [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.averageDegree ≤ G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.averageDegree_eq_zero_of_isEmpty, G.adjSpectralRadius_isEmpty]
  · rw [G.averageDegree_eq_sum_degrees_div]
    exact G.avgDegree_le_adjSpectralRadius

/-- Deleting `S` removes at most `∑ x ∈ S, G.degree x` edges from `G` (natural-number form). -/
theorem card_edgeFinset_le_induce_compl_add_sum_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) [Fintype ↥(Sᶜ : Set V)]
    [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    G.edgeFinset.card ≤ (G.induce (Sᶜ : Set V)).edgeFinset.card + ∑ x ∈ S, G.degree x := by
  classical
  let Ekeep : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∉ S)
  have hkeep_eq : (G.induce (Sᶜ : Set V)).edgeFinset.card = Ekeep.card := by
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        change s(u.1, v.1) ∈ Ekeep
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Ekeep]
        refine ⟨he, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with hzu | hzv
        · exact hzu ▸ u.2
        · exact hzv ▸ v.2
    · intro e₁ _ e₂ _ h
      exact sym2_map_injective Subtype.val_injective h
    · intro e he
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Ekeep] at he
      rcases he with ⟨hadj, hnot⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∉ S := hnot u (Sym2.mem_mk_left u v)
        have hv : v ∉ S := hnot v (Sym2.mem_mk_right u v)
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
  have hdel_sub :
      G.edgeFinset \ Ekeep ⊆
        S.biUnion (fun x ↦ (G.neighborFinset x).image (fun y ↦ s(x, y))) := by
    intro e he
    obtain ⟨heG, heNot⟩ := Finset.mem_sdiff.mp he
    rw [SimpleGraph.mem_edgeFinset] at heG
    induction e using Sym2.ind with
    | _ u v =>
      have hex : ∃ z ∈ s(u, v), z ∈ S := by
        by_contra hnone
        push Not at hnone
        exact heNot (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr heG, hnone⟩)
      obtain ⟨z, hzmem, hzS⟩ := hex
      simp only [Finset.mem_biUnion, Finset.mem_image]
      rcases Sym2.mem_iff.mp hzmem with hzu | hzv
      · exact ⟨u, hzu ▸ hzS, v, (G.mem_neighborFinset u v).mpr heG, rfl⟩
      · exact ⟨v, hzv ▸ hzS, u, (G.mem_neighborFinset v u).mpr heG.symm, Sym2.eq_swap⟩
  have hdel_le : (G.edgeFinset \ Ekeep).card ≤ ∑ x ∈ S, G.degree x := by
    calc
      (G.edgeFinset \ Ekeep).card
        ≤ (S.biUnion (fun x ↦ (G.neighborFinset x).image (fun y ↦ s(x, y)))).card :=
            Finset.card_le_card hdel_sub
      _ ≤ ∑ x ∈ S, ((G.neighborFinset x).image (fun y ↦ s(x, y))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ x ∈ S, (G.neighborFinset x).card :=
            Finset.sum_le_sum fun x _ ↦ Finset.card_image_le
      _ = ∑ x ∈ S, G.degree x :=
            Finset.sum_congr rfl fun x _ ↦ G.card_neighborFinset_eq_degree x
  have hpart : Ekeep.card + (G.edgeFinset \ Ekeep).card = G.edgeFinset.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

/-- Edge lower bound under vertex deletion: `e(G) - ∑ x ∈ S, d_G(x) ≤ e(G - S)`. -/
theorem card_edgeFinset_induce_compl_ge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    (G.edgeFinset.card : ℝ) - ∑ x ∈ S, (G.degree x : ℝ) ≤
      ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ) := by
  have hnat := card_edgeFinset_le_induce_compl_add_sum_degree G S
  have hreal : (G.edgeFinset.card : ℝ) ≤
      ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ) + ∑ x ∈ S, (G.degree x : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Twice-edges lower bound under vertex deletion:
`2 * e(G) - 2 * ∑ x ∈ S, d_G(x) ≤ 2 * e(G - S)`. -/
theorem two_mul_card_edgeFinset_sub_le_induce_compl [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) [Fintype ↥(Sᶜ : Set V)]
    [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    2 * (G.edgeFinset.card : ℝ) - 2 * ∑ x ∈ S, (G.degree x : ℝ) ≤
      2 * ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ) := by
  linarith [card_edgeFinset_induce_compl_ge G S]

private lemma card_edgeFinset_induce_union_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (C : Finset ↥(Sᶜ : Set V)) :
    ((G.induce (Sᶜ : Set V)).induce (Cᶜ : Set ↥(Sᶜ : Set V))).edgeFinset.card =
      (G.induce ((S ∪ C.image Subtype.val : Finset V)ᶜ : Set V)).edgeFinset.card := by
  let f : ↥(Cᶜ : Set ↥(Sᶜ : Set V)) → ↥((S ∪ C.image Subtype.val : Finset V)ᶜ : Set V) :=
    fun x ↦ ⟨x.1.1, by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
        Subtype.exists, not_or, not_exists]
      refine ⟨x.1.2, fun a ha hmem ↦ x.2 ?_⟩
      rcases hmem with ⟨haC, hax⟩
      have hxa : x.1 = ⟨a, ha⟩ := Subtype.ext hax.symm
      exact hxa ▸ haC⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext hval)
  refine Finset.card_bij (fun e _ ↦ e.map f) ?_ (fun _ _ _ _ h ↦ sym2_map_injective hf_inj h) ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      exact SimpleGraph.mem_edgeFinset.mpr he
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huS : u.1 ∉ S := fun h ↦ u.2 (Finset.mem_union_left _ h)
      have hvS : v.1 ∉ S := fun h ↦ v.2 (Finset.mem_union_left _ h)
      have huC : (⟨u.1, huS⟩ : ↥(Sᶜ : Set V)) ∉ C := fun h ↦
        u.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
      have hvC : (⟨v.1, hvS⟩ : ↥(Sᶜ : Set V)) ∉ C := fun h ↦
        v.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))
      refine ⟨s(⟨⟨u.1, huS⟩, huC⟩, ⟨⟨v.1, hvS⟩, hvC⟩), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩

/-- Incremental edge deletion bound in `G - S` upon removing `C : Finset ↥(Sᶜ : Set V)`. -/
theorem card_edgeFinset_induce_union_compl_ge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (C : Finset ↥(Sᶜ : Set V)) :
    ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ) -
        ∑ x ∈ C, ((G.induce (Sᶜ : Set V)).degree x : ℝ) ≤
      ((G.induce ((S ∪ C.image Subtype.val : Finset V)ᶜ : Set V)).edgeFinset.card : ℝ) := by
  have hstep := card_edgeFinset_induce_compl_ge (G.induce (Sᶜ : Set V)) C
  have heq : (((G.induce (Sᶜ : Set V)).induce (Cᶜ : Set ↥(Sᶜ : Set V))).edgeFinset.card : ℝ) =
      ((G.induce ((S ∪ C.image Subtype.val : Finset V)ᶜ : Set V)).edgeFinset.card : ℝ) := by
    exact_mod_cast card_edgeFinset_induce_union_eq G S C
  linarith

/-- Incremental edge deletion bound upon removing `C : Finset V` from `G - S`, counting only
incident degrees inside `G - S`. -/
theorem card_edgeFinset_induce_union_compl_ge' [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S C : Finset V) :
    ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ) -
        ∑ x ∈ C with x ∉ S, ((G.neighborFinset x \ S).card : ℝ) ≤
      ((G.induce ((S ∪ C : Finset V)ᶜ : Set V)).edgeFinset.card : ℝ) := by
  let Csub : Finset ↥(Sᶜ : Set V) := Finset.univ.filter (fun x : ↥(Sᶜ : Set V) ↦ x.1 ∈ C)
  have hS_union : S ∪ Csub.image Subtype.val = S ∪ C := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Subtype.exists, Csub]
    constructor
    · rintro (h | ⟨a, _, haC, rfl⟩)
      · exact Or.inl h
      · exact Or.inr haC
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hxS : x ∈ S
        · exact Or.inl hxS
        · exact Or.inr ⟨x, hxS, h, rfl⟩
  have hsum_eq : ∑ x ∈ Csub, ((G.induce (Sᶜ : Set V)).degree x : ℝ) =
      ∑ x ∈ C with x ∉ S, ((G.neighborFinset x \ S).card : ℝ) := by
    refine Finset.sum_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Csub] at hx
      exact Finset.mem_filter.mpr ⟨hx, x.2⟩
    · intro x hx
      obtain ⟨hxC, hxS⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC⟩, rfl⟩
    · intro x _
      exact congrArg Nat.cast (degree_induce_compl_eq G S x)
  have hstep := card_edgeFinset_induce_union_compl_ge G S Csub
  rw [hS_union, hsum_eq] at hstep
  exact hstep

/-- Telescoping edge lower bound over iterated vertex deletions `S (i + 1) = S i ∪ C i`. -/
theorem card_edgeFinset_induce_seq_ge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S C : ℕ → Finset V) (hS0 : S 0 = ∅)
    (hSstep : ∀ i, S (i + 1) = S i ∪ C i) (t : ℕ) :
    (G.edgeFinset.card : ℝ) -
        ∑ i ∈ Finset.range t, ∑ x ∈ C i with x ∉ S i, ((G.neighborFinset x \ S i).card : ℝ) ≤
      ((G.induce ((S t : Finset V)ᶜ : Set V)).edgeFinset.card : ℝ) := by
  induction t with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    rw [hS0]
    have hcard : G.edgeFinset.card ≤ (G.induce ((∅ : Finset V)ᶜ : Set V)).edgeFinset.card := by
      have h := card_edgeFinset_le_induce_compl_add_sum_degree G ∅
      simpa using h
    exact_mod_cast hcard
  | succ t ih =>
    have hstep := card_edgeFinset_induce_union_compl_ge' G (S t) (C t)
    rw [← hSstep t] at hstep
    rw [Finset.sum_range_succ]
    linarith

/-- The remaining vertex count in `G - S` is at most `Fintype.card V`. -/
theorem card_induce_compl_le [Fintype V] (S : Finset V) [Fintype ↥(Sᶜ : Set V)] :
    Fintype.card ↥(Sᶜ : Set V) ≤ Fintype.card V :=
  Fintype.card_subtype_le _

end NotationHelpers

/-! ### 2. Perron–Frobenius and Rayleigh Quotient (`prop:perron_frobenius`) -/

section PerronFrobenius

variable {V : Type*} [Fintype V]

/-- Entrywise expansion of the adjacency-matrix eigenvector equation `A_G w = λ w`. -/
theorem neighbor_sum_eq_of_adjMatrix_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} {lam : ℝ} (heig : G.adjMatrix ℝ *ᵥ w = lam • w) (x : V) :
    ∑ y ∈ G.neighborFinset x, w y = lam * w x := by
  have hrow := congrFun heig x
  simpa [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] using hrow

/-- Rayleigh quotient upper bound: `(xᵀ A_G x) / (xᵀ x) ≤ λ(G)` for every nonzero `x`. -/
theorem rayleighQuotient_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx : x ≠ 0) :
    (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x) ≤ G.adjSpectralRadius := by
  have hx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  exact (div_le_iff₀ hx_pos).mpr (G.adjSpectralRadius_dotProduct_mulVec_le x)

/-- Attainment of the Rayleigh quotient maximum at a Perron eigenvector of `G`. -/
theorem exists_rayleighQuotient_eq_adjSpectralRadius [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ x : V → ℝ, x ≠ 0 ∧ (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x) = G.adjSpectralRadius := by
  obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := by
    intro hzero
    simp [hzero] at hv1
  refine ⟨v, hv_ne, ?_⟩
  rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, div_one]

/-- Rayleigh quotient characterization of `λ(G)`:
`λ(G) = sup_{x ≠ 0} (xᵀ A_G x) / (xᵀ x)`. -/
theorem adjSpectralRadius_eq_sSup_rayleighQuotient [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius =
      sSup {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x)} := by
  symm
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨x, hx, hval⟩ := exists_rayleighQuotient_eq_adjSpectralRadius G
    exact ⟨x, hx, hval.symm⟩
  · rintro r ⟨x, hx, rfl⟩
    exact rayleighQuotient_le_adjSpectralRadius G hx

/-- Existence of a `[0, 1]`-valued `ℓ_∞`-normalized nonnegative eigenvector for `λ(G)`. -/
theorem exists_linf_unit_nonneg_eigenvector_adjSpectralRadius [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ w : V → ℝ, (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) ∧
      G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w ∧ (∃ v, w v = 1) := by
  obtain ⟨u, hu_nn, hu1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hv_pos : 0 < u v := by
    by_contra hle
    push Not at hle
    have hu0 : u = 0 := funext fun x ↦
      le_antisymm ((hv_max x (Finset.mem_univ x)).trans hle) (hu_nn x)
    simp [hu0] at hu1
  let w : V → ℝ := (u v)⁻¹ • u
  refine ⟨w, fun x ↦ ⟨mul_nonneg (inv_nonneg.mpr hv_pos.le) (hu_nn x), ?_⟩, ?_, ⟨v, ?_⟩⟩
  · simpa [w, inv_mul_eq_div] using (div_le_one hv_pos).mpr (hv_max x (Finset.mem_univ x))
  · rw [Matrix.mulVec_smul, heig, smul_comm]
  · simp [w, hv_pos.ne']

end PerronFrobenius

/-! ### 3. Small Sets Expand in Weight (`lemma:small_sets_expand`) -/

section SmallSetsExpand

/-- **Lemma (`lemma:small_sets_expand`)**: If `w ∈ [0, 1]^V` satisfies
`∑ y ∈ N(x), w y ≥ λ w x` everywhere, then any `S` with `|S| ≤ γ λ` satisfies
`∑ x ∈ S, ∑ y ∈ N(x) \ S, w y ≥ (1 - γ) λ w(S)`. -/
theorem small_sets_expand_weight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {γ lam : ℝ} (_hγ0 : 0 < γ) (_hγ1 : γ ≤ 1) (_hlam : 0 < lam)
    {w : V → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (heig : ∀ x, lam * w x ≤ ∑ y ∈ G.neighborFinset x, w y)
    {S : Finset V} (hS : (S.card : ℝ) ≤ γ * lam) :
    (1 - γ) * lam * weightSum w S ≤
      ∑ x ∈ S, ∑ y ∈ G.neighborFinset x with y ∉ S, w y := by
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ (hw x).1
  have hpoint : ∀ x ∈ S, lam * w x - weightSum w S ≤
      ∑ y ∈ G.neighborFinset x with y ∉ S, w y := by
    intro x _
    have hsplit : ∑ y ∈ G.neighborFinset x with y ∉ S, w y +
        ∑ y ∈ G.neighborFinset x with y ∈ S, w y = ∑ y ∈ G.neighborFinset x, w y := by
      simpa [not_not] using
        Finset.sum_filter_add_sum_filter_not (G.neighborFinset x) (fun y ↦ y ∉ S) w
    have hcap : ∑ y ∈ G.neighborFinset x with y ∈ S, w y ≤ weightSum w S := by
      rw [weightSum_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ ↦ hw_nn y)
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    linarith [heig x]
  have hsum : ∑ x ∈ S, (lam * w x - weightSum w S) ≤
      ∑ x ∈ S, ∑ y ∈ G.neighborFinset x with y ∉ S, w y :=
    Finset.sum_le_sum hpoint
  have hcalc : ∑ x ∈ S, (lam * w x - weightSum w S) =
      lam * weightSum w S - (S.card : ℝ) * weightSum w S := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, weightSum_def, Finset.sum_const, nsmul_eq_mul]
  have hwS_nn : 0 ≤ weightSum w S := weightSum_nonneg fun x _ ↦ hw_nn x
  have htail :
      (1 - γ) * lam * weightSum w S ≤ lam * weightSum w S - (S.card : ℝ) * weightSum w S := by
    nlinarith [mul_le_mul_of_nonneg_right hS hwS_nn]
  exact htail.trans (hcalc ▸ hsum)

end SmallSetsExpand

/-! ### 4. Spectral Radius Stability (`lemma:spectral_radius_stability`) -/

section SpectralRadiusStability

private lemma dotProduct_adjMatrix_sub_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (heig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w) (S : Finset V)
    [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    let u : ↥(Sᶜ : Set V) → ℝ := fun x ↦ w x.1
    w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) - u ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ u) ≤
      2 * G.adjSpectralRadius * weightSum w S := by
  classical
  intro u
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ (hw x).1
  have hw_le : ∀ x, w x ≤ 1 := fun x ↦ (hw x).2
  have hG_expand : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
      ∑ x : V, ∑ y : V, (if G.Adj x y then (1 : ℝ) else 0) * (w x * w y) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have hu_expand : u ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ u) =
      ∑ x : ↥(Sᶜ : Set V), ∑ y : ↥(Sᶜ : Set V),
        (if G.Adj x.1 y.1 then (1 : ℝ) else 0) * (w x.1 * w y.1) := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, SimpleGraph.induce_adj,
      Finset.mul_sum, u]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have hu_compl : u ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ u) =
      ∑ x ∈ Finset.univ \ S, ∑ y ∈ Finset.univ \ S,
        (if G.Adj x y then (1 : ℝ) else 0) * (w x * w y) := by
    rw [hu_expand]
    let f : V → ℝ := fun x ↦ ∑ y ∈ Finset.univ \ S,
      (if G.Adj x y then (1 : ℝ) else 0) * (w x * w y)
    have houter : (∑ x : ↥(Sᶜ : Set V), ∑ y : ↥(Sᶜ : Set V),
        (if G.Adj x.1 y.1 then (1 : ℝ) else 0) * (w x.1 * w y.1)) =
        ∑ x : ↥(Sᶜ : Set V), f x.1 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      refine Finset.sum_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
      · intro y _
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩
      · intro y hy
        exact ⟨⟨y, (Finset.mem_sdiff.mp hy).2⟩, Finset.mem_univ _, rfl⟩
      · intro y _
        rfl
    rw [houter]
    refine Finset.sum_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
    · intro x _
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩
    · intro x hx
      exact ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩, Finset.mem_univ _, rfl⟩
    · intro x _
      rfl
  let g : V × V → ℝ := fun p ↦ (if G.Adj p.1 p.2 then (1 : ℝ) else 0) * (w p.1 * w p.2)
  have hg_nn : ∀ p : V × V, 0 ≤ g p := fun p ↦
    mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (hw_nn p.1) (hw_nn p.2))
  have hsub_prod :
      w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) - u ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ u) =
        ∑ p ∈ (Finset.univ : Finset (V × V)) \
          ((Finset.univ \ S) ×ˢ (Finset.univ \ S)), g p := by
    rw [hG_expand, hu_compl, ← Fintype.sum_prod_type', ← Finset.sum_product']
    have hsub : (Finset.univ \ S) ×ˢ (Finset.univ \ S) ⊆ (Finset.univ : Finset (V × V)) :=
      Finset.subset_univ _
    linarith [Finset.sum_sdiff hsub (f := g)]
  let A : Finset (V × V) := S ×ˢ Finset.univ
  let B : Finset (V × V) := Finset.univ ×ˢ S
  have hcover : (Finset.univ : Finset (V × V)) \
      ((Finset.univ \ S) ×ˢ (Finset.univ \ S)) ⊆ A ∪ B := by
    rintro ⟨x, y⟩ hp
    rw [Finset.mem_sdiff, Finset.mem_product, Finset.mem_sdiff, Finset.mem_sdiff,
      not_and_or] at hp
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and, A, B]
    rcases hp.2 with hnx | hny
    · exact Or.inl (by by_contra hnxS; exact hnx ⟨Finset.mem_univ x, hnxS⟩)
    · exact Or.inr (by by_contra hnyS; exact hny ⟨Finset.mem_univ y, hnyS⟩)
  have hsum_A : ∑ p ∈ A, g p = G.adjSpectralRadius * ∑ x ∈ S, w x ^ 2 := by
    simp only [A, Finset.sum_product, g]
    have hrow : ∀ x ∈ S,
        (∑ y : V, (if G.Adj x y then (1 : ℝ) else 0) * (w x * w y)) =
          G.adjSpectralRadius * w x ^ 2 := by
      intro x _
      have hneig := neighbor_sum_eq_of_adjMatrix_mulVec G heig x
      have hmul : (∑ y : V, (if G.Adj x y then (1 : ℝ) else 0) * (w x * w y)) =
          w x * ∑ y : V, (if G.Adj x y then (1 : ℝ) else 0) * w y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      have hadj : (∑ y : V, (if G.Adj x y then (1 : ℝ) else 0) * w y) =
          ∑ y ∈ G.neighborFinset x, w y := by
        have hterm : ∀ y : V, (if G.Adj x y then (1 : ℝ) else 0) * w y =
            if G.Adj x y then w y else 0 := fun y ↦ by split_ifs <;> ring
        simp_rw [hterm, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext y; simp) fun y _ ↦ rfl
      rw [hmul, hadj, hneig]
      ring
    rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum]
  have hsum_B : ∑ p ∈ B, g p = ∑ p ∈ A, g p := by
    simp only [A, B, Finset.sum_product, g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [G.adj_comm x y]
    ring
  have hAB : ∑ p ∈ A ∪ B, g p ≤ ∑ p ∈ A, g p + ∑ p ∈ B, g p := by
    have hdiff : ∑ p ∈ A ∪ B, g p = ∑ p ∈ A, g p + ∑ p ∈ B \ A, g p := by
      have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union hdisj]
    have hleB : ∑ p ∈ B \ A, g p ≤ ∑ p ∈ B, g p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ ↦ hg_nn p
    linarith
  have hle_sum : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) - u ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ u) ≤
      2 * G.adjSpectralRadius * ∑ x ∈ S, w x ^ 2 := by
    have hsub_le : ∑ p ∈ (Finset.univ : Finset (V × V)) \
        ((Finset.univ \ S) ×ˢ (Finset.univ \ S)), g p ≤ ∑ p ∈ A ∪ B, g p :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ ↦ hg_nn p
    linarith [hsub_prod, hsub_le, hAB, hsum_A, hsum_B]
  have hsq_le : ∑ x ∈ S, w x ^ 2 ≤ weightSum w S := by
    rw [weightSum_def]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    nlinarith [hw_nn x, hw_le x]
  have hmul :=
    mul_le_mul_of_nonneg_left hsq_le (mul_nonneg zero_le_two G.adjSpectralRadius_nonneg)
  linarith

/-- Spectral radius stability in terms of `w ⬝ᵥ w`:
`(1 - 2 w(S) / (w ⬝ᵥ w)) * λ(G) ≤ λ(G - S)`. -/
theorem adjSpectralRadius_induce_compl_ge_dotProduct {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (heig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w) (hw_ne : w ≠ 0) (S : Finset V)
    [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    (1 - 2 * weightSum w S / (w ⬝ᵥ w)) * G.adjSpectralRadius ≤
      (G.induce (Sᶜ : Set V)).adjSpectralRadius := by
  let u : ↥(Sᶜ : Set V) → ℝ := fun x ↦ w x.1
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  have hG_eq : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = G.adjSpectralRadius * (w ⬝ᵥ w) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have hu_ray : u ⬝ᵥ ((G.induce (Sᶜ : Set V)).adjMatrix ℝ *ᵥ u) ≤
      (G.induce (Sᶜ : Set V)).adjSpectralRadius * (u ⬝ᵥ u) :=
    (G.induce (Sᶜ : Set V)).adjSpectralRadius_dotProduct_mulVec_le u
  have hu_dot_le : u ⬝ᵥ u ≤ w ⬝ᵥ w := by
    classical
    simp only [dotProduct, u]
    have hinj : Function.Injective (Subtype.val : ↥(Sᶜ : Set V) → V) := Subtype.val_injective
    calc
      ∑ x : ↥(Sᶜ : Set V), w x.1 * w x.1
        = ∑ y ∈ Finset.univ.image (Subtype.val : ↥(Sᶜ : Set V) → V), w y * w y := by
            rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      _ ≤ ∑ y : V, w y * w y := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
            intro y _ _
            exact mul_self_nonneg (w y)
  have hdiff := dotProduct_adjMatrix_sub_induce_le G hw heig S
  dsimp only at hdiff
  have hlam_nn : 0 ≤ (G.induce (Sᶜ : Set V)).adjSpectralRadius :=
    SimpleGraph.adjSpectralRadius_nonneg _
  have hu_le_w : (G.induce (Sᶜ : Set V)).adjSpectralRadius * (u ⬝ᵥ u) ≤
      (G.induce (Sᶜ : Set V)).adjSpectralRadius * (w ⬝ᵥ w) :=
    mul_le_mul_of_nonneg_left hu_dot_le hlam_nn
  have hmul_ww : (G.adjSpectralRadius - (G.induce (Sᶜ : Set V)).adjSpectralRadius) * (w ⬝ᵥ w) ≤
      2 * G.adjSpectralRadius * weightSum w S := by
    linarith [hG_eq, hu_ray, hu_le_w, hdiff]
  have hdiv : G.adjSpectralRadius - (G.induce (Sᶜ : Set V)).adjSpectralRadius ≤
      2 * G.adjSpectralRadius * weightSum w S / (w ⬝ᵥ w) :=
    (le_div_iff₀ hw_pos).mpr hmul_ww
  have hrhs : (1 - 2 * weightSum w S / (w ⬝ᵥ w)) * G.adjSpectralRadius =
      G.adjSpectralRadius - 2 * G.adjSpectralRadius * weightSum w S / (w ⬝ᵥ w) := by
    ring
  linarith

/-- **Lemma (`lemma:spectral_radius_stability`)**: If `w ∈ [0, 1]^V` is an eigenvector for
`λ(G)` with `‖w‖_∞ = 1` and `λ(G) ≥ K √Δ(G)` (`K > 0`), then for every `S : Finset V`,
`λ(G - S) ≥ (1 - 2 w(S) / K^2) λ(G)`. -/
theorem adjSpectralRadius_induce_compl_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (heig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w) (hw_max : ∃ v, w v = 1)
    {K : ℝ} (hK : 0 < K) (hlamK : K * Real.sqrt (G.maxDegree : ℝ) ≤ G.adjSpectralRadius)
    (S : Finset V) [Fintype ↥(Sᶜ : Set V)] [DecidableRel (G.induce (Sᶜ : Set V)).Adj] :
    (1 - 2 * weightSum w S / K ^ 2) * G.adjSpectralRadius ≤
      (G.induce (Sᶜ : Set V)).adjSpectralRadius := by
  rcases eq_or_lt_of_le G.adjSpectralRadius_nonneg with hlam0 | hlam_pos
  · rw [← hlam0, mul_zero]
    exact SimpleGraph.adjSpectralRadius_nonneg _
  · obtain ⟨v, hv⟩ := hw_max
    have hw_ne : w ≠ 0 := by
      intro hzero
      simp [hzero] at hv
    have hbase := adjSpectralRadius_induce_compl_ge_dotProduct G hw heig hw_ne S
    have hsum_v : ∑ y ∈ G.neighborFinset v, w y = G.adjSpectralRadius := by
      have h := neighbor_sum_eq_of_adjMatrix_mulVec G heig v
      simpa [hv] using h
    have hv_deg_pos : 0 < G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne] at hsum_v
      linarith
    have hmax_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hv_deg_pos (G.degree_le_maxDegree v)
    have hcs :
        G.adjSpectralRadius ^ 2 ≤ (G.degree v : ℝ) * ∑ y ∈ G.neighborFinset v, w y ^ 2 := by
      rw [← hsum_v, ← G.card_neighborFinset_eq_degree]
      exact sq_sum_le_card_mul_sum_sq
    have hsub_dot : ∑ y ∈ G.neighborFinset v, w y ^ 2 ≤ w ⬝ᵥ w := by
      simp only [dotProduct, sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun y _ _ ↦ mul_self_nonneg (w y)
    have hdeg_le : (G.degree v : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (G.degree_le_maxDegree v)
    have hlam_sq : G.adjSpectralRadius ^ 2 ≤ (w ⬝ᵥ w) * (G.maxDegree : ℝ) := by
      have h1 : (G.degree v : ℝ) * ∑ y ∈ G.neighborFinset v, w y ^ 2 ≤
          (G.maxDegree : ℝ) * (w ⬝ᵥ w) :=
        mul_le_mul hdeg_le hsub_dot (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hmax_pos.le
      linarith [hcs, h1]
    have hK_sq : K ^ 2 * (G.maxDegree : ℝ) ≤ G.adjSpectralRadius ^ 2 := by
      have hmul_nn : 0 ≤ K * Real.sqrt (G.maxDegree : ℝ) :=
        mul_nonneg hK.le (Real.sqrt_nonneg _)
      have hpow := pow_le_pow_left₀ hmul_nn hlamK 2
      rw [mul_pow, Real.sq_sqrt hmax_pos.le] at hpow
      exact hpow
    have hK_le_dot : K ^ 2 ≤ w ⬝ᵥ w :=
      le_of_mul_le_mul_right (hK_sq.trans hlam_sq) hmax_pos
    have hK2_pos : 0 < K ^ 2 := sq_pos_of_pos hK
    have hwS_nn : 0 ≤ weightSum w S := weightSum_nonneg fun x _ ↦ (hw x).1
    have hdiv_le : 2 * weightSum w S / (w ⬝ᵥ w) ≤ 2 * weightSum w S / K ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) hK2_pos hK_le_dot
    have hcoef : 1 - 2 * weightSum w S / K ^ 2 ≤ 1 - 2 * weightSum w S / (w ⬝ᵥ w) := by
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef hlam_pos.le).trans hbase

end SpectralRadiusStability

/-! ### 5. Weight Vector for the Subcritical Regime (`lemma:weight_subcritical`) -/

section SubcriticalWeights

open scoped Matrix.Norms.L2Operator in
/-- Euclidean `ℓ_2` step bound: `‖A_G z‖_2^2 ≤ λ(G)^2 ‖z‖_2^2`. -/
theorem sum_sq_adjMatrix_mulVec_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V → ℝ) :
    ∑ i : V, ((G.adjMatrix ℝ *ᵥ z) i) ^ 2 ≤ G.adjSpectralRadius ^ 2 * ∑ i : V, z i ^ 2 := by
  classical
  have hle : ‖WithLp.toLp 2 (G.adjMatrix ℝ *ᵥ z)‖ ≤
      G.adjSpectralRadius * ‖WithLp.toLp 2 z‖ := by
    rw [← Matrix.toEuclideanCLM_toLp (n := V) (𝕜 := ℝ) (G.adjMatrix ℝ) z,
      ← G.spectralRadius_eq_adjSpectralRadius,
      ← G.l2_opNorm_adjMatrix_eq_spectralRadius,
      ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) (G.adjMatrix ℝ)]
    exact (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (G.adjMatrix ℝ)).le_opNorm
      (WithLp.toLp 2 z)
  have hsq : ‖WithLp.toLp 2 (G.adjMatrix ℝ *ᵥ z)‖ ^ 2 ≤
      (G.adjSpectralRadius * ‖WithLp.toLp 2 z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

/-- Iterated `ℓ_2` walk-matrix bound: `‖A_G^k z‖_2^2 ≤ λ(G)^(2k) ‖z‖_2^2`. -/
theorem sum_sq_adjMatrix_pow_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (z : V → ℝ) :
    ∑ i : V, (((G.adjMatrix ℝ ^ k) *ᵥ z) i) ^ 2 ≤
      G.adjSpectralRadius ^ (2 * k) * ∑ i : V, z i ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmulVec :
        (G.adjMatrix ℝ ^ (k + 1)) *ᵥ z = G.adjMatrix ℝ *ᵥ ((G.adjMatrix ℝ ^ k) *ᵥ z) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hmulVec]
    have hstep := sum_sq_adjMatrix_mulVec_le G ((G.adjMatrix ℝ ^ k) *ᵥ z)
    have hmul := mul_le_mul_of_nonneg_left ih (sq_nonneg G.adjSpectralRadius)
    have hpow : G.adjSpectralRadius ^ 2 * G.adjSpectralRadius ^ (2 * k) =
        G.adjSpectralRadius ^ (2 * (k + 1)) := by
      rw [← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]
    exact hstep.trans (hmul.trans_eq (by rw [← mul_assoc, hpow]))

/-- Walk-count bound `W_x^(m + 1) ≤ λ(G)^m √(|V| Δ(G))` via Cauchy–Schwarz and the `ℓ_2`
operator norm of `A_G`. -/
theorem adjMatrix_pow_mulVec_ones_apply_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (x : V) :
    ((G.adjMatrix ℝ ^ (m + 1)) *ᵥ (fun _ ↦ 1)) x ≤
      G.adjSpectralRadius ^ m * Real.sqrt ((Fintype.card V : ℝ) * (G.maxDegree : ℝ)) := by
  let ones : V → ℝ := fun _ ↦ 1
  let b : V → ℝ := (G.adjMatrix ℝ ^ m) *ᵥ ones
  have hsplit : ((G.adjMatrix ℝ ^ (m + 1)) *ᵥ ones) x =
      ∑ y : V, G.adjMatrix ℝ x y * b y := by
    have hmv :
        (G.adjMatrix ℝ ^ (m + 1)) *ᵥ ones = G.adjMatrix ℝ *ᵥ b := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hmv]
    simp [Matrix.mulVec, dotProduct]
  have hcs : (((G.adjMatrix ℝ ^ (m + 1)) *ᵥ ones) x) ^ 2 ≤
      (∑ y : V, (G.adjMatrix ℝ x y) ^ 2) * ∑ y : V, b y ^ 2 := by
    rw [hsplit]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y ↦ G.adjMatrix ℝ x y) b
  have hrow : ∑ y : V, (G.adjMatrix ℝ x y) ^ 2 = (G.degree x : ℝ) := by
    have hterm : ∀ y : V, (G.adjMatrix ℝ x y) ^ 2 = if G.Adj x y then (1 : ℝ) else 0 := by
      intro y
      simp only [SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
    simp_rw [hterm, ← Finset.sum_filter]
    have hfil : Finset.univ.filter (fun y : V ↦ G.Adj x y) = G.neighborFinset x := by
      ext y; simp
    rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
  have hb_sq : ∑ y : V, b y ^ 2 ≤ G.adjSpectralRadius ^ (2 * m) * (Fintype.card V : ℝ) := by
    have h := sum_sq_adjMatrix_pow_mulVec_le G m ones
    simpa [ones, b] using h
  have hdeg_le : (G.degree x : ℝ) ≤ (G.maxDegree : ℝ) :=
    Nat.cast_le.mpr (G.degree_le_maxDegree x)
  have hprod : ((G.adjMatrix ℝ ^ (m + 1)) *ᵥ ones) x ^ 2 ≤
      (G.adjSpectralRadius ^ m * Real.sqrt ((Fintype.card V : ℝ) * (G.maxDegree : ℝ))) ^ 2 := by
    have h1 : (G.degree x : ℝ) * ∑ y : V, b y ^ 2 ≤
        (G.maxDegree : ℝ) * (G.adjSpectralRadius ^ (2 * m) * (Fintype.card V : ℝ)) :=
      mul_le_mul hdeg_le hb_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
    have h2 : (G.maxDegree : ℝ) * (G.adjSpectralRadius ^ (2 * m) * (Fintype.card V : ℝ)) =
        (G.adjSpectralRadius ^ m * Real.sqrt ((Fintype.card V : ℝ) * (G.maxDegree : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), ← pow_mul]
      ring
    have h1' : (∑ y : V, (G.adjMatrix ℝ x y) ^ 2) * ∑ y : V, b y ^ 2 ≤
        (G.maxDegree : ℝ) * (G.adjSpectralRadius ^ (2 * m) * (Fintype.card V : ℝ)) := by
      rw [hrow]
      exact h1
    exact hcs.trans (h1'.trans_eq h2)
  have hrhs_nn : 0 ≤ G.adjSpectralRadius ^ m *
      Real.sqrt ((Fintype.card V : ℝ) * (G.maxDegree : ℝ)) :=
    mul_nonneg (pow_nonneg G.adjSpectralRadius_nonneg _) (Real.sqrt_nonneg _)
  exact (Real.le_sqrt_of_sq_le hprod).trans_eq (Real.sqrt_sq hrhs_nn)

/-- Total length-`k` walk bound `1ᵀ A_G^k 1 ≤ λ(G)^k |V|`. -/
theorem sum_adjMatrix_pow_mulVec_ones_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∑ x : V, ((G.adjMatrix ℝ ^ k) *ᵥ (fun _ ↦ 1)) x ≤
      G.adjSpectralRadius ^ k * (Fintype.card V : ℝ) := by
  let ones : V → ℝ := fun _ ↦ 1
  let b : V → ℝ := (G.adjMatrix ℝ ^ k) *ᵥ ones
  have hcs : (∑ x : V, b x) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ x : V, b x ^ 2 := by
    simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := b)
  have hb_sq : ∑ x : V, b x ^ 2 ≤ G.adjSpectralRadius ^ (2 * k) * (Fintype.card V : ℝ) := by
    simpa [ones, b] using sum_sq_adjMatrix_pow_mulVec_le G k ones
  have hsq : (∑ x : V, b x) ^ 2 ≤ (G.adjSpectralRadius ^ k * (Fintype.card V : ℝ)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hb_sq (Nat.cast_nonneg (Fintype.card V))
    have h2 : (Fintype.card V : ℝ) * (G.adjSpectralRadius ^ (2 * k) * (Fintype.card V : ℝ)) =
        (G.adjSpectralRadius ^ k * (Fintype.card V : ℝ)) ^ 2 := by
      rw [mul_pow, ← pow_mul]
      ring
    exact hcs.trans (h1.trans_eq h2)
  have hrhs_nn : 0 ≤ G.adjSpectralRadius ^ k * (Fintype.card V : ℝ) :=
    mul_nonneg (pow_nonneg G.adjSpectralRadius_nonneg _) (Nat.cast_nonneg _)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq hrhs_nn)

private lemma adjMatrix_pow_mulVec_ones_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (x : V) :
    0 ≤ ((G.adjMatrix ℝ ^ k) *ᵥ (fun _ ↦ 1)) x := by
  simp only [Matrix.mulVec, dotProduct, mul_one]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  exact Nat.cast_nonneg _

/-- **Lemma (`lemma:weight_subcritical`)**: For every `0 < ε ≤ 1` and nonempty finite graph `G`,
there exists `w ∈ [0, 1]^V` such that for all `x ∈ V`,
`ε λ(G) / (2 √(|V| Δ(G))) ≤ w x` and `∑ y ∈ N(x), w y ≤ (1 + ε) λ(G) w x`. -/
theorem exists_subcritical_weight_vector {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ w : V → ℝ, (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, ε * G.adjSpectralRadius /
          (2 * Real.sqrt ((Fintype.card V : ℝ) * (G.maxDegree : ℝ))) ≤ w x) ∧
      (∀ x, ∑ y ∈ G.neighborFinset x, w y ≤ (1 + ε) * G.adjSpectralRadius * w x) := by
  classical
  rcases eq_or_lt_of_le G.adjSpectralRadius_nonneg with hlam0 | hlam_pos
  · refine ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ ?_, fun x ↦ ?_⟩
    · rw [← hlam0, mul_zero, zero_div]
      exact zero_le_one
    · have havg := averageDegree_le_adjSpectralRadius G
      rw [← hlam0, G.averageDegree_eq_sum_degrees_div] at havg
      have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hsum0 : ∑ v : V, (G.degree v : ℝ) ≤ 0 := by
        simpa using (div_le_iff₀ hcard_pos).mp havg
      have hdeg0 : G.degree x = 0 := by
        have hx_le : (G.degree x : ℝ) ≤ 0 := by
          have := Finset.single_le_sum (fun v _ ↦ (Nat.cast_nonneg (G.degree v) : (0 : ℝ) ≤ _))
            (Finset.mem_univ x)
          exact this.trans hsum0
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast hx_le)
      have hfil : G.neighborFinset x = ∅ := by
        rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree, hdeg0]
      simp [hfil, ← hlam0]
  · let lam := G.adjSpectralRadius
    let c : ℝ := ((1 + ε) * lam)⁻¹
    let M : ℝ := Real.sqrt ((Fintype.card V : ℝ) * (G.maxDegree : ℝ))
    have hc_pos : 0 < c := inv_pos.mpr (mul_pos (by linarith) hlam_pos)
    have hq_nonneg : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr (by linarith)
    have hq_lt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hmax_ge_lam : lam ≤ (G.maxDegree : ℝ) := G.adjSpectralRadius_le_maxDegree
    have hmax_pos : 0 < (G.maxDegree : ℝ) := hlam_pos.trans_le hmax_ge_lam
    have hcard_ge_max : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr G.maxDegree_lt_card_verts.le
    have hM_pos : 0 < M :=
      Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hmax_pos)
    have hM_ge_max : (G.maxDegree : ℝ) ≤ M := by
      have hsq : (G.maxDegree : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hcard_ge_max hmax_pos.le
      exact Real.le_sqrt_of_sq_le hsq
    have hlam_le_M : lam ≤ M := hmax_ge_lam.trans hM_ge_max
    let W : V → ℕ → ℝ := fun x k ↦ ((G.adjMatrix ℝ ^ k) *ᵥ (fun _ ↦ 1)) x
    have hW_nn : ∀ x k, 0 ≤ W x k := fun x k ↦ adjMatrix_pow_mulVec_ones_nonneg G k x
    have hW_zero : ∀ x, W x 0 = 1 := fun x ↦ by simp [W]
    have hW_succ : ∀ x m, W x (m + 1) = ∑ y ∈ G.neighborFinset x, W y m := by
      intro x m
      have hmv : (G.adjMatrix ℝ ^ (m + 1)) *ᵥ (fun _ ↦ 1) =
          G.adjMatrix ℝ *ᵥ ((G.adjMatrix ℝ ^ m) *ᵥ (fun _ ↦ 1)) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      change ((G.adjMatrix ℝ ^ (m + 1)) *ᵥ (fun _ ↦ 1)) x = ∑ y ∈ G.neighborFinset x, W y m
      rw [hmv]
      exact SimpleGraph.adjMatrix_mulVec_apply G x _
    have hW_bound : ∀ x m, W x (m + 1) ≤ lam ^ m * M := fun x m ↦
      adjMatrix_pow_mulVec_ones_apply_le G m x
    have hterm_le : ∀ x m, c ^ (m + 1) * W x (m + 1) ≤ (M / lam) * (1 + ε)⁻¹ ^ (m + 1) := by
      intro x m
      have hc_eq : c ^ (m + 1) * (lam ^ m * M) = (M / lam) * (1 + ε)⁻¹ ^ (m + 1) := by
        have hlam_ne : lam ≠ 0 := hlam_pos.ne'
        have heps_ne : 1 + ε ≠ 0 := by linarith
        simp only [c, mul_inv, mul_pow, inv_pow]
        rw [pow_succ']
        field_simp
        ring
      calc
        c ^ (m + 1) * W x (m + 1) ≤ c ^ (m + 1) * (lam ^ m * M) :=
          mul_le_mul_of_nonneg_left (hW_bound x m) (pow_nonneg hc_pos.le _)
        _ = (M / lam) * (1 + ε)⁻¹ ^ (m + 1) := hc_eq
    have hgeom_succ : Summable (fun m ↦ (M / lam) * (1 + ε)⁻¹ ^ (m + 1)) :=
      ((summable_geometric_of_lt_one hq_nonneg hq_lt).comp_injective
        Nat.succ_injective).mul_left _
    have hsumm_succ : ∀ x, Summable (fun m ↦ c ^ (m + 1) * W x (m + 1)) := fun x ↦
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (pow_nonneg hc_pos.le _) (hW_nn x (m + 1)))
        (hterm_le x) hgeom_succ
    have hsumm : ∀ x, Summable (fun k ↦ c ^ k * W x k) := fun x ↦
      (summable_nat_add_iff 1).mp (by simpa [add_comm] using hsumm_succ x)
    let u : V → ℝ := fun x ↦ ∑' k : ℕ, c ^ k * W x k
    have hu_ge_one : ∀ x, 1 ≤ u x := fun x ↦ by
      have h0 := (hsumm x).le_tsum 0 (fun k _ ↦ mul_nonneg (pow_nonneg hc_pos.le _) (hW_nn x k))
      simpa [u, hW_zero] using h0
    have hgeom_sum : (∑' m : ℕ, (1 + ε)⁻¹ ^ (m + 1)) = ε⁻¹ := by
      have hs : (∑' m : ℕ, (1 + ε)⁻¹ ^ (m + 1)) = (1 + ε)⁻¹ * ∑' m : ℕ, (1 + ε)⁻¹ ^ m := by
        simp_rw [pow_succ', tsum_mul_left]
      rw [hs, tsum_geometric_of_lt_one hq_nonneg hq_lt]
      have h1 : 1 + ε ≠ 0 := by linarith
      have h2 : ε ≠ 0 := hε0.ne'
      have hsub : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
        field_simp
        ring
      rw [hsub]
      field_simp
    have hu_le : ∀ x, u x ≤ 2 * M / (ε * lam) := fun x ↦ by
      have hsplit : u x = 1 + ∑' m : ℕ, c ^ (m + 1) * W x (m + 1) := by
        change (∑' k : ℕ, c ^ k * W x k) = 1 + ∑' m : ℕ, c ^ (m + 1) * W x (m + 1)
        rw [(hsumm x).tsum_eq_zero_add]
        simp [hW_zero]
      have htsum_le : ∑' m : ℕ, c ^ (m + 1) * W x (m + 1) ≤
          ∑' m : ℕ, (M / lam) * (1 + ε)⁻¹ ^ (m + 1) :=
        (hsumm_succ x).tsum_le_tsum (hterm_le x) hgeom_succ
      have htsum_eq : ∑' m : ℕ, (M / lam) * (1 + ε)⁻¹ ^ (m + 1) = M / (ε * lam) := by
        rw [tsum_mul_left, hgeom_sum]
        ring
      have h1_le : 1 ≤ M / (ε * lam) := by
        rw [one_le_div (mul_pos hε0 hlam_pos)]
        exact (mul_le_of_le_one_left hlam_pos.le hε1).trans hlam_le_M
      have h2M : 1 + M / (ε * lam) ≤ 2 * M / (ε * lam) := by
        have : 2 * M / (ε * lam) = M / (ε * lam) + M / (ε * lam) := by ring
        linarith
      linarith [hsplit, htsum_le, htsum_eq]
    have hu_rec : ∀ x, u x = 1 + c * ∑ y ∈ G.neighborFinset x, u y := fun x ↦ by
      have hsplit : u x = 1 + ∑' m : ℕ, c ^ (m + 1) * W x (m + 1) := by
        change (∑' k : ℕ, c ^ k * W x k) = 1 + ∑' m : ℕ, c ^ (m + 1) * W x (m + 1)
        rw [(hsumm x).tsum_eq_zero_add]
        simp [hW_zero]
      have hterm_eq : ∀ m, c ^ (m + 1) * W x (m + 1) =
          c * ∑ y ∈ G.neighborFinset x, (c ^ m * W y m) := fun m ↦ by
        rw [pow_succ', hW_succ, mul_assoc, Finset.mul_sum]
      have hsum_comm :
          (∑' m : ℕ, ∑ y ∈ G.neighborFinset x, c ^ m * W y m) =
            ∑ y ∈ G.neighborFinset x, u y :=
        Summable.tsum_finsetSum fun y _ ↦ hsumm y
      rw [hsplit]
      simp_rw [hterm_eq, tsum_mul_left, hsum_comm]
    let α : ℝ := ε * lam / (2 * M)
    have hα_pos : 0 < α := div_pos (mul_pos hε0 hlam_pos) (by linarith)
    let w : V → ℝ := fun x ↦ α * u x
    refine ⟨w, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
    · exact mul_nonneg hα_pos.le (zero_le_one.trans (hu_ge_one x))
    · have h1 := mul_le_mul_of_nonneg_left (hu_le x) hα_pos.le
      have hprod : α * (2 * M / (ε * lam)) = 1 := by
        simp only [α]
        have hε_ne : ε ≠ 0 := hε0.ne'
        have hlam_ne : lam ≠ 0 := hlam_pos.ne'
        have hM_ne : M ≠ 0 := hM_pos.ne'
        field_simp
      exact h1.trans_eq hprod
    · simpa [w, α, M, lam] using mul_le_mul_of_nonneg_left (hu_ge_one x) hα_pos.le
    · have hle_u : ∑ y ∈ G.neighborFinset x, u y ≤ (1 + ε) * lam * u x := by
        have h1 : c * ∑ y ∈ G.neighborFinset x, u y ≤ u x := by
          linarith [hu_rec x]
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos (by linarith : 0 < 1 + ε) hlam_pos).le
        have hcancel : (1 + ε) * lam * c = 1 := by
          simp only [c]
          exact mul_inv_cancel₀ (mul_pos (by linarith : 0 < 1 + ε) hlam_pos).ne'
        have h2' : ((1 + ε) * lam * c) * ∑ y ∈ G.neighborFinset x, u y ≤
            (1 + ε) * lam * u x := by
          linarith [show (1 + ε) * lam * (c * ∑ y ∈ G.neighborFinset x, u y) =
            ((1 + ε) * lam * c) * ∑ y ∈ G.neighborFinset x, u y by ring]
        rwa [hcancel, one_mul] at h2'
      calc
        ∑ y ∈ G.neighborFinset x, w y = α * ∑ y ∈ G.neighborFinset x, u y := by
          simp [w, Finset.mul_sum]
        _ ≤ α * ((1 + ε) * lam * u x) := mul_le_mul_of_nonneg_left hle_u hα_pos.le
        _ = (1 + ε) * G.adjSpectralRadius * w x := by
          simp [w, lam]; ring

end SubcriticalWeights

end Papers.arxiv_2608_19145
