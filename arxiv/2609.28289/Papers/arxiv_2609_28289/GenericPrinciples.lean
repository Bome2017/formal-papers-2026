module

/- Source paper attribution (adapted work):
   Adapted from: D. Gaumont, D. Kamburova, and J. P. Revalski, "Generic variational principles
   for supinf problems with constraints", arXiv:2609.28289 (v1),
   https://arxiv.org/abs/2609.28289v1. Copyright (c) 2026 D. Gaumont, D. Kamburova, and
   J. P. Revalski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties per CC BY 4.0 Section 5. Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Topology.Compactification.CechComplete
public import Papers.arxiv_2609_28289.SolutionMapping
public import Papers.arxiv_2609_28289.WellPosedness

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Generic Variational Principles for Constrained Sup-Inf Problems

This module establishes the generic variational principles of Section 3 of Gaumont, Kamburova,
and Revalski (`arXiv:2609.28289v1`): dense $G_\delta$ sets of bounded continuous perturbations
(both additively separable perturbations $(g, h) \in C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})$
and general perturbations $u \in C_b(X \times Y, \mathbb{R})$) securing Tykhonov well-posedness
or generalized well-posedness of the constrained sup-inf problem

$$\sup_{x \in X} \inf_{y \in K(x)} (f + u)(x, y).$$

Combining the solution-mapping regularity properties from
`Papers.arxiv_2609_28289.SolutionMapping` and the well-posedness characterizations from
`Papers.arxiv_2609_28289.WellPosedness` with the Čoban--Kenderov--Revalski generic selection
theorems in `PaperLib.Topology.Semicontinuity.QuasiContinuous` and Čech-completeness in
`PaperLib.Topology.Compactification.CechComplete`, we derive:

- generic well-posedness under dense complete metrizability of $\mathrm{graph}(K)$;
- generic well-posedness on complete metric spaces;
- generic well-posedness for unconstrained sup-inf problems with compact follower space $Y$;
- generic generalized well-posedness under dense Čech-completeness of $\mathrm{graph}(K)$;
- the one-level generic maximization principle for continuous bounded-above proper functions
  $f : X \to [-\infty, +\infty)$;
- concrete intended-domain witnesses (constrained parabolic--interval problem on
  $\mathbb{R} \times \mathbb{R}$, unconstrained problem on $\mathbb{R} \times [0, 1]$,
  one-level extended real-valued witness with $f(0) = -\infty$) and the sharpness separation
  showing that sup-well-posedness does not imply well-posedness.

## Main declarations

- **Subspace and singleton-follower bridges**:
  `Papers.arxiv_2609_28289.exists_dense_isCompletelyMetrizableSpace_graph_iff`,
  `Papers.arxiv_2609_28289.exists_dense_isCechCompleteSpace_graph_iff`,
  `Papers.arxiv_2609_28289.punitPerturbHomeomorph`.
- **Generic variational principles for well-posedness**:
  `Papers.arxiv_2609_28289.varPrinciple_separable`,
  `Papers.arxiv_2609_28289.varPrinciple_general`,
  `Papers.arxiv_2609_28289.varPrinciple_separable_of_completeMetric`,
  `Papers.arxiv_2609_28289.varPrinciple_general_of_completeMetric`,
  `Papers.arxiv_2609_28289.varPrinciple_of_completeMetric`,
  `Papers.arxiv_2609_28289.varPrinciple_unconstrained_separable`,
  `Papers.arxiv_2609_28289.varPrinciple_unconstrained_general`,
  `Papers.arxiv_2609_28289.varPrinciple_unconstrained_of_compact`.
- **Generic variational principle for generalized well-posedness (Čech-complete case)**:
  `Papers.arxiv_2609_28289.varPrinciple_generalized_separable`,
  `Papers.arxiv_2609_28289.varPrinciple_generalized_general`,
  `Papers.arxiv_2609_28289.varPrinciple_generalized_of_cechComplete`.
- **One-level generic maximization corollary**:
  `Papers.arxiv_2609_28289.varPrinciple_oneLevel_max`.
- **Intended-domain witnesses and separation**:
  `Papers.arxiv_2609_28289.exists_isSupWellPosed_not_isWellPosed`,
  `Papers.arxiv_2609_28289.exists_nontrivial_constrained_supinf_witness`,
  `Papers.arxiv_2609_28289.exists_nontrivial_unconstrained_compact_witness`,
  `Papers.arxiv_2609_28289.exists_nontrivial_generalized_cechComplete_witness`,
  `Papers.arxiv_2609_28289.exists_nontrivial_oneLevel_extended_witness`.

## Source correspondence

Source file: `Generic_Supinf.tex` (`arXiv:2609.28289v1`).

- Section 3 generic variational principles for separable and general perturbations
  (`\label{var_principle_separable}`, lines 485--497):
  `varPrinciple_separable`, `varPrinciple_general`.
- Complete metric space corollary (Section 3, lines 506--517):
  `varPrinciple_separable_of_completeMetric`, `varPrinciple_general_of_completeMetric`,
  `varPrinciple_of_completeMetric`.
- Unconstrained sup-inf generic variational principle (`\label{var_principle_compact}`,
  lines 522--537): `varPrinciple_unconstrained_separable`, `varPrinciple_unconstrained_general`,
  `varPrinciple_unconstrained_of_compact`.
- Generalized well-posedness generic variational principle for Čech-complete subspaces
  (Section 3, lines 545--556): `varPrinciple_generalized_separable`,
  `varPrinciple_generalized_general`, `varPrinciple_generalized_of_cechComplete`,
  `exists_nontrivial_generalized_cechComplete_witness`.
- One-level maximization corollary (Section 3, lines 566--573):
  `varPrinciple_oneLevel_max`.
- Section 3 observation (`IsWellPosed` implies `IsSupWellPosed`, while the converse fails,
  line 463) and intended-domain non-vacuity checks: `exists_isSupWellPosed_not_isWellPosed`,
  `exists_nontrivial_constrained_supinf_witness`, `exists_nontrivial_unconstrained_compact_witness`,
  `exists_nontrivial_generalized_cechComplete_witness`,
  `exists_nontrivial_oneLevel_extended_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology PaperLib
open scoped BoundedContinuousFunction

universe u v

namespace Papers.arxiv_2609_28289

/-! ### Subspace Transport and Singleton-Follower Bridges -/

section SubspaceBridges

private def subspaceSubtypeHomeomorph {Z : Type*} [TopologicalSpace Z] {G : Set Z}
    (M : Set G) : M ≃ₜ ((Subtype.val : G → Z) '' M) where
  toFun m := ⟨m.1.1, ⟨m.1, m.2, rfl⟩⟩
  invFun p :=
    let hp : p.1 ∈ G := let ⟨g, _, h⟩ := p.2; h ▸ g.2
    ⟨⟨p.1, hp⟩, let ⟨g, hg, h⟩ := p.2; (Subtype.ext h.symm : (⟨p.1, hp⟩ : G) = g).symm ▸ hg⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma homeomorph_isCompletelyMetrizableSpace {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (hA : IsCompletelyMetrizableSpace A) :
    IsCompletelyMetrizableSpace B :=
  e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace

private lemma dense_subspace_iff_subset_closure {Z : Type*} [TopologicalSpace Z] {G : Set Z}
    {M : Set G} :
    Dense M ↔ G ⊆ closure ((Subtype.val : G → Z) '' M) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  constructor
  · intro h z hz
    have hmem : (⟨z, hz⟩ : G) ∈ closure M := h ⟨z, hz⟩
    rw [mem_closure_iff] at hmem ⊢
    intro U hU hzU
    obtain ⟨m, hmU, hmM⟩ := hmem (Subtype.val ⁻¹' U) (hU.preimage continuous_subtype_val) hzU
    exact ⟨m.1, hmU, ⟨m, hmM, rfl⟩⟩
  · intro h ⟨z, hz⟩
    rw [mem_closure_iff]
    intro V hV hzV
    obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
    have hzU : z ∈ U := by change (⟨z, hz⟩ : G) ∈ Subtype.val ⁻¹' U; rwa [hUV]
    obtain ⟨y, hyU, m, hmM, rfl⟩ := mem_closure_iff.mp (h hz) U hU hzU
    refine ⟨m, ?_, hmM⟩
    rw [← hUV]
    exact hyU

/-- Equivalence between containing a dense completely metrizable subset `M : Set (graph K)`
and containing an ambient subset `M' ⊆ graph K` that is completely metrizable in the induced
subspace topology and satisfies `graph K ⊆ closure M'`. -/
theorem exists_dense_isCompletelyMetrizableSpace_graph_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (K : X → Set Y) :
    (∃ M : Set (SetValuedMap.graph K), Dense M ∧ IsCompletelyMetrizableSpace M) ↔
      ∃ M' : Set (X × Y), M' ⊆ SetValuedMap.graph K ∧
        SetValuedMap.graph K ⊆ closure M' ∧ IsCompletelyMetrizableSpace M' := by
  constructor
  · rintro ⟨M, hM_dense, hM_cm⟩
    refine ⟨(Subtype.val : SetValuedMap.graph K → X × Y) '' M, Subtype.coe_image_subset _ M,
      dense_subspace_iff_subset_closure.mp hM_dense, ?_⟩
    exact homeomorph_isCompletelyMetrizableSpace (subspaceSubtypeHomeomorph M) hM_cm
  · rintro ⟨M', hM'_sub, hM'_dense, hM'_cm⟩
    let M : Set (SetValuedMap.graph K) := (Subtype.val : SetValuedMap.graph K → X × Y) ⁻¹' M'
    have himg : (Subtype.val : SetValuedMap.graph K → X × Y) '' M = M' :=
      Set.image_preimage_eq_iff.mpr fun p hp ↦ ⟨⟨p, hM'_sub hp⟩, rfl⟩
    refine ⟨M, dense_subspace_iff_subset_closure.mpr (himg ▸ hM'_dense), ?_⟩
    exact homeomorph_isCompletelyMetrizableSpace (subspaceSubtypeHomeomorph M).symm
      (himg ▸ hM'_cm)

/-- Equivalence between containing a dense Čech-complete subset `E : Set (graph K)` and
containing an ambient subset `E' ⊆ graph K` that is Čech-complete in the induced subspace
topology and satisfies `graph K ⊆ closure E'`. -/
theorem exists_dense_isCechCompleteSpace_graph_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (K : X → Set Y) :
    (∃ E : Set (SetValuedMap.graph K), Dense E ∧ IsCechCompleteSpace E) ↔
      ∃ E' : Set (X × Y), E' ⊆ SetValuedMap.graph K ∧
        SetValuedMap.graph K ⊆ closure E' ∧ IsCechCompleteSpace E' := by
  constructor
  · rintro ⟨E, hE_dense, hE_cc⟩
    refine ⟨(Subtype.val : SetValuedMap.graph K → X × Y) '' E, Subtype.coe_image_subset _ E,
      dense_subspace_iff_subset_closure.mp hE_dense, ?_⟩
    exact @Homeomorph.isCechCompleteSpace _ _ _ _ (subspaceSubtypeHomeomorph E) hE_cc
  · rintro ⟨E', hE'_sub, hE'_dense, hE'_cc⟩
    let E : Set (SetValuedMap.graph K) := (Subtype.val : SetValuedMap.graph K → X × Y) ⁻¹' E'
    have himg : (Subtype.val : SetValuedMap.graph K → X × Y) '' E = E' :=
      Set.image_preimage_eq_iff.mpr fun p hp ↦ ⟨⟨p, hE'_sub hp⟩, rfl⟩
    refine ⟨E, dense_subspace_iff_subset_closure.mpr (himg ▸ hE'_dense), ?_⟩
    exact @Homeomorph.isCechCompleteSpace _ _ _ _ (subspaceSubtypeHomeomorph E).symm
      (himg ▸ hE'_cc)

/-- Canonical homeomorphism (in fact, linear isometry) identifying `X →ᵇ ℝ` with
`(X × PUnit) →ᵇ ℝ` via first-coordinate pullback. -/
noncomputable def punitPerturbHomeomorph (X : Type u) [TopologicalSpace X] :
    (X →ᵇ ℝ) ≃ₜ ((X × PUnit.{v + 1}) →ᵇ ℝ) where
  toFun g := g.compContinuous ⟨Prod.fst, continuous_fst⟩
  invFun u := u.compContinuous ⟨fun x ↦ (x, PUnit.unit), continuous_id.prodMk continuous_const⟩
  left_inv g := by ext x; rfl
  right_inv u := by ext ⟨x, ⟨⟩⟩; rfl
  continuous_toFun := BoundedContinuousFunction.continuous_compContinuous _
  continuous_invFun := BoundedContinuousFunction.continuous_compContinuous _

@[simp] lemma punitPerturbHomeomorph_apply {X : Type u} [TopologicalSpace X]
    (g : X →ᵇ ℝ) (p : X × PUnit.{v + 1}) :
    punitPerturbHomeomorph.{u, v} X g p = g p.1 := rfl

@[simp] lemma punitPerturbHomeomorph_symm_apply {X : Type u} [TopologicalSpace X]
    (u : (X × PUnit.{v + 1}) →ᵇ ℝ) (x : X) :
    (punitPerturbHomeomorph.{u, v} X).symm u x = u (x, PUnit.unit) := rfl

end SubspaceBridges

/-! ### Generic Variational Principles for Well-Posedness -/

section GenericWellPosednessPrinciples

/-- **Generic variational principle for separable perturbations**: let $X$ and $Y$ be $T_{3.5}$
(completely regular Hausdorff) spaces, and suppose $f : X \times Y \to [-\infty, +\infty]$ and
$K : X \rightrightarrows Y$ satisfy `IsProperBoundedAboveInf f K` `(A1)`, continuity of $f$
`(A2')`, and both lower and upper hemicontinuity of $K$ with compact fibers. If
$\mathrm{graph}(K)$ contains a dense completely metrizable subspace, then the set of separable
perturbations $(g, h) \in C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})$ for which the
constrained sup-inf problem for $f + g + h$ is well-posed contains a dense $G_\delta$ subset of
$C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})$. -/
theorem varPrinciple_separable {X : Type u} {Y : Type v} [TopologicalSpace X] [T35Space X]
    [TopologicalSpace Y] [T35Space Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x))
    (hM : ∃ M : Set (SetValuedMap.graph K), Dense M ∧ IsCompletelyMetrizableSpace M) :
    ∃ D : Set ((X →ᵇ ℝ) × (Y →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
      D ⊆ {gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ) | IsWellPosed (perturbSeparable f gh.1 gh.2) K} := by
  obtain ⟨D, hD_Gδ, hD_dense, hD_sub⟩ :=
    SetValuedMap.exists_isGδ_dense_singleton_upperHemicontinuousAt
      (dense_dom_separableSolMap hfA1 hf hK_lsc)
      (isClosed_graph_separableSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      (isQuasiContinuous_separableSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      (isOpenIntoSubspace_separableSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      hM
  refine ⟨D, hD_Gδ, hD_dense, fun ⟨g, h⟩ hgh ↦ ?_⟩
  exact (isWellPosed_perturbSeparable_iff_singleton_upperHemicontinuousAt hfA1
    hf.upperSemicontinuous (lowerSemicontinuous_snd_of_continuous hf) hK_lsc g h).mpr
    (hD_sub hgh)

/-- **Generic variational principle for general perturbations**: let $X$ and $Y$ be $T_{3.5}$
(completely regular Hausdorff) spaces, and suppose $f : X \times Y \to [-\infty, +\infty]$ and
$K : X \rightrightarrows Y$ satisfy `IsProperBoundedAboveInf f K` `(A1)`, continuity of $f$
`(A2')`, and both lower and upper hemicontinuity of $K$ with compact fibers. If
$\mathrm{graph}(K)$ contains a dense completely metrizable subspace, then the set of
perturbations $u \in C_b(X \times Y, \mathbb{R})$ for which the constrained sup-inf problem for
$f + u$ is well-posed contains a dense $G_\delta$ subset of $C_b(X \times Y, \mathbb{R})$. -/
theorem varPrinciple_general {X : Type u} {Y : Type v} [TopologicalSpace X] [T35Space X]
    [TopologicalSpace Y] [T35Space Y] {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x))
    (hM : ∃ M : Set (SetValuedMap.graph K), Dense M ∧ IsCompletelyMetrizableSpace M) :
    ∃ D : Set ((X × Y) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
      D ⊆ {u : (X × Y) →ᵇ ℝ | IsWellPosed (perturbFun f u) K} := by
  obtain ⟨D, hD_Gδ, hD_dense, hD_sub⟩ :=
    SetValuedMap.exists_isGδ_dense_singleton_upperHemicontinuousAt
      (dense_dom_generalSolMap hfA1 hf hK_lsc)
      (isClosed_graph_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      (isQuasiContinuous_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      (isOpenIntoSubspace_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      hM
  refine ⟨D, hD_Gδ, hD_dense, fun u hu ↦ ?_⟩
  exact (isWellPosed_perturbFun_iff_singleton_upperHemicontinuousAt hfA1
    hf.upperSemicontinuous (lowerSemicontinuous_snd_of_continuous hf) hK_lsc u).mpr
    (hD_sub hu)

private lemma exists_dense_isCompletelyMetrizableSpace_of_completeMetric {X : Type u} {Y : Type v}
    [MetricSpace X] [CompleteSpace X] [MetricSpace Y] [CompleteSpace Y] {K : X → Set Y}
    (hK_usc : UpperHemicontinuous K) (hK_comp : ∀ x : X, IsCompact (K x)) :
    ∃ M : Set (SetValuedMap.graph K), Dense M ∧ IsCompletelyMetrizableSpace M := by
  have hG_cm : IsCompletelyMetrizableSpace (SetValuedMap.graph K) :=
    (hK_usc.isClosed_graph hK_comp).isCompletelyMetrizableSpace
  exact ⟨Set.univ, dense_univ, IsCompletelyMetrizableSpace.univ⟩

/-- **Complete metric space corollary (separable perturbations)**: on complete metric spaces
$X$ and $Y$, if $f$ and $K$ satisfy `IsProperBoundedAboveInf f K`, continuity of $f$, and both
lower and upper hemicontinuity of $K$ with compact fibers, then the separable perturbations making
$(f + g + h, K)$ well-posed contain a dense $G_\delta$ subset of $C_b(X, \mathbb{R}) \times
C_b(Y, \mathbb{R})$. -/
theorem varPrinciple_separable_of_completeMetric {X : Type u} {Y : Type v}
    [MetricSpace X] [CompleteSpace X] [MetricSpace Y] [CompleteSpace Y]
    {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    ∃ D : Set ((X →ᵇ ℝ) × (Y →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
      D ⊆ {gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ) | IsWellPosed (perturbSeparable f gh.1 gh.2) K} :=
  varPrinciple_separable hfA1 hf hK_lsc hK_usc hK_comp
    (exists_dense_isCompletelyMetrizableSpace_of_completeMetric hK_usc hK_comp)

/-- **Complete metric space corollary (general perturbations)**: on complete metric spaces $X$
and $Y$, if $f$ and $K$ satisfy `IsProperBoundedAboveInf f K`, continuity of $f$, and both lower
and upper hemicontinuity of $K$ with compact fibers, then the perturbations $u \in C_b(X \times Y,
\mathbb{R})$ making $(f + u, K)$ well-posed contain a dense $G_\delta$ subset of
$C_b(X \times Y, \mathbb{R})$. -/
theorem varPrinciple_general_of_completeMetric {X : Type u} {Y : Type v}
    [MetricSpace X] [CompleteSpace X] [MetricSpace Y] [CompleteSpace Y]
    {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    ∃ D : Set ((X × Y) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
      D ⊆ {u : (X × Y) →ᵇ ℝ | IsWellPosed (perturbFun f u) K} :=
  varPrinciple_general hfA1 hf hK_lsc hK_usc hK_comp
    (exists_dense_isCompletelyMetrizableSpace_of_completeMetric hK_usc hK_comp)

/-- **Bundled complete metric space corollary**: both the separable and general generic variational
principles hold on complete metric spaces $X$ and $Y$. -/
theorem varPrinciple_of_completeMetric {X : Type u} {Y : Type v}
    [MetricSpace X] [CompleteSpace X] [MetricSpace Y] [CompleteSpace Y]
    {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x)) :
    (∃ D : Set ((X →ᵇ ℝ) × (Y →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
        D ⊆ {gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ) | IsWellPosed (perturbSeparable f gh.1 gh.2) K}) ∧
      (∃ D : Set ((X × Y) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
        D ⊆ {u : (X × Y) →ᵇ ℝ | IsWellPosed (perturbFun f u) K}) :=
  ⟨varPrinciple_separable_of_completeMetric hfA1 hf hK_lsc hK_usc hK_comp,
    varPrinciple_general_of_completeMetric hfA1 hf hK_lsc hK_usc hK_comp⟩

private lemma exists_dense_isCompletelyMetrizableSpace_graph_univ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∃ MX : Set X, Dense MX ∧ IsCompletelyMetrizableSpace MX)
    (hY : ∃ MY : Set Y, Dense MY ∧ IsCompletelyMetrizableSpace MY) :
    ∃ M : Set (SetValuedMap.graph (fun _ : X ↦ (Set.univ : Set Y))),
      Dense M ∧ IsCompletelyMetrizableSpace M := by
  obtain ⟨MX, hMX_dense, hMX_cm⟩ := hX
  obtain ⟨MY, hMY_dense, hMY_cm⟩ := hY
  let K : X → Set Y := fun _ ↦ Set.univ
  have hgr : SetValuedMap.graph K = Set.univ := by
    ext ⟨x, y⟩; simp [K, SetValuedMap.mem_graph_iff]
  refine (exists_dense_isCompletelyMetrizableSpace_graph_iff K).mpr ?_
  let M' : Set (X × Y) := MX ×ˢ MY
  have hM'_sub : M' ⊆ SetValuedMap.graph K := by rw [hgr]; exact Set.subset_univ _
  have hM'_dense : SetValuedMap.graph K ⊆ closure M' := by
    rw [hgr, (hMX_dense.prod hMY_dense).closure_eq]
  have e : (MX × MY) ≃ₜ M' :=
    { toFun := fun ⟨x, y⟩ ↦ ⟨(x.1, y.1), ⟨x.2, y.2⟩⟩
      invFun := fun ⟨p, hp⟩ ↦ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  exact ⟨M', hM'_sub, hM'_dense, homeomorph_isCompletelyMetrizableSpace e inferInstance⟩

private lemma lowerHemicontinuous_const_univ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] :
    LowerHemicontinuous (fun _ : X ↦ (Set.univ : Set Y)) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U _
  by_cases hU : U.Nonempty
  · simp [hU, isOpen_univ]
  · simp [Set.not_nonempty_iff_eq_empty.mp hU, isOpen_empty]

private lemma upperHemicontinuous_const_univ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] :
    UpperHemicontinuous (fun _ : X ↦ (Set.univ : Set Y)) := by
  rw [upperHemicontinuous_iff_isOpen_preimage_Iic]
  intro U _
  by_cases hU : (Set.univ : Set Y) ⊆ U
  · simp [hU, Set.Iic, isOpen_univ]
  · have hpre : (fun _ : X ↦ (Set.univ : Set Y)) ⁻¹' Set.Iic U = ∅ := by
      ext x; simp [Set.Iic, hU]
    rw [hpre]
    exact isOpen_empty

/-- **Generic variational principle for unconstrained sup-inf problems (separable)**: let $X$
and $Y$ be $T_{3.5}$ spaces each containing a dense completely metrizable subspace, assume $Y$ is
compact, and let $f : X \times Y \to [-\infty, +\infty]$ satisfy `IsProperBoundedAboveInf` and
continuity with respect to $K(x) = Y$. Then the separable perturbations $(g, h) \in
C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})$ making the unconstrained problem well-posed
contain a dense $G_\delta$ subset of $C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})$. -/
theorem varPrinciple_unconstrained_separable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y] [CompactSpace Y]
    (hX : ∃ MX : Set X, Dense MX ∧ IsCompletelyMetrizableSpace MX)
    (hY : ∃ MY : Set Y, Dense MY ∧ IsCompletelyMetrizableSpace MY)
    {f : X × Y → EReal}
    (hfA1 : IsProperBoundedAboveInf f (fun _ ↦ Set.univ))
    (hf : Continuous f) :
    ∃ D : Set ((X →ᵇ ℝ) × (Y →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
      D ⊆ {gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ) |
        IsWellPosed (perturbSeparable f gh.1 gh.2) (fun _ ↦ Set.univ)} :=
  varPrinciple_separable hfA1 hf lowerHemicontinuous_const_univ upperHemicontinuous_const_univ
    (fun _ ↦ isCompact_univ) (exists_dense_isCompletelyMetrizableSpace_graph_univ hX hY)

/-- **Generic variational principle for unconstrained sup-inf problems (general)**: let $X$ and
$Y$ be $T_{3.5}$ spaces each containing a dense completely metrizable subspace, assume $Y$ is
compact, and let $f : X \times Y \to [-\infty, +\infty]$ satisfy `IsProperBoundedAboveInf` and
continuity with respect to $K(x) = Y$. Then the perturbations $u \in C_b(X \times Y, \mathbb{R})$
making the unconstrained problem well-posed contain a dense $G_\delta$ subset of
$C_b(X \times Y, \mathbb{R})$. -/
theorem varPrinciple_unconstrained_general {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y] [CompactSpace Y]
    (hX : ∃ MX : Set X, Dense MX ∧ IsCompletelyMetrizableSpace MX)
    (hY : ∃ MY : Set Y, Dense MY ∧ IsCompletelyMetrizableSpace MY)
    {f : X × Y → EReal}
    (hfA1 : IsProperBoundedAboveInf f (fun _ ↦ Set.univ))
    (hf : Continuous f) :
    ∃ D : Set ((X × Y) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
      D ⊆ {u : (X × Y) →ᵇ ℝ | IsWellPosed (perturbFun f u) (fun _ ↦ Set.univ)} :=
  varPrinciple_general hfA1 hf lowerHemicontinuous_const_univ upperHemicontinuous_const_univ
    (fun _ ↦ isCompact_univ) (exists_dense_isCompletelyMetrizableSpace_graph_univ hX hY)

/-- **Unconstrained sup-inf generic variational principle (bundled)**: both separable and general
generic well-posedness hold for unconstrained problems when $Y$ is compact and both $X$ and $Y$
contain dense completely metrizable subspaces. -/
theorem varPrinciple_unconstrained_of_compact {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y] [CompactSpace Y]
    (hX : ∃ MX : Set X, Dense MX ∧ IsCompletelyMetrizableSpace MX)
    (hY : ∃ MY : Set Y, Dense MY ∧ IsCompletelyMetrizableSpace MY)
    {f : X × Y → EReal}
    (hfA1 : IsProperBoundedAboveInf f (fun _ ↦ Set.univ))
    (hf : Continuous f) :
    (∃ D : Set ((X →ᵇ ℝ) × (Y →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
        D ⊆ {gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ) |
          IsWellPosed (perturbSeparable f gh.1 gh.2) (fun _ ↦ Set.univ)}) ∧
      (∃ D : Set ((X × Y) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
        D ⊆ {u : (X × Y) →ᵇ ℝ | IsWellPosed (perturbFun f u) (fun _ ↦ Set.univ)}) :=
  ⟨varPrinciple_unconstrained_separable hX hY hfA1 hf,
    varPrinciple_unconstrained_general hX hY hfA1 hf⟩

end GenericWellPosednessPrinciples

/-! ### Generalized Well-Posedness Generic Variational Principles (Čech-Complete Case) -/

section GenericGeneralizedPrinciples

/-- **Generic variational principle for generalized well-posedness (separable)**: let $X$ and
$Y$ be $T_{3.5}$ spaces, and suppose $f : X \times Y \to [-\infty, +\infty]$ and $K : X
\rightrightarrows Y$ satisfy `IsProperBoundedAboveInf f K`, continuity of $f$, and both lower
and upper hemicontinuity of $K$ with compact fibers. If $\mathrm{graph}(K)$ contains a dense
Čech-complete subspace, then the separable perturbations $(g, h) \in C_b(X, \mathbb{R}) \times
C_b(Y, \mathbb{R})$ making the constrained sup-inf problem for $f + g + h$ generalized
well-posed contain a dense $G_\delta$ subset of $C_b(X, \mathbb{R}) \times C_b(Y, \mathbb{R})$. -/
theorem varPrinciple_generalized_separable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x))
    (hE : ∃ E : Set (SetValuedMap.graph K), Dense E ∧ IsCechCompleteSpace E) :
    ∃ D : Set ((X →ᵇ ℝ) × (Y →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
      D ⊆ {gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ) |
        IsGeneralizedWellPosed (perturbSeparable f gh.1 gh.2) K} := by
  obtain ⟨E, hE_dense, hE_cc⟩ := hE
  obtain ⟨D, hD_Gδ, hD_dense, hD_sub⟩ :=
    SetValuedMap.exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_isGδ_stoneCechUnit
      (dense_dom_separableSolMap hfA1 hf hK_lsc)
      (isClosed_graph_separableSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      (isQuasiContinuous_separableSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      (isOpenIntoSubspace_separableSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      ⟨E, hE_dense, (isCechCompleteSpace_iff.mp hE_cc).2⟩
  refine ⟨D, hD_Gδ, hD_dense, fun ⟨g, h⟩ hgh ↦ ?_⟩
  exact (isGeneralizedWellPosed_perturbSeparable_iff_isCompact_upperHemicontinuousAt hfA1
    hf.upperSemicontinuous (lowerSemicontinuous_snd_of_continuous hf) hK_lsc g h).mpr
    (hD_sub hgh)

/-- **Generic variational principle for generalized well-posedness (general)**: let $X$ and $Y$
be $T_{3.5}$ spaces, and suppose $f : X \times Y \to [-\infty, +\infty]$ and $K : X
\rightrightarrows Y$ satisfy `IsProperBoundedAboveInf f K`, continuity of $f$, and both lower
and upper hemicontinuity of $K$ with compact fibers. If $\mathrm{graph}(K)$ contains a dense
Čech-complete subspace, then the perturbations $u \in C_b(X \times Y, \mathbb{R})$ making the
constrained sup-inf problem for $f + u$ generalized well-posed contain a dense $G_\delta$ subset
of $C_b(X \times Y, \mathbb{R})$. -/
theorem varPrinciple_generalized_general {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x))
    (hE : ∃ E : Set (SetValuedMap.graph K), Dense E ∧ IsCechCompleteSpace E) :
    ∃ D : Set ((X × Y) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
      D ⊆ {u : (X × Y) →ᵇ ℝ | IsGeneralizedWellPosed (perturbFun f u) K} := by
  obtain ⟨E, hE_dense, hE_cc⟩ := hE
  obtain ⟨D, hD_Gδ, hD_dense, hD_sub⟩ :=
    SetValuedMap.exists_isGδ_dense_isCompact_upperHemicontinuousAt_of_isGδ_stoneCechUnit
      (dense_dom_generalSolMap hfA1 hf hK_lsc)
      (isClosed_graph_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      (isQuasiContinuous_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      (isOpenIntoSubspace_generalSolMap hfA1 hf hK_lsc hK_usc hK_comp)
      ⟨E, hE_dense, (isCechCompleteSpace_iff.mp hE_cc).2⟩
  refine ⟨D, hD_Gδ, hD_dense, fun u hu ↦ ?_⟩
  exact (isGeneralizedWellPosed_perturbFun_iff_isCompact_upperHemicontinuousAt hfA1
    hf.upperSemicontinuous (lowerSemicontinuous_snd_of_continuous hf) hK_lsc u).mpr
    (hD_sub hu)

/-- **Bundled generalized well-posedness generic variational principle (Čech-complete case)**:
both separable and general generic generalized well-posedness hold when $\mathrm{graph}(K)$
contains a dense Čech-complete subspace. -/
theorem varPrinciple_generalized_of_cechComplete {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    {f : X × Y → EReal} {K : X → Set Y}
    (hfA1 : IsProperBoundedAboveInf f K)
    (hf : Continuous f)
    (hK_lsc : LowerHemicontinuous K)
    (hK_usc : UpperHemicontinuous K)
    (hK_comp : ∀ x : X, IsCompact (K x))
    (hE : ∃ E : Set (SetValuedMap.graph K), Dense E ∧ IsCechCompleteSpace E) :
    (∃ D : Set ((X →ᵇ ℝ) × (Y →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
        D ⊆ {gh : (X →ᵇ ℝ) × (Y →ᵇ ℝ) |
          IsGeneralizedWellPosed (perturbSeparable f gh.1 gh.2) K}) ∧
      (∃ D : Set ((X × Y) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
        D ⊆ {u : (X × Y) →ᵇ ℝ | IsGeneralizedWellPosed (perturbFun f u) K}) :=
  ⟨varPrinciple_generalized_separable hfA1 hf hK_lsc hK_usc hK_comp hE,
    varPrinciple_generalized_general hfA1 hf hK_lsc hK_usc hK_comp hE⟩

end GenericGeneralizedPrinciples

/-! ### One-Level Generic Maximization Corollary -/

section OneLevelCorollary

/-- **One-level generic maximization principle**: let $X$ be a $T_{3.5}$ space containing a dense
completely metrizable subspace, and let $f : X \to [-\infty, +\infty)$ be a continuous proper
extended real-valued function that is bounded above on $X$. Then the set of perturbations
$g \in C_b(X, \mathbb{R})$ for which maximizing $f + g$ on $X$ is Tykhonov well-posed contains a
dense $G_\delta$ subset of $C_b(X, \mathbb{R})$. -/
theorem varPrinciple_oneLevel_max {X : Type u} [TopologicalSpace X] [T35Space X]
    (hX : ∃ M : Set X, Dense M ∧ IsCompletelyMetrizableSpace M)
    {f : X → EReal}
    (hf_cont : Continuous f)
    (hf_bdd : ∃ M : ℝ, ∀ x : X, f x ≤ (M : EReal))
    (hf_prop : IsProperEReal f) :
    ∃ D : Set (X →ᵇ ℝ), IsGδ D ∧ Dense D ∧
      D ⊆ {g : X →ᵇ ℝ | IsTykhonovWellPosedMax fun x ↦ f x + (g x : EReal)} := by
  let F : X × PUnit.{1} → EReal := fun p ↦ f p.1
  have hF_A1 : IsProperBoundedAboveInf F (fun _ ↦ Set.univ) :=
    isProperBoundedAboveInf_punit_univ_iff.mpr ⟨hf_bdd, hf_prop⟩
  have hF_cont : Continuous F := hf_cont.comp continuous_fst
  obtain ⟨D', hD'_Gδ, hD'_dense, hD'_sub⟩ :=
    varPrinciple_unconstrained_general hX ⟨Set.univ, dense_univ, inferInstance⟩ hF_A1 hF_cont
  let e := punitPerturbHomeomorph.{u, 0} X
  have hpre_dense : Dense (e ⁻¹' D') := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨g, hgU⟩
    obtain ⟨u, ⟨g', hg'U, hu_eq⟩, huD'⟩ := hD'_dense.inter_open_nonempty
      (e '' U) (e.isOpenMap U hUo) ⟨e g, g, hgU, rfl⟩
    exact ⟨g', hg'U, Set.mem_preimage.mpr (hu_eq.symm ▸ huD')⟩
  refine ⟨e ⁻¹' D', hD'_Gδ.preimage e.continuous, hpre_dense, fun g hg ↦ ?_⟩
  · have hwp : IsWellPosed (perturbFun F (e g)) (fun _ ↦ Set.univ) := hD'_sub hg
    have hobj : perturbFun F (e g) = perturbSeparable F g 0 := by
      ext p; simp [F, e, perturbFun, perturbSeparable]
    rw [hobj] at hwp
    exact (isWellPosed_perturbSeparable_punit_iff_isTykhonovWellPosedMax hf_bdd hf_prop g).mp hwp

end OneLevelCorollary

/-! ### Intended-Domain Witnesses and Sharpness Separation -/

section Witnesses

/-- Sharpness separation for Section 3: there exists a sup-inf problem on $T_{3.5}$ spaces that
is sup-well-posed yet not well-posed. -/
theorem exists_isSupWellPosed_not_isWellPosed :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : T35Space X)
      (_ : TopologicalSpace Y) (_ : T35Space Y) (f : X × Y → EReal) (K : X → Set Y),
      IsProperBoundedAboveInf f K ∧ IsSupWellPosed f K ∧ ¬ IsWellPosed f K := by
  refine ⟨PUnit, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ (0 : EReal), fun _ ↦ Set.univ, ?_, ?_, ?_⟩
  · refine ⟨⟨0, fun _ ↦ by simp⟩, ⟨PUnit.unit, by simp⟩⟩
  · refine ⟨PUnit.unit, fun _ ↦ le_rfl, fun x _ ↦ Subsingleton.elim x PUnit.unit,
      fun u _ ↦ tendsto_const_nhds⟩
  · intro hwp
    let z : ℕ → PUnit × Bool := fun n ↦ (PUnit.unit, decide (n % 2 = 0))
    have hz_opt : IsOptimizingSeq (fun _ : PUnit × Bool ↦ (0 : EReal)) (fun _ ↦ Set.univ) z := by
      refine ⟨fun _ ↦ Set.mem_univ _, ?_, ?_⟩
      · have heq : (fun n : ℕ ↦ infValue (fun _ : PUnit × Bool ↦ (0 : EReal))
            (fun _ ↦ Set.univ) (z n).1) = fun _ ↦ (0 : EReal) := by
          ext n; simp [infValue_apply]
        have hsup : supInfValue (fun _ : PUnit × Bool ↦ (0 : EReal)) (fun _ ↦ Set.univ) = 0 := by
          simp [supInfValue_def, infValue_apply]
        rw [heq, hsup]; exact tendsto_const_nhds
      · have hsup : supInfValue (fun _ : PUnit × Bool ↦ (0 : EReal)) (fun _ ↦ Set.univ) = 0 := by
          simp [supInfValue_def, infValue_apply]
        rw [hsup]; exact tendsto_const_nhds
    obtain ⟨p, -, hp_tend⟩ := hwp z hz_opt
    have hb_tend : Tendsto (fun n : ℕ ↦ decide (n % 2 = 0)) atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hp_tend
    have heven_idx : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id
    have hodd_idx : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id
    have heven : Tendsto (fun _ : ℕ ↦ (true : Bool)) atTop (𝓝 p.2) := by
      simpa [Function.comp_def, Nat.mul_mod_right] using hb_tend.comp heven_idx
    have hodd : Tendsto (fun _ : ℕ ↦ (false : Bool)) atTop (𝓝 p.2) := by
      simpa [Function.comp_def, show ∀ k, (2 * k + 1) % 2 = 1 from fun k ↦ by omega] using
        hb_tend.comp hodd_idx
    have ht : (true : Bool) = p.2 := tendsto_nhds_unique tendsto_const_nhds heven
    have hf : (false : Bool) = p.2 := tendsto_nhds_unique tendsto_const_nhds hodd
    have htf : (true : Bool) = false := ht.trans hf.symm
    cases htf

private noncomputable def parabolicIntervalK (x : ℝ) : Set ℝ :=
  Set.Icc 0 (1 / (1 + x ^ 2) + 1)

private noncomputable def parabolicObjective (p : ℝ × ℝ) : EReal :=
  (((p.2 - 1) ^ 2 - p.1 ^ 2 : ℝ) : EReal)

private lemma continuous_parabolicRadius : Continuous fun x : ℝ ↦ 1 / (1 + x ^ 2) + 1 :=
  (continuous_const.div (continuous_const.add (continuous_pow 2))
    fun x ↦ ne_of_gt (by positivity : 0 < (1 : ℝ) + x ^ 2)).add continuous_const

private lemma lowerHemicontinuous_parabolicIntervalK :
    LowerHemicontinuous parabolicIntervalK := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro x₀ ⟨y₀, hy₀K, hy₀U⟩
  by_cases hlt : y₀ < 1 / (1 + x₀ ^ 2) + 1
  · have hopen : IsOpen {x : ℝ | y₀ < 1 / (1 + x ^ 2) + 1} :=
      isOpen_lt continuous_const continuous_parabolicRadius
    filter_upwards [hopen.mem_nhds hlt] with x hx
    exact ⟨y₀, ⟨hy₀K.1, hx.le⟩, hy₀U⟩
  · have heq : y₀ = 1 / (1 + x₀ ^ 2) + 1 := le_antisymm hy₀K.2 (not_lt.mp hlt)
    have hx₀_pre : 1 / (1 + x₀ ^ 2) + 1 ∈ U := heq ▸ hy₀U
    filter_upwards [continuous_parabolicRadius.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hx₀_pre)] with x hx
    exact ⟨1 / (1 + x ^ 2) + 1, ⟨by positivity, le_rfl⟩, hx⟩

private lemma upperHemicontinuous_parabolicIntervalK :
    UpperHemicontinuous parabolicIntervalK := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x₀ U hU hK_sub
  let r : ℝ → ℝ := fun x ↦ 1 / (1 + x ^ 2) + 1
  have hr₀_mem : r x₀ ∈ U := hK_sub ⟨by dsimp [r]; positivity, le_rfl⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU (r x₀) hr₀_mem
  have hr_ev : ∀ᶠ x in 𝓝 x₀, r x < r x₀ + δ :=
    continuous_parabolicRadius.continuousAt.eventually
      (gt_mem_nhds (lt_add_of_pos_right (r x₀) hδ_pos))
  filter_upwards [hr_ev] with x hx_lt y hy
  rcases le_or_gt y (r x₀) with hy_le | hy_gt
  · exact hK_sub ⟨hy.1, hy_le⟩
  · refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
    linarith [hy.2]

private lemma infValue_parabolicObjective (x : ℝ) :
    infValue parabolicObjective parabolicIntervalK x = ((- (x ^ 2) : ℝ) : EReal) := by
  have h1_mem : (1 : ℝ) ∈ parabolicIntervalK x :=
    ⟨zero_le_one, by
      change (1 : ℝ) ≤ 1 / (1 + x ^ 2) + 1
      have : 0 < 1 / (1 + x ^ 2) := by positivity
      linarith⟩
  refine le_antisymm ?_ (le_infValue_iff.mpr fun y _ ↦ ?_)
  · simpa [parabolicObjective] using infValue_le_of_mem h1_mem (f := parabolicObjective)
  · rw [parabolicObjective, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (y - 1)]

/-- Intended-domain non-vacuity check for `varPrinciple_of_completeMetric`,
`varPrinciple_separable`, and `varPrinciple_general`: a genuine non-constant constrained sup-inf
problem on `ℝ × ℝ` satisfying all standing and topological hypotheses. -/
theorem exists_nontrivial_constrained_supinf_witness :
    ∃ (f : ℝ × ℝ → EReal) (K : ℝ → Set ℝ),
      f (0, 1) ≠ f (1, 1) ∧
      IsProperBoundedAboveInf f K ∧ Continuous f ∧
        LowerHemicontinuous K ∧ UpperHemicontinuous K ∧ (∀ x : ℝ, IsCompact (K x)) ∧
        (∃ D : Set ((ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
          D ⊆ {gh : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) | IsWellPosed (perturbSeparable f gh.1 gh.2) K}) ∧
        (∃ D : Set ((ℝ × ℝ) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
          D ⊆ {u : (ℝ × ℝ) →ᵇ ℝ | IsWellPosed (perturbFun f u) K}) := by
  have hf_ne : parabolicObjective (0, 1) ≠ parabolicObjective (1, 1) := by
    rw [parabolicObjective, parabolicObjective]
    exact EReal.coe_ne_coe_iff.mpr (by norm_num)
  have hfA1 : IsProperBoundedAboveInf parabolicObjective parabolicIntervalK := by
    refine ⟨⟨0, fun x ↦ ?_⟩, ⟨0, mem_effDom_iff.mpr ?_⟩⟩
    · rw [infValue_parabolicObjective, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg x]
    · rw [infValue_parabolicObjective]; simp
  have hf_cont : Continuous parabolicObjective :=
    continuous_coe_real_ereal.comp
      (((continuous_snd.sub continuous_const).pow 2).sub (continuous_fst.pow 2))
  have hK_lsc := lowerHemicontinuous_parabolicIntervalK
  have hK_usc := upperHemicontinuous_parabolicIntervalK
  have hK_comp : ∀ x : ℝ, IsCompact (parabolicIntervalK x) := fun _ ↦ isCompact_Icc
  obtain ⟨hsep, hgen⟩ :=
    varPrinciple_of_completeMetric hfA1 hf_cont hK_lsc hK_usc hK_comp
  exact ⟨parabolicObjective, parabolicIntervalK, hf_ne, hfA1, hf_cont, hK_lsc, hK_usc,
    hK_comp, hsep, hgen⟩

private noncomputable def compactUnconstrainedObj (p : ℝ × unitInterval) : EReal :=
  ((((p.2 : ℝ) - 1 / 2) ^ 2 - p.1 ^ 2 : ℝ) : EReal)

private lemma infValue_compactUnconstrainedObj (x : ℝ) :
    infValue compactUnconstrainedObj (fun _ ↦ Set.univ) x = ((- (x ^ 2) : ℝ) : EReal) := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  refine le_antisymm ?_ (le_infValue_iff.mpr fun y _ ↦ ?_)
  · have hmem : half ∈ (Set.univ : Set unitInterval) := Set.mem_univ half
    simpa [compactUnconstrainedObj, half] using
      infValue_le_of_mem (f := compactUnconstrainedObj) (K := fun _ ↦ Set.univ) hmem
  · rw [compactUnconstrainedObj, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ((y : ℝ) - 1 / 2)]

/-- Intended-domain non-vacuity check for `varPrinciple_unconstrained_of_compact`: a non-constant
unconstrained problem on `ℝ × [0, 1]` satisfying all hypotheses and yielding dense $G_\delta$ sets
of well-posed separable and general perturbations. -/
theorem exists_nontrivial_unconstrained_compact_witness :
    ∃ f : ℝ × unitInterval → EReal,
      f (0, ⟨1 / 2, by norm_num⟩) ≠ f (1, ⟨1 / 2, by norm_num⟩) ∧
      IsProperBoundedAboveInf f (fun _ ↦ Set.univ) ∧ Continuous f ∧
        (∃ D : Set ((ℝ →ᵇ ℝ) × (unitInterval →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
          D ⊆ {gh : (ℝ →ᵇ ℝ) × (unitInterval →ᵇ ℝ) |
            IsWellPosed (perturbSeparable f gh.1 gh.2) (fun _ ↦ Set.univ)}) ∧
        (∃ D : Set ((ℝ × unitInterval) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
          D ⊆ {u : (ℝ × unitInterval) →ᵇ ℝ | IsWellPosed (perturbFun f u) (fun _ ↦ Set.univ)}) := by
  have hf_ne : compactUnconstrainedObj (0, ⟨1 / 2, by norm_num⟩) ≠
      compactUnconstrainedObj (1, ⟨1 / 2, by norm_num⟩) := by
    rw [compactUnconstrainedObj, compactUnconstrainedObj]
    exact EReal.coe_ne_coe_iff.mpr (by norm_num)
  have hfA1 : IsProperBoundedAboveInf compactUnconstrainedObj (fun _ ↦ Set.univ) := by
    refine ⟨⟨0, fun x ↦ ?_⟩, ⟨0, mem_effDom_iff.mpr ?_⟩⟩
    · rw [infValue_compactUnconstrainedObj, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg x]
    · rw [infValue_compactUnconstrainedObj]; simp
  have hf_cont : Continuous compactUnconstrainedObj :=
    continuous_coe_real_ereal.comp
      ((((continuous_subtype_val.comp continuous_snd).sub continuous_const).pow 2).sub
        (continuous_fst.pow 2))
  obtain ⟨hsep, hgen⟩ :=
    varPrinciple_unconstrained_of_compact ⟨Set.univ, dense_univ, inferInstance⟩
      ⟨Set.univ, dense_univ, inferInstance⟩ hfA1 hf_cont
  exact ⟨compactUnconstrainedObj, hf_ne, hfA1, hf_cont, hsep, hgen⟩

private noncomputable def negInvSqEReal (x : ℝ) : EReal :=
  if x = 0 then ⊥ else ((-(1 / x ^ 2) : ℝ) : EReal)

private lemma continuous_negInvSqEReal : Continuous negInvSqEReal := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · have h0 : negInvSqEReal 0 = ⊥ := by simp [negInvSqEReal]
    rw [ContinuousAt, h0, tendsto_order]
    refine ⟨fun b hb ↦ absurd hb not_lt_bot, fun b hb ↦ ?_⟩
    induction b with
    | bot => exact absurd hb (lt_irrefl ⊥)
    | top =>
      refine Eventually.of_forall fun x ↦ ?_
      dsimp only [negInvSqEReal]
      split_ifs
      · exact bot_lt_top
      · exact EReal.coe_lt_top _
    | coe r =>
      let δ : ℝ := if r ≤ 0 then 1 / Real.sqrt (1 - r) else 1
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        split_ifs with hr
        · exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
        · exact zero_lt_one
      have hinv_lt : -(1 / δ ^ 2) < r := by
        dsimp only [δ]
        split_ifs with hr
        · have h1r : 0 < 1 - r := by linarith
          have hsq : (1 / Real.sqrt (1 - r)) ^ 2 = 1 / (1 - r) := by
            rw [div_pow, one_pow, Real.sq_sqrt h1r.le]
          rw [hsq, one_div_one_div]
          linarith
        · linarith
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with x hx
      dsimp only [negInvSqEReal]
      split_ifs with hx0
      · exact EReal.bot_lt_coe r
      · rw [EReal.coe_lt_coe_iff]
        have hx_abs : |x| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
        have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        have hx_sq_lt : x ^ 2 < δ ^ 2 := by
          rw [← sq_abs x]
          exact sq_lt_sq' (by linarith [abs_nonneg x]) hx_abs
        have hrec : 1 / δ ^ 2 < 1 / x ^ 2 := one_div_lt_one_div_of_lt hx_sq_pos hx_sq_lt
        linarith
  · have hcont_real : ContinuousAt (fun x : ℝ ↦ ((-(1 / x ^ 2) : ℝ) : EReal)) x₀ :=
      (continuous_coe_real_ereal.continuousAt).comp
        (((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx₀))).neg)
    refine hcont_real.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx
    exact (ite_eq_right fun h ↦ absurd h hx).symm

/-- Intended-domain non-vacuity check for `varPrinciple_oneLevel_max`: an extended real-valued
continuous bounded-above proper function `f : ℝ → EReal` taking the value `⊥` at `0` satisfies
all hypotheses and admits a dense $G_\delta$ set of perturbations giving Tykhonov well-posed
maximization problems. -/
theorem exists_nontrivial_oneLevel_extended_witness :
    ∃ f : ℝ → EReal,
      f 0 = ⊥ ∧ Continuous f ∧ (∀ x : ℝ, f x < ⊤) ∧
        (∃ M : ℝ, ∀ x : ℝ, f x ≤ (M : EReal)) ∧ IsProperEReal f ∧
        ∃ D : Set (ℝ →ᵇ ℝ), IsGδ D ∧ Dense D ∧
          D ⊆ {g : ℝ →ᵇ ℝ | IsTykhonovWellPosedMax fun x ↦ f x + (g x : EReal)} := by
  have hf0 : negInvSqEReal 0 = ⊥ := by simp [negInvSqEReal]
  have hf_cont : Continuous negInvSqEReal := continuous_negInvSqEReal
  have hf_lt_top : ∀ x : ℝ, negInvSqEReal x < ⊤ := fun x ↦ by
    dsimp only [negInvSqEReal]
    split_ifs
    · exact bot_lt_top
    · exact EReal.coe_lt_top _
  have hf_bdd : ∃ M : ℝ, ∀ x : ℝ, negInvSqEReal x ≤ (M : EReal) := ⟨0, fun x ↦ by
    dsimp only [negInvSqEReal]
    split_ifs
    · exact bot_le
    · rw [EReal.coe_le_coe_iff]
      have hpos : 0 ≤ 1 / x ^ 2 := by positivity
      linarith⟩
  have hf_prop : IsProperEReal negInvSqEReal := ⟨1, mem_effDom_iff.mpr (by
    have h1 : negInvSqEReal 1 = ((-1 : ℝ) : EReal) := by
      rw [negInvSqEReal, ite_eq_right fun h ↦ absurd h one_ne_zero]; norm_num
    rw [h1]
    exact ⟨EReal.bot_lt_coe (-1), EReal.coe_lt_top (-1)⟩)⟩
  exact ⟨negInvSqEReal, hf0, hf_cont, hf_lt_top, hf_bdd, hf_prop,
    varPrinciple_oneLevel_max ⟨Set.univ, dense_univ, inferInstance⟩
      hf_cont hf_bdd hf_prop⟩

private noncomputable def cechNonmetrizableObj (p : ℝ × (ℝ → unitInterval)) : EReal :=
  ((((p.2 0 : ℝ) - 1 / 2) ^ 2 - p.1 ^ 2 : ℝ) : EReal)

private lemma infValue_cechNonmetrizableObj (x : ℝ) :
    infValue cechNonmetrizableObj (fun _ ↦ Set.univ) x = ((- (x ^ 2) : ℝ) : EReal) := by
  let y₀ : ℝ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
  refine le_antisymm ?_ (le_infValue_iff.mpr fun y _ ↦ ?_)
  · simpa [cechNonmetrizableObj, y₀] using
      infValue_le_of_mem (f := cechNonmetrizableObj) (K := fun _ ↦ Set.univ) (Set.mem_univ y₀)
  · rw [cechNonmetrizableObj, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg ((y 0 : ℝ) - 1 / 2)]

private lemma not_metrizableSpace_real_fun_unitInterval :
    ¬ MetrizableSpace (ℝ → unitInterval) := by
  intro hmet
  have : FirstCountableTopology (ℝ → unitInterval) := hmet.firstCountableTopology
  let f₀ : ℝ → unitInterval := fun _ ↦ 0
  obtain ⟨U, hU⟩ := (nhds f₀).exists_antitone_basis
  have hS : ∀ n : ℕ, ∃ S : Finset ℝ, ∀ g : ℝ → unitInterval, (∀ x ∈ S, g x = 0) → g ∈ U n := by
    intro n
    obtain ⟨W, ⟨hfW, hW_open⟩, hWU⟩ := (nhds_basis_opens f₀).mem_iff.mp (hU.mem n)
    obtain ⟨I, V, hV, hIV⟩ := isOpen_pi_iff.mp hW_open f₀ hfW
    refine ⟨I, fun g hg ↦ hWU (hIV fun x hx ↦ ?_)⟩
    rw [hg x hx]
    exact (hV x hx).2
  choose S hS using hS
  have hcount : (⋃ n : ℕ, (S n : Set ℝ)).Countable :=
    Set.countable_iUnion fun n ↦ (S n).countable_toSet
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ ⋃ n : ℕ, (S n : Set ℝ) := by
    by_contra! hall
    exact Cardinal.not_countable_real (hcount.mono fun x _ ↦ hall x)
  rw [Set.mem_iUnion] at hr
  push Not at hr
  let g : ℝ → unitInterval := fun x ↦ if x = r then 1 else 0
  have hgf : g = f₀ := by
    refine tendsto_nhds_unique (l := Filter.atTop) (f := fun _ : ℕ ↦ g) tendsto_const_nhds ?_
    rw [hU.tendsto_right_iff]
    intro n _
    exact Filter.Eventually.of_forall fun _ ↦
      hS n g fun x hx ↦ ite_eq_right fun (hxr : x = r) ↦ hr n (hxr ▸ hx)
  have h10 : (1 : unitInterval) = 0 := by
    simpa [g, f₀] using congr_fun hgf r
  exact one_ne_zero h10

/-- Intended-domain non-vacuity check for `varPrinciple_generalized_of_cechComplete`,
`varPrinciple_generalized_separable`, and `varPrinciple_generalized_general`: a non-constant
sup-inf problem on the non-metrizable Čech-complete space `ℝ × (ℝ → [0, 1])` satisfying all
hypotheses and yielding dense $G_\delta$ sets of generalized well-posed separable and general
perturbations. -/
theorem exists_nontrivial_generalized_cechComplete_witness :
    ∃ f : ℝ × (ℝ → unitInterval) → EReal,
      ¬ MetrizableSpace (ℝ → unitInterval) ∧
      f (0, fun _ ↦ ⟨1 / 2, by norm_num⟩) ≠ f (1, fun _ ↦ ⟨1 / 2, by norm_num⟩) ∧
      IsProperBoundedAboveInf f (fun _ ↦ Set.univ) ∧ Continuous f ∧
        (∃ D : Set ((ℝ →ᵇ ℝ) × ((ℝ → unitInterval) →ᵇ ℝ)), IsGδ D ∧ Dense D ∧
          D ⊆ {gh : (ℝ →ᵇ ℝ) × ((ℝ → unitInterval) →ᵇ ℝ) |
            IsGeneralizedWellPosed (perturbSeparable f gh.1 gh.2) (fun _ ↦ Set.univ)}) ∧
        (∃ D : Set ((ℝ × (ℝ → unitInterval)) →ᵇ ℝ), IsGδ D ∧ Dense D ∧
          D ⊆ {u : (ℝ × (ℝ → unitInterval)) →ᵇ ℝ |
            IsGeneralizedWellPosed (perturbFun f u) (fun _ ↦ Set.univ)}) := by
  have hf_ne : cechNonmetrizableObj (0, fun _ ↦ ⟨1 / 2, by norm_num⟩) ≠
      cechNonmetrizableObj (1, fun _ ↦ ⟨1 / 2, by norm_num⟩) := by
    rw [cechNonmetrizableObj, cechNonmetrizableObj]
    exact EReal.coe_ne_coe_iff.mpr (by norm_num)
  have hfA1 : IsProperBoundedAboveInf cechNonmetrizableObj (fun _ ↦ Set.univ) := by
    refine ⟨⟨0, fun x ↦ ?_⟩, ⟨0, mem_effDom_iff.mpr ?_⟩⟩
    · rw [infValue_cechNonmetrizableObj, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg x]
    · rw [infValue_cechNonmetrizableObj]; simp
  have hf_cont : Continuous cechNonmetrizableObj :=
    continuous_coe_real_ereal.comp
      ((((continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)).sub
          continuous_const).pow 2).sub (continuous_fst.pow 2))
  have : IsCechCompleteSpace ℝ := isCechCompleteSpace_real
  have : IsCechCompleteSpace (ℝ → unitInterval) := IsCechCompleteSpace.of_compactSpace
  have hprod_cc : IsCechCompleteSpace (ℝ × (ℝ → unitInterval)) :=
    IsCechCompleteSpace.prod
  let K : ℝ → Set (ℝ → unitInterval) := fun _ ↦ Set.univ
  have hgr_eq : SetValuedMap.graph K = Set.univ := by
    ext ⟨x, y⟩; simp [K, SetValuedMap.mem_graph_iff]
  have hE : ∃ E : Set (SetValuedMap.graph K), Dense E ∧ IsCechCompleteSpace E := by
    let e : (ℝ × (ℝ → unitInterval)) ≃ₜ (Set.univ : Set (SetValuedMap.graph K)) :=
      { toFun := fun p ↦ ⟨⟨p, hgr_eq ▸ Set.mem_univ p⟩, Set.mem_univ _⟩
        invFun := fun q ↦ q.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          ((continuous_id.subtype_mk _).subtype_mk _)
        continuous_invFun := continuous_subtype_val.comp continuous_subtype_val }
    exact ⟨Set.univ, dense_univ, @Homeomorph.isCechCompleteSpace _ _ _ _ e hprod_cc⟩
  obtain ⟨hsep, hgen⟩ := varPrinciple_generalized_of_cechComplete hfA1 hf_cont
    lowerHemicontinuous_const_univ upperHemicontinuous_const_univ (fun _ ↦ isCompact_univ) hE
  exact ⟨cechNonmetrizableObj, not_metrizableSpace_real_fun_unitInterval, hf_ne, hfA1, hf_cont,
    hsep, hgen⟩

end Witnesses

end Papers.arxiv_2609_28289
