module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinni Lin, Fernando Antoneli, Yangyang
   Wang, "Automated Classification of Homeostasis Structure in Input-Output Networks",
   arXiv:2603.08882 (v1), https://arxiv.org/abs/2603.08882v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homeostasis.Factorization
public import PaperLib.Dynamics.Homeostasis.VectorDeterminant

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FinCases

/-!
# Multiple-Input Networks, Augmented SISO Equivalence, and MISO Classification

Formalizes Section 2.2 (`\label{sec:multipleinput}`, Subsections 2.2.1–2.2.2) of Xinni Lin,
Fernando Antoneli, and Yangyang Wang, *Automated Classification of Homeostasis Structure in
Input-Output Networks* (`arXiv:2603.08882v1`), under standard Lean axioms:
- **Subsection 2.2.1**: `IsAdmissibleMultiInputSISO`, Cramer's rule,
  partial expansion and `n = 1` specialization, `IsCoreMISO`, `misoCoreSubnetwork`, core reduction,
  `thm_genH_augmented_siso_equivalence`, `thm_genH_ordered_and_formal_det`, and input placement in
  `G^◇` (`augmentedDigraph_inputs_in_first_superSimpleSubnetwork`).
- **Subsection 2.2.2**: `ExhibitsMISOInfinitesimalHomeostasis`, gradient and
  `N = 1` / `N = n = 1` formulas, `specializedCoreVertexSet`, non-core specialization witness,
  `thm_zero_set_and_pleiotropic_dichotomy`, `ExhibitsPleiotropicHomeostasis`,
  `ExhibitsCoincidentalHomeostasis`, and `misoPleiotropic_and_coincidental_witnesses_strict`.
-/

public section

namespace Papers.arxiv_2603_08882

open Dynamics Filter Finset Function Matrix Relation
open scoped Topology

/-! ### Section 1: Multiple-Input-Node SISO Networks, Core Reduction, and Augmentation -/

section MultiInputSISO
variable {V InIdx : Type*}

/-- Admissibility of `F` for a multiple-input-node SISO network `(G, ι)` at `(X₀, I₀)`. -/
def IsAdmissibleMultiInputSISO [Fintype V] (G : Digraph V) (ι : InIdx → V)
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V) (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) : Prop :=
  F (X₀, I₀) = 0 ∧
    (∃ F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V, HasStrictFDerivAt F F' (X₀, I₀)) ∧
    IsMatrixCompatible G (spatialJacobian F X₀ I₀) ∧
    (∀ j : V, j ∉ Set.range ι → inputSensitivity F X₀ I₀ j = 0)
/-- Definitional unfolding of `IsAdmissibleMultiInputSISO`. -/
theorem isAdmissibleMultiInputSISO_def [Fintype V] (G : Digraph V) (ι : InIdx → V)
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V) (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) :
    IsAdmissibleMultiInputSISO G ι F X₀ I₀ = (F (X₀, I₀) = 0 ∧
      (∃ F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V, HasStrictFDerivAt F F' (X₀, I₀)) ∧
      IsMatrixCompatible G (spatialJacobian F X₀ I₀) ∧
      (∀ j : V, j ∉ Set.range ι → inputSensitivity F X₀ I₀ j = 0)) := by rfl
/-- Characterization of `IsAdmissibleMultiInputSISO`. -/
@[simp, grind =] theorem isAdmissibleMultiInputSISO_iff [Fintype V] (G : Digraph V) (ι : InIdx → V)
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V) (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) :
    IsAdmissibleMultiInputSISO G ι F X₀ I₀ ↔ F (X₀, I₀) = 0 ∧
      (∃ F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V, HasStrictFDerivAt F F' (X₀, I₀)) ∧
      IsMatrixCompatible G (spatialJacobian F X₀ I₀) ∧
      (∀ j : V, j ∉ Set.range ι → inputSensitivity F X₀ I₀ j = 0) := by rfl

private noncomputable def embedFin1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ({ toFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t), map_add' := fun _ _ ↦ by ext i; simp
     map_smul' := fun _ _ ↦ by ext i; simp } :
    ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).toContinuousLinearMap
private noncomputable def projFin1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
private lemma isAdmissibleMISO_of_multiInputSISO [Fintype V] {G : Digraph V} {ι : InIdx → V}
    {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V} {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
    (hAdm : IsAdmissibleMultiInputSISO G ι F X₀ I₀) :
    let F₁ : EuclideanSpace ℝ V × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ V :=
      fun p ↦ F (p.1, projFin1 p.2)
    let I₁ := embedFin1 I₀
    IsAdmissibleMISO G ι F₁ X₀ I₁ ∧ misoSpatialJacobian F₁ X₀ I₁ = spatialJacobian F X₀ I₀ ∧
      misoInputSensitivity F₁ X₀ I₁ 0 = inputSensitivity F X₀ I₀ := by
  intro F₁ I₁; obtain ⟨hEq, ⟨F', hF'⟩, hComp, hSens⟩ := (isAdmissibleMultiInputSISO_iff ..).mp hAdm
  let L : EuclideanSpace ℝ V × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ V × ℝ :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ (Fin 1))).prod
      (projFin1.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ (Fin 1))))
  have hF₁Strict : HasStrictFDerivAt F₁ (F'.comp L) (X₀, I₁) :=
    hF'.comp (X₀, I₁) L.hasStrictFDerivAt
  have hSensEq : misoInputSensitivity F₁ X₀ I₁ 0 = inputSensitivity F X₀ I₀ := by
    ext j; let pj : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V ↦ ℝ) j
    have hg : DifferentiableAt ℝ (fun t : ℝ ↦ pj (F (X₀, t))) I₀ :=
      (pj.differentiableAt.comp (X₀, I₀) hF'.differentiableAt).comp I₀
        ((differentiableAt_const X₀).prodMk differentiableAt_id)
    rw [inputSensitivity_apply, misoInputSensitivity_apply, deriv]
    change (fderiv ℝ ((fun t ↦ pj (F (X₀, t))) ∘ projFin1) I₁)
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) = (fderiv ℝ (fun t ↦ pj (F (X₀, t))) I₀) 1
    rw [(hg.hasFDerivAt.comp I₁ projFin1.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
    have hb0 : projFin1 (EuclideanSpace.basisFun (Fin 1) ℝ 0) = 1 := by
      simp [projFin1, EuclideanSpace.basisFun_apply]
    rw [hb0]
  refine ⟨(isAdmissibleMISO_iff ..).mpr ⟨hEq, ⟨_, hF₁Strict⟩, hComp, fun M j hj ↦ ?_⟩, rfl, hSensEq⟩
  rw [Subsingleton.elim M 0, hSensEq]; exact hSens j hj

/-- **Cramer's Rule for Multiple-Input-Node SISO Networks**. -/
theorem deriv_output_eq_cramer_multiInputSISO [Fintype V] [DecidableEq V] {G : Digraph V}
    {ι : InIdx → V} (o : V) {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ} {X : ℝ → EuclideanSpace ℝ V}
    (hAdm : IsAdmissibleMultiInputSISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (spatialJacobian F X₀ I₀))
    (hX₀ : X I₀ = X₀) (hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) (hDiff : DifferentiableAt ℝ X I₀) :
    let J := spatialJacobian F X₀ I₀; let b := inputSensitivity F X₀ I₀
    deriv (fun I ↦ X I o) I₀ = (generalizedHomeostasisMatrix J b o).det / J.det ∧
    (deriv (fun I ↦ X I o) I₀ = 0 ↔ (generalizedHomeostasisMatrix J b o).det = 0) ∧
    (HasDerivAt (fun I ↦ X I o) 0 I₀ ↔ (generalizedHomeostasisMatrix J b o).det = 0) := by
  intro J b; obtain ⟨hAdm₁, hJacEq, hSensEq⟩ := isAdmissibleMISO_of_multiInputSISO hAdm
  let X₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ V := fun I ↦ X (projFin1 I)
  have hFX₁ := (projFin1.continuous.tendsto (embedFin1 I₀)).eventually hFX
  have hDiff₁ := hDiff.comp (embedFin1 I₀) projFin1.differentiableAt
  have hGrad := fderiv_output_eq_gradient_miso o hAdm₁ (hJacEq ▸ hStab) hX₀ hFX₁ hDiff₁ 0
  rw [hJacEq, hSensEq] at hGrad
  let po : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V ↦ ℝ) o
  have hDiffOut : DifferentiableAt ℝ (fun t : ℝ ↦ X t o) I₀ := po.differentiableAt.comp I₀ hDiff
  have hChain : HasFDerivAt (fun t : ℝ ↦ X t o)
      ((fderiv ℝ (fun I ↦ X₁ I o) (embedFin1 I₀)).comp embedFin1) I₀ :=
    (po.differentiableAt.comp (embedFin1 I₀) hDiff₁).hasFDerivAt.comp I₀ embedFin1.hasFDerivAt
  have hb : embedFin1 1 = EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    ext i; fin_cases i; simp [embedFin1, EuclideanSpace.basisFun_apply]
  have hDeriv : deriv (fun I ↦ X I o) I₀ = (generalizedHomeostasisMatrix J b o).det / J.det := by
    rw [hChain.hasDerivAt.deriv, ContinuousLinearMap.comp_apply, hb, hGrad]
  have hIff : deriv (fun I ↦ X I o) I₀ = 0 ↔ (generalizedHomeostasisMatrix J b o).det = 0 := by
    rw [hDeriv, div_eq_zero_iff]; simp [J, det_ne_zero_of_isLinearlyStableMatrix hStab]
  exact ⟨hDeriv, hIff, ⟨fun h0 ↦ hIff.mp h0.deriv, fun hD ↦ (hIff.mpr hD) ▸ hDiffOut.hasDerivAt⟩⟩
/-- **Implicit Function Continuation and Cramer's Rule for Multi-Input-Node SISO Networks**. -/
theorem exists_equilibrium_and_cramer_multiInputSISO [Fintype V] [DecidableEq V] {G : Digraph V}
    {ι : InIdx → V} (o : V) {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ} (hAdm : IsAdmissibleMultiInputSISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (spatialJacobian F X₀ I₀)) :
    let J := spatialJacobian F X₀ I₀; let b := inputSensitivity F X₀ I₀
    ∃ X : ℝ → EuclideanSpace ℝ V, X I₀ = X₀ ∧ (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) ∧
      (∃ X' : ℝ →L[ℝ] EuclideanSpace ℝ V, HasStrictFDerivAt X X' I₀) ∧
      deriv (fun I ↦ X I o) I₀ = (generalizedHomeostasisMatrix J b o).det / J.det ∧
      (HasDerivAt (fun I ↦ X I o) 0 I₀ ↔ (generalizedHomeostasisMatrix J b o).det = 0) := by
  intro J b; obtain ⟨hAdm₁, hJacEq, _⟩ := isAdmissibleMISO_of_multiInputSISO hAdm
  obtain ⟨X₁, hX₁₀, hFX₁, ⟨_, hStrict₁⟩, _⟩ :=
    exists_implicitEq_and_gradient_miso o hAdm₁ (hJacEq ▸ hStab)
  have hStrict := hStrict₁.comp I₀ embedFin1.hasStrictFDerivAt
  have hFX := (embedFin1.continuous.tendsto I₀).eventually hFX₁
  obtain ⟨hc1, _, hc3⟩ :=
    deriv_output_eq_cramer_multiInputSISO o hAdm hStab hX₁₀ hFX hStrict.differentiableAt
  exact ⟨fun t ↦ X₁ (embedFin1 t), hX₁₀, hFX, ⟨_, hStrict⟩, hc1, hc3⟩
/-- **Partial Homeostasis Expansion and `n = 1` Specialization**. -/
theorem det_generalizedHomeostasis_siso_expand_and_unique [Fintype V] [DecidableEq V]
    [Fintype InIdx] {G : Digraph V} {ι : InIdx → V} (o : V)
    {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V} {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
    (hι : Function.Injective ι) (hAdm : IsAdmissibleMultiInputSISO G ι F X₀ I₀) :
    let J := spatialJacobian F X₀ I₀; let b := inputSensitivity F X₀ I₀
    (generalizedHomeostasisMatrix J b o).det = (∑ m : InIdx,
      - (Equiv.Perm.sign (Equiv.swap (ι m) o) : ℝ) * b (ι m) *
        (sisoHomeostasisMatrix J (ι m) o).det) ∧
    (∀ [Unique InIdx], (generalizedHomeostasisMatrix J b o).det =
      - (Equiv.Perm.sign (Equiv.swap (ι default) o) : ℝ) * b (ι default) *
        (sisoHomeostasisMatrix J (ι default) o).det) := by
  intro J b; have hSens := ((isAdmissibleMultiInputSISO_iff ..).mp hAdm).2.2.2
  refine ⟨det_generalizedHomeostasisMatrix_eq_sum_partial J ι b o hι hSens, fun [Unique InIdx] ↦ ?_⟩
  rw [det_generalizedHomeostasisMatrix_eq_sum_partial J ι b o hι hSens, Fintype.sum_unique]

/-- Core predicate for multiple-input networks. -/
def IsCoreMISO (G : Digraph V) (ι : InIdx → V) (o : V) : Prop :=
  ∀ v : V, (∃ m : InIdx, IsDownstream G (ι m) v) ∧ IsUpstream G o v
/-- Definitional unfolding of `IsCoreMISO`. -/
theorem isCoreMISO_def (G : Digraph V) (ι : InIdx → V) (o : V) :
    IsCoreMISO G ι o = ∀ v : V, (∃ m : InIdx, IsDownstream G (ι m) v) ∧ IsUpstream G o v := by rfl
/-- Characterization of `IsCoreMISO`. -/
@[simp, grind =] theorem isCoreMISO_iff {G : Digraph V} {ι : InIdx → V} {o : V} :
    IsCoreMISO G ι o ↔ ∀ v : V, (∃ m : InIdx, IsDownstream G (ι m) v) ∧ IsUpstream G o v := by rfl
/-- `IsCoreMISO G ι o` holds iff `misoCoreVertexSet G ι Set.univ o = Set.univ`. -/
theorem isCoreMISO_iff_misoCoreVertexSet_eq_univ {G : Digraph V} {ι : InIdx → V} {o : V} :
    IsCoreMISO G ι o ↔ misoCoreVertexSet G ι Set.univ o = Set.univ := by
  rw [isCoreMISO_iff, Set.eq_univ_iff_forall]
  exact forall_congr' fun v ↦ by simp [mem_misoCoreVertexSet]
/-- The core subnetwork `G_c` induced on `misoCoreVertexSet G ι Set.univ o`. -/
def misoCoreSubnetwork (G : Digraph V) (ι : InIdx → V) (o : V) :
    Digraph (misoCoreVertexSet G ι Set.univ o) := G.induce (misoCoreVertexSet G ι Set.univ o)
/-- Definitional unfolding of `misoCoreSubnetwork`. -/
theorem misoCoreSubnetwork_def (G : Digraph V) (ι : InIdx → V) (o : V) :
    misoCoreSubnetwork G ι o = G.induce (misoCoreVertexSet G ι Set.univ o) := by rfl
/-- Adjacency characterization for `misoCoreSubnetwork`. -/
@[simp, grind =] theorem misoCoreSubnetwork_adj {G : Digraph V} {ι : InIdx → V} {o : V}
    {u v : misoCoreVertexSet G ι Set.univ o} :
    (misoCoreSubnetwork G ι o).Adj u v ↔ G.Adj u.1 v.1 := Digraph.induce_adj

private lemma reflTransGen_induce_misoCore {G : Digraph V} {ι : InIdx → V} {S : Set InIdx} {o : V}
    {u : V} (hu : u ∈ misoCoreVertexSet G ι S o) :
    ∀ {w : V} (hw : w ∈ misoCoreVertexSet G ι S o), ReflTransGen G.Adj u w →
      ReflTransGen (G.induce (misoCoreVertexSet G ι S o)).Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
  intro w hw huw; induction huw with
  | refl => exact .refl
  | @tail x y hux hxy ih =>
    obtain ⟨⟨m, hm, hmu⟩, _⟩ := mem_misoCoreVertexSet.mp hu
    obtain ⟨_, hyo⟩ := mem_misoCoreVertexSet.mp hw
    exact (ih (mem_misoCoreVertexSet.mpr ⟨⟨m, hm, hmu.trans hux⟩,
      isUpstream_iff.mpr ((isDownstream_of_adj hxy).trans hyo)⟩)).tail (Digraph.induce_adj.mpr hxy)
/-- When `[Nonempty InIdx]` and every input reaches `o`, `misoCoreSubnetwork G ι o` is core. -/
theorem isCoreMISO_coreSubnetwork [Nonempty InIdx] {G : Digraph V} {ι : InIdx → V} {o : V}
    (hdown : ∀ m : InIdx, IsDownstream G (ι m) o) :
    let m₀ := Classical.arbitrary InIdx
    let hne : (misoCoreVertexSet G ι Set.univ o).Nonempty :=
      ⟨ι m₀, mem_misoCoreVertexSet_input_of_isDownstream (Set.mem_univ m₀) (hdown m₀)⟩
    IsCoreMISO (misoCoreSubnetwork G ι o)
      (fun m ↦ ⟨ι m, mem_misoCoreVertexSet_input_of_isDownstream (Set.mem_univ m) (hdown m)⟩)
      ⟨o, mem_misoCoreVertexSet_output_of_nonempty hne⟩ := by
  intro m₀ hne v; obtain ⟨⟨m, _, hmv⟩, hvo⟩ := mem_misoCoreVertexSet.mp v.2
  exact ⟨⟨m, reflTransGen_induce_misoCore
    (mem_misoCoreVertexSet_input_of_isDownstream (Set.mem_univ m) (hdown m)) v.2 hmv⟩,
    reflTransGen_induce_misoCore v.2 (mem_misoCoreVertexSet_output_of_nonempty hne) hvo⟩
/-- **Core Determinant Reduction for Multi-Input-Node SISO Networks**. -/
theorem det_generalizedHomeostasis_multiInput_eq_zero_iff_core [Fintype V] [DecidableEq V]
    {G : Digraph V} {ι : InIdx → V} (o : V) {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ} (hAdm : IsAdmissibleMultiInputSISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (spatialJacobian F X₀ I₀))
    (hNonempty : (misoCoreVertexSet G ι Set.univ o).Nonempty)
    [Fintype (misoCoreVertexSet G ι Set.univ o)] :
    let Vc := misoCoreVertexSet G ι Set.univ o
    let JVc := (spatialJacobian F X₀ I₀).submatrix (Subtype.val : Vc → V) Subtype.val
    let oc : Vc := ⟨o, mem_misoCoreVertexSet_output_of_nonempty hNonempty⟩
    (generalizedHomeostasisMatrix (spatialJacobian F X₀ I₀) (inputSensitivity F X₀ I₀) o).det = 0 ↔
      (generalizedHomeostasisMatrix JVc (inputSensitivity F X₀ I₀ ∘ Subtype.val) oc).det = 0 := by
  obtain ⟨_, _, hComp, hSens⟩ := (isAdmissibleMultiInputSISO_iff ..).mp hAdm
  exact det_generalizedHomeostasisMatrix_eq_zero_iff_core G ι Set.univ o _ _ hComp hStab
    (fun v hv ↦ hSens v (by simpa using hv)) hNonempty

private lemma det_augmentedJacobian {R : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    (J : Matrix V V R) (a : R) (b : V → R) : (augmentedJacobian J a b).det = a * J.det := by
  let e : Unit ⊕ V ≃ Option V := Equiv.mk (Sum.elim (fun _ ↦ none) some)
    (fun x ↦ Option.elim x (Sum.inl ()) Sum.inr) (fun x ↦ by cases x <;> rfl)
    (fun x ↦ by cases x <;> rfl)
  have hblk : (augmentedJacobian J a b).submatrix e e =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ a) 0 (Matrix.of fun i _ ↦ b i) J := by
    ext (⟨⟩ | i) (⟨⟩ | j) <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
  rfl
/-- **Augmented Single-Input SISO Equivalence**. -/
theorem thm_genH_augmented_siso_equivalence [Fintype V] [DecidableEq V] {G : Digraph V}
    {ι : InIdx → V} (o : V) {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ} (hAdm : IsAdmissibleMultiInputSISO G ι F X₀ I₀) :
    let J := spatialJacobian F X₀ I₀; let b := inputSensitivity F X₀ I₀
    let Jaug := spatialJacobian (augmentedField F) (augState I₀ X₀) I₀
    (∀ xStar : ℝ, augmentedField F (augState xStar X₀, I₀) = 0 ↔ xStar = I₀ ∧ F (X₀, I₀) = 0) ∧
    IsAdmissibleSISO (augmentedDigraph G ι) none (augmentedField F) (augState I₀ X₀) I₀ ∧
    (IsLinearlyStableMatrix Jaug ↔ IsLinearlyStableMatrix J) ∧ Jaug.det = - J.det ∧
    inputSensitivity (augmentedField F) (augState I₀ X₀) I₀ none = 1 ∧
    (sisoHomeostasisMatrix Jaug none (some o)).det = - (generalizedHomeostasisMatrix J b o).det ∧
    ((sisoHomeostasisMatrix Jaug none (some o)).det = 0 ↔
      (generalizedHomeostasisMatrix J b o).det = 0) := by
  intro J b Jaug; obtain ⟨hEq, hDiff, hComp, hSens⟩ := (isAdmissibleMultiInputSISO_iff ..).mp hAdm
  have hJacAug : Jaug = augmentedJacobian J (-1) b := spatialJacobian_augmentedField hDiff
  have hSensNone : inputSensitivity (augmentedField F) (augState I₀ X₀) I₀ none = 1 := by
    rw [inputSensitivity_apply]
    have hfun : (fun I : ℝ ↦ augmentedField F (augState I₀ X₀, I) none) =
        ((id : ℝ → ℝ) - fun _ ↦ I₀) := by ext I; simp
    rw [hfun]; simpa using ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.sub
      (hasFDerivAt_const I₀ I₀)).hasDerivAt.deriv
  have hDetH : (sisoHomeostasisMatrix Jaug none (some o)).det =
      - (generalizedHomeostasisMatrix J b o).det := by
    rw [hJacAug]; exact det_sisoHomeostasisMatrix_augmentedJacobian _ (-1) _ o
  refine ⟨fun xStar ↦ augmentedField_eq_zero_iff F xStar X₀ I₀,
    isAdmissibleSISO_augmentedField hEq hDiff hComp hSens, ?_, ?_, hSensNone, hDetH, ?_⟩
  · rw [hJacAug]; exact isLinearlyStableMatrix_augmentedJacobian_iff _ _
  · rw [hJacAug, det_augmentedJacobian, neg_one_mul]
  · rw [hDetH, neg_eq_zero]
/-- **Ordered-Column and Formal Polynomial Identities for `\label{thm:GenH}`**. -/
theorem thm_genH_ordered_and_formal_det [Fintype V] [DecidableEq V]
    (G : Digraph V) (ι : InIdx → V) (o : V) :
    (∀ {R : Type*} [CommRing R] {n : ℕ} (J : Matrix V V R) (a : R) (b : V → R)
       (π : V ≃ Fin (n + 1)) (ho : π o = Fin.last n),
      ((sisoHomeostasisRect (augmentedJacobian J a b) none (some o)).submatrix
          (π.symm.trans (optionSomeEquiv : V ≃ {w : Option V // w ≠ none}))
          (orderedAugColEquiv π o ho)).det =
        (-1 : R) ^ Fintype.card V * (generalizedHomeostasisMatrix J b o).det) ∧
    (let F := formalJacobian (augmentedDigraph G ι)
     (sisoHomeostasisMatrix F none (some o)).det =
       - (generalizedHomeostasisMatrix (Matrix.of fun i j ↦ F (some i) (some j))
           (fun i ↦ F (some i) none) o).det) := by
  refine ⟨fun J a b π ho ↦ det_sisoHomeostasisRect_augmentedJacobian_ordered_last J a b o π ho, ?_⟩
  let F := formalJacobian (augmentedDigraph G ι)
  have hF : F = augmentedJacobian (Matrix.of fun i j ↦ F (some i) (some j)) (F none none)
      (fun i ↦ F (some i) none) := Matrix.ext fun r c ↦ match r, c with
    | none, none | some _, none | some _, some _ => rfl
    | none, some j => formalJacobian_apply_neg (augmentedDigraph G ι)
        (not_or.mpr ⟨(Option.some_ne_none j).symm, (augmentedDigraph_adj_some_none G ι j).mp⟩)
  change (sisoHomeostasisMatrix F none (some o)).det = _
  rw [hF]; exact det_sisoHomeostasisMatrix_augmentedJacobian _ _ _ o
/-- In `augmentedDigraph G ι`, `none ≠ some o` always holds even when `o = ι m`. -/
theorem augmentedDigraph_input_ne_output (o : V) : (none : Option V) ≠ some o :=
  (Option.some_ne_none o).symm
/-- **Input Counterweight Placement in `G^◇`**: when `[Finite V] [Nonempty InIdx]` and every input
`ι m` reaches `o` in `G`, `1 ≤ superSimpleOrderCount G^◇ none (some o)` and every `some (ι m)` lies
in the first super-simple subnetwork `L(none, ρ₁)` of `G^◇ = augmentedDigraph G ι`. -/
theorem augmentedDigraph_inputs_in_first_superSimpleSubnetwork [Finite V] [Nonempty InIdx]
    (G : Digraph V) (ι : InIdx → V) (o : V) (hdown : ∀ m : InIdx, IsDownstream G (ι m) o) :
    let Gaug := augmentedDigraph G ι
    ∃ hq : 1 ≤ superSimpleOrderCount Gaug none (some o), ∀ m : InIdx,
      some (ι m) ∈ superSimpleSubnetworkVertexSet Gaug none (some o) none
        (superSimpleSeq Gaug none (some o) ⟨1, Nat.lt_succ_of_le hq⟩) := by
  classical
  intro Gaug; let m₀ := Classical.arbitrary InIdx
  have hneAug : (none : Option V) ≠ some o := augmentedDigraph_input_ne_output o
  have hDownAug : IsDownstream Gaug none (some o) :=
    (isDownstream_of_adj ((augmentedDigraph_adj_none_some G ι (ι m₀)).mpr ⟨m₀, rfl⟩)).trans
      ((isDownstream_iff.mp (hdown m₀)).lift some fun _ _ h ↦
        (augmentedDigraph_adj_some_some G ι _ _).mpr h)
  have hq : 1 ≤ superSimpleOrderCount Gaug none (some o) :=
    one_le_superSimpleOrderCount hneAug hDownAug
  let j₀ : Fin (superSimpleOrderCount Gaug none (some o)) := ⟨0, hq⟩
  have hj₀_zero : superSimpleSeq Gaug none (some o) j₀.castSucc = none :=
    superSimpleSeq_zero hneAug hDownAug
  let ρ₁ := superSimpleSeq Gaug none (some o) j₀.succ
  have hρ₁_ss : IsSuperSimpleNode Gaug none (some o) ρ₁ :=
    (mem_range_superSimpleSeq_iff hneAug hDownAug).mp ⟨j₀.succ, rfl⟩
  have hρ₁_ne : ρ₁ ≠ none := hj₀_zero ▸
    (superSimpleSeq_injective hneAug hDownAug).ne j₀.castSucc_lt_succ.ne'
  refine ⟨hq, fun m ↦ ?_⟩; rw [mem_superSimpleSubnetworkVertexSet_iff]
  obtain ⟨S, hS, _, hEq | ⟨⟨L, R, hSeq, hmL⟩, _⟩⟩ :=
    input_eq_or_between_of_isSuperSimpleNode_augmentedDigraph G ι o hdown hρ₁_ss hρ₁_ne m
  · exact Or.inr (Or.inl hEq)
  · have hEq' : S = [] ++ superSimpleSeq Gaug none (some o) j₀.castSucc ::
        (L ++ superSimpleSeq Gaug none (some o) j₀.succ :: R) := by simpa [hj₀_zero] using hSeq
    have hMem := mem_simpleInterval_of_isIOPath_between hneAug hDownAug j₀ hS hEq' hmL
    rw [mem_simpleInterval_iff, hj₀_zero] at hMem; exact Or.inr (Or.inr hMem)

end MultiInputSISO

/-! ### Section 2: Multiple-Input Single-Output (MISO) Networks and Vector Determinants -/

section MISOClassification
variable {V InIdx ParamIdx : Type*}

/-- Multivariate MISO infinitesimal homeostasis (`fderiv ℝ x_o I₀ = 0` and differentiable). -/
def ExhibitsMISOInfinitesimalHomeostasis
    (x_o : EuclideanSpace ℝ ParamIdx → ℝ) (I₀ : EuclideanSpace ℝ ParamIdx) : Prop :=
  DifferentiableAt ℝ x_o I₀ ∧ fderiv ℝ x_o I₀ = 0
/-- Definitional unfolding of `ExhibitsMISOInfinitesimalHomeostasis`. -/
theorem exhibitsMISOInfinitesimalHomeostasis_def
    (x_o : EuclideanSpace ℝ ParamIdx → ℝ) (I₀ : EuclideanSpace ℝ ParamIdx) :
    ExhibitsMISOInfinitesimalHomeostasis x_o I₀ =
      (DifferentiableAt ℝ x_o I₀ ∧ fderiv ℝ x_o I₀ = 0) := by rfl
/-- Characterization of `ExhibitsMISOInfinitesimalHomeostasis`. -/
@[simp, grind =] theorem exhibitsMISOInfinitesimalHomeostasis_iff
    {x_o : EuclideanSpace ℝ ParamIdx → ℝ} {I₀ : EuclideanSpace ℝ ParamIdx} :
    ExhibitsMISOInfinitesimalHomeostasis x_o I₀ ↔
      DifferentiableAt ℝ x_o I₀ ∧ fderiv ℝ x_o I₀ = 0 := by rfl
/-- Under `DifferentiableAt ℝ x_o I₀`, `ExhibitsMISOInfinitesimalHomeostasis` is `fderiv = 0`. -/
theorem exhibitsMISOInfinitesimalHomeostasis_of_differentiableAt
    {x_o : EuclideanSpace ℝ ParamIdx → ℝ} {I₀ : EuclideanSpace ℝ ParamIdx}
    (hDiff : DifferentiableAt ℝ x_o I₀) :
    ExhibitsMISOInfinitesimalHomeostasis x_o I₀ ↔ fderiv ℝ x_o I₀ = 0 := by
  rw [exhibitsMISOInfinitesimalHomeostasis_iff, and_iff_right hDiff]
/-- **MISO Gradient and Critical-Point Homeostasis Lemma**. -/
theorem miso_cramer_and_gradient [Fintype V] [DecidableEq V] [Fintype ParamIdx] {G : Digraph V}
    {ι : InIdx → V} (o : V)
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx}
    {X : EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V} (hAdm : IsAdmissibleMISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (misoSpatialJacobian F X₀ I₀))
    (hX₀ : X I₀ = X₀) (hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) (hDiff : DifferentiableAt ℝ X I₀) :
    let J := misoSpatialJacobian F X₀ I₀; let b := misoInputSensitivity F X₀ I₀
    (∀ M : ParamIdx, (fderiv ℝ (fun I ↦ X I o) I₀) (EuclideanSpace.basisFun ParamIdx ℝ M) =
      (generalizedHomeostasisMatrix J (b M) o).det / J.det) ∧
    (∀ δI : EuclideanSpace ℝ ParamIdx, (fderiv ℝ (fun I ↦ X I o) I₀) δI =
      (∑ M : ParamIdx, δI M * (generalizedHomeostasisMatrix J (b M) o).det) / J.det) ∧
    (ExhibitsMISOInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
      ∀ M : ParamIdx, (generalizedHomeostasisMatrix J (b M) o).det = 0) := by
  classical
  intro J b; have hPart := fderiv_output_eq_gradient_miso o hAdm hStab hX₀ hFX hDiff
  have hDiffOut : DifferentiableAt ℝ (fun I ↦ X I o) I₀ :=
    (PiLp.proj 2 (fun _ : V ↦ ℝ) o : EuclideanSpace ℝ V →L[ℝ] ℝ).differentiableAt.comp I₀ hDiff
  refine ⟨hPart, fun δI ↦ ?_, ?_⟩
  · have hDecomp : δI = ∑ M : ParamIdx, (δI M) • EuclideanSpace.basisFun ParamIdx ℝ M := by
      ext M₀; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
    nth_rw 1 [hDecomp]; rw [map_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun M _ ↦ by rw [map_smul, smul_eq_mul, hPart M, mul_div_assoc]
  · rw [exhibitsMISOInfinitesimalHomeostasis_of_differentiableAt hDiffOut]
    exact fderiv_output_eq_zero_iff_forall_det_generalizedHomeostasisMatrix o hAdm hStab hX₀ hFX
      hDiff
/-- **MISO Local Equilibrium Continuation and Gradient Formula**. -/
theorem exists_equilibrium_and_cramer_miso [Fintype V] [DecidableEq V] [Fintype ParamIdx]
    {G : Digraph V} {ι : InIdx → V} (o : V)
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx} (hAdm : IsAdmissibleMISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (misoSpatialJacobian F X₀ I₀)) :
    let J := misoSpatialJacobian F X₀ I₀; let b := misoInputSensitivity F X₀ I₀
    ∃ X : EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V, X I₀ = X₀ ∧
      (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) ∧
      (∃ X' : EuclideanSpace ℝ ParamIdx →L[ℝ] EuclideanSpace ℝ V, HasStrictFDerivAt X X' I₀) ∧
      (ExhibitsMISOInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
        ∀ M : ParamIdx, (generalizedHomeostasisMatrix J (b M) o).det = 0) := by
  intro J b; obtain ⟨X, hX₀, hFX, ⟨X', hStrict⟩, _⟩ :=
    exists_implicitEq_and_gradient_miso o hAdm hStab
  exact ⟨X, hX₀, hFX, ⟨X', hStrict⟩,
    (miso_cramer_and_gradient o hAdm hStab hX₀ hFX hStrict.differentiableAt).2.2⟩
/-- **Cofactor Expansion and `N = 1` / `N = n = 1` Specializations**. -/
theorem miso_det_generalizedHomeostasis_expand_and_specialize [Fintype V] [DecidableEq V]
    [Fintype InIdx] [Fintype ParamIdx] {G : Digraph V} {ι : InIdx → V} (o : V)
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx}
    (hι : Function.Injective ι) (hAdm : IsAdmissibleMISO G ι F X₀ I₀) :
    let J := misoSpatialJacobian F X₀ I₀; let b := misoInputSensitivity F X₀ I₀
    (∀ M : ParamIdx, (generalizedHomeostasisMatrix J (b M) o).det =
      ∑ m : InIdx, - (Equiv.Perm.sign (Equiv.swap (ι m) o) : ℝ) * b M (ι m) *
        (sisoHomeostasisMatrix J (ι m) o).det) ∧
    (∀ [Unique ParamIdx], (∀ M : ParamIdx, (generalizedHomeostasisMatrix J (b M) o).det = 0) ↔
      (generalizedHomeostasisMatrix J (b default) o).det = 0) ∧
    (∀ [Unique ParamIdx] [Unique InIdx], (generalizedHomeostasisMatrix J (b default) o).det =
      - (Equiv.Perm.sign (Equiv.swap (ι default) o) : ℝ) * b default (ι default) *
        (sisoHomeostasisMatrix J (ι default) o).det) := by
  intro J b; have hSens := ((isAdmissibleMISO_iff ..).mp hAdm).2.2.2
  refine ⟨fun M ↦ det_generalizedHomeostasisMatrix_eq_sum_partial J ι (b M) o hι (hSens M),
    fun [Unique ParamIdx] ↦ Unique.forall_iff, fun [Unique ParamIdx] [Unique InIdx] ↦ ?_⟩
  rw [det_generalizedHomeostasisMatrix_eq_sum_partial J ι (b default) o hι (hSens default),
    Fintype.sum_unique]
/-- When `[Nonempty InIdx]` and every input reaches `o`, `misoCoreVertexSet G ι Set.univ o`
contains all input nodes `Set.range ι`, `o`, and all regulatory nodes between them. -/
theorem misoCoreVertexSet_includes_inputs_and_output [Nonempty InIdx]
    {G : Digraph V} {ι : InIdx → V} {o : V} (hdown : ∀ m : InIdx, IsDownstream G (ι m) o) :
    {v : V | v ∈ Set.range ι ∨ ((∃ m : InIdx, IsDownstream G (ι m) v) ∧ IsUpstream G o v) ∨
      v = o} = misoCoreVertexSet G ι Set.univ o := by
  let m₀ := Classical.arbitrary InIdx
  have hne : (misoCoreVertexSet G ι Set.univ o).Nonempty :=
    ⟨ι m₀, mem_misoCoreVertexSet_input_of_isDownstream (Set.mem_univ m₀) (hdown m₀)⟩
  ext v; simp only [Set.mem_ofPred_eq, mem_misoCoreVertexSet, Set.mem_univ, true_and]
  refine ⟨?_, fun h ↦ Or.inr (Or.inl h)⟩; rintro (⟨m, rfl⟩ | h | rfl)
  · exact ⟨⟨m, isDownstream_refl G (ι m)⟩, hdown m⟩
  · exact h
  · obtain ⟨⟨m, _, hmo⟩, hoo⟩ :=
      mem_misoCoreVertexSet.mp (mem_misoCoreVertexSet_output_of_nonempty hne)
    exact ⟨⟨m, hmo⟩, hoo⟩

/-- Core vertex set `G^c_{I_M} = misoCoreVertexSet G ι (S M) o` of the `I_M`-specialized network. -/
abbrev specializedCoreVertexSet (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (o : V) (M : ParamIdx) : Set V := misoCoreVertexSet G ι (S M) o
/-- Definitional unfolding of `specializedCoreVertexSet`. -/
theorem specializedCoreVertexSet_def (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (o : V) (M : ParamIdx) :
    specializedCoreVertexSet G ι S o M = misoCoreVertexSet G ι (S M) o := by rfl
/-- The `I_M`-specialized core subnetwork `G^c_{I_M}` induced on `specializedCoreVertexSet`. -/
abbrev specializedCoreSubnetwork (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (o : V) (M : ParamIdx) : Digraph (specializedCoreVertexSet G ι S o M) :=
  G.induce (specializedCoreVertexSet G ι S o M)
/-- Definitional unfolding of `specializedCoreSubnetwork`. -/
theorem specializedCoreSubnetwork_def (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx)
    (o : V) (M : ParamIdx) :
    specializedCoreSubnetwork G ι S o M = G.induce (specializedCoreVertexSet G ι S o M) := by rfl

private lemma misoWitnessDigraph_adj_iff {u v : Fin 4} :
    misoWitnessDigraph.Adj u v ↔
      (u, v) ∈ ({(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (1, 3), (3, 2), (2, 3)} :
        Set (Fin 4 × Fin 4)) := Iff.rfl
private lemma eq_of_reflTransGen_no_strict_inEdges {G : Digraph V} {t : V}
    (hno : ∀ w, w ≠ t → ¬ G.Adj w t) {u : V} (hpath : ReflTransGen G.Adj u t) : u = t := by
  induction hpath using ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a b hab _ ih => subst ih; by_contra hne; exact hno a hne hab

/-- **Core MISO Witness Whose `I_M`-Specialized Networks Are Non-Core**: `misoWitnessDigraph` on
`Fin 4` is a core MISO network, yet both `I_M`-specialized networks (`M = 0, 1`) are non-core. -/
theorem misoWitness_isCoreMISO_and_specialized_not_core :
    let W := misoWitnessDigraph; let ιW := misoWitnessInputs; let SW := misoWitnessSupports
    IsCoreMISO W ιW 3 ∧ ∀ M : Fin 2,
      specializedCoreVertexSet W ιW SW 3 M ≠ Set.univ ∧
      ¬ IsCoreMISO W (fun m : SW M ↦ ιW m.1) 3 := by
  intro W ιW SW
  have h03 := isDownstream_of_adj (misoWitnessDigraph_adj_iff.mpr (by simp)) (u := 0) (v := 3)
  have h13 := isDownstream_of_adj (misoWitnessDigraph_adj_iff.mpr (by simp)) (u := 1) (v := 3)
  have h32 := isDownstream_of_adj (misoWitnessDigraph_adj_iff.mpr (by simp)) (u := 3) (v := 2)
  have h23 := isDownstream_of_adj (misoWitnessDigraph_adj_iff.mpr (by simp)) (u := 2) (v := 3)
  have hCore : IsCoreMISO W ιW 3 := isCoreMISO_iff.mpr fun v ↦ by
    fin_cases v; exacts [⟨⟨0, isDownstream_refl _ _⟩, h03⟩, ⟨⟨1, isDownstream_refl _ _⟩, h13⟩,
      ⟨⟨0, h03.trans h32⟩, h23⟩, ⟨⟨0, h03⟩, isUpstream_refl _ _⟩]
  have hNo0 : ∀ w : Fin 4, w ≠ 0 → ¬ W.Adj w 0 := fun w hw ↦ by
    fin_cases w <;> simp_all [W, misoWitnessDigraph_adj_iff]
  have hNo1 : ∀ w : Fin 4, w ≠ 1 → ¬ W.Adj w 1 := fun w hw ↦ by
    fin_cases w <;> simp_all [W, misoWitnessDigraph_adj_iff]
  refine ⟨hCore, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · have hN : (1 : Fin 4) ∉ specializedCoreVertexSet W ιW SW 3 0 := by
      rintro ⟨⟨m, rfl : m = 0, hm1⟩, _⟩
      exact absurd (eq_of_reflTransGen_no_strict_inEdges hNo1 hm1) (by decide)
    exact ⟨fun hEq ↦ hN (hEq ▸ Set.mem_univ 1), fun hC ↦ hN (by
      obtain ⟨⟨⟨m, hm⟩, hm1⟩, hup⟩ := (isCoreMISO_iff.mp hC) 1; exact ⟨⟨m, hm, hm1⟩, hup⟩)⟩
  · have hN : (0 : Fin 4) ∉ specializedCoreVertexSet W ιW SW 3 1 := by
      rintro ⟨⟨m, rfl : m = 1, hm0⟩, _⟩
      exact absurd (eq_of_reflTransGen_no_strict_inEdges hNo0 hm0) (by decide)
    exact ⟨fun hEq ↦ hN (hEq ▸ Set.mem_univ 0), fun hC ↦ hN (by
      obtain ⟨⟨⟨m, hm⟩, hm0⟩, hup⟩ := (isCoreMISO_iff.mp hC) 0; exact ⟨⟨m, hm, hm0⟩, hup⟩)⟩

/-- **Pleiotropic Homeostasis**. -/
def ExhibitsPleiotropicHomeostasis [Fintype V] [DecidableEq V] [Fintype ParamIdx] (G : Digraph V)
    (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) : Prop :=
  ∃ p : MvPolynomial (FormalMISOEntryVar G ι S) ℤ, Irreducible p ∧
    (∀ M : ParamIdx, p ∣ misoVectorDet G ι S o M) ∧
    MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) p = 0
/-- Definitional unfolding of `ExhibitsPleiotropicHomeostasis`. -/
theorem exhibitsPleiotropicHomeostasis_def [Fintype V] [DecidableEq V] [Fintype ParamIdx]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) :
    ExhibitsPleiotropicHomeostasis G ι S o F X₀ I₀ = ∃ p, Irreducible p ∧
      (∀ M : ParamIdx, p ∣ misoVectorDet G ι S o M) ∧
      MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) p = 0 := by rfl
/-- Characterization of `ExhibitsPleiotropicHomeostasis`. -/
@[simp, grind =] theorem exhibitsPleiotropicHomeostasis_iff [Fintype V] [DecidableEq V]
    [Fintype ParamIdx] {G : Digraph V} {ι : InIdx → V} {S : ParamIdx → Set InIdx} {o : V}
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx} :
    ExhibitsPleiotropicHomeostasis G ι S o F X₀ I₀ ↔ ∃ p, Irreducible p ∧
      (∀ M : ParamIdx, p ∣ misoVectorDet G ι S o M) ∧
      MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) p = 0 := by rfl
/-- **Coincidental Homeostasis**. -/
def ExhibitsCoincidentalHomeostasis [Fintype V] [DecidableEq V] [Fintype ParamIdx] (G : Digraph V)
    (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) : Prop :=
  ∀ M : ParamIdx, ∃ q : MvPolynomial (FormalMISOEntryVar G ι S) ℤ, Irreducible q ∧
    q ∣ misoVectorDet G ι S o M ∧ (¬ ∀ M' : ParamIdx, q ∣ misoVectorDet G ι S o M') ∧
    MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) q = 0
/-- Definitional unfolding of `ExhibitsCoincidentalHomeostasis`. -/
theorem exhibitsCoincidentalHomeostasis_def [Fintype V] [DecidableEq V] [Fintype ParamIdx]
    (G : Digraph V) (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V)
    (F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : EuclideanSpace ℝ ParamIdx) :
    ExhibitsCoincidentalHomeostasis G ι S o F X₀ I₀ = ∀ M : ParamIdx, ∃ q, Irreducible q ∧
      q ∣ misoVectorDet G ι S o M ∧ (¬ ∀ M' : ParamIdx, q ∣ misoVectorDet G ι S o M') ∧
      MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) q = 0 := by rfl
/-- Characterization of `ExhibitsCoincidentalHomeostasis`. -/
@[simp, grind =] theorem exhibitsCoincidentalHomeostasis_iff [Fintype V] [DecidableEq V]
    [Fintype ParamIdx] {G : Digraph V} {ι : InIdx → V} {S : ParamIdx → Set InIdx} {o : V}
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx} :
    ExhibitsCoincidentalHomeostasis G ι S o F X₀ I₀ ↔ ∀ M : ParamIdx, ∃ q, Irreducible q ∧
      q ∣ misoVectorDet G ι S o M ∧ (¬ ∀ M' : ParamIdx, q ∣ misoVectorDet G ι S o M') ∧
      MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) q = 0 := by rfl

private lemma aeval_multiset_prod_eq_zero_iff {σ : Type*} (val : σ → ℝ)
    (s : Multiset (MvPolynomial σ ℤ)) :
    MvPolynomial.aeval val s.prod = 0 ↔ ∃ p ∈ s, MvPolynomial.aeval val p = 0 := by
  induction s using Multiset.induction with | empty => simp | cons a s ih => simp [ih]
private lemma vectorDet_eval_zero_iff_canonical [Fintype V] [DecidableEq V] (G : Digraph V)
    (ι : InIdx → V) (S : ParamIdx → Set InIdx) (o : V)
    (hNonempty : ∀ M : ParamIdx, (misoCoreVertexSet G ι (S M) o).Nonempty)
    (val : FormalMISOEntryVar G ι S → ℝ) :
    (∀ M : ParamIdx, MvPolynomial.aeval val (misoVectorDet G ι S o M) = 0) ↔
      (∃ p, Irreducible p ∧ (∀ M, p ∣ misoVectorDet G ι S o M) ∧ MvPolynomial.aeval val p = 0) ∨
      (∀ M, ∃ q, Irreducible q ∧ q ∣ misoVectorDet G ι S o M ∧
        (¬ ∀ M', q ∣ misoVectorDet G ι S o M') ∧ MvPolynomial.aeval val q = 0) := by
  classical
  refine ⟨fun hZero ↦ ?_, ?_⟩
  · by_cases hP : ∃ p, Irreducible p ∧ (∀ M, p ∣ misoVectorDet G ι S o M) ∧
        MvPolynomial.aeval val p = 0
    · exact Or.inl hP
    · refine Or.inr fun M ↦ ?_
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod
        (misoVectorDet_ne_zero_of_nonempty G ι S o M (hNonempty M))
      have hU : MvPolynomial.aeval val (u : MvPolynomial (FormalMISOEntryVar G ι S) ℤ) ≠ 0 :=
        (RingHom.isUnit_map (MvPolynomial.aeval val).toRingHom u.isUnit).ne_zero
      have h1 : MvPolynomial.aeval val
          ((UniqueFactorizationMonoid.factors (misoVectorDet G ι S o M)).prod *
            (u : MvPolynomial (FormalMISOEntryVar G ι S) ℤ)) = 0 := by rw [hu, hZero M]
      rw [map_mul, mul_eq_zero] at h1
      obtain ⟨q, hqM, hqV⟩ := (aeval_multiset_prod_eq_zero_iff val _).mp (h1.resolve_right hU)
      exact ⟨q, UniqueFactorizationMonoid.irreducible_of_factor q hqM,
        UniqueFactorizationMonoid.dvd_of_mem_factors hqM,
        fun hAll ↦ hP ⟨q, UniqueFactorizationMonoid.irreducible_of_factor q hqM, hAll, hqV⟩, hqV⟩
  · rintro (⟨p, _, hp, hp0⟩ | hCoinc) M
    · obtain ⟨r, hr⟩ := hp M; rw [hr, map_mul, hp0, zero_mul]
    · obtain ⟨q, _, ⟨r, hr⟩, _, hq0⟩ := hCoinc M; rw [hr, map_mul, hq0, zero_mul]

/-- **Vector Determinant Zero-Set and Pleiotropic/Coincidental Dichotomy**. -/
theorem thm_zero_set_and_pleiotropic_dichotomy [Fintype V] [DecidableEq V] [Fintype ParamIdx]
    [Nonempty ParamIdx] {G : Digraph V} {ι : InIdx → V} (S : ParamIdx → Set InIdx) (o : V)
    {F : EuclideanSpace ℝ V × EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : EuclideanSpace ℝ ParamIdx}
    {X : EuclideanSpace ℝ ParamIdx → EuclideanSpace ℝ V} (hAdm : IsAdmissibleMISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (misoSpatialJacobian F X₀ I₀))
    (hSupp : ∀ M : ParamIdx, ∀ j : V, j ∉ ι '' S M → misoInputSensitivity F X₀ I₀ M j = 0)
    (hNonempty : ∀ M : ParamIdx, (specializedCoreVertexSet G ι S o M).Nonempty)
    (hX₀ : X I₀ = X₀) (hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) (hDiff : DifferentiableAt ℝ X I₀)
    [∀ M : ParamIdx, Fintype {v : V | v ∉ specializedCoreVertexSet G ι S o M}] :
    let WVar := FormalMISOEntryVar G ι S
    (∀ M : ParamIdx, ((misoSpatialJacobian F X₀ I₀).submatrix
      (Subtype.val : {v : V | v ∉ specializedCoreVertexSet G ι S o M} → V) Subtype.val).det ≠ 0) ∧
    (∃ (pleiotropicFactors : Multiset (MvPolynomial WVar ℤ))
       (coincidentalFactors : ParamIdx → Multiset (MvPolynomial WVar ℤ)),
      (∀ p ∈ pleiotropicFactors, Irreducible p) ∧
      (∀ M : ParamIdx, ∀ q ∈ coincidentalFactors M, Irreducible q) ∧
      (∀ M : ParamIdx, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        misoVectorDet G ι S o M = ε * pleiotropicFactors.prod * (coincidentalFactors M).prod)) ∧
    (ExhibitsMISOInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
      ExhibitsPleiotropicHomeostasis G ι S o F X₀ I₀ ∨
        ExhibitsCoincidentalHomeostasis G ι S o F X₀ I₀) := by
  classical
  intro WVar; have hComp := ((isAdmissibleMISO_iff ..).mp hAdm).2.2.1
  have hJdet : (misoSpatialJacobian F X₀ I₀).det ≠ 0 := det_ne_zero_of_isLinearlyStableMatrix hStab
  have hWNe : ∀ M : ParamIdx, ((misoSpatialJacobian F X₀ I₀).submatrix
      (Subtype.val : {v : V | v ∉ specializedCoreVertexSet G ι S o M} → V) Subtype.val).det ≠ 0 :=
    fun M ↦ by
      obtain ⟨_, hJ_eq, _⟩ := core_reduction_det_miso G ι (S M) o
        (misoSpatialJacobian F X₀ I₀) (misoInputSensitivity F X₀ I₀ M) hComp (hSupp M) (hNonempty M)
      convert left_ne_zero_of_mul (hJ_eq ▸ hJdet)
  obtain ⟨pleio, coinc, hP_irr, hC_irr, _, _, _, hfac⟩ :=
    exists_pleiotropic_coincidental_factors_misoVectorDet G ι S o hNonempty
  have hDiffOut : DifferentiableAt ℝ (fun I ↦ X I o) I₀ :=
    (PiLp.proj 2 (fun _ : V ↦ ℝ) o : EuclideanSpace ℝ V →L[ℝ] ℝ).differentiableAt.comp I₀ hDiff
  refine ⟨hWNe, ⟨pleio, coinc, hP_irr, hC_irr, hfac⟩, ?_⟩
  rw [exhibitsMISOInfinitesimalHomeostasis_of_differentiableAt hDiffOut,
    fderiv_output_eq_zero_iff_forall_det_generalizedHomeostasisMatrix o hAdm hStab hX₀ hFX hDiff,
    exhibitsPleiotropicHomeostasis_iff, exhibitsCoincidentalHomeostasis_iff,
    ← vectorDet_eval_zero_iff_canonical G ι S o hNonempty]
  refine forall_congr' fun M ↦ ?_
  let Vc := misoCoreVertexSet G ι (S M) o; let J := misoSpatialJacobian F X₀ I₀
  let b := misoInputSensitivity F X₀ I₀ M
  let JVc : Matrix Vc Vc ℝ := J.submatrix Subtype.val Subtype.val
  let oc : Vc := ⟨o, mem_misoCoreVertexSet_output_of_nonempty (hNonempty M)⟩
  have hcore := det_generalizedHomeostasisMatrix_eq_zero_iff_core G ι (S M) o J b hComp hStab
    (hSupp M) (hNonempty M)
  dsimp only at hcore; rw [hcore]
  have hEvalMat : (MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀)).toRingHom.mapMatrix
      (generalizedHomeostasisMatrix
        ((formalMISOJacobian G ι S).submatrix (Subtype.val : Vc → V) Subtype.val)
        (formalMISOInputSensitivity G ι S M ∘ Subtype.val) oc) =
      generalizedHomeostasisMatrix JVc (b ∘ Subtype.val) oc := Matrix.ext fun r c ↦ by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hco : c = oc
    · subst hco
      rw [generalizedHomeostasisMatrix_apply_same, generalizedHomeostasisMatrix_apply_same]
      by_cases hr : r.1 ∈ ι '' S M
      · simp [formalMISOInputSensitivity_apply_pos G ι S M hr, b]
      · rw [Function.comp_apply, formalMISOInputSensitivity_apply_neg G ι S M hr, neg_zero,
          map_zero]
        dsimp only [b]; rw [Function.comp_apply, hSupp M r.1 hr, neg_zero]
    · rw [generalizedHomeostasisMatrix_apply_ne _ _ hco,
        generalizedHomeostasisMatrix_apply_ne _ _ hco]
      by_cases hadj : r.1 = c.1 ∨ G.Adj c.1 r.1
      · simp [formalMISOJacobian_apply_pos G ι S hadj, JVc, J]
      · push Not at hadj
        rw [Matrix.submatrix_apply, formalMISOJacobian_apply_neg G ι S (not_or.mpr hadj), map_zero]
        dsimp only [JVc, J]; rw [Matrix.submatrix_apply, hComp r.1 c.1 hadj.1.symm hadj.2]
  have hEvalDet : MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀) (misoVectorDet G ι S o M) =
      (generalizedHomeostasisMatrix JVc (b ∘ Subtype.val) oc).det := by
    rw [misoVectorDet_def, dite_eq_left (hNonempty M)]
    change (MvPolynomial.aeval (misoEvalVal G ι S F X₀ I₀)).toRingHom _ = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det (by simpa only [AlgHom.toRingHom_eq_coe] using hEvalMat)
  rw [hEvalDet]

private lemma associated_of_irreducible_dvd_mul_three {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {q a b c : R} (hq : Irreducible q) (ha : Irreducible a)
    (hb : Irreducible b) (hc : Irreducible c) (hdvd : q ∣ a * b * c) :
    Associated q a ∨ Associated q b ∨ Associated q c := by
  have hp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  rcases hp.dvd_or_dvd hdvd with hab | hc'
  · rcases hp.dvd_or_dvd hab with ha' | hb'
    exacts [Or.inl (hq.associated_of_dvd ha ha'), Or.inr (Or.inl (hq.associated_of_dvd hb hb'))]
  · exact Or.inr (Or.inr (hq.associated_of_dvd hc hc'))
private lemma aeval_eq_zero_of_associated {σ : Type*} (val : σ → ℝ) {q a : MvPolynomial σ ℤ}
    (h : Associated q a) (hq0 : MvPolynomial.aeval val q = 0) : MvPolynomial.aeval val a = 0 := by
  obtain ⟨u, rfl⟩ := h; rw [map_mul, hq0, zero_mul]
private lemma not_X_dvd_mul_three {σ : Type*} {x a b c : σ} (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) :
    ¬ (MvPolynomial.X x ∣
      (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c : MvPolynomial σ ℤ)) := by
  classical
  rintro ⟨r, hr⟩; have hev := congrArg (MvPolynomial.eval fun e ↦ if e = x then (0 : ℤ) else 1) hr
  simp [ha, hb, hc] at hev

/-- **Strict Pleiotropic vs. Coincidental Homeostasis Witnesses on 2-Parameter MISO Systems**. -/
theorem misoPleiotropic_and_coincidental_witnesses_strict :
    let W := misoWitnessDigraph; let ιW := misoWitnessInputs; let SW := misoWitnessSupports
    let FP := misoPleiotropicWitnessField; let FC := misoCoincidentalWitnessField
    IsCoreMISO W ιW 3 ∧
      (IsAdmissibleMISO W ιW FP 0 0 ∧ IsLinearlyStableMatrix (misoSpatialJacobian FP 0 0) ∧
        ExhibitsPleiotropicHomeostasis W ιW SW 3 FP 0 0 ∧
        ¬ ExhibitsCoincidentalHomeostasis W ιW SW 3 FP 0 0) ∧
      (IsAdmissibleMISO W ιW FC 0 0 ∧ IsLinearlyStableMatrix (misoSpatialJacobian FC 0 0) ∧
        ExhibitsCoincidentalHomeostasis W ιW SW 3 FC 0 0 ∧
        ¬ ExhibitsPleiotropicHomeostasis W ιW SW 3 FC 0 0) := by
  intro W ιW SW FP FC
  obtain ⟨hAdmP, hStabP, hJ22P, _⟩ := misoPleiotropicWitness_admissible_stable_and_homeostatic
  obtain ⟨hAdmC, hStabC, hJ22C, hJ30C, hJ31C, _⟩ :=
    misoCoincidentalWitness_admissible_stable_and_homeostatic
  obtain ⟨hIrr22, hIrr0I0, hIrr30, _, hIrr31, hDet0, hDet1, hNot0I0, _⟩ :=
    misoWitness_pleiotropic_and_coincidental_factors
  let WVar := FormalMISOEntryVar W ιW SW
  let X22 : MvPolynomial WVar ℤ := MvPolynomial.X (Sum.inl ⟨(2, 2), Or.inl rfl⟩)
  let X0I0 : MvPolynomial WVar ℤ := MvPolynomial.X (Sum.inr ⟨(0, 0), ⟨0, rfl, rfl⟩⟩)
  let X30 : MvPolynomial WVar ℤ :=
    MvPolynomial.X (Sum.inl ⟨(3, 0), Or.inr (misoWitnessDigraph_adj_iff.mpr (by simp))⟩)
  let X31 : MvPolynomial WVar ℤ :=
    MvPolynomial.X (Sum.inl ⟨(3, 1), Or.inr (misoWitnessDigraph_adj_iff.mpr (by simp))⟩)
  have hDvd22 : ∀ M : Fin 2, X22 ∣ misoVectorDet W ιW SW 3 M := Fin.forall_fin_two.mpr
    ⟨by rw [hDet0]; exact dvd_mul_left X22 _, by rw [hDet1]; exact dvd_mul_left X22 _⟩
  have hNot30 : ¬ (X30 ∣ misoVectorDet W ιW SW 3 1) := by
    rw [hDet1]; exact not_X_dvd_mul_three (by decide) (by decide) (by decide)
  have hNot31 : ¬ (X31 ∣ misoVectorDet W ιW SW 3 0) := by
    rw [hDet0]; exact not_X_dvd_mul_three (by decide) (by decide) (by decide)
  refine ⟨misoWitness_isCoreMISO_and_specialized_not_core.1,
    ⟨hAdmP, hStabP, exhibitsPleiotropicHomeostasis_iff.mpr ⟨X22, hIrr22, hDvd22,
      by rw [MvPolynomial.aeval_X, misoEvalVal_inl]; exact hJ22P⟩, fun hC ↦ ?_⟩,
    ⟨hAdmC, hStabC, exhibitsCoincidentalHomeostasis_iff.mpr <| Fin.forall_fin_two.mpr
      ⟨⟨X30, hIrr30, by rw [hDet0]; exact dvd_mul_of_dvd_left (dvd_mul_left X30 _) _,
          fun h ↦ hNot30 (h 1), by rw [MvPolynomial.aeval_X, misoEvalVal_inl]; exact hJ30C⟩,
       ⟨X31, hIrr31, by rw [hDet1]; exact dvd_mul_of_dvd_left (dvd_mul_left X31 _) _,
          fun h ↦ hNot31 (h 0), by rw [MvPolynomial.aeval_X, misoEvalVal_inl]; exact hJ31C⟩⟩,
      fun ⟨p, hpIrr, hpAll, hp0⟩ ↦ ?_⟩⟩
  · obtain ⟨q, hqIrr, hqDvd0, hqNotAll, hq0⟩ := (exhibitsCoincidentalHomeostasis_iff.mp hC) 0
    rw [hDet0] at hqDvd0
    have hVal0I0 : MvPolynomial.aeval (misoEvalVal W ιW SW FP 0 0) X0I0 = 1 := by
      rw [MvPolynomial.aeval_X, misoEvalVal_inr, misoInputSensitivity_apply]
      let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
      have hlin : (fun I : EuclideanSpace ℝ (Fin 2) ↦ FP (0, I) 0) = P0 := by
        ext I; change I 0 - (0 : EuclideanSpace ℝ (Fin 4)) 0 = P0 I; simp [P0]
      rw [hlin, ContinuousLinearMap.fderiv]; simp [P0, EuclideanSpace.basisFun_apply]
    have hVal30 : MvPolynomial.aeval (misoEvalVal W ιW SW FP 0 0) X30 = 1 := by
      rw [MvPolynomial.aeval_X, misoEvalVal_inl, misoSpatialJacobian_apply]
      let P (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) i
      let lin3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := P 0 + P 1 - P 2 - P 3
      have hlin : (fun x : EuclideanSpace ℝ (Fin 4) ↦ FP (x, 0) 3) = lin3 := by
        ext x; change x 0 + x 1 - x 2 - x 3 = lin3 x; simp [lin3, P]
      rw [hlin, ContinuousLinearMap.fderiv]; simp [lin3, P, EuclideanSpace.basisFun_apply]
    rcases associated_of_irreducible_dvd_mul_three hqIrr hIrr0I0 hIrr30 hIrr22 hqDvd0 with
      hA | hA | hA
    · exact one_ne_zero (hVal0I0 ▸ aeval_eq_zero_of_associated _ hA hq0)
    · exact one_ne_zero (hVal30 ▸ aeval_eq_zero_of_associated _ hA hq0)
    · exact hqNotAll fun M ↦ dvd_trans hA.dvd (hDvd22 M)
  · have hp0_dvd := hpAll 0; rw [hDet0] at hp0_dvd
    rcases associated_of_irreducible_dvd_mul_three hpIrr hIrr0I0 hIrr30 hIrr22 hp0_dvd with
      hA | hA | hA
    · exact hNot0I0 (dvd_trans hA.symm.dvd (hpAll 1))
    · exact hNot30 (dvd_trans hA.symm.dvd (hpAll 1))
    · have hVal22 : MvPolynomial.aeval (misoEvalVal W ιW SW FC 0 0) X22 ≠ 0 := by
        rw [MvPolynomial.aeval_X, misoEvalVal_inl]; exact hJ22C
      exact hVal22 (aeval_eq_zero_of_associated _ hA hp0)

end MISOClassification

end Papers.arxiv_2603_08882
