module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hridoyananda Saikia, "Choquet-Type
   Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture",
   arXiv:2608.17868, https://arxiv.org/abs/2608.17868. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2608_17868.DilationOrder
public import Papers.arxiv_2608_17868.IntegralSubdivision
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.VonNeumannAlgebra.Basic

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Probability.Martingale.PartitionDisintegration
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

/-!
# Finite and Borel Barycentric Lifting into the GNS von Neumann Algebra

This module formalizes the finite convex subdivision barycentric lifting lemma and the Borel
measure barycentric lifting lemma into the GNS von Neumann algebra
`(gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra` from Section 4 of Hridoyananda Saikia,
"Choquet-Type Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture"
(`arXiv:2608.17868`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_17868.sum_weights_eq_one_of_sum_smul_eq`: normalization of positive weights
  in a finite convex state subdivision.
- `Papers.arxiv_2608_17868.exists_finset_normal_state_barycentric_lifting`: lifting of a finite
  convex combination of states to normal vector states on
  `(gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra`.
- `Papers.arxiv_2608_17868.exists_stateSpace_lifting_of_barycenter`: lifting of a Borel
  probability measure on `TauCeti.stateSpace A` with barycenter `φ.1` to a `μ.completion`-measurable
  family of states on `(gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra`.

## Source correspondence

- `main.tex`:
  - Lemma 4.2:
    `exists_finset_normal_state_barycentric_lifting`.
  - Lemma 4.3: `exists_stateSpace_lifting_of_barycenter`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory MeasurableSpace Set TopologicalSpace
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2608_17868

section FiniteBarycentricLifting

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T₁ T₂ : E →L[ℂ] E) (x : E) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

private lemma continuous_stateSpace_eval
    {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) :
    Continuous (fun α : TauCeti.stateSpace A ↦ α.1 a) :=
  (WeakDual.eval_continuous a).comp continuous_subtype_val

private lemma integrable_stateSpace_eval
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [MeasurableSpace (TauCeti.stateSpace A)] [BorelSpace (TauCeti.stateSpace A)]
    (μ : Measure (TauCeti.stateSpace A)) [IsFiniteMeasure μ] (a : A) :
    Integrable (fun α : TauCeti.stateSpace A ↦ α.1 a) μ :=
  Integrable.of_bound (continuous_stateSpace_eval a).aestronglyMeasurable ‖a‖
    (Eventually.of_forall fun α ↦ TauCeti.norm_apply_le_of_mem_stateSpace α.2 a)

private lemma weakDual_sum_smul_apply
    {A ι : Type*} [CStarAlgebra A] (s : Finset ι) (w : ι → ℝ) (ψ : ι → WeakDual ℂ A) (a : A) :
    (∑ j ∈ s, w j • ψ j) a = ∑ j ∈ s, (w j : ℂ) * ψ j a := by
  classical
  induction s using Finset.induction with
  | empty => simp; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (w i • ψ i) a + (∑ j ∈ s, w j • ψ j) a = _
    rw [ih]
    rfl

/-- If `∑ i ∈ s, w i • (φs i).1 = φ.1` for states `φ` and `φs i`, then `∑ i ∈ s, w i = 1`. -/
theorem sum_weights_eq_one_of_sum_smul_eq
    {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : TauCeti.stateSpace A) (s : Finset ι) (w : ι → ℝ) (φs : ι → TauCeti.stateSpace A)
    (hsub : ∑ i ∈ s, w i • (φs i).1 = φ.1) :
    ∑ i ∈ s, w i = 1 := by
  have h1 := DFunLike.congr_fun hsub (1 : A)
  rw [weakDual_sum_smul_apply, TauCeti.map_one_of_mem_stateSpace φ.2] at h1
  have hterm : ∑ i ∈ s, (w i : ℂ) * (φs i).1 (1 : A) = ∑ i ∈ s, (w i : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.map_one_of_mem_stateSpace (φs i).2, mul_one]
  rw [hterm] at h1
  have hre := congrArg Complex.re h1
  simpa using hre

private noncomputable def scaledPositiveLinearMap
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (r : ℝ) (hr : 0 ≤ r) (ψ : WeakDual ℂ A) (hψ : ψ ∈ TauCeti.stateSpace A) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun a ↦ (r : ℂ) * ψ a
      map_add' := fun a b ↦ by simp [mul_add]
      map_smul' := fun c a ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
    fun a ha ↦ mul_nonneg (by exact_mod_cast hr) (TauCeti.map_nonneg_of_mem_stateSpace hψ ha)

private lemma complex_single_le_sum_of_nonneg
    {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, 0 ≤ f i) {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j := by
  rw [← sub_nonneg, Complex.nonneg_iff]
  have hre : 0 ≤ (∑ j ∈ s, f j - f i).re := by
    rw [Complex.sub_re, Complex.re_sum, sub_nonneg]
    exact Finset.single_le_sum (fun j hj ↦ (Complex.nonneg_iff.mp (hf j hj)).1) hi
  have him : (∑ j ∈ s, f j - f i).im = 0 := by
    rw [Complex.sub_im, Complex.im_sum,
      Finset.sum_eq_zero fun j hj ↦ (Complex.nonneg_iff.mp (hf j hj)).2.symm,
      (Complex.nonneg_iff.mp (hf i hi)).2.symm, sub_zero]
  exact ⟨hre, him.symm⟩

private lemma scaledPositiveLinearMap_le_of_sum_eq
    {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : TauCeti.stateSpace A) (s : Finset ι) (w : ι → ℝ) (φs : ι → TauCeti.stateSpace A)
    (hw_pos : ∀ i ∈ s, 0 < w i) (hsub : ∑ i ∈ s, w i • (φs i).1 = φ.1)
    {i : ι} (hi : i ∈ s) :
    scaledPositiveLinearMap (w i) (hw_pos i hi).le (φs i).1 (φs i).2 ≤
      TauCeti.stateToPositiveLinearMap φ.1 φ.2 := by
  intro a ha
  change (w i : ℂ) * (φs i).1 a ≤ φ.1 a
  have hsum_a : ∑ j ∈ s, (w j : ℂ) * (φs j).1 a = φ.1 a := by
    rw [← weakDual_sum_smul_apply s w (fun j ↦ (φs j).1) a, hsub]
  rw [← hsum_a]
  exact complex_single_le_sum_of_nonneg s (fun j ↦ (w j : ℂ) * (φs j).1 a)
    (fun j hj ↦ mul_nonneg (by exact_mod_cast (hw_pos j hj).le)
      (TauCeti.map_nonneg_of_mem_stateSpace (φs j).2 ha)) hi

private lemma cfc_sqrt_mul_self_of_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    cfc Real.sqrt T * cfc Real.sqrt T = T := by
  rw [← cfc_mul Real.sqrt Real.sqrt T Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn]
  have hcongr : cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) T = cfc (fun t : ℝ ↦ t) T :=
    cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hT ht)
  rw [hcongr, cfc_id' ℝ T]

private lemma sum_op_eq_one_of_cyclic
    {A H ι : Type*} [CStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (φ : TauCeti.stateSpace A) (hrep : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = φ.1 a)
    (s : Finset ι) (w : ι → ℝ) (φs : ι → TauCeti.stateSpace A)
    (hsub : ∑ i ∈ s, w i • (φs i).1 = φ.1)
    (T_op : s → H →L[ℂ] H)
    (hT_comm : ∀ i : s, T_op i ∈ π.toNonUnitalStarAlgHom.commutant)
    (hT_eval : ∀ (i : s) (a : A), ⟪ξ, T_op i (π a ξ)⟫_ℂ = (w i.1 : ℂ) * (φs i.1).1 a) :
    ∑ i : s, T_op i = 1 := by
  let R : H →L[ℂ] H := ∑ i : s, T_op i
  have hR_comm : R ∈ π.toNonUnitalStarAlgHom.commutant := sum_mem fun i _ ↦ hT_comm i
  have horb : ∀ a b : A, ⟪π a ξ, R (π b ξ)⟫_ℂ = ⟪π a ξ, (1 : H →L[ℂ] H) (π b ξ)⟫_ℂ := by
    intro a b
    have hcomm_a : R * π (star a) = π (star a) * R :=
      NonUnitalStarAlgHom.mem_commutant_iff.mp hR_comm (star a)
    have hlhs : ⟪π a ξ, R (π b ξ)⟫_ℂ = ⟪ξ, R (π (star a * b) ξ)⟫_ℂ := by
      have hadj : ⟪π a ξ, R (π b ξ)⟫_ℂ = ⟪ξ, (π a).adjoint (R (π b ξ))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right (π a) ξ (R (π b ξ))).symm
      rw [hadj, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      have hmul1 : π (star a) (R (π b ξ)) = (π (star a) * R) (π b ξ) := rfl
      rw [hmul1, ← hcomm_a]
      change ⟪ξ, R (π (star a) (π b ξ))⟫_ℂ = ⟪ξ, R (π (star a * b) ξ)⟫_ℂ
      rw [map_mul, clm_mul_apply]
    have hsum_inner : ⟪ξ, R (π (star a * b) ξ)⟫_ℂ = φ.1 (star a * b) := by
      dsimp [R]
      rw [sum_apply, inner_sum]
      have hterm : ∑ i : s, ⟪ξ, T_op i (π (star a * b) ξ)⟫_ℂ =
          ∑ i : s, (w i.1 : ℂ) * (φs i.1).1 (star a * b) :=
        Finset.sum_congr rfl fun i _ ↦ hT_eval i (star a * b)
      have hsum_coe : (∑ i ∈ s.attach, ⟪ξ, T_op i (π (star a * b) ξ)⟫_ℂ) =
          ∑ i : s, ⟪ξ, T_op i (π (star a * b) ξ)⟫_ℂ := by rfl
      rw [hsum_coe, hterm, Finset.sum_coe_sort s (fun j ↦ (w j : ℂ) * (φs j).1 (star a * b)),
        ← weakDual_sum_smul_apply s w (fun j ↦ (φs j).1) (star a * b), hsub]
    have hrhs : ⟪π a ξ, (1 : H →L[ℂ] H) (π b ξ)⟫_ℂ = φ.1 (star a * b) := by
      rw [one_apply_eq_self]
      have hadj : ⟪π a ξ, π b ξ⟫_ℂ = ⟪ξ, (π a).adjoint (π b ξ)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right (π a) ξ (π b ξ)).symm
      rw [hadj, ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← clm_mul_apply, ← map_mul,
        hrep (star a * b)]
    exact hlhs.trans (hsum_inner.trans hrhs.symm)
  have hall : ∀ u v : H, ⟪u, R v⟫_ℂ = ⟪u, (1 : H →L[ℂ] H) v⟫_ℂ := fun u v ↦
    hcyc.induction_on v
      (isClosed_eq (continuous_inner.comp (continuous_const.prodMk R.continuous))
        (continuous_inner.comp (continuous_const.prodMk continuous_id)))
      fun b ↦ hcyc.induction_on u
        (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
          (continuous_inner.comp (continuous_id.prodMk continuous_const)))
        fun a ↦ horb a b
  ext v
  exact ext_inner_left ℂ fun u ↦ hall u v

private lemma finset_barycentric_lifting_aux
    {A H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (φ : TauCeti.stateSpace A) (hrep : ∀ a : A, ⟪ξ, π a ξ⟫_ℂ = φ.1 a)
    (s : Finset ι) (w : ι → ℝ) (φs : ι → TauCeti.stateSpace A)
    (hw_pos : ∀ i ∈ s, 0 < w i) (hsub : ∑ i ∈ s, w i • (φs i).1 = φ.1)
    (T_op : s → H →L[ℂ] H)
    (hT_comm : ∀ i : s, T_op i ∈ π.toNonUnitalStarAlgHom.commutant)
    (hT_nonneg : ∀ i : s, 0 ≤ T_op i)
    (hT_eval : ∀ (i : s) (a : A), ⟪ξ, T_op i (π a ξ)⟫_ℂ = (w i.1 : ℂ) * (φs i.1).1 a) :
    let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra
    ∃ γ : ι → WeakDual ℂ M.toStarSubalgebra,
      (∀ i ∈ s,
        γ i ∈ TauCeti.stateSpace M.toStarSubalgebra ∧
        (∃ η : H, ‖η‖ = 1 ∧
          ∀ T : M.toStarSubalgebra, γ i T = ⟪η, (T : H →L[ℂ] H) η⟫_ℂ) ∧
        (∀ a : A, γ i ⟨π a, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ =
          (φs i).1 a)) ∧
      ∀ T : M.toStarSubalgebra,
        ∑ i ∈ s, (w i : ℂ) * γ i T = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ := by
  classical
  let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra
  have hT_sum : ∑ i : s, T_op i = 1 :=
    sum_op_eq_one_of_cyclic π ξ hcyc φ hrep s w φs hsub T_op hT_comm hT_eval
  let S_op : s → H →L[ℂ] H := fun i ↦ cfc Real.sqrt (T_op i)
  have hS_comm : ∀ i : s, S_op i ∈ π.toNonUnitalStarAlgHom.commutant := fun i ↦
    VonNeumannAlgebra.cfc_mem Real.sqrt (hT_comm i)
  have hS_sa : ∀ i : s, IsSelfAdjoint (S_op i) := fun _ ↦ IsSelfAdjoint.cfc
  have hS_sq : ∀ i : s, S_op i * S_op i = T_op i := fun i ↦
    cfc_sqrt_mul_self_of_nonneg (hT_nonneg i)
  let η : s → H := fun i ↦ ((Real.sqrt (w i.1))⁻¹ : ℂ) • S_op i ξ
  have hη_inner : ∀ (i : s) (X : M.toStarSubalgebra),
      ⟪η i, (X : H →L[ℂ] H) (η i)⟫_ℂ = ((w i.1)⁻¹ : ℂ) * ⟪ξ, T_op i ((X : H →L[ℂ] H) ξ)⟫_ℂ := by
    intro i X
    let c : ℂ := ((Real.sqrt (w i.1))⁻¹ : ℂ)
    have hc_star : star c * c = ((w i.1)⁻¹ : ℂ) := by
      dsimp [c]
      simp only [map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw_pos i.1 i.2).le]
    have hX_mem : (X : H →L[ℂ] H) ∈ M.commutant.commutant := by
      rw [M.commutant_commutant]
      exact X.2
    have hcomm_SX : S_op i * (X : H →L[ℂ] H) = (X : H →L[ℂ] H) * S_op i :=
      VonNeumannAlgebra.mem_commutant_iff.mp hX_mem (S_op i) (hS_comm i)
    have hcomm_TX : T_op i * (X : H →L[ℂ] H) = (X : H →L[ℂ] H) * T_op i :=
      VonNeumannAlgebra.mem_commutant_iff.mp hX_mem (T_op i) (hT_comm i)
    calc ⟪c • S_op i ξ, (X : H →L[ℂ] H) (c • S_op i ξ)⟫_ℂ
      _ = ⟪c • S_op i ξ, c • (X : H →L[ℂ] H) (S_op i ξ)⟫_ℂ := by rw [map_smul]
      _ = (star c * c) * ⟪S_op i ξ, (X : H →L[ℂ] H) (S_op i ξ)⟫_ℂ := by
          rw [inner_smul_left, inner_smul_right, Complex.star_def]
          ring
      _ = ((w i.1)⁻¹ : ℂ) * ⟪ξ, (S_op i).adjoint ((X : H →L[ℂ] H) (S_op i ξ))⟫_ℂ := by
          rw [hc_star, ContinuousLinearMap.adjoint_inner_right]
      _ = ((w i.1)⁻¹ : ℂ) * ⟪ξ, (S_op i * (X : H →L[ℂ] H) * S_op i) ξ⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, (hS_sa i).star_eq]
          simp only [clm_mul_apply]
      _ = ((w i.1)⁻¹ : ℂ) * ⟪ξ, ((X : H →L[ℂ] H) * (S_op i * S_op i)) ξ⟫_ℂ := by
          rw [hcomm_SX, mul_assoc]
      _ = ((w i.1)⁻¹ : ℂ) * ⟪ξ, (T_op i * (X : H →L[ℂ] H)) ξ⟫_ℂ := by
          rw [hS_sq i, ← hcomm_TX]
      _ = ((w i.1)⁻¹ : ℂ) * ⟪ξ, T_op i ((X : H →L[ℂ] H) ξ)⟫_ℂ := rfl
  let γ : ι → WeakDual ℂ M.toStarSubalgebra := fun i ↦
    if hi : i ∈ s then
      StrongDual.toWeakDual
        ((innerSL ℂ (η ⟨i, hi⟩)).comp
          ((ContinuousLinearMap.apply ℂ H (η ⟨i, hi⟩)).comp
            M.toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL))
    else 0
  have hγ_apply : ∀ (i : ι) (hi : i ∈ s) (T : M.toStarSubalgebra),
      γ i T = ⟪η ⟨i, hi⟩, (T : H →L[ℂ] H) (η ⟨i, hi⟩)⟫_ℂ := fun i hi T ↦ by
    dsimp [γ]
    rw [dite_eq_left hi]
    rfl
  refine ⟨γ, fun i hi ↦ ?_, fun T ↦ ?_⟩
  · have hwi_ne : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos i hi).ne'
    have hnorm_η : ‖η ⟨i, hi⟩‖ = 1 := by
      have h1 : ⟪η ⟨i, hi⟩, η ⟨i, hi⟩⟫_ℂ = 1 := by
        have hX1 := hη_inner ⟨i, hi⟩ 1
        simp only [OneMemClass.coe_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
          at hX1
        have hT1 : ⟪ξ, T_op ⟨i, hi⟩ ξ⟫_ℂ = (w i : ℂ) := by
          have h := hT_eval ⟨i, hi⟩ 1
          simpa [map_one, TauCeti.map_one_of_mem_stateSpace (φs i).2] using h
        rw [hT1, inv_mul_cancel₀ hwi_ne] at hX1
        exact hX1
      have hre : ‖η ⟨i, hi⟩‖ ^ 2 = 1 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), h1, RCLike.one_re]
      nlinarith [norm_nonneg (η ⟨i, hi⟩)]
    have hγ_state : γ i ∈ TauCeti.stateSpace M.toStarSubalgebra := by
      rw [TauCeti.mem_stateSpace_iff_map_one]
      refine ⟨fun T hT ↦ ?_, ?_⟩
      · rw [hγ_apply i hi]
        exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right (η ⟨i, hi⟩)
      · rw [hγ_apply i hi]
        simp [inner_self_eq_norm_sq_to_K, hnorm_η]
    refine ⟨hγ_state, ⟨η ⟨i, hi⟩, hnorm_η, hγ_apply i hi⟩, fun a ↦ ?_⟩
    rw [hγ_apply i hi, hη_inner ⟨i, hi⟩]
    change ((w i)⁻¹ : ℂ) * ⟪ξ, T_op ⟨i, hi⟩ (π a ξ)⟫_ℂ = (φs i).1 a
    rw [hT_eval ⟨i, hi⟩ a, ← mul_assoc, inv_mul_cancel₀ hwi_ne, one_mul]
  · rw [← Finset.sum_coe_sort s (fun i ↦ (w i : ℂ) * γ i T)]
    have hterm : ∑ i : s, (w i.1 : ℂ) * γ i.1 T =
        ∑ i : s, ⟪ξ, T_op i ((T : H →L[ℂ] H) ξ)⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwi_ne : (w i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos i.1 i.2).ne'
      rw [hγ_apply i.1 i.2, hη_inner i, ← mul_assoc, mul_inv_cancel₀ hwi_ne, one_mul]
    rw [hterm, ← inner_sum, ← sum_apply, hT_sum, one_apply_eq_self]

/-- **Finite barycentric lifting into the GNS von Neumann algebra**: if
`φ.1 = ∑ i ∈ s, w i • (φs i).1` is a finite convex combination of states with positive weights,
then each `φs i` extends to a vector state `γ i` on `(gnsRep φ.1 φ.2).vonNeumannAlgebra`
satisfying `∑ i ∈ s, (w i : ℂ) * γ i T = ⟪gnsVec φ.1 φ.2, T (gnsVec φ.1 φ.2)⟫_ℂ` for all `T`. -/
theorem exists_finset_normal_state_barycentric_lifting
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : TauCeti.stateSpace A) {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (φs : ι → TauCeti.stateSpace A)
    (hw_pos : ∀ i ∈ s, 0 < w i) (hsub : ∑ i ∈ s, w i • (φs i).1 = φ.1) :
    let M := (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra
    ∃ γ : ι → WeakDual ℂ M.toStarSubalgebra,
      (∀ i ∈ s,
        γ i ∈ TauCeti.stateSpace M.toStarSubalgebra ∧
        (∃ η : gnsSpace φ.1 φ.2, ‖η‖ = 1 ∧
          ∀ T : M.toStarSubalgebra,
            γ i T = ⟪η, (T : gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2) η⟫_ℂ) ∧
        (∀ a : A, γ i ⟨gnsRep φ.1 φ.2 a,
          (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ =
          (φs i).1 a)) ∧
      ∀ T : M.toStarSubalgebra,
        ∑ i ∈ s, (w i : ℂ) * γ i T =
          ⟪gnsVec φ.1 φ.2,
            (T : gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2) (gnsVec φ.1 φ.2)⟫_ℂ := by
  let ωφ : A →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap φ.1 φ.2
  have hle : ∀ (i : ι) (hi : i ∈ s),
      scaledPositiveLinearMap (w i) (hw_pos i hi).le (φs i).1 (φs i).2 ≤ ωφ :=
    fun i hi ↦ scaledPositiveLinearMap_le_of_sum_eq φ s w φs hw_pos hsub hi
  let T_op : s → gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2 := fun i ↦
    PositiveLinearMap.gnsRadonNikodymOp (hle i.1 i.2)
  have hT_comm : ∀ i : s, T_op i ∈ (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.commutant := fun i ↦
    PositiveLinearMap.gnsRadonNikodymOp_mem_commutant (hle i.1 i.2)
  have hT_nonneg : ∀ i : s, 0 ≤ T_op i := fun i ↦
    PositiveLinearMap.gnsRadonNikodymOp_nonneg (hle i.1 i.2)
  have hT_eval : ∀ (i : s) (a : A),
      ⟪gnsVec φ.1 φ.2, T_op i (gnsRep φ.1 φ.2 a (gnsVec φ.1 φ.2))⟫_ℂ =
        (w i.1 : ℂ) * (φs i.1).1 a := fun i a ↦ by
    have happ := DFunLike.congr_fun (PositiveLinearMap.gnsRadonNikodymFunctional_op
      (hle i.1 i.2)) a
    change ⟪ωφ.gnsVector, T_op i (ωφ.gnsStarAlgHom a ωφ.gnsVector)⟫_ℂ =
      (w i.1 : ℂ) * (φs i.1).1 a
    rw [← PositiveLinearMap.gnsRadonNikodymFunctional_apply]
    exact happ
  exact finset_barycentric_lifting_aux (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2)
    (denseRange_gnsRep_gnsVec φ.1 φ.2) φ (inner_gnsVec_gnsRep φ.1 φ.2) s w φs hw_pos hsub
    T_op hT_comm hT_nonneg hT_eval

end FiniteBarycentricLifting

section BorelBarycentricLifting

private lemma ae_memPartitionSet_mem_posAtoms
    {K : Type*} [MeasurableSpace K] (t : ℕ → Set K) (μ : Measure K) [IsFiniteMeasure μ] (n : ℕ) :
    ∀ᵐ x ∂μ, memPartitionSet t n x ∈
      (finite_memPartition t n).toFinset.filter (fun B ↦ 0 < μ.real B) := by
  rw [ae_iff]
  let posAtoms := (finite_memPartition t n).toFinset.filter (fun B ↦ 0 < μ.real B)
  have hsub : {x : K | ¬ memPartitionSet t n x ∈ posAtoms} ⊆
      ⋃ u ∈ {u ∈ memPartition t n | μ u = 0}, u := by
    intro x hx
    simp only [Set.mem_ofPred_eq, posAtoms, Finset.mem_filter,
      (finite_memPartition t n).mem_toFinset, memPartitionSet_mem t n x, true_and, not_lt] at hx
    have h0 : μ (memPartitionSet t n x) = 0 := by
      have hreal0 : μ.real (memPartitionSet t n x) = 0 := le_antisymm hx ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top μ _)
    exact Set.mem_biUnion ⟨memPartitionSet_mem t n x, h0⟩ (mem_memPartitionSet t n x)
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff ((finite_memPartition t n).sep (fun u ↦ μ u = 0)).countable]
  intro u hu
  exact hu.2

private lemma sum_posAtoms_measureReal
    {K : Type*} [MeasurableSpace K] (t : ℕ → Set K) (ht : ∀ n, MeasurableSet (t n))
    (μ : Measure K) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ B ∈ (finite_memPartition t n).toFinset.filter (fun B ↦ 0 < μ.real B), μ.real B = 1 := by
  let s_n := (finite_memPartition t n).toFinset
  let posAtoms := s_n.filter (fun B ↦ 0 < μ.real B)
  have hfilt : ∑ B ∈ posAtoms, μ.real B = ∑ B ∈ s_n, μ.real B := by
    refine Finset.sum_filter_of_ne fun B _ hne ↦ ?_
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
  rw [hfilt]
  have hmeas : ∀ B ∈ s_n, MeasurableSet B := fun B hB ↦
    measurableSet_memPartition ht n ((finite_memPartition t n).mem_toFinset.mp hB)
  have hdisj : Set.Pairwise (↑s_n : Set (Set K)) (fun B₁ B₂ ↦ Disjoint B₁ B₂) :=
    fun B₁ hB₁ B₂ hB₂ hne ↦
      disjoint_memPartition t n ((finite_memPartition t n).mem_toFinset.mp hB₁)
        ((finite_memPartition t n).mem_toFinset.mp hB₂) hne
  have hunion : (⋃ B ∈ s_n, B) = Set.univ := by
    simp_rw [← Finset.mem_coe]
    rw [← Set.sUnion_eq_biUnion, (finite_memPartition t n).coe_toFinset, sUnion_memPartition t n]
  have hmeas_sum : ∑ B ∈ s_n, μ B = 1 := by
    rw [← measure_biUnion_finset hdisj hmeas, hunion, measure_univ]
  have hreal_sum : (∑ B ∈ s_n, μ B).toReal = ∑ B ∈ s_n, μ.real B :=
    ENNReal.toReal_sum fun B _ ↦ measure_ne_top μ B
  rw [← hreal_sum, hmeas_sum, ENNReal.toReal_one]

private lemma stateSpace_lifting_of_barycenter_aux
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (φ : TauCeti.stateSpace A) (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A))
    [IsProbabilityMeasure μ] (hbary : stateBarycenter μ = φ.1)
    (h_fin :
      ∀ (s : Finset (Set (TauCeti.stateSpace A))) (w : Set (TauCeti.stateSpace A) → ℝ)
        (φs : Set (TauCeti.stateSpace A) → TauCeti.stateSpace A),
        (∀ B ∈ s, 0 < w B) →
        ∑ B ∈ s, w B • (φs B).1 = φ.1 →
        ∃ γ : Set (TauCeti.stateSpace A) →
            WeakDual ℂ π.toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra,
          (∀ B ∈ s,
            γ B ∈ TauCeti.stateSpace π.toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra ∧
            (∀ a : A, γ B ⟨π a, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ =
              (φs B).1 a)) ∧
          ∀ T : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra,
            ∑ B ∈ s, (w B : ℂ) * γ B T = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ) :
    let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
    ∃ (γ : TauCeti.stateSpace A →
          WeakDual ℂ π.toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra)
      (X : Set (NullMeasurableSpace (TauCeti.stateSpace A) μ)),
      (∀ α, γ α ∈
        TauCeti.stateSpace π.toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra) ∧
      (∀ T : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra,
        @Measurable (NullMeasurableSpace (TauCeti.stateSpace A) μ) ℂ _ _ (fun α ↦ γ α T)) ∧
      (@MeasurableSet (NullMeasurableSpace (TauCeti.stateSpace A) μ) _ X ∧
        μ.completion X = 1) ∧
      (∀ α ∈ X, ∀ a : A,
        γ α ⟨π a, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ = α.1 a) ∧
      ∀ T : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra,
        ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) μ, γ α T ∂μ.completion =
          ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ := by
  classical
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  have _ : BorelSpace (TauCeti.stateSpace A) := borelSpace_stateSpaceBorel A
  let K := TauCeti.stateSpace A
  let M := π.toNonUnitalStarAlgHom.vonNeumannAlgebra
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp TauCeti.isCompact_stateSpace
  have _ : SecondCountableTopology K := secondCountableTopology_stateSpace
  have _ : TopologicalSpace.MetrizableSpace K := inferInstance
  let _ : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  have _ : Nonempty K := ⟨φ⟩
  let t := ProbabilityTheory.borelMeshSequence K
  let ht := ProbabilityTheory.measurableSet_borelMeshSequence K
  let s_n : ℕ → Finset (Set K) := fun n ↦ (finite_memPartition t n).toFinset
  let posAtoms : ℕ → Finset (Set K) := fun n ↦ (s_n n).filter (fun B ↦ 0 < μ.real B)
  let μ_B : Set K → Measure K := fun B ↦ ENNReal.ofReal (μ.real B)⁻¹ • μ.restrict B
  have hμB_prob : ∀ B, 0 < μ.real B → IsProbabilityMeasure (μ_B B) := by
    intro B hB_pos
    refine ⟨?_⟩
    dsimp [μ_B]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, ← MeasureTheory.ofReal_measureReal (measure_ne_top μ B),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hB_pos.le), inv_mul_cancel₀ hB_pos.ne',
      ENNReal.ofReal_one]
  let α_B : Set K → K := fun B ↦
    if hB : 0 < μ.real B then
      have _ : IsProbabilityMeasure (μ_B B) := hμB_prob B hB
      ⟨stateBarycenter (μ_B B), stateBarycenter_mem_stateSpace (μ_B B)⟩
    else φ
  have hαB_eval : ∀ B, 0 < μ.real B → ∀ a : A,
      (α_B B).1 a = (μ.real B)⁻¹ • ∫ y in B, y.1 a ∂μ := by
    intro B hB a
    have _ : IsProbabilityMeasure (μ_B B) := hμB_prob B hB
    dsimp [α_B]
    rw [dite_eq_left hB, stateBarycenter_apply]
    dsimp [μ_B]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hB.le)]
    exact Complex.real_smul.symm
  have hsub_n : ∀ n : ℕ, ∑ B ∈ posAtoms n, μ.real B • (α_B B).1 = φ.1 := by
    intro n
    refine DFunLike.ext _ _ fun a ↦ ?_
    have hmeas : ∀ B ∈ s_n n, MeasurableSet B := fun B hB ↦
      measurableSet_memPartition ht n ((finite_memPartition t n).mem_toFinset.mp hB)
    have hdisj : Set.Pairwise (↑(s_n n) : Set (Set K)) (fun B₁ B₂ ↦ Disjoint B₁ B₂) :=
      fun B₁ hB₁ B₂ hB₂ hne ↦
        disjoint_memPartition t n ((finite_memPartition t n).mem_toFinset.mp hB₁)
          ((finite_memPartition t n).mem_toFinset.mp hB₂) hne
    have hunion : (⋃ B ∈ s_n n, B) = Set.univ := by
      simp_rw [← Finset.mem_coe]
      rw [← Set.sUnion_eq_biUnion, (finite_memPartition t n).coe_toFinset, sUnion_memPartition t n]
    have hterm_pos : ∀ B ∈ posAtoms n, (μ.real B : ℂ) * (α_B B).1 a = ∫ y in B, y.1 a ∂μ := by
      intro B hB
      have hB_pos : 0 < μ.real B := (Finset.mem_filter.mp hB).2
      rw [hαB_eval B hB_pos a, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hB_pos.ne', Complex.ofReal_one, one_mul]
    have hterm_zero : ∀ B ∈ s_n n, B ∉ posAtoms n → ∫ y in B, y.1 a ∂μ = 0 := by
      intro B hBs hBnot
      have hle0 : μ.real B ≤ 0 := by
        by_contra hlt
        push Not at hlt
        exact hBnot (Finset.mem_filter.mpr ⟨hBs, hlt⟩)
      have hreal0 : μ.real B = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
      have hmeas0 : μ B = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top μ B)
      exact setIntegral_measure_zero _ hmeas0
    calc (∑ B ∈ posAtoms n, μ.real B • (α_B B).1) a
      _ = ∑ B ∈ posAtoms n, (μ.real B : ℂ) * (α_B B).1 a :=
          weakDual_sum_smul_apply (posAtoms n) (fun B ↦ μ.real B) (fun B ↦ (α_B B).1) a
      _ = ∑ B ∈ posAtoms n, ∫ y in B, y.1 a ∂μ := Finset.sum_congr rfl hterm_pos
      _ = ∑ B ∈ s_n n, ∫ y in B, y.1 a ∂μ :=
          Finset.sum_subset (Finset.filter_subset _ _) hterm_zero
      _ = ∫ y in (⋃ B ∈ s_n n, B), y.1 a ∂μ :=
          (integral_biUnion_finset (s_n n) hmeas hdisj
            fun B _ ↦ (integrable_stateSpace_eval μ a).integrableOn).symm
      _ = ∫ y : K, y.1 a ∂μ := by rw [hunion, Measure.restrict_univ]
      _ = φ.1 a := by rw [← stateBarycenter_apply μ a, hbary]
  have hfin_lift : ∀ n : ℕ, ∃ γ_n : Set K → WeakDual ℂ M.toStarSubalgebra,
      (∀ B ∈ posAtoms n,
        γ_n B ∈ TauCeti.stateSpace M.toStarSubalgebra ∧
        (∀ a : A, γ_n B ⟨π a, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ =
          (α_B B).1 a)) ∧
      ∀ T : M.toStarSubalgebra,
        ∑ B ∈ posAtoms n, (μ.real B : ℂ) * γ_n B T = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ :=
    fun n ↦ h_fin (posAtoms n) (fun B ↦ μ.real B) α_B
      (fun B hB ↦ (Finset.mem_filter.mp hB).2) (hsub_n n)
  choose γ_seq hγseq_prop hγseq_sum using hfin_lift
  let g_seq : ℕ → M.toStarSubalgebra → K → ℂ := fun n T x ↦
    if memPartitionSet t n x ∈ posAtoms n then γ_seq n (memPartitionSet t n x) T else 0
  have hg_sm : ∀ n T, StronglyMeasurable (g_seq n T) := by
    intro n T
    let h_fun : memPartition t n → ℂ := fun B ↦
      if (B : Set K) ∈ posAtoms n then γ_seq n B T else 0
    have h_meas : @Measurable (memPartition t n) ℂ ⊤ _ h_fun := measurable_from_top
    have hcomp : g_seq n T =
        h_fun ∘ (fun x : K ↦ ⟨memPartitionSet t n x, memPartitionSet_mem t n x⟩) := rfl
    rw [hcomp]
    exact (h_meas.comp
      (ProbabilityTheory.measurable_memPartitionSet_subtype ht n ⊤)).stronglyMeasurable.mono
      ((ProbabilityTheory.partitionFiltration ht).le n)
  have hg_bound : ∀ n T x, ‖g_seq n T x‖ ≤ ‖T‖ := by
    intro n T x
    dsimp [g_seq]
    split_ifs with hx
    · exact TauCeti.norm_apply_le_of_mem_stateSpace (hγseq_prop n _ hx).1 T
    · simp
  have hg_memLp : ∀ n T, MemLp (g_seq n T) ⊤ μ := fun n T ↦
    MeasureTheory.memLp_top_of_bound (hg_sm n T).aestronglyMeasurable ‖T‖
      (Eventually.of_forall (hg_bound n T))
  let Γ_seq : ℕ → M.toStarSubalgebra →ₗ[ℂ] Lp ℂ ⊤ μ := fun n ↦
    { toFun := fun T ↦ (hg_memLp n T).toLp (g_seq n T)
      map_add' := fun T₁ T₂ ↦ by
        rw [← MemLp.toLp_add (hg_memLp n T₁) (hg_memLp n T₂)]
        refine MemLp.toLp_congr (hg_memLp n (T₁ + T₂)) ((hg_memLp n T₁).add (hg_memLp n T₂))
          (Eventually.of_forall fun x ↦ ?_)
        dsimp [g_seq]
        split_ifs
        · exact map_add _ T₁ T₂
        · simp
      map_smul' := fun c T ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (hg_memLp n T)]
        refine MemLp.toLp_congr (hg_memLp n (c • T)) ((hg_memLp n T).const_smul c)
          (Eventually.of_forall fun x ↦ ?_)
        dsimp [g_seq]
        split_ifs
        · exact map_smul _ c T
        · simp }
  have hΓseq_norm : ∀ n T, ‖Γ_seq n T‖ ≤ ‖T‖ := by
    intro n T
    have hae : ∀ᵐ x ∂μ, ‖(Γ_seq n T : K → ℂ) x‖ ≤ ‖T‖ := by
      filter_upwards [(hg_memLp n T).coeFn_toLp] with x hx
      change ‖((hg_memLp n T).toLp (g_seq n T) : K → ℂ) x‖ ≤ ‖T‖
      rw [hx]
      exact hg_bound n T x
    simpa using Lp.norm_le_of_ae_bound (norm_nonneg T) hae
  have hΓseq_one : ∀ n, Γ_seq n 1 = 1 := by
    intro n
    ext1
    filter_upwards [(hg_memLp n 1).coeFn_toLp, Lp.coeFn_one (E := ℂ) (μ := μ),
      ae_memPartitionSet_mem_posAtoms t μ n] with x hx1 hx2 hx3
    have hx3' : memPartitionSet t n x ∈ posAtoms n := hx3
    change ((hg_memLp n 1).toLp (g_seq n 1) : K → ℂ) x = ((1 : Lp ℂ ⊤ μ) : K → ℂ) x
    rw [hx1, hx2]
    dsimp [g_seq]
    rw [ite_eq_left hx3']
    exact TauCeti.map_one_of_mem_stateSpace (hγseq_prop n _ hx3').1
  have hΓseq_nonneg : ∀ n T, 0 ≤ T → 0 ≤ Γ_seq n T := by
    intro n T hT
    rw [← Lp.coeFn_nonneg]
    filter_upwards [(hg_memLp n T).coeFn_toLp] with x hx
    change (0 : ℂ) ≤ ((hg_memLp n T).toLp (g_seq n T) : K → ℂ) x
    rw [hx]
    dsimp [g_seq]
    split_ifs with hx_mem
    · exact TauCeti.map_nonneg_of_mem_stateSpace (hγseq_prop n _ hx_mem).1 hT
    · exact le_rfl
  have hΓseq_int : ∀ n T, ∫ x : K, (Γ_seq n T : K → ℂ) x ∂μ = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ := by
    intro n T
    have hmeas : ∀ B ∈ s_n n, MeasurableSet B := fun B hB ↦
      measurableSet_memPartition ht n ((finite_memPartition t n).mem_toFinset.mp hB)
    have hdisj : Set.Pairwise (↑(s_n n) : Set (Set K)) (fun B₁ B₂ ↦ Disjoint B₁ B₂) :=
      fun B₁ hB₁ B₂ hB₂ hne ↦
        disjoint_memPartition t n ((finite_memPartition t n).mem_toFinset.mp hB₁)
          ((finite_memPartition t n).mem_toFinset.mp hB₂) hne
    have hunion : (⋃ B ∈ s_n n, B) = Set.univ := by
      simp_rw [← Finset.mem_coe]
      rw [← Set.sUnion_eq_biUnion, (finite_memPartition t n).coe_toFinset, sUnion_memPartition t n]
    have hg_int : Integrable (g_seq n T) μ := (hg_memLp n T).integrable le_top
    have hterm_pos : ∀ B ∈ posAtoms n, ∫ x in B, g_seq n T x ∂μ = (μ.real B : ℂ) * γ_seq n B T := by
      intro B hB
      have hB_mem : B ∈ memPartition t n :=
        (finite_memPartition t n).mem_toFinset.mp (Finset.mem_filter.mp hB).1
      have hconst : ∀ x ∈ B, g_seq n T x = γ_seq n B T := by
        intro x hx
        have hset : memPartitionSet t n x = B := memPartitionSet_of_mem hB_mem hx
        simp [g_seq, hset, hB]
      rw [setIntegral_congr_fun (measurableSet_memPartition ht n hB_mem) hconst,
        setIntegral_const, Complex.real_smul]
    have hterm_zero : ∀ B ∈ s_n n, B ∉ posAtoms n → ∫ x in B, g_seq n T x ∂μ = 0 := by
      intro B hBs hBnot
      have hle0 : μ.real B ≤ 0 := by
        by_contra hlt
        push Not at hlt
        exact hBnot (Finset.mem_filter.mpr ⟨hBs, hlt⟩)
      have hreal0 : μ.real B = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
      have hmeas0 : μ B = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top μ B)
      exact setIntegral_measure_zero _ hmeas0
    calc ∫ x : K, (Γ_seq n T : K → ℂ) x ∂μ
      _ = ∫ x : K, g_seq n T x ∂μ := integral_congr_ae (hg_memLp n T).coeFn_toLp
      _ = ∫ x in (⋃ B ∈ s_n n, B), g_seq n T x ∂μ := by rw [hunion, Measure.restrict_univ]
      _ = ∑ B ∈ s_n n, ∫ x in B, g_seq n T x ∂μ :=
          integral_biUnion_finset (s_n n) hmeas hdisj fun B _ ↦ hg_int.integrableOn
      _ = ∑ B ∈ posAtoms n, ∫ x in B, g_seq n T x ∂μ :=
          (Finset.sum_subset (Finset.filter_subset _ _) hterm_zero).symm
      _ = ∑ B ∈ posAtoms n, (μ.real B : ℂ) * γ_seq n B T := Finset.sum_congr rfl hterm_pos
      _ = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ := hγseq_sum n T
  have hΓseq_rep : ∀ (n : ℕ) (a : A),
      Γ_seq n ⟨π a, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ =
        ProbabilityTheory.partitionAvgLp t ht μ n (continuous_stateSpace_eval a) := by
    intro n a
    let Ta : π.toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra :=
      ⟨π a, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩
    ext1
    filter_upwards [(hg_memLp n Ta).coeFn_toLp,
      (ProbabilityTheory.memLp_top_partitionAvg_of_continuous t ht μ n
        (continuous_stateSpace_eval a)).coeFn_toLp,
      ae_memPartitionSet_mem_posAtoms t μ n] with x hx1 hx2 hx3
    have hx3' : memPartitionSet t n x ∈ posAtoms n := hx3
    change ((hg_memLp n Ta).toLp (g_seq n Ta) : K → ℂ) x =
      ((ProbabilityTheory.memLp_top_partitionAvg_of_continuous t ht μ n
        (continuous_stateSpace_eval a)).toLp
          (ProbabilityTheory.partitionAvg t μ n (fun y : K ↦ y.1 a)) : K → ℂ) x
    rw [hx1, hx2, ProbabilityTheory.partitionAvg_apply]
    have hx_pos : 0 < μ.real (memPartitionSet t n x) := (Finset.mem_filter.mp hx3').2
    dsimp [g_seq]
    rw [ite_eq_left hx3']
    exact ((hγseq_prop n _ hx3').2 a).trans (hαB_eval _ hx_pos a)
  let E₁ := Lp ℂ 1 μ
  let Φ_seq : ℕ → M.toStarSubalgebra → WeakDual ℂ E₁ := fun n T ↦
    StrongDual.toWeakDual (MeasureTheory.Lp.dualOneEquiv ℂ μ (Γ_seq n T))
  let P := Π T : M.toStarSubalgebra, WeakDual ℂ E₁
  let B_box : Set P := Set.pi Set.univ fun T : M.toStarSubalgebra ↦
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E₁) ‖T‖
  have hB_cpt : IsCompact B_box := isCompact_univ_pi fun T ↦
    WeakDual.isCompact_closedBall (0 : StrongDual ℂ E₁) ‖T‖
  have hΦ_mem : ∀ n : ℕ, Φ_seq n ∈ B_box := by
    intro n T _
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Φ_seq,
      StrongDual.toStrongDual_toWeakDual, (MeasureTheory.Lp.dualOneEquiv ℂ μ).norm_map]
    exact hΓseq_norm n T
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨Φ, _, hΦ_tendsto⟩ :=
    hB_cpt.ultrafilter_le_nhds' (𝒰.map Φ_seq)
      (Filter.eventually_map.mpr (Eventually.of_forall hΦ_mem))
  have hΦ_eval : ∀ (T : M.toStarSubalgebra) (f : E₁),
      Tendsto (fun n ↦ Φ_seq n T f) 𝒰 (𝓝 (Φ T f)) := fun T f ↦
    (WeakDual.eval_continuous f).tendsto (Φ T) |>.comp (tendsto_pi_nhds.mp hΦ_tendsto T)
  have hΦ_add : ∀ T₁ T₂ : M.toStarSubalgebra, Φ (T₁ + T₂) = Φ T₁ + Φ T₂ := by
    intro T₁ T₂
    refine DFunLike.ext _ _ fun f ↦ ?_
    have h1 := hΦ_eval (T₁ + T₂) f
    have h2 : Tendsto (fun n ↦ Φ_seq n T₁ f + Φ_seq n T₂ f) 𝒰 (𝓝 (Φ T₁ f + Φ T₂ f)) :=
      (hΦ_eval T₁ f).add (hΦ_eval T₂ f)
    have heq : (fun n ↦ Φ_seq n (T₁ + T₂) f) = fun n ↦ Φ_seq n T₁ f + Φ_seq n T₂ f := by
      ext n
      simp only [Φ_seq, map_add]
      rfl
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hΦ_smul : ∀ (c : ℂ) (T : M.toStarSubalgebra), Φ (c • T) = c • Φ T := by
    intro c T
    refine DFunLike.ext _ _ fun f ↦ ?_
    have h1 := hΦ_eval (c • T) f
    have h2 : Tendsto (fun n ↦ c * Φ_seq n T f) 𝒰 (𝓝 (c * Φ T f)) :=
      tendsto_const_nhds.mul (hΦ_eval T f)
    have heq : (fun n ↦ Φ_seq n (c • T) f) = fun n ↦ c * Φ_seq n T f := by
      ext n
      simp only [Φ_seq, map_smul]
      rfl
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  let Γ : M.toStarSubalgebra →ₗ[ℂ] Lp ℂ ⊤ μ :=
    { toFun := fun T ↦ (MeasureTheory.Lp.dualOneEquiv ℂ μ).symm (WeakDual.toStrongDual (Φ T))
      map_add' := fun T₁ T₂ ↦ by rw [hΦ_add, map_add, map_add]
      map_smul' := fun c T ↦ by rw [hΦ_smul, map_smul, map_smul, RingHom.id_apply] }
  have hΓ1 : Γ 1 = 1 := by
    have hstrong : WeakDual.toStrongDual (Φ 1) = MeasureTheory.Lp.dualOneEquiv ℂ μ 1 := by
      refine DFunLike.ext _ _ fun f ↦ ?_
      have h1 := hΦ_eval 1 f
      have heq : (fun n ↦ Φ_seq n 1 f) =
          fun _ ↦ MeasureTheory.Lp.dualOneEquiv ℂ μ (1 : Lp ℂ ⊤ μ) f := by
        ext n
        simp only [Φ_seq, StrongDual.toWeakDual_apply, hΓseq_one n]
      rw [heq] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    change (MeasureTheory.Lp.dualOneEquiv ℂ μ).symm (WeakDual.toStrongDual (Φ 1)) = 1
    rw [hstrong, LinearIsometryEquiv.symm_apply_apply]
  have hΓ_setInt : ∀ (T : M.toStarSubalgebra) (s : Set K) (hs : MeasurableSet s),
      Tendsto (fun n ↦ ∫ x in s, (Γ_seq n T : K → ℂ) x ∂μ) 𝒰
        (𝓝 (∫ x in s, (Γ T : K → ℂ) x ∂μ)) := by
    intro T s hs
    let ind_s : E₁ := indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ)
    have h1 := hΦ_eval T ind_s
    have hseq : ∀ n, Φ_seq n T ind_s = ∫ x in s, (Γ_seq n T : K → ℂ) x ∂μ := fun n ↦ by
      have hset := MeasureTheory.Lp.setIntegral_dualOneEquiv_symm
        (MeasureTheory.Lp.dualOneEquiv ℂ μ (Γ_seq n T)) hs
      rw [LinearIsometryEquiv.symm_apply_apply] at hset
      exact hset.symm
    have hlim : Φ T ind_s = ∫ x in s, (Γ T : K → ℂ) x ∂μ := by
      have hset := MeasureTheory.Lp.setIntegral_dualOneEquiv_symm (WeakDual.toStrongDual (Φ T)) hs
      simpa [Γ, ind_s] using hset.symm
    simpa only [hseq, hlim] using h1
  have hΓpos : ∀ T : M.toStarSubalgebra, 0 ≤ T → 0 ≤ Γ T := by
    intro T hT
    have hset_nonneg : ∀ s : Set K, MeasurableSet s → 0 ≤ ∫ x in s, (Γ T : K → ℂ) x ∂μ := by
      intro s hs
      have hclosed : IsClosed {z : ℂ | 0 ≤ z} := by
        have heq : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
          ext z; simp [Complex.nonneg_iff, eq_comm]
        rw [heq]
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_eq Complex.continuous_im continuous_const)
      refine hclosed.mem_of_tendsto (hΓ_setInt T s hs) (Eventually.of_forall fun n ↦ ?_)
      have hae_pos : ∀ᵐ x ∂(μ.restrict s), (0 : ℂ) ≤ (Γ_seq n T : K → ℂ) x :=
        ae_restrict_of_ae ((Lp.coeFn_nonneg (Γ_seq n T)).mpr (hΓseq_nonneg n T hT))
      have hint : IntegrableOn (Γ_seq n T : K → ℂ) s μ :=
        ((Lp.memLp (Γ_seq n T)).integrable le_top).integrableOn
      change 0 ≤ ∫ x in s, (Γ_seq n T : K → ℂ) x ∂μ
      rw [Complex.nonneg_iff]
      refine ⟨?_, ?_⟩
      · rw [← RCLike.re_eq_complex_re, ← integral_re hint]
        exact integral_nonneg_of_ae (hae_pos.mono fun x hx ↦ (Complex.nonneg_iff.mp hx).1)
      · rw [← RCLike.im_eq_complex_im, ← integral_im hint]
        symm
        exact integral_eq_zero_of_ae (hae_pos.mono fun x hx ↦ (Complex.nonneg_iff.mp hx).2.symm)
    have hint : Integrable (Γ T : K → ℂ) μ := (Lp.memLp (Γ T)).integrable le_top
    have hre_ae : ∀ᵐ x ∂μ, 0 ≤ ((Γ T : K → ℂ) x).re := by
      refine ae_nonneg_of_forall_setIntegral_nonneg hint.re fun s hs _ ↦ ?_
      simp_rw [← RCLike.re_eq_complex_re]
      rw [integral_re hint.integrableOn, RCLike.re_eq_complex_re]
      exact (Complex.nonneg_iff.mp (hset_nonneg s hs)).1
    have him_ae : ∀ᵐ x ∂μ, ((Γ T : K → ℂ) x).im = 0 := by
      refine hint.im.ae_eq_of_forall_setIntegral_eq (fun x ↦ ((Γ T : K → ℂ) x).im)
        (0 : K → ℝ) (integrable_zero _ _ _) fun s hs _ ↦ ?_
      simp_rw [← RCLike.im_eq_complex_im]
      rw [integral_im hint.integrableOn, RCLike.im_eq_complex_im]
      have him0 : (∫ x in s, (Γ T : K → ℂ) x ∂μ).im = 0 :=
        (Complex.nonneg_iff.mp (hset_nonneg s hs)).2.symm
      rw [him0]
      simp
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hre_ae, him_ae] with x hrx hix
    exact Complex.nonneg_iff.mpr ⟨hrx, hix.symm⟩
  have hΓ_int : ∀ T : M.toStarSubalgebra,
      ∫ x : K, (Γ T : K → ℂ) x ∂μ = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ := by
    intro T
    have htend := hΓ_setInt T Set.univ MeasurableSet.univ
    simp_rw [Measure.restrict_univ] at htend
    have hseq_const : (fun n ↦ ∫ x : K, (Γ_seq n T : K → ℂ) x ∂μ) =
        fun _ ↦ ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ := funext fun n ↦ hΓseq_int n T
    rw [hseq_const] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hΓ_rep : ∀ a : A,
      Γ ⟨π a, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ =
        (ProbabilityTheory.memLp_top_of_continuous μ (continuous_stateSpace_eval a)).toLp
          (fun α : K ↦ α.1 a) := by
    intro a
    let Ta : M.toStarSubalgebra := ⟨π a, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩
    let ga : Lp ℂ ⊤ μ :=
      (ProbabilityTheory.memLp_top_of_continuous μ (continuous_stateSpace_eval a)).toLp
        (fun α : K ↦ α.1 a)
    have hnorm_lim : Tendsto (fun n ↦ Γ_seq n Ta) atTop (𝓝 ga) := by
      have hseq_eq : (fun n ↦ Γ_seq n Ta) =
          fun n ↦ ProbabilityTheory.partitionAvgLp t ht μ n (continuous_stateSpace_eval a) :=
        funext fun n ↦ hΓseq_rep n a
      rw [hseq_eq]
      exact ProbabilityTheory.tendsto_borelMeshPartitionAvgLp μ (continuous_stateSpace_eval a)
    have hweak_lim : Tendsto (fun n ↦ Φ_seq n Ta) 𝒰
        (𝓝 (StrongDual.toWeakDual (MeasureTheory.Lp.dualOneEquiv ℂ μ ga))) := by
      have hcont : Continuous
          (fun g : Lp ℂ ⊤ μ ↦ StrongDual.toWeakDual (MeasureTheory.Lp.dualOneEquiv ℂ μ g)) :=
        NormedSpace.Dual.toWeakDual_continuous.comp (MeasureTheory.Lp.dualOneEquiv ℂ μ).continuous
      exact (hcont.tendsto ga).comp (hnorm_lim.mono_left (Ultrafilter.of_le atTop))
    have hΦ_eq : Φ Ta = StrongDual.toWeakDual (MeasureTheory.Lp.dualOneEquiv ℂ μ ga) :=
      tendsto_nhds_unique (tendsto_pi_nhds.mp hΦ_tendsto Ta) hweak_lim
    change (MeasureTheory.Lp.dualOneEquiv ℂ μ).symm (WeakDual.toStrongDual (Φ Ta)) = ga
    rw [hΦ_eq, StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨γ, hγ_state, hγ_meas, hγ_ae, hγ_int⟩ :=
    ProbabilityTheory.exists_stateSpace_lifting_of_positiveLinearMap_completion μ Γ hΓ1 hΓpos
  let d : ℕ → A := TopologicalSpace.denseSeq A
  let Td : ℕ → M.toStarSubalgebra := fun m ↦
    ⟨π (d m), π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra (d m)⟩
  let X : Set (NullMeasurableSpace K μ) :=
    ⋂ m : ℕ, {α : NullMeasurableSpace K μ | γ α (Td m) = α.1 (d m)}
  have hX_meas : @MeasurableSet (NullMeasurableSpace K μ) _ X :=
    MeasurableSet.iInter fun m ↦ measurableSet_eq_fun (hγ_meas (Td m)).1
      (continuous_stateSpace_eval (d m)).measurable.nullMeasurable.measurable'
  have hX_ae : ∀ᵐ α : K ∂μ, ∀ m : ℕ, γ α (Td m) = α.1 (d m) := by
    rw [ae_all_iff]
    intro m
    exact (hγ_ae (Td m)).trans ((hΓ_rep (d m)) ▸
      (ProbabilityTheory.memLp_top_of_continuous μ (continuous_stateSpace_eval (d m))).coeFn_toLp)
  have hX_prob : μ.completion X = 1 := by
    have _ : IsProbabilityMeasure μ.completion :=
      ⟨by change μ.completion (Set.univ : Set K) = 1; rw [Measure.completion_apply, measure_univ]⟩
    have hcompl_eq : (Xᶜ : Set K) = {α : K | ¬ ∀ m : ℕ, γ α (Td m) = α.1 (d m)} := by
      ext α
      let α' : NullMeasurableSpace K μ := α
      change α' ∉ (⋂ m : ℕ, {β : NullMeasurableSpace K μ | γ β (Td m) = β.1 (d m)}) ↔
        ¬ ∀ m : ℕ, γ α' (Td m) = α'.1 (d m)
      rw [Set.mem_iInter]
      rfl
    have hcompl : μ.completion (Xᶜ : Set (NullMeasurableSpace K μ)) = 0 := by
      change μ.completion (Xᶜ : Set K) = 0
      rw [Measure.completion_apply, hcompl_eq]
      exact ae_iff.mp hX_ae
    exact (prob_compl_eq_zero_iff hX_meas).mp hcompl
  refine ⟨γ, X, hγ_state, fun T ↦ (hγ_meas T).1, ⟨hX_meas, hX_prob⟩, fun α hα a ↦ ?_,
    fun T ↦ (hγ_int T).trans (hΓ_int T)⟩
  let f₁ : A → ℂ := fun b ↦
    γ α ⟨π b, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra b⟩
  let f₂ : A → ℂ := fun b ↦ α.1 b
  have hf₁_cont : Continuous f₁ := by
    have hmap : Continuous (fun b : A ↦
        (⟨π b, π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra b⟩ : M.toStarSubalgebra)) :=
      Continuous.subtype_mk π.toNonUnitalStarAlgHom.toContinuousLinearMap.continuous _
    exact (WeakDual.toStrongDual (γ α)).continuous.comp hmap
  have hf₂_cont : Continuous f₂ := (WeakDual.toStrongDual α.1).continuous
  have hαm : ∀ m : ℕ, f₁ (d m) = f₂ (d m) := fun m ↦ Set.mem_iInter.mp hα m
  exact congrFun
    ((TopologicalSpace.denseRange_denseSeq A).equalizer hf₁_cont hf₂_cont (funext hαm)) a

private lemma finset_barycentric_lifting_for_sets
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : TauCeti.stateSpace A)
    (s : Finset (Set (TauCeti.stateSpace A))) (w : Set (TauCeti.stateSpace A) → ℝ)
    (φs : Set (TauCeti.stateSpace A) → TauCeti.stateSpace A)
    (hw_pos : ∀ B ∈ s, 0 < w B) (hsub : ∑ B ∈ s, w B • (φs B).1 = φ.1) :
    ∃ γ : Set (TauCeti.stateSpace A) →
        WeakDual ℂ (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra,
      (∀ B ∈ s,
        γ B ∈ TauCeti.stateSpace
          (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra ∧
        (∀ a : A, γ B ⟨gnsRep φ.1 φ.2 a,
          (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ =
          (φs B).1 a)) ∧
      ∀ T : (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra.toStarSubalgebra,
        ∑ B ∈ s, (w B : ℂ) * γ B T =
          ⟪gnsVec φ.1 φ.2,
            (T : gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2) (gnsVec φ.1 φ.2)⟫_ℂ := by
  have hres := exists_finset_normal_state_barycentric_lifting φ s w φs hw_pos hsub
  dsimp only at hres
  rcases hres with ⟨γ, hγ1, hγ2⟩
  exact ⟨γ, fun B hB ↦ ⟨(hγ1 B hB).1, (hγ1 B hB).2.2⟩, hγ2⟩

/-- **Borel barycentric lifting into the GNS von Neumann algebra**: for separable `A` and a Borel
probability measure `μ` on `TauCeti.stateSpace A` with barycenter `φ.1`, there exists a
`μ.completion`-measurable family `γ : TauCeti.stateSpace A → WeakDual ℂ M.toStarSubalgebra` of
states on `M = (gnsRep φ.1 φ.2).vonNeumannAlgebra` and a full-measure set `X` such that
`γ α (gnsRep φ.1 φ.2 a) = α.1 a` on `X` and
`∫ α, γ α T ∂μ.completion = ⟪gnsVec φ.1 φ.2, T (gnsVec φ.1 φ.2)⟫_ℂ`. -/
theorem exists_stateSpace_lifting_of_barycenter
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    (φ : TauCeti.stateSpace A) (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A))
    [IsProbabilityMeasure μ] (hbary : stateBarycenter μ = φ.1) :
    let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
    let M := (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra
    ∃ (γ : TauCeti.stateSpace A → WeakDual ℂ M.toStarSubalgebra)
      (X : Set (NullMeasurableSpace (TauCeti.stateSpace A) μ)),
      (∀ α, γ α ∈ TauCeti.stateSpace M.toStarSubalgebra) ∧
      (∀ T : M.toStarSubalgebra,
        @Measurable (NullMeasurableSpace (TauCeti.stateSpace A) μ) ℂ _ _ (fun α ↦ γ α T)) ∧
      (@MeasurableSet (NullMeasurableSpace (TauCeti.stateSpace A) μ) _ X ∧
        μ.completion X = 1) ∧
      (∀ α ∈ X, ∀ a : A,
        γ α ⟨gnsRep φ.1 φ.2 a,
          (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ =
          α.1 a) ∧
      ∀ T : M.toStarSubalgebra,
        ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) μ, γ α T ∂μ.completion =
          ⟪gnsVec φ.1 φ.2,
            (T : gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2) (gnsVec φ.1 φ.2)⟫_ℂ :=
  stateSpace_lifting_of_barycenter_aux (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2) φ μ hbary
    (finset_barycentric_lifting_for_sets φ)

end BorelBarycentricLifting

end Papers.arxiv_2608_17868
