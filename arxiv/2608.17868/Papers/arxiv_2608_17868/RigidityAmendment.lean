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

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2608_17868.DilationOrder
public import Papers.arxiv_2608_17868.IntegralSubdivision
public import Papers.arxiv_2608_17868.StrongDilation
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.Convex.ChoquetRepresentation
import PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration
import PaperLib.Probability.Martingale.PartitionDisintegration
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.InnerProductSpace.l2Space
import Papers.arxiv_2608_17868.BarycentricLifting
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.VonNeumannAlgebra.Basic

/-!
# State-Level Hyperrigidity Amendment and Clouâtre–Thompson Rigidity

This module formalizes the implication chain between the strong dilation, integral subdivision, and
dilation orders, maximality comparison, Choquet-theoretic maximality passage from pure states to all
states, and the Clouâtre–Thompson rigidity theorem from Section 4 of Hridoyananda Saikia,
"Choquet-Type Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture"
(`arXiv:2608.17868`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_17868.strongDilationLe_imp_integralSubdivisionLe`,
  `Papers.arxiv_2608_17868.strongDilation_imp_integralSubdivision_imp_dilation`:
  $\varphi \preceq_{\mathrm{S}} \psi \implies \varphi \preceq_{\mathrm{ISD}} \psi \implies
  \varphi \preceq_{\mathrm{D}} \psi$.
- `Papers.arxiv_2608_17868.isMaximal_integralSubdivisionLe_imp_isMaximal_strongDilationLe`:
  maximality comparison between $\preceq_{\mathrm{ISD}}$ and $\preceq_{\mathrm{S}}$.
- Choquet-theoretic maximality passage from pure states to all states
  (`forall_pure_isMaximal_dilationLe_imp_forall_isMaximal_integralSubdivisionLe`).
- `Papers.arxiv_2608_17868.forall_isIrreducible_isBoundaryRep_imp_forall_hasUTEP`,
  `Papers.arxiv_2608_17868.forall_isIrreducible_isBoundaryRep_iff_forall_hasUTEP`:
  Clouâtre–Thompson rigidity equivalence between boundary representations and UTEP.
- `Papers.arxiv_2608_17868.exists_toeplitzFinTwo_integralSubdivision_witness`: concrete
  non-vacuity witness on the $2 \times 2$ Toeplitz operator subsystem inside $M_2(\mathbb{C})$.

## Source correspondence

- `main.tex`:
  - Theorem 4.4 & Theorem B:
    `strongDilationLe_imp_integralSubdivisionLe`,
    `strongDilation_imp_integralSubdivision_imp_dilation`.
  - Corollary 4.5:
    `isMaximal_integralSubdivisionLe_imp_isMaximal_strongDilationLe`.
  - Proposition 4.6:
    `forall_pure_isMaximal_dilationLe_imp_forall_isMaximal_integralSubdivisionLe`.
  - Corollary 4.7:
    `forall_isIrreducible_isBoundaryRep_imp_forall_hasUTEP`,
    `forall_isIrreducible_isBoundaryRep_iff_forall_hasUTEP`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory MeasurableSpace Set TopologicalSpace
open scoped CStarAlgebra ComplexOrder InnerProductSpace lp Topology

namespace Papers.arxiv_2608_17868

section MainImplication

private noncomputable def liftCPToSubalgebra
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) [IsClosed (M : Set (H →L[ℂ] H))]
    (Φ : A →CP (H →L[ℂ] H)) (hΦ_mem : ∀ a : A, Φ a ∈ M) : A →CP M where
  toFun a := ⟨Φ a, hΦ_mem a⟩
  map_add' a b := Subtype.ext (map_add Φ a b)
  map_smul' c a := Subtype.ext (map_smul Φ c a)
  map_cstarMatrix_nonneg' k Z hZ := by
    let ιM : M →⋆ₙₐ[ℂ] (H →L[ℂ] H) := M.subtype.toNonUnitalStarAlgHom
    have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin k) ιM) := fun A₁ A₂ h ↦
      CStarMatrix.ext fun r s ↦ Subtype.ext (CStarMatrix.ext_iff.mpr h r s)
    refine (NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.mapₙₐ ιM) hinj).mp ?_
    rw [map_zero]
    exact Φ.map_cstarMatrix_nonneg Z hZ

private noncomputable def starAlgHomCompCP
    {A B K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (Φ : A →CP B) : A →CP (K →L[ℂ] K) where
  toLinearMap := ρ.toLinearMap.comp Φ.toLinearMap
  map_cstarMatrix_nonneg' k Z hZ := by
    have heq : Z.map (ρ.toLinearMap.comp Φ.toLinearMap) =
        CStarMatrix.mapₙₐ ρ.toNonUnitalStarAlgHom (Z.map Φ) := by ext i j; rfl
    rw [heq]
    exact map_nonneg (CStarMatrix.mapₙₐ ρ.toNonUnitalStarAlgHom) (Φ.map_cstarMatrix_nonneg Z hZ)

private noncomputable def compressCP
    {A H K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (K →L[ℂ] K)) (V : H →L[ℂ] K) : A →CP (H →L[ℂ] H) :=
  CStarAlgebra.compressionCP Φ.stinespringRep.toNonUnitalStarAlgHom (Φ.stinespringOp.comp V)

private lemma compressCP_apply
    {A H K : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (K →L[ℂ] K)) (V : H →L[ℂ] K) (a : A) :
    compressCP Φ V a = V.adjoint.comp ((Φ a).comp V) := by
  rw [compressCP, CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_comp]
  change V.adjoint.comp ((Φ.stinespringOp.adjoint.comp ((Φ.stinespringRep a).comp
    Φ.stinespringOp)).comp V) = V.adjoint.comp ((Φ a).comp V)
  rw [Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]

private lemma strongDilation_lift_pointwise
    {A Kα : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup Kα] [InnerProductSpace ℂ Kα] [CompleteSpace Kα]
    {S : OperatorSubsystem A}
    {M₀ : Type*} [CStarAlgebra M₀] [PartialOrder M₀] [StarOrderedRing M₀]
    (ρα : M₀ →⋆ₐ[ℂ] (Kα →L[ℂ] Kα)) (ηα : Kα)
    (πM : A →⋆ₐ[ℂ] M₀) (ΦM : A →CP M₀)
    (hΦM1 : ΦM 1 = 1)
    (hΦS : ∀ s ∈ S, ΦM s = πM s)
    {α ψα : TauCeti.stateSpace A}
    (hrep_α : IsStateRep α.1 (ρα.comp πM) ηα)
    (hΘα_vec : ∀ a : A, ⟪ηα, ρα (ΦM a) ηα⟫_ℂ = ψα.1 a) :
    DilationLe S α ψα := by
  let Θα : A →CP (Kα →L[ℂ] Kα) := starAlgHomCompCP ρα ΦM
  have hΘα_apply : ∀ b : A, Θα b = ρα (ΦM b) := fun _ ↦ rfl
  have hΘα1 : Θα 1 = 1 := by
    rw [hΘα_apply 1, hΦM1, map_one]
  have hΘαS : ∀ s ∈ S, Θα s = (ρα.comp πM) s := fun s hs ↦ by
    rw [hΘα_apply s, hΦS s hs]
    rfl
  obtain ⟨V, hV_iso, hV_vec, hV_int, _, _⟩ := hrep_α.exists_isometry_intertwining α.2
  refine ⟨compressCP Θα V, ?_, ?_, ?_⟩
  · rw [compressCP_apply, hΘα1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hV_iso]
  · intro s hs
    rw [compressCP_apply, hΘαS s hs, ← hV_int s, ← ContinuousLinearMap.comp_assoc, hV_iso,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  · intro a
    rw [compressCP_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hV_vec, hΘα_apply a, hΘα_vec a]

private lemma strongDilation_lift_step
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : OperatorSubsystem A} {ψ : TauCeti.stateSpace A}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (M : VonNeumannAlgebra H) (hM_eq : M = π.toNonUnitalStarAlgHom.vonNeumannAlgebra)
    (Φ : A →CP (H →L[ℂ] H)) (hΦ1 : Φ 1 = 1)
    (hΦ_mem : ∀ a : A, Φ a ∈ M)
    (hΦS : ∀ s ∈ S, Φ s = π s)
    (hΦvec : ∀ a : A, ⟪ξ, Φ a ξ⟫_ℂ = ψ.1 a)
    (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A)) [IsProbabilityMeasure μ]
    (γ : TauCeti.stateSpace A → WeakDual ℂ M.toStarSubalgebra)
    (X : Set (@NullMeasurableSpace (TauCeti.stateSpace A) (stateSpaceBorel A) μ))
    (hγ_state : ∀ α, γ α ∈ TauCeti.stateSpace M.toStarSubalgebra)
    (hγ_meas : ∀ T : M.toStarSubalgebra,
      @Measurable (@NullMeasurableSpace (TauCeti.stateSpace A) (stateSpaceBorel A) μ) ℂ _ _
        (fun α ↦ γ α T))
    (hX_meas :
      @MeasurableSet (@NullMeasurableSpace (TauCeti.stateSpace A) (stateSpaceBorel A) μ) _ X)
    (hX_prob : μ.completion X = 1)
    (hγ_rep : ∀ α ∈ X, ∀ a : A,
      γ α ⟨π a, hM_eq ▸ π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩ = α.1 a)
    (hγ_int : ∀ T : M.toStarSubalgebra,
      ∫ α : @NullMeasurableSpace (TauCeti.stateSpace A) (stateSpaceBorel A) μ,
        γ α T ∂μ.completion = ⟪ξ, (T : H →L[ℂ] H) ξ⟫_ℂ) :
    let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
    ∃ ψf : TauCeti.stateSpace A → TauCeti.stateSpace A,
      (∀ a : A, @Measurable (NullMeasurableSpace (TauCeti.stateSpace A) μ) ℂ _ _
        (fun α : NullMeasurableSpace (TauCeti.stateSpace A) μ ↦ (ψf α).1 a)) ∧
      (∀ᵐ α : NullMeasurableSpace (TauCeti.stateSpace A) μ ∂μ.completion,
        DilationLe S α (ψf α)) ∧
      ∀ a : A, ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) μ,
        (ψf α).1 a ∂μ.completion = ψ.1 a := by
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  let ΦM : A →CP M.toStarSubalgebra := liftCPToSubalgebra M.toStarSubalgebra Φ hΦ_mem
  have hΦM1 : ΦM 1 = 1 := Subtype.ext hΦ1
  let ψ_val : TauCeti.stateSpace A → WeakDual ℂ A := fun α ↦
    StrongDual.toWeakDual ((WeakDual.toStrongDual (γ α)).comp ΦM.toContinuousLinearMap)
  have hψ_mem : ∀ α : TauCeti.stateSpace A, ψ_val α ∈ TauCeti.stateSpace A := by
    intro α
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · change 0 ≤ γ α (ΦM a)
      exact TauCeti.map_nonneg_of_mem_stateSpace (hγ_state α) (map_nonneg ΦM ha)
    · change γ α (ΦM 1) = 1
      rw [hΦM1]
      exact TauCeti.map_one_of_mem_stateSpace (hγ_state α)
  let ψf : TauCeti.stateSpace A → TauCeti.stateSpace A := fun α ↦ ⟨ψ_val α, hψ_mem α⟩
  have _ : IsProbabilityMeasure μ.completion :=
    ⟨by
      change μ.completion (Set.univ : Set (TauCeti.stateSpace A)) = 1
      rw [Measure.completion_apply, measure_univ]⟩
  have hae_X : ∀ᵐ α : NullMeasurableSpace (TauCeti.stateSpace A) μ ∂μ.completion, α ∈ X := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hX_meas).mpr hX_prob
  refine ⟨ψf, fun a ↦ hγ_meas (ΦM a), ?_, fun a ↦ ?_⟩
  · filter_upwards [hae_X] with α hα
    let πM : A →⋆ₐ[ℂ] M.toStarSubalgebra :=
      { toFun := fun a ↦
          ⟨π a, hM_eq ▸ π.toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b ↦ Subtype.ext (map_mul π a b)
        map_zero' := Subtype.ext (map_zero π)
        map_add' := fun a b ↦ Subtype.ext (map_add π a b)
        commutes' := fun c ↦ Subtype.ext (π.commutes c)
        map_star' := fun a ↦ Subtype.ext (map_star π a) }
    have hrep_α : IsStateRep α.1 ((gnsRep (γ α) (hγ_state α)).comp πM)
        (gnsVec (γ α) (hγ_state α)) := by
      refine ⟨norm_gnsVec (γ α) (hγ_state α), fun a ↦ ?_⟩
      change ⟪gnsVec (γ α) (hγ_state α), gnsRep (γ α) (hγ_state α) (πM a)
        (gnsVec (γ α) (hγ_state α))⟫_ℂ = α.1 a
      rw [inner_gnsVec_gnsRep (γ α) (hγ_state α) (πM a)]
      exact hγ_rep α hα a
    exact strongDilation_lift_pointwise
      (gnsRep (γ α) (hγ_state α)) (gnsVec (γ α) (hγ_state α)) πM ΦM hΦM1
      (fun s hs ↦ Subtype.ext (hΦS s hs)) hrep_α
      (fun a ↦ inner_gnsVec_gnsRep (γ α) (hγ_state α) (ΦM a))
  · have hcongr : (fun α : NullMeasurableSpace (TauCeti.stateSpace A) μ ↦ (ψf α).1 a) =
        fun α : NullMeasurableSpace (TauCeti.stateSpace A) μ ↦ γ α (ΦM a) := rfl
    rw [hcongr]
    exact (hγ_int (ΦM a)).trans (hΦvec a)

/-- **Strong dilation implies integral subdivision**: if `StrongDilationLe S φ ψ` and `A` is
separable, then `IntegralSubdivisionLe S φ ψ`. -/
theorem strongDilationLe_imp_integralSubdivisionLe
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A}
    (h : StrongDilationLe S φ ψ) :
    IntegralSubdivisionLe S φ ψ := by
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  obtain ⟨Φ, hΦ1, hΦ_mem, hΦS, hΦvec⟩ := h
  intro μ _ hbary
  obtain ⟨γ, X, hγ_state, hγ_meas, ⟨hX_meas, hX_prob⟩, hγ_rep, hγ_int⟩ :=
    exists_stateSpace_lifting_of_barycenter φ μ hbary
  exact strongDilation_lift_step (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2)
    (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra rfl
    Φ hΦ1 hΦ_mem hΦS hΦvec μ γ X hγ_state hγ_meas hX_meas hX_prob hγ_rep hγ_int

/-- Two-step implication relating strong dilation, integral subdivision, and dilation:
`StrongDilationLe S φ ψ → IntegralSubdivisionLe S φ ψ` and
`IntegralSubdivisionLe S φ ψ → DilationLe S φ ψ`. -/
theorem strongDilation_imp_integralSubdivision_imp_dilation
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A} :
    (StrongDilationLe S φ ψ → IntegralSubdivisionLe S φ ψ) ∧
      (IntegralSubdivisionLe S φ ψ → DilationLe S φ ψ) :=
  ⟨strongDilationLe_imp_integralSubdivisionLe, integralSubdivisionLe_imp_dilationLe⟩

/-- **Maximality comparison**: if `φ` is maximal in `IntegralSubdivisionLe S`, then `φ` is maximal
in `StrongDilationLe S`. -/
theorem isMaximal_integralSubdivisionLe_imp_isMaximal_strongDilationLe
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    {S : OperatorSubsystem A} {φ : TauCeti.stateSpace A}
    (hmax : IsMaximal (IntegralSubdivisionLe S) φ) :
    IsMaximal (StrongDilationLe S) φ :=
  fun ψ hSD ↦ hmax ψ (strongDilationLe_imp_integralSubdivisionLe hSD)

end MainImplication

/-! ### Choquet Maximality Passage and Clouâtre–Thompson Rigidity -/

section ChoquetPassageAndRigidity

private lemma continuous_stateSpace_eval
    {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) :
    Continuous (fun α : TauCeti.stateSpace A ↦ α.1 a) :=
  (WeakDual.eval_continuous a).comp continuous_subtype_val

private lemma integrable_stateSpace_eval
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A)) [IsFiniteMeasure μ] (a : A) :
    Integrable (fun α : TauCeti.stateSpace A ↦ α.1 a) μ := by
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  have _ : BorelSpace (TauCeti.stateSpace A) := borelSpace_stateSpaceBorel A
  exact Integrable.of_bound (continuous_stateSpace_eval a).aestronglyMeasurable ‖a‖
    (Eventually.of_forall fun α ↦ TauCeti.norm_apply_le_of_mem_stateSpace α.2 a)

private noncomputable def castMeasure {α : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂)
    (μ : @Measure α m₁) : @Measure α m₂ :=
  h ▸ μ

private lemma isProbabilityMeasure_castMeasure {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (h : m₁ = m₂) (μ : @Measure α m₁) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (castMeasure h μ) := by
  cases h
  dsimp [castMeasure]
  infer_instance

private lemma castMeasure_apply {α : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂)
    (μ : @Measure α m₁) (s : Set α) :
    castMeasure h μ s = μ s := by
  cases h
  rfl

private lemma integral_castMeasure {α G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂) (μ : @Measure α m₁) (f : α → G) :
    ∫ x, f x ∂(castMeasure h μ) = ∫ x, f x ∂μ := by
  cases h
  rfl

/-- **Choquet-theoretic passage of maximality from pure states to all states**: if every pure state
of `A` is maximal in `DilationLe S`, then every state of `A` is maximal in
`IntegralSubdivisionLe S`. -/
theorem forall_pure_isMaximal_dilationLe_imp_forall_isMaximal_integralSubdivisionLe
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    (S : OperatorSubsystem A)
    (hpure : ∀ α : TauCeti.stateSpace A,
      α.1 ∈ Set.extremePoints ℝ (TauCeti.stateSpace A) → IsMaximal (DilationLe S) α)
    (φ : TauCeti.stateSpace A) :
    IsMaximal (IntegralSubdivisionLe S) φ := by
  intro ψ hφψ
  have _ : SecondCountableTopology (TauCeti.stateSpace A) := secondCountableTopology_stateSpace
  let mE : MeasurableSpace (WeakDual ℂ A) := borel (WeakDual ℂ A)
  have hmE : @BorelSpace (WeakDual ℂ A) _ mE := ⟨rfl⟩
  let mSub : MeasurableSpace (TauCeti.stateSpace A) :=
    @Subtype.instMeasurableSpace (WeakDual ℂ A) (· ∈ TauCeti.stateSpace A) mE
  have hmSub : @BorelSpace (TauCeti.stateSpace A) _ mSub :=
    @Subtype.borelSpace (WeakDual ℂ A) _ mE hmE _
  have hm_eq : mSub = stateSpaceBorel A :=
    hmSub.measurable_eq.trans (borelSpace_stateSpaceBorel A).measurable_eq.symm
  obtain ⟨ν, hν_prob, hGδ, hν_ext, hν_bary⟩ :=
    @Convex.exists_measure_subtype_extremePoints_barycenter
      (WeakDual ℂ A) _ _ _ _ _ _ _ mE hmE
      (TauCeti.stateSpace A) TauCeti.convex_stateSpace TauCeti.isCompact_stateSpace
      secondCountableTopology_stateSpace φ.1 φ.2
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  have _ : BorelSpace (TauCeti.stateSpace A) := borelSpace_stateSpaceBorel A
  let ν' : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A) := castMeasure hm_eq ν
  have _ : IsProbabilityMeasure ν' := isProbabilityMeasure_castMeasure hm_eq ν
  have hbary : stateBarycenter ν' = φ.1 := by
    refine DFunLike.ext _ _ fun a ↦ ?_
    rw [stateBarycenter_apply]
    let ev_a : WeakDual ℂ A →L[ℂ] ℂ :=
      { toFun := fun α ↦ α a
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := WeakDual.eval_continuous a }
    let l_re : StrongDual ℝ (WeakDual ℂ A) := Complex.reCLM.comp (ev_a.restrictScalars ℝ)
    let l_im : StrongDual ℝ (WeakDual ℂ A) := Complex.imCLM.comp (ev_a.restrictScalars ℝ)
    have hint := integrable_stateSpace_eval ν' a
    have hre : (∫ y : TauCeti.stateSpace A, y.1 a ∂ν').re = (φ.1 a).re := by
      rw [← RCLike.re_eq_complex_re, ← integral_re hint, integral_castMeasure hm_eq ν]
      exact (hν_bary l_re).2.symm
    have him : (∫ y : TauCeti.stateSpace A, y.1 a ∂ν').im = (φ.1 a).im := by
      rw [← RCLike.im_eq_complex_im, ← integral_im hint, integral_castMeasure hm_eq ν]
      exact (hν_bary l_im).2.symm
    exact Complex.ext hre him
  obtain ⟨ψf, -, hae_dil, hint⟩ := hφψ ν' hbary
  have hGδ_meas : MeasurableSet ((Subtype.val : TauCeti.stateSpace A → WeakDual ℂ A) ⁻¹'
      (TauCeti.stateSpace A).extremePoints ℝ) := hGδ.measurableSet
  have hν'_ext : ν' ((Subtype.val : TauCeti.stateSpace A → WeakDual ℂ A) ⁻¹'
      (TauCeti.stateSpace A).extremePoints ℝ) = 1 := by
    rw [castMeasure_apply hm_eq ν]
    exact hν_ext
  have hae_ext : ∀ᵐ α : NullMeasurableSpace (TauCeti.stateSpace A) ν' ∂ν'.completion,
      α.1 ∈ Set.extremePoints ℝ (TauCeti.stateSpace A) := by
    rw [ae_iff]
    have hcompl : ν' ((Subtype.val : TauCeti.stateSpace A → WeakDual ℂ A) ⁻¹'
        (TauCeti.stateSpace A).extremePoints ℝ)ᶜ = 0 :=
      (prob_compl_eq_zero_iff hGδ_meas).mpr hν'_ext
    change ν' {x : TauCeti.stateSpace A | x.1 ∉ (TauCeti.stateSpace A).extremePoints ℝ} = 0
    exact hcompl
  have hae_eq : ∀ᵐ α : NullMeasurableSpace (TauCeti.stateSpace A) ν' ∂ν'.completion,
      ψf α = α := by
    filter_upwards [hae_dil, hae_ext] with α hdil hext
    exact hpure α hext (ψf α) hdil
  refine Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_)
  have hint_eq :
      ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) ν', (ψf α).1 a ∂ν'.completion =
        ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) ν',
          (fun β : TauCeti.stateSpace A ↦ β.1 a) α ∂ν'.completion :=
    integral_congr_ae (hae_eq.mono fun α hα ↦ congrArg (fun x : TauCeti.stateSpace A ↦ x.1 a) hα)
  calc ψ.1 a
    _ = ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) ν', (ψf α).1 a ∂ν'.completion :=
        (hint a).symm
    _ = ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) ν',
          (fun β : TauCeti.stateSpace A ↦ β.1 a) α ∂ν'.completion := hint_eq
    _ = ∫ α : TauCeti.stateSpace A, α.1 a ∂ν' :=
        ProbabilityTheory.integral_completion_eq_of_aestronglyMeasurable ν'
          (continuous_stateSpace_eval a).aestronglyMeasurable
    _ = φ.1 a := by rw [← stateBarycenter_apply ν' a, hbary]

private lemma hasUTEP_of_unitaryEquiv
    {A H₁ H₂ : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {S : OperatorSubsystem A}
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hU : ∀ (a : A) (x : H₁), U (π₁ a x) = π₂ a (U x))
    (h1 : HasUTEP S π₁) :
    HasUTEP S π₂ := by
  let UCLM : H₁ →L[ℂ] H₂ := U.toContinuousLinearEquiv.toContinuousLinearMap
  let UinvCLM : H₂ →L[ℂ] H₁ := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUCLM_adj : UCLM.adjoint = UinvCLM := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    exact fun x y ↦ U.symm.inner_map_eq_flip x y
  have hUinv_comp : UinvCLM.comp UCLM = 1 := by ext x; simp [UCLM, UinvCLM]
  have hπ_conj : ∀ a : A, UinvCLM.comp ((π₂ a).comp UCLM) = π₁ a := fun a ↦ by
    ext x; simp [UCLM, UinvCLM, ← hU a x]
  intro Φ₂ hΦ₂1 hΦ₂_mem hΦ₂S a
  let Φ₁ : A →CP (H₁ →L[ℂ] H₁) :=
    CStarAlgebra.compressionCP Φ₂.stinespringRep.toNonUnitalStarAlgHom
      (Φ₂.stinespringOp.comp UCLM)
  have hΦ₁_apply : ∀ b : A, Φ₁ b = UinvCLM.comp ((Φ₂ b).comp UCLM) := fun b ↦ by
    rw [CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_comp, hUCLM_adj]
    change UinvCLM.comp ((Φ₂.stinespringOp.adjoint.comp
      ((Φ₂.stinespringRep b).comp Φ₂.stinespringOp)).comp UCLM) = _
    rw [Φ₂.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp b]
  have hΦ₁1 : Φ₁ 1 = 1 := by
    rw [hΦ₁_apply 1, hΦ₂1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hUinv_comp]
  have hΦ₁_mem : ∀ b : A, Φ₁ b ∈ π₁.toNonUnitalStarAlgHom.vonNeumannAlgebra := by
    intro b
    rw [← π₁.toNonUnitalStarAlgHom.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro T₁ hT₁
    let T₂ : H₂ →L[ℂ] H₂ := UCLM.comp (T₁.comp UinvCLM)
    have hT₂_comm : T₂ ∈ π₂.toNonUnitalStarAlgHom.vonNeumannAlgebra.commutant := by
      change T₂ ∈ π₂.toNonUnitalStarAlgHom.commutant
      rw [NonUnitalStarAlgHom.mem_commutant_iff]
      intro c
      have hc₁ : T₁ * π₁ c = π₁ c * T₁ := NonUnitalStarAlgHom.mem_commutant_iff.mp hT₁ c
      ext y
      have hy : T₁ (π₁ c (U.symm y)) = π₁ c (T₁ (U.symm y)) := DFunLike.congr_fun hc₁ (U.symm y)
      change U (T₁ (U.symm (π₂ c y))) = π₂ c (U (T₁ (U.symm y)))
      have hsymm : U.symm (π₂ c y) = π₁ c (U.symm y) := by
        apply U.injective
        rw [U.apply_symm_apply, hU c (U.symm y), U.apply_symm_apply]
      rw [hsymm, hy, hU c (T₁ (U.symm y))]
    have hΦT₂ : Φ₂ b * T₂ = T₂ * Φ₂ b :=
      VonNeumannAlgebra.mem_commutant_iff.mp hT₂_comm (Φ₂ b) (hΦ₂_mem b)
    ext x
    have hx := DFunLike.congr_fun hΦT₂ (U x)
    have hT₂Ux : T₂ (U x) = U (T₁ x) := by
      change U (T₁ (U.symm (U x))) = U (T₁ x)
      rw [U.symm_apply_apply]
    change Φ₂ b (T₂ (U x)) = T₂ (Φ₂ b (U x)) at hx
    rw [hT₂Ux] at hx
    have hx' := congrArg U.symm hx
    change U.symm (Φ₂ b (U (T₁ x))) = U.symm (U (T₁ (U.symm (Φ₂ b (U x))))) at hx'
    rw [U.symm_apply_apply] at hx'
    rw [hΦ₁_apply b]
    change T₁ (U.symm (Φ₂ b (U x))) = U.symm (Φ₂ b (U (T₁ x)))
    exact hx'.symm
  have hΦ₁S : ∀ s ∈ S, Φ₁ s = π₁ s := fun s hs ↦ by
    rw [hΦ₁_apply s, hΦ₂S s hs, hπ_conj s]
  have hΦ₁_eq : Φ₁ a = π₁ a := h1 Φ₁ hΦ₁1 hΦ₁_mem hΦ₁S a
  ext y
  have hy := DFunLike.congr_fun hΦ₁_eq (U.symm y)
  rw [hΦ₁_apply a] at hy
  change U.symm (Φ₂ a (U (U.symm y))) = π₁ a (U.symm y) at hy
  rw [U.apply_symm_apply] at hy
  have hy' := congrArg U hy
  rw [U.apply_symm_apply, hU a (U.symm y), U.apply_symm_apply] at hy'
  exact hy'

private lemma hasUTEP_of_denseRange.{u, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : OperatorSubsystem A}
    (hmaxSD : ∀ φ : TauCeti.stateSpace A, IsMaximal (StrongDilationLe S) φ)
    (hS : S.cstarClosure = ⊤)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ)) :
    HasUTEP S π := by
  by_cases hξ0 : ξ = 0
  · have hsub : Subsingleton H := by
      refine ⟨fun x y ↦ ?_⟩
      have hrange : (Set.range fun a : A ↦ π a ξ) ⊆ {0} := by
        rintro _ ⟨a, rfl⟩; simp [hξ0]
      have hcl : closure (Set.range fun a : A ↦ π a ξ) ⊆ {0} :=
        closure_minimal hrange isClosed_singleton
      have hx0 : x ∈ ({0} : Set H) := hcl (hcyc x)
      have hy0 : y ∈ ({0} : Set H) := hcl (hcyc y)
      rw [Set.mem_singleton_iff] at hx0 hy0
      exact hx0.trans hy0.symm
    intro Φ _ _ _ a
    exact Subsingleton.elim (Φ a) (π a)
  · let ξ₀ : H := ‖ξ‖⁻¹ • ξ
    have hξ₀_norm : ‖ξ₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ0)]
    have hcyc₀ : DenseRange (fun a : A ↦ π a ξ₀) := by
      intro y
      rw [Metric.mem_closure_range_iff]
      intro ε hε
      have hε' : 0 < ε * ‖ξ‖ := mul_pos hε (norm_pos_iff.mpr hξ0)
      obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp (hcyc (‖ξ‖ • y)) (ε * ‖ξ‖) hε'
      refine ⟨a, ?_⟩
      have heq : y - π a ξ₀ = ‖ξ‖⁻¹ • (‖ξ‖ • y - π a ξ) := by
        dsimp [ξ₀]
        rw [(π a).map_smul_of_tower ‖ξ‖⁻¹ ξ, smul_sub, smul_smul,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ0), one_smul]
      rw [dist_eq_norm, heq, norm_smul, norm_inv, norm_norm]
      rw [dist_eq_norm] at ha
      exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hξ0)).mpr (by simpa [mul_comm] using ha)
    let ω : A →ₚ[ℂ] ℂ :=
      PositiveLinearMap.mk₀
        { toFun := fun a ↦ ⟪ξ₀, π a ξ₀⟫_ℂ
          map_add' := fun a b ↦ by simp
          map_smul' := fun c a ↦ by simp }
        fun a ha ↦
          (ContinuousLinearMap.nonneg_iff_isPositive.mp (map_nonneg π ha)).inner_nonneg_right ξ₀
    have hω1 : ω 1 = 1 := by
      change ⟪ξ₀, π 1 ξ₀⟫_ℂ = 1
      simp [inner_self_eq_norm_sq_to_K, hξ₀_norm]
    have hφ_mem : ω.toWeakDual ∈ TauCeti.stateSpace A := by
      rw [TauCeti.mem_stateSpace_iff_map_one]
      exact ⟨fun a ha ↦ ω.map_nonneg ha, hω1⟩
    let φ : TauCeti.stateSpace A := ⟨ω.toWeakDual, hφ_mem⟩
    let ω' : A →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap φ.1 φ.2
    have hω_eq : ω' = ω := by ext a; rfl
    have hω_inner : ∀ a : A, ⟪ξ₀, π a ξ₀⟫_ℂ = ω' a := fun a ↦ by rw [hω_eq]; rfl
    let U : ω'.GNS ≃ₗᵢ[ℂ] H := ω'.gnsEquiv π.toNonUnitalStarAlgHom ξ₀ hcyc₀ hω_inner
    have hgns_utep : HasUTEP S (gnsRep φ.1 φ.2) :=
      (isMaximal_strongDilationLe_iff_hasUTEP hS φ).mp (hmaxSD φ)
    exact hasUTEP_of_unitaryEquiv U
      (fun a x ↦ ω'.gnsEquiv_intertwines_unital π ξ₀ hcyc₀ hω_inner a x) hgns_utep

private noncomputable def cyclicOrbitSubmodule
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H where
  carrier := Set.range (fun a : A ↦ π a ξ)
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c • a, by simp⟩

private noncomputable def cyclicSubspace
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H :=
  (cyclicOrbitSubmodule π ξ).topologicalClosure

private lemma self_mem_cyclicSubspace
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    ξ ∈ cyclicSubspace π ξ :=
  Submodule.le_topologicalClosure _ ⟨1, by simp⟩

private lemma isClosed_cyclicSubspace
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    IsClosed (cyclicSubspace π ξ : Set H) :=
  Submodule.isClosed_topologicalClosure _

private lemma map_mem_cyclicSubspace
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) {v : H} (hv : v ∈ cyclicSubspace π ξ) :
    π a v ∈ cyclicSubspace π ξ :=
  (Submodule.topologicalClosure_minimal
    (s := cyclicOrbitSubmodule π ξ)
    (t := (cyclicSubspace π ξ).comap (π a : H →ₗ[ℂ] H))
    (by
      rintro _ ⟨b, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨a * b, by simp⟩)
    ((isClosed_cyclicSubspace π ξ).preimage (π a).continuous)) hv

private lemma cyclicSubspace_orthogonal_of_mem_orthogonal
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {ξ η : H} (hη : η ∈ (cyclicSubspace π ξ)ᗮ) :
    cyclicSubspace π ξ ⟂ cyclicSubspace π η := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  have hle : cyclicSubspace π η ≤ (ℂ ∙ u)ᗮ := by
    refine Submodule.topologicalClosure_minimal (s := cyclicOrbitSubmodule π η) ?_
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨b, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp only
    have hstar : π (star b) u ∈ cyclicSubspace π ξ := map_mem_cyclicSubspace π ξ (star b) hu
    have hinner := (Submodule.mem_orthogonal _ _).mp hη (π (star b) u) hstar
    rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hinner, map_zero]
  exact (Submodule.mem_orthogonal _ _).mp (hle hv) u (Submodule.mem_span_singleton_self u)

private noncomputable def restrictRepOp
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H)
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K) (a : A) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨π a v.1, hK a v.2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add (π a) v₁.1 v₂.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (π a) c v.1) }
    ‖π a‖ fun v ↦ (π a).le_opNorm v.1

@[simp]
private lemma restrictRepOp_apply
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H)
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K) (a : A) (v : K) :
    ((restrictRepOp π K hK a v : K) : H) = π a v.1 := rfl

private noncomputable def restrictRep
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K) :
    A →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun := restrictRepOp π K hK
  map_one' := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by simp)
  map_mul' a b := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by simp)
  map_zero' := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by simp)
  map_add' a b := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by simp)
  commutes' c := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one])
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun v₁ v₂ ↦ ?_
    change ⟪π (star a) v₁.1, v₂.1⟫_ℂ = ⟪v₁.1, π a v₂.1⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma denseRange_restrictRep_cyclicSubspace
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    [CompleteSpace (cyclicSubspace π ξ)] :
    DenseRange (fun a : A ↦
      restrictRep π (cyclicSubspace π ξ) (fun b _ hv ↦ map_mem_cyclicSubspace π ξ b hv) a
        ⟨ξ, self_mem_cyclicSubspace π ξ⟩) := by
  intro v
  let hK : ∀ (b : A) {w : H}, w ∈ cyclicSubspace π ξ → π b w ∈ cyclicSubspace π ξ :=
    fun b _ hv ↦ map_mem_cyclicSubspace π ξ b hv
  let orb : Set (cyclicSubspace π ξ) :=
    Set.range fun a : A ↦ restrictRep π (cyclicSubspace π ξ) hK a ⟨ξ, self_mem_cyclicSubspace π ξ⟩
  have himg : (Subtype.val '' orb) = Set.range (fun a : A ↦ π a ξ) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, orb]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, rfl⟩, hx⟩
      exact ⟨a, hx⟩
    · rintro ⟨a, hx⟩
      exact ⟨restrictRep π (cyclicSubspace π ξ) hK a ⟨ξ, self_mem_cyclicSubspace π ξ⟩,
        ⟨a, rfl⟩, hx⟩
  have hmem : (v : H) ∈ closure (Subtype.val '' orb) := by
    rw [himg]
    exact v.2
  exact (Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image (s := orb)).symm ▸ hmem

private lemma hasUTEP_of_forall_cyclic.{u, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : OperatorSubsystem A}
    (hcyc_utep : ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (η : K),
      DenseRange (fun a : A ↦ ρ a η) → HasUTEP S ρ)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasUTEP S π := by
  classical
  let ℱ : Set (Set H) :=
    {S₀ : Set H | S₀.Pairwise (fun ξ₁ ξ₂ ↦ cyclicSubspace π ξ₁ ⟂ cyclicSubspace π ξ₂)}
  have hchain : ∀ C ⊆ ℱ, IsChain (· ⊆ ·) C → ∃ ub ∈ ℱ, ∀ S₀ ∈ C, S₀ ⊆ ub := by
    intro C hCF hC
    refine ⟨⋃₀ C, fun ξ₁ hξ₁ ξ₂ hξ₂ hne ↦ ?_, fun S₀ hS₀ ↦ Set.subset_sUnion_of_mem hS₀⟩
    obtain ⟨S₁, hS₁C, hξ₁S₁⟩ := Set.mem_sUnion.mp hξ₁
    obtain ⟨S₂, hS₂C, hξ₂S₂⟩ := Set.mem_sUnion.mp hξ₂
    rcases hC.total hS₁C hS₂C with h12 | h21
    · exact hCF hS₂C (h12 hξ₁S₁) hξ₂S₂ hne
    · exact hCF hS₁C hξ₁S₁ (h21 hξ₂S₂) hne
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ := zorn_subset ℱ hchain
  let F : M₀ → Submodule ℂ H := fun i ↦ cyclicSubspace π i.1
  have _ : ∀ i : M₀, CompleteSpace (F i) := fun i ↦
    (isClosed_cyclicSubspace π i.1).completeSpace_coe
  have hOrth : OrthogonalFamily ℂ (fun i : M₀ ↦ F i) (fun i : M₀ ↦ (F i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun i j hij ↦ hM₀_mem i.2 j.2 (fun h ↦ hij (Subtype.ext h))
  let W : Submodule ℂ H := (⨆ i : M₀, F i).topologicalClosure
  have hW_closed : IsClosed (W : Set H) := Submodule.isClosed_topologicalClosure _
  have _ : CompleteSpace W := hW_closed.completeSpace_coe
  have hW_top : ⊤ ≤ W := by
    intro η _
    by_contra hηW
    let ξ : H := η - W.starProjection η
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      have heq : η = W.starProjection η := sub_eq_zero.mp h0
      rw [heq] at hηW
      exact hηW (W.starProjection_apply_mem η)
    have hξ_orth : ξ ∈ Wᗮ := W.sub_starProjection_mem_orthogonal η
    have hξ_not_mem : ξ ∉ M₀ := by
      intro hξM
      have hξW : ξ ∈ W := Submodule.le_topologicalClosure _
        ((le_iSup F ⟨ξ, hξM⟩) (self_mem_cyclicSubspace π ξ))
      exact hξ_ne (inner_self_eq_zero.mp ((Submodule.mem_orthogonal W ξ).mp hξ_orth ξ hξW))
    have hξ_pair : ∀ x ∈ M₀, cyclicSubspace π x ⟂ cyclicSubspace π ξ := by
      intro x hxM
      have hxW : cyclicSubspace π x ≤ W :=
        (le_iSup F ⟨x, hxM⟩).trans (Submodule.le_topologicalClosure _)
      exact cyclicSubspace_orthogonal_of_mem_orthogonal π (Submodule.orthogonal_le hxW hξ_orth)
    have hins_mem : insert ξ M₀ ∈ ℱ :=
      hM₀_mem.insert fun x hxM _ ↦ ⟨(hξ_pair x hxM).symm, hξ_pair x hxM⟩
    exact hξ_not_mem (hM₀_max hins_mem (Set.subset_insert ξ M₀) (Set.mem_insert ξ M₀))
  have hSum : IsHilbertSum ℂ (fun i : M₀ ↦ F i) (fun i : M₀ ↦ (F i).subtypeₗᵢ) :=
    IsHilbertSum.mkInternal (F := F) hOrth hW_top
  let U : H ≃ₗᵢ[ℂ] lp (fun i : M₀ ↦ F i) 2 := hSum.linearIsometryEquiv
  let π_sub : ∀ i : M₀, A →⋆ₐ[ℂ] (F i →L[ℂ] F i) := fun i ↦
    restrictRep π (F i) (fun a _ hv ↦ map_mem_cyclicSubspace π i.1 a hv)
  have hU_int : ∀ (a : A) (x : H),
      U (π a x) = VonNeumannAlgebra.directSumRep π_sub a (U x) := by
    intro a x
    apply U.symm.injective
    rw [U.symm_apply_apply]
    let w := U x
    have hhas : HasSum (fun i : M₀ ↦ (F i).subtypeₗᵢ (w i)) x := by
      have hw := hSum.hasSum_linearIsometryEquiv_symm w
      rwa [show U.symm w = x from U.symm_apply_apply x] at hw
    have hhas_map : HasSum (fun i : M₀ ↦ π a ((F i).subtypeₗᵢ (w i))) (π a x) :=
      hhas.map (π a) (π a).continuous
    have hhas_rhs :
        HasSum (fun i : M₀ ↦ (F i).subtypeₗᵢ ((VonNeumannAlgebra.directSumRep π_sub a w) i))
          (U.symm (VonNeumannAlgebra.directSumRep π_sub a w)) :=
      hSum.hasSum_linearIsometryEquiv_symm (VonNeumannAlgebra.directSumRep π_sub a w)
    have hterm : (fun i : M₀ ↦ π a ((F i).subtypeₗᵢ (w i))) =
        fun i : M₀ ↦ (F i).subtypeₗᵢ ((VonNeumannAlgebra.directSumRep π_sub a w) i) := by
      ext i
      rw [VonNeumannAlgebra.directSumRep_apply_apply π_sub a w i]
      rfl
    rw [hterm] at hhas_map
    exact hhas_map.unique hhas_rhs
  have hds_utep : HasUTEP S (VonNeumannAlgebra.directSumRep π_sub) :=
    (hasUTEP_directSumRep_iff S π_sub).mpr fun i ↦
      hcyc_utep (F i) (π_sub i) ⟨i.1, self_mem_cyclicSubspace π i.1⟩
        (denseRange_restrictRep_cyclicSubspace π i.1)
  exact hasUTEP_of_unitaryEquiv U.symm (fun a w ↦ by
    apply U.injective
    rw [U.apply_symm_apply, hU_int a (U.symm w), U.apply_symm_apply]) hds_utep

/-- **Clouâtre–Thompson rigidity (arbitrary target Hilbert-space universe)**: if `A` is separable,
`S.cstarClosure = ⊤`, and every irreducible unital $\star$-representation of `A` on `Type u` is a
boundary representation for `S`, then every unital $\star$-representation of `A` on `Type v` has
the unique tight extension property `HasUTEP S`. -/
theorem forall_isIrreducible_isBoundaryRep_imp_forall_hasUTEP.{u, v}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤)
    (hbound : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible → IsBoundaryRep S π) :
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUTEP S π := by
  have hpure : ∀ α : TauCeti.stateSpace A,
      α.1 ∈ Set.extremePoints ℝ (TauCeti.stateSpace A) → IsMaximal (DilationLe S) α := by
    intro α hα
    have hirr : (gnsRep α.1 α.2).IsIrreducible :=
      (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible α.2).mp hα
    have huep : HasUEP S (gnsRep α.1 α.2) :=
      (isBoundaryRep_iff.mp (hbound (gnsSpace α.1 α.2) (gnsRep α.1 α.2) hirr)).2
    exact (isMaximal_dilationLe_iff_hasUEP hS α).mpr huep
  have hmaxSD : ∀ φ : TauCeti.stateSpace A, IsMaximal (StrongDilationLe S) φ := fun φ ↦
    isMaximal_integralSubdivisionLe_imp_isMaximal_strongDilationLe
      (forall_pure_isMaximal_dilationLe_imp_forall_isMaximal_integralSubdivisionLe S hpure φ)
  intro H _ _ _ π
  exact hasUTEP_of_forall_cyclic (fun K _ _ _ ρ η hcyc ↦
    hasUTEP_of_denseRange hmaxSD hS ρ η hcyc) π

/-- **Clouâtre–Thompson rigidity equivalence**: when `A` is separable and `S.cstarClosure = ⊤`,
every irreducible representation of `A` is a boundary representation for `S` if and only if every
representation of `A` has the unique tight extension property `HasUTEP S`. -/
theorem forall_isIrreducible_isBoundaryRep_iff_forall_hasUTEP.{u}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤) :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible → IsBoundaryRep S π) ↔
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUTEP S π) :=
  ⟨fun h H _ _ _ π ↦ forall_isIrreducible_isBoundaryRep_imp_forall_hasUTEP.{u, u} hS h H π,
    fun h H _ _ _ π hirr ↦ ⟨hirr, (hasUTEP_iff_hasUEP_of_isIrreducible hirr).mp (h H π)⟩⟩

end ChoquetPassageAndRigidity

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on `CStarMatrix (Fin 2) (Fin 2) ℂ` and the $2 \times 2$ Toeplitz
operator subsystem `OperatorSubsystem.toeplitzFinTwo`: the $(0, 0)$ coordinate state `φ₀` is a
pure state that is maximal in `IntegralSubdivisionLe OperatorSubsystem.toeplitzFinTwo`. -/
theorem exists_toeplitzFinTwo_integralSubdivision_witness :
    ∃ (φ₀ : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (hφ₀ : φ₀ ∈ TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)),
      (∀ M : CStarMatrix (Fin 2) (Fin 2) ℂ, φ₀ M = M 0 0) ∧
      φ₀ ∈ Set.extremePoints ℝ (TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
      IsMaximal (IntegralSubdivisionLe OperatorSubsystem.toeplitzFinTwo) ⟨φ₀, hφ₀⟩ := by
  obtain ⟨φ₀, hφ₀, heval, hpure, hmaxD, _, _⟩ := exists_toeplitzFinTwo_boundaryRep_witness
  refine ⟨φ₀, hφ₀, heval, hpure, fun ψ hISD ↦ ?_⟩
  exact hmaxD ψ (integralSubdivisionLe_imp_dilationLe hISD)

end NonVacuityWitness

end Papers.arxiv_2608_17868
