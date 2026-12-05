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

public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Papers.arxiv_2608_17868.DilationOrder
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Probability.Martingale.PartitionDisintegration

/-!
# State Space Borel Structure, Barycenters, and Integral Subdivision Relation

This module formalizes the Borel measurable structure and second-countability of the weak-$\ast$
state space for separable $C^*$-algebras, barycenters of finite Borel measures on the state space,
and the integral subdivision relation $\preceq_{\mathrm{ISD}}$ from Section 4 of Hridoyananda
Saikia, "Choquet-Type Relations and a State Space Level Amendment of Arveson's Hyperrigidity
Conjecture" (`arXiv:2608.17868`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_17868.stateSpaceBorel`,
  `Papers.arxiv_2608_17868.borelSpace_stateSpaceBorel`,
  `Papers.arxiv_2608_17868.secondCountableTopology_stateSpace`: Borel measurable structure and
  second-countability of `TauCeti.stateSpace A` for separable `A`.
- `Papers.arxiv_2608_17868.stateBarycenterStrongDual`,
  `Papers.arxiv_2608_17868.stateBarycenter`,
  `Papers.arxiv_2608_17868.stateBarycenter_def`,
  `Papers.arxiv_2608_17868.stateBarycenter_apply`,
  `Papers.arxiv_2608_17868.stateBarycenter_mem_stateSpace`,
  `Papers.arxiv_2608_17868.stateBarycenter_dirac`: barycenters of finite and probability Borel
  measures on `TauCeti.stateSpace A`.
- `Papers.arxiv_2608_17868.IntegralSubdivisionLe`,
  `Papers.arxiv_2608_17868.integralSubdivisionLe_def`,
  `Papers.arxiv_2608_17868.integralSubdivisionLe_refl`,
  `Papers.arxiv_2608_17868.integralSubdivisionLe_imp_dilationLe`,
  `Papers.arxiv_2608_17868.integralSubdivisionLe_antisymm`: the integral subdivision relation
  $\preceq_{\mathrm{ISD}}$ on `TauCeti.stateSpace A`, reflexivity, domination of `DilationLe`,
  and antisymmetry when `S.cstarClosure = ⊤`.

## Source correspondence

- `main.tex`:
  - State space Borel/second-countable setup and barycenter: `stateSpaceBorel`,
    `borelSpace_stateSpaceBorel`, `secondCountableTopology_stateSpace`,
    `stateBarycenterStrongDual`, `stateBarycenter`, `stateBarycenter_def`,
    `stateBarycenter_apply`, `stateBarycenter_mem_stateSpace`, `stateBarycenter_dirac`.
  - Definition (Integral subdivision relation): `IntegralSubdivisionLe`,
    `integralSubdivisionLe_def`, `integralSubdivisionLe_refl`,
    `integralSubdivisionLe_imp_dilationLe`, `integralSubdivisionLe_antisymm`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory MeasurableSpace Set TopologicalSpace
open scoped CStarAlgebra ComplexOrder Topology

namespace Papers.arxiv_2608_17868

/-! ### Borel Structure and Second-Countability of the State Space -/

section StateSpaceTopologyAndBorel

/-- Explicit Borel measurable space structure on `TauCeti.stateSpace A`. -/
@[expose, instance_reducible]
noncomputable def stateSpaceBorel (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    MeasurableSpace (TauCeti.stateSpace A) :=
  borel _

/-- The measurable space `stateSpaceBorel A` is a Borel space. -/
theorem borelSpace_stateSpaceBorel (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    @BorelSpace (TauCeti.stateSpace A) _ (stateSpaceBorel A) :=
  @BorelSpace.mk (TauCeti.stateSpace A) _ (stateSpaceBorel A) rfl

/-- When `A` is separable, the weak-$\ast$ state space `TauCeti.stateSpace A` is
second-countable. -/
theorem secondCountableTopology_stateSpace
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A] :
    SecondCountableTopology (TauCeti.stateSpace A) := by
  have _ : CompactSpace (TauCeti.stateSpace A) :=
    isCompact_iff_compactSpace.mp TauCeti.isCompact_stateSpace
  let d : ℕ → A := TopologicalSpace.denseSeq A
  let f : TauCeti.stateSpace A → (ℕ → ℂ) := fun α n ↦ α.1 (d n)
  have hf_cont : Continuous f :=
    continuous_pi fun n ↦ (WeakDual.eval_continuous (d n)).comp continuous_subtype_val
  have hf_inj : Function.Injective f := by
    intro α β hαβ
    have heq : (WeakDual.toStrongDual α.1 : A → ℂ) = WeakDual.toStrongDual β.1 := by
      refine (TopologicalSpace.denseRange_denseSeq A).equalizer
        (WeakDual.toStrongDual α.1).continuous (WeakDual.toStrongDual β.1).continuous ?_
      ext n
      exact congrFun hαβ n
    exact Subtype.ext (DFunLike.ext _ _ fun a ↦ congrFun heq a)
  exact (hf_cont.isClosedEmbedding hf_inj).isEmbedding.secondCountableTopology

end StateSpaceTopologyAndBorel

/-! ### Barycenters of Borel Measures on the State Space -/

section Barycenter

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

/-- Continuous linear functional `a ↦ ∫ α : TauCeti.stateSpace A, α.1 a ∂μ` associated with
a finite Borel measure `μ` on `TauCeti.stateSpace A`. -/
@[expose]
noncomputable def stateBarycenterStrongDual
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A)) [IsFiniteMeasure μ] :
    StrongDual ℂ A :=
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  LinearMap.mkContinuous
    { toFun := fun a : A ↦ ∫ α : TauCeti.stateSpace A, α.1 a ∂μ
      map_add' := fun a b ↦ by
        simp only [map_add]
        exact integral_add (integrable_stateSpace_eval μ a) (integrable_stateSpace_eval μ b)
      map_smul' := fun c a ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c (fun α : TauCeti.stateSpace A ↦ α.1 a) }
    (μ.real Set.univ)
    fun a ↦ by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun α ↦ TauCeti.norm_apply_le_of_mem_stateSpace α.2 a)

/-- Evaluation formula for `stateBarycenterStrongDual`. -/
@[simp, grind =]
theorem stateBarycenterStrongDual_apply
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A)) [IsFiniteMeasure μ] (a : A) :
    stateBarycenterStrongDual μ a = ∫ α : TauCeti.stateSpace A, α.1 a ∂μ :=
  rfl

/-- The **barycenter** `stateBarycenter μ : WeakDual ℂ A` of a finite Borel measure `μ` on
`TauCeti.stateSpace A`, sending `a : A` to `∫ α : TauCeti.stateSpace A, α.1 a ∂μ`. -/
@[expose]
noncomputable def stateBarycenter
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A)) [IsFiniteMeasure μ] :
    WeakDual ℂ A :=
  StrongDual.toWeakDual (stateBarycenterStrongDual μ)

/-- Definitional unfolding of `stateBarycenter`. -/
theorem stateBarycenter_def
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A)) [IsFiniteMeasure μ] :
    stateBarycenter μ = StrongDual.toWeakDual (stateBarycenterStrongDual μ) :=
  rfl

/-- Pointwise evaluation formula for `stateBarycenter`. -/
@[simp, grind =]
theorem stateBarycenter_apply
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A)) [IsFiniteMeasure μ] (a : A) :
    stateBarycenter μ a = ∫ α : TauCeti.stateSpace A, α.1 a ∂μ :=
  rfl

/-- The barycenter of a Borel probability measure on `TauCeti.stateSpace A` belongs to
`TauCeti.stateSpace A`. -/
theorem stateBarycenter_mem_stateSpace
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (μ : @Measure (TauCeti.stateSpace A) (stateSpaceBorel A)) [IsProbabilityMeasure μ] :
    stateBarycenter μ ∈ TauCeti.stateSpace A := by
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · rw [stateBarycenter_apply, Complex.nonneg_iff]
    have hint := integrable_stateSpace_eval μ a
    have hre : 0 ≤ (∫ α : TauCeti.stateSpace A, α.1 a ∂μ).re := by
      rw [← RCLike.re_eq_complex_re, ← integral_re hint]
      exact integral_nonneg fun α ↦
        (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace α.2 ha)).1
    have him : 0 = (∫ α : TauCeti.stateSpace A, α.1 a ∂μ).im := by
      rw [← RCLike.im_eq_complex_im, ← integral_im hint]
      symm
      exact integral_eq_zero_of_ae (Eventually.of_forall fun α ↦
        (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace α.2 ha)).2.symm)
    exact ⟨hre, him⟩
  · rw [stateBarycenter_apply]
    have h1 : (fun α : TauCeti.stateSpace A ↦ α.1 (1 : A)) = fun _ ↦ (1 : ℂ) :=
      funext fun α ↦ TauCeti.map_one_of_mem_stateSpace α.2
    rw [h1, integral_const, probReal_univ, one_smul]

/-- The barycenter of the Dirac measure at `φ` is `φ.1`. -/
@[simp]
theorem stateBarycenter_dirac
    {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (φ : TauCeti.stateSpace A) :
    stateBarycenter (@Measure.dirac (TauCeti.stateSpace A) (stateSpaceBorel A) φ) = φ.1 := by
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  have _ : BorelSpace (TauCeti.stateSpace A) := borelSpace_stateSpaceBorel A
  refine DFunLike.ext _ _ fun a ↦ ?_
  rw [stateBarycenter_apply]
  exact integral_dirac' (fun α : TauCeti.stateSpace A ↦ α.1 a) φ
    (continuous_stateSpace_eval a).stronglyMeasurable

end Barycenter

/-! ### Integral Subdivision Relation -/

section IntegralSubdivisionDefs

/-- The **integral subdivision relation** `IntegralSubdivisionLe S φ ψ` on
`TauCeti.stateSpace A` relative to an operator subsystem `S : OperatorSubsystem A`: for every
Borel probability measure `μ` on `TauCeti.stateSpace A` with barycenter `φ.1`, there exists a
`μ.completion`-measurable field of states `ψf : TauCeti.stateSpace A → TauCeti.stateSpace A`
such that `DilationLe S α (ψf α)` holds `μ.completion`-a.e. and
`∫ α, (ψf α).1 a ∂μ.completion = ψ.1 a` for all `a : A`. -/
@[expose]
def IntegralSubdivisionLe
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ ψ : TauCeti.stateSpace A) : Prop :=
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  ∀ (μ : Measure (TauCeti.stateSpace A)) [IsProbabilityMeasure μ],
    stateBarycenter μ = φ.1 →
    ∃ ψf : TauCeti.stateSpace A → TauCeti.stateSpace A,
      (∀ a : A, @Measurable (NullMeasurableSpace (TauCeti.stateSpace A) μ) ℂ _ _
        (fun α : NullMeasurableSpace (TauCeti.stateSpace A) μ ↦ (ψf α).1 a)) ∧
      (∀ᵐ α : NullMeasurableSpace (TauCeti.stateSpace A) μ ∂μ.completion,
        DilationLe S α (ψf α)) ∧
      ∀ a : A, ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) μ,
        (ψf α).1 a ∂μ.completion = ψ.1 a

/-- Definitional unfolding of `IntegralSubdivisionLe`. -/
theorem integralSubdivisionLe_def
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ ψ : TauCeti.stateSpace A) :
    IntegralSubdivisionLe S φ ψ =
      (let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
      ∀ (μ : Measure (TauCeti.stateSpace A)) [IsProbabilityMeasure μ],
        stateBarycenter μ = φ.1 →
        ∃ ψf : TauCeti.stateSpace A → TauCeti.stateSpace A,
          (∀ a : A, @Measurable (NullMeasurableSpace (TauCeti.stateSpace A) μ) ℂ _ _
            (fun α : NullMeasurableSpace (TauCeti.stateSpace A) μ ↦ (ψf α).1 a)) ∧
          (∀ᵐ α : NullMeasurableSpace (TauCeti.stateSpace A) μ ∂μ.completion,
            DilationLe S α (ψf α)) ∧
          ∀ a : A, ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) μ,
            (ψf α).1 a ∂μ.completion = ψ.1 a) :=
  rfl

/-- **Reflexivity of the integral subdivision relation**: `IntegralSubdivisionLe S φ φ` for every
state `φ : TauCeti.stateSpace A`. -/
theorem integralSubdivisionLe_refl
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ : TauCeti.stateSpace A) :
    IntegralSubdivisionLe S φ φ := by
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  have _ : BorelSpace (TauCeti.stateSpace A) := borelSpace_stateSpaceBorel A
  intro μ _ hbary
  refine ⟨fun α ↦ α,
    fun a ↦ (continuous_stateSpace_eval a).measurable.nullMeasurable.measurable',
    Eventually.of_forall fun α ↦ dilationLe_refl S α, fun a ↦ ?_⟩
  change ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) μ,
    (fun β : TauCeti.stateSpace A ↦ β.1 a) α ∂μ.completion = φ.1 a
  rw [ProbabilityTheory.integral_completion_eq_of_aestronglyMeasurable μ
    (continuous_stateSpace_eval a).aestronglyMeasurable]
  exact DFunLike.congr_fun hbary a

/-- **Integral subdivision implies dilation**: `IntegralSubdivisionLe S φ ψ → DilationLe S φ ψ`. -/
theorem integralSubdivisionLe_imp_dilationLe
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A}
    (h : IntegralSubdivisionLe S φ ψ) :
    DilationLe S φ ψ := by
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  have _ : BorelSpace (TauCeti.stateSpace A) := borelSpace_stateSpaceBorel A
  obtain ⟨ψf, -, hae, hint⟩ := h (Measure.dirac φ) (stateBarycenter_dirac φ)
  have hdil : DilationLe S φ (ψf φ) := by
    by_contra hnot
    have hsub : ({φ} : Set (TauCeti.stateSpace A)) ⊆
        {α : TauCeti.stateSpace A | ¬ DilationLe S α (ψf α)} :=
      Set.singleton_subset_iff.mpr hnot
    have hle : Measure.dirac φ {φ} ≤ 0 := (measure_mono hsub).trans (ae_iff.mp hae).le
    simp at hle
  have hcompl : (Measure.dirac φ).completion ({φ}ᶜ : Set (TauCeti.stateSpace A)) = 0 := by
    rw [Measure.completion_apply]
    simp
  have hae_eq : ∀ᵐ α : NullMeasurableSpace (TauCeti.stateSpace A) (Measure.dirac φ)
      ∂(Measure.dirac φ).completion, α = φ := by
    rw [ae_iff]
    exact hcompl
  have huniv : (Measure.dirac φ).completion
      (Set.univ : Set (NullMeasurableSpace (TauCeti.stateSpace A) (Measure.dirac φ))) = 1 := by
    change (Measure.dirac φ).completion (Set.univ : Set (TauCeti.stateSpace A)) = 1
    rw [Measure.completion_apply, measure_univ]
  have hψ_eq : ψf φ = ψ := by
    refine Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_)
    have hint_const : ∫ α : NullMeasurableSpace (TauCeti.stateSpace A) (Measure.dirac φ),
        (ψf α).1 a ∂(Measure.dirac φ).completion = (ψf φ).1 a := by
      have hae_fun :
          (fun α : NullMeasurableSpace (TauCeti.stateSpace A) (Measure.dirac φ) ↦ (ψf α).1 a) =ᵐ[
            (Measure.dirac φ).completion]
          fun _ ↦ (ψf φ).1 a :=
        hae_eq.mono fun α hα ↦ by simp [hα]
      rw [integral_congr_ae hae_fun, integral_const, measureReal_def, huniv, ENNReal.toReal_one,
        one_smul]
    exact hint_const.symm.trans (hint a)
  exact hψ_eq ▸ hdil

/-- **Antisymmetry of the integral subdivision relation**: when `S.cstarClosure = ⊤`,
`IntegralSubdivisionLe S φ ψ` and `IntegralSubdivisionLe S ψ φ` imply `φ = ψ`. -/
theorem integralSubdivisionLe_antisymm
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤) {φ ψ : TauCeti.stateSpace A}
    (hφψ : IntegralSubdivisionLe S φ ψ) (hψφ : IntegralSubdivisionLe S ψ φ) :
    φ = ψ :=
  dilationLe_antisymm hS (integralSubdivisionLe_imp_dilationLe hφψ)
    (integralSubdivisionLe_imp_dilationLe hψφ)

end IntegralSubdivisionDefs

end Papers.arxiv_2608_17868
