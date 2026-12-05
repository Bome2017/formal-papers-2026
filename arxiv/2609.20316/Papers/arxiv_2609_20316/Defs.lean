module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamila Malagoda Gamage, "Continuous Dual
   Maximizers for Fixed-Reference Entropy-Regularized Wasserstein Barycenters",
   arXiv:2609.20316, https://arxiv.org/abs/2609.20316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.AdmissiblePotentials.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Definitions for Fixed-Reference Entropy-Regularized Wasserstein Barycenters

Core definitions, operators, and equational API for fixed-reference entropy-regularized
Wasserstein barycenters on compact metric spaces with continuous costs, instantiated from
`PaperLib.MeasureTheory.Measure.AdmissiblePotentials.Basic`.

## Main declarations

- `isFullSupport`, `refProd`, `couplingSet`, `IsFeasiblePlan`
- `primalTerm`, `primalObj`, `ebcValue`, `IsOptimalPlan`, `IsBarycenter`
- `AdmissiblePotentials`, `dualFunctional`, `IsContinuousDualMaximizer`
- `softMax`, `sourceTransform`, `reverseTransform`, `targetTransform`
- `omegaX`, `omegaY`, `gibbsExponent`, `gibbsDensity`, `gibbsMeasure`, `targetMarginalIntegral`

## Source correspondence

- `entropy_regularized_barycenter.tex` (`arXiv:2609.20316`),
  Sections 2--5 (`def:ebc`, `eq:ebc-primal`, `eq:dual-functional`, `eq:target-modulus`,
  `eq:gibbs-plan`, `eq:barycenter-density`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20316

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

section Setting

/-- A Borel probability measure has full support when its topological support is the whole
space. -/
abbrev isFullSupport {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (μ : ProbabilityMeasure Z) : Prop :=
  ProbabilityMeasure.IsFullSupport μ

theorem isFullSupport_def {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (μ : ProbabilityMeasure Z) :
    isFullSupport μ = ((μ : Measure Z).support = univ) :=
  ProbabilityMeasure.isFullSupport_def μ

/-- A full-support probability measure assigns positive mass to every nonempty open set. -/
theorem isOpenPosMeasure_of_isFullSupport {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {μ : ProbabilityMeasure Z} (hμ : isFullSupport μ) :
    (μ : Measure Z).IsOpenPosMeasure :=
  ProbabilityMeasure.isOpenPosMeasure_of_isFullSupport hμ

/-- Product reference probability measure `μ ⊗ η` on `A × B`. -/
noncomputable abbrev refProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (η : ProbabilityMeasure B) : ProbabilityMeasure (A × B) :=
  μ.prod η

theorem coe_refProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (η : ProbabilityMeasure B) :
    ((refProd μ η : ProbabilityMeasure (A × B)) : Measure (A × B)) =
      (μ : Measure A).prod (η : Measure B) :=
  ProbabilityMeasure.toMeasure_prod μ η

/-- The set `Π(μ, ν)` of transport plans with first marginal `μ` and second marginal `ν`. -/
abbrev couplingSet {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) : Set (ProbabilityMeasure (A × B)) :=
  MeasureTheory.couplingSet μ ν

theorem mem_couplingSet_iff {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : ProbabilityMeasure A} {ν : ProbabilityMeasure B} {γ : ProbabilityMeasure (A × B)} :
    γ ∈ couplingSet μ ν ↔
      TauCeti.IsCoupling (γ : Measure (A × B)) (μ : Measure A) (ν : Measure B) :=
  MeasureTheory.mem_couplingSet_iff

/-- A tuple of plans `(γ₁, …, γₚ)` is primal feasible when each `γᵢ` has first marginal `νᵢ`
and all `γᵢ` share a common second marginal `μ ∈ 𝒫(Y)`. -/
abbrev IsFeasiblePlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    (ν : ∀ i, ProbabilityMeasure (X i)) (γ : ∀ i, ProbabilityMeasure (X i × Y)) : Prop :=
  MeasureTheory.IsFeasibleBarycenterPlan ν γ

theorem isFeasiblePlan_def {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    (ν : ∀ i, ProbabilityMeasure (X i)) (γ : ∀ i, ProbabilityMeasure (X i × Y)) :
    IsFeasiblePlan ν γ = ∃ μ : ProbabilityMeasure Y, ∀ i, γ i ∈ couplingSet (ν i) μ :=
  MeasureTheory.isFeasibleBarycenterPlan_def ν γ

theorem IsFeasiblePlan.fst_eq {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    {ν : ∀ i, ProbabilityMeasure (X i)} {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hγ : IsFeasiblePlan ν γ) (i : Fin p) :
    (γ i : Measure (X i × Y)).fst = (ν i : Measure (X i)) :=
  MeasureTheory.IsFeasibleBarycenterPlan.fst_eq hγ i

theorem IsFeasiblePlan.snd_eq_snd {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    {ν : ∀ i, ProbabilityMeasure (X i)} {γ : ∀ i, ProbabilityMeasure (X i × Y)}
    (hγ : IsFeasiblePlan ν γ) (i j : Fin p) :
    (γ i : Measure (X i × Y)).snd = (γ j : Measure (X j × Y)).snd :=
  MeasureTheory.IsFeasibleBarycenterPlan.snd_eq_snd hγ i j

/-- The product tuple `(νᵢ ⊗ η)ᵢ` is primal feasible with common second marginal `η`. -/
theorem refProd_isFeasiblePlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) :
    IsFeasiblePlan ν (fun i ↦ refProd (ν i) η) :=
  MeasureTheory.prod_isFeasibleBarycenterPlan ν η

end Setting

section Primal

/-- Single-marginal regularized transport cost `∫ c dγ + ε KL(γ | ξ)` in `EReal`. -/
noncomputable abbrev primalTerm {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    (c : C(A × B, ℝ)) (ε : ℝ) (ξ γ : ProbabilityMeasure (A × B)) : EReal :=
  MeasureTheory.entropicPrimalTerm c ε ξ γ

theorem primalTerm_def {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    (c : C(A × B, ℝ)) (ε : ℝ) (ξ γ : ProbabilityMeasure (A × B)) :
    primalTerm c ε ξ γ =
      ((∫ z, c z ∂(γ : Measure (A × B)) : ℝ) : EReal) +
        (ε : EReal) *
          (InformationTheory.klDiv (γ : Measure (A × B)) (ξ : Measure (A × B)) : EReal) :=
  MeasureTheory.entropicPrimalTerm_def c ε ξ γ

/-- The primal barycenter objective `ℱ_ε(γ)` on tuples of transport plans. -/
noncomputable abbrev primalObj {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (γ : ∀ i, ProbabilityMeasure (X i × Y)) : EReal :=
  MeasureTheory.entropicBarycenterObj c lam ε ν η γ

theorem primalObj_def {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (γ : ∀ i, ProbabilityMeasure (X i × Y)) :
    primalObj c lam ε ν η γ =
      ∑ i, (lam i : EReal) * primalTerm (c i) ε (refProd (ν i) η) (γ i) :=
  MeasureTheory.entropicBarycenterObj_def c lam ε ν η γ

/-- Fixed-reference entropy-regularized Wasserstein barycenter value `EBC_{ε,η}(ν₁, …, νₚ)`. -/
noncomputable abbrev ebcValue {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) : EReal :=
  MeasureTheory.entropicBarycenterValue c lam ε ν η

theorem ebcValue_def {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y) :
    ebcValue c lam ε ν η = sInf (primalObj c lam ε ν η '' {γ | IsFeasiblePlan ν γ}) :=
  MeasureTheory.entropicBarycenterValue_def c lam ε ν η

theorem ebcValue_le_primalObj {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    {γ : ∀ i, ProbabilityMeasure (X i × Y)} (hγ : IsFeasiblePlan ν γ) :
    ebcValue c lam ε ν η ≤ primalObj c lam ε ν η γ :=
  MeasureTheory.entropicBarycenterValue_le_obj c lam ε ν η hγ

/-- A primal feasible tuple is optimal when its objective equals `ebcValue`. -/
abbrev IsOptimalPlan {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (γ : ∀ i, ProbabilityMeasure (X i × Y)) : Prop :=
  MeasureTheory.IsOptimalBarycenterPlan c lam ε ν η γ

theorem isOptimalPlan_def {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (γ : ∀ i, ProbabilityMeasure (X i × Y)) :
    IsOptimalPlan c lam ε ν η γ =
      (IsFeasiblePlan ν γ ∧ primalObj c lam ε ν η γ = ebcValue c lam ε ν η) :=
  MeasureTheory.isOptimalBarycenterPlan_def c lam ε ν η γ

/-- A probability measure `μ ∈ 𝒫(Y)` is a fixed-reference entropy-regularized barycenter when it
is the common second marginal of an optimal tuple of transport plans. -/
abbrev IsBarycenter {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (μ : ProbabilityMeasure Y) : Prop :=
  MeasureTheory.IsEntropicBarycenter c lam ε ν η μ

theorem isBarycenter_def {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (μ : ProbabilityMeasure Y) :
    IsBarycenter c lam ε ν η μ =
      ∃ γ, IsOptimalPlan c lam ε ν η γ ∧ ∀ i, γ i ∈ couplingSet (ν i) μ :=
  MeasureTheory.isEntropicBarycenter_def c lam ε ν η μ

end Primal

section Dual

/-- The class `𝒜_C` of admissible continuous potential families `(φ, ψ)` satisfying the
weighted zero-sum condition `∑ i, lam i * ψ i y = 0` for all `y ∈ Y`. -/
abbrev AdmissiblePotentials {p : ℕ} (X : Fin p → Type*) (Y : Type*)
    [∀ _i, TopologicalSpace (X _i)] [TopologicalSpace Y] (lam : Fin p → ℝ) :=
  MeasureTheory.AdmissiblePotentials X Y lam

/-- Extensionality for `AdmissiblePotentials`. -/
theorem AdmissiblePotentials.ext {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ _i, TopologicalSpace (X _i)] [TopologicalSpace Y] {lam : Fin p → ℝ}
    {pot₁ pot₂ : AdmissiblePotentials X Y lam}
    (hphi : pot₁.phi = pot₂.phi) (hpsi : pot₁.psi = pot₂.psi) :
    pot₁ = pot₂ :=
  MeasureTheory.AdmissiblePotentials.ext hphi hpsi

/-- The dual functional `J_ε(φ, ψ)` on `𝒜_C`. -/
noncomputable abbrev dualFunctional {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) : ℝ :=
  MeasureTheory.entropicBarycenterDual c lam ε ν η pot

theorem dualFunctional_def {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) :
    dualFunctional c lam ε ν η pot =
      ∑ i, lam i *
        ((∫ x, pot.phi i x ∂(ν i : Measure (X i))) -
          ε * ∫ z, Real.exp ((pot.phi i z.1 + pot.psi i z.2 - c i z) / ε)
            ∂(refProd (ν i) η : Measure (X i × Y))) :=
  MeasureTheory.entropicBarycenterDual_def c lam ε ν η pot

/-- An admissible pair `(φ*, ψ*) ∈ 𝒜_C` is a continuous dual maximizer when it maximizes
`J_ε` over `𝒜_C`. -/
abbrev IsContinuousDualMaximizer {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) : Prop :=
  MeasureTheory.IsContinuousEntropicDualMaximizer c lam ε ν η pot

theorem isContinuousDualMaximizer_def {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (η : ProbabilityMeasure Y)
    (pot : AdmissiblePotentials X Y lam) :
    IsContinuousDualMaximizer c lam ε ν η pot =
      ∀ pot' : AdmissiblePotentials X Y lam,
        dualFunctional c lam ε ν η pot' ≤ dualFunctional c lam ε ν η pot :=
  MeasureTheory.isContinuousEntropicDualMaximizer_def c lam ε ν η pot

/-- Log-sum-exp normalization `σ_ε(ψ) := ε log ∫_Y exp(ψ / ε) dη`. -/
noncomputable abbrev softMax {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ε : ℝ) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) : ℝ :=
  MeasureTheory.entropicSoftMax ε η ψ

theorem softMax_def {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ε : ℝ) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) :
    softMax ε η ψ = ε * Real.log (∫ y, Real.exp (ψ y / ε) ∂(η : Measure Y)) :=
  MeasureTheory.entropicSoftMax_def ε η ψ

/-- Source entropic transform `(𝒯ᵢ ψ)(x) := -ε log ∫_Y exp((ψ(y) - cᵢ(x,y)) / ε) dη(y)`. -/
noncomputable abbrev sourceTransform {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) : C(A, ℝ) :=
  MeasureTheory.entropicSourceTransform c ε η ψ

theorem sourceTransform_apply {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (η : ProbabilityMeasure Y) (ψ : C(Y, ℝ)) (x : A) :
    sourceTransform c ε η ψ x =
      -ε * Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂(η : Measure Y)) :=
  MeasureTheory.entropicSourceTransform_apply c ε η ψ x

/-- Reverse entropic transform `(𝒮ᵢ φᵢ)(y) := -ε log ∫_{Xᵢ} exp((φᵢ(x) - cᵢ(x,y)) / ε) dνᵢ(x)`. -/
noncomputable abbrev reverseTransform {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) : C(Y, ℝ) :=
  MeasureTheory.entropicReverseTransform c ε ν φ

theorem reverseTransform_apply {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) (y : Y) :
    reverseTransform c ε ν φ y =
      -ε * Real.log (∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A)) :=
  MeasureTheory.entropicReverseTransform_apply c ε ν φ y

/-- Barycentric target transform `ℬᵢ(φ) := 𝒮ᵢ φᵢ - ∑ j, lam j • 𝒮ⱼ φⱼ`. -/
noncomputable abbrev targetTransform {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ)) (i : Fin p) : C(Y, ℝ) :=
  MeasureTheory.entropicTargetTransform c lam ε ν φ i

theorem targetTransform_apply {p : ℕ} {X : Fin p → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    [TopologicalSpace Y]
    (c : ∀ i, C(X i × Y, ℝ)) (lam : Fin p → ℝ) (ε : ℝ)
    (ν : ∀ i, ProbabilityMeasure (X i)) (φ : ∀ i, C(X i, ℝ)) (i : Fin p) (y : Y) :
    targetTransform c lam ε ν φ i y =
      reverseTransform (c i) ε (ν i) (φ i) y -
        ∑ j, lam j * reverseTransform (c j) ε (ν j) (φ j) y :=
  MeasureTheory.entropicTargetTransform_apply c lam ε ν φ i y

/-- Source modulus of continuity `ωᵢ^X(x, x') := sup_{y ∈ Y} |cᵢ(x, y) - cᵢ(x', y)|`. -/
noncomputable abbrev omegaX {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (x x' : A) : ℝ :=
  MeasureTheory.sectionModulusFst c x x'

theorem omegaX_def {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (x x' : A) :
    omegaX c x x' = sSup (range fun y : Y ↦ |c (x, y) - c (x', y)|) :=
  MeasureTheory.sectionModulusFst_def c x x'

/-- Target modulus of continuity `ωᵢ^Y(y, y') := sup_{x ∈ Xᵢ} |cᵢ(x, y) - cᵢ(x, y')|`. -/
noncomputable abbrev omegaY {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (y y' : Y) : ℝ :=
  MeasureTheory.sectionModulusSnd c y y'

theorem omegaY_def {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (y y' : Y) :
    omegaY c y y' = sSup (range fun x : A ↦ |c (x, y) - c (x, y')|) :=
  MeasureTheory.sectionModulusSnd_def c y y'

theorem abs_sub_le_omegaX {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace Y]
    (c : C(A × Y, ℝ)) (x x' : A) (y : Y) :
    |c (x, y) - c (x', y)| ≤ omegaX c x x' :=
  MeasureTheory.abs_sub_le_sectionModulusFst c x x' y

theorem abs_sub_le_omegaY {A Y : Type*}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (y y' : Y) (x : A) :
    |c (x, y) - c (x, y')| ≤ omegaY c y y' :=
  MeasureTheory.abs_sub_le_sectionModulusSnd c y y' x

/-- Gibbs exponent `s(x, y) := (φ(x) + ψ(y) - c(x, y)) / ε`. -/
noncomputable abbrev gibbsExponent {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (z : A × Y) : ℝ :=
  MeasureTheory.gibbsExponent c ε φ ψ z

theorem gibbsExponent_apply {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (z : A × Y) :
    gibbsExponent c ε φ ψ z = (φ z.1 + ψ z.2 - c z) / ε :=
  MeasureTheory.gibbsExponent_apply c ε φ ψ z

/-- Gibbs density `exp((φ(x) + ψ(y) - c(x, y)) / ε)`. -/
noncomputable abbrev gibbsDensity {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (z : A × Y) : ℝ :=
  MeasureTheory.gibbsDensity c ε φ ψ z

theorem gibbsDensity_apply {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) (z : A × Y) :
    gibbsDensity c ε φ ψ z = Real.exp ((φ z.1 + ψ z.2 - c z) / ε) :=
  MeasureTheory.gibbsDensity_apply c ε φ ψ z

/-- Measure with Gibbs density `exp((φ(x) + ψ(y) - c(x, y)) / ε)` relative to `ξ`. -/
noncomputable abbrev gibbsMeasure {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [MeasurableSpace A] [MeasurableSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ξ : ProbabilityMeasure (A × Y))
    (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) : Measure (A × Y) :=
  MeasureTheory.entropicGibbsMeasure c ε ξ φ ψ

theorem gibbsMeasure_def {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [MeasurableSpace A] [MeasurableSpace Y]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ξ : ProbabilityMeasure (A × Y))
    (φ : C(A, ℝ)) (ψ : C(Y, ℝ)) :
    gibbsMeasure c ε ξ φ ψ =
      (ξ : Measure (A × Y)).withDensity fun z ↦ ENNReal.ofReal (gibbsDensity c ε φ ψ z) :=
  MeasureTheory.entropicGibbsMeasure_def c ε ξ φ ψ

/-- Target marginal integral `A*(y) := ∫_X exp((φ(x) - c(x, y)) / ε) dν(x)`. -/
noncomputable abbrev targetMarginalIntegral {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [MeasurableSpace A]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) (y : Y) : ℝ :=
  MeasureTheory.targetMarginalIntegral c ε ν φ y

theorem targetMarginalIntegral_def {A Y : Type*}
    [TopologicalSpace A] [TopologicalSpace Y] [MeasurableSpace A]
    (c : C(A × Y, ℝ)) (ε : ℝ) (ν : ProbabilityMeasure A) (φ : C(A, ℝ)) (y : Y) :
    targetMarginalIntegral c ε ν φ y =
      ∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂(ν : Measure A) :=
  MeasureTheory.targetMarginalIntegral_def c ε ν φ y

end Dual

end Papers.arxiv_2609_20316
