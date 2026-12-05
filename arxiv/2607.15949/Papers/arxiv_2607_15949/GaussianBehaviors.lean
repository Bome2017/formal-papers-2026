module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Alberto Padoan, Ivan
   Markovsky, Florian Dörfler, "Gaussian behaviors and stochastic data-driven control",
   arXiv:2607.15949 (v1), https://arxiv.org/abs/2607.15949. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Gaussian Behaviors

This module formalizes finite-horizon linear time-invariant (LTI) Gaussian behaviors, their
stochastic state-space realizations, deterministic zero-covariance recovery, and kernel
representation equivalence under standard Lean axioms.

A finite-horizon Gaussian behavior over an index type `ι` pairs a linear subspace
`behavior : Submodule ℝ (EuclideanSpace ℝ ι)` (representing nominal LTI trajectories) with a
positive-semidefinite covariance matrix `cov : Matrix ι ι ℝ` (representing exogenous stochasticity).
A random trajectory admits a Gaussian decomposition if it decomposes as `w = wBar + e` where
`wBar` takes values in `behavior` and `e ~ N(0, cov)`.

## Main declarations

- `Papers.arxiv_2607_15949.GaussianBehavior`: finite-horizon LTI Gaussian behavior structure.
- `Papers.arxiv_2607_15949.HasGaussianDecomposition` and
  `Papers.arxiv_2607_15949.HasPointwiseGaussianDecomposition`: trajectory decomposition
  predicates.
- `Papers.arxiv_2607_15949.IsAdmissibleTrajectoryLaw`: measure-level trajectory admissibility.
- `Papers.arxiv_2607_15949.zeroCovGaussianBehavior`: deterministic LTI recovery when `cov = 0`.
- `Papers.arxiv_2607_15949.stateSpaceObservabilityMatrix`,
  `Papers.arxiv_2607_15949.stateSpaceBlockToeplitz`,
  `Papers.arxiv_2607_15949.stateSpaceNoiseToeplitz`,
  `Papers.arxiv_2607_15949.stateSpaceBehavior`,
  `Papers.arxiv_2607_15949.stateSpaceExogenousCov`,
  `Papers.arxiv_2607_15949.stateSpaceGaussianBehavior`,
  `Papers.arxiv_2607_15949.finrank_stateSpaceBehavior_of_injective`,
  `Papers.arxiv_2607_15949.hasPointwiseGaussianDecomposition_stateSpace`,
  `Papers.arxiv_2607_15949.hasGaussianDecomposition_stateSpace`, and
  `Papers.arxiv_2607_15949.hasGaussianDecomposition_stateSpace_of_step`: stochastic LTI
  state-space realization and dimension formula.
- `Papers.arxiv_2607_15949.kernelConditionalCov`,
  `Papers.arxiv_2607_15949.posSemidef_kernelConditionalCov`,
  `Papers.arxiv_2607_15949.hasLaw_kernel_of_hasGaussianDecomposition`,
  `Papers.arxiv_2607_15949.exists_hasGaussianDecomposition_prod_of_hasLaw_kernel`,
  `Papers.arxiv_2607_15949.exists_hasGaussianDecomposition_everywhere_prod`, and
  `Papers.arxiv_2607_15949.kernel_equivalence_measure`: kernel representation equivalence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.15949v1`), Section 3 ("Gaussian Behaviors"):
- Subsection 3.1 (Definition 1): `GaussianBehavior`, `HasGaussianDecomposition`,
  `HasPointwiseGaussianDecomposition`, `IsAdmissibleTrajectoryLaw`.
- Subsection 3.2 (relation to stochastic LTI state-space representations):
  `stateSpaceBehavior`, `stateSpaceExogenousCov`, `stateSpaceGaussianBehavior`,
  `finrank_stateSpaceBehavior_of_injective`, `hasGaussianDecomposition_stateSpace`,
  `hasGaussianDecomposition_stateSpace_of_step`.
- Subsection 3.3 (relation to deterministic/stochastic LTI behaviors and Proposition 1):
  `zeroCovGaussianBehavior`, `isAdmissibleTrajectoryLaw_iff_measure_eq_one_of_cov_eq_zero`,
  `hasLaw_kernel_of_hasGaussianDecomposition`,
  `exists_hasGaussianDecomposition_prod_of_hasLaw_kernel`,
  `exists_hasGaussianDecomposition_everywhere_prod`, `kernel_equivalence_measure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder RealInnerProductSpace Kronecker

universe u v

namespace Papers.arxiv_2607_15949

/-! ### Finite-Horizon LTI Gaussian Behaviors -/

section Definition

/-- A finite-horizon linear time-invariant Gaussian behavior over coordinate index type `ι`,
consisting of a linear nominal trajectory subspace `behavior` and a positive-semidefinite
exogenous noise covariance matrix `cov`. -/
@[ext]
structure GaussianBehavior (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Deterministic linear behavior subspace $\mathcal{B}_L \subseteq \mathbb{R}^\iota$. -/
  behavior : Submodule ℝ (EuclideanSpace ℝ ι)
  /-- Positive-semidefinite exogenous noise covariance matrix $\Sigma^{\mathrm{e}}$. -/
  cov : Matrix ι ι ℝ
  cov_posSemidef : cov.PosSemidef

instance (ι : Type*) [Fintype ι] [DecidableEq ι] : Inhabited (GaussianBehavior ι) :=
  ⟨⟨⊥, 0, Matrix.PosSemidef.zero⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exogenous covariance matrix of a Gaussian behavior is Hermitian. -/
theorem GaussianBehavior.cov_isHermitian (gb : GaussianBehavior ι) : gb.cov.IsHermitian :=
  gb.cov_posSemidef.isHermitian

/-- The exogenous covariance matrix of a Gaussian behavior is symmetric. -/
@[simp]
theorem GaussianBehavior.cov_transpose (gb : GaussianBehavior ι) : gb.covᵀ = gb.cov :=
  gb.cov_posSemidef.isHermitian.eq

/-- A random vector `w` admits a Gaussian decomposition with respect to `gb` under `P` if
`w = wBar + e` pointwise where `wBar` and `e` are measurable, `wBar` lies in `gb.behavior`
almost surely, and `e` has centered multivariate Gaussian law with covariance `gb.cov`. -/
def HasGaussianDecomposition (gb : GaussianBehavior ι) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (w : Ω → EuclideanSpace ℝ ι) : Prop :=
  ∃ (wBar e : Ω → EuclideanSpace ℝ ι),
    Measurable wBar ∧ Measurable e ∧ (∀ᵐ ω ∂P, wBar ω ∈ gb.behavior) ∧
      HasLaw e (multivariateGaussian 0 gb.cov) P ∧ (∀ ω, w ω = wBar ω + e ω)

/-- Definitional characterization of `HasGaussianDecomposition`. -/
theorem hasGaussianDecomposition_def (gb : GaussianBehavior ι) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (w : Ω → EuclideanSpace ℝ ι) :
    HasGaussianDecomposition gb P w ↔
      ∃ (wBar e : Ω → EuclideanSpace ℝ ι),
        Measurable wBar ∧ Measurable e ∧ (∀ᵐ ω ∂P, wBar ω ∈ gb.behavior) ∧
          HasLaw e (multivariateGaussian 0 gb.cov) P ∧ (∀ ω, w ω = wBar ω + e ω) :=
  Iff.rfl

/-- Strict trajectory decomposition where the nominal component lies in `gb.behavior` at every
sample point. -/
def HasPointwiseGaussianDecomposition (gb : GaussianBehavior ι) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (w : Ω → EuclideanSpace ℝ ι) : Prop :=
  ∃ (wBar e : Ω → EuclideanSpace ℝ ι),
    Measurable wBar ∧ Measurable e ∧ (∀ ω, wBar ω ∈ gb.behavior) ∧
      HasLaw e (multivariateGaussian 0 gb.cov) P ∧ (∀ ω, w ω = wBar ω + e ω)

/-- Definitional characterization of `HasPointwiseGaussianDecomposition`. -/
theorem hasPointwiseGaussianDecomposition_def (gb : GaussianBehavior ι) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (w : Ω → EuclideanSpace ℝ ι) :
    HasPointwiseGaussianDecomposition gb P w ↔
      ∃ (wBar e : Ω → EuclideanSpace ℝ ι),
        Measurable wBar ∧ Measurable e ∧ (∀ ω, wBar ω ∈ gb.behavior) ∧
          HasLaw e (multivariateGaussian 0 gb.cov) P ∧ (∀ ω, w ω = wBar ω + e ω) :=
  Iff.rfl

/-- Any random vector admitting a Gaussian decomposition is measurable. -/
theorem HasGaussianDecomposition.measurable {gb : GaussianBehavior ι} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {w : Ω → EuclideanSpace ℝ ι}
    (h : HasGaussianDecomposition gb P w) : Measurable w := by
  rcases h with ⟨wBar, e, hwBar, he, _, _, hsum⟩
  rw [show w = fun ω ↦ wBar ω + e ω from funext hsum]
  exact hwBar.add he

/-- Any random vector admitting a Gaussian decomposition is almost-everywhere measurable. -/
theorem HasGaussianDecomposition.aemeasurable {gb : GaussianBehavior ι} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {w : Ω → EuclideanSpace ℝ ι}
    (h : HasGaussianDecomposition gb P w) : AEMeasurable w P :=
  h.measurable.aemeasurable

/-- If `w` admits a Gaussian decomposition under `P`, then `P` is a probability measure. -/
theorem HasGaussianDecomposition.isProbabilityMeasure {gb : GaussianBehavior ι} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {w : Ω → EuclideanSpace ℝ ι}
    (h : HasGaussianDecomposition gb P w) : IsProbabilityMeasure P := by
  rcases h with ⟨_, _, _, _, _, heLaw, _⟩
  exact heLaw.isProbabilityMeasure

/-- A strict pointwise Gaussian decomposition gives a Gaussian decomposition. -/
theorem HasPointwiseGaussianDecomposition.hasGaussianDecomposition {gb : GaussianBehavior ι}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w : Ω → EuclideanSpace ℝ ι}
    (h : HasPointwiseGaussianDecomposition gb P w) : HasGaussianDecomposition gb P w := by
  rcases h with ⟨wBar, e, hwBar, he, hmem, heLaw, hsum⟩
  exact ⟨wBar, e, hwBar, he, ae_of_all P hmem, heLaw, hsum⟩

/-- Modifying the decomposition on a null set upgrades an almost-sure Gaussian decomposition to
a pointwise Gaussian decomposition. -/
theorem HasGaussianDecomposition.pointwise {gb : GaussianBehavior ι} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {w : Ω → EuclideanSpace ℝ ι}
    (h : HasGaussianDecomposition gb P w) : HasPointwiseGaussianDecomposition gb P w := by
  classical
  have hw : Measurable w := h.measurable
  rcases h with ⟨wBar, e, hwBar, he, hmem, heLaw, hsum⟩
  let S : Set Ω := {ω | wBar ω ∈ gb.behavior}
  have hS : MeasurableSet S :=
    gb.behavior.isClosed_of_finiteDimensional.measurableSet.preimage hwBar
  let wBar' : Ω → EuclideanSpace ℝ ι := fun ω ↦ if ω ∈ S then wBar ω else 0
  let e' : Ω → EuclideanSpace ℝ ι := fun ω ↦ if ω ∈ S then e ω else w ω
  refine ⟨wBar', e', Measurable.ite hS hwBar measurable_const, Measurable.ite hS he hw,
    fun ω ↦ ?_, ?_, fun ω ↦ ?_⟩
  · change (if ω ∈ S then wBar ω else 0) ∈ gb.behavior
    split_ifs with hω
    · exact hω
    · exact gb.behavior.zero_mem
  · refine heLaw.congr ?_
    filter_upwards [hmem] with ω hω
    have hωS : ω ∈ S := hω
    simp [e', hωS]
  · change w ω = (if ω ∈ S then wBar ω else 0) + (if ω ∈ S then e ω else w ω)
    split_ifs with hω
    · exact hsum ω
    · simp

/-- Almost-sure and pointwise Gaussian decompositions are equivalent. -/
theorem hasGaussianDecomposition_iff_pointwise (gb : GaussianBehavior ι) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (w : Ω → EuclideanSpace ℝ ι) :
    HasGaussianDecomposition gb P w ↔ HasPointwiseGaussianDecomposition gb P w :=
  ⟨HasGaussianDecomposition.pointwise, HasPointwiseGaussianDecomposition.hasGaussianDecomposition⟩

/-- Measure-level admissibility: a distribution `μ` on trajectory space is admissible for `gb`
if it is the law of `wBar + e` for a joint distribution on
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` whose first marginal lies in `gb.behavior` almost
surely and whose second marginal is `N(0, gb.cov)`. -/
def IsAdmissibleTrajectoryLaw (gb : GaussianBehavior ι)
    (μ : Measure (EuclideanSpace ℝ ι)) : Prop :=
  ∃ P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
    (∀ᵐ p ∂P, p.1 ∈ gb.behavior) ∧
    HasLaw Prod.snd (multivariateGaussian 0 gb.cov) P ∧
    HasLaw (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) μ P

/-- Definitional characterization of `IsAdmissibleTrajectoryLaw`. -/
theorem isAdmissibleTrajectoryLaw_def (gb : GaussianBehavior ι)
    (μ : Measure (EuclideanSpace ℝ ι)) :
    IsAdmissibleTrajectoryLaw gb μ ↔
      ∃ P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
        (∀ᵐ p ∂P, p.1 ∈ gb.behavior) ∧
        HasLaw Prod.snd (multivariateGaussian 0 gb.cov) P ∧
        HasLaw (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) μ P :=
  Iff.rfl

/-- Any admissible trajectory law is a probability measure. -/
theorem IsAdmissibleTrajectoryLaw.isProbabilityMeasure {gb : GaussianBehavior ι}
    {μ : Measure (EuclideanSpace ℝ ι)} (h : IsAdmissibleTrajectoryLaw gb μ) :
    IsProbabilityMeasure μ := by
  rcases h with ⟨P, _, heLaw, hsumLaw⟩
  have hP : IsProbabilityMeasure P := heLaw.isProbabilityMeasure
  rw [← hsumLaw.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff hsumLaw.aemeasurable).mpr hP

/-- Any probability space decomposition `w = wBar + e` with `HasLaw w μ P` certifies that `μ`
is an admissible trajectory law for `gb`. -/
theorem IsAdmissibleTrajectoryLaw.of_exists_space {gb : GaussianBehavior ι}
    {μ : Measure (EuclideanSpace ℝ ι)} {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (wBar e : Ω' → EuclideanSpace ℝ ι) (hwBar : Measurable wBar) (he : Measurable e)
    (hmem : ∀ᵐ ω ∂P', wBar ω ∈ gb.behavior)
    (heLaw : HasLaw e (multivariateGaussian 0 gb.cov) P')
    (hsumLaw : HasLaw (fun ω ↦ wBar ω + e ω) μ P') :
    IsAdmissibleTrajectoryLaw gb μ := by
  let P : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
    P'.map (fun ω ↦ (wBar ω, e ω))
  have hpair : Measurable (fun ω ↦ (wBar ω, e ω)) := hwBar.prodMk he
  have hBclosed : IsClosed (gb.behavior : Set (EuclideanSpace ℝ ι)) :=
    gb.behavior.isClosed_of_finiteDimensional
  have hBmeas : MeasurableSet {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | p.1 ∈ gb.behavior} :=
    hBclosed.measurableSet.preimage measurable_fst
  have hadd : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) :=
    measurable_fst.add measurable_snd
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [ae_map_iff hpair.aemeasurable hBmeas]
    exact hmem
  · refine ⟨measurable_snd.aemeasurable, ?_⟩
    rw [Measure.map_map measurable_snd hpair]
    exact heLaw.map_eq
  · refine ⟨hadd.aemeasurable, ?_⟩
    rw [Measure.map_map hadd hpair]
    exact hsumLaw.map_eq

/-- If `w` has law `μ` under `P` and admits a Gaussian decomposition for `gb`, then `μ` is an
admissible trajectory law for `gb`. -/
theorem IsAdmissibleTrajectoryLaw.of_hasGaussianDecomposition {gb : GaussianBehavior ι}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w : Ω → EuclideanSpace ℝ ι}
    {μ : Measure (EuclideanSpace ℝ ι)} (hw : HasLaw w μ P)
    (hdec : HasGaussianDecomposition gb P w) :
    IsAdmissibleTrajectoryLaw gb μ := by
  rcases hdec with ⟨wBar, e, hwBar, he, hmem, heLaw, hsum⟩
  have hsumLaw : HasLaw (fun ω ↦ wBar ω + e ω) μ P := by
    rwa [show (fun ω ↦ wBar ω + e ω) = w from (funext hsum).symm]
  exact IsAdmissibleTrajectoryLaw.of_exists_space P wBar e hwBar he hmem heLaw hsumLaw

end Definition

/-- Equivalence between `IsAdmissibleTrajectoryLaw` and existence of an arbitrary witnessing
probability space in the same universe as `ι`. -/
theorem isAdmissibleTrajectoryLaw_iff_exists_space {ι : Type u} [Fintype ι] [DecidableEq ι]
    (gb : GaussianBehavior ι) (μ : Measure (EuclideanSpace ℝ ι)) :
    IsAdmissibleTrajectoryLaw gb μ ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (wBar e : Ω' → EuclideanSpace ℝ ι),
        Measurable wBar ∧ Measurable e ∧ (∀ᵐ ω ∂P', wBar ω ∈ gb.behavior) ∧
          HasLaw e (multivariateGaussian 0 gb.cov) P' ∧
          HasLaw (fun ω ↦ wBar ω + e ω) μ P' := by
  refine ⟨fun ⟨P, hmem, heLaw, hsumLaw⟩ ↦
    ⟨EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, inferInstance, P, Prod.fst, Prod.snd,
      measurable_fst, measurable_snd, hmem, heLaw, hsumLaw⟩, ?_⟩
  rintro ⟨Ω', _, P', wBar, e, hwBar, he, hmem, heLaw, hsumLaw⟩
  exact IsAdmissibleTrajectoryLaw.of_exists_space P' wBar e hwBar he hmem heLaw hsumLaw

/-! ### Deterministic LTI Behavior Recovery at Zero Covariance -/

section ZeroCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A deterministic subspace `B` viewed as a Gaussian behavior with zero exogenous noise
covariance. -/
def zeroCovGaussianBehavior (B : Submodule ℝ (EuclideanSpace ℝ ι)) : GaussianBehavior ι where
  behavior := B
  cov := 0
  cov_posSemidef := Matrix.PosSemidef.zero

/-- Definitional characterization of `zeroCovGaussianBehavior`. -/
theorem zeroCovGaussianBehavior_def (B : Submodule ℝ (EuclideanSpace ℝ ι)) :
    zeroCovGaussianBehavior B =
      { behavior := B, cov := 0, cov_posSemidef := Matrix.PosSemidef.zero } :=
  rfl

/-- The underlying subspace of `zeroCovGaussianBehavior B` is `B`. -/
@[simp, grind =]
theorem zeroCovGaussianBehavior_behavior (B : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (zeroCovGaussianBehavior B).behavior = B :=
  rfl

/-- The exogenous covariance matrix of `zeroCovGaussianBehavior B` is `0`. -/
@[simp, grind =]
theorem zeroCovGaussianBehavior_cov (B : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (zeroCovGaussianBehavior B).cov = 0 :=
  rfl

/-- When `gb.cov = 0`, a measurable random vector admits a Gaussian decomposition if and only
if it lies in `gb.behavior` almost surely. -/
theorem hasGaussianDecomposition_iff_ae_mem_of_cov_eq_zero {gb : GaussianBehavior ι}
    (hcov : gb.cov = 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : Ω → EuclideanSpace ℝ ι} (hw : Measurable w) :
    HasGaussianDecomposition gb P w ↔ ∀ᵐ ω ∂P, w ω ∈ gb.behavior := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨wBar, e, _, _, hmem, heLaw, hsum⟩
    rw [hcov, TauCeti.Probability.multivariateGaussian_zero_right] at heLaw
    filter_upwards [hmem, heLaw.ae_eq_of_dirac] with ω hω hw0
    have hω0 : e ω = 0 := hw0
    rwa [hsum ω, hω0, add_zero]
  · refine ⟨w, 0, hw, measurable_const, h, ?_, fun ω ↦ (add_zero (w ω)).symm⟩
    rw [hcov, TauCeti.Probability.multivariateGaussian_zero_right]
    refine ⟨aemeasurable_const, ?_⟩
    change P.map (fun _ : Ω ↦ (0 : EuclideanSpace ℝ ι)) = Measure.dirac 0
    rw [Measure.map_const]
    simp

/-- When `gb.cov = 0`, a probability measure `μ` is admissible if and only if `gb.behavior`
holds `μ`-almost everywhere. -/
theorem isAdmissibleTrajectoryLaw_iff_ae_mem_of_cov_eq_zero {gb : GaussianBehavior ι}
    (hcov : gb.cov = 0) {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] :
    IsAdmissibleTrajectoryLaw gb μ ↔ ∀ᵐ x ∂μ, x ∈ gb.behavior := by
  have hBmeas : MeasurableSet (gb.behavior : Set (EuclideanSpace ℝ ι)) :=
    gb.behavior.isClosed_of_finiteDimensional.measurableSet
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨P, hmem, heLaw, hsumLaw⟩
    have hP : IsProbabilityMeasure P := heLaw.isProbabilityMeasure
    rw [hcov, TauCeti.Probability.multivariateGaussian_zero_right] at heLaw
    have hsumMem : ∀ᵐ p ∂P, p.1 + p.2 ∈ gb.behavior := by
      filter_upwards [hmem, heLaw.ae_eq_of_dirac] with p hp1 hp2
      have hp2' : p.2 = 0 := hp2
      rwa [hp2', add_zero]
    have hadd : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) :=
      measurable_fst.add measurable_snd
    rw [← hsumLaw.map_eq, ae_map_iff hadd.aemeasurable (p := (· ∈ gb.behavior)) hBmeas]
    exact hsumMem
  · exact IsAdmissibleTrajectoryLaw.of_hasGaussianDecomposition HasLaw.id
      ((hasGaussianDecomposition_iff_ae_mem_of_cov_eq_zero hcov measurable_id).mpr h)

/-- When `gb.cov = 0`, a probability measure `μ` is admissible if and only if
`μ gb.behavior = 1`. -/
theorem isAdmissibleTrajectoryLaw_iff_measure_eq_one_of_cov_eq_zero {gb : GaussianBehavior ι}
    (hcov : gb.cov = 0) {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] :
    IsAdmissibleTrajectoryLaw gb μ ↔ μ (gb.behavior : Set (EuclideanSpace ℝ ι)) = 1 := by
  have hBmeas : MeasurableSet (gb.behavior : Set (EuclideanSpace ℝ ι)) :=
    gb.behavior.isClosed_of_finiteDimensional.measurableSet
  rw [isAdmissibleTrajectoryLaw_iff_ae_mem_of_cov_eq_zero hcov,
    ae_iff_measure_eq (p := (· ∈ gb.behavior)) hBmeas.nullMeasurableSet, measure_univ]
  rfl

/-- A probability measure is admissible for `zeroCovGaussianBehavior B` if and only if it
assigns full measure `1` to `B`. -/
theorem isAdmissibleTrajectoryLaw_zeroCovGaussianBehavior_iff
    (B : Submodule ℝ (EuclideanSpace ℝ ι)) {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] :
    IsAdmissibleTrajectoryLaw (zeroCovGaussianBehavior B) μ ↔
      μ (B : Set (EuclideanSpace ℝ ι)) = 1 := by
  simpa using isAdmissibleTrajectoryLaw_iff_measure_eq_one_of_cov_eq_zero
    (zeroCovGaussianBehavior_cov B)

end ZeroCovariance

/-! ### Stochastic LTI State-Space Realization -/

section StateSpace

/-- The extended observability matrix `O_L` with block rows `C * A^t` for `t < L`. -/
def stateSpaceObservabilityMatrix (L n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin L × Fin p) (Fin n) ℝ :=
  Matrix.of fun ti j ↦ (C * A ^ ti.1.val) ti.2 j

/-- Definitional characterization of `stateSpaceObservabilityMatrix`. -/
theorem stateSpaceObservabilityMatrix_def (L n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    stateSpaceObservabilityMatrix L n p A C =
      Matrix.of fun ti j ↦ (C * A ^ ti.1.val) ti.2 j :=
  rfl

/-- Entrywise evaluation of `stateSpaceObservabilityMatrix`. -/
@[simp, grind =]
theorem stateSpaceObservabilityMatrix_apply (L n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (ti : Fin L × Fin p) (j : Fin n) :
    stateSpaceObservabilityMatrix L n p A C ti j = (C * A ^ ti.1.val) ti.2 j :=
  rfl

/-- The lower-triangular block-Toeplitz Markov matrix `T_L^u` for `(A, B, C, D)`. -/
def stateSpaceBlockToeplitz (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) : Matrix (Fin L × Fin p) (Fin L × Fin m) ℝ :=
  Matrix.of fun ti sj ↦
    if sj.1 < ti.1 then (C * A ^ (ti.1.val - 1 - sj.1.val) * B) ti.2 sj.2
    else if sj.1 = ti.1 then D ti.2 sj.2
    else 0

/-- Definitional characterization of `stateSpaceBlockToeplitz`. -/
theorem stateSpaceBlockToeplitz_def (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) :
    stateSpaceBlockToeplitz L n m p A B C D =
      Matrix.of fun ti sj ↦
        if sj.1 < ti.1 then (C * A ^ (ti.1.val - 1 - sj.1.val) * B) ti.2 sj.2
        else if sj.1 = ti.1 then D ti.2 sj.2
        else 0 :=
  rfl

/-- Entrywise evaluation of `stateSpaceBlockToeplitz`. -/
@[simp, grind =]
theorem stateSpaceBlockToeplitz_apply (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (ti : Fin L × Fin p) (sj : Fin L × Fin m) :
    stateSpaceBlockToeplitz L n m p A B C D ti sj =
      if sj.1 < ti.1 then (C * A ^ (ti.1.val - 1 - sj.1.val) * B) ti.2 sj.2
      else if sj.1 = ti.1 then D ti.2 sj.2
      else 0 :=
  rfl

/-- The process-noise lower-triangular block-Toeplitz matrix `T_L^ξ`, obtained from
`stateSpaceBlockToeplitz` by setting `B = 1` and `D = 0`. -/
def stateSpaceNoiseToeplitz (L n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin L × Fin p) (Fin L × Fin n) ℝ :=
  stateSpaceBlockToeplitz L n n p A 1 C 0

/-- Definitional characterization of `stateSpaceNoiseToeplitz`. -/
theorem stateSpaceNoiseToeplitz_def (L n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    stateSpaceNoiseToeplitz L n p A C = stateSpaceBlockToeplitz L n n p A 1 C 0 :=
  rfl

/-- Entrywise evaluation of `stateSpaceNoiseToeplitz`. -/
@[simp, grind =]
theorem stateSpaceNoiseToeplitz_apply (L n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (ti : Fin L × Fin p) (sj : Fin L × Fin n) :
    stateSpaceNoiseToeplitz L n p A C ti sj =
      if sj.1 < ti.1 then (C * A ^ (ti.1.val - 1 - sj.1.val)) ti.2 sj.2 else 0 := by
  simp only [stateSpaceNoiseToeplitz, stateSpaceBlockToeplitz_apply, Matrix.mul_one,
    Matrix.zero_apply, ite_self]

/-- Helper lemma: finite-horizon state rollout along a stochastic state-space trajectory. -/
private theorem stateSpace_state_rollout {L n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : Fin L → EuclideanSpace ℝ (Fin m))
    (ξ : Fin L → EuclideanSpace ℝ (Fin n))
    (hx : ∀ t : Fin L, x (t.val + 1) = A.toEuclideanLin (x t.val) + B.toEuclideanLin (u t) + ξ t) :
    ∀ k : ℕ, (hk : k ≤ L) →
      x k = (A ^ k).toEuclideanLin (x 0) +
        ∑ s : Fin L, if s.val < k then
          (A ^ (k - 1 - s.val)).toEuclideanLin (B.toEuclideanLin (u s) + ξ s)
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ L := Nat.le_of_succ_le hk
    let kFin : Fin L := ⟨k, hk⟩
    have hstep := hx kFin
    change x (k + 1) = A.toEuclideanLin (x k) + B.toEuclideanLin (u kFin) + ξ kFin at hstep
    rw [hstep, ih hk', map_add, map_sum]
    have hlin1 : A.toEuclideanLin ((A ^ k).toEuclideanLin (x 0)) =
        (A ^ (k + 1)).toEuclideanLin (x 0) := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← pow_succ']
    rw [hlin1, add_assoc, add_assoc]
    congr 1
    have hsplit : (∑ s : Fin L, if s.val < k + 1 then
        (A ^ (k + 1 - 1 - s.val)).toEuclideanLin (B.toEuclideanLin (u s) + ξ s) else 0) =
        (∑ s : Fin L, if s.val < k then
          A.toEuclideanLin
            ((A ^ (k - 1 - s.val)).toEuclideanLin (B.toEuclideanLin (u s) + ξ s))
        else 0) + (B.toEuclideanLin (u kFin) + ξ kFin) := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hfilter : (Finset.univ.filter fun s : Fin L ↦ s.val < k + 1) =
          insert kFin (Finset.univ.filter fun s : Fin L ↦ s.val < k) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kFin]
        omega
      have hkNotMem : kFin ∉ Finset.univ.filter (fun s : Fin L ↦ s.val < k) := by
        simp [kFin]
      rw [hfilter, Finset.sum_insert hkNotMem, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        Matrix.toLpLin_one, LinearMap.id_apply, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsLt : s.val < k := (Finset.mem_filter.mp hs).2
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← pow_succ']
      have hsub : k - s.val = k - 1 - s.val + 1 := by omega
      rw [hsub]
    rw [hsplit]
    have hmapZero : (∑ s : Fin L, A.toEuclideanLin (if s.val < k then
        (A ^ (k - 1 - s.val)).toEuclideanLin (B.toEuclideanLin (u s) + ξ s) else 0)) =
        ∑ s : Fin L, if s.val < k then
          A.toEuclideanLin ((A ^ (k - 1 - s.val)).toEuclideanLin (B.toEuclideanLin (u s) + ξ s))
        else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    rw [hmapZero]

private theorem stateSpaceBlockToeplitz_toEuclideanLin_apply {L n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : Fin L → EuclideanSpace ℝ (Fin m)) (t : Fin L) (i : Fin p) :
    ((stateSpaceBlockToeplitz L n m p A B C D).toEuclideanLin
      (WithLp.toLp 2 fun sj : Fin L × Fin m ↦ u sj.1 sj.2)) (t, i) =
      (∑ s : Fin L, if s.val < t.val then
        (C.toEuclideanLin ((A ^ (t.val - 1 - s.val)).toEuclideanLin (B.toEuclideanLin (u s)))) i
      else 0) + (D.toEuclideanLin (u t)) i := by
  have hMulApply (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
      (C.toEuclideanLin (M.toEuclideanLin (B.toEuclideanLin v))) i =
        ∑ j : Fin m, (C * M * B) i j * v j := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp_rw [hMulApply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, stateSpaceBlockToeplitz_apply]
  rw [Fintype.sum_prod_type]
  have hterm (s : Fin L) :
      (∑ j : Fin m, (if s < t then (C * A ^ (t.val - 1 - s.val) * B) i j
        else if s = t then D i j else 0) * u s j) =
      (if s.val < t.val then ∑ j : Fin m, (C * A ^ (t.val - 1 - s.val) * B) i j * u s j
        else 0) + (if s = t then ∑ j : Fin m, D i j * u t j else 0) := by
    by_cases hlt : s < t
    · simp [hlt, ne_of_lt hlt]
    · by_cases heq : s = t
      · subst heq; simp
      · simp [hlt, heq]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]

/-- Finite-horizon stacked input-state-noise-output identity for discrete-time stochastic LTI
state-space systems. -/
theorem stateSpaceOutput_eq_observability_add_toeplitz {L n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : Fin L → EuclideanSpace ℝ (Fin m))
    (ξ : Fin L → EuclideanSpace ℝ (Fin n)) (η : Fin L → EuclideanSpace ℝ (Fin p))
    (y : Fin L → EuclideanSpace ℝ (Fin p))
    (hx : ∀ t : Fin L, x (t.val + 1) = A.toEuclideanLin (x t.val) + B.toEuclideanLin (u t) + ξ t)
    (hy : ∀ t : Fin L, y t = C.toEuclideanLin (x t.val) + D.toEuclideanLin (u t) + η t) :
    (WithLp.toLp 2 fun ti : Fin L × Fin p ↦ y ti.1 ti.2) =
      (stateSpaceObservabilityMatrix L n p A C).toEuclideanLin (x 0) +
        (stateSpaceBlockToeplitz L n m p A B C D).toEuclideanLin
          (WithLp.toLp 2 fun sj : Fin L × Fin m ↦ u sj.1 sj.2) +
        (stateSpaceNoiseToeplitz L n p A C).toEuclideanLin
          (WithLp.toLp 2 fun sj : Fin L × Fin n ↦ ξ sj.1 sj.2) +
        (WithLp.toLp 2 fun ti : Fin L × Fin p ↦ η ti.1 ti.2) := by
  ext ⟨t, i⟩
  have hxt := stateSpace_state_rollout A B x u ξ hx t.val (Nat.le_of_lt t.isLt)
  have hyt := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) (hy t)
  rw [hxt, map_add, map_sum] at hyt
  simp only [PiLp.add_apply] at hyt ⊢
  rw [hyt]
  have hO : ((stateSpaceObservabilityMatrix L n p A C).toEuclideanLin (x 0)) (t, i) =
      (C.toEuclideanLin ((A ^ t.val).toEuclideanLin (x 0))) i := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      stateSpaceObservabilityMatrix_apply, Matrix.mul_apply, Finset.sum_mul]
  have hTu := stateSpaceBlockToeplitz_toEuclideanLin_apply A B C D u t i
  have hTxi : ((stateSpaceNoiseToeplitz L n p A C).toEuclideanLin
      (WithLp.toLp 2 fun sj : Fin L × Fin n ↦ ξ sj.1 sj.2)) (t, i) =
      ∑ s : Fin L, if s.val < t.val then
        (C.toEuclideanLin ((A ^ (t.val - 1 - s.val)).toEuclideanLin (ξ s))) i else 0 := by
    simpa [stateSpaceNoiseToeplitz] using stateSpaceBlockToeplitz_toEuclideanLin_apply A 1 C 0 ξ t i
  rw [hO, hTu, hTxi]
  have hsumApply (f : Fin L → EuclideanSpace ℝ (Fin p)) :
      (∑ s : Fin L, f s) i = ∑ s : Fin L, f s i := by simp
  have hsplitC : (∑ s : Fin L, C.toEuclideanLin (if s.val < t.val then
      (A ^ (t.val - 1 - s.val)).toEuclideanLin (B.toEuclideanLin (u s) + ξ s) else 0)) i =
      (∑ s : Fin L, if s.val < t.val then
        (C.toEuclideanLin ((A ^ (t.val - 1 - s.val)).toEuclideanLin (B.toEuclideanLin (u s)))) i
      else 0) +
      (∑ s : Fin L, if s.val < t.val then
        (C.toEuclideanLin ((A ^ (t.val - 1 - s.val)).toEuclideanLin (ξ s))) i else 0) := by
    rw [hsumApply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp [map_add]
  rw [hsplitC]
  ring

/-- The nominal deterministic LTI behavior induced by a state-space model `(A, B, C, D)` over
horizon `L`, ordered as input-then-output trajectories `(u, y)`. -/
def stateSpaceBehavior (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ ((Fin L × Fin m) ⊕ (Fin L × Fin p))) :=
  LinearMap.range
    (Matrix.fromBlocks 1 0
      (stateSpaceBlockToeplitz L n m p A B C D)
      (stateSpaceObservabilityMatrix L n p A C)).toEuclideanLin

/-- Definitional characterization of `stateSpaceBehavior`. -/
theorem stateSpaceBehavior_def (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) :
    stateSpaceBehavior L n m p A B C D =
      LinearMap.range
        (Matrix.fromBlocks 1 0
          (stateSpaceBlockToeplitz L n m p A B C D)
          (stateSpaceObservabilityMatrix L n p A C)).toEuclideanLin :=
  rfl

/-- Helper lemma: applying `Matrix.fromBlocks 1 0 Tu OL` to a stacked `(u, x₀)` vector produces
`(u, Tu u + OL x₀)`. -/
private theorem fromBlocks_one_zero_toEuclideanLin_apply {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (M₂₁ : Matrix β α ℝ) (M₂₂ : Matrix β γ ℝ)
    (u : EuclideanSpace ℝ α) (x₀ : EuclideanSpace ℝ γ) :
    (Matrix.fromBlocks (1 : Matrix α α ℝ) (0 : Matrix α γ ℝ) M₂₁ M₂₂).toEuclideanLin
        ((EuclideanSpace.sumEquivProd).symm (u, x₀)) =
      (EuclideanSpace.sumEquivProd).symm
        (u, M₂₁.toEuclideanLin u + M₂₂.toEuclideanLin x₀) := by
  ext (i | j)
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, EuclideanSpace.sumEquivProd, Matrix.one_apply]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, EuclideanSpace.sumEquivProd]

/-- Membership characterization of `stateSpaceBehavior`. -/
theorem mem_stateSpaceBehavior_iff (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ)
    (w : EuclideanSpace ℝ ((Fin L × Fin m) ⊕ (Fin L × Fin p))) :
    w ∈ stateSpaceBehavior L n m p A B C D ↔
      ∃ (u : EuclideanSpace ℝ (Fin L × Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)),
        w = (EuclideanSpace.sumEquivProd).symm
          (u, (stateSpaceBlockToeplitz L n m p A B C D).toEuclideanLin u +
            (stateSpaceObservabilityMatrix L n p A C).toEuclideanLin x₀) := by
  rw [stateSpaceBehavior_def, LinearMap.mem_range]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨u, x₀, hw⟩ ↦ ?_⟩
  · refine ⟨(EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2, ?_⟩
    rw [← hz, ← fromBlocks_one_zero_toEuclideanLin_apply]
    congr 1
    exact (ContinuousLinearEquiv.symm_apply_apply EuclideanSpace.sumEquivProd z).symm
  · refine ⟨(EuclideanSpace.sumEquivProd).symm (u, x₀), ?_⟩
    rw [fromBlocks_one_zero_toEuclideanLin_apply, ← hw]

/-- When the extended observability matrix has injective matrix-vector multiplication, the nominal
state-space behavior has dimension `L * m + n`. -/
theorem finrank_stateSpaceBehavior_of_injective (L n m p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (hObs : Function.Injective (stateSpaceObservabilityMatrix L n p A C).mulVec) :
    Module.finrank ℝ (stateSpaceBehavior L n m p A B C D) = L * m + n := by
  let Tu := stateSpaceBlockToeplitz L n m p A B C D
  let OL := stateSpaceObservabilityMatrix L n p A C
  let M : Matrix ((Fin L × Fin m) ⊕ (Fin L × Fin p)) ((Fin L × Fin m) ⊕ Fin n) ℝ :=
    Matrix.fromBlocks 1 0 Tu OL
  have hinj : Function.Injective M.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨u, x₀, rfl⟩ : ∃ u x₀, z = (EuclideanSpace.sumEquivProd).symm (u, x₀) :=
      ⟨(EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2,
        (ContinuousLinearEquiv.symm_apply_apply EuclideanSpace.sumEquivProd z).symm⟩
    rw [fromBlocks_one_zero_toEuclideanLin_apply] at hz
    have hu : u = 0 := by
      have h1 := congrArg (fun v ↦ (EuclideanSpace.sumEquivProd v).1) hz
      simpa using h1
    have hx₀ : x₀ = 0 := by
      have h2 := congrArg (fun v ↦ (EuclideanSpace.sumEquivProd v).2) hz
      simp only [map_zero, hu, zero_add] at h2
      have hx₀Vec : OL.mulVec x₀.ofLp = 0 := by
        simpa [Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using h2
      have hx₀Lp : x₀.ofLp = 0 := hObs (hx₀Vec.trans (Matrix.mulVec_zero OL).symm)
      ext j
      exact congrFun hx₀Lp j
    simp [hu, hx₀]
  rw [stateSpaceBehavior_def, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

/-- The exogenous noise covariance matrix induced by process noise covariance `SigmaXi` and
measurement noise covariance `SigmaEta`. -/
def stateSpaceExogenousCov (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (SigmaXi : Matrix (Fin n) (Fin n) ℝ)
    (SigmaEta : Matrix (Fin p) (Fin p) ℝ) :
    Matrix ((Fin L × Fin m) ⊕ (Fin L × Fin p)) ((Fin L × Fin m) ⊕ (Fin L × Fin p)) ℝ :=
  let Txi := stateSpaceNoiseToeplitz L n p A C
  Matrix.fromBlocks 0 0 0
    (Txi * ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaXi) * Txiᵀ +
      ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaEta))

/-- Definitional characterization of `stateSpaceExogenousCov`. -/
theorem stateSpaceExogenousCov_def (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (SigmaXi : Matrix (Fin n) (Fin n) ℝ)
    (SigmaEta : Matrix (Fin p) (Fin p) ℝ) :
    stateSpaceExogenousCov L n m p A C SigmaXi SigmaEta =
      Matrix.fromBlocks 0 0 0
        (stateSpaceNoiseToeplitz L n p A C *
          ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaXi) *
          (stateSpaceNoiseToeplitz L n p A C)ᵀ +
          ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaEta)) :=
  rfl

private theorem fromRows_zero_one_mul_mul_transpose {α β : Type*} [Fintype β]
    [DecidableEq β] (S : Matrix β β ℝ) :
    (Matrix.fromRows (0 : Matrix α β ℝ) 1) * S *
      (Matrix.fromRows (0 : Matrix α β ℝ) 1)ᵀ =
      Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 S := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]

/-- Helper lemma: embedding a lower-right positive-semidefinite block into a zero-padded block
matrix preserves positive semidefiniteness. -/
private theorem posSemidef_fromBlocks_zero_zero_zero {α β : Type*} [Finite α] [Finite β]
    {S : Matrix β β ℝ} (hS : S.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 S).PosSemidef := by
  classical
  have := Fintype.ofFinite β
  let E : Matrix (α ⊕ β) β ℝ := Matrix.fromRows 0 1
  have hEq : Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 S = E * S * Eᴴ := by
    simpa only [E, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (fromRows_zero_one_mul_mul_transpose (α := α) S).symm
  rw [hEq]
  exact hS.mul_mul_conjTranspose_same E

/-- The state-space exogenous covariance matrix is positive semidefinite whenever `SigmaXi` and
`SigmaEta` are positive semidefinite. -/
theorem posSemidef_stateSpaceExogenousCov (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {SigmaXi : Matrix (Fin n) (Fin n) ℝ}
    {SigmaEta : Matrix (Fin p) (Fin p) ℝ}
    (hXi : SigmaXi.PosSemidef) (hEta : SigmaEta.PosSemidef) :
    (stateSpaceExogenousCov L n m p A C SigmaXi SigmaEta).PosSemidef := by
  let Txi := stateSpaceNoiseToeplitz L n p A C
  have hKxi : ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaXi).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hXi
  have hKeta : ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaEta).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hEta
  have hTerm1 : (Txi * ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaXi) * Txiᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hKxi.mul_mul_conjTranspose_same Txi
  exact posSemidef_fromBlocks_zero_zero_zero (hTerm1.add hKeta)

/-- The Gaussian behavior associated with a stochastic LTI state-space model. -/
def stateSpaceGaussianBehavior (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (SigmaXi : Matrix (Fin n) (Fin n) ℝ)
    (SigmaEta : Matrix (Fin p) (Fin p) ℝ)
    (hXi : SigmaXi.PosSemidef) (hEta : SigmaEta.PosSemidef) :
    GaussianBehavior ((Fin L × Fin m) ⊕ (Fin L × Fin p)) where
  behavior := stateSpaceBehavior L n m p A B C D
  cov := stateSpaceExogenousCov L n m p A C SigmaXi SigmaEta
  cov_posSemidef := posSemidef_stateSpaceExogenousCov L n m p A C hXi hEta

/-- Definitional characterization of `stateSpaceGaussianBehavior`. -/
theorem stateSpaceGaussianBehavior_def (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (SigmaXi : Matrix (Fin n) (Fin n) ℝ)
    (SigmaEta : Matrix (Fin p) (Fin p) ℝ)
    (hXi : SigmaXi.PosSemidef) (hEta : SigmaEta.PosSemidef) :
    stateSpaceGaussianBehavior L n m p A B C D SigmaXi SigmaEta hXi hEta =
      { behavior := stateSpaceBehavior L n m p A B C D
        cov := stateSpaceExogenousCov L n m p A C SigmaXi SigmaEta
        cov_posSemidef := posSemidef_stateSpaceExogenousCov L n m p A C hXi hEta } :=
  rfl

/-- The nominal behavior of `stateSpaceGaussianBehavior` is `stateSpaceBehavior`. -/
@[simp, grind =]
theorem stateSpaceGaussianBehavior_behavior (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (SigmaXi : Matrix (Fin n) (Fin n) ℝ)
    (SigmaEta : Matrix (Fin p) (Fin p) ℝ)
    (hXi : SigmaXi.PosSemidef) (hEta : SigmaEta.PosSemidef) :
    (stateSpaceGaussianBehavior L n m p A B C D SigmaXi SigmaEta hXi hEta).behavior =
      stateSpaceBehavior L n m p A B C D :=
  rfl

/-- The covariance matrix of `stateSpaceGaussianBehavior` is `stateSpaceExogenousCov`. -/
@[simp, grind =]
theorem stateSpaceGaussianBehavior_cov (L n m p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (SigmaXi : Matrix (Fin n) (Fin n) ℝ)
    (SigmaEta : Matrix (Fin p) (Fin p) ℝ)
    (hXi : SigmaXi.PosSemidef) (hEta : SigmaEta.PosSemidef) :
    (stateSpaceGaussianBehavior L n m p A B C D SigmaXi SigmaEta hXi hEta).cov =
      stateSpaceExogenousCov L n m p A C SigmaXi SigmaEta :=
  rfl

/-- Helper lemma: embedding a centered Gaussian vector into the second block of a direct sum
yields a block-diagonal zero-padded covariance matrix. -/
private theorem hasLaw_embedSnd_multivariateGaussian {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ β} {S : Matrix β β ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd).symm ((0 : EuclideanSpace ℝ α), Z ω))
      (multivariateGaussian 0 (Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 S)) P := by
  let E : Matrix (α ⊕ β) β ℝ := Matrix.fromRows 0 1
  have hFun : (fun ω ↦ (EuclideanSpace.sumEquivProd).symm ((0 : EuclideanSpace ℝ α), Z ω)) =
      fun ω ↦ E.toEuclideanLin (Z ω) + 0 := by
    funext ω
    ext (i | j)
    · simp [E, Matrix.toLpLin_apply, EuclideanSpace.sumEquivProd]
    · simp [E, Matrix.toLpLin_apply, EuclideanSpace.sumEquivProd]
  have hCov : E * S * Eᵀ = Matrix.fromBlocks (0 : Matrix α α ℝ) 0 0 S :=
    fromRows_zero_one_mul_mul_transpose S
  rw [hFun]
  have hAff : HasLaw (fun z : EuclideanSpace ℝ β ↦ E.toEuclideanLin z + 0)
      (multivariateGaussian (E.toEuclideanLin 0 + 0) (E * S * Eᵀ))
      (multivariateGaussian 0 S) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hS E 0⟩
  have hComp := hAff.comp hZ
  simpa only [map_zero, add_zero, hCov, Function.comp_def] using hComp

private theorem hasLaw_toEuclideanLin {α β Ω : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ α} {S : Matrix α α ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 S) P) (M : Matrix β α ℝ) :
    HasLaw (fun ω ↦ M.toEuclideanLin (X ω)) (multivariateGaussian 0 (M * S * Mᵀ)) P := by
  have hAff : HasLaw (fun z : EuclideanSpace ℝ α ↦ M.toEuclideanLin z + 0)
      (multivariateGaussian (M.toEuclideanLin 0 + 0) (M * S * Mᵀ))
      (multivariateGaussian 0 S) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hS M 0⟩
  simpa only [map_zero, add_zero, Function.comp_def] using hAff.comp hX

private theorem measurable_stack {L d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Fin L → EuclideanSpace ℝ (Fin d)) (hX : ∀ t, Measurable (fun ω ↦ X ω t)) :
    Measurable (fun ω ↦ WithLp.toLp 2 fun ti : Fin L × Fin d ↦ X ω ti.1 ti.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin L × Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun ti ↦ (EuclideanSpace.proj ti.2).continuous.measurable.comp (hX ti.1))

/-- A stacked stochastic state-space trajectory with independent Gaussian process and measurement
noises admits a pointwise Gaussian decomposition with respect to `stateSpaceGaussianBehavior`. -/
theorem hasPointwiseGaussianDecomposition_stateSpace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L n m p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {SigmaXi : Matrix (Fin n) (Fin n) ℝ} {SigmaEta : Matrix (Fin p) (Fin p) ℝ}
    (hXi : SigmaXi.PosSemidef) (hEta : SigmaEta.PosSemidef)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (hx₀ : Measurable x₀)
    (u : Ω → EuclideanSpace ℝ (Fin L × Fin m)) (hu : Measurable u)
    (ξ : Ω → EuclideanSpace ℝ (Fin L × Fin n)) (hξMeas : Measurable ξ)
    (hξ : HasLaw ξ (multivariateGaussian 0 ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaXi)) P)
    (η : Ω → EuclideanSpace ℝ (Fin L × Fin p)) (hηMeas : Measurable η)
    (hη : HasLaw η (multivariateGaussian 0 ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaEta)) P)
    (hIndep : IndepFun ξ η P)
    (y : Ω → EuclideanSpace ℝ (Fin L × Fin p))
    (hy : ∀ ω, y ω =
      (stateSpaceObservabilityMatrix L n p A C).toEuclideanLin (x₀ ω) +
        (stateSpaceBlockToeplitz L n m p A B C D).toEuclideanLin (u ω) +
        (stateSpaceNoiseToeplitz L n p A C).toEuclideanLin (ξ ω) + η ω) :
    HasPointwiseGaussianDecomposition
      (stateSpaceGaussianBehavior L n m p A B C D SigmaXi SigmaEta hXi hEta) P
      (fun ω ↦ (EuclideanSpace.sumEquivProd).symm (u ω, y ω)) := by
  let Tu := stateSpaceBlockToeplitz L n m p A B C D
  let OL := stateSpaceObservabilityMatrix L n p A C
  let Txi := stateSpaceNoiseToeplitz L n p A C
  let wBar : Ω → EuclideanSpace ℝ ((Fin L × Fin m) ⊕ (Fin L × Fin p)) :=
    fun ω ↦ (Matrix.fromBlocks 1 0 Tu OL).toEuclideanLin
      ((EuclideanSpace.sumEquivProd).symm (u ω, x₀ ω))
  let e₂ : Ω → EuclideanSpace ℝ (Fin L × Fin p) := fun ω ↦ Txi.toEuclideanLin (ξ ω) + η ω
  let e : Ω → EuclideanSpace ℝ ((Fin L × Fin m) ⊕ (Fin L × Fin p)) :=
    fun ω ↦ (EuclideanSpace.sumEquivProd).symm (0, e₂ ω)
  have hwBarMem : ∀ ω, wBar ω ∈
      (stateSpaceGaussianBehavior L n m p A B C D SigmaXi SigmaEta hXi hEta).behavior := by
    intro ω
    rw [stateSpaceGaussianBehavior_behavior, stateSpaceBehavior_def, LinearMap.mem_range]
    exact ⟨(EuclideanSpace.sumEquivProd).symm (u ω, x₀ ω), rfl⟩
  have hKxi : ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaXi).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hXi
  have hKeta : ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaEta).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hEta
  have hTxiLaw := hasLaw_toEuclideanLin hKxi hξ Txi
  have hTerm1 : (Txi * ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaXi) * Txiᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hKxi.mul_mul_conjTranspose_same Txi
  have he₂Law : HasLaw e₂
      (multivariateGaussian 0
        (Txi * ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaXi) * Txiᵀ +
          ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaEta))) P := by
    have hAdd := (hIndep.comp (by fun_prop) measurable_id).hasLaw_fun_add hTxiLaw hη
    rwa [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hTerm1 hKeta,
      zero_add] at hAdd
  have heLaw : HasLaw e
      (multivariateGaussian 0
        (stateSpaceGaussianBehavior L n m p A B C D SigmaXi SigmaEta hXi hEta).cov) P := by
    rw [stateSpaceGaussianBehavior_cov, stateSpaceExogenousCov_def]
    exact hasLaw_embedSnd_multivariateGaussian (hTerm1.add hKeta) he₂Law
  refine ⟨wBar, e, by fun_prop, by fun_prop, hwBarMem, heLaw, fun ω ↦ ?_⟩
  dsimp only [wBar, e, e₂]
  rw [fromBlocks_one_zero_toEuclideanLin_apply, ← map_add, Prod.mk_add_mk, add_zero]
  congr 1
  ext : 1
  · rfl
  · rw [hy ω]; dsimp only [Tu, OL, Txi]; abel

/-- A stacked stochastic state-space trajectory admits a Gaussian decomposition with respect to
`stateSpaceGaussianBehavior`. -/
theorem hasGaussianDecomposition_stateSpace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L n m p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {SigmaXi : Matrix (Fin n) (Fin n) ℝ} {SigmaEta : Matrix (Fin p) (Fin p) ℝ}
    (hXi : SigmaXi.PosSemidef) (hEta : SigmaEta.PosSemidef)
    (x₀ : Ω → EuclideanSpace ℝ (Fin n)) (hx₀ : Measurable x₀)
    (u : Ω → EuclideanSpace ℝ (Fin L × Fin m)) (hu : Measurable u)
    (ξ : Ω → EuclideanSpace ℝ (Fin L × Fin n)) (hξMeas : Measurable ξ)
    (hξ : HasLaw ξ (multivariateGaussian 0 ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaXi)) P)
    (η : Ω → EuclideanSpace ℝ (Fin L × Fin p)) (hηMeas : Measurable η)
    (hη : HasLaw η (multivariateGaussian 0 ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ SigmaEta)) P)
    (hIndep : IndepFun ξ η P)
    (y : Ω → EuclideanSpace ℝ (Fin L × Fin p))
    (hy : ∀ ω, y ω =
      (stateSpaceObservabilityMatrix L n p A C).toEuclideanLin (x₀ ω) +
        (stateSpaceBlockToeplitz L n m p A B C D).toEuclideanLin (u ω) +
        (stateSpaceNoiseToeplitz L n p A C).toEuclideanLin (ξ ω) + η ω) :
    HasGaussianDecomposition
      (stateSpaceGaussianBehavior L n m p A B C D SigmaXi SigmaEta hXi hEta) P
      (fun ω ↦ (EuclideanSpace.sumEquivProd).symm (u ω, y ω)) :=
  (hasPointwiseGaussianDecomposition_stateSpace P L n m p A B C D hXi hEta x₀ hx₀ u hu ξ hξMeas
    hξ η hηMeas hη hIndep y hy).hasGaussianDecomposition

private def piLpEuclideanEquiv (L d : ℕ) :
    PiLp 2 (fun _ : Fin L ↦ EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin L × Fin d) where
  toFun v := WithLp.toLp 2 fun ti : Fin L × Fin d ↦ v ti.1 ti.2
  invFun z := WithLp.toLp 2 fun t : Fin L ↦ WithLp.toLp 2 fun i : Fin d ↦ z (t, i)
  map_add' _ _ := by ext ⟨_, _⟩; simp
  map_smul' _ _ := by ext ⟨_, _⟩; simp
  left_inv _ := by ext _ _; simp
  right_inv _ := by ext ⟨_, _⟩; simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp

private theorem hasLaw_stack_of_iIndepFun {L d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (X : Ω → Fin L → EuclideanSpace ℝ (Fin d))
    (hXMeas : ∀ t, Measurable (fun ω ↦ X ω t))
    (hXIndep : iIndepFun (fun t ω ↦ X ω t) P)
    (hXLaw : ∀ t, HasLaw (fun ω ↦ X ω t) (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun ti : Fin L × Fin d ↦ X ω ti.1 ti.2)
      (multivariateGaussian 0 ((1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ S)) P := by
  let XStack : Ω → EuclideanSpace ℝ (Fin L × Fin d) :=
    fun ω ↦ WithLp.toLp 2 fun ti : Fin L × Fin d ↦ X ω ti.1 ti.2
  let XPi : Ω → PiLp 2 (fun _ : Fin L ↦ EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ WithLp.toLp 2 fun t : Fin L ↦ X ω t
  have hXStackMeas : Measurable XStack := measurable_stack X hXMeas
  have hXPiMeas : Measurable XPi :=
    (PiLp.continuous_toLp 2 (fun _ : Fin L ↦ EuclideanSpace ℝ (Fin d))).measurable.comp
      (measurable_pi_iff.mpr hXMeas)
  refine ⟨hXStackMeas.aemeasurable, ?_⟩
  have hProb1 : IsProbabilityMeasure (P.map XStack) :=
    (Measure.isProbabilityMeasure_map_iff hXStackMeas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext z
  let e := piLpEuclideanEquiv L d
  have hChar1 : charFun (P.map XStack) z = charFun (P.map XPi) (e.symm z) := by
    change charFun (P.map (e ∘ XPi)) z = _
    rw [← Measure.map_map e.continuous.measurable hXPiMeas, charFun_apply, charFun_apply,
      integral_map e.continuous.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hinner : ⟪e u, z⟫ = ⟪u, e.symm z⟫ := by
      conv_lhs => rw [← e.apply_symm_apply z]
      exact e.inner_map_map u (e.symm z)
    rw [hinner]
  have hCharPi : charFun (P.map XPi) (e.symm z) =
      ∏ t : Fin L, charFun (P.map (fun ω ↦ X ω t)) (e.symm z t) :=
    (iIndepFun_iff_charFun_pi (fun t ↦ (hXMeas t).aemeasurable)).mp hXIndep (e.symm z)
  rw [hChar1, hCharPi, charFun_multivariateGaussian (Matrix.PosSemidef.one.kronecker hS)]
  have hTerm (t : Fin L) : charFun (P.map (fun ω ↦ X ω t)) (e.symm z t) =
      Complex.exp (- (((e.symm z t ⬝ᵥ S *ᵥ e.symm z t : ℝ) : ℂ) / 2)) := by
    rw [(hXLaw t).map_eq, charFun_multivariateGaussian hS]
    simp
  simp_rw [hTerm, ← Complex.exp_sum]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum]
  congr 3
  have heSymm (t : Fin L) (j : Fin d) : (e.symm z t) j = z (t, j) := rfl
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, heSymm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single t (fun s _ hs ↦ by simp [Ne.symm hs])
    (fun h ↦ absurd (Finset.mem_univ t) h)]
  simp

/-- Single-step stochastic LTI state-space realization: if `x`, `uStep`, `ξStep`, `ηStep`, `yStep`
satisfy the discrete-time stochastic state-space equations with independent i.i.d. Gaussian process
and measurement noise sequences, then the stacked trajectory admits a Gaussian decomposition. -/
theorem hasGaussianDecomposition_stateSpace_of_step {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L n m p : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {SigmaXi : Matrix (Fin n) (Fin n) ℝ} {SigmaEta : Matrix (Fin p) (Fin p) ℝ}
    (hXi : SigmaXi.PosSemidef) (hEta : SigmaEta.PosSemidef)
    (x : Ω → ℕ → EuclideanSpace ℝ (Fin n)) (hx₀ : Measurable (fun ω ↦ x ω 0))
    (uStep : Ω → Fin L → EuclideanSpace ℝ (Fin m)) (hu : ∀ t, Measurable (fun ω ↦ uStep ω t))
    (ξStep : Ω → Fin L → EuclideanSpace ℝ (Fin n)) (hξMeas : ∀ t, Measurable (fun ω ↦ ξStep ω t))
    (hξIndep : iIndepFun (fun t ω ↦ ξStep ω t) P)
    (hξLaw : ∀ t, HasLaw (fun ω ↦ ξStep ω t) (multivariateGaussian 0 SigmaXi) P)
    (ηStep : Ω → Fin L → EuclideanSpace ℝ (Fin p)) (hηMeas : ∀ t, Measurable (fun ω ↦ ηStep ω t))
    (hηIndep : iIndepFun (fun t ω ↦ ηStep ω t) P)
    (hηLaw : ∀ t, HasLaw (fun ω ↦ ηStep ω t) (multivariateGaussian 0 SigmaEta) P)
    (hNoiseIndep : IndepFun
      (fun ω ↦ WithLp.toLp 2 fun ti : Fin L × Fin n ↦ ξStep ω ti.1 ti.2)
      (fun ω ↦ WithLp.toLp 2 fun ti : Fin L × Fin p ↦ ηStep ω ti.1 ti.2) P)
    (yStep : Ω → Fin L → EuclideanSpace ℝ (Fin p))
    (hxStep : ∀ ω (t : Fin L),
      x ω (t.val + 1) = A.toEuclideanLin (x ω t.val) + B.toEuclideanLin (uStep ω t) + ξStep ω t)
    (hyStep : ∀ ω (t : Fin L),
      yStep ω t = C.toEuclideanLin (x ω t.val) + D.toEuclideanLin (uStep ω t) + ηStep ω t) :
    HasGaussianDecomposition
      (stateSpaceGaussianBehavior L n m p A B C D SigmaXi SigmaEta hXi hEta) P
      (fun ω ↦ (EuclideanSpace.sumEquivProd).symm
        (WithLp.toLp 2 fun sj : Fin L × Fin m ↦ uStep ω sj.1 sj.2,
         WithLp.toLp 2 fun ti : Fin L × Fin p ↦ yStep ω ti.1 ti.2)) :=
  hasGaussianDecomposition_stateSpace P L n m p A B C D hXi hEta
    (fun ω ↦ x ω 0) hx₀ _ (measurable_stack uStep hu)
    _ (measurable_stack ξStep hξMeas) (hasLaw_stack_of_iIndepFun hXi ξStep hξMeas hξIndep hξLaw)
    _ (measurable_stack ηStep hηMeas) (hasLaw_stack_of_iIndepFun hEta ηStep hηMeas hηIndep hηLaw)
    hNoiseIndep _ (fun ω ↦ stateSpaceOutput_eq_observability_add_toeplitz A B C D
      (x ω) (uStep ω) (ξStep ω) (ηStep ω) (yStep ω) (hxStep ω) (hyStep ω))

end StateSpace

/-! ### Kernel Representation Equivalence -/

section KernelEquivalence

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The residual covariance matrix `Σ^e - Σ^e Rᵀ (R Σ^e Rᵀ)† R Σ^e` appearing in the kernel
representation equivalence. -/
def kernelConditionalCov (gb : GaussianBehavior ι) (R : Matrix κ ι ℝ) : Matrix ι ι ℝ :=
  gb.cov - gb.cov * Rᵀ * (R * gb.cov * Rᵀ).pinv * R * gb.cov

/-- Definitional characterization of `kernelConditionalCov`. -/
theorem kernelConditionalCov_def (gb : GaussianBehavior ι) (R : Matrix κ ι ℝ) :
    kernelConditionalCov gb R =
      gb.cov - gb.cov * Rᵀ * (R * gb.cov * Rᵀ).pinv * R * gb.cov :=
  rfl

private theorem pinv_eq_covariancePseudoInverse {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.PosSemidef) :
    M.pinv = M.covariancePseudoInverse :=
  Matrix.eq_covariancePseudoInverse_of_penrose hM
    (Matrix.mul_pinv_mul_self M) (Matrix.pinv_mul_self_mul_pinv M)
    (Matrix.isHermitian_mul_pinv M) (Matrix.isHermitian_pinv_mul M)

private theorem isHermitian_pinv_of_isHermitian {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) : M.pinv.IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hM.eq]

private def kernelJointCov (gb : GaussianBehavior ι) (R : Matrix κ ι ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks gb.cov (gb.cov * Rᵀ) (R * gb.cov) (R * gb.cov * Rᵀ)

omit [Fintype κ] in
private theorem posSemidef_kernelJointCov {κ' : Type*} [Finite κ']
    (gb : GaussianBehavior ι) (R : Matrix κ' ι ℝ) :
    (kernelJointCov gb R).PosSemidef := by
  have := Fintype.ofFinite κ'
  have heq : kernelJointCov gb R =
      Matrix.fromRows (1 : Matrix ι ι ℝ) R * gb.cov *
        (Matrix.fromRows (1 : Matrix ι ι ℝ) R)ᴴ := by
    ext (i | i) (j | j) <;> simp [kernelJointCov, Matrix.mul_apply, Matrix.one_apply]
  rw [heq]
  exact gb.cov_posSemidef.mul_mul_conjTranspose_same (Matrix.fromRows (1 : Matrix ι ι ℝ) R)

/-- The residual covariance `kernelConditionalCov gb R` is positive semidefinite for any kernel
matrix `R`. -/
theorem posSemidef_kernelConditionalCov (gb : GaussianBehavior ι) (R : Matrix κ ι ℝ) :
    (kernelConditionalCov gb R).PosSemidef := by
  classical
  have hJ : (kernelJointCov gb R).PosSemidef := posSemidef_kernelJointCov gb R
  have hS : (R * gb.cov * Rᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      gb.cov_posSemidef.mul_mul_conjTranspose_same R
  have hcond : (kernelJointCov gb R).gaussianCondCov.PosSemidef := hJ.gaussianCondCov
  have heq : (kernelJointCov gb R).gaussianCondCov = kernelConditionalCov gb R := by
    rw [Matrix.gaussianCondCov_def, kernelConditionalCov_def]
    change gb.cov - (gb.cov * Rᵀ) * (R * gb.cov * Rᵀ).covariancePseudoInverse * (R * gb.cov) = _
    rw [← pinv_eq_covariancePseudoInverse hS]
    simp only [Matrix.mul_assoc]
  rwa [heq] at hcond

/-- Left multiplication by `R` annihilates `kernelConditionalCov gb R`. -/
theorem mul_kernelConditionalCov_eq_zero (gb : GaussianBehavior ι) (R : Matrix κ ι ℝ) :
    R * kernelConditionalCov gb R = 0 := by
  classical
  have hJ : (kernelJointCov gb R).PosSemidef := posSemidef_kernelJointCov gb R
  have hS : (R * gb.cov * Rᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      gb.cov_posSemidef.mul_mul_conjTranspose_same R
  have hcancel := hJ.toBlocks₁₂_mul_covariancePseudoInverse_mul
  change (gb.cov * Rᵀ) * (R * gb.cov * Rᵀ).covariancePseudoInverse * (R * gb.cov * Rᵀ) =
    gb.cov * Rᵀ at hcancel
  rw [← pinv_eq_covariancePseudoInverse hS] at hcancel
  have hSt : (R * gb.cov * Rᵀ)ᵀ = R * gb.cov * Rᵀ := hS.isHermitian.eq
  have hSpinT : (R * gb.cov * Rᵀ).pinvᵀ = (R * gb.cov * Rᵀ).pinv :=
    (isHermitian_pinv_of_isHermitian hS.isHermitian).eq
  have ht := congrArg Matrix.transpose hcancel
  rw [Matrix.transpose_mul, hSt, Matrix.transpose_mul, hSpinT] at ht
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, gb.cov_transpose,
    Matrix.mul_assoc] at ht
  rw [kernelConditionalCov_def, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  rw [ht, sub_self]

/-- Forward kernel representation implication for random trajectories: if `w` admits a Gaussian
decomposition for `gb` and `ker R = gb.behavior`, then `R w ~ N(0, R Σ^e Rᵀ)`. -/
theorem hasLaw_kernel_of_hasGaussianDecomposition [DecidableEq κ] {gb : GaussianBehavior ι}
    {R : Matrix κ ι ℝ} (hR : LinearMap.ker R.toEuclideanLin = gb.behavior)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → EuclideanSpace ℝ ι} (hdec : HasGaussianDecomposition gb P w) :
    HasLaw (fun ω ↦ R.toEuclideanLin (w ω))
      (multivariateGaussian 0 (R * gb.cov * Rᵀ)) P := by
  rcases hdec with ⟨wBar, e, _, _, hmem, heLaw, hsum⟩
  have hReLaw := hasLaw_toEuclideanLin gb.cov_posSemidef heLaw R
  refine hReLaw.congr ?_
  filter_upwards [hmem] with ω hω
  have hker : R.toEuclideanLin (wBar ω) = 0 := by
    rw [← LinearMap.mem_ker, hR]
    exact hω
  rw [hsum ω, map_add, hker, zero_add]

/-- Explicit product-space realization for the converse of kernel representation equivalence:
if `R w ~ N(0, R Σ^e Rᵀ)`, then on `Ω × EuclideanSpace ℝ ι` equipped with `P × N(0, Q)`
where `Q = kernelConditionalCov gb R`, `w p.1 = wBar p + e p` with `e ~ N(0, Σ^e)` and
`wBar p ∈ gb.behavior` almost surely. -/
theorem exists_hasGaussianDecomposition_prod_of_hasLaw_kernel [DecidableEq κ]
    {gb : GaussianBehavior ι} {R : Matrix κ ι ℝ}
    (hR : LinearMap.ker R.toEuclideanLin = gb.behavior)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → EuclideanSpace ℝ ι} (hwMeas : Measurable w)
    (hwKer : HasLaw (fun ω ↦ R.toEuclideanLin (w ω))
      (multivariateGaussian 0 (R * gb.cov * Rᵀ)) P) :
    let S := R * gb.cov * Rᵀ
    let Q := kernelConditionalCov gb R
    let P' := P.prod (multivariateGaussian 0 Q)
    let e : Ω × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun p ↦ (gb.cov * Rᵀ * S.pinv * R).toEuclideanLin (w p.1) + p.2
    let wBar : Ω × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun p ↦ w p.1 - e p
    Measurable wBar ∧ Measurable e ∧ (∀ᵐ p ∂P', wBar p ∈ gb.behavior) ∧
      HasLaw e (multivariateGaussian 0 gb.cov) P' ∧ (∀ p, w p.1 = wBar p + e p) := by
  intro S Q P' e wBar
  have hS : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      gb.cov_posSemidef.mul_mul_conjTranspose_same R
  have hQ : Q.PosSemidef := posSemidef_kernelConditionalCov gb R
  let K : Matrix ι κ ℝ := gb.cov * Rᵀ * S.pinv
  have hRwP' : HasLaw (fun p : Ω × EuclideanSpace ℝ ι ↦ R.toEuclideanLin (w p.1))
      (multivariateGaussian 0 S) P' :=
    hwKer.comp MeasureTheory.measurePreserving_fst.hasLaw
  have hZetaP' : HasLaw (fun p : Ω × EuclideanSpace ℝ ι ↦ p.2)
      (multivariateGaussian 0 Q) P' :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hKRwP' := hasLaw_toEuclideanLin hS hRwP' K
  have hIndep : IndepFun
      (fun p : Ω × EuclideanSpace ℝ ι ↦ K.toEuclideanLin (R.toEuclideanLin (w p.1)))
      (fun p : Ω × EuclideanSpace ℝ ι ↦ p.2) P' :=
    indepFun_prod (X := fun ω ↦ K.toEuclideanLin (R.toEuclideanLin (w ω))) (Y := id)
      (by fun_prop) measurable_id
  have hKSK : (K * S * Kᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same K
  have hKSKAddQ : K * S * Kᵀ + Q = gb.cov := by
    have hSpinT : S.pinvᵀ = S.pinv := (isHermitian_pinv_of_isHermitian hS.isHermitian).eq
    have hKT : Kᵀ = S.pinv * R * gb.cov := by
      simp [K, Matrix.transpose_mul, hSpinT, gb.cov_transpose, Matrix.mul_assoc]
    calc K * S * Kᵀ + Q
        = K * S * (S.pinv * R * gb.cov) + Q := by rw [hKT]
      _ = gb.cov * Rᵀ * (S.pinv * S * S.pinv) * R * gb.cov + Q := by
          simp only [K, Matrix.mul_assoc]
      _ = gb.cov * Rᵀ * S.pinv * R * gb.cov + Q := by
          rw [Matrix.pinv_mul_self_mul_pinv S]
      _ = gb.cov := add_sub_cancel _ _
  have heLaw : HasLaw e (multivariateGaussian 0 gb.cov) P' := by
    have heEq : e = fun p ↦ K.toEuclideanLin (R.toEuclideanLin (w p.1)) + p.2 := by
      funext p
      change (gb.cov * Rᵀ * S.pinv * R).toEuclideanLin (w p.1) + p.2 =
        K.toEuclideanLin (R.toEuclideanLin (w p.1)) + p.2
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [heEq]
    have hAdd := hIndep.hasLaw_fun_add hKRwP' hZetaP'
    rwa [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hKSK hQ,
      zero_add, hKSKAddQ] at hAdd
  have hMem : ∀ᵐ p ∂P', wBar p ∈ gb.behavior := by
    let M : Matrix κ κ ℝ := 1 - R * K
    have hMS : M * S * Mᵀ = 0 := by
      have h1 : M * S = 0 := by
        calc (1 - R * K) * S
            = S - S * S.pinv * S := by
              simp only [K, S, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.mul_pinv_mul_self S, sub_self]
      rw [h1, Matrix.zero_mul]
    have hT1 : HasLaw (fun p : Ω × EuclideanSpace ℝ ι ↦ M.toEuclideanLin (R.toEuclideanLin (w p.1)))
        (Measure.dirac 0) P' := by
      have h := hasLaw_toEuclideanLin hS hRwP' M
      rwa [hMS, TauCeti.Probability.multivariateGaussian_zero_right] at h
    have hT2 : HasLaw (fun p : Ω × EuclideanSpace ℝ ι ↦ R.toEuclideanLin p.2)
        (Measure.dirac 0) P' := by
      have h := hasLaw_toEuclideanLin hQ hZetaP' R
      have hRQ : R * Q * Rᵀ = 0 := by
        rw [mul_kernelConditionalCov_eq_zero gb R, Matrix.zero_mul]
      rwa [hRQ, TauCeti.Probability.multivariateGaussian_zero_right] at h
    filter_upwards [hT1.ae_eq_of_dirac, hT2.ae_eq_of_dirac] with p hp1 hp2
    rw [← hR, LinearMap.mem_ker]
    have hMsub (z : EuclideanSpace ℝ κ) :
        M.toEuclideanLin z = z - (R * K).toEuclideanLin z := by
      ext i
      simp [M, Matrix.toLpLin_apply]
    have hRWbar : R.toEuclideanLin (wBar p) =
        M.toEuclideanLin (R.toEuclideanLin (w p.1)) - R.toEuclideanLin p.2 := by
      rw [hMsub]
      simp only [wBar, e, map_sub, map_add]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same]
      simp only [K, Matrix.mul_assoc]
      abel
    have hp1' : M.toEuclideanLin (R.toEuclideanLin (w p.1)) = 0 := hp1
    have hp2' : R.toEuclideanLin p.2 = 0 := hp2
    rw [hRWbar, hp1', hp2', sub_zero]
  exact ⟨by fun_prop, by fun_prop, hMem, heLaw, fun p ↦ (sub_add_cancel (w p.1) (e p)).symm⟩

/-- Pointwise product-space realization for the converse of kernel representation equivalence:
modifying on the null set produces a decomposition where `wBar p ∈ gb.behavior` holds at every
sample point `p`. -/
theorem exists_hasGaussianDecomposition_everywhere_prod [DecidableEq κ] {gb : GaussianBehavior ι}
    {R : Matrix κ ι ℝ} (hR : LinearMap.ker R.toEuclideanLin = gb.behavior)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : Ω → EuclideanSpace ℝ ι} (hwMeas : Measurable w)
    (hwKer : HasLaw (fun ω ↦ R.toEuclideanLin (w ω))
      (multivariateGaussian 0 (R * gb.cov * Rᵀ)) P) :
    HasPointwiseGaussianDecomposition gb
      (P.prod (multivariateGaussian 0 (kernelConditionalCov gb R)))
      (fun p : Ω × EuclideanSpace ℝ ι ↦ w p.1) := by
  rcases exists_hasGaussianDecomposition_prod_of_hasLaw_kernel hR hwMeas hwKer with
    ⟨hwBarMeas, heMeas, hMem, heLaw, hSum⟩
  exact HasGaussianDecomposition.pointwise ⟨_, _, hwBarMeas, heMeas, hMem, heLaw, hSum⟩

/-- Measure-level kernel representation equivalence: for any kernel representation `R` of
`gb.behavior` and any probability measure `μ` on trajectory space, `μ` is admissible for `gb`
if and only if `μ.map R.toEuclideanLin = N(0, R Σ^e Rᵀ)`. -/
theorem kernel_equivalence_measure [DecidableEq κ] {gb : GaussianBehavior ι} {R : Matrix κ ι ℝ}
    (hR : LinearMap.ker R.toEuclideanLin = gb.behavior)
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] :
    IsAdmissibleTrajectoryLaw gb μ ↔
      μ.map R.toEuclideanLin = multivariateGaussian 0 (R * gb.cov * Rᵀ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨P, hmem, heLaw, hsumLaw⟩
    let w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦ p.1 + p.2
    have hdec : HasGaussianDecomposition gb P w :=
      ⟨Prod.fst, Prod.snd, measurable_fst, measurable_snd, hmem, heLaw, fun _ ↦ rfl⟩
    have hRw := hasLaw_kernel_of_hasGaussianDecomposition hR hdec
    have hRw' : HasLaw (fun p ↦ R.toEuclideanLin (w p)) (μ.map R.toEuclideanLin) P :=
      (hasLaw_map (by fun_prop)).comp hsumLaw
    exact hRw'.map_eq.symm.trans hRw.map_eq
  · have hidKer : HasLaw (fun x : EuclideanSpace ℝ ι ↦ R.toEuclideanLin x)
        (multivariateGaussian 0 (R * gb.cov * Rᵀ)) μ :=
      ⟨by fun_prop, h⟩
    have hPoint := exists_hasGaussianDecomposition_everywhere_prod hR measurable_id hidKer
    exact IsAdmissibleTrajectoryLaw.of_hasGaussianDecomposition
      MeasureTheory.measurePreserving_fst.hasLaw hPoint.hasGaussianDecomposition

/-- Existence of a minimal surjective kernel representation `R` for any linear subspace
`B : Submodule ℝ (EuclideanSpace ℝ ι)`. -/
theorem exists_kernelRepresentation (B : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ∃ R : Matrix (Fin (Fintype.card ι - Module.finrank ℝ B)) ι ℝ,
      LinearMap.ker R.toEuclideanLin = B ∧ Function.Surjective R.toEuclideanLin := by
  let c : ℕ := Fintype.card ι - Module.finrank ℝ B
  have hcard : Module.finrank ℝ Bᗮ = c := by
    have hsum := Submodule.finrank_add_finrank_orthogonal B
    rw [finrank_euclideanSpace] at hsum
    omega
  let b : OrthonormalBasis (Fin c) ℝ Bᗮ := (stdOrthonormalBasis ℝ Bᗮ).reindex (finCongr hcard)
  let R : Matrix (Fin c) ι ℝ := Matrix.of fun i j ↦ (b i : EuclideanSpace ℝ ι) j
  have hRapply (x : EuclideanSpace ℝ ι) (i : Fin c) :
      R.toEuclideanLin x i = ⟪(b i : EuclideanSpace ℝ ι), x⟫ := by
    simp only [R, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨R, ?_, ?_⟩
  · ext x
    have hBorth : (Bᗮ)ᗮ = B := Submodule.orthogonal_orthogonal B
    rw [LinearMap.mem_ker]
    conv_rhs => rw [← hBorth]
    rw [Submodule.mem_orthogonal]
    refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
    · have hyRepr : ∑ i : Fin c, b.repr ⟨y, hy⟩ i • (b i : EuclideanSpace ℝ ι) = y := by
        simpa using congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
      rw [← hyRepr, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left, ← hRapply x i, hx]
      simp
    · ext i
      rw [hRapply x i, PiLp.zero_apply]
      exact hx (b i : EuclideanSpace ℝ ι) (b i).property
  · intro y
    have hy' : ∃ x : EuclideanSpace ℝ ι,
        R.toEuclideanLin x = WithLp.toLp 2 (fun i : Fin c ↦ y i) := by
      refine ⟨∑ k : Fin c, y k • (b k : EuclideanSpace ℝ ι), ?_⟩
      ext i
      rw [hRapply, inner_sum]
      have hortho (k : Fin c) :
          ⟪(b i : EuclideanSpace ℝ ι), y k • (b k : EuclideanSpace ℝ ι)⟫ =
            if i = k then y k else 0 := by
        rw [real_inner_smul_right]
        change y k * ⟪b i, b k⟫ = _
        rw [orthonormal_iff_ite.mp b.orthonormal i k]
        split_ifs <;> simp
      simp [hortho]
    obtain ⟨x, hx⟩ := hy'
    exact ⟨x, by ext i; simpa using congrArg (fun v ↦ v i) hx⟩

end KernelEquivalence

/-- Any random trajectory whose law is admissible for `gb` admits a pointwise Gaussian
decomposition on a measure-preserving probability space extension. -/
theorem IsAdmissibleTrajectoryLaw.exists_extension {ι : Type u} [Fintype ι] [DecidableEq ι]
    {gb : GaussianBehavior ι} {μ : Measure (EuclideanSpace ℝ ι)}
    (hadm : IsAdmissibleTrajectoryLaw gb μ)
    {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (w : Ω → EuclideanSpace ℝ ι) (hwMeas : Measurable w) (hwLaw : HasLaw w μ P) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (π : Ω' → Ω),
      MeasurePreserving π P' P ∧ HasPointwiseGaussianDecomposition gb P' (w ∘ π) := by
  have hμProb : IsProbabilityMeasure μ := hadm.isProbabilityMeasure
  obtain ⟨R, hRker, _⟩ := exists_kernelRepresentation gb.behavior
  have hMap : μ.map R.toEuclideanLin = multivariateGaussian 0 (R * gb.cov * Rᵀ) :=
    (kernel_equivalence_measure hRker).mp hadm
  have hwKer : HasLaw (fun ω ↦ R.toEuclideanLin (w ω))
      (multivariateGaussian 0 (R * gb.cov * Rᵀ)) P := by
    have hComp : HasLaw (fun ω ↦ R.toEuclideanLin (w ω)) (μ.map R.toEuclideanLin) P :=
      (hasLaw_map (by fun_prop)).comp hwLaw
    rwa [hMap] at hComp
  let Q := kernelConditionalCov gb R
  refine ⟨Ω × EuclideanSpace ℝ ι, inferInstance, P.prod (multivariateGaussian 0 Q),
    inferInstance, Prod.fst, MeasureTheory.measurePreserving_fst, ?_⟩
  exact exists_hasGaussianDecomposition_everywhere_prod hRker hwMeas hwKer

/-! ### Non-Vacuity and Concrete State-Space Witnesses -/

section Witnesses

/-- Concrete `2`-state, `1`-input, `1`-output, horizon-`3` observable stochastic LTI system
matrices witnessing non-vacuity of `stateSpaceGaussianBehavior` and `kernel_equivalence_measure`.
-/
def exampleStateMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Concrete `2 × 1` input matrix for the example `2`-state system. -/
def exampleInputMatrix : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Concrete `1 × 2` output matrix for the example `2`-state system. -/
def exampleOutputMatrix : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- Concrete zero direct-feedthrough matrix for the example `2`-state system. -/
def exampleFeedthroughMatrix : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- The extended observability matrix of the example `2`-state system over horizon `3` has
injective matrix-vector multiplication. -/
theorem exampleObservability_injective :
    Function.Injective
      (stateSpaceObservabilityMatrix 3 2 1 exampleStateMatrix exampleOutputMatrix).mulVec := by
  intro x y hxy
  have h0 := congrFun hxy (0, 0)
  have h1 := congrFun hxy (1, 0)
  simp only [stateSpaceObservabilityMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    exampleOutputMatrix, exampleStateMatrix, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The nominal behavior of the example `2`-state, `1`-input, `1`-output, horizon-`3` system is a
proper `5`-dimensional subspace of `ℝ^6`. -/
theorem exampleStateSpaceBehavior_finrank :
    Module.finrank ℝ
      (stateSpaceBehavior 3 2 1 1 exampleStateMatrix exampleInputMatrix
        exampleOutputMatrix exampleFeedthroughMatrix) = 5 := by
  simpa using finrank_stateSpaceBehavior_of_injective 3 2 1 1
    exampleStateMatrix exampleInputMatrix exampleOutputMatrix exampleFeedthroughMatrix
    exampleObservability_injective

/-- Concrete `1 × 6` kernel representation matrix `[-1, 0, 0, 0, 0, 1]` for the example
horizon-`3` system (enforcing `y_2 - u_0 = 0`). -/
def exampleKernelMatrix :
    Matrix (Fin 1) ((Fin 3 × Fin 1) ⊕ (Fin 3 × Fin 1)) ℝ :=
  Matrix.of fun _ col ↦ match col with
    | Sum.inl (0, 0) => -1
    | Sum.inl _ => 0
    | Sum.inr (2, 0) => 1
    | Sum.inr _ => 0

/-- The kernel of `exampleKernelMatrix` equals the nominal `5`-dimensional behavior of the
example system. -/
theorem ker_exampleKernelMatrix_eq :
    LinearMap.ker exampleKernelMatrix.toEuclideanLin =
      stateSpaceBehavior 3 2 1 1 exampleStateMatrix exampleInputMatrix
        exampleOutputMatrix exampleFeedthroughMatrix := by
  ext w
  rw [LinearMap.mem_ker, mem_stateSpaceBehavior_iff]
  have hKerIff : exampleKernelMatrix.toEuclideanLin w = 0 ↔
      w (Sum.inr (2, 0)) = w (Sum.inl (0, 0)) := by
    rw [PiLp.ext_iff]
    simp only [Fin.forall_fin_one, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one,
      exampleKernelMatrix, Matrix.of_apply, PiLp.zero_apply]
    ring_nf
    constructor <;> intro h <;> linarith
  rw [hKerIff]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 fun sj ↦ w (Sum.inl sj),
      WithLp.toLp 2 fun j ↦ if j = 0 then w (Sum.inr (0, 0)) else w (Sum.inr (1, 0)), ?_⟩
    ext (⟨s, j⟩ | ⟨t, i⟩)
    · fin_cases s <;> fin_cases j <;> simp [EuclideanSpace.sumEquivProd]
    · fin_cases t <;> fin_cases i <;>
        simp [EuclideanSpace.sumEquivProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, pow_two,
          exampleStateMatrix, exampleInputMatrix, exampleOutputMatrix, exampleFeedthroughMatrix, hw]
  · rintro ⟨u, x₀, rfl⟩
    simp [EuclideanSpace.sumEquivProd, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, pow_two,
      exampleStateMatrix, exampleInputMatrix, exampleOutputMatrix, exampleFeedthroughMatrix]

/-- Non-vacuity witness: the example `2`-state stochastic LTI system with unit process and
measurement noise covariances forms a well-defined `GaussianBehavior` whose kernel projection
distribution `N(0, R Σ^e Rᵀ)` is admissible and non-degenerate. -/
theorem exists_nontrivial_stateSpaceGaussianBehavior :
    ∃ gb : GaussianBehavior ((Fin 3 × Fin 1) ⊕ (Fin 3 × Fin 1)),
      Module.finrank ℝ gb.behavior = 5 ∧
      IsAdmissibleTrajectoryLaw gb
        (multivariateGaussian 0 gb.cov) := by
  let gb := stateSpaceGaussianBehavior 3 2 1 1
    exampleStateMatrix exampleInputMatrix exampleOutputMatrix exampleFeedthroughMatrix
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    Matrix.PosSemidef.one Matrix.PosSemidef.one
  refine ⟨gb, exampleStateSpaceBehavior_finrank, ?_⟩
  have hdec : HasGaussianDecomposition gb (multivariateGaussian 0 gb.cov) id :=
    ⟨0, id, measurable_const, measurable_id, ae_of_all _ fun _ ↦ gb.behavior.zero_mem,
      HasLaw.id, fun x ↦ (zero_add x).symm⟩
  exact IsAdmissibleTrajectoryLaw.of_hasGaussianDecomposition HasLaw.id hdec

end Witnesses

end Papers.arxiv_2607_15949
