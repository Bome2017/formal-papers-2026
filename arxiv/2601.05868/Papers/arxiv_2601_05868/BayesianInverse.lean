module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Infinite-Dimensional Bayesian Inverse Problems, SBOED, and MDP Formulation

This module formalizes Section 2 (`\label{section: Problem formulation}`, lines 185–308) of
Kaichen Shen and Peng Chen, *Sequential Bayesian Optimal Experimental Design in Infinite Dimensions
via Policy Gradient Reinforcement Learning* (`arXiv:2601.05868v1`), under standard Lean axioms on
genuine real Hilbert spaces, Borel probability measures, and `ℓ²(ℕ, ℝ)` Matérn Gaussian priors:

1. **Infinite-dimensional Bayesian inverse problem (§2.1)**:
   - Evolutionary weak/dual PDE residual `hilbertPdeResidual` and solution predicate
     `IsHilbertPdeSolution`, ordered observation time grids `IsObservationTimeGrid`, and the
     parameter-to-observable (PtO) map `hilbertPtoMap`.
   - Additive Gaussian observation noise model `noisyObservation`, product Gaussian noise law
     `gaussianNoiseProductMeasure` with mutual independence across observation indices, data
     misfit potential `hilbertMisfitPotential`, unnormalized likelihood `hilbertLikelihood`,
     positivity/unit-bound/uniqueness/disjoint-union multiplicativity, and exact proportionality to
     the product of multivariate Gaussian Lebesgue densities.
   - Weyl-scaled Matérn covariance eigenvalues `maternWeylEigenvalue`, the sharp trace-class
     if-and-only-if characterization `summable_maternWeylEigenvalue_iff`
     ($\sum_{j} (\gamma (j + 1)^{2/d_x} + \delta)^{-\alpha} < \infty \iff d_x / 2 < \alpha$),
     the specialization $d_x = 2, \alpha = 2$, and the genuine infinite-dimensional Gaussian prior
     `maternHilbertPrior` on `lp (fun _ : ℕ ↦ ℝ) 2` via `ProbabilityTheory.hilbertGaussian` with
     `IsGaussian`, exact mean, exact covariance operator, and full topological support `Set.univ`.
   - Unconditional positivity and upper bound `0 < modelEvidence ≤ 1`, posterior probability
     measure `bayesianPosterior`, mutual absolute continuity, and Bayes' rule Radon–Nikodym
     derivative `rnDeriv_bayesianPosterior`.
2. **Sequential Bayesian optimal experimental design (§2.2)**:
   - Stage-wise observation time index partition `IsStageTimePartition` with cardinality sum $K$,
     sequential Bayes posterior coherence `bayesianPosterior_stage_update` (and empty-stage prior
     identity), and the cumulative D-optimality SBOED objective under the synthetic joint
     parameter-and-noise observation model.
3. **Markov decision process formulation of SBOED (§2.3)**:
   - History state carrier `ExperimentHistory`, deterministic policies `StagePolicy` and
     `PolicySeq`, history append transition `mdpTransition` and `rolloutHistory`, posterior
     sufficient-statistic invariance, incremental vs. terminal D-optimality reward schedules,
     episode returns and expected MDP objectives `mdpObjective`, exact telescoping equivalence
     between incremental and terminal formulations for positive-definite covariance sequences, and
     a concrete non-degenerate `N = 2` Hilbert-space SBOED benchmark on `lp (fun _ : ℕ ↦ ℝ) 2`.

## Main declarations

- **PDE, PtO & Likelihood**: `hilbertPdeResidual`, `IsHilbertPdeSolution`,
  `IsObservationTimeGrid`, `hilbertPtoMap`, `noisyObservation`, `gaussianNoiseProductMeasure`,
  `iIndepFun_gaussianNoiseProductMeasure`, `hilbertMisfitPotential`, `hilbertLikelihood`,
  `hilbertMisfitPotential_nonneg`, `hilbertLikelihood_pos`, `hilbertLikelihood_le_one`,
  `hilbertLikelihood_eq_one_iff`, `hilbertLikelihood_union`,
  `gaussianNoiseDensityProd_eq_hilbertLikelihood`.
- **Matérn prior & Bayes' rule**: `maternWeylEigenvalue`, `summable_maternWeylEigenvalue_iff`,
  `summable_maternWeylEigenvalue_two_two`, `maternCovarianceOp`,
  `maternCovarianceOp_mem_traceClass_iff`, `maternHilbertPrior`,
  `instIsGaussianMaternHilbertPrior`, `integral_maternHilbertPrior`,
  `centeredCovarianceOperator_maternHilbertPrior`, `support_maternHilbertPrior`, `modelEvidence`,
  `integrable_hilbertLikelihood`, `modelEvidence_pos`, `modelEvidence_le_one`,
  `bayesianPosterior`, `isProbabilityMeasure_bayesianPosterior`,
  `bayesianPosterior_absolutelyContinuous`, `prior_absolutelyContinuous_bayesianPosterior`,
  `rnDeriv_bayesianPosterior`.
- **Sequential BOED & MDP**: `IsStageTimePartition`, `IsStageTimePartition.sum_card`,
  `bayesianPosterior_empty`, `bayesianPosterior_stage_update`, `bayesianPosterior_biUnion`,
  `syntheticStageObservation`, `sboedCumulativeDOpt`, `sboedExpectedObjective`,
  `ExperimentHistory`, `emptyHistory`, `StagePolicy`, `PolicySeq`, `mdpTransition`,
  `oneHotStage`, `zeroPadHistory`, `zeroPadHistory_injective`,
  `rolloutHistory`, `historyPosterior`, `incrementalStageReward`, `incrementalTerminalReward`,
  `terminalStageReward`, `terminalFinalReward`, `episodeReturn`, `mdpObjective`,
  `logDetDOpt`, `episodeReturn_incremental_eq_terminal`,
  `mdpObjective_incremental_eq_terminal`, `benchmark_two_stage_hilbert_sboed`.

## Source correspondence

From `main-r1.tex`, Section 2 (lines 185–308):
- Subsection 2.1 (`\label{subsection: Infinite-dimensional Bayesian inverse problem}`,
  `\eqref{eq: pde}`–`\eqref{eq: evidence}`, lines 190–232): `hilbertPdeResidual`,
  `IsHilbertPdeSolution`, `IsObservationTimeGrid`, `hilbertPtoMap`, `noisyObservation`,
  `gaussianNoiseProductMeasure`, `hilbertMisfitPotential`, `hilbertLikelihood`,
  `maternWeylEigenvalue`, `summable_maternWeylEigenvalue_iff`,
  `maternCovarianceOp_mem_traceClass_iff`, `maternHilbertPrior`,
  `modelEvidence`, `bayesianPosterior`, `rnDeriv_bayesianPosterior`.
- Subsection 2.2 (`\label{subsection: Sequential Bayesian optimal experimental design}`,
  `\eqref{eq: D-optimality}`–`\eqref{eq: SBOED goal}`, lines 233–253):
  `IsStageTimePartition`, `bayesianPosterior_stage_update`, `syntheticStageObservation`,
  `sboedCumulativeDOpt`, `sboedExpectedObjective`.
- Subsection 2.3 (`\label{subsection: Markov decision process formulation of SBOED}`,
  `\eqref{eq: state variable}`–`\eqref{eq: SBOED MDP formulation}`, lines 254–308, and
  `\eqref{eq: state variable neural network input}`): `ExperimentHistory`, `emptyHistory`,
  `StagePolicy`, `PolicySeq`, `mdpTransition`, `oneHotStage`, `zeroPadHistory`,
  `zeroPadHistory_injective`, `rolloutHistory`, `historyPosterior`, `incrementalStageReward`,
  `incrementalTerminalReward`, `terminalStageReward`, `terminalFinalReward`, `episodeReturn`,
  `mdpObjective`, `episodeReturn_incremental_eq_terminal`, `mdpObjective_incremental_eq_terminal`,
  `benchmark_two_stage_hilbert_sboed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_05868

/-! ### 1. Hilbert-Space Evolutionary PDE, Observation Grid, and PtO Map -/

section HilbertPdeAndPto

variable {V M : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Weak/dual evolutionary PDE residual operator
$\langle \partial_t u(t) + \mathcal{R}(u(t), m), \cdot \rangle \in \mathcal{V}'$, formed via the
Riesz dual embedding `InnerProductSpace.toDual ℝ V` applied to the Fréchet time derivative
`deriv u t` plus `R (u t) m : StrongDual ℝ V`. -/
def hilbertPdeResidual (R : V → M → StrongDual ℝ V) (u : ℝ → V) (m : M) (t : ℝ) :
    StrongDual ℝ V :=
  InnerProductSpace.toDual ℝ V (deriv u t) + R (u t) m

/-- Definitional unfolding of `hilbertPdeResidual`. -/
theorem hilbertPdeResidual_def (R : V → M → StrongDual ℝ V) (u : ℝ → V) (m : M) (t : ℝ) :
    hilbertPdeResidual R u m t = InnerProductSpace.toDual ℝ V (deriv u t) + R (u t) m := by rfl

/-- Evaluation of `hilbertPdeResidual R u m t` against a test vector `v : V`. -/
@[simp, grind =] theorem hilbertPdeResidual_apply (R : V → M → StrongDual ℝ V) (u : ℝ → V)
    (m : M) (t : ℝ) (v : V) :
    hilbertPdeResidual R u m t v = ⟪deriv u t, v⟫_ℝ + R (u t) m v := by
  simp [hilbertPdeResidual_def]

/-- Solution predicate for the Hilbert-space time-dependent PDE
$\partial_t u(t) + \mathcal{R}(u(t), m) = 0$ on $(0, T]$ with initial state $u(0) = u_0(m)$:
requires $0 < T$, differentiability of $u$ on $(0, T]$ with dual residual zero for every
$t \in (0, T]$, and $u(0) = u_0(m)$. -/
def IsHilbertPdeSolution (T : ℝ) (R : V → M → StrongDual ℝ V) (u0 : M → V) (u : ℝ → V)
    (m : M) : Prop :=
  0 < T ∧ u 0 = u0 m ∧
    (∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ u t ∧ hilbertPdeResidual R u m t = 0)

/-- Definitional unfolding of `IsHilbertPdeSolution`. -/
theorem isHilbertPdeSolution_def (T : ℝ) (R : V → M → StrongDual ℝ V) (u0 : M → V) (u : ℝ → V)
    (m : M) :
    IsHilbertPdeSolution T R u0 u m =
      (0 < T ∧ u 0 = u0 m ∧
        (∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ u t ∧ hilbertPdeResidual R u m t = 0)) := by rfl

/-- Equivalence characterization of `IsHilbertPdeSolution`. -/
@[simp, grind =] theorem isHilbertPdeSolution_iff {T : ℝ} {R : V → M → StrongDual ℝ V}
    {u0 : M → V} {u : ℝ → V} {m : M} :
    IsHilbertPdeSolution T R u0 u m ↔
      0 < T ∧ u 0 = u0 m ∧
        (∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ u t ∧ hilbertPdeResidual R u m t = 0) := by rfl

/-- Variational weak form identity for any `IsHilbertPdeSolution`: at every $t \in (0, T]$ and
test vector $v \in \mathcal{V}$, `HasDerivAt u (deriv u t) t` holds and
$\langle \partial_t u(t), v \rangle + \mathcal{R}(u(t), m)(v) = 0$. -/
theorem IsHilbertPdeSolution.weak_eq {T : ℝ} {R : V → M → StrongDual ℝ V} {u0 : M → V}
    {u : ℝ → V} {m : M} (hu : IsHilbertPdeSolution T R u0 u m) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 T) (v : V) :
    HasDerivAt u (deriv u t) t ∧ ⟪deriv u t, v⟫_ℝ + R (u t) m v = 0 := by
  obtain ⟨hdiff, hres⟩ := hu.2.2 t ht
  refine ⟨hdiff.hasDerivAt, ?_⟩
  have hzero : hilbertPdeResidual R u m t v = 0 := by rw [hres]; rfl
  simpa [hilbertPdeResidual_apply] using hzero

end HilbertPdeAndPto

section ObservationTimeGridAndPto

/-- Strictly ordered observation time grid $0 < t_1 < \dots < t_K \le T$ indexed by `Fin K`. -/
def IsObservationTimeGrid {K : ℕ} (T : ℝ) (t_obs : Fin K → ℝ) : Prop :=
  0 < T ∧ StrictMono t_obs ∧ ∀ k : Fin K, t_obs k ∈ Set.Ioc 0 T

/-- Definitional unfolding of `IsObservationTimeGrid`. -/
theorem isObservationTimeGrid_def {K : ℕ} (T : ℝ) (t_obs : Fin K → ℝ) :
    IsObservationTimeGrid T t_obs =
      (0 < T ∧ StrictMono t_obs ∧ ∀ k : Fin K, t_obs k ∈ Set.Ioc 0 T) := by rfl

/-- Equivalence characterization of `IsObservationTimeGrid`. -/
@[simp, grind =] theorem isObservationTimeGrid_iff {K : ℕ} {T : ℝ} {t_obs : Fin K → ℝ} :
    IsObservationTimeGrid T t_obs ↔
      0 < T ∧ StrictMono t_obs ∧ ∀ k : Fin K, t_obs k ∈ Set.Ioc 0 T := by rfl

/-- Every time point of an `IsObservationTimeGrid` lies in $(0, T]$ and is strictly positive. -/
theorem IsObservationTimeGrid.pos {K : ℕ} {T : ℝ} {t_obs : Fin K → ℝ}
    (hg : IsObservationTimeGrid T t_obs) (k : Fin K) : 0 < t_obs k :=
  (hg.2.2 k).1

/-- Hilbert-space parameter-to-observable (PtO) map $\mathcal{F}_k(m) = \mathcal{B}_k(u_k(m))$
mapping $M \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d_y)$. -/
def hilbertPtoMap {V M : Type*} {d_y : ℕ} (B_k : V → EuclideanSpace ℝ (Fin d_y))
    (u_k : M → V) (m : M) : EuclideanSpace ℝ (Fin d_y) :=
  B_k (u_k m)

/-- Definitional unfolding of `hilbertPtoMap`. -/
theorem hilbertPtoMap_def {V M : Type*} {d_y : ℕ} (B_k : V → EuclideanSpace ℝ (Fin d_y))
    (u_k : M → V) : hilbertPtoMap B_k u_k = fun m ↦ B_k (u_k m) := by rfl

/-- Evaluation of `hilbertPtoMap`. -/
@[simp, grind =] theorem hilbertPtoMap_apply {V M : Type*} {d_y : ℕ}
    (B_k : V → EuclideanSpace ℝ (Fin d_y)) (u_k : M → V) (m : M) :
    hilbertPtoMap B_k u_k m = B_k (u_k m) := by rfl

/-- Measurability of `hilbertPtoMap` when `B_k` and `u_k` are measurable. -/
theorem measurable_hilbertPtoMap {V M : Type*} {d_y : ℕ} [MeasurableSpace V] [MeasurableSpace M]
    {B_k : V → EuclideanSpace ℝ (Fin d_y)} {u_k : M → V} (hB : Measurable B_k)
    (hu : Measurable u_k) : Measurable (hilbertPtoMap B_k u_k) :=
  hB.comp hu

end ObservationTimeGridAndPto

/-! ### 2. Additive Gaussian Observation Noise, Misfit Potential, and Aggregated Likelihood -/

section ObservationAndLikelihood

variable {M : Type*} {K d_y : ℕ}

/-- Additive Gaussian noise observation model $\mathbf{y}^{(k)} = \mathcal{F}_k(m) +
\boldsymbol{\epsilon}^{(k)}$. -/
def noisyObservation (F_k : M → EuclideanSpace ℝ (Fin d_y)) (m : M)
    (ε_k : EuclideanSpace ℝ (Fin d_y)) : EuclideanSpace ℝ (Fin d_y) :=
  F_k m + ε_k

/-- Definitional unfolding of `noisyObservation`. -/
theorem noisyObservation_def (F_k : M → EuclideanSpace ℝ (Fin d_y)) (m : M)
    (ε_k : EuclideanSpace ℝ (Fin d_y)) : noisyObservation F_k m ε_k = F_k m + ε_k := by rfl

/-- Joint product Gaussian noise measure $\bigotimes_{k=1}^K \mathcal{N}(\mathbf{0},
\boldsymbol{\Gamma}_{\mathrm{noise}})$ across $K$ observation times. -/
def gaussianNoiseProductMeasure (K : ℕ) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) :
    Measure (Fin K → EuclideanSpace ℝ (Fin d_y)) :=
  Measure.pi fun _ : Fin K ↦ multivariateGaussian 0 Γ_noise

/-- Definitional unfolding of `gaussianNoiseProductMeasure`. -/
theorem gaussianNoiseProductMeasure_def (K : ℕ) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) :
    gaussianNoiseProductMeasure K Γ_noise =
      Measure.pi fun _ : Fin K ↦ multivariateGaussian 0 Γ_noise := by rfl

/-- `gaussianNoiseProductMeasure K Γ_noise` is a probability measure. -/
instance instIsProbabilityMeasureGaussianNoiseProductMeasure (K : ℕ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) :
    IsProbabilityMeasure (gaussianNoiseProductMeasure K Γ_noise) := by
  rw [gaussianNoiseProductMeasure_def]; infer_instance

/-- Statistical independence of observation noise vectors $\boldsymbol{\epsilon}^{(1)}, \dots,
\boldsymbol{\epsilon}^{(K)}$ under `gaussianNoiseProductMeasure`. -/
theorem iIndepFun_gaussianNoiseProductMeasure (K : ℕ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) :
    iIndepFun (fun k (ε : Fin K → EuclideanSpace ℝ (Fin d_y)) ↦ ε k)
      (gaussianNoiseProductMeasure K Γ_noise) := by
  rw [gaussianNoiseProductMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Data misfit potential
$\Phi(m; \mathbf{y}, \mathrm{active}) = \frac{1}{2} \sum_{k \in \mathrm{active}}
\langle \mathbf{y}^{(k)} - \mathcal{F}_k(m), \boldsymbol{\Gamma}_{\mathrm{noise}}^{-1}
(\mathbf{y}^{(k)} - \mathcal{F}_k(m)) \rangle$. -/
def hilbertMisfitPotential (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (active : Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (m : M) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ active,
    ⟪y k - F k m, Γ_noise⁻¹.toEuclideanLin (y k - F k m)⟫_ℝ

/-- Definitional unfolding of `hilbertMisfitPotential`. -/
theorem hilbertMisfitPotential_def (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (active : Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (m : M) :
    hilbertMisfitPotential Γ_noise active F y m =
      (1 / 2 : ℝ) * ∑ k ∈ active,
        ⟪y k - F k m, Γ_noise⁻¹.toEuclideanLin (y k - F k m)⟫_ℝ := by rfl

/-- Unnormalized Gaussian likelihood $p_{\mathrm{like}}(\mathbf{y} \mid m) =
\exp(-\Phi(m; \mathbf{y}, \mathrm{active}))$. -/
def hilbertLikelihood (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (active : Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (m : M) : ℝ :=
  Real.exp (-hilbertMisfitPotential Γ_noise active F y m)

/-- Definitional unfolding of `hilbertLikelihood`. -/
theorem hilbertLikelihood_def (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (active : Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (m : M) :
    hilbertLikelihood Γ_noise active F y m =
      Real.exp (-hilbertMisfitPotential Γ_noise active F y m) := by rfl

private lemma inner_toEuclideanLin_nonneg_of_posDef {S : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin d_y)) :
    0 ≤ ⟪v, S.toEuclideanLin v⟫_ℝ := by
  have h1 : ⟪v, S.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ S *ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [h1]
  simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_toEuclideanLin_pos_of_posDef {S : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hS : S.PosDef) {v : EuclideanSpace ℝ (Fin d_y)} (hv : v ≠ 0) :
    0 < ⟪v, S.toEuclideanLin v⟫_ℝ := by
  have hne : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  have h1 : ⟪v, S.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ S *ᵥ v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [h1]
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hne

/-- Empty active observation set gives zero misfit potential. -/
@[simp, grind =] theorem hilbertMisfitPotential_empty (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (y : Fin K → EuclideanSpace ℝ (Fin d_y))
    (m : M) : hilbertMisfitPotential Γ_noise ∅ F y m = 0 := by
  simp [hilbertMisfitPotential_def]

/-- Empty active observation set gives unit unnormalized likelihood. -/
@[simp, grind =] theorem hilbertLikelihood_empty (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (y : Fin K → EuclideanSpace ℝ (Fin d_y))
    (m : M) : hilbertLikelihood Γ_noise ∅ F y m = 1 := by
  simp [hilbertLikelihood_def]

/-- Nonnegativity of `hilbertMisfitPotential` for positive-definite `Γ_noise`. -/
theorem hilbertMisfitPotential_nonneg {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hΓ : Γ_noise.PosDef) (active : Finset (Fin K))
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (y : Fin K → EuclideanSpace ℝ (Fin d_y))
    (m : M) : 0 ≤ hilbertMisfitPotential Γ_noise active F y m := by
  rw [hilbertMisfitPotential_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
    inner_toEuclideanLin_nonneg_of_posDef hΓ.inv (y k - F k m))

/-- Strict positivity of `hilbertLikelihood`. -/
theorem hilbertLikelihood_pos (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (active : Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (m : M) :
    0 < hilbertLikelihood Γ_noise active F y m :=
  Real.exp_pos _

/-- Upper bound `hilbertLikelihood ≤ 1` for positive-definite `Γ_noise`. -/
theorem hilbertLikelihood_le_one {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hΓ : Γ_noise.PosDef) (active : Finset (Fin K))
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (y : Fin K → EuclideanSpace ℝ (Fin d_y))
    (m : M) : hilbertLikelihood Γ_noise active F y m ≤ 1 := by
  rw [hilbertLikelihood_def, Real.exp_le_one_iff]
  linarith [hilbertMisfitPotential_nonneg hΓ active F y m]

/-- `hilbertLikelihood` equals `1` if and only if the model predictions match the observations on
every active index $k \in \mathrm{active}$. -/
theorem hilbertLikelihood_eq_one_iff {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hΓ : Γ_noise.PosDef) (active : Finset (Fin K))
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (y : Fin K → EuclideanSpace ℝ (Fin d_y))
    (m : M) : hilbertLikelihood Γ_noise active F y m = 1 ↔ ∀ k ∈ active, y k = F k m := by
  rw [hilbertLikelihood_def, Real.exp_eq_one_iff, neg_eq_zero, hilbertMisfitPotential_def]
  have hsum_zero : ((1 / 2 : ℝ) * ∑ k ∈ active,
      ⟪y k - F k m, Γ_noise⁻¹.toEuclideanLin (y k - F k m)⟫_ℝ = 0) ↔
      ∑ k ∈ active, ⟪y k - F k m, Γ_noise⁻¹.toEuclideanLin (y k - F k m)⟫_ℝ = 0 := by
    constructor <;> intro h <;> linarith
  rw [hsum_zero, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
    inner_toEuclideanLin_nonneg_of_posDef hΓ.inv (y k - F k m))]
  refine forall₂_congr fun k _ ↦ ⟨fun hk ↦ ?_, fun hk ↦ by simp [hk]⟩
  by_contra hne
  have hpos := inner_toEuclideanLin_pos_of_posDef hΓ.inv (sub_ne_zero.mpr hne)
  linarith

/-- Additivity of `hilbertMisfitPotential` across disjoint observation subsets. -/
theorem hilbertMisfitPotential_union (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    {s₁ s₂ : Finset (Fin K)} (hdisj : Disjoint s₁ s₂)
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (y : Fin K → EuclideanSpace ℝ (Fin d_y))
    (m : M) :
    hilbertMisfitPotential Γ_noise (s₁ ∪ s₂) F y m =
      hilbertMisfitPotential Γ_noise s₁ F y m + hilbertMisfitPotential Γ_noise s₂ F y m := by
  simp only [hilbertMisfitPotential_def, Finset.sum_union hdisj]; ring

/-- Multiplicativity of `hilbertLikelihood` across disjoint observation subsets. -/
theorem hilbertLikelihood_union (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    {s₁ s₂ : Finset (Fin K)} (hdisj : Disjoint s₁ s₂)
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (y : Fin K → EuclideanSpace ℝ (Fin d_y))
    (m : M) :
    hilbertLikelihood Γ_noise (s₁ ∪ s₂) F y m =
      hilbertLikelihood Γ_noise s₁ F y m * hilbertLikelihood Γ_noise s₂ F y m := by
  rw [hilbertLikelihood_def, hilbertMisfitPotential_union Γ_noise hdisj, neg_add, Real.exp_add,
    ← hilbertLikelihood_def, ← hilbertLikelihood_def]

/-- Exact density proportionality: for positive-definite `Γ_noise`, the product of the multivariate
Gaussian Lebesgue densities
$\prod_{k=1}^K p_{\mathcal{N}(\mathcal{F}_k(m), \boldsymbol{\Gamma}_{\mathrm{noise}})}
(\mathbf{y}^{(k)})$
equals $(2\pi)^{-K d_y / 2} (\det \boldsymbol{\Gamma}_{\mathrm{noise}})^{-K / 2}
p_{\mathrm{like}}(\mathbf{y} \mid m)$. -/
theorem gaussianNoiseDensityProd_eq_hilbertLikelihood {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hΓ : Γ_noise.PosDef) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (m : M) :
    (∏ k : Fin K, TauCeti.Probability.multivariateGaussianPDFReal (F k m) Γ_noise (y k)) =
      (2 * Real.pi) ^ (-(K * d_y : ℝ) / 2) * Γ_noise.det ^ (-(K : ℝ) / 2) *
        hilbertLikelihood Γ_noise Finset.univ F y m := by
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  simp_rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  have hpi_pow : ((2 * Real.pi) ^ (-(d_y : ℝ) / 2)) ^ K =
      (2 * Real.pi) ^ (-(K * d_y : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2π.le]; congr 1; ring
  have hdet_pow : (Γ_noise.det ^ (-(1 : ℝ) / 2)) ^ K = Γ_noise.det ^ (-(K : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΓ.det_pos.le]; congr 1; ring
  have hexp_eq :
      (∑ x : Fin K, -⟪y x - F x m, Γ_noise⁻¹.toEuclideanLin (y x - F x m)⟫_ℝ / 2) =
      -hilbertMisfitPotential Γ_noise Finset.univ F y m := by
    rw [hilbertMisfitPotential_def, ← Finset.sum_div, Finset.sum_neg_distrib]; ring
  rw [hpi_pow, hdet_pow, hexp_eq, ← hilbertLikelihood_def]

/-- Measurability of `hilbertLikelihood` in `m : M` whenever each `F k` is measurable. -/
theorem measurable_hilbertLikelihood [MeasurableSpace M]
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (active : Finset (Fin K))
    {F : Fin K → M → EuclideanSpace ℝ (Fin d_y)} (hF : ∀ k, Measurable (F k))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    Measurable (hilbertLikelihood Γ_noise active F y) := by
  unfold hilbertLikelihood hilbertMisfitPotential
  refine Real.continuous_exp.measurable.comp (Measurable.neg (Measurable.const_mul ?_ _))
  refine Finset.measurable_sum active fun k _ ↦ ?_
  have hsub : Measurable (fun m : M ↦ y k - F k m) := measurable_const.sub (hF k)
  exact (continuous_inner.measurable.comp (hsub.prodMk
    ((Γ_noise⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.measurable).comp hsub)))

end ObservationAndLikelihood

/-! ### 3. Matérn Trace-Class Criterion and Infinite-Dimensional Gaussian Prior on `ℓ²(ℕ, ℝ)` -/

section MaternPrior

/-- Weyl-scaled Matérn covariance eigenvalue
$\lambda_j = (\gamma (j + 1)^{2 / d_x} + \delta)^{-\alpha}$
of $\mathcal{C}_{\mathrm{prior}} = (-\gamma \Delta + \delta I)^{-\alpha}$ in dimension $d_x$. -/
def maternWeylEigenvalue (d_x : ℕ) (γ δ α : ℝ) (j : ℕ) : ℝ :=
  (γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) + δ) ^ (-α)

/-- Definitional unfolding of `maternWeylEigenvalue`. -/
theorem maternWeylEigenvalue_def (d_x : ℕ) (γ δ α : ℝ) (j : ℕ) :
    maternWeylEigenvalue d_x γ δ α j = (γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) + δ) ^ (-α) := by rfl

/-- Positivity of every Weyl-scaled Matérn eigenvalue when `0 < γ` and `0 < δ`. -/
theorem maternWeylEigenvalue_pos {d_x : ℕ} {γ δ α : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (j : ℕ) :
    0 < maternWeylEigenvalue d_x γ δ α j := by
  rw [maternWeylEigenvalue_def]
  have hbase : 0 < γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) + δ := by positivity
  exact Real.rpow_pos_of_pos hbase (-α)

/-- **Trace-class Weyl spectral criterion for Matérn covariance operators**:
for spatial dimension $d_x \ge 1$ and elliptic parameters $\gamma, \delta, \alpha > 0$,
$\sum_{j=0}^\infty (\gamma (j + 1)^{2 / d_x} + \delta)^{-\alpha} < \infty$ if and only if
$\alpha > d_x / 2$. -/
theorem summable_maternWeylEigenvalue_iff {d_x : ℕ} (hd : 1 ≤ d_x) {γ δ α : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hα : 0 < α) :
    Summable (maternWeylEigenvalue d_x γ δ α) ↔ (d_x : ℝ) / 2 < α := by
  have hd_pos : (0 : ℝ) < d_x := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  let p : ℝ := 2 * α / (d_x : ℝ)
  have hp_iff : 1 < p ↔ (d_x : ℝ) / 2 < α := by
    simp only [p]
    constructor <;> intro h
    · rw [lt_div_iff₀ hd_pos] at h; linarith
    · rw [lt_div_iff₀ hd_pos]; linarith
  have hshift : Summable (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) ↔
      Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) 1).symm
  have hp_summ : Summable (fun j : ℕ ↦ ((j + 1 : ℝ) ^ p)⁻¹) ↔ (d_x : ℝ) / 2 < α := by
    simpa [Nat.cast_add, Nat.cast_one] using
      hshift.symm.trans (Real.summable_nat_rpow_inv.trans hp_iff)
  have hle_upper (j : ℕ) :
      maternWeylEigenvalue d_x γ δ α j ≤ γ ^ (-α) * ((j + 1 : ℝ) ^ p)⁻¹ := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hbase : γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) ≤
        γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) + δ := le_add_of_nonneg_right hδ.le
    have hpow : (γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) + δ) ^ (-α) ≤
        (γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ)))) ^ (-α) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
        (Real.rpow_le_rpow (by positivity) hbase hα.le)
    have hexp : 2 / (d_x : ℝ) * (-α) = -p := by simp only [p]; ring
    have hfac : (γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ)))) ^ (-α) =
        γ ^ (-α) * ((j + 1 : ℝ) ^ p)⁻¹ := by
      rw [Real.mul_rpow hγ.le (by positivity), ← Real.rpow_mul hj_pos.le, hexp,
        Real.rpow_neg hj_pos.le]
    exact (le_of_eq (maternWeylEigenvalue_def d_x γ δ α j)).trans (hpow.trans_eq hfac)
  have hle_lower (j : ℕ) :
      (γ + δ) ^ (-α) * ((j + 1 : ℝ) ^ p)⁻¹ ≤ maternWeylEigenvalue d_x γ δ α j := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hbase_ge1 : (1 : ℝ) ≤ (j + 1 : ℝ) ^ (2 / (d_x : ℝ)) :=
      Real.one_le_rpow hj1 (by positivity)
    have hbase : γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) + δ ≤
        (γ + δ) * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) := by nlinarith
    have hpow : ((γ + δ) * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ)))) ^ (-α) ≤
        (γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) + δ) ^ (-α) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
        (Real.rpow_le_rpow (by positivity) hbase hα.le)
    have hexp : 2 / (d_x : ℝ) * (-α) = -p := by simp only [p]; ring
    have hfac : ((γ + δ) * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ)))) ^ (-α) =
        (γ + δ) ^ (-α) * ((j + 1 : ℝ) ^ p)⁻¹ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hj_pos.le, hexp,
        Real.rpow_neg hj_pos.le]
    exact hfac.symm.trans_le (hpow.trans_eq (maternWeylEigenvalue_def d_x γ δ α j).symm)
  rw [← hp_summ]
  constructor
  · intro hm
    have hconst : Summable fun j : ℕ ↦ (γ + δ) ^ (-α) * ((j + 1 : ℝ) ^ p)⁻¹ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_lower hm
    have hc : (γ + δ) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    simpa [hc] using hconst.mul_left ((γ + δ) ^ (-α))⁻¹
  · intro hp_s
    exact Summable.of_nonneg_of_le (fun j ↦ (maternWeylEigenvalue_pos hγ hδ j).le)
      hle_upper (hp_s.mul_left _)

/-- Case-study specialization $d_x = 2, \alpha = 2 > 2 / 2 = 1$: the Matérn Weyl eigenvalues are
summable for all $\gamma > 0, \delta > 0$. -/
theorem summable_maternWeylEigenvalue_two_two {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    Summable (maternWeylEigenvalue 2 γ δ 2) :=
  (summable_maternWeylEigenvalue_iff (by norm_num) hγ hδ (by norm_num)).2 (by norm_num)

/-- Canonical orthonormal Hilbert basis of `ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) 2`). -/
def l2NatBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- Definitional unfolding of `l2NatBasis`. -/
theorem l2NatBasis_def :
    l2NatBasis = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rfl

/-- Matérn trace-class diagonal covariance operator on `ℓ²(ℕ, ℝ)` along `l2NatBasis`. -/
def maternCovarianceOp (d_x : ℕ) (γ δ α : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  hilbertBasisDiagCLM l2NatBasis (maternWeylEigenvalue d_x γ δ α)

/-- Definitional unfolding of `maternCovarianceOp`. -/
theorem maternCovarianceOp_def (d_x : ℕ) (γ δ α : ℝ) :
    maternCovarianceOp d_x γ δ α =
      hilbertBasisDiagCLM l2NatBasis (maternWeylEigenvalue d_x γ δ α) := by rfl

/-- Positivity of `maternCovarianceOp d_x γ δ α` when `0 < γ` and `0 < δ`. -/
theorem isPositive_maternCovarianceOp (d_x : ℕ) {γ δ α : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    (maternCovarianceOp d_x γ δ α).IsPositive :=
  isPositive_hilbertBasisDiagCLM l2NatBasis fun j ↦ (maternWeylEigenvalue_pos hγ hδ j).le

/-- Trace-class ideal membership of `maternCovarianceOp d_x γ δ α` whenever $d_x \ge 1$,
$\gamma, \delta, \alpha > 0$, and $d_x / 2 < \alpha$. -/
theorem maternCovarianceOp_mem_traceClass {d_x : ℕ} (hd : 1 ≤ d_x) {γ δ α : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hα : 0 < α) (hreg : (d_x : ℝ) / 2 < α) :
    maternCovarianceOp d_x γ δ α ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).finiteSubmodule := by
  refine hilbertBasisDiagCLM_mem_traceClass l2NatBasis ?_
  have hsum := (summable_maternWeylEigenvalue_iff hd hγ hδ hα).2 hreg
  exact hsum.congr fun j ↦ (abs_of_pos (maternWeylEigenvalue_pos hγ hδ j)).symm

/-- **Exact operator-ideal trace-class characterization of `maternCovarianceOp`**:
for $d_x \ge 1$ and $\gamma, \delta, \alpha > 0$, `maternCovarianceOp d_x γ δ α` belongs to the
trace-class operator ideal on `ℓ²(ℕ, ℝ)` if and only if $d_x / 2 < \alpha$. -/
theorem maternCovarianceOp_mem_traceClass_iff {d_x : ℕ} (hd : 1 ≤ d_x) {γ δ α : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hα : 0 < α) :
    maternCovarianceOp d_x γ δ α ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).finiteSubmodule ↔
      (d_x : ℝ) / 2 < α := by
  refine ⟨fun htc ↦ ?_, maternCovarianceOp_mem_traceClass hd hγ hδ hα⟩
  have hbdd : Memℓp (maternWeylEigenvalue d_x γ δ α) ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨(γ + δ) ^ (-α), ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (maternWeylEigenvalue_pos hγ hδ j).le, maternWeylEigenvalue_def]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hge1 : (1 : ℝ) ≤ (j + 1 : ℝ) ^ (2 / (d_x : ℝ)) :=
      Real.one_le_rpow hj1 (by positivity)
    have hbase : γ + δ ≤ γ * ((j + 1 : ℝ) ^ (2 / (d_x : ℝ))) + δ := by nlinarith
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
      (Real.rpow_le_rpow (by positivity) hbase hα.le)
  have hdiag := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass htc l2NatBasis
  have heq : (fun j ↦ ‖⟪l2NatBasis j, maternCovarianceOp d_x γ δ α (l2NatBasis j)⟫_ℝ‖) =
      maternWeylEigenvalue d_x γ δ α := by
    ext j
    rw [maternCovarianceOp_def, hilbertBasisDiagCLM_apply_basis l2NatBasis hbdd j,
      inner_smul_right, real_inner_self_eq_norm_sq, l2NatBasis.orthonormal.1 j, one_pow, mul_one,
      Real.norm_of_nonneg (maternWeylEigenvalue_pos hγ hδ j).le]
  rw [heq] at hdiag
  exact (summable_maternWeylEigenvalue_iff hd hγ hδ hα).1 hdiag

/-- Trivial kernel characterization for `maternCovarianceOp d_x γ δ α` in the trace-class regime. -/
theorem ker_maternCovarianceOp_eq_bot {d_x : ℕ} (hd : 1 ≤ d_x) {γ δ α : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hα : 0 < α) (hreg : (d_x : ℝ) / 2 < α) :
    LinearMap.ker (maternCovarianceOp d_x γ δ α :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) = ⊥ := by
  have hsum := (summable_maternWeylEigenvalue_iff hd hγ hδ hα).2 hreg
  have hbdd : Memℓp (maternWeylEigenvalue d_x γ δ α) ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨∑' j, maternWeylEigenvalue d_x γ δ α j, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (maternWeylEigenvalue_pos hγ hδ j).le]
    exact hsum.le_tsum j fun k _ ↦ (maternWeylEigenvalue_pos hγ hδ k).le
  exact (ker_hilbertBasisDiagCLM_eq_bot_iff l2NatBasis hbdd).2
    fun j ↦ (maternWeylEigenvalue_pos hγ hδ j).ne'

/-- Infinite-dimensional Matérn Gaussian prior measure $\mu_{\mathrm{prior}} =
\mathcal{N}(m_{\mathrm{prior}}, \mathcal{C}_{\mathrm{prior}})$ on the Borel Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
def maternHilbertPrior (m_prior : lp (fun _ : ℕ ↦ ℝ) 2) (d_x : ℕ) (γ δ α : ℝ) :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    Measure (lp (fun _ : ℕ ↦ ℝ) 2) :=
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  let _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  hilbertGaussian m_prior (maternCovarianceOp d_x γ δ α)

/-- `maternHilbertPrior` is a genuine infinite-dimensional `IsGaussian` Borel probability measure on
`lp (fun _ : ℕ ↦ ℝ) 2` unconditionally. -/
instance instIsGaussianMaternHilbertPrior (m_prior : lp (fun _ : ℕ ↦ ℝ) 2)
    (d_x : ℕ) (γ δ α : ℝ) :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    IsGaussian (maternHilbertPrior m_prior d_x γ δ α) := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  exact instIsGaussianHilbertGaussian m_prior (maternCovarianceOp d_x γ δ α)

/-- Mean identity for `maternHilbertPrior`: `∫ m, m ∂(maternHilbertPrior ...) = m_prior`. -/
theorem integral_maternHilbertPrior (m_prior : lp (fun _ : ℕ ↦ ℝ) 2) (d_x : ℕ) (γ δ α : ℝ) :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    ∫ m, m ∂(maternHilbertPrior m_prior d_x γ δ α) = m_prior := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  exact integral_hilbertGaussian m_prior (maternCovarianceOp d_x γ δ α)

/-- Centered covariance operator identity for `maternHilbertPrior` whenever $d_x \ge 1$,
$\gamma, \delta, \alpha > 0$, and $d_x / 2 < \alpha$. -/
theorem centeredCovarianceOperator_maternHilbertPrior (m_prior : lp (fun _ : ℕ ↦ ℝ) 2)
    {d_x : ℕ} (hd : 1 ≤ d_x) {γ δ α : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hα : 0 < α)
    (hreg : (d_x : ℝ) / 2 < α) :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
    centeredCovarianceOperator (maternHilbertPrior m_prior d_x γ δ α) =
      maternCovarianceOp d_x γ δ α := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  exact centeredCovarianceOperator_hilbertGaussian m_prior
    (isPositive_maternCovarianceOp d_x hγ hδ)
    (maternCovarianceOp_mem_traceClass hd hγ hδ hα hreg)

/-- Full topological support of `maternHilbertPrior` on `ℓ²(ℕ, ℝ)` in the trace-class regime. -/
theorem support_maternHilbertPrior (m_prior : lp (fun _ : ℕ ↦ ℝ) 2)
    {d_x : ℕ} (hd : 1 ≤ d_x) {γ δ α : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hα : 0 < α)
    (hreg : (d_x : ℝ) / 2 < α) :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    (maternHilbertPrior m_prior d_x γ δ α).support = Set.univ := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have hker := ker_maternCovarianceOp_eq_bot hd hγ hδ hα hreg
  have hcov := centeredCovarianceOperator_maternHilbertPrior m_prior hd hγ hδ hα hreg
  exact IsGaussian.support_eq_univ_of_ker_centeredCovarianceOperator_eq_bot (by rwa [hcov])

end MaternPrior

/-! ### 4. Bayes' Rule, Model Evidence, and Posterior Radon–Nikodym Derivative -/

section BayesRuleAndEvidence

variable {M : Type*} [MeasurableSpace M] {K d_y : ℕ}

/-- Model evidence (marginal likelihood normalization constant)
$p(\mathbf{y}) = \int_{\mathcal{M}} p_{\mathrm{like}}(\mathbf{y} \mid m) \,
d\mu_{\mathrm{prior}}(m)$. -/
def modelEvidence (μ_prior : Measure M) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (active : Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) : ℝ :=
  ∫ m, hilbertLikelihood Γ_noise active F y m ∂μ_prior

/-- Definitional unfolding of `modelEvidence`. -/
theorem modelEvidence_def (μ_prior : Measure M) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (active : Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    modelEvidence μ_prior Γ_noise active F y =
      ∫ m, hilbertLikelihood Γ_noise active F y m ∂μ_prior := by rfl

/-- Unconditional integrability of `hilbertLikelihood` against any probability measure `μ_prior`
when `Γ_noise.PosDef` and each `F k` is measurable. -/
theorem integrable_hilbertLikelihood (μ_prior : Measure M) [IsProbabilityMeasure μ_prior]
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef) (active : Finset (Fin K))
    {F : Fin K → M → EuclideanSpace ℝ (Fin d_y)} (hF : ∀ k, Measurable (F k))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    Integrable (hilbertLikelihood Γ_noise active F y) μ_prior := by
  refine Integrable.of_bound
    (measurable_hilbertLikelihood Γ_noise active hF y).aestronglyMeasurable 1
    (ae_of_all _ fun m ↦ ?_)
  rw [Real.norm_of_nonneg (hilbertLikelihood_pos Γ_noise active F y m).le]
  exact hilbertLikelihood_le_one hΓ active F y m

/-- Unconditional strict positivity of `modelEvidence`: $0 < p(\mathbf{y})$. -/
theorem modelEvidence_pos (μ_prior : Measure M) [IsProbabilityMeasure μ_prior]
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef) (active : Finset (Fin K))
    {F : Fin K → M → EuclideanSpace ℝ (Fin d_y)} (hF : ∀ k, Measurable (F k))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    0 < modelEvidence μ_prior Γ_noise active F y := by
  rw [modelEvidence_def, integral_pos_iff_support_of_nonneg
    (fun m ↦ (hilbertLikelihood_pos Γ_noise active F y m).le)
    (integrable_hilbertLikelihood μ_prior hΓ active hF y)]
  have hsupp : Function.support (hilbertLikelihood Γ_noise active F y) = Set.univ := by
    ext m; simp [Function.mem_support, (hilbertLikelihood_pos Γ_noise active F y m).ne']
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Unconditional upper bound `modelEvidence ≤ 1`. -/
theorem modelEvidence_le_one (μ_prior : Measure M) [IsProbabilityMeasure μ_prior]
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef) (active : Finset (Fin K))
    {F : Fin K → M → EuclideanSpace ℝ (Fin d_y)} (hF : ∀ k, Measurable (F k))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    modelEvidence μ_prior Γ_noise active F y ≤ 1 := by
  rw [modelEvidence_def]
  calc ∫ m, hilbertLikelihood Γ_noise active F y m ∂μ_prior
      ≤ ∫ _ : M, (1 : ℝ) ∂μ_prior :=
        integral_mono (integrable_hilbertLikelihood μ_prior hΓ active hF y)
          (integrable_const 1) (hilbertLikelihood_le_one hΓ active F y)
    _ = 1 := by simp

/-- At the empty observation set, `modelEvidence = 1`. -/
@[simp, grind =] theorem modelEvidence_empty (μ_prior : Measure M) [IsProbabilityMeasure μ_prior]
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    modelEvidence μ_prior Γ_noise ∅ F y = 1 := by
  simp [modelEvidence_def]

/-- Bayesian posterior measure $\mu_{\mathrm{post}}$ defined via `Measure.withDensity` using
the normalized likelihood density $p_{\mathrm{like}}(\mathbf{y} \mid m) / p(\mathbf{y})$. -/
def bayesianPosterior (μ_prior : Measure M) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (active : Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) : Measure M :=
  μ_prior.withDensity fun m ↦
    ENNReal.ofReal
      (hilbertLikelihood Γ_noise active F y m / modelEvidence μ_prior Γ_noise active F y)

/-- Definitional unfolding of `bayesianPosterior`. -/
theorem bayesianPosterior_def (μ_prior : Measure M) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (active : Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    bayesianPosterior μ_prior Γ_noise active F y =
      μ_prior.withDensity fun m ↦
        ENNReal.ofReal
          (hilbertLikelihood Γ_noise active F y m / modelEvidence μ_prior Γ_noise active F y) := by
  rfl

/-- Total posterior mass equals `1`: `bayesianPosterior` is unconditionally a probability measure
when `μ_prior` is a probability measure, `Γ_noise.PosDef`, and each `F k` is measurable. -/
theorem isProbabilityMeasure_bayesianPosterior (μ_prior : Measure M)
    [IsProbabilityMeasure μ_prior] {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef)
    (active : Finset (Fin K)) {F : Fin K → M → EuclideanSpace ℝ (Fin d_y)}
    (hF : ∀ k, Measurable (F k)) (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    IsProbabilityMeasure (bayesianPosterior μ_prior Γ_noise active F y) := by
  refine ⟨?_⟩
  rw [bayesianPosterior_def, withDensity_apply _ .univ, Measure.restrict_univ]
  have hev : 0 < modelEvidence μ_prior Γ_noise active F y :=
    modelEvidence_pos μ_prior hΓ active hF y
  have hint : Integrable (fun m ↦
      hilbertLikelihood Γ_noise active F y m / modelEvidence μ_prior Γ_noise active F y) μ_prior :=
    (integrable_hilbertLikelihood μ_prior hΓ active hF y).div_const _
  have hnonneg : 0 ≤ᵐ[μ_prior] fun m ↦
      hilbertLikelihood Γ_noise active F y m / modelEvidence μ_prior Γ_noise active F y :=
    ae_of_all _ fun m ↦
      div_nonneg (hilbertLikelihood_pos Γ_noise active F y m).le hev.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_div, ← modelEvidence_def,
    div_self hev.ne', ENNReal.ofReal_one]

/-- Posterior is always absolutely continuous with respect to the prior (`μ_post ≪ μ_prior`). -/
theorem bayesianPosterior_absolutelyContinuous (μ_prior : Measure M)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (active : Finset (Fin K))
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    bayesianPosterior μ_prior Γ_noise active F y ≪ μ_prior :=
  withDensity_absolutelyContinuous _ _

/-- Prior is absolutely continuous with respect to the posterior (`μ_prior ≪ μ_post`) because the
Gaussian likelihood is strictly positive everywhere. -/
theorem prior_absolutelyContinuous_bayesianPosterior (μ_prior : Measure M)
    [IsProbabilityMeasure μ_prior] {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef)
    (active : Finset (Fin K)) {F : Fin K → M → EuclideanSpace ℝ (Fin d_y)}
    (hF : ∀ k, Measurable (F k)) (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    μ_prior ≪ bayesianPosterior μ_prior Γ_noise active F y := by
  have hev := modelEvidence_pos μ_prior hΓ active hF y
  rw [bayesianPosterior_def]
  refine absolutelyContinuous_withDensity_ofReal ?_ ?_
  · exact ((measurable_hilbertLikelihood Γ_noise active hF y).div_const _).aemeasurable
  · exact ae_of_all _ fun m ↦ div_pos (hilbertLikelihood_pos Γ_noise active F y m) hev

/-- **Bayes' rule Radon–Nikodym derivative**:
$\frac{d\mu_{\mathrm{post}}}{d\mu_{\mathrm{prior}}}(m) = \frac{1}{p(\mathbf{y})}
p_{\mathrm{like}}(\mathbf{y} \mid m)$ `μ_prior`-almost everywhere. -/
theorem rnDeriv_bayesianPosterior (μ_prior : Measure M) [IsProbabilityMeasure μ_prior]
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (active : Finset (Fin K))
    {F : Fin K → M → EuclideanSpace ℝ (Fin d_y)} (hF : ∀ k, Measurable (F k))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    (bayesianPosterior μ_prior Γ_noise active F y).rnDeriv μ_prior =ᵐ[μ_prior]
      fun m ↦ ENNReal.ofReal
        (hilbertLikelihood Γ_noise active F y m / modelEvidence μ_prior Γ_noise active F y) := by
  rw [bayesianPosterior_def]
  exact Measure.rnDeriv_withDensity μ_prior
    (((measurable_hilbertLikelihood Γ_noise active hF y).div_const _).ennreal_ofReal)

end BayesRuleAndEvidence

/-! ### 5. Sequential Bayesian Optimal Experimental Design and Sequential Bayes Coherence -/

section SequentialBoed

/-- Partition of the $K$ observation indices into $N$ nonempty disjoint stage index sets
$\mathcal{K}_1, \dots, \mathcal{K}_N$. -/
def IsStageTimePartition (N K : ℕ) (stageTimes : Fin N → Finset (Fin K)) : Prop :=
  (∀ n : Fin N, (stageTimes n).Nonempty) ∧
    (Set.univ : Set (Fin N)).PairwiseDisjoint stageTimes ∧
    Finset.univ.biUnion stageTimes = Finset.univ

/-- Definitional unfolding of `IsStageTimePartition`. -/
theorem isStageTimePartition_def (N K : ℕ) (stageTimes : Fin N → Finset (Fin K)) :
    IsStageTimePartition N K stageTimes =
      ((∀ n : Fin N, (stageTimes n).Nonempty) ∧
        (Set.univ : Set (Fin N)).PairwiseDisjoint stageTimes ∧
        Finset.univ.biUnion stageTimes = Finset.univ) := by rfl

/-- Equivalence characterization of `IsStageTimePartition`. -/
@[simp, grind =] theorem isStageTimePartition_iff {N K : ℕ}
    {stageTimes : Fin N → Finset (Fin K)} :
    IsStageTimePartition N K stageTimes ↔
      (∀ n : Fin N, (stageTimes n).Nonempty) ∧
        (Set.univ : Set (Fin N)).PairwiseDisjoint stageTimes ∧
        Finset.univ.biUnion stageTimes = Finset.univ := by rfl

/-- Cardinalities of stage index sets in an `IsStageTimePartition` sum to $K$. -/
theorem IsStageTimePartition.sum_card {N K : ℕ} {stageTimes : Fin N → Finset (Fin K)}
    (hp : IsStageTimePartition N K stageTimes) :
    ∑ n : Fin N, (stageTimes n).card = K := by
  have hdisj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint stageTimes := by
    simpa using hp.2.1
  rw [← Finset.card_biUnion hdisj, hp.2.2]; simp

/-- Synthetic observation generated from a sampled parameter $m \sim \mu_{\mathrm{prior}}$ and
noise vector $\boldsymbol{\epsilon} \sim \bigotimes_{k} \mathcal{N}(0,
\boldsymbol{\Gamma}_{\mathrm{noise}})$ at time index $k$. -/
def syntheticStageObservation {M : Type*} {K d_y : ℕ}
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (m : M)
    (ε : Fin K → EuclideanSpace ℝ (Fin d_y)) (k : Fin K) : EuclideanSpace ℝ (Fin d_y) :=
  noisyObservation (F k) m (ε k)

/-- Definitional unfolding of `syntheticStageObservation`. -/
theorem syntheticStageObservation_def {M : Type*} {K d_y : ℕ}
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (m : M)
    (ε : Fin K → EuclideanSpace ℝ (Fin d_y)) (k : Fin K) :
    syntheticStageObservation F m ε k = F k m + ε k := by rfl

variable {M : Type*} [MeasurableSpace M] {K d_y : ℕ}

/-- Empty active observation set recovers the initial prior $\mu(m \mid \emptyset) =
\mu_{\mathrm{prior}}$. -/
@[simp] theorem bayesianPosterior_empty (μ_prior : Measure M) [IsProbabilityMeasure μ_prior]
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    bayesianPosterior μ_prior Γ_noise ∅ F y = μ_prior := by
  simp [bayesianPosterior_def]

/-- **Sequential Bayesian updating coherence**: conditioning the stage-$(n-1)$ posterior
`bayesianPosterior μ_prior Γ_noise prevActive F y` on new stage-$n$ observations `newActive`
disjoint from `prevActive` yields the exact same measure as batch conditioning on
`prevActive ∪ newActive`. -/
theorem bayesianPosterior_stage_update (μ_prior : Measure M) [IsProbabilityMeasure μ_prior]
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef)
    {prevActive newActive : Finset (Fin K)} (hdisj : Disjoint prevActive newActive)
    {F : Fin K → M → EuclideanSpace ℝ (Fin d_y)} (hF : ∀ k, Measurable (F k))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    let μ_prev := bayesianPosterior μ_prior Γ_noise prevActive F y
    bayesianPosterior μ_prev Γ_noise newActive F y =
      bayesianPosterior μ_prior Γ_noise (prevActive ∪ newActive) F y := by
  intro μ_prev
  have : IsProbabilityMeasure μ_prev :=
    isProbabilityMeasure_bayesianPosterior μ_prior hΓ prevActive hF y
  have hev_prev : 0 < modelEvidence μ_prior Γ_noise prevActive F y :=
    modelEvidence_pos μ_prior hΓ prevActive hF y
  have hev_union : 0 < modelEvidence μ_prior Γ_noise (prevActive ∪ newActive) F y :=
    modelEvidence_pos μ_prior hΓ (prevActive ∪ newActive) hF y
  have hm_prev : Measurable (fun m ↦ ENNReal.ofReal
      (hilbertLikelihood Γ_noise prevActive F y m /
        modelEvidence μ_prior Γ_noise prevActive F y)) :=
    ((measurable_hilbertLikelihood Γ_noise prevActive hF y).div_const _).ennreal_ofReal
  have hm_new : Measurable (fun m ↦ ENNReal.ofReal
      (hilbertLikelihood Γ_noise newActive F y m /
        modelEvidence μ_prev Γ_noise newActive F y)) :=
    ((measurable_hilbertLikelihood Γ_noise newActive hF y).div_const _).ennreal_ofReal
  have hnonneg_prev : ∀ m, 0 ≤
      hilbertLikelihood Γ_noise prevActive F y m /
        modelEvidence μ_prior Γ_noise prevActive F y :=
    fun m ↦ div_nonneg (hilbertLikelihood_pos Γ_noise prevActive F y m).le hev_prev.le
  have hev_prod : modelEvidence μ_prev Γ_noise newActive F y =
      modelEvidence μ_prior Γ_noise (prevActive ∪ newActive) F y /
        modelEvidence μ_prior Γ_noise prevActive F y := by
    rw [modelEvidence_def, modelEvidence_def, show μ_prev = bayesianPosterior μ_prior Γ_noise
      prevActive F y from rfl, bayesianPosterior_def]
    rw [integral_withDensity_eq_integral_toReal_smul hm_prev
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [smul_eq_mul]
    have hcongr : (fun m ↦
        (ENNReal.ofReal (hilbertLikelihood Γ_noise prevActive F y m /
          modelEvidence μ_prior Γ_noise prevActive F y)).toReal *
          hilbertLikelihood Γ_noise newActive F y m) =
        fun m ↦ hilbertLikelihood Γ_noise (prevActive ∪ newActive) F y m /
          modelEvidence μ_prior Γ_noise prevActive F y := by
      ext m
      rw [ENNReal.toReal_ofReal (hnonneg_prev m),
        hilbertLikelihood_union Γ_noise hdisj, div_mul_eq_mul_div]
    rw [hcongr, integral_div]
  rw [bayesianPosterior_def, bayesianPosterior_def]
  change (μ_prior.withDensity fun m ↦ ENNReal.ofReal
      (hilbertLikelihood Γ_noise prevActive F y m /
        modelEvidence μ_prior Γ_noise prevActive F y)).withDensity
      (fun m ↦ ENNReal.ofReal
        (hilbertLikelihood Γ_noise newActive F y m /
          modelEvidence μ_prev Γ_noise newActive F y)) =
    μ_prior.withDensity fun m ↦ ENNReal.ofReal
      (hilbertLikelihood Γ_noise (prevActive ∪ newActive) F y m /
        modelEvidence μ_prior Γ_noise (prevActive ∪ newActive) F y)
  rw [← withDensity_mul μ_prior hm_prev hm_new]
  refine withDensity_congr_ae (ae_of_all _ fun m ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hnonneg_prev m), hilbertLikelihood_union Γ_noise hdisj, hev_prod]
  congr 1
  field_simp [hev_prev.ne', hev_union.ne']

/-- Iterated sequential update over `s : Finset ι` agrees with batch conditioning on
`s.biUnion stageTimes`. -/
theorem bayesianPosterior_biUnion {ι : Type*} (μ_prior : Measure M)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (stageTimes : ι → Finset (Fin K)) (s : Finset ι)
    (F : Fin K → M → EuclideanSpace ℝ (Fin d_y)) (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    s.fold (fun a b ↦ a ∪ b) ∅ stageTimes = s.biUnion stageTimes ∧
      bayesianPosterior μ_prior Γ_noise (s.biUnion stageTimes) F y =
        bayesianPosterior μ_prior Γ_noise (s.fold (fun a b ↦ a ∪ b) ∅ stageTimes) F y := by
  classical
  have hfold : s.fold (fun a b ↦ a ∪ b) ∅ stageTimes = s.biUnion stageTimes := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.biUnion_insert, ih]
  exact ⟨hfold, by rw [hfold]⟩

/-- Cumulative stagewise D-optimality objective $\sum_{n=0}^{N-1} D_{\mathrm{opt}}(\mu_{n+1}
\parallel \mu_n)$. -/
def sboedCumulativeDOpt {N : ℕ} (dOpt : Measure M → Measure M → ℝ)
    (postSeq : Fin (N + 1) → Measure M) : ℝ :=
  ∑ n : Fin N, dOpt (postSeq n.succ) (postSeq (Fin.castSucc n))

/-- Definitional unfolding of `sboedCumulativeDOpt`. -/
theorem sboedCumulativeDOpt_def {N : ℕ} (dOpt : Measure M → Measure M → ℝ)
    (postSeq : Fin (N + 1) → Measure M) :
    sboedCumulativeDOpt dOpt postSeq =
      ∑ n : Fin N, dOpt (postSeq n.succ) (postSeq (Fin.castSucc n)) := by rfl

/-- Expected SBOED objective $\mathbb{E}_{(m, \boldsymbol{\epsilon}) \sim \mu_{\mathrm{prior}}
\otimes \mu_{\mathrm{noise}}}[\sum_{n} D_{\mathrm{opt}}(\mu_{n+1} \parallel \mu_n)]$ under the
joint prior-and-noise observation model. -/
def sboedExpectedObjective {N : ℕ} (μ_prior : Measure M)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (dOpt : Measure M → Measure M → ℝ)
    (stagePost : M → (Fin K → EuclideanSpace ℝ (Fin d_y)) → Fin (N + 1) → Measure M) : ℝ :=
  ∫ p : M × (Fin K → EuclideanSpace ℝ (Fin d_y)),
    sboedCumulativeDOpt dOpt (stagePost p.1 p.2)
    ∂(μ_prior.prod (gaussianNoiseProductMeasure K Γ_noise))

/-- Definitional unfolding of `sboedExpectedObjective`. -/
theorem sboedExpectedObjective_def {N : ℕ} (μ_prior : Measure M)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (dOpt : Measure M → Measure M → ℝ)
    (stagePost : M → (Fin K → EuclideanSpace ℝ (Fin d_y)) → Fin (N + 1) → Measure M) :
    sboedExpectedObjective μ_prior Γ_noise dOpt stagePost =
      ∫ p : M × (Fin K → EuclideanSpace ℝ (Fin d_y)),
        sboedCumulativeDOpt dOpt (stagePost p.1 p.2)
        ∂(μ_prior.prod (gaussianNoiseProductMeasure K Γ_noise)) := by rfl

end SequentialBoed

/-! ### 6. Markov Decision Process Formulation of SBOED -/

section SboedMdp

/-- Information history state $\mathbf{x}_n = [\mathbf{d}_1, \mathbf{y}_1, \dots,
\mathbf{d}_{n-1}, \mathbf{y}_{n-1}]$ prior to stage $n$. -/
abbrev ExperimentHistory (D Y : Type*) (n : ℕ) : Type _ :=
  Fin n → D × Y

/-- Empty initial information history $\mathbf{x}_1 = \emptyset$ at stage $0$. -/
def emptyHistory (D Y : Type*) : ExperimentHistory D Y 0 :=
  Fin.elim0

/-- Definitional unfolding of `emptyHistory`. -/
theorem emptyHistory_def (D Y : Type*) : emptyHistory D Y = Fin.elim0 := by rfl

/-- Uniqueness of the empty initial state `ExperimentHistory D Y 0`. -/
theorem eq_emptyHistory {D Y : Type*} (x : ExperimentHistory D Y 0) :
    x = emptyHistory D Y :=
  Subsingleton.elim x _

/-- Deterministic stage-$n$ design policy $\pi_n : \mathcal{X}_n \to \mathcal{D}$. -/
abbrev StagePolicy (D Y : Type*) (n : ℕ) : Type _ :=
  ExperimentHistory D Y n → D

/-- Complete sequence of deterministic stage policies $\pi = \{\pi_1, \dots, \pi_N\}$. -/
abbrev PolicySeq (D Y : Type*) (N : ℕ) : Type _ :=
  ∀ n : Fin N, StagePolicy D Y n.val

/-- MDP transition dynamics $\mathcal{T}(\mathbf{x}_n, \mathbf{d}_n, \mathbf{y}_n) =
[\mathbf{x}_n, \mathbf{d}_n, \mathbf{y}_n]$ appending the stage-$n$ design-observation pair. -/
def mdpTransition {D Y : Type*} {n : ℕ} (x : ExperimentHistory D Y n) (d : D) (y : Y) :
    ExperimentHistory D Y (n + 1) :=
  Fin.snoc x (d, y)

/-- Definitional unfolding of `mdpTransition`. -/
theorem mdpTransition_def {D Y : Type*} {n : ℕ} (x : ExperimentHistory D Y n) (d : D) (y : Y) :
    mdpTransition x d y = Fin.snoc x (d, y) := by rfl

/-- Earlier history entries are preserved under `mdpTransition`. -/
@[simp, grind =] theorem mdpTransition_castSucc {D Y : Type*} {n : ℕ}
    (x : ExperimentHistory D Y n) (d : D) (y : Y) (j : Fin n) :
    mdpTransition x d y (Fin.castSucc j) = x j := by
  simp [mdpTransition_def]

/-- The final history entry added by `mdpTransition` is `(d, y)`. -/
@[simp, grind =] theorem mdpTransition_last {D Y : Type*} {n : ℕ}
    (x : ExperimentHistory D Y n) (d : D) (y : Y) :
    mdpTransition x d y (Fin.last n) = (d, y) := by
  simp [mdpTransition_def]

/-- Injectivity of `mdpTransition` in `(x, d, y)`. -/
theorem mdpTransition_injective {D Y : Type*} {n : ℕ} :
    Function.Injective (fun p : ExperimentHistory D Y n × D × Y ↦
      mdpTransition p.1 p.2.1 p.2.2) := by
  rintro ⟨x₁, d₁, y₁⟩ ⟨x₂, d₂, y₂⟩ h
  have hx : x₁ = x₂ := funext fun j ↦ by
    simpa [mdpTransition_castSucc] using congrFun h (Fin.castSucc j)
  have hlast : (d₁, y₁) = (d₂, y₂) := by
    simpa [mdpTransition_last] using congrFun h (Fin.last n)
  rcases hlast with ⟨rfl, rfl⟩; subst hx; rfl

/-- One-hot stage indicator vector $e_n \in \mathbb{R}^N$ encoding the current stage `n : Fin N`. -/
def oneHotStage {N : ℕ} (n : Fin N) (j : Fin N) : ℝ :=
  if j = n then 1 else 0

/-- Definitional unfolding of `oneHotStage`. -/
theorem oneHotStage_def {N : ℕ} (n : Fin N) (j : Fin N) :
    oneHotStage n j = if j = n then 1 else 0 := by rfl

/-- Zero-padded fixed-dimensional neural-network history representation
$[\mathbf{d}_1, \dots, \mathbf{d}_{n}, \mathbf{0}, \dots, \mathbf{0},
\mathbf{y}_1, \dots, \mathbf{y}_{n}, \mathbf{0}, \dots, \mathbf{0}]$. -/
def zeroPadHistory {D Y : Type*} [Zero D] [Zero Y] {N : ℕ} (n : Fin N)
    (x : ExperimentHistory D Y n.val) : (Fin (N - 1) → D) × (Fin (N - 1) → Y) :=
  (fun i ↦ if h : i.val < n.val then (x ⟨i.val, h⟩).1 else 0,
   fun i ↦ if h : i.val < n.val then (x ⟨i.val, h⟩).2 else 0)

/-- Definitional unfolding of `zeroPadHistory`. -/
theorem zeroPadHistory_def {D Y : Type*} [Zero D] [Zero Y] {N : ℕ} (n : Fin N)
    (x : ExperimentHistory D Y n.val) :
    zeroPadHistory n x =
      (fun i ↦ if h : i.val < n.val then (x ⟨i.val, h⟩).1 else 0,
       fun i ↦ if h : i.val < n.val then (x ⟨i.val, h⟩).2 else 0) := by rfl

/-- Joint injectivity of `(oneHotStage n, zeroPadHistory n x)` across all stages `n : Fin N` and
variable-length histories `x : ExperimentHistory D Y n.val`. -/
theorem zeroPadHistory_injective {D Y : Type*} [Zero D] [Zero Y] {N : ℕ} :
    Function.Injective (fun s : Σ n : Fin N, ExperimentHistory D Y n.val ↦
      (oneHotStage s.1, zeroPadHistory s.1 s.2)) := by
  rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ h
  rcases Prod.mk.inj h with ⟨hstage, hpad⟩
  have hn : n₁ = n₂ := by
    by_contra hne
    have hval := congrFun hstage n₁
    simp [oneHotStage_def, hne] at hval
  subst hn
  rcases Prod.mk.inj hpad with ⟨hd, hy⟩
  refine Sigma.eq rfl (funext fun i ↦ Prod.ext ?_ ?_)
  · have hi_lt : i.val < N - 1 := by omega
    have hdi := congrFun hd ⟨i.val, hi_lt⟩
    simpa [dite_eq_left i.isLt] using hdi
  · have hi_lt : i.val < N - 1 := by omega
    have hyi := congrFun hy ⟨i.val, hi_lt⟩
    simpa [dite_eq_left i.isLt] using hyi

/-- Deterministic closed-loop rollout generating history $\mathbf{x}_k$ at step $k \le N$ under
policy sequence $\pi$ and stage observations $y_{\mathrm{seq}}$. -/
def rolloutHistory {D Y : Type*} {N : ℕ} (π : PolicySeq D Y N) (y_seq : Fin N → Y) :
    ∀ k : ℕ, k ≤ N → ExperimentHistory D Y k
  | 0, _ => emptyHistory D Y
  | k + 1, hk =>
      let prev := rolloutHistory π y_seq k (Nat.le_of_succ_le hk)
      let idx : Fin N := ⟨k, hk⟩
      mdpTransition prev (π idx prev) (y_seq idx)

/-- Rollout step zero produces `emptyHistory`. -/
@[simp] theorem rolloutHistory_zero {D Y : Type*} {N : ℕ} (π : PolicySeq D Y N)
    (y_seq : Fin N → Y) :
    rolloutHistory π y_seq 0 (Nat.zero_le N) = emptyHistory D Y := by
  simp [rolloutHistory]

/-- Rollout successor step applies `mdpTransition` with the policy action `π ⟨k, hk⟩ prev`. -/
theorem rolloutHistory_succ {D Y : Type*} {N : ℕ} (π : PolicySeq D Y N) (y_seq : Fin N → Y)
    {k : ℕ} (hk : k + 1 ≤ N) :
    rolloutHistory π y_seq (k + 1) hk =
      mdpTransition (rolloutHistory π y_seq k (Nat.le_of_succ_le hk))
        (π ⟨k, hk⟩ (rolloutHistory π y_seq k (Nat.le_of_succ_le hk))) (y_seq ⟨k, hk⟩) := by
  simp [rolloutHistory]

/-- Stage-$n$ Bayesian posterior conditioned solely on the information history vector
`x : ExperimentHistory D (Fin K_stage → EuclideanSpace ℝ (Fin d_y)) n`, formalizing its
sufficient-statistic property for the posterior distribution. -/
def historyPosterior {M D : Type*} [MeasurableSpace M] {K_stage d_y : ℕ}
    (μ_prior : Measure M) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (F_stage : D → Fin K_stage → M → EuclideanSpace ℝ (Fin d_y)) :
    ∀ {n : ℕ}, ExperimentHistory D (Fin K_stage → EuclideanSpace ℝ (Fin d_y)) n → Measure M
  | 0, _ => μ_prior
  | n + 1, x =>
      let prev := historyPosterior μ_prior Γ_noise F_stage (Fin.init x)
      let pair := x (Fin.last n)
      bayesianPosterior prev Γ_noise Finset.univ (F_stage pair.1) pair.2

/-- At stage zero (`emptyHistory`), `historyPosterior` equals `μ_prior`. -/
@[simp] theorem historyPosterior_zero {M D : Type*} [MeasurableSpace M] {K_stage d_y : ℕ}
    (μ_prior : Measure M) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (F_stage : D → Fin K_stage → M → EuclideanSpace ℝ (Fin d_y))
    (x : ExperimentHistory D (Fin K_stage → EuclideanSpace ℝ (Fin d_y)) 0) :
    historyPosterior μ_prior Γ_noise F_stage x = μ_prior := by
  simp [historyPosterior]

/-- Sufficient-statistic transition recurrence for `historyPosterior`: appending `(d, y)` updates
the posterior solely through `x` and `(d, y)`. -/
theorem historyPosterior_mdpTransition {M D : Type*} [MeasurableSpace M] {K_stage d_y n : ℕ}
    (μ_prior : Measure M) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (F_stage : D → Fin K_stage → M → EuclideanSpace ℝ (Fin d_y))
    (x : ExperimentHistory D (Fin K_stage → EuclideanSpace ℝ (Fin d_y)) n)
    (d : D) (y : Fin K_stage → EuclideanSpace ℝ (Fin d_y)) :
    historyPosterior μ_prior Γ_noise F_stage (mdpTransition x d y) =
      bayesianPosterior (historyPosterior μ_prior Γ_noise F_stage x)
        Γ_noise Finset.univ (F_stage d) y := by
  simp [historyPosterior, mdpTransition_def]

/-- Incremental immediate stage reward $g_n(\mathbf{x}_n, \mathbf{d}_n, \mathbf{y}_n) =
D_{\mathrm{opt}}(\mu(\cdot \mid \mathbf{x}_{n+1}) \parallel \mu(\cdot \mid \mathbf{x}_n))$. -/
def incrementalStageReward {M D Y : Type*} [MeasurableSpace M]
    (post : ∀ n, ExperimentHistory D Y n → Measure M)
    (dOpt : Measure M → Measure M → ℝ) (n : ℕ) (x : ExperimentHistory D Y n) (d : D)
    (y : Y) : ℝ :=
  dOpt (post (n + 1) (mdpTransition x d y)) (post n x)

/-- Definitional unfolding of `incrementalStageReward`. -/
theorem incrementalStageReward_def {M D Y : Type*} [MeasurableSpace M]
    (post : ∀ n, ExperimentHistory D Y n → Measure M)
    (dOpt : Measure M → Measure M → ℝ) (n : ℕ) (x : ExperimentHistory D Y n) (d : D)
    (y : Y) :
    incrementalStageReward post dOpt n x d y =
      dOpt (post (n + 1) (mdpTransition x d y)) (post n x) := by rfl

/-- Incremental terminal reward $g_{N+1}(\mathbf{x}_{N+1}) = 0$. -/
def incrementalTerminalReward {D Y : Type*} (N : ℕ) (_x : ExperimentHistory D Y N) : ℝ := 0

/-- Definitional unfolding of `incrementalTerminalReward`. -/
theorem incrementalTerminalReward_def {D Y : Type*} (N : ℕ) (x : ExperimentHistory D Y N) :
    incrementalTerminalReward N x = 0 := by rfl

/-- Terminal-formulation immediate stage reward $g_n(\mathbf{x}_n, \mathbf{d}_n, \mathbf{y}_n) = 0$.
-/
def terminalStageReward {D Y : Type*} (n : ℕ) (_x : ExperimentHistory D Y n) (_d : D)
    (_y : Y) : ℝ := 0

/-- Definitional unfolding of `terminalStageReward`. -/
theorem terminalStageReward_def {D Y : Type*} (n : ℕ) (x : ExperimentHistory D Y n) (d : D)
    (y : Y) : terminalStageReward n x d y = 0 := by rfl

/-- Terminal-formulation final reward $g_{N+1}(\mathbf{x}_{N+1}) =
D_{\mathrm{opt}}(\mu(\cdot \mid \mathbf{x}_{N+1}) \parallel \mu(\cdot \mid \mathbf{x}_1))$. -/
def terminalFinalReward {M D Y : Type*} [MeasurableSpace M] (N : ℕ)
    (post : ∀ n, ExperimentHistory D Y n → Measure M) (dOpt : Measure M → Measure M → ℝ)
    (xN : ExperimentHistory D Y N) : ℝ :=
  dOpt (post N xN) (post 0 (emptyHistory D Y))

/-- Definitional unfolding of `terminalFinalReward`. -/
theorem terminalFinalReward_def {M D Y : Type*} [MeasurableSpace M] (N : ℕ)
    (post : ∀ n, ExperimentHistory D Y n → Measure M) (dOpt : Measure M → Measure M → ℝ)
    (xN : ExperimentHistory D Y N) :
    terminalFinalReward N post dOpt xN = dOpt (post N xN) (post 0 (emptyHistory D Y)) := by rfl

/-- Episode total return $\sum_{n=0}^{N-1} g_n(\mathbf{x}_n, \pi_n(\mathbf{x}_n), \mathbf{y}_n)
+ g_N(\mathbf{x}_N)$ along a rollout under policy $\pi$ and observation sequence $y_{\mathrm{seq}}$.
-/
def episodeReturn {D Y : Type*} {N : ℕ}
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (y_seq : Fin N → Y) : ℝ :=
  (∑ n : Fin N,
    let x_n := rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt)
    g n.val x_n (π n x_n) (y_seq n)) +
    gTerm (rolloutHistory π y_seq N le_rfl)

/-- Definitional unfolding of `episodeReturn`. -/
theorem episodeReturn_def {D Y : Type*} {N : ℕ}
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (y_seq : Fin N → Y) :
    episodeReturn g gTerm π y_seq =
      (∑ n : Fin N,
        let x_n := rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt)
        g n.val x_n (π n x_n) (y_seq n)) +
        gTerm (rolloutHistory π y_seq N le_rfl) := by rfl

/-- MDP expected cumulative reward objective $U(\pi) = \mathbb{E}_{\mathbf{y}_{1:N} \mid \pi}[
\sum_{n=1}^N g_n(\mathbf{x}_n, \mathbf{d}_n, \mathbf{y}_n) + g_{N+1}(\mathbf{x}_{N+1})]$. -/
def mdpObjective {Ω D Y : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (obsGen : PolicySeq D Y N → Ω → Fin N → Y) (π : PolicySeq D Y N) : ℝ :=
  ∫ ω, episodeReturn g gTerm π (obsGen π ω) ∂P

/-- Definitional unfolding of `mdpObjective`. -/
theorem mdpObjective_def {Ω D Y : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (obsGen : PolicySeq D Y N → Ω → Fin N → Y) (π : PolicySeq D Y N) :
    mdpObjective P g gTerm obsGen π = ∫ ω, episodeReturn g gTerm π (obsGen π ω) ∂P := by rfl

/-- Log-determinant D-optimality functional
$D_{\mathrm{opt}}(\Sigma_{\mathrm{post}} \parallel \Sigma_{\mathrm{prior}}) =
\frac{1}{2} \log(\det \Sigma_{\mathrm{prior}} / \det \Sigma_{\mathrm{post}})$. -/
def logDetDOpt {d_m : ℕ} (C_post C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (C_prior.det / C_post.det)

/-- Definitional unfolding of `logDetDOpt`. -/
theorem logDetDOpt_def {d_m : ℕ} (C_post C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) :
    logDetDOpt C_post C_prior = (1 / 2 : ℝ) * Real.log (C_prior.det / C_post.det) := by rfl

private lemma fin_sum_sub_telescope' {N : ℕ} (f : Fin (N + 1) → ℝ) :
    (∑ n : Fin N, (f n.succ - f (Fin.castSucc n))) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (N + 1) ↦ f (Fin.castSucc k))
    have hcomm : ∀ k : Fin N, (Fin.castSucc k).succ = Fin.castSucc k.succ := fun _ ↦ Fin.ext rfl
    simp only [Fin.castSucc_zero] at hprev; simp_rw [hcomm]
    have hstep : f (Fin.last (N + 1)) - f (Fin.castSucc (Fin.last N)) =
        f (Fin.last N).succ - f (Fin.castSucc (Fin.last N)) := by rw [Fin.succ_last]
    linarith [hprev, hstep]

/-- **Exact telescoping equivalence of incremental and terminal D-optimality episode returns**:
whenever a history-valued positive-definite covariance assignment `covFn` satisfies `hPD`, the
incremental episode return equals the terminal episode return pathwise. -/
theorem episodeReturn_incremental_eq_terminal {D Y : Type*} {d_m N : ℕ}
    (covFn : ∀ n, ExperimentHistory D Y n → Matrix (Fin d_m) (Fin d_m) ℝ)
    (hPD : ∀ n (x : ExperimentHistory D Y n), (covFn n x).PosDef)
    (π : PolicySeq D Y N) (y_seq : Fin N → Y) :
    episodeReturn
        (fun n x d y ↦ logDetDOpt (covFn (n + 1) (mdpTransition x d y)) (covFn n x))
        (incrementalTerminalReward N) π y_seq =
      episodeReturn (terminalStageReward (D := D) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))) π y_seq := by
  rw [episodeReturn_def, episodeReturn_def, incrementalTerminalReward_def, add_zero]
  simp only [terminalStageReward_def, Finset.sum_const_zero, zero_add]
  let seq : Fin (N + 1) → Matrix (Fin d_m) (Fin d_m) ℝ := fun k ↦
    covFn k.val (rolloutHistory π y_seq k.val (Nat.le_of_lt_succ k.isLt))
  have hseq_pd (k : Fin (N + 1)) : (seq k).PosDef := hPD k.val _
  have hterm (n : Fin N) :
      logDetDOpt
          (covFn (n.val + 1) (mdpTransition
            (rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt))
            (π n (rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt))) (y_seq n)))
          (covFn n.val (rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt))) =
        (-(1 / 2 : ℝ) * Real.log (seq n.succ).det) -
          (-(1 / 2 : ℝ) * Real.log (seq (Fin.castSucc n)).det) := by
    have hsucc :
        mdpTransition (rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt))
          (π n (rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt))) (y_seq n) =
        rolloutHistory π y_seq (n.val + 1) n.isLt :=
      (rolloutHistory_succ π y_seq n.isLt).symm
    rw [hsucc]
    change logDetDOpt (seq n.succ) (seq (Fin.castSucc n)) = _
    rw [logDetDOpt_def,
      Real.log_div (hseq_pd (Fin.castSucc n)).det_pos.ne' (hseq_pd n.succ).det_pos.ne']
    ring
  simp_rw [hterm, fin_sum_sub_telescope' (fun k ↦ -(1 / 2 : ℝ) * Real.log (seq k).det)]
  change _ = logDetDOpt (seq (Fin.last N)) (seq 0)
  rw [logDetDOpt_def, Real.log_div (hseq_pd 0).det_pos.ne' (hseq_pd (Fin.last N)).det_pos.ne']
  ring

/-- **Exact equivalence of expected MDP objectives**
$U_{\mathrm{inc}}(\pi) = U_{\mathrm{term}}(\pi)$ between incremental and terminal D-optimality
reward formulations. -/
theorem mdpObjective_incremental_eq_terminal {Ω D Y : Type*} [MeasurableSpace Ω] {d_m N : ℕ}
    (P : Measure Ω) (covFn : ∀ n, ExperimentHistory D Y n → Matrix (Fin d_m) (Fin d_m) ℝ)
    (hPD : ∀ n (x : ExperimentHistory D Y n), (covFn n x).PosDef)
    (obsGen : PolicySeq D Y N → Ω → Fin N → Y) (π : PolicySeq D Y N) :
    mdpObjective P
        (fun n x d y ↦ logDetDOpt (covFn (n + 1) (mdpTransition x d y)) (covFn n x))
        (incrementalTerminalReward N) obsGen π =
      mdpObjective P (terminalStageReward (D := D) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))) obsGen π := by
  simp only [mdpObjective_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    episodeReturn_incremental_eq_terminal covFn hPD π (obsGen π ω))

end SboedMdp

/-! ### 7. Concrete Two-Stage Hilbert-Space Bayesian SBOED Benchmark -/

section BenchmarkTwoStageHilbert

/-- **Concrete non-degenerate two-stage Hilbert-space SBOED benchmark**: instantiates
`maternHilbertPrior` on `ℓ²(ℕ, ℝ)` with $d_x = 2, \alpha = 2, \gamma = 1/10, \delta = 8/10$,
verifies `IsHilbertPdeSolution` and `IsObservationTimeGrid` coupled through `hilbertPtoMap`,
proves positive evidence and sequential Bayesian updating coherence across a two-stage partition
of $K = 3$ observation times, and verifies exact incremental vs. terminal MDP D-optimality
equivalence for $N = 2$. -/
theorem benchmark_two_stage_hilbert_sboed :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
    let R : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 →
        StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      fun _ m ↦ -InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) m
    let u : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun m t ↦ t • m
    let t_obs : Fin 3 → ℝ := fun k ↦ (k.val : ℝ) + 1
    let B_obs : lp (fun _ : ℕ ↦ ℝ) 2 → EuclideanSpace ℝ (Fin 1) :=
      fun v ↦ WithLp.toLp 2 (fun _ ↦ v 0)
    let μ_prior := maternHilbertPrior (0 : lp (fun _ : ℕ ↦ ℝ) 2) 2 (1 / 10) (8 / 10) 2
    let stageTimes : Fin 2 → Finset (Fin 3) := fun n ↦ if n = 0 then {0, 1} else {2}
    let Γ_noise : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Fin 3 → lp (fun _ : ℕ ↦ ℝ) 2 → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ hilbertPtoMap B_obs (fun m ↦ u m (t_obs k))
    let y : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ WithLp.toLp 2 (fun _ ↦ (k.val + 1 : ℝ))
    let μ₁ := bayesianPosterior μ_prior Γ_noise (stageTimes 0) F y
    let μ₂ := bayesianPosterior μ₁ Γ_noise (stageTimes 1) F y
    let covFn : ∀ n, ExperimentHistory ℝ ℝ n → Matrix (Fin 2) (Fin 2) ℝ :=
      fun n _ ↦ Matrix.diagonal fun i ↦
        if i = 0 then (1 : ℝ) / ((n : ℝ) + 1) else (1 : ℝ) / ((n : ℝ) + 2)
    let π : PolicySeq ℝ ℝ 2 := fun _ _ ↦ 1
    let y_seq : Fin 2 → ℝ := ![1, 2]
    (∀ m, IsHilbertPdeSolution 4 R (fun _ ↦ 0) (u m) m) ∧
    IsObservationTimeGrid 4 t_obs ∧
    Summable (maternWeylEigenvalue 2 (1 / 10) (8 / 10) 2) ∧
    IsGaussian μ_prior ∧
    (∫ m, m ∂μ_prior = (0 : lp (fun _ : ℕ ↦ ℝ) 2)) ∧
    μ_prior.support = Set.univ ∧
    IsStageTimePartition 2 3 stageTimes ∧
    (∑ n : Fin 2, (stageTimes n).card = 3) ∧
    0 < modelEvidence μ_prior Γ_noise Finset.univ F y ∧
    modelEvidence μ_prior Γ_noise Finset.univ F y ≤ 1 ∧
    IsProbabilityMeasure μ₂ ∧
    μ₂ = bayesianPosterior μ_prior Γ_noise Finset.univ F y ∧
    episodeReturn
        (fun n x d y ↦ logDetDOpt (covFn (n + 1) (mdpTransition x d y)) (covFn n x))
        (incrementalTerminalReward 2) π y_seq =
      episodeReturn (terminalStageReward (D := ℝ) (Y := ℝ))
        (fun xN ↦ logDetDOpt (covFn 2 xN) (covFn 0 (emptyHistory ℝ ℝ))) π y_seq := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  intro m0 hb R u t_obs B_obs μ_prior stageTimes Γ_noise F y μ₁ μ₂ covFn π y_seq
  have hpde : ∀ m, IsHilbertPdeSolution 4 R (fun _ ↦ 0) (u m) m := fun m ↦ by
    refine ⟨by norm_num, by simp [u], fun t _ ↦ ?_⟩
    have hd : HasDerivAt (u m) m t := by simpa [u] using (hasDerivAt_id t).smul_const m
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hilbertPdeResidual_def, hd.deriv]; simp [R]
  have hgrid : IsObservationTimeGrid 4 t_obs := by
    refine ⟨by norm_num, fun i j hij ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
    · dsimp only [t_obs]; have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij; linarith
    · dsimp only [t_obs]; positivity
    · dsimp only [t_obs]; have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      linarith
  have hsum := summable_maternWeylEigenvalue_two_two (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 8 / 10)
  have hgauss : IsGaussian μ_prior := instIsGaussianMaternHilbertPrior _ 2 (1 / 10) (8 / 10) 2
  have hmean : ∫ m, m ∂μ_prior = 0 := integral_maternHilbertPrior 0 2 (1 / 10) (8 / 10) 2
  have hsupp : μ_prior.support = Set.univ :=
    support_maternHilbertPrior 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hpart : IsStageTimePartition 2 3 stageTimes := by
    refine ⟨fun n ↦ ?_, fun m _ n _ hmn ↦ ?_, ?_⟩
    · fin_cases n
      · exact ⟨0, by simp [stageTimes]⟩
      · exact ⟨2, by simp [stageTimes]⟩
    · change Disjoint (stageTimes m) (stageTimes n)
      rw [Finset.disjoint_left]; intro k hkm hkn
      fin_cases m <;> fin_cases n
      · exact (hmn rfl).elim
      · dsimp only [stageTimes] at hkm hkn; fin_cases k <;> simp_all
      · dsimp only [stageTimes] at hkm hkn; fin_cases k <;> simp_all
      · exact (hmn rfl).elim
    · ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      fin_cases k
      · exact ⟨0, by simp [stageTimes]⟩
      · exact ⟨0, by simp [stageTimes]⟩
      · exact ⟨1, by simp [stageTimes]⟩
  have hdisj : Disjoint (stageTimes 0) (stageTimes 1) :=
    hpart.2.1 (Set.mem_univ _) (Set.mem_univ _) (by decide)
  have hunion : stageTimes 0 ∪ stageTimes 1 = Finset.univ := by
    ext k; fin_cases k <;> simp [stageTimes]
  have hF : ∀ k : Fin 3, Measurable (F k) := fun k ↦ by
    have hcont : Continuous (F k) := by
      refine PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun _ ↦ ?_)
      exact continuous_const.mul ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous)
    exact hcont.measurable
  have hΓ : Γ_noise.PosDef := Matrix.PosDef.one
  have hev_pos := modelEvidence_pos μ_prior hΓ Finset.univ hF y
  have hev_le := modelEvidence_le_one μ_prior hΓ Finset.univ hF y
  have hcoh : μ₂ = bayesianPosterior μ_prior Γ_noise Finset.univ F y := by
    dsimp only [μ₂, μ₁]
    rw [bayesianPosterior_stage_update μ_prior hΓ hdisj hF y, hunion]
  have hprob : IsProbabilityMeasure μ₂ := by
    rw [hcoh]
    exact isProbabilityMeasure_bayesianPosterior μ_prior hΓ Finset.univ hF y
  have hPD : ∀ n (x : ExperimentHistory ℝ ℝ n), (covFn n x).PosDef := fun n _ ↦ by
    refine Matrix.posDef_diagonal_iff.mpr fun i ↦ ?_
    split_ifs <;> positivity
  exact ⟨hpde, hgrid, hsum, hgauss, hmean, hsupp, hpart, hpart.sum_card, hev_pos, hev_le, hprob,
    hcoh, episodeReturn_incremental_eq_terminal covFn hPD π y_seq⟩

end BenchmarkTwoStageHilbert

end Papers.arxiv_2601_05868
