module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.SpectralGapBernstein.BlockMGF
public import Papers.arxiv_2610_13916.IntegralProbabilityMetric

import PaperLib.Probability.MarkovChain.SpectralGapBernstein.JiangBernstein
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Empirical Occupation Measures, Banach Poisson Equations, and Markov Martingale Decompositions

This module develops the empirical occupation measure infrastructure, Banach-space Neumann-series
Poisson operator inversion, and Bochner-space Poisson martingale decomposition from Section 3.2 and
Appendix C.1 of Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`):

1. **Empirical occupation measures, partial-sum MMD identity, and effective sample size**:
   burn-in and standard empirical occupation measures
   (`empiricalBurnInOccupationMeasure`, `empiricalOccupationMeasure`),
   exact reduction of $\mathrm{MMD}_\phi(\hat{\mu}_{T, t_0}, \pi)$ to the Hilbert-space partial-sum
   norm, and effective sample size `effectiveSampleSize`.
2. **Banach Neumann-series Poisson equation**: continuous linear equivalence
   `poissonEquiv` inverting $I - P$ on any complete real Banach space under power
   decay $\|(P^k) f\| \le C \rho^k \|f\|$, with unique solution $u = \sum_{k=0}^\infty P^k g$ and
   norm bound $\|u\| \le \frac{C}{1 - \rho} \|g\|$.
3. **Bochner Poisson solution, conditional variance observable, and Markov martingale
   decomposition**: pointwise Neumann-series solution `poissonSolution` under
   `IsUniformMMDRelaxed`, uniform bound $\|u(x)\|_{\mathcal{H}} \le \tau_\theta$,
   pointwise and $L_0^2(\pi; \mathcal{H})$ Poisson equations, conditional variance observable
   `poissonCondVar` with spectral-gap mean bound
   $\pi(V_u) \le \frac{1 + \rho}{1 - \rho} \|\phi - m_\phi(\pi)\|_\pi^2$, and martingale-difference
   characterization on `(ℕ → X, markovChainLaw μ₀ P)`.

## Main declarations

- `empiricalBurnInOccupationMeasure`, `empiricalOccupationMeasure`,
  `mmd_empiricalBurnInOccupationMeasure_eq`,
  `mmd_empiricalOccupationMeasure_eq`, `effectiveSampleSize`,
  `effectiveSampleSize_eq_div_markovRelaxationTime`.
- `poissonEquiv`, `existsUnique_poisson_eq`.
- `poissonSolution`, `IsUniformMMDRelaxed.norm_poissonSolution_le`,
  `IsUniformMMDRelaxed.poissonSolution_sub_markovBochnerFun`,
  `IsUniformMMDRelaxed.integral_norm_poissonSolution_sq_le`.
- `poissonCondVar`, `IsUniformMMDRelaxed.poissonCondVar_le_sq`,
  `IsUniformMMDRelaxed.integral_poissonCondVar_le_centered`,
  `IsUniformMMDRelaxed.integral_poissonCondVar_le`,
  `poissonMartingaleDiff`,
  `IsUniformMMDRelaxed.sum_sub_meanEmbedding_eq_martingale_add_boundary`,
  `IsUniformMMDRelaxed.condExp_poissonMartingaleDiff`,
  `IsUniformMMDRelaxed.condExp_norm_poissonMartingaleDiff_sq`.
- `measurable_mmd_empiricalOccupationMeasure`, `hasLaw_shift_burnIn`,
  `measureReal_mmd_burnIn_gt_eq_path`, `quadVar_quantile_le_envelope`,
  `pinelis_boundary_le_threshold`.

## Source correspondence

- `convergence_rate.tex`:
  - `\label{eq:t-eff-def}`: `effectiveSampleSize`,
    `effectiveSampleSize_eq_div_markovRelaxationTime`.
- `main_proof.tex`:
  - `\label{eq:mmd-partial-sum}`: `mmd_empiricalBurnInOccupationMeasure_eq`,
    `mmd_empiricalOccupationMeasure_eq`.
  - `\label{prop:poisson-admits-solution}`: `poissonEquiv`,
    `existsUnique_poisson_eq`.
  - `\label{eq:u-linf}`, `\label{mart_dec}`, `\label{eq:vu-infty-norm}`, `\label{eq:pi-vu}`:
    `poissonSolution`, `IsUniformMMDRelaxed.norm_poissonSolution_le`,
    `poissonMartingaleDiff`,
    `IsUniformMMDRelaxed.sum_sub_meanEmbedding_eq_martingale_add_boundary`,
    `poissonCondVar`, `IsUniformMMDRelaxed.integral_poissonCondVar_le`.
-/

@[expose] public section

open Filter Finset ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Empirical occupation measures, partial-sum MMD identity, and effective sample size -/

section EmpiricalOccupationMeasure

variable {X : Type*} [MeasurableSpace X]

/-- Empirical occupation measure of a trajectory `X_traj : ℕ → X` over a horizon `T` after a
burn-in period `t₀`:
$\hat{\mu}_{T, t_0} := \frac{1}{T} \sum_{t=0}^{T-1} \delta_{X_{t_0 + t}}$. -/
noncomputable def empiricalBurnInOccupationMeasure (X_traj : ℕ → X) (T t₀ : ℕ) : Measure X :=
  (T : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range T, Measure.dirac (X_traj (t₀ + t))

/-- Definitional unfolding of `empiricalBurnInOccupationMeasure`. -/
theorem empiricalBurnInOccupationMeasure_def (X_traj : ℕ → X) (T t₀ : ℕ) :
    empiricalBurnInOccupationMeasure X_traj T t₀ =
      (T : ℝ≥0∞)⁻¹ • ∑ t ∈ Finset.range T, Measure.dirac (X_traj (t₀ + t)) :=
  rfl

@[simp, grind =]
theorem empiricalBurnInOccupationMeasure_zero_left (X_traj : ℕ → X) (t₀ : ℕ) :
    empiricalBurnInOccupationMeasure X_traj 0 t₀ = 0 := by
  simp [empiricalBurnInOccupationMeasure_def]

/-- Empirical occupation measure of a trajectory `X_traj : ℕ → X` over horizon `T`:
$\hat{\mu}_T := \frac{1}{T} \sum_{t=0}^{T-1} \delta_{X_t}$. -/
noncomputable def empiricalOccupationMeasure (X_traj : ℕ → X) (T : ℕ) : Measure X :=
  empiricalBurnInOccupationMeasure X_traj T 0

/-- Definitional unfolding of `empiricalOccupationMeasure`. -/
theorem empiricalOccupationMeasure_def (X_traj : ℕ → X) (T : ℕ) :
    empiricalOccupationMeasure X_traj T = empiricalBurnInOccupationMeasure X_traj T 0 :=
  rfl

@[simp, grind =]
theorem empiricalOccupationMeasure_zero (X_traj : ℕ → X) :
    empiricalOccupationMeasure X_traj 0 = 0 :=
  empiricalBurnInOccupationMeasure_zero_left X_traj 0

/-- Total mass of `empiricalBurnInOccupationMeasure X_traj T t₀` equals $1$ whenever $1 \le T$. -/
theorem empiricalBurnInOccupationMeasure_univ (X_traj : ℕ → X) {T : ℕ} (hT : 1 ≤ T) (t₀ : ℕ) :
    empiricalBurnInOccupationMeasure X_traj T t₀ Set.univ = 1 := by
  have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT)
  have hTtop : (T : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top T
  have hsum_univ : ∀ n : ℕ,
      (∑ t ∈ Finset.range n, Measure.dirac (X_traj (t₀ + t))) Set.univ = n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_apply, ih, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, Nat.cast_add, Nat.cast_one]
  rw [empiricalBurnInOccupationMeasure_def, smul_apply, hsum_univ T, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hT0 hTtop

/-- For $1 \le T$, `empiricalBurnInOccupationMeasure X_traj T t₀` is a probability measure. -/
theorem isProbabilityMeasure_empiricalBurnInOccupationMeasure (X_traj : ℕ → X) {T : ℕ}
    (hT : 1 ≤ T) (t₀ : ℕ) :
    IsProbabilityMeasure (empiricalBurnInOccupationMeasure X_traj T t₀) :=
  ⟨empiricalBurnInOccupationMeasure_univ X_traj hT t₀⟩

/-- Typeclass instance equipping `empiricalBurnInOccupationMeasure X_traj T t₀` with
`IsProbabilityMeasure` whenever `[NeZero T]`. -/
instance instIsProbabilityMeasureEmpiricalBurnInOccupationMeasure (X_traj : ℕ → X) (T t₀ : ℕ)
    [NeZero T] : IsProbabilityMeasure (empiricalBurnInOccupationMeasure X_traj T t₀) :=
  isProbabilityMeasure_empiricalBurnInOccupationMeasure X_traj
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne T)) t₀

/-- For $1 \le T$, `empiricalOccupationMeasure X_traj T` is a probability measure. -/
theorem isProbabilityMeasure_empiricalOccupationMeasure (X_traj : ℕ → X) {T : ℕ} (hT : 1 ≤ T) :
    IsProbabilityMeasure (empiricalOccupationMeasure X_traj T) :=
  isProbabilityMeasure_empiricalBurnInOccupationMeasure X_traj hT 0

/-- Typeclass instance equipping `empiricalOccupationMeasure X_traj T` with `IsProbabilityMeasure`
whenever `[NeZero T]`. -/
instance instIsProbabilityMeasureEmpiricalOccupationMeasure (X_traj : ℕ → X) (T : ℕ) [NeZero T] :
    IsProbabilityMeasure (empiricalOccupationMeasure X_traj T) :=
  isProbabilityMeasure_empiricalOccupationMeasure X_traj
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne T))

section Bochner

variable {E : Type*} [NormedAddCommGroup E]

private lemma integrable_dirac_of_stronglyMeasurable {f : X → E} (hf : StronglyMeasurable f)
    (x : X) : Integrable f (Measure.dirac x) := by
  refine Integrable.of_bound hf.aestronglyMeasurable ‖f x‖ ?_
  let S : Set X := {y | ‖f y‖ ≤ ‖f x‖}
  have hS : MeasurableSet S := measurableSet_le hf.norm.measurable measurable_const
  rw [ae_iff]
  change Measure.dirac x Sᶜ = 0
  rw [Measure.dirac_apply' x hS.compl]
  simp [S]

/-- Every strongly measurable map `f : X → E` is Bochner integrable against
`empiricalBurnInOccupationMeasure X_traj T t₀`. -/
theorem integrable_empiricalBurnInOccupationMeasure_of_stronglyMeasurable {f : X → E}
    (hf : StronglyMeasurable f) (X_traj : ℕ → X) (T t₀ : ℕ) :
    Integrable f (empiricalBurnInOccupationMeasure X_traj T t₀) := by
  rcases eq_or_ne T 0 with rfl | hT0
  · rw [empiricalBurnInOccupationMeasure_zero_left]
    exact integrable_zero_measure
  · rw [empiricalBurnInOccupationMeasure_def]
    refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hT0))
    exact integrable_finsetSum_measure.mpr fun t _ ↦ integrable_dirac_of_stronglyMeasurable hf _

/-- Every strongly measurable map `f : X → E` is Bochner integrable against
`empiricalOccupationMeasure X_traj T`. -/
theorem integrable_empiricalOccupationMeasure_of_stronglyMeasurable {f : X → E}
    (hf : StronglyMeasurable f) (X_traj : ℕ → X) (T : ℕ) :
    Integrable f (empiricalOccupationMeasure X_traj T) :=
  integrable_empiricalBurnInOccupationMeasure_of_stronglyMeasurable hf X_traj T 0

/-- Bochner integral of a strongly measurable map against
`empiricalBurnInOccupationMeasure X_traj T t₀` equals the normalized partial sum. -/
theorem integral_empiricalBurnInOccupationMeasure_of_stronglyMeasurable [NormedSpace ℝ E]
    [CompleteSpace E] {f : X → E} (hf : StronglyMeasurable f) (X_traj : ℕ → X) (T t₀ : ℕ) :
    ∫ x, f x ∂(empiricalBurnInOccupationMeasure X_traj T t₀) =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, f (X_traj (t₀ + t)) := by
  rw [empiricalBurnInOccupationMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun t _ ↦ integrable_dirac_of_stronglyMeasurable hf _),
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ integral_dirac' f (X_traj (t₀ + t)) hf

/-- Bochner integral of a strongly measurable map against `empiricalOccupationMeasure X_traj T`. -/
theorem integral_empiricalOccupationMeasure_of_stronglyMeasurable [NormedSpace ℝ E]
    [CompleteSpace E] {f : X → E} (hf : StronglyMeasurable f) (X_traj : ℕ → X) (T : ℕ) :
    ∫ x, f x ∂(empiricalOccupationMeasure X_traj T) =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, f (X_traj t) := by
  simpa only [empiricalOccupationMeasure_def, Nat.zero_add] using
    integral_empiricalBurnInOccupationMeasure_of_stronglyMeasurable hf X_traj T 0

@[simp, grind =]
theorem integral_empiricalBurnInOccupationMeasure [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSingletonClass X] (f : X → E) (X_traj : ℕ → X) (T t₀ : ℕ) :
    ∫ x, f x ∂(empiricalBurnInOccupationMeasure X_traj T t₀) =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, f (X_traj (t₀ + t)) := by
  rw [empiricalBurnInOccupationMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun t _ ↦ integrable_dirac (a := X_traj (t₀ + t)) (by simp)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp

@[simp, grind =]
theorem integral_empiricalOccupationMeasure [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSingletonClass X] (f : X → E) (X_traj : ℕ → X) (T : ℕ) :
    ∫ x, f x ∂(empiricalOccupationMeasure X_traj T) =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, f (X_traj t) := by
  simpa only [empiricalOccupationMeasure_def, Nat.zero_add] using
    integral_empiricalBurnInOccupationMeasure f X_traj T 0

end Bochner

section MeanEmbeddingAndMMD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Mean embedding of `empiricalBurnInOccupationMeasure` for a strongly measurable feature map. -/
theorem meanEmbedding_empiricalBurnInOccupationMeasure_of_stronglyMeasurable {ϕ : X → H}
    (hϕ : StronglyMeasurable ϕ) (X_traj : ℕ → X) (T t₀ : ℕ) :
    meanEmbedding ϕ (empiricalBurnInOccupationMeasure X_traj T t₀) =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, ϕ (X_traj (t₀ + t)) := by
  rw [meanEmbedding_def]
  exact integral_empiricalBurnInOccupationMeasure_of_stronglyMeasurable hϕ X_traj T t₀

/-- Mean embedding of `empiricalOccupationMeasure` for a strongly measurable feature map. -/
theorem meanEmbedding_empiricalOccupationMeasure_of_stronglyMeasurable {ϕ : X → H}
    (hϕ : StronglyMeasurable ϕ) (X_traj : ℕ → X) (T : ℕ) :
    meanEmbedding ϕ (empiricalOccupationMeasure X_traj T) =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, ϕ (X_traj t) := by
  rw [meanEmbedding_def]
  exact integral_empiricalOccupationMeasure_of_stronglyMeasurable hϕ X_traj T

@[simp, grind =]
theorem meanEmbedding_empiricalBurnInOccupationMeasure [MeasurableSingletonClass X]
    (ϕ : X → H) (X_traj : ℕ → X) (T t₀ : ℕ) :
    meanEmbedding ϕ (empiricalBurnInOccupationMeasure X_traj T t₀) =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, ϕ (X_traj (t₀ + t)) := by
  rw [meanEmbedding_def, integral_empiricalBurnInOccupationMeasure]

@[simp, grind =]
theorem meanEmbedding_empiricalOccupationMeasure [MeasurableSingletonClass X]
    (ϕ : X → H) (X_traj : ℕ → X) (T : ℕ) :
    meanEmbedding ϕ (empiricalOccupationMeasure X_traj T) =
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, ϕ (X_traj t) := by
  rw [meanEmbedding_def, integral_empiricalOccupationMeasure]

/-- **Partial-sum MMD identity (with burn-in)**: for any strongly measurable feature map $\phi$
that is Bochner integrable against $\pi$,
$\mathrm{MMD}_\phi(\hat{\mu}_{T, t_0}, \pi) =
  \|\frac{1}{T} \sum_{t=0}^{T-1} \phi(X_{t_0 + t}) - m_\phi(\pi)\|_{\mathcal{H}}$. -/
theorem mmd_empiricalBurnInOccupationMeasure_eq {ϕ : X → H} (hϕ : StronglyMeasurable ϕ)
    {π : Measure X} (hπ : Integrable ϕ π) (X_traj : ℕ → X) (T t₀ : ℕ) :
    mmd ϕ (empiricalBurnInOccupationMeasure X_traj T t₀) π =
      ‖(T : ℝ)⁻¹ • (∑ t ∈ Finset.range T, ϕ (X_traj (t₀ + t))) - meanEmbedding ϕ π‖ := by
  rw [mmd_eq_norm_meanEmbedding_sub
      (integrable_empiricalBurnInOccupationMeasure_of_stronglyMeasurable hϕ X_traj T t₀) hπ,
    meanEmbedding_empiricalBurnInOccupationMeasure_of_stronglyMeasurable hϕ X_traj T t₀]

/-- **Partial-sum MMD identity**: for any strongly measurable feature map $\phi$ that is Bochner
integrable against $\pi$,
$\mathrm{MMD}_\phi(\hat{\mu}_T, \pi) =
  \|\frac{1}{T} \sum_{t=0}^{T-1} \phi(X_t) - m_\phi(\pi)\|_{\mathcal{H}}$. -/
theorem mmd_empiricalOccupationMeasure_eq {ϕ : X → H} (hϕ : StronglyMeasurable ϕ)
    {π : Measure X} (hπ : Integrable ϕ π) (X_traj : ℕ → X) (T : ℕ) :
    mmd ϕ (empiricalOccupationMeasure X_traj T) π =
      ‖(T : ℝ)⁻¹ • (∑ t ∈ Finset.range T, ϕ (X_traj t)) - meanEmbedding ϕ π‖ := by
  simpa only [empiricalOccupationMeasure_def, Nat.zero_add] using
    mmd_empiricalBurnInOccupationMeasure_eq hϕ hπ X_traj T 0

end MeanEmbeddingAndMMD

/-- Effective sample size $T_{\mathrm{eff}} := (1 - \rho)\,T$ associated with spectral contraction
parameter $\rho$ and trajectory horizon $T$. -/
def effectiveSampleSize (ρ : ℝ) (T : ℕ) : ℝ :=
  (1 - ρ) * (T : ℝ)

/-- Definitional unfolding of `effectiveSampleSize`. -/
theorem effectiveSampleSize_def (ρ : ℝ) (T : ℕ) :
    effectiveSampleSize ρ T = (1 - ρ) * (T : ℝ) :=
  rfl

/-- Under a positive absolute $L^2(\pi)$ spectral gap (`markovSpectralRadius P hπ < 1`), the
effective sample size equals $T / \tau_{\mathrm{rel}}$. -/
theorem effectiveSampleSize_eq_div_markovRelaxationTime {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsFiniteMeasure π] (hπ : P.Invariant π)
    (hgap : markovSpectralRadius P hπ < 1) (T : ℕ) :
    effectiveSampleSize (markovSpectralRadius P hπ) T =
      (T : ℝ) / markovRelaxationTime P hπ := by
  refine (eq_div_iff (markovRelaxationTime_pos hgap).ne').mpr ?_
  rw [effectiveSampleSize_def, markovRelaxationTime_def, mul_comm (1 - _), mul_assoc,
    mul_inv_cancel₀ (sub_pos.mpr hgap).ne', mul_one]

end EmpiricalOccupationMeasure

/-! ### 2. Banach Neumann-series Poisson equation -/

section BanachPoissonEquation

variable {B₀ : Type*} [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [CompleteSpace B₀]

/-- Under power-norm decay $\|(P^k) f\| \le C \rho^k \|f\|$ with $\rho \in [0, 1)$, the Neumann
series $\sum_{k=0}^\infty P^k g$ converges in $B_0$ for every $g \in B_0$. -/
theorem summable_pow_apply_of_norm_pow_le {P : B₀ →L[ℝ] B₀} {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hpow : ∀ (k : ℕ) (f : B₀), ‖(P ^ k) f‖ ≤ C * ρ ^ k * ‖f‖) (g : B₀) :
    Summable (fun k : ℕ ↦ (P ^ k) g) := by
  have hgeom : Summable (fun k : ℕ ↦ C * ρ ^ k * ‖g‖) := by
    have h := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (C * ‖g‖)
    exact h.congr fun k ↦ by ring
  exact Summable.of_norm_bounded hgeom fun k ↦ hpow k g

/-- **Neumann-series continuous linear equivalence for the Banach Poisson operator**: under
$\|(P^k) f\| \le C \rho^k \|f\|$ ($\rho \in [0, 1)$), the Poisson operator
$I - P : B_0 \to B_0$ is a continuous linear equivalence with inverse
$g \mapsto \sum_{k=0}^\infty P^k g$. -/
noncomputable def poissonEquiv (P : B₀ →L[ℝ] B₀) {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hpow : ∀ (k : ℕ) (f : B₀), ‖(P ^ k) f‖ ≤ C * ρ ^ k * ‖f‖) : B₀ ≃L[ℝ] B₀ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ B₀ - P)
    (LinearMap.mkContinuous
      { toFun := fun g ↦ ∑' k : ℕ, (P ^ k) g
        map_add' := fun f g ↦ by
          simp_rw [map_add]
          exact (summable_pow_apply_of_norm_pow_le hρ0 hρ1 hpow f).tsum_add
            (summable_pow_apply_of_norm_pow_le hρ0 hρ1 hpow g)
        map_smul' := fun c g ↦ by
          dsimp only [RingHom.id_apply]
          simp_rw [map_smul]
          exact (summable_pow_apply_of_norm_pow_le hρ0 hρ1 hpow g).tsum_const_smul c }
      (C / (1 - ρ))
      (fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hhas_geom : HasSum (fun k : ℕ ↦ C * ρ ^ k * ‖g‖) (C / (1 - ρ) * ‖g‖) := by
          rw [show C / (1 - ρ) * ‖g‖ = (C * ‖g‖) * (1 - ρ)⁻¹ by rw [div_eq_mul_inv]; ring]
          exact ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (C * ‖g‖)).congr_fun
            fun k ↦ by ring
        exact tsum_of_norm_bounded hhas_geom fun k ↦ hpow k g))
    (fun u ↦ by
      change ∑' k : ℕ, (P ^ k) (u - P u) = u
      have hterm : ∀ k : ℕ, (P ^ k) (u - P u) = (P ^ k) u - (P ^ (k + 1)) u := fun k ↦ by
        rw [map_sub, pow_succ]
        rfl
      have hnorm_sum : Summable (fun k : ℕ ↦ ‖(P ^ k) (u - P u)‖) := by
        have hgeom : Summable (fun k : ℕ ↦ C * ρ ^ k * ‖u - P u‖) :=
          ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (C * ‖u - P u‖)).congr fun k ↦ by ring
        exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hpow k (u - P u)) hgeom
      have hhas : HasSum (fun k : ℕ ↦ (P ^ k) (u - P u)) u := by
        rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum]
        have hpart : ∀ N : ℕ,
            (∑ k ∈ Finset.range N, (P ^ k) (u - P u)) = u - (P ^ N) u := fun N ↦ by
          simp_rw [hterm]
          simpa [ContinuousLinearMap.one_def] using
            Finset.sum_range_sub' (fun k : ℕ ↦ (P ^ k) u) N
        simp_rw [hpart]
        have hPN : Tendsto (fun N : ℕ ↦ (P ^ N) u) atTop (𝓝 0) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          simp only [sub_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ hpow N u) ?_
          have hlim : Tendsto (fun N : ℕ ↦ (C * ‖u‖) * ρ ^ N) atTop (𝓝 ((C * ‖u‖) * 0)) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (C * ‖u‖)
          simpa only [mul_zero, mul_right_comm C _ ‖u‖] using hlim
        simpa only [sub_zero] using tendsto_const_nhds.sub hPN
      exact hhas.tsum_eq)
    (fun g ↦ by
      change (∑' k : ℕ, (P ^ k) g) - P (∑' k : ℕ, (P ^ k) g) = g
      have hsum := summable_pow_apply_of_norm_pow_le hρ0 hρ1 hpow g
      have hP : P (∑' k : ℕ, (P ^ k) g) = ∑' k : ℕ, (P ^ (k + 1)) g := by
        rw [P.map_tsum hsum]
        refine tsum_congr fun k ↦ ?_
        rw [pow_succ']
        rfl
      rw [hP, hsum.tsum_eq_zero_add]
      simp [ContinuousLinearMap.one_def])

@[simp, grind =]
theorem poissonEquiv_apply (P : B₀ →L[ℝ] B₀) {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hpow : ∀ (k : ℕ) (f : B₀), ‖(P ^ k) f‖ ≤ C * ρ ^ k * ‖f‖) (u : B₀) :
    poissonEquiv P hρ0 hρ1 hpow u = u - P u :=
  rfl

@[simp, grind =]
theorem poissonEquiv_symm_apply (P : B₀ →L[ℝ] B₀) {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hpow : ∀ (k : ℕ) (f : B₀), ‖(P ^ k) f‖ ≤ C * ρ ^ k * ‖f‖) (g : B₀) :
    (poissonEquiv P hρ0 hρ1 hpow).symm g = ∑' k : ℕ, (P ^ k) g :=
  rfl

/-- Norm bound $\|(I - P)^{-1} g\| \le \frac{C}{1 - \rho} \|g\|$ for the inverse Poisson
operator. -/
theorem norm_poissonEquiv_symm_apply_le (P : B₀ →L[ℝ] B₀) {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hpow : ∀ (k : ℕ) (f : B₀), ‖(P ^ k) f‖ ≤ C * ρ ^ k * ‖f‖) (g : B₀) :
    ‖(poissonEquiv P hρ0 hρ1 hpow).symm g‖ ≤ C / (1 - ρ) * ‖g‖ := by
  rw [poissonEquiv_symm_apply]
  have hhas_geom : HasSum (fun k : ℕ ↦ C * ρ ^ k * ‖g‖) (C / (1 - ρ) * ‖g‖) := by
    rw [show C / (1 - ρ) * ‖g‖ = (C * ‖g‖) * (1 - ρ)⁻¹ by rw [div_eq_mul_inv]; ring]
    exact ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (C * ‖g‖)).congr_fun fun k ↦ by ring
  exact tsum_of_norm_bounded hhas_geom fun k ↦ hpow k g

/-- **Existence, uniqueness, Neumann-series representation, and norm estimate for the Banach
Poisson equation**: under $\|(P^k) f\| \le C \rho^k \|f\|$ ($\rho \in [0, 1)$), for
every $g \in B_0$ the Poisson equation $u - P u = g$ admits a unique solution $u \in B_0$, given by
$u = \sum_{k=0}^\infty P^k g$ with $\|u\| \le \frac{C}{1 - \rho} \|g\|$. -/
theorem existsUnique_poisson_eq (P : B₀ →L[ℝ] B₀) {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hpow : ∀ (k : ℕ) (f : B₀), ‖(P ^ k) f‖ ≤ C * ρ ^ k * ‖f‖) (g : B₀) :
    (∃! u : B₀, u - P u = g) ∧
      (∑' k : ℕ, (P ^ k) g) - P (∑' k : ℕ, (P ^ k) g) = g ∧
      ‖∑' k : ℕ, (P ^ k) g‖ ≤ C / (1 - ρ) * ‖g‖ := by
  let e := poissonEquiv P hρ0 hρ1 hpow
  have happ : e.symm g - P (e.symm g) = g := by
    change e (e.symm g) = g
    exact e.apply_symm_apply g
  refine ⟨⟨e.symm g, happ, fun v hv ↦ ?_⟩, ?_, ?_⟩
  · exact e.injective (hv.trans happ.symm)
  · exact happ
  · exact norm_poissonEquiv_symm_apply_le P hρ0 hρ1 hpow g

end BanachPoissonEquation

/-! ### 3. Pointwise and Bochner $L_0^2(\pi; H)$ Poisson solution and martingale decomposition -/

section PoissonDefs

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise Neumann-series solution to the centered feature Poisson equation
$u(x) - (P u)(x) = \phi(x) - m_\phi(\pi)$:
$u(x) := \sum_{n=0}^\infty \bigl((P^n \phi)(x) - m_\phi(\pi)\bigr)$. -/
noncomputable def poissonSolution (P : Kernel X X) (π : Measure X) (ϕ : X → H) (x : X) : H :=
  ∑' n : ℕ, ((markovBochnerFun P)^[n] ϕ x - meanEmbedding ϕ π)

/-- Definitional unfolding of `poissonSolution`. -/
theorem poissonSolution_def (P : Kernel X X) (π : Measure X) (ϕ : X → H) :
    poissonSolution P π ϕ =
      fun x ↦ ∑' n : ℕ, ((markovBochnerFun P)^[n] ϕ x - meanEmbedding ϕ π) :=
  rfl

@[simp, grind =]
theorem poissonSolution_apply (P : Kernel X X) (π : Measure X) (ϕ : X → H) (x : X) :
    poissonSolution P π ϕ x = ∑' n : ℕ, ((markovBochnerFun P)^[n] ϕ x - meanEmbedding ϕ π) :=
  rfl

/-- One-step conditional variance observable associated with the Poisson solution $u$:
$V_u(x) := \int_X \|u(y) - (P u)(x)\|_{\mathcal{H}}^2\,P(x, \mathrm{d}y)$. -/
noncomputable def poissonCondVar (P : Kernel X X) (π : Measure X) (ϕ : X → H) (x : X) : ℝ :=
  ∫ y, ‖poissonSolution P π ϕ y - markovBochnerFun P (poissonSolution P π ϕ) x‖ ^ 2 ∂(P x)

/-- Definitional unfolding of `poissonCondVar`. -/
theorem poissonCondVar_def (P : Kernel X X) (π : Measure X) (ϕ : X → H) :
    poissonCondVar P π ϕ = fun x ↦
      ∫ y, ‖poissonSolution P π ϕ y - markovBochnerFun P (poissonSolution P π ϕ) x‖ ^ 2 ∂(P x) :=
  rfl

@[simp, grind =]
theorem poissonCondVar_apply (P : Kernel X X) (π : Measure X) (ϕ : X → H) (x : X) :
    poissonCondVar P π ϕ x =
      ∫ y, ‖poissonSolution P π ϕ y - markovBochnerFun P (poissonSolution P π ϕ) x‖ ^ 2 ∂(P x) :=
  rfl

/-- Nonnegativity of `poissonCondVar P π ϕ x`. -/
theorem poissonCondVar_nonneg (P : Kernel X X) (π : Measure X) (ϕ : X → H) (x : X) :
    0 ≤ poissonCondVar P π ϕ x :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Canonical path-space Poisson martingale difference at step $k$:
$d_k(\eta) := u(\eta_{k + 1}) - (P u)(\eta_k)$. -/
noncomputable def poissonMartingaleDiff (P : Kernel X X) (π : Measure X) (ϕ : X → H)
    (k : ℕ) (η : ℕ → X) : H :=
  poissonSolution P π ϕ (η (k + 1)) - markovBochnerFun P (poissonSolution P π ϕ) (η k)

/-- Definitional unfolding of `poissonMartingaleDiff`. -/
theorem poissonMartingaleDiff_def (P : Kernel X X) (π : Measure X) (ϕ : X → H) (k : ℕ) :
    poissonMartingaleDiff P π ϕ k = fun η ↦
      poissonSolution P π ϕ (η (k + 1)) - markovBochnerFun P (poissonSolution P π ϕ) (η k) :=
  rfl

@[simp, grind =]
theorem poissonMartingaleDiff_apply (P : Kernel X X) (π : Measure X) (ϕ : X → H)
    (k : ℕ) (η : ℕ → X) :
    poissonMartingaleDiff P π ϕ k η =
      poissonSolution P π ϕ (η (k + 1)) - markovBochnerFun P (poissonSolution P π ϕ) (η k) :=
  rfl

private lemma stronglyMeasurable_iterate_markovBochnerFun (P : Kernel X X) [IsMarkovKernel P]
    {f : X → H} (hf : StronglyMeasurable f) (n : ℕ) :
    StronglyMeasurable ((markovBochnerFun P)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.markovBochnerFun

end PoissonDefs

section BochnerPoissonAndMartingale

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- Under `IsUniformMMDRelaxed P π ϕ C θ` and strong measurability of $\phi$, each iterate
deviation $(P^n \phi)(x) - m_\phi(\pi)$ equals $m_\phi(P^n(x, \cdot)) - m_\phi(\pi)$ and has norm
at most $C \theta^n$. -/
theorem IsUniformMMDRelaxed.norm_iterate_markovBochnerFun_sub_le {P : Kernel X X}
    [IsMarkovKernel P] {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (n : ℕ) (x : X) :
    ‖(markovBochnerFun P)^[n] ϕ x - meanEmbedding ϕ π‖ ≤ C * θ ^ n := by
  have hbdd : ∃ M, ∀ y, ‖ϕ y‖ ≤ M := ⟨C + ‖meanEmbedding ϕ π‖, hrel.norm_le⟩
  rw [← markovBochnerFun_pow P hϕ hbdd n, markovBochnerFun_apply, ← meanEmbedding_def]
  have hr := isUniformMMDRelaxed_iff.mp hrel
  rw [← mmd_eq_norm_meanEmbedding_sub (hr.2.2.2.1 n x) hr.2.2.2.2.1]
  exact hr.2.2.2.2.2 n x

/-- Pointwise summability of the Neumann series defining `poissonSolution P π ϕ x`. -/
theorem IsUniformMMDRelaxed.summable_poissonSolution {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (x : X) :
    Summable (fun n : ℕ ↦ (markovBochnerFun P)^[n] ϕ x - meanEmbedding ϕ π) := by
  have hr := isUniformMMDRelaxed_iff.mp hrel
  have hgeom : Summable (fun n : ℕ ↦ C * θ ^ n) :=
    (summable_geometric_of_lt_one hr.2.1 hr.2.2.1).mul_left C
  exact Summable.of_norm_bounded hgeom fun n ↦ hrel.norm_iterate_markovBochnerFun_sub_le hϕ n x

/-- Strong measurability of `poissonSolution P π ϕ` under `IsUniformMMDRelaxed`. -/
theorem IsUniformMMDRelaxed.stronglyMeasurable_poissonSolution {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) :
    StronglyMeasurable (poissonSolution P π ϕ) := by
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun N x ↦ ∑ n ∈ Finset.range N, ((markovBochnerFun P)^[n] ϕ x - meanEmbedding ϕ π))
    (fun N ↦ ?_) ?_
  · have hfn : (fun x ↦ ∑ n ∈ Finset.range N, ((markovBochnerFun P)^[n] ϕ x - meanEmbedding ϕ π)) =
        ∑ n ∈ Finset.range N, fun x ↦ ((markovBochnerFun P)^[n] ϕ x - meanEmbedding ϕ π) := by
      ext x; simp
    rw [hfn]
    exact Finset.stronglyMeasurable_sum _ fun n _ ↦
      (stronglyMeasurable_iterate_markovBochnerFun P hϕ n).sub stronglyMeasurable_const
  · rw [tendsto_pi_nhds]
    intro x
    rw [poissonSolution_apply]
    exact (hrel.summable_poissonSolution hϕ x).hasSum.tendsto_sum_nat

/-- **Uniform $L^\infty$ bound on the Poisson solution**: under `IsUniformMMDRelaxed P π ϕ C θ`
and strong measurability of $\phi$, every state $x \in X$ satisfies
$\|u(x)\|_{\mathcal{H}} \le \tau_\theta = \frac{C}{1 - \theta}$. -/
theorem IsUniformMMDRelaxed.norm_poissonSolution_le {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (x : X) :
    ‖poissonSolution P π ϕ x‖ ≤ mmdRelaxationScale C θ := by
  have hr := isUniformMMDRelaxed_iff.mp hrel
  have hhas_geom : HasSum (fun n : ℕ ↦ C * θ ^ n) (mmdRelaxationScale C θ) := by
    rw [← tsum_mul_pow_eq_mmdRelaxationScale C hr.2.1 hr.2.2.1]
    exact ((summable_geometric_of_lt_one hr.2.1 hr.2.2.1).mul_left C).hasSum
  rw [poissonSolution_apply]
  exact tsum_of_norm_bounded hhas_geom fun n ↦ hrel.norm_iterate_markovBochnerFun_sub_le hϕ n x

private lemma integral_poissonSolution_eq_tsum {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (ρ : Measure X) [IsProbabilityMeasure ρ] :
    ∫ y, poissonSolution P π ϕ y ∂ρ =
      ∑' n : ℕ, ∫ y, ((markovBochnerFun P)^[n] ϕ y - meanEmbedding ϕ π) ∂ρ := by
  have hr := isUniformMMDRelaxed_iff.mp hrel
  let F : ℕ → X → H := fun n y ↦ (markovBochnerFun P)^[n] ϕ y - meanEmbedding ϕ π
  have hF_meas : ∀ n, StronglyMeasurable (F n) := fun n ↦
    (stronglyMeasurable_iterate_markovBochnerFun P hϕ n).sub stronglyMeasurable_const
  have hF_int : ∀ n, Integrable (F n) ρ := fun n ↦
    Integrable.of_bound (hF_meas n).aestronglyMeasurable (C * θ ^ n)
      (ae_of_all ρ fun y ↦ hrel.norm_iterate_markovBochnerFun_sub_le hϕ n y)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ y, ‖F n y‖ ∂ρ) := by
    have hgeom : Summable (fun n : ℕ ↦ C * θ ^ n) :=
      (summable_geometric_of_lt_one hr.2.1 hr.2.2.1).mul_left C
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      hgeom
    calc ∫ y, ‖F n y‖ ∂ρ
        ≤ ∫ _, C * θ ^ n ∂ρ :=
          integral_mono (hF_int n).norm (integrable_const _)
            (fun y ↦ hrel.norm_iterate_markovBochnerFun_sub_le hϕ n y)
      _ = C * θ ^ n := by simp [probReal_univ]
  exact (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm

/-- **Pointwise Poisson equation**: under `IsUniformMMDRelaxed P π ϕ C θ` and strong measurability
of $\phi$, $u(x) - (P u)(x) = \phi(x) - m_\phi(\pi)$ holds at every state $x \in X$ (without
requiring $\pi$-invariance of $P$). -/
theorem IsUniformMMDRelaxed.poissonSolution_sub_markovBochnerFun {P : Kernel X X}
    [IsMarkovKernel P] {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (x : X) :
    poissonSolution P π ϕ x - markovBochnerFun P (poissonSolution P π ϕ) x =
      ϕ x - meanEmbedding ϕ π := by
  have hsum := hrel.summable_poissonSolution hϕ x
  have hPu : markovBochnerFun P (poissonSolution P π ϕ) x =
      ∑' n : ℕ, ((markovBochnerFun P)^[n + 1] ϕ x - meanEmbedding ϕ π) := by
    rw [markovBochnerFun_apply, integral_poissonSolution_eq_tsum hrel hϕ (P x)]
    refine tsum_congr fun n ↦ ?_
    have h_iter_int : Integrable ((markovBochnerFun P)^[n] ϕ) (P x) := by
      have hsm := stronglyMeasurable_iterate_markovBochnerFun P hϕ n
      refine Integrable.of_bound hsm.aestronglyMeasurable
        (C * θ ^ n + ‖meanEmbedding ϕ π‖) (ae_of_all _ fun y ↦ ?_)
      calc ‖(markovBochnerFun P)^[n] ϕ y‖
          ≤ ‖(markovBochnerFun P)^[n] ϕ y - meanEmbedding ϕ π‖ + ‖meanEmbedding ϕ π‖ :=
            norm_le_norm_sub_add _ _
        _ ≤ C * θ ^ n + ‖meanEmbedding ϕ π‖ :=
            add_le_add (hrel.norm_iterate_markovBochnerFun_sub_le hϕ n y) le_rfl
    rw [integral_sub h_iter_int (integrable_const _), integral_const, probReal_univ, one_smul,
      Function.iterate_succ_apply', markovBochnerFun_apply]
  rw [poissonSolution_apply, hsum.tsum_eq_zero_add, Function.iterate_zero_apply, hPu,
    add_sub_cancel_right]

/-- Under `P.Invariant π`, `poissonSolution P π ϕ` has zero Bochner integral under $\pi$. -/
theorem IsUniformMMDRelaxed.integral_poissonSolution_eq_zero {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {ϕ : X → H} {C θ : ℝ} (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) :
    ∫ x, poissonSolution P π ϕ x ∂π = 0 := by
  rw [integral_poissonSolution_eq_tsum hrel hϕ π]
  have hterm : ∀ n : ℕ, ∫ x, ((markovBochnerFun P)^[n] ϕ x - meanEmbedding ϕ π) ∂π = 0 := fun n ↦ by
    have hbdd : ∃ M, ∀ y, ‖ϕ y‖ ≤ M := ⟨C + ‖meanEmbedding ϕ π‖, hrel.norm_le⟩
    simp_rw [← markovBochnerFun_pow P hϕ hbdd n]
    have hiter_sm := (hϕ.markovBochnerFun (P := P ^ n))
    have hiter_int : Integrable (markovBochnerFun (P ^ n) ϕ) π := by
      refine Integrable.of_bound hiter_sm.aestronglyMeasurable (C + ‖meanEmbedding ϕ π‖)
        (ae_of_all _ fun x ↦ norm_markovBochnerFun_le_of_bound (P ^ n) ?_ hrel.norm_le x)
      exact add_nonneg (isUniformMMDRelaxed_iff.mp hrel).1 (norm_nonneg _)
    have hϕ_comp : Integrable ϕ (((P ^ n) ∘ₖ Kernel.const Unit π) ()) := by
      rw [← Measure.comp_eq_comp_const_apply, hπ.pow_comp n]
      exact (isUniformMMDRelaxed_iff.mp hrel).2.2.2.2.1
    have hint_eq : ∫ x, markovBochnerFun (P ^ n) ϕ x ∂π = meanEmbedding ϕ π := by
      calc ∫ x, markovBochnerFun (P ^ n) ϕ x ∂π
          = ∫ x, ∫ y, ϕ y ∂((P ^ n) x) ∂π := rfl
        _ = ∫ y, ϕ y ∂(((P ^ n) ∘ₖ Kernel.const Unit π) ()) := (Kernel.integral_comp hϕ_comp).symm
        _ = meanEmbedding ϕ π := by
            rw [← Measure.comp_eq_comp_const_apply, hπ.pow_comp n, meanEmbedding_def]
    rw [integral_sub hiter_int (integrable_const _), hint_eq, integral_const, probReal_univ,
      one_smul, sub_self]
  simp [hterm]

/-- Square-integrability `MemLp (poissonSolution P π ϕ) p μ` against any finite measure $\mu$. -/
theorem IsUniformMMDRelaxed.memLp_poissonSolution {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasure μ] :
    MemLp (poissonSolution P π ϕ) p μ :=
  MemLp.of_bound (hrel.stronglyMeasurable_poissonSolution hϕ).aestronglyMeasurable
    (mmdRelaxationScale C θ) (ae_of_all μ fun x ↦ hrel.norm_poissonSolution_le hϕ x)

/-- **Agreement of the pointwise Poisson solution with the Banach $L_0^2(\pi; \mathcal{H})$
Poisson inverse and $L^2(\pi)$ norm bound**: under `hπ : P.Invariant π` and
`hgap : markovSpectralRadius P hπ < 1`, `poissonSolution P π ϕ` represents the unique solution in
`centeredBochnerL2 H π` and satisfies
$\int \|u(x)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x) \le
  \tau_{\mathrm{rel}}^2 \int \|\phi(x) - m_\phi(\pi)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x)$. -/
theorem IsUniformMMDRelaxed.integral_norm_poissonSolution_sq_le {P : Kernel X X}
    [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (hgap : markovSpectralRadius P hπ < 1) {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) :
    let uLp : centeredBochnerL2 H π :=
      ⟨(hrel.memLp_poissonSolution hϕ 2 π).toLp (poissonSolution P π ϕ), by
        rw [mem_centeredBochnerL2_iff]
        exact (integral_congr_ae (MemLp.coeFn_toLp _)).trans
          (hrel.integral_poissonSolution_eq_zero hπ hϕ)⟩
    let gFun : X → H := fun x ↦ ϕ x - meanEmbedding ϕ π
    have hg_mem : MemLp gFun 2 π :=
      MemLp.of_bound (hϕ.sub stronglyMeasurable_const).aestronglyMeasurable C
        (ae_of_all π fun x ↦ hrel.norm_sub_meanEmbedding_le x)
    let gLp : centeredBochnerL2 H π :=
      ⟨hg_mem.toLp gFun, by
        rw [mem_centeredBochnerL2_iff]
        refine (integral_congr_ae (MemLp.coeFn_toLp hg_mem)).trans ?_
        rw [integral_sub (hrel.integrable hϕ π) (integrable_const _), integral_const,
          probReal_univ, one_smul, meanEmbedding_def, sub_self]⟩
    uLp - centeredMarkovBochnerL2Op P hπ H uLp = gLp ∧
      ∫ x, ‖poissonSolution P π ϕ x‖ ^ 2 ∂π ≤
        markovRelaxationTime P hπ ^ 2 * ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π := by
  intro uLp gFun hg_mem gLp
  have hu_eq : uLp - centeredMarkovBochnerL2Op P hπ H uLp = gLp := by
    apply Subtype.ext
    rw [Submodule.coe_sub, coe_centeredMarkovBochnerL2Op_apply]
    ext1
    have hu_coe := MemLp.coeFn_toLp (hrel.memLp_poissonSolution hϕ 2 π)
    have hPu_coe : (markovBochnerL2Op P hπ H uLp.1 : X → H) =ᵐ[π]
        markovBochnerFun P (poissonSolution P π ϕ) := by
      refine (coeFn_markovBochnerL2Op P hπ H uLp.1).trans ?_
      have hcomp : (uLp.1 : X → H) =ᵐ[P ∘ₘ π] poissonSolution P π ϕ := by
        rw [hπ.def]; exact hu_coe
      filter_upwards [Measure.ae_ae_of_ae_comp hcomp] with x hx
      exact integral_congr_ae hx
    filter_upwards [Lp.coeFn_sub uLp.1 (markovBochnerL2Op P hπ H uLp.1), hu_coe, hPu_coe,
      MemLp.coeFn_toLp hg_mem] with x hsub hux hPux hgx
    rw [hsub, Pi.sub_apply, hux, hPux, hgx]
    exact hrel.poissonSolution_sub_markovBochnerFun hϕ x
  refine ⟨hu_eq, ?_⟩
  set ρ := markovSpectralRadius P hπ
  have hρ0 : 0 ≤ ρ := markovSpectralRadius_nonneg P hπ
  let P₀ := centeredMarkovBochnerL2Op P hπ H
  have hpow : ∀ (k : ℕ) (f : centeredBochnerL2 H π), ‖(P₀ ^ k) f‖ ≤ 1 * ρ ^ k * ‖f‖ := by
    intro k
    induction k with
    | zero => intro f; simp [ContinuousLinearMap.one_def]
    | succ m ih =>
      intro f
      rw [one_mul, pow_succ]
      change ‖(P₀ ^ m) (P₀ f)‖ ≤ ρ ^ (m + 1) * ‖f‖
      calc ‖(P₀ ^ m) (P₀ f)‖ ≤ 1 * ρ ^ m * ‖P₀ f‖ := ih (P₀ f)
        _ ≤ 1 * ρ ^ m * (ρ * ‖f‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (P₀.le_opNorm f).trans
              (mul_le_mul_of_nonneg_right (norm_centeredMarkovBochnerL2Op_le P hπ H)
                (norm_nonneg f))
        _ = ρ ^ (m + 1) * ‖f‖ := by rw [pow_succ]; ring
  let e := poissonEquiv P₀ hρ0 hgap hpow
  have hu_symm : uLp = e.symm gLp := e.eq_symm_apply.mpr hu_eq
  have hu_norm : ‖uLp‖ ≤ markovRelaxationTime P hπ * ‖gLp‖ := by
    rw [hu_symm, markovRelaxationTime_def, ← one_div]
    exact norm_poissonEquiv_symm_apply_le P₀ hρ0 hgap hpow gLp
  have hnorm_sq_lp : ∀ (h : Lp H 2 π) {fn : X → H} (hfn : (h : X → H) =ᵐ[π] fn),
      ‖h‖ ^ 2 = ∫ x, ‖fn x‖ ^ 2 ∂π := fun h fn hfn ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfn] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  have hu_sq : ‖uLp‖ ^ 2 = ∫ x, ‖poissonSolution P π ϕ x‖ ^ 2 ∂π := by
    rw [← Submodule.norm_coe]
    exact hnorm_sq_lp uLp.1 (MemLp.coeFn_toLp (hrel.memLp_poissonSolution hϕ 2 π))
  have hg_sq : ‖gLp‖ ^ 2 = ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π := by
    rw [← Submodule.norm_coe]
    exact hnorm_sq_lp gLp.1 (MemLp.coeFn_toLp hg_mem)
  rw [← hu_sq, ← hg_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg uLp) hu_norm 2

/-- Centered $L^2(\pi; \mathcal{H})$ variance identity
$\int \|\phi(x) - m_\phi(\pi)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x) =
  \int \|\phi(x)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x) - \|m_\phi(\pi)\|_{\mathcal{H}}^2$. -/
theorem integral_norm_sub_meanEmbedding_sq {π : Measure X} [IsProbabilityMeasure π]
    {ϕ : X → H} (hϕ : MemLp ϕ 2 π) :
    ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π =
      (∫ x, ‖ϕ x‖ ^ 2 ∂π) - ‖meanEmbedding ϕ π‖ ^ 2 := by
  set m := meanEmbedding ϕ π
  have hϕ_int : Integrable ϕ π := hϕ.integrable one_le_two
  have hsq_int : Integrable (fun x ↦ ‖ϕ x‖ ^ 2) π := hϕ.integrable_norm_pow two_ne_zero
  have hinner_m : Integrable (fun x ↦ ⟪m, ϕ x⟫_ℝ) π := (innerSL ℝ m).integrable_comp hϕ_int
  have hinner_int : Integrable (fun x ↦ 2 * ⟪ϕ x, m⟫_ℝ) π :=
    (hinner_m.congr (ae_of_all π fun x ↦ real_inner_comm (ϕ x) m)).const_mul 2
  have hpt : (fun x ↦ ‖ϕ x - m‖ ^ 2) =
      fun x ↦ (‖ϕ x‖ ^ 2 - 2 * ⟪ϕ x, m⟫_ℝ) + ‖m‖ ^ 2 := by
    ext x; exact norm_sub_sq_real (ϕ x) m
  have hinner_eval : ∫ x, ⟪ϕ x, m⟫_ℝ ∂π = ‖m‖ ^ 2 := by
    have hcongr : (fun x ↦ ⟪ϕ x, m⟫_ℝ) = fun x ↦ ⟪m, ϕ x⟫_ℝ := by
      ext x; exact real_inner_comm m (ϕ x)
    rw [hcongr, integral_inner hϕ_int m, ← meanEmbedding_def, real_inner_self_eq_norm_sq]
  rw [hpt, integral_add (f := fun x ↦ ‖ϕ x‖ ^ 2 - 2 * ⟪ϕ x, m⟫_ℝ) (g := fun _ ↦ ‖m‖ ^ 2)
      (hsq_int.sub hinner_int) (integrable_const _),
    integral_sub hsq_int hinner_int, integral_const_mul, hinner_eval,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Centered $L^2(\pi; \mathcal{H})$ feature scale bound
$\int \|\phi(x) - m_\phi(\pi)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x) \le
  \int \|\phi(x)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x)$. -/
theorem integral_norm_sub_meanEmbedding_sq_le {π : Measure X} [IsProbabilityMeasure π]
    {ϕ : X → H} (hϕ : MemLp ϕ 2 π) :
    ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π ≤ ∫ x, ‖ϕ x‖ ^ 2 ∂π := by
  rw [integral_norm_sub_meanEmbedding_sq hϕ]
  linarith [sq_nonneg ‖meanEmbedding ϕ π‖]

/-- Measurability of `poissonCondVar P π ϕ` under `IsUniformMMDRelaxed`. -/
theorem IsUniformMMDRelaxed.measurable_poissonCondVar {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) :
    Measurable (poissonCondVar P π ϕ) := by
  have hu_sm := hrel.stronglyMeasurable_poissonSolution hϕ
  have hPu_sm := hu_sm.markovBochnerFun (P := P)
  have hprod : StronglyMeasurable
      (Function.uncurry fun x y ↦
        ‖poissonSolution P π ϕ y - markovBochnerFun P (poissonSolution P π ϕ) x‖ ^ 2) :=
    ((hu_sm.comp_measurable measurable_snd).sub
      (hPu_sm.comp_measurable measurable_fst)).norm.pow 2
  exact hprod.integral_kernel_prod_right.measurable

/-- Bias-variance decomposition of `poissonCondVar`:
$V_u(x) = \int \|u(y)\|_{\mathcal{H}}^2\,P(x, \mathrm{d}y) - \|(P u)(x)\|_{\mathcal{H}}^2$. -/
theorem IsUniformMMDRelaxed.poissonCondVar_eq_sub {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (x : X) :
    poissonCondVar P π ϕ x =
      (∫ y, ‖poissonSolution P π ϕ y‖ ^ 2 ∂(P x)) -
        ‖markovBochnerFun P (poissonSolution P π ϕ) x‖ ^ 2 := by
  rw [poissonCondVar_apply]
  have hmem := hrel.memLp_poissonSolution hϕ 2 (P x)
  have hmean : meanEmbedding (poissonSolution P π ϕ) (P x) =
      markovBochnerFun P (poissonSolution P π ϕ) x := rfl
  rw [← hmean]
  exact integral_norm_sub_meanEmbedding_sq hmem

/-- Sharp uniform conditional-variance bound $V_u(x) \le \tau_\theta^2$. -/
theorem IsUniformMMDRelaxed.poissonCondVar_le_sq {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (x : X) :
    poissonCondVar P π ϕ x ≤ mmdRelaxationScale C θ ^ 2 := by
  rw [hrel.poissonCondVar_eq_sub hϕ x]
  have hu_sq_int : Integrable (fun y ↦ ‖poissonSolution P π ϕ y‖ ^ 2) (P x) :=
    (hrel.memLp_poissonSolution hϕ 2 (P x)).integrable_norm_pow two_ne_zero
  have hint_le : ∫ y, ‖poissonSolution P π ϕ y‖ ^ 2 ∂(P x) ≤ mmdRelaxationScale C θ ^ 2 := by
    calc ∫ y, ‖poissonSolution P π ϕ y‖ ^ 2 ∂(P x)
        ≤ ∫ _, mmdRelaxationScale C θ ^ 2 ∂(P x) :=
          integral_mono hu_sq_int (integrable_const _) fun y ↦
            pow_le_pow_left₀ (norm_nonneg _) (hrel.norm_poissonSolution_le hϕ y) 2
      _ = mmdRelaxationScale C θ ^ 2 := by simp [probReal_univ]
  linarith [sq_nonneg ‖markovBochnerFun P (poissonSolution P π ϕ) x‖]

/-- Uniform conditional-variance bound $V_u(x) \le 4 \tau_\theta^2$. -/
theorem IsUniformMMDRelaxed.poissonCondVar_le_four_mul_sq {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (x : X) :
    poissonCondVar P π ϕ x ≤ 4 * mmdRelaxationScale C θ ^ 2 :=
  (hrel.poissonCondVar_le_sq hϕ x).trans (by nlinarith [sq_nonneg (mmdRelaxationScale C θ)])

/-- **Stationary expectation bound for `poissonCondVar` (centered feature scale)**: under
`hπ : P.Invariant π` and `hgap : markovSpectralRadius P hπ < 1`,
$\int V_u(x)\,\pi(\mathrm{d}x) \le
  \frac{1 + \rho}{1 - \rho} \int \|\phi(x) - m_\phi(\pi)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x)$. -/
theorem IsUniformMMDRelaxed.integral_poissonCondVar_le_centered {P : Kernel X X}
    [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (hgap : markovSpectralRadius P hπ < 1) {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) :
    ∫ x, poissonCondVar P π ϕ x ∂π ≤
      jiangAlpha1 (markovSpectralRadius P hπ) *
        ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π := by
  let u := poissonSolution P π ϕ
  have hu_sm := hrel.stronglyMeasurable_poissonSolution hϕ
  have hu_mem := hrel.memLp_poissonSolution hϕ 2 π
  let uLp : centeredBochnerL2 H π :=
    ⟨hu_mem.toLp u, by
      rw [mem_centeredBochnerL2_iff]
      exact (integral_congr_ae (MemLp.coeFn_toLp hu_mem)).trans
        (hrel.integral_poissonSolution_eq_zero hπ hϕ)⟩
  let gFun : X → H := fun x ↦ ϕ x - meanEmbedding ϕ π
  have hg_mem : MemLp gFun 2 π :=
    MemLp.of_bound (hϕ.sub stronglyMeasurable_const).aestronglyMeasurable C
      (ae_of_all π fun x ↦ hrel.norm_sub_meanEmbedding_le x)
  let gLp : centeredBochnerL2 H π :=
    ⟨hg_mem.toLp gFun, by
      rw [mem_centeredBochnerL2_iff]
      refine (integral_congr_ae (MemLp.coeFn_toLp hg_mem)).trans ?_
      rw [integral_sub (hrel.integrable hϕ π) (integrable_const _), integral_const,
        probReal_univ, one_smul, meanEmbedding_def, sub_self]⟩
  obtain ⟨hu_pois, hu_sq_le⟩ := hrel.integral_norm_poissonSolution_sq_le hπ hgap hϕ
  have husq_comp : Integrable (fun y ↦ ‖u y‖ ^ 2) ((P ∘ₖ Kernel.const Unit π) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, hπ.def]
    exact hu_mem.integrable_norm_pow two_ne_zero
  have hint_Pusq : ∫ x, (∫ y, ‖u y‖ ^ 2 ∂(P x)) ∂π = ∫ y, ‖u y‖ ^ 2 ∂π := by
    calc ∫ x, (∫ y, ‖u y‖ ^ 2 ∂(P x)) ∂π
        = ∫ y, ‖u y‖ ^ 2 ∂((P ∘ₖ Kernel.const Unit π) ()) := (Kernel.integral_comp husq_comp).symm
      _ = ∫ y, ‖u y‖ ^ 2 ∂π := by rw [← Measure.comp_eq_comp_const_apply, hπ.def]
  have hPusq_int : Integrable (fun x ↦ ∫ y, ‖u y‖ ^ 2 ∂(P x)) π := by
    simpa only [Kernel.const_apply] using husq_comp.integral_comp
  have hnorm_Pu_int : Integrable (fun x ↦ ‖markovBochnerFun P u x‖ ^ 2) π := by
    have hPu_sm := hu_sm.markovBochnerFun (P := P)
    have hτ := mmdRelaxationScale_nonneg (isUniformMMDRelaxed_iff.mp hrel).1
      (isUniformMMDRelaxed_iff.mp hrel).2.2.1
    refine Integrable.of_bound (hPu_sm.norm.pow 2).aestronglyMeasurable (mmdRelaxationScale C θ ^ 2)
      (ae_of_all π fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_markovBochnerFun_le_of_bound P hτ (hrel.norm_poissonSolution_le hϕ) x) 2
  have hnorm_sq_lp : ∀ (h : Lp H 2 π) {fn : X → H} (hfn : (h : X → H) =ᵐ[π] fn),
      ‖h‖ ^ 2 = ∫ x, ‖fn x‖ ^ 2 ∂π := fun h fn hfn ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfn] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  have hu_norm_sq : ‖uLp‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂π := by
    rw [← Submodule.norm_coe]; exact hnorm_sq_lp uLp.1 (MemLp.coeFn_toLp hu_mem)
  have hPu_coe : (markovBochnerL2Op P hπ H uLp.1 : X → H) =ᵐ[π] markovBochnerFun P u := by
    refine (coeFn_markovBochnerL2Op P hπ H uLp.1).trans ?_
    have hcomp : (uLp.1 : X → H) =ᵐ[P ∘ₘ π] u := by
      rw [hπ.def]; exact MemLp.coeFn_toLp hu_mem
    filter_upwards [Measure.ae_ae_of_ae_comp hcomp] with x hx
    exact integral_congr_ae hx
  have hPu_norm_sq : ‖centeredMarkovBochnerL2Op P hπ H uLp‖ ^ 2 =
      ∫ x, ‖markovBochnerFun P u x‖ ^ 2 ∂π := by
    rw [← Submodule.norm_coe, coe_centeredMarkovBochnerL2Op_apply]
    exact hnorm_sq_lp _ hPu_coe
  have hg_norm_sq : ‖gLp‖ ^ 2 = ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π := by
    rw [← Submodule.norm_coe]; exact hnorm_sq_lp gLp.1 (MemLp.coeFn_toLp hg_mem)
  have hint_Vu : ∫ x, poissonCondVar P π ϕ x ∂π =
      ‖uLp‖ ^ 2 - ‖centeredMarkovBochnerL2Op P hπ H uLp‖ ^ 2 := by
    have hpt : poissonCondVar P π ϕ =
        fun x ↦ (∫ y, ‖u y‖ ^ 2 ∂(P x)) - ‖markovBochnerFun P u x‖ ^ 2 := by
      ext x; exact hrel.poissonCondVar_eq_sub hϕ x
    rw [hpt, integral_sub hPusq_int hnorm_Pu_int, hint_Pusq, hu_norm_sq, hPu_norm_sq]
  rw [hint_Vu, ← hg_norm_sq]
  set P₀u := centeredMarkovBochnerL2Op P hπ H uLp
  set ρ := markovSpectralRadius P hπ
  have hdiff_inner : ‖uLp‖ ^ 2 - ‖P₀u‖ ^ 2 = ⟪uLp - P₀u, uLp + P₀u⟫_ℝ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm P₀u uLp]
    ring
  have hP₀u_le : ‖P₀u‖ ≤ ρ * ‖uLp‖ :=
    ((centeredMarkovBochnerL2Op P hπ H).le_opNorm uLp).trans
      (mul_le_mul_of_nonneg_right (norm_centeredMarkovBochnerL2Op_le P hπ H) (norm_nonneg uLp))
  have hu_le : ‖uLp‖ ≤ (1 - ρ)⁻¹ * ‖gLp‖ := by
    rw [← hu_norm_sq, ← hg_norm_sq, ← mul_pow] at hu_sq_le
    rw [← markovRelaxationTime_def]
    exact le_of_sq_le_sq hu_sq_le
      (mul_nonneg (markovRelaxationTime_pos hgap).le (norm_nonneg gLp))
  have hsum_le : ‖uLp + P₀u‖ ≤ jiangAlpha1 ρ * ‖gLp‖ := by
    calc ‖uLp + P₀u‖ ≤ ‖uLp‖ + ‖P₀u‖ := norm_add_le _ _
      _ ≤ ‖uLp‖ + ρ * ‖uLp‖ := add_le_add le_rfl hP₀u_le
      _ = (1 + ρ) * ‖uLp‖ := by ring
      _ ≤ (1 + ρ) * ((1 - ρ)⁻¹ * ‖gLp‖) :=
          mul_le_mul_of_nonneg_left hu_le (by linarith [markovSpectralRadius_nonneg P hπ])
      _ = jiangAlpha1 ρ * ‖gLp‖ := by rw [jiangAlpha1_def, div_eq_mul_inv, mul_assoc]
  rw [hdiff_inner, hu_pois]
  calc ⟪gLp, uLp + P₀u⟫_ℝ ≤ |⟪gLp, uLp + P₀u⟫_ℝ| := le_abs_self _
    _ ≤ ‖gLp‖ * ‖uLp + P₀u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖gLp‖ * (jiangAlpha1 ρ * ‖gLp‖) :=
        mul_le_mul_of_nonneg_left hsum_le (norm_nonneg gLp)
    _ = jiangAlpha1 ρ * ‖gLp‖ ^ 2 := by ring

/-- **Stationary expectation bound for `poissonCondVar` (uncentered feature scale)**: under
`hπ : P.Invariant π` and `hgap : markovSpectralRadius P hπ < 1`,
$\int V_u(x)\,\pi(\mathrm{d}x) \le
  \frac{1 + \rho}{1 - \rho} \int \|\phi(x)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x)$. -/
theorem IsUniformMMDRelaxed.integral_poissonCondVar_le {P : Kernel X X}
    [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (hgap : markovSpectralRadius P hπ < 1) {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) :
    ∫ x, poissonCondVar P π ϕ x ∂π ≤
      jiangAlpha1 (markovSpectralRadius P hπ) * ∫ x, ‖ϕ x‖ ^ 2 ∂π :=
  (hrel.integral_poissonCondVar_le_centered hπ hgap hϕ).trans
    (mul_le_mul_of_nonneg_left
      (integral_norm_sub_meanEmbedding_sq_le (hrel.memLp hϕ 2 π))
      (jiangAlpha1_pos (markovSpectralRadius_nonneg P hπ) hgap).le)

/-- Centered variance bound for `poissonCondVar` under $\pi$:
$\int (V_u(x) - \pi(V_u))^2\,\pi(\mathrm{d}x) \le
  4 \tau_\theta^2\,\alpha_1(\rho)\,
  \int \|\phi(x) - m_\phi(\pi)\|_{\mathcal{H}}^2\,\pi(\mathrm{d}x)$. -/
theorem IsUniformMMDRelaxed.integral_poissonCondVar_centered_sq_le {P : Kernel X X}
    [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    (hgap : markovSpectralRadius P hπ < 1) {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) :
    ∫ x, (poissonCondVar P π ϕ x - ∫ y, poissonCondVar P π ϕ y ∂π) ^ 2 ∂π ≤
      4 * mmdRelaxationScale C θ ^ 2 * jiangAlpha1 (markovSpectralRadius P hπ) *
        ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π := by
  let V := poissonCondVar P π ϕ
  have hV_meas := hrel.measurable_poissonCondVar hϕ
  have hV_mem : MemLp V 2 π :=
    MemLp.of_bound hV_meas.aestronglyMeasurable (4 * mmdRelaxationScale C θ ^ 2)
      (ae_of_all π fun x ↦ by
        rw [Real.norm_of_nonneg (poissonCondVar_nonneg P π ϕ x)]
        exact hrel.poissonCondVar_le_four_mul_sq hϕ x)
  have hcent_le : ∫ x, (V x - ∫ y, V y ∂π) ^ 2 ∂π ≤ ∫ x, V x ^ 2 ∂π := by
    have h := integral_norm_sub_meanEmbedding_sq_le (H := ℝ) hV_mem
    simpa only [meanEmbedding_def, Real.norm_eq_abs, sq_abs] using h
  have hV_int : Integrable V π := hV_mem.integrable one_le_two
  have hVsq_le : ∫ x, V x ^ 2 ∂π ≤ 4 * mmdRelaxationScale C θ ^ 2 * ∫ x, V x ∂π := by
    rw [← integral_const_mul]
    refine integral_mono hV_mem.integrable_sq (hV_int.const_mul _) fun x ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hrel.poissonCondVar_le_four_mul_sq hϕ x)
      (poissonCondVar_nonneg P π ϕ x)
  calc ∫ x, (V x - ∫ y, V y ∂π) ^ 2 ∂π
      ≤ ∫ x, V x ^ 2 ∂π := hcent_le
    _ ≤ 4 * mmdRelaxationScale C θ ^ 2 * ∫ x, V x ∂π := hVsq_le
    _ ≤ 4 * mmdRelaxationScale C θ ^ 2 *
          (jiangAlpha1 (markovSpectralRadius P hπ) * ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π) :=
        mul_le_mul_of_nonneg_left (hrel.integral_poissonCondVar_le_centered hπ hgap hϕ)
          (by positivity)
    _ = 4 * mmdRelaxationScale C θ ^ 2 * jiangAlpha1 (markovSpectralRadius P hπ) *
          ∫ x, ‖ϕ x - meanEmbedding ϕ π‖ ^ 2 ∂π := (mul_assoc _ _ _).symm

/-- **Pathwise Poisson martingale decomposition**: for every trajectory $\eta : \mathbb{N} \to X$
and horizon $T \in \mathbb{N}$,
$\sum_{t=0}^{T-1} (\phi(\eta_t) - m_\phi(\pi)) =
  \sum_{k=0}^{T-1} d_k(\eta) + (u(\eta_0) - u(\eta_T))$. -/
theorem IsUniformMMDRelaxed.sum_sub_meanEmbedding_eq_martingale_add_boundary
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (η : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, (ϕ (η t) - meanEmbedding ϕ π) =
      (∑ k ∈ Finset.range T, poissonMartingaleDiff P π ϕ k η) +
        (poissonSolution P π ϕ (η 0) - poissonSolution P π ϕ (η T)) := by
  have hterm : ∀ t : ℕ, ϕ (η t) - meanEmbedding ϕ π =
      poissonMartingaleDiff P π ϕ t η +
        (poissonSolution P π ϕ (η t) - poissonSolution P π ϕ (η (t + 1))) := fun t ↦ by
    rw [← hrel.poissonSolution_sub_markovBochnerFun hϕ (η t), poissonMartingaleDiff_apply]
    abel
  simp_rw [hterm, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun t ↦ poissonSolution P π ϕ (η t)) T]

/-- Adaptedness of `poissonMartingaleDiff P π ϕ k` to `Filtration.piLE (k + 1)`. -/
theorem IsUniformMMDRelaxed.stronglyMeasurable_poissonMartingaleDiff
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (k : ℕ) :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ X) (k + 1)]
      (poissonMartingaleDiff P π ϕ k) := by
  have hu_sm := hrel.stronglyMeasurable_poissonSolution hϕ
  have hPu_sm := hu_sm.markovBochnerFun (P := P)
  have hm1 : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ X) (k + 1)]
      (fun η : ℕ → X ↦ η (k + 1)) :=
    Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) (k + 1)
  have hm0 : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ X) (k + 1)]
      (fun η : ℕ → X ↦ η k) :=
    (Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) k).mono
      (Filtration.mono _ (Nat.le_succ k)) le_rfl
  exact (hu_sm.comp_measurable hm1).sub (hPu_sm.comp_measurable hm0)

/-- Uniform increment bound $\|d_k(\eta)\|_{\mathcal{H}} \le 2 \tau_\theta$. -/
theorem IsUniformMMDRelaxed.norm_poissonMartingaleDiff_le
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ) (k : ℕ) (η : ℕ → X) :
    ‖poissonMartingaleDiff P π ϕ k η‖ ≤ 2 * mmdRelaxationScale C θ := by
  have hr := isUniformMMDRelaxed_iff.mp hrel
  have hτ := mmdRelaxationScale_nonneg hr.1 hr.2.2.1
  rw [poissonMartingaleDiff_apply]
  calc ‖poissonSolution P π ϕ (η (k + 1)) -
        markovBochnerFun P (poissonSolution P π ϕ) (η k)‖
      ≤ ‖poissonSolution P π ϕ (η (k + 1))‖ +
          ‖markovBochnerFun P (poissonSolution P π ϕ) (η k)‖ := norm_sub_le _ _
    _ ≤ mmdRelaxationScale C θ + mmdRelaxationScale C θ :=
        add_le_add (hrel.norm_poissonSolution_le hϕ _)
          (norm_markovBochnerFun_le_of_bound P hτ (hrel.norm_poissonSolution_le hϕ) _)
    _ = 2 * mmdRelaxationScale C θ := by ring

private lemma condExp_eval_succ_markovChainLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (P : Kernel X X) [IsMarkovKernel P] {g : X → E} (hg_sm : StronglyMeasurable g)
    {M : ℝ} (hg_bdd : ∀ x, ‖g x‖ ≤ M) (k : ℕ) :
    (markovChainLaw μ₀ P)[fun η ↦ g (η (k + 1)) | Filtration.piLE k] =ᵐ[markovChainLaw μ₀ P]
      fun η ↦ ∫ y, g y ∂(P (η k)) := by
  let f : (ℕ → X) → E := fun z ↦ g (z 1)
  have hf_sm : StronglyMeasurable f := hg_sm.comp_measurable (measurable_pi_apply 1)
  have hf_int : Integrable f (markovChainLaw ((P ^ k : Kernel X X) ∘ₘ μ₀) P) :=
    Integrable.of_bound hf_sm.aestronglyMeasurable M (ae_of_all _ fun z ↦ hg_bdd (z 1))
  have hshift_eq : (fun η : ℕ → X ↦ g (η (k + 1))) = fun η ↦ f ((shift X)^[k] η) := by
    ext η; simp [f, shift_iterate_apply, Nat.add_comm]
  rw [hshift_eq]
  refine (Measure.condExp_shift_iterate_markovChainLaw μ₀ P k hf_int).trans
    (ae_of_all _ fun η ↦ ?_)
  have hmap1 : (markovChainLaw (Measure.dirac (η k)) P).map (fun z ↦ z 1) = P (η k) := by
    rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind P.measurable]
  calc ∫ z, g (z 1) ∂markovChainLaw (Measure.dirac (η k)) P
      = ∫ y, g y ∂((markovChainLaw (Measure.dirac (η k)) P).map (fun z ↦ z 1)) :=
        (integral_map (measurable_pi_apply 1).aemeasurable
          (hmap1 ▸ (Integrable.of_bound hg_sm.aestronglyMeasurable M
            (ae_of_all _ hg_bdd)).aestronglyMeasurable)).symm
    _ = ∫ y, g y ∂(P (η k)) := by rw [hmap1]

/-- **Martingale-difference property on canonical Markov path space**: under `markovChainLaw μ₀ P`
for any initial probability measure $\mu_0$,
$\mathbb{E}_{\mu_0}[d_k \mid \mathcal{F}_k] = 0$ almost surely. -/
theorem IsUniformMMDRelaxed.condExp_poissonMartingaleDiff
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (k : ℕ) :
    (markovChainLaw μ₀ P)[poissonMartingaleDiff P π ϕ k | Filtration.piLE k] =ᵐ[markovChainLaw μ₀ P]
      0 := by
  let u := poissonSolution P π ϕ
  have hr := isUniformMMDRelaxed_iff.mp hrel
  have hτ := mmdRelaxationScale_nonneg hr.1 hr.2.2.1
  have hu_sm := hrel.stronglyMeasurable_poissonSolution hϕ
  have hPu_sm := hu_sm.markovBochnerFun (P := P)
  have hm_k : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ X) k] (fun η : ℕ → X ↦ η k) :=
    Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) k
  have hPu_k_sm : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ X) k]
      (fun η : ℕ → X ↦ markovBochnerFun P u (η k)) :=
    hPu_sm.comp_measurable hm_k
  have hu_int : Integrable (fun η : ℕ → X ↦ u (η (k + 1))) (markovChainLaw μ₀ P) :=
    Integrable.of_bound (hu_sm.comp_measurable (measurable_pi_apply (k + 1))).aestronglyMeasurable
      (mmdRelaxationScale C θ) (ae_of_all _ fun η ↦ hrel.norm_poissonSolution_le hϕ _)
  have hPu_int : Integrable (fun η : ℕ → X ↦ markovBochnerFun P u (η k)) (markovChainLaw μ₀ P) :=
    Integrable.of_bound (hPu_sm.comp_measurable (measurable_pi_apply k)).aestronglyMeasurable
      (mmdRelaxationScale C θ) (ae_of_all _ fun η ↦
        norm_markovBochnerFun_le_of_bound P hτ (hrel.norm_poissonSolution_le hϕ) _)
  have hPu_cond : (markovChainLaw μ₀ P)[fun η ↦ markovBochnerFun P u (η k) | Filtration.piLE k] =
      fun η ↦ markovBochnerFun P u (η k) :=
    condExp_of_stronglyMeasurable (Filtration.le _ k) hPu_k_sm hPu_int
  have hu_cond := condExp_eval_succ_markovChainLaw μ₀ P hu_sm (hrel.norm_poissonSolution_le hϕ) k
  have hdiff_eq : poissonMartingaleDiff P π ϕ k =
      (fun η ↦ u (η (k + 1))) - fun η ↦ markovBochnerFun P u (η k) := rfl
  rw [hdiff_eq]
  filter_upwards [condExp_sub hu_int hPu_int (Filtration.piLE k), hu_cond] with η hsub hu_ev
  rw [hsub, Pi.sub_apply]
  dsimp only [u] at hu_ev hPu_cond ⊢
  rw [hu_ev, hPu_cond]
  dsimp only
  rw [← markovBochnerFun_apply P (poissonSolution P π ϕ) (η k), sub_self, Pi.zero_apply]

/-- **Predictable conditional variance identity on canonical Markov path space**: under
`markovChainLaw μ₀ P` for any initial probability measure $\mu_0$,
$\mathbb{E}_{\mu_0}[\|d_k\|_{\mathcal{H}}^2 \mid \mathcal{F}_k](\eta) = V_u(\eta_k)$ almost
surely. -/
theorem IsUniformMMDRelaxed.condExp_norm_poissonMartingaleDiff_sq
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} {ϕ : X → H} {C θ : ℝ}
    (hrel : IsUniformMMDRelaxed P π ϕ C θ) (hϕ : StronglyMeasurable ϕ)
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (k : ℕ) :
    (markovChainLaw μ₀ P)[fun η ↦ ‖poissonMartingaleDiff P π ϕ k η‖ ^ 2 | Filtration.piLE k]
      =ᵐ[markovChainLaw μ₀ P] fun η ↦ poissonCondVar P π ϕ (η k) := by
  let u := poissonSolution P π ϕ
  let τ := mmdRelaxationScale C θ
  have hr := isUniformMMDRelaxed_iff.mp hrel
  have hτ := mmdRelaxationScale_nonneg hr.1 hr.2.2.1
  have hu_sm := hrel.stronglyMeasurable_poissonSolution hϕ
  have hPu_sm := hu_sm.markovBochnerFun (P := P)
  have hm_k : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ X) k] (fun η : ℕ → X ↦ η k) :=
    Filtration.adapted_piLE (X := fun _ : ℕ ↦ X) k
  let usq : X → ℝ := fun x ↦ ‖u x‖ ^ 2
  have husq_sm : StronglyMeasurable usq := hu_sm.norm.pow 2
  have husq_bdd : ∀ x, ‖usq x‖ ≤ τ ^ 2 := fun x ↦ by
    dsimp only [usq]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hrel.norm_poissonSolution_le hϕ x) 2
  let A : (ℕ → X) → ℝ := fun η ↦ usq (η (k + 1))
  let W : (ℕ → X) → H := fun η ↦ (2 : ℝ) • markovBochnerFun P u (η k)
  let B : (ℕ → X) → ℝ := fun η ↦ ⟪W η, u (η (k + 1))⟫_ℝ
  let C_fn : (ℕ → X) → ℝ := fun η ↦ ‖markovBochnerFun P u (η k)‖ ^ 2
  have hpt : (fun η ↦ ‖poissonMartingaleDiff P π ϕ k η‖ ^ 2) = (A - B) + C_fn := by
    ext η
    dsimp only [A, B, C_fn, W, usq, u, Pi.add_apply, Pi.sub_apply]
    rw [poissonMartingaleDiff_apply, norm_sub_sq_real, real_inner_smul_left,
      real_inner_comm (markovBochnerFun P (poissonSolution P π ϕ) (η k))]
  have hA_int : Integrable A (markovChainLaw μ₀ P) :=
    Integrable.of_bound
      (husq_sm.comp_measurable (measurable_pi_apply (k + 1))).aestronglyMeasurable
      (τ ^ 2) (ae_of_all _ fun η ↦ husq_bdd (η (k + 1)))
  have hW_meas : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ X) k] W :=
    (hPu_sm.comp_measurable hm_k).const_smul (2 : ℝ)
  have hu_next_int : Integrable (fun η : ℕ → X ↦ u (η (k + 1))) (markovChainLaw μ₀ P) :=
    Integrable.of_bound (hu_sm.comp_measurable (measurable_pi_apply (k + 1))).aestronglyMeasurable
      τ (ae_of_all _ fun η ↦ hrel.norm_poissonSolution_le hϕ _)
  have hB_int : Integrable B (markovChainLaw μ₀ P) := by
    have hB_sm : StronglyMeasurable B :=
      (hW_meas.mono (Filtration.le _ k)).inner (hu_sm.comp_measurable (measurable_pi_apply (k + 1)))
    refine Integrable.of_bound hB_sm.aestronglyMeasurable (2 * τ * τ) (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs]
    have hW_le : ‖W η‖ ≤ 2 * τ := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left
        (norm_markovBochnerFun_le_of_bound P hτ (hrel.norm_poissonSolution_le hϕ) _) zero_le_two
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hW_le (hrel.norm_poissonSolution_le hϕ _) (norm_nonneg _) (by positivity))
  have hC_meas : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ X) k] C_fn :=
    (hPu_sm.comp_measurable hm_k).norm.pow 2
  have hC_int : Integrable C_fn (markovChainLaw μ₀ P) :=
    Integrable.of_bound (hC_meas.mono (Filtration.le _ k)).aestronglyMeasurable (τ ^ 2)
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_markovBochnerFun_le_of_bound P hτ (hrel.norm_poissonSolution_le hϕ) _) 2)
  have hA_cond := condExp_eval_succ_markovChainLaw μ₀ P husq_sm husq_bdd k
  have hu_cond := condExp_eval_succ_markovChainLaw μ₀ P hu_sm (hrel.norm_poissonSolution_le hϕ) k
  have hB_pull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hW_meas hB_int hu_next_int
  have hC_cond : (markovChainLaw μ₀ P)[C_fn | Filtration.piLE k] = C_fn :=
    condExp_of_stronglyMeasurable (Filtration.le _ k) hC_meas hC_int
  rw [hpt]
  filter_upwards [condExp_add (hA_int.sub hB_int) hC_int (Filtration.piLE k),
    condExp_sub hA_int hB_int (Filtration.piLE k),
    hA_cond, hB_pull, hu_cond] with η hadd hsub hA_ev hB_ev hu_ev
  rw [hadd, Pi.add_apply, hsub, Pi.sub_apply]
  change (markovChainLaw μ₀ P)[fun η' ↦ usq (η' (k + 1)) | Filtration.piLE k] η -
      (markovChainLaw μ₀ P)[fun ω ↦ innerSL ℝ (W ω) (u (ω (k + 1))) | Filtration.piLE k] η +
      (markovChainLaw μ₀ P)[C_fn | Filtration.piLE k] η = poissonCondVar P π ϕ (η k)
  rw [hA_ev, hB_ev, innerSL_apply_apply]
  dsimp only [u, usq, W, C_fn] at hu_ev hC_cond ⊢
  rw [hu_ev, hC_cond]
  dsimp only [C_fn]
  rw [real_inner_smul_left, ← markovBochnerFun_apply P (poissonSolution P π ϕ) (η k),
    real_inner_self_eq_norm_sq, hrel.poissonCondVar_eq_sub hϕ (η k)]
  ring

end BochnerPoissonAndMartingale

/-! ### 4. Path-space MMD law transfer and Poisson–Bernstein quantile envelopes -/

section PathLawTransferAndQuantileEnvelopes

/-- Measurability of the canonical path-space empirical MMD functional
$\eta \mapsto \mathrm{MMD}_\phi(\hat{\mu}_T(\eta), \pi)$. -/
theorem measurable_mmd_empiricalOccupationMeasure {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ϕ : X → H} (hϕ : StronglyMeasurable ϕ) {π : Measure X} (hπ_int : Integrable ϕ π) (T : ℕ) :
    Measurable (fun η : ℕ → X ↦ mmd ϕ (empiricalOccupationMeasure η T) π) := by
  have heq : (fun η : ℕ → X ↦ mmd ϕ (empiricalOccupationMeasure η T) π) =
      fun η ↦ ‖(T : ℝ)⁻¹ • (∑ t ∈ Finset.range T, ϕ (η t)) - meanEmbedding ϕ π‖ := by
    ext η; exact mmd_empiricalOccupationMeasure_eq hϕ hπ_int η T
  rw [heq]
  have hsum_sm : StronglyMeasurable (fun η : ℕ → X ↦ ∑ t ∈ Finset.range T, ϕ (η t)) := by
    have hfn : (fun η : ℕ → X ↦ ∑ t ∈ Finset.range T, ϕ (η t)) =
        ∑ t ∈ Finset.range T, fun η : ℕ → X ↦ ϕ (η t) := by ext η; simp
    rw [hfn]
    exact Finset.stronglyMeasurable_sum _ fun t _ ↦ hϕ.comp_measurable (measurable_pi_apply t)
  exact ((hsum_sm.const_smul (T : ℝ)⁻¹).sub stronglyMeasurable_const).norm.measurable

/-- Time-shifted Markov trajectory law after a burn-in of $t_0$ steps. -/
theorem hasLaw_shift_burnIn {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Kernel X X} [IsMarkovKernel P] {ν : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ) (t₀ : ℕ) :
    HasLaw (fun ω n ↦ Y (t₀ + n) ω) (markovChainLaw ((P ^ t₀ : Kernel X X) ∘ₘ ν) P) μ := by
  have heq : (fun ω n ↦ Y (t₀ + n) ω) = (shift X)^[t₀] ∘ fun ω n ↦ Y n ω := by
    ext ω n; simp [Function.comp_apply, shift_iterate_apply, Nat.add_comm]
  rw [heq, ← Measure.markovChainLaw_map_shift_iterate]
  exact (hasLaw_map (measurable_shift_iterate t₀).aemeasurable).comp hY

/-- Burn-in empirical occupation measure as the standard empirical occupation measure of the
shifted trajectory `n ↦ X_traj (t₀ + n)`. -/
theorem empiricalBurnIn_eq_empiricalOccupation_shift {X : Type*} [MeasurableSpace X]
    (X_traj : ℕ → X) (T t₀ : ℕ) :
    empiricalBurnInOccupationMeasure X_traj T t₀ =
      empiricalOccupationMeasure (fun n ↦ X_traj (t₀ + n)) T := by
  rw [empiricalOccupationMeasure_def, empiricalBurnInOccupationMeasure_def,
    empiricalBurnInOccupationMeasure_def]
  simp only [Nat.zero_add]

/-- Reduction of burn-in MMD tail probabilities on `(Ω, μ)` to canonical path space
`(ℕ → X, markovChainLaw ((P ^ t₀) ∘ₘ ν) P)`. -/
theorem measureReal_mmd_burnIn_gt_eq_path {X Ω H : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Kernel X X} [IsMarkovKernel P] {ν π : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    {ϕ : X → H} (hϕ : StronglyMeasurable ϕ) (hπ_int : Integrable ϕ π)
    (T t₀ : ℕ) (B : ℝ) :
    μ.real {ω | B < mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π} =
      (markovChainLaw ((P ^ t₀ : Kernel X X) ∘ₘ ν) P).real
        {η | B < mmd ϕ (empiricalOccupationMeasure η T) π} := by
  have hshift := hasLaw_shift_burnIn hY t₀
  let E : Set (ℕ → X) := {η | B < mmd ϕ (empiricalOccupationMeasure η T) π}
  have hE : MeasurableSet E :=
    measurableSet_Ioi.preimage (measurable_mmd_empiricalOccupationMeasure hϕ hπ_int T)
  have hpre : {ω | B < mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π} =
      (fun ω n ↦ Y (t₀ + n) ω) ⁻¹' E := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E,
      empiricalBurnIn_eq_empiricalOccupation_shift]
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hshift.aemeasurable hE, hshift.map_eq]

/-- Passage from an upper tail probability bound $\mathbb{P}(\mathrm{MMD} > B) \le \delta$ to the
complementary high-probability bound $1 - \delta \le \mathbb{P}(\mathrm{MMD} \le B)$. -/
theorem le_measureReal_mmd_burnIn_le_of_gt_le {X Ω H : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Kernel X X} [IsMarkovKernel P] {ν π : Measure X} [IsProbabilityMeasure ν]
    {μ : Measure Ω} {Y : ℕ → Ω → X}
    (hY : HasLaw (fun ω n ↦ Y n ω) (markovChainLaw ν P) μ)
    {ϕ : X → H} (hϕ : StronglyMeasurable ϕ) (hπ_int : Integrable ϕ π)
    {T t₀ : ℕ} {B δ : ℝ}
    (hgt : μ.real {ω | B < mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π} ≤ δ) :
    1 - δ ≤ μ.real {ω | mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π ≤ B} := by
  have hshift := hasLaw_shift_burnIn hY t₀
  let E : Set (ℕ → X) := {η | B < mmd ϕ (empiricalOccupationMeasure η T) π}
  have hE : MeasurableSet E :=
    measurableSet_Ioi.preimage (measurable_mmd_empiricalOccupationMeasure hϕ hπ_int T)
  have hpre_compl : {ω | mmd ϕ (empiricalBurnInOccupationMeasure (fun n ↦ Y n ω) T t₀) π ≤ B} =
      (fun ω n ↦ Y (t₀ + n) ω) ⁻¹' Eᶜ := by
    ext ω; simp [E, not_lt, empiricalBurnIn_eq_empiricalOccupation_shift]
  rw [measureReal_mmd_burnIn_gt_eq_path hY hϕ hπ_int T t₀ B] at hgt
  rw [hpre_compl, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hshift.aemeasurable hE.compl, hshift.map_eq,
    ← measureReal_def, measureReal_compl hE, probReal_univ]
  linarith

/-- Rational lower bound $\frac{6}{11} < \log 2$. -/
theorem six_div_eleven_lt_log_two : (6 : ℝ) / 11 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt zero_lt_two]
  have h1 : (8 : ℝ) / 11 ≤ Real.exp (-3 / 11) := by
    linarith [Real.add_one_le_exp (-3 / 11 : ℝ)]
  have h2 : Real.exp (3 / 11) ≤ 11 / 8 := by
    have hprod : (8 / 11 : ℝ) * Real.exp (3 / 11) ≤ 1 := by
      calc (8 / 11 : ℝ) * Real.exp (3 / 11)
          ≤ Real.exp (-3 / 11) * Real.exp (3 / 11) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hsq : Real.exp (6 / 11) = Real.exp (3 / 11) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 2).trans_lt (by norm_num)

/-- Rational lower bound $\frac{13}{10} < \log 4$. -/
theorem thirteen_div_ten_lt_log_four : (13 : ℝ) / 10 < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (9 : ℝ) / 10 ≤ Real.exp (-1 / 10) := by
    linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
  have h2 : Real.exp (1 / 10) ≤ 10 / 9 := by
    have hprod : (9 / 10 : ℝ) * Real.exp (1 / 10) ≤ 1 := by
      calc (9 / 10 : ℝ) * Real.exp (1 / 10)
          ≤ Real.exp (-1 / 10) * Real.exp (1 / 10) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hpow : Real.exp (13 / 10) = Real.exp (1 / 10) ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h2 13).trans_lt (by norm_num)

/-- Quadratic-variation upper envelope for the Jiang–Sun–Fan scalar Markov Bernstein quantile. -/
theorem quadVar_quantile_le_envelope {ρ τ_θ q L_νδ s_ϕ mV σT_sq : ℝ} {T : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hτ_θ : 0 ≤ τ_θ) (hq : 1 ≤ q) (hL : 0 < L_νδ) (hs : 0 ≤ s_ϕ)
    (hmV : mV ≤ jiangAlpha1 ρ * s_ϕ ^ 2)
    (hσ : σT_sq ≤ 4 * τ_θ ^ 2 * jiangAlpha1 ρ * s_ϕ ^ 2) :
    (T : ℝ) * mV +
      (Real.sqrt (2 * (T : ℝ) * jiangAlpha1 ρ * q * σT_sq * L_νδ) +
        2 * jiangAlpha2 ρ * q * (4 * τ_θ ^ 2) * L_νδ) ≤
      2 * (1 - ρ)⁻¹ * (Real.sqrt T * s_ϕ + 2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2 := by
  set τ_rel := (1 - ρ)⁻¹
  have hτ_rel_pos : 0 < τ_rel := inv_pos.mpr (sub_pos.mpr hρ1)
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hα1_pos : 0 ≤ jiangAlpha1 ρ := (jiangAlpha1_pos hρ0 hρ1).le
  have hα1_le : jiangAlpha1 ρ ≤ 2 * τ_rel := by
    rw [jiangAlpha1_def, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) hτ_rel_pos.le
  have hα2_le : jiangAlpha2 ρ ≤ 5 * τ_rel := by
    by_cases h0 : ρ = 0
    · subst h0; rw [jiangAlpha2_zero]; dsimp only [τ_rel]; norm_num
    · rw [jiangAlpha2_of_ne_zero h0, div_eq_mul_inv]
  have h1 : (T : ℝ) * mV ≤ 2 * τ_rel * (Real.sqrt T * s_ϕ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hT0]
    calc (T : ℝ) * mV ≤ (T : ℝ) * (jiangAlpha1 ρ * s_ϕ ^ 2) :=
          mul_le_mul_of_nonneg_left hmV hT0
      _ ≤ (T : ℝ) * (2 * τ_rel * s_ϕ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα1_le (sq_nonneg s_ϕ)) hT0
      _ = 2 * τ_rel * ((T : ℝ) * s_ϕ ^ 2) := by ring
  have h2 : Real.sqrt (2 * (T : ℝ) * jiangAlpha1 ρ * q * σT_sq * L_νδ) ≤
      8 * τ_rel * (Real.sqrt T * s_ϕ) * (Real.sqrt (5 * q * L_νδ) * τ_θ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hlhs : 2 * (T : ℝ) * jiangAlpha1 ρ * q * σT_sq * L_νδ ≤
        32 * τ_rel ^ 2 * (T : ℝ) * s_ϕ ^ 2 * q * L_νδ * τ_θ ^ 2 := by
      have hα1_sq : jiangAlpha1 ρ ^ 2 ≤ 4 * τ_rel ^ 2 := by
        calc jiangAlpha1 ρ ^ 2 ≤ (2 * τ_rel) ^ 2 := pow_le_pow_left₀ hα1_pos hα1_le 2
          _ = 4 * τ_rel ^ 2 := by ring
      have h_step1 : 2 * (T : ℝ) * jiangAlpha1 ρ * q * σT_sq * L_νδ ≤
          8 * jiangAlpha1 ρ ^ 2 * ((T : ℝ) * s_ϕ ^ 2 * q * L_νδ * τ_θ ^ 2) := by
        calc 2 * (T : ℝ) * jiangAlpha1 ρ * q * σT_sq * L_νδ
            ≤ 2 * (T : ℝ) * jiangAlpha1 ρ * q *
                (4 * τ_θ ^ 2 * jiangAlpha1 ρ * s_ϕ ^ 2) * L_νδ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hσ (by positivity)) hL.le
          _ = 8 * jiangAlpha1 ρ ^ 2 * ((T : ℝ) * s_ϕ ^ 2 * q * L_νδ * τ_θ ^ 2) := by ring
      calc 2 * (T : ℝ) * jiangAlpha1 ρ * q * σT_sq * L_νδ
          ≤ 8 * (4 * τ_rel ^ 2) * ((T : ℝ) * s_ϕ ^ 2 * q * L_νδ * τ_θ ^ 2) :=
            h_step1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hα1_sq (by norm_num)) (by positivity))
        _ = 32 * τ_rel ^ 2 * (T : ℝ) * s_ϕ ^ 2 * q * L_νδ * τ_θ ^ 2 := by ring
    have hrhs : (8 * τ_rel * (Real.sqrt T * s_ϕ) * (Real.sqrt (5 * q * L_νδ) * τ_θ)) ^ 2 =
        320 * τ_rel ^ 2 * (T : ℝ) * s_ϕ ^ 2 * q * L_νδ * τ_θ ^ 2 := by
      have hsqT : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt hT0
      have hsq5 : Real.sqrt (5 * q * L_νδ) ^ 2 = 5 * q * L_νδ := Real.sq_sqrt (by positivity)
      calc (8 * τ_rel * (Real.sqrt T * s_ϕ) * (Real.sqrt (5 * q * L_νδ) * τ_θ)) ^ 2
          = 64 * τ_rel ^ 2 * (Real.sqrt T ^ 2) * s_ϕ ^ 2 *
              (Real.sqrt (5 * q * L_νδ) ^ 2) * τ_θ ^ 2 := by ring
        _ = 320 * τ_rel ^ 2 * (T : ℝ) * s_ϕ ^ 2 * q * L_νδ * τ_θ ^ 2 := by
            rw [hsqT, hsq5]; ring
    rw [hrhs]
    have hprod_nonneg : 0 ≤ τ_rel ^ 2 * (T : ℝ) * s_ϕ ^ 2 * q * L_νδ * τ_θ ^ 2 := by positivity
    linarith
  have h3 : 2 * jiangAlpha2 ρ * q * (4 * τ_θ ^ 2) * L_νδ ≤
      2 * τ_rel * (2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2 := by
    have hsq5 : Real.sqrt (5 * q * L_νδ) ^ 2 = 5 * q * L_νδ := Real.sq_sqrt (by positivity)
    have hrhs : 2 * τ_rel * (2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2 =
        40 * τ_rel * q * L_νδ * τ_θ ^ 2 := by
      calc 2 * τ_rel * (2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2
          = 8 * τ_rel * (Real.sqrt (5 * q * L_νδ) ^ 2) * τ_θ ^ 2 := by ring
        _ = 40 * τ_rel * q * L_νδ * τ_θ ^ 2 := by rw [hsq5]; ring
    rw [hrhs]
    calc 2 * jiangAlpha2 ρ * q * (4 * τ_θ ^ 2) * L_νδ
        = 8 * jiangAlpha2 ρ * (q * L_νδ * τ_θ ^ 2) := by ring
      _ ≤ 8 * (5 * τ_rel) * (q * L_νδ * τ_θ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα2_le (by norm_num))
            (by positivity)
      _ = 40 * τ_rel * q * L_νδ * τ_θ ^ 2 := by ring
  have hexp : 2 * τ_rel * (Real.sqrt T * s_ϕ + 2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2 =
      2 * τ_rel * (Real.sqrt T * s_ϕ) ^ 2 +
        8 * τ_rel * (Real.sqrt T * s_ϕ) * (Real.sqrt (5 * q * L_νδ) * τ_θ) +
        2 * τ_rel * (2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2 := by ring
  linarith

/-- Upper bound comparing the Localized Pinelis–Bernstein plus Poisson-boundary deviation quantile
against the explicit MMD concentration threshold. -/
theorem pinelis_boundary_le_threshold {τ_rel τ_θ q L_δ L_νδ s_ϕ : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hτ_rel : 1 ≤ τ_rel) (hτ_θ : 0 ≤ τ_θ) (hq : 1 ≤ q)
    (hL_δ_gt : Real.log 4 < L_δ) (hL_le : L_δ ≤ L_νδ) (hs : 0 ≤ s_ϕ) :
    let V_env := 2 * τ_rel * (Real.sqrt T * s_ϕ + 2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2
    Real.sqrt (2 * V_env * L_δ) + 2 * (2 * τ_θ) * L_δ / 3 + 2 * τ_θ ≤
      (T : ℝ) * (2 * s_ϕ * Real.sqrt (τ_rel * L_δ / T) +
        12 * τ_θ * Real.sqrt (τ_rel * q * L_δ * L_νδ) / T) := by
  intro V_env
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT))
  have hL_δ_pos : 0 < L_δ := lt_trans (lt_trans (by norm_num) thirteen_div_ten_lt_log_four) hL_δ_gt
  have hL_νδ_pos : 0 < L_νδ := lt_of_lt_of_le hL_δ_pos hL_le
  have hsqrt_V : Real.sqrt (2 * V_env * L_δ) =
      2 * Real.sqrt (τ_rel * L_δ) * (Real.sqrt T * s_ϕ + 2 * Real.sqrt (5 * q * L_νδ) * τ_θ) := by
    have hsq : 2 * V_env * L_δ =
        (2 * Real.sqrt (τ_rel * L_δ) *
          (Real.sqrt T * s_ϕ + 2 * Real.sqrt (5 * q * L_νδ) * τ_θ)) ^ 2 := by
      have hsq1 : Real.sqrt (τ_rel * L_δ) ^ 2 = τ_rel * L_δ := Real.sq_sqrt (by positivity)
      dsimp only [V_env]
      calc 2 * (2 * τ_rel * (Real.sqrt T * s_ϕ + 2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2) * L_δ
          = 4 * (Real.sqrt (τ_rel * L_δ) ^ 2) *
              (Real.sqrt T * s_ϕ + 2 * Real.sqrt (5 * q * L_νδ) * τ_θ) ^ 2 := by
            rw [hsq1]; ring
        _ = (2 * Real.sqrt (τ_rel * L_δ) *
              (Real.sqrt T * s_ϕ + 2 * Real.sqrt (5 * q * L_νδ) * τ_θ)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hs_term : 2 * Real.sqrt (τ_rel * L_δ) * (Real.sqrt T * s_ϕ) =
      (T : ℝ) * (2 * s_ϕ * Real.sqrt (τ_rel * L_δ / T)) := by
    rw [Real.sqrt_div (by positivity), div_eq_mul_inv]
    have hT_sqrt : (T : ℝ) * (Real.sqrt T)⁻¹ = Real.sqrt T :=
      (mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hT_pos).ne').mpr
        (Real.mul_self_sqrt hT_pos.le).symm
    calc 2 * Real.sqrt (τ_rel * L_δ) * (Real.sqrt T * s_ϕ)
        = 2 * s_ϕ * Real.sqrt (τ_rel * L_δ) * ((T : ℝ) * (Real.sqrt T)⁻¹) := by rw [hT_sqrt]; ring
      _ = (T : ℝ) * (2 * s_ϕ * (Real.sqrt (τ_rel * L_δ) * (Real.sqrt T)⁻¹)) := by ring
  let K : ℝ := Real.sqrt (τ_rel * q * L_δ * L_νδ)
  have hK_ge_Lδ : L_δ ≤ K := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : L_δ ^ 2 ≤ L_δ * L_νδ := by nlinarith
    have h2 : 1 * (L_δ * L_νδ) ≤ (τ_rel * q) * (L_δ * L_νδ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hK_gt : (13 : ℝ) / 10 < K :=
    lt_of_lt_of_le (thirteen_div_ten_lt_log_four.trans hL_δ_gt) hK_ge_Lδ
  have hsqrt5_lt : 4 * Real.sqrt 5 ≤ 179 / 20 := by
    refine (le_div_iff₀ (by norm_num)).mpr ?_
    have hsq80 : 4 * Real.sqrt 5 * 20 = Real.sqrt (80 ^ 2 * 5) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
    rw [hsq80]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hprod_sqrt :
      2 * Real.sqrt (τ_rel * L_δ) * (2 * Real.sqrt (5 * q * L_νδ) * τ_θ) =
        4 * Real.sqrt 5 * τ_θ * K := by
    have hmul : Real.sqrt (τ_rel * L_δ) * Real.sqrt (5 * q * L_νδ) = Real.sqrt 5 * K := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    calc 2 * Real.sqrt (τ_rel * L_δ) * (2 * Real.sqrt (5 * q * L_νδ) * τ_θ)
        = 4 * τ_θ * (Real.sqrt (τ_rel * L_δ) * Real.sqrt (5 * q * L_νδ)) := by ring
      _ = 4 * Real.sqrt 5 * τ_θ * K := by rw [hmul]; ring
  have hsum_K : 4 * Real.sqrt 5 * K + 4 * L_δ / 3 + 2 ≤ 12 * K := by
    have hc1 : 4 * Real.sqrt 5 * K ≤ (179 / 20 : ℝ) * K :=
      mul_le_mul_of_nonneg_right hsqrt5_lt (Real.sqrt_nonneg _)
    linarith
  have hmul_τ := mul_le_mul_of_nonneg_left hsum_K hτ_θ
  have hTB_expand :
      (T : ℝ) * (2 * s_ϕ * Real.sqrt (τ_rel * L_δ / T) + 12 * τ_θ * K / T) =
        (T : ℝ) * (2 * s_ϕ * Real.sqrt (τ_rel * L_δ / T)) + 12 * τ_θ * K := by
    rw [mul_add, mul_div_cancel₀ _ hT_pos.ne']
  rw [hsqrt_V, mul_add, hs_term, hprod_sqrt, hTB_expand]
  linarith

end PathLawTransferAndQuantileEnvelopes

end Papers.arxiv_2610_13916
