module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Siddik Cadirci, Martin Singull,
   "Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix
   Changes", arXiv:2609.14506 (v1), https://arxiv.org/abs/2609.14506. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2609_14506.SpectralDivergence
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Conditional Parametric Bootstrap and Critical Values (`arXiv:2609.14506v1`)

This module formalizes Section 3.1 (`\label{sec:bootstrap}`, `\label{eq:boot-crit}`,
`\label{eq:alert}`) of Mehmet Sıddık Çadırcı and Martin Singull,
*Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance Matrix Changes*
(`arXiv:2609.14506v1`, `main.tex` lines 339–383), under standard
Lean axioms:

* **Finite-sample covariance (`sampleCovOfSample`)**: symmetry, positive semidefiniteness, sliding
  window agreement (`windowSampleCov_eq_sampleCovOfSample`), and Borel measurability
  (`measurable_sampleCovOfSample`).
* **Conditional parametric bootstrap law (`bootstrapReplicateLaw`, `bootstrapJointLaw`)**:
  probability-measure instances and mutual independence across $B$ replicates
  (`iIndepFun_bootstrapReplicates`, `iIndepFun_bootstrapStat`).
* **Bootstrap statistics, empirical quantiles, and alert rule (`bootstrapRelativeCov`,
  `bootstrapStat`, `bootstrapCriticalValue`, `alertIndicator`)**: Borel measurability
  (`measurable_bootstrapRelativeCov`, `measurable_bootstrapStat`,
  `measurable_bootstrapCriticalValue`, `measurable_bootstrapCriticalValue_bootstrapStat`,
  `measurable_alertIndicator`), `Measure.quantile` identification, Galois characterizations, and
  order bounds.

## Main declarations

* `Papers.«arxiv-2609.14506».sampleCovOfSample`,
  `Papers.«arxiv-2609.14506».measurable_sampleCovOfSample`.
* `Papers.«arxiv-2609.14506».bootstrapReplicateLaw`,
  `Papers.«arxiv-2609.14506».bootstrapJointLaw`,
  `Papers.«arxiv-2609.14506».iIndepFun_bootstrapReplicates`.
* `Papers.«arxiv-2609.14506».bootstrapRelativeCov`,
  `Papers.«arxiv-2609.14506».measurable_bootstrapRelativeCov`,
  `Papers.«arxiv-2609.14506».bootstrapStat`,
  `Papers.«arxiv-2609.14506».measurable_bootstrapStat`,
  `Papers.«arxiv-2609.14506».iIndepFun_bootstrapStat`.
* `Papers.«arxiv-2609.14506».bootstrapCriticalValue`,
  `Papers.«arxiv-2609.14506».bootstrapCriticalValue_eq_quantile`,
  `Papers.«arxiv-2609.14506».bootstrapCriticalValue_le_iff`,
  `Papers.«arxiv-2609.14506».measurable_bootstrapCriticalValue`,
  `Papers.«arxiv-2609.14506».measurable_bootstrapCriticalValue_bootstrapStat`.
* `Papers.«arxiv-2609.14506».alertIndicator`,
  `Papers.«arxiv-2609.14506».measurable_alertIndicator`.

## Source correspondence

* Section 3.1 (`\label{sec:bootstrap}`, `\label{eq:boot-crit}`, `\label{eq:alert}`, lines 339–383):
  `sampleCovOfSample`, `bootstrapReplicateLaw`, `bootstrapJointLaw`,
  `iIndepFun_bootstrapReplicates`, `bootstrapRelativeCov`, `bootstrapStat`,
  `bootstrapCriticalValue`, `bootstrapCriticalValue_eq_quantile`,
  `measurable_bootstrapCriticalValue_bootstrapStat`, `alertIndicator`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal

namespace Papers.arxiv_2609_14506

/-! ### 1. Finite-Sample Covariance and Matrix Measurability Helpers -/

section SampleCovariance

/-- Sample covariance matrix of a finite sample `X : Fin m → EuclideanSpace ℝ (Fin p)`. -/
def sampleCovOfSample {p m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.sampleCovariance (Matrix.of fun i (j : Fin m) ↦ X j i)

/-- Unfolding lemma for `sampleCovOfSample`. -/
theorem sampleCovOfSample_def {p m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin p)) :
    sampleCovOfSample X = Matrix.sampleCovariance (Matrix.of fun i (j : Fin m) ↦ X j i) :=
  rfl

/-- Entrywise formula `sampleCovOfSample X i j = m⁻¹ * ∑ l, X l i * X l j`. -/
@[simp, grind =]
theorem sampleCovOfSample_apply {p m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin p))
    (i j : Fin p) :
    sampleCovOfSample X i j = (m : ℝ)⁻¹ * ∑ l : Fin m, X l i * X l j := by
  rw [sampleCovOfSample_def, Matrix.sampleCovariance_apply]
  simp only [Fintype.card_fin, one_div, Matrix.of_apply, star_trivial, smul_eq_mul]

/-- Symmetry of `sampleCovOfSample X`. -/
theorem isSymm_sampleCovOfSample {p m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin p)) :
    (sampleCovOfSample X).IsSymm :=
  (Matrix.isHermitian_sampleCovariance _).eq

/-- Positive semidefiniteness of `sampleCovOfSample X`. -/
theorem posSemidef_sampleCovOfSample {p m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin p)) :
    (sampleCovOfSample X).PosSemidef :=
  Matrix.posSemidef_sampleCovariance _

/-- On any sliding window `windowSample stream t k ω`, `sampleCovOfSample` agrees with
`windowSampleCov stream t k ω`. -/
theorem windowSampleCov_eq_sampleCovOfSample {Ω : Type*} {p : ℕ}
    (stream : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t k : ℕ) (ω : Ω) :
    windowSampleCov stream t k ω = sampleCovOfSample (windowSample stream t k ω) :=
  rfl

/-- Borel measurability of `sampleCovOfSample` on finite sample arrays. -/
theorem measurable_sampleCovOfSample {p m : ℕ} :
    Measurable (sampleCovOfSample (p := p) (m := m)) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp_rw [sampleCovOfSample_apply]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (measurable_pi_apply l)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (measurable_pi_apply l)))

private lemma continuous_matrix_smul_real_aux {ι : Type*} :
    Continuous (fun q : ℝ × Matrix ι ι ℝ ↦ q.1 • q.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact continuous_fst.mul (Continuous.matrix_elem continuous_snd i j)

private lemma continuous_matrix_add_aux {ι : Type*} :
    Continuous (fun q : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ q.1 + q.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact (Continuous.matrix_elem continuous_fst i j).add
    (Continuous.matrix_elem continuous_snd i j)

private lemma measurable_covSqrt_aux {ι : Type*} [Fintype ι] :
    Measurable (Matrix.covSqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  classical
  have hcov : (Matrix.covSqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) = CFC.sqrt := by
    ext S i j
    rw [Matrix.covSqrt_def]
  rw [hcov]
  open scoped Matrix.Norms.L2Operator in
  exact CFC.measurable_sqrt

private lemma measurable_posDefInvSqrt_aux {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Matrix.posDefInvSqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  have heq : (Matrix.posDefInvSqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun S ↦ (Matrix.covSqrt S)⁻¹ := by
    funext S
    exact Matrix.posDefInvSqrt_def S
  rw [heq]
  exact TauCeti.measurable_matrix_inv.comp measurable_covSqrt_aux

private lemma measurable_relativeCov_aux {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun q : Matrix ι ι ℝ × Matrix ι ι ℝ ↦ relativeCov q.1 q.2) := by
  simp_rw [relativeCov_def]
  exact ((measurable_posDefInvSqrt_aux.comp measurable_fst).mul measurable_snd).mul
    (measurable_posDefInvSqrt_aux.comp measurable_fst)

private lemma measurable_shrinkageCov_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) :
    Measurable (shrinkageCov ρ : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp_rw [shrinkageCov_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have htr : Measurable (fun S : Matrix ι ι ℝ ↦ S.trace) :=
    (Continuous.matrix_trace continuous_id).measurable
  exact (measurable_const.mul measurable_id.eval_matrix).add
    (measurable_const.mul ((htr.div_const _).mul measurable_const))

private lemma measurable_spectralDivergence_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : DivergenceKind) :
    Measurable (spectralDivergence d : Matrix ι ι ℝ → ℝ) := by
  have htr : Measurable (fun M : Matrix ι ι ℝ ↦ M.trace) :=
    (Continuous.matrix_trace continuous_id).measurable
  have hdet : Measurable (fun M : Matrix ι ι ℝ ↦ M.det) :=
    (Continuous.matrix_det continuous_id).measurable
  have hlog : Measurable (fun M : Matrix ι ι ℝ ↦ Real.log M.det) :=
    Real.measurable_log.comp hdet
  have hinv : Measurable (fun M : Matrix ι ι ℝ ↦ M⁻¹.trace) :=
    htr.comp TauCeti.measurable_matrix_inv
  cases d with
  | kl10 =>
      change Measurable fun M : Matrix ι ι ℝ ↦ spectralDivergence .kl10 M
      simp_rw [spectralDivergence_kl10, klDiv10_def]
      exact measurable_const.mul ((htr.sub hlog).sub measurable_const)
  | kl01 =>
      change Measurable fun M : Matrix ι ι ℝ ↦ spectralDivergence .kl01 M
      simp_rw [spectralDivergence_kl01, klDiv01_def]
      exact measurable_const.mul ((hinv.add hlog).sub measurable_const)
  | jeffreys =>
      change Measurable fun M : Matrix ι ι ℝ ↦ spectralDivergence .jeffreys M
      simp_rw [spectralDivergence_jeffreys, jeffreysDiv_def, klDiv10_def, klDiv01_def]
      exact (measurable_const.mul ((htr.sub hlog).sub measurable_const)).add
        (measurable_const.mul ((hinv.add hlog).sub measurable_const))
  | bhattacharyya =>
      change Measurable fun M : Matrix ι ι ℝ ↦ spectralDivergence .bhattacharyya M
      simp_rw [spectralDivergence_bhattacharyya, bhattacharyyaDiv_def]
      have hmid : Measurable (fun M : Matrix ι ι ℝ ↦ ((1 / 2 : ℝ) • (1 + M)).det) := by
        refine (Continuous.matrix_det ?_).measurable
        exact continuous_matrix_smul_real_aux.comp
          (continuous_const.prodMk
            (continuous_matrix_add_aux.comp (continuous_const.prodMk continuous_id)))
      exact measurable_const.mul
        (Real.measurable_log.comp (hmid.div (Real.continuous_sqrt.measurable.comp hdet)))

end SampleCovariance

/-! ### 2. Conditional Parametric Bootstrap Probability Law -/

section BootstrapLaw

/-- Law of a single conditional parametric bootstrap replicate: independent reference sample of
size `n₀` and tracking sample of size `k` drawn i.i.d. from `N_p(0, S₀)`
(`\label{sec:bootstrap}`). -/
def bootstrapReplicateLaw {p : ℕ} (S₀ : Matrix (Fin p) (Fin p) ℝ) (n₀ k : ℕ) :
    Measure ((Fin n₀ → EuclideanSpace ℝ (Fin p)) × (Fin k → EuclideanSpace ℝ (Fin p))) :=
  (Measure.pi fun _ : Fin n₀ ↦ multivariateGaussian 0 S₀).prod
    (Measure.pi fun _ : Fin k ↦ multivariateGaussian 0 S₀)

/-- Unfolding lemma for `bootstrapReplicateLaw`. -/
theorem bootstrapReplicateLaw_def {p : ℕ} (S₀ : Matrix (Fin p) (Fin p) ℝ) (n₀ k : ℕ) :
    bootstrapReplicateLaw S₀ n₀ k =
      (Measure.pi fun _ : Fin n₀ ↦ multivariateGaussian 0 S₀).prod
        (Measure.pi fun _ : Fin k ↦ multivariateGaussian 0 S₀) :=
  rfl

/-- `bootstrapReplicateLaw S₀ n₀ k` is a probability measure. -/
instance instIsProbabilityMeasureBootstrapReplicateLaw {p : ℕ}
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (n₀ k : ℕ) :
    IsProbabilityMeasure (bootstrapReplicateLaw S₀ n₀ k) := by
  rw [bootstrapReplicateLaw_def]
  infer_instance

/-- Joint conditional parametric bootstrap probability law over `B` independent replicates
`(X^{*(0)}_b, Y^*_b)` (`b = 1, ..., B`). -/
def bootstrapJointLaw {p : ℕ} (S₀ : Matrix (Fin p) (Fin p) ℝ) (n₀ k B : ℕ) :
    Measure (Fin B → (Fin n₀ → EuclideanSpace ℝ (Fin p)) ×
      (Fin k → EuclideanSpace ℝ (Fin p))) :=
  Measure.pi fun _ : Fin B ↦ bootstrapReplicateLaw S₀ n₀ k

/-- Unfolding lemma for `bootstrapJointLaw`. -/
theorem bootstrapJointLaw_def {p : ℕ} (S₀ : Matrix (Fin p) (Fin p) ℝ) (n₀ k B : ℕ) :
    bootstrapJointLaw S₀ n₀ k B = Measure.pi fun _ : Fin B ↦ bootstrapReplicateLaw S₀ n₀ k :=
  rfl

/-- `bootstrapJointLaw S₀ n₀ k B` is a probability measure. -/
instance instIsProbabilityMeasureBootstrapJointLaw {p : ℕ}
    (S₀ : Matrix (Fin p) (Fin p) ℝ) (n₀ k B : ℕ) :
    IsProbabilityMeasure (bootstrapJointLaw S₀ n₀ k B) := by
  rw [bootstrapJointLaw_def]
  infer_instance

/-- The `B` bootstrap replicates `b ↦ ω b` are mutually independent under `bootstrapJointLaw`. -/
theorem iIndepFun_bootstrapReplicates {p : ℕ} (S₀ : Matrix (Fin p) (Fin p) ℝ) (n₀ k B : ℕ) :
    iIndepFun
      (fun (b : Fin B)
        (ω : Fin B → (Fin n₀ → EuclideanSpace ℝ (Fin p)) ×
          (Fin k → EuclideanSpace ℝ (Fin p))) ↦ ω b)
      (bootstrapJointLaw S₀ n₀ k B) := by
  rw [bootstrapJointLaw_def]
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-! ### 3. Bootstrap Statistics, Critical Values, and Alert Indicator -/

/-- Bootstrap relative covariance matrix `R̂_b^*(k) = (Σ̂_{0,b}^{*(ρ)})⁻¹/² Σ̂_{t,b}^{*(ρ)}
(Σ̂_{0,b}^{*(ρ)})⁻¹/²` for shrinkage weight `ρ` (`\label{sec:bootstrap}`). -/
def bootstrapRelativeCov {p n₀ k : ℕ} (ρ : ℝ)
    (Xstar : Fin n₀ → EuclideanSpace ℝ (Fin p))
    (Ystar : Fin k → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  relativeCov (shrinkageCov ρ (sampleCovOfSample Xstar))
    (shrinkageCov ρ (sampleCovOfSample Ystar))

/-- Unfolding lemma for `bootstrapRelativeCov`. -/
theorem bootstrapRelativeCov_def {p n₀ k : ℕ} (ρ : ℝ)
    (Xstar : Fin n₀ → EuclideanSpace ℝ (Fin p))
    (Ystar : Fin k → EuclideanSpace ℝ (Fin p)) :
    bootstrapRelativeCov ρ Xstar Ystar =
      relativeCov (shrinkageCov ρ (sampleCovOfSample Xstar))
        (shrinkageCov ρ (sampleCovOfSample Ystar)) :=
  rfl

/-- At shrinkage weight `ρ = 0`, `bootstrapRelativeCov` reduces to the unshrunk relative sample
covariance. -/
@[simp, grind =]
theorem bootstrapRelativeCov_zero {p n₀ k : ℕ}
    (Xstar : Fin n₀ → EuclideanSpace ℝ (Fin p))
    (Ystar : Fin k → EuclideanSpace ℝ (Fin p)) :
    bootstrapRelativeCov 0 Xstar Ystar =
      relativeCov (sampleCovOfSample Xstar) (sampleCovOfSample Ystar) := by
  rw [bootstrapRelativeCov_def, shrinkageCov_zero, shrinkageCov_zero]

/-- Borel measurability of `bootstrapRelativeCov ρ` on replicate sample pairs `(Xstar, Ystar)`. -/
theorem measurable_bootstrapRelativeCov {p n₀ k : ℕ} (ρ : ℝ) :
    Measurable (fun q : (Fin n₀ → EuclideanSpace ℝ (Fin p)) ×
      (Fin k → EuclideanSpace ℝ (Fin p)) ↦ bootstrapRelativeCov ρ q.1 q.2) := by
  let Ω := (Fin n₀ → EuclideanSpace ℝ (Fin p)) × (Fin k → EuclideanSpace ℝ (Fin p))
  have h1 : Measurable (fun q : Ω ↦ sampleCovOfSample q.1) :=
    measurable_sampleCovOfSample.comp measurable_fst
  have h2 : Measurable (fun q : Ω ↦ sampleCovOfSample q.2) :=
    measurable_sampleCovOfSample.comp measurable_snd
  have h3 : Measurable (fun q : Ω ↦
      (shrinkageCov ρ (sampleCovOfSample q.1), shrinkageCov ρ (sampleCovOfSample q.2))) :=
    ((measurable_shrinkageCov_aux ρ).comp h1).prodMk ((measurable_shrinkageCov_aux ρ).comp h2)
  simpa only [Function.comp_def, bootstrapRelativeCov_def] using measurable_relativeCov_aux.comp h3

/-- Bootstrap monitoring statistic `T_b^*(D; k) = k * D(R̂_b^*(k))` (`\label{sec:bootstrap}`). -/
def bootstrapStat {p n₀ k : ℕ} (d : DivergenceKind) (ρ : ℝ)
    (Xstar : Fin n₀ → EuclideanSpace ℝ (Fin p))
    (Ystar : Fin k → EuclideanSpace ℝ (Fin p)) : ℝ :=
  monitoringStat d k (bootstrapRelativeCov ρ Xstar Ystar)

/-- Unfolding lemma for `bootstrapStat`. -/
theorem bootstrapStat_def {p n₀ k : ℕ} (d : DivergenceKind) (ρ : ℝ)
    (Xstar : Fin n₀ → EuclideanSpace ℝ (Fin p))
    (Ystar : Fin k → EuclideanSpace ℝ (Fin p)) :
    bootstrapStat d ρ Xstar Ystar = monitoringStat d k (bootstrapRelativeCov ρ Xstar Ystar) :=
  rfl

/-- Borel measurability of `bootstrapStat d ρ` on replicate sample pairs `(Xstar, Ystar)`. -/
theorem measurable_bootstrapStat {p n₀ k : ℕ} (d : DivergenceKind) (ρ : ℝ) :
    Measurable (fun q : (Fin n₀ → EuclideanSpace ℝ (Fin p)) ×
      (Fin k → EuclideanSpace ℝ (Fin p)) ↦ bootstrapStat d ρ q.1 q.2) := by
  have hdiv : Measurable (fun q : (Fin n₀ → EuclideanSpace ℝ (Fin p)) ×
      (Fin k → EuclideanSpace ℝ (Fin p)) ↦
      spectralDivergence d (bootstrapRelativeCov ρ q.1 q.2)) := by
    simpa only [Function.comp_def] using
      (measurable_spectralDivergence_aux d).comp (measurable_bootstrapRelativeCov ρ)
  simp_rw [bootstrapStat_def, monitoringStat_def]
  exact measurable_const.mul hdiv

/-- The `B` bootstrap statistics `b ↦ bootstrapStat d ρ (ω b).1 (ω b).2` are mutually independent
under `bootstrapJointLaw S₀ n₀ k B`. -/
theorem iIndepFun_bootstrapStat {p n₀ k B : ℕ} (S₀ : Matrix (Fin p) (Fin p) ℝ)
    (d : DivergenceKind) (ρ : ℝ) :
    iIndepFun
      (fun (b : Fin B)
        (ω : Fin B → (Fin n₀ → EuclideanSpace ℝ (Fin p)) ×
          (Fin k → EuclideanSpace ℝ (Fin p))) ↦ bootstrapStat d ρ (ω b).1 (ω b).2)
      (bootstrapJointLaw S₀ n₀ k B) := by
  rw [bootstrapJointLaw_def]
  exact ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_bootstrapStat d ρ).aemeasurable

/-- **Conditional parametric bootstrap critical value** (`\label{eq:boot-crit}`):
$c_{k,\alpha_k}^*(D) = \inf\left\{x : \frac{1}{B}\sum_{b=1}^B \mathbf{1}\{T_b^*(D;k) \le x\} \ge
1 - \alpha_k\right\}$. -/
def bootstrapCriticalValue {B : ℕ} [NeZero B] (Tstar : Fin B → ℝ) (α : ℝ) : ℝ :=
  sInf {x : ℝ | 1 - α ≤ empiricalCdfOfFintype Tstar x}

/-- Explicit indicator-average unfolding of `bootstrapCriticalValue` (`\label{eq:boot-crit}`). -/
theorem bootstrapCriticalValue_def {B : ℕ} [NeZero B] (Tstar : Fin B → ℝ) (α : ℝ) :
    bootstrapCriticalValue Tstar α =
      sInf {x : ℝ | 1 - α ≤ ((B : ℕ) : ℝ)⁻¹ *
        ∑ b : Fin B, (Set.Iic x).indicator (1 : ℝ → ℝ) (Tstar b)} := by
  simp only [bootstrapCriticalValue, empiricalCdfOfFintype_apply, Fintype.card_fin]

/-- Exact identification of `bootstrapCriticalValue Tstar α` with the quantile of the empirical
bootstrap measure at level `1 - α`. -/
theorem bootstrapCriticalValue_eq_quantile {B : ℕ} [NeZero B] (Tstar : Fin B → ℝ) (α : ℝ) :
    bootstrapCriticalValue Tstar α =
      (TauCeti.Probability.empiricalMeasureOfFintype Tstar : Measure ℝ).quantile (1 - α) := by
  rw [bootstrapCriticalValue, Measure.quantile_def, empiricalCdfOfFintype_def]

/-- **Galois characterization of `bootstrapCriticalValue`**: for `0 < α < 1`,
`c_{k,α}^*(D) ≤ x` holds if and only if the empirical bootstrap CDF at `x` is at least `1 - α`. -/
theorem bootstrapCriticalValue_le_iff {B : ℕ} [NeZero B] (Tstar : Fin B → ℝ) {α x : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    bootstrapCriticalValue Tstar α ≤ x ↔ 1 - α ≤ empiricalCdfOfFintype Tstar x := by
  rw [bootstrapCriticalValue_eq_quantile,
    Measure.quantile_le_iff _ (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1),
    empiricalCdfOfFintype_def]

/-- Strict lower bound characterization of `bootstrapCriticalValue`: for `0 < α < 1`,
`x < c_{k,α}^*(D)` holds if and only if `empiricalCdfOfFintype Tstar x < 1 - α`. -/
theorem lt_bootstrapCriticalValue_iff {B : ℕ} [NeZero B] (Tstar : Fin B → ℝ) {α x : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    x < bootstrapCriticalValue Tstar α ↔ empiricalCdfOfFintype Tstar x < 1 - α := by
  rw [← not_le, bootstrapCriticalValue_le_iff Tstar h0 h1, not_le]

/-- Empirical coverage at `bootstrapCriticalValue`: for `0 < α`, at least a `1 - α` fraction of the
bootstrap statistics lie at or below `bootstrapCriticalValue Tstar α`. -/
theorem le_empiricalCdfOfFintype_bootstrapCriticalValue {B : ℕ} [NeZero B] (Tstar : Fin B → ℝ)
    {α : ℝ} (h0 : 0 < α) :
    1 - α ≤ empiricalCdfOfFintype Tstar (bootstrapCriticalValue Tstar α) := by
  rw [bootstrapCriticalValue_eq_quantile, empiricalCdfOfFintype_def]
  exact Measure.le_cdf_quantile _ (by linarith : 1 - α < 1)

private lemma empiricalCdfOfFintype_sup_eq_one {B : ℕ} [NeZero B] (Tstar : Fin B → ℝ) :
    (empiricalCdfOfFintype Tstar : ℝ → ℝ) (Finset.univ.sup' Finset.univ_nonempty Tstar) = 1 := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty Tstar
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hsum : ∑ b : Fin B, (Set.Iic M).indicator (1 : ℝ → ℝ) (Tstar b) = (B : ℝ) := by
    have hterm : ∀ b ∈ Finset.univ, (Set.Iic M).indicator (1 : ℝ → ℝ) (Tstar b) = 1 :=
      fun b _ ↦ Set.indicator_of_mem (Finset.le_sup' Tstar (Finset.mem_univ b)) _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsum, inv_mul_cancel₀ hB.ne']

/-- Nonnegativity of `bootstrapCriticalValue` when all bootstrap statistics are nonnegative and
`0 ≤ α < 1`. -/
theorem bootstrapCriticalValue_nonneg {B : ℕ} [NeZero B] {Tstar : Fin B → ℝ}
    (hnn : ∀ b, 0 ≤ Tstar b) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    0 ≤ bootstrapCriticalValue Tstar α := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty Tstar
  have hmemM : M ∈ {x : ℝ | 1 - α ≤ empiricalCdfOfFintype Tstar x} := by
    change 1 - α ≤ (empiricalCdfOfFintype Tstar : ℝ → ℝ) M
    rw [empiricalCdfOfFintype_sup_eq_one Tstar]
    linarith
  refine le_csInf ⟨M, hmemM⟩ fun x hx ↦ ?_
  by_contra hx_neg
  have hx_lt : x < 0 := not_le.mp hx_neg
  have hcdf0 : (empiricalCdfOfFintype Tstar : ℝ → ℝ) x = 0 := by
    rw [empiricalCdfOfFintype_apply]
    have hsum0 : ∑ b : Fin B, (Set.Iic x).indicator (1 : ℝ → ℝ) (Tstar b) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : Tstar b ∉ Set.Iic x := by
        simp only [Set.mem_Iic, not_le]
        exact hx_lt.trans_le (hnn b)
      exact Set.indicator_of_notMem hnot _
    rw [hsum0, mul_zero]
  have hx' : 1 - α ≤ (empiricalCdfOfFintype Tstar : ℝ → ℝ) x := hx
  linarith

/-- Upper bound by the maximum bootstrap statistic: for `0 ≤ α < 1`,
`bootstrapCriticalValue Tstar α ≤ Finset.univ.sup' Finset.univ_nonempty Tstar`. -/
theorem bootstrapCriticalValue_le_sup {B : ℕ} [NeZero B] (Tstar : Fin B → ℝ) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1) :
    bootstrapCriticalValue Tstar α ≤ Finset.univ.sup' Finset.univ_nonempty Tstar := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty Tstar
  have hmem : M ∈ {x : ℝ | 1 - α ≤ empiricalCdfOfFintype Tstar x} := by
    change 1 - α ≤ (empiricalCdfOfFintype Tstar : ℝ → ℝ) M
    rw [empiricalCdfOfFintype_sup_eq_one Tstar]
    linarith
  have hbdd : BddBelow {x : ℝ | 1 - α ≤ empiricalCdfOfFintype Tstar x} := by
    simpa only [empiricalCdfOfFintype_def] using
      Measure.bddBelow_setOf_le_cdf
        (TauCeti.Probability.empiricalMeasureOfFintype Tstar : Measure ℝ) (by linarith : 0 < 1 - α)
  exact csInf_le hbdd hmem

/-- Borel measurability of the bootstrap critical value `ω ↦ bootstrapCriticalValue (Tstar · ω) α`
when `0 < α < 1` and each `Tstar b` is measurable. -/
theorem measurable_bootstrapCriticalValue {Ω : Type*} [MeasurableSpace Ω] {B : ℕ} [NeZero B]
    {Tstar : Fin B → Ω → ℝ} (hT : ∀ b, Measurable (Tstar b)) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Measurable (fun ω ↦ bootstrapCriticalValue (fun b ↦ Tstar b ω) α) := by
  refine measurable_of_Iic fun x ↦ ?_
  have hset : {ω | bootstrapCriticalValue (fun b ↦ Tstar b ω) α ≤ x} =
      {ω | 1 - α ≤ empiricalCdfOfFintype (fun b ↦ Tstar b ω) x} := by
    ext ω
    exact bootstrapCriticalValue_le_iff _ h0 h1
  change MeasurableSet {ω | bootstrapCriticalValue (fun b ↦ Tstar b ω) α ≤ x}
  rw [hset]
  have hmeas_cdf : Measurable (fun ω ↦ (empiricalCdfOfFintype (fun b ↦ Tstar b ω) : ℝ → ℝ) x) :=
    (measurable_empiricalCdfOfFintype_apply x).comp (measurable_pi_iff.mpr hT)
  exact measurableSet_le measurable_const hmeas_cdf

/-- Borel measurability of the conditional parametric bootstrap critical value
`ω ↦ bootstrapCriticalValue (fun b ↦ bootstrapStat d ρ (ω b).1 (ω b).2) α` on the `B`-replicate
sample space when `0 < α < 1`. -/
theorem measurable_bootstrapCriticalValue_bootstrapStat {p n₀ k B : ℕ} [NeZero B]
    (d : DivergenceKind) (ρ : ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Measurable (fun ω : Fin B → (Fin n₀ → EuclideanSpace ℝ (Fin p)) ×
      (Fin k → EuclideanSpace ℝ (Fin p)) ↦
      bootstrapCriticalValue (fun b ↦ bootstrapStat d ρ (ω b).1 (ω b).2) α) :=
  measurable_bootstrapCriticalValue
    (fun b ↦ (measurable_bootstrapStat d ρ).comp (measurable_pi_apply b)) h0 h1

/-- **Online monitoring alert rule** (`\label{eq:alert}`):
$\delta_t(D; k) = \mathbf{1}\{T_t(D; k) > c_{k, \alpha_k}^*(D)\}$. -/
def alertIndicator (T c : ℝ) : ℝ :=
  if c < T then 1 else 0

/-- Unfolding lemma for `alertIndicator`. -/
theorem alertIndicator_def (T c : ℝ) :
    alertIndicator T c = if c < T then 1 else 0 :=
  rfl

@[simp, grind =]
theorem alertIndicator_eq_one_iff (T c : ℝ) : alertIndicator T c = 1 ↔ c < T := by
  rw [alertIndicator_def]
  split_ifs with h
  · simp [h]
  · simp [h]

@[simp, grind =]
theorem alertIndicator_eq_zero_iff (T c : ℝ) : alertIndicator T c = 0 ↔ T ≤ c := by
  rw [alertIndicator_def]
  split_ifs with h
  · exact ⟨fun h0 ↦ by norm_num at h0, fun hle ↦ absurd h hle.not_gt⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

/-- Nonnegativity of `alertIndicator T c`. -/
theorem alertIndicator_nonneg (T c : ℝ) : 0 ≤ alertIndicator T c := by
  rw [alertIndicator_def]
  split_ifs <;> norm_num

/-- Upper bound `alertIndicator T c ≤ 1`. -/
theorem alertIndicator_le_one (T c : ℝ) : alertIndicator T c ≤ 1 := by
  rw [alertIndicator_def]
  split_ifs <;> norm_num

/-- Event identification `{ω | alertIndicator (T ω) (c ω) = 1} = {ω | c ω < T ω}`. -/
theorem setOf_alertIndicator_eq_one {Ω : Type*} (T c : Ω → ℝ) :
    {ω | alertIndicator (T ω) (c ω) = 1} = {ω | c ω < T ω} := by
  ext ω
  exact alertIndicator_eq_one_iff (T ω) (c ω)

/-- Measurability of the alert indicator `ω ↦ alertIndicator (T ω) (c ω)`. -/
theorem measurable_alertIndicator {Ω : Type*} [MeasurableSpace Ω] {T c : Ω → ℝ}
    (hT : Measurable T) (hc : Measurable c) :
    Measurable (fun ω ↦ alertIndicator (T ω) (c ω)) := by
  have heq : (fun ω ↦ alertIndicator (T ω) (c ω)) =
      {ω | c ω < T ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : c ω < T ω
    · simp [alertIndicator_def, h]
    · simp [alertIndicator_def, h]
  rw [heq]
  exact measurable_const.indicator (measurableSet_lt hc hT)

end BootstrapLaw

end Papers.arxiv_2609_14506

end
