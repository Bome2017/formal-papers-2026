module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Fang, Wei Feng, Yanmin Wang, Yunfei
   Chen, Baoquan Ren, Ning Ge, Shi Jin, "Joint Task Orchestration and Resource Optimization for
   SC3 Closed Loop in 6G Networks", arXiv:2603.23217 (v1), https://arxiv.org/abs/2603.23217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Closed-Loop System, Channel, and Control-Cost Model

Formalization of the $\mathbf{SC}^3$ closed-loop system model from Section II and the zero
input-cost discrete-time algebraic Riccati equation (DARE) simplification from Section IV of Fang
et al., "Joint Task Orchestration and Resource Optimization for $\mathbf{SC}^3$ Closed Loop in
6G Networks" (`arXiv:2603.23217v1`).

## Main declarations

- **LTI plant, trajectory, LQR cost, and intrinsic entropy**: `LtiPlant`, `ltiTrajectory`,
  `ltiTrajectory_zero_noise_eq_controlTrajectory`, `lqrAvgCost`, `lqrAvgCost_nonneg`,
  `intrinsicEntropy`, `intrinsicEntropy_diagonal`, `intrinsicEntropy_diagonal_of_ne_zero`.
- **Differential entropy power**: `diffEntropyPower`, `diffEntropyPower_pos`,
  `diffEntropyPower_isotropicGaussianPDF`.
- **DARE and zero input-cost reduction**: `riccatiGainMat`, `IsPaperDARE`,
  `isPaperDARE_iff_riccatiStep`, `dare_zero_inputCost_eq`, `isPaperDARE_zero_inputCost_self`.
- **Sensors, actuators, effective sensor set, and composite channel**: `ClosedLoopSensor`,
  `ClosedLoopActuator`, `AirToGroundChannel`, `effectiveSensors`, `mem_effectiveSensors_iff`,
  `airToGroundSlantDist`, `elevation_mem_Ioc`, `airToGroundElevationDeg`,
  `airToGroundPathLossDB`, `airToGroundBeta`, `airToGroundBeta_eq`, `airToGroundBeta_pos`,
  `compositeChannelGain`, `normSq_compositeChannelGain`, `properComplexGaussian`,
  `instIsProbabilityMeasureProperComplexGaussian`, `integral_norm_sq_properComplexGaussian`.
- **Cycle rates, CNER, and LQR lower bound**: `ulRateCap`, `dlRateCap`, `compCycleTime`,
  `cnerValue`, `lqrCostBound`, `lqrCostBound_gt_tr`, `lqrCostBound_antitoneOn`,
  `plantLqrCostBound`.
- **Benchmark instantiations**: `threeDimBenchmarkPlant`, `zeroInputCostBenchmarkPlant`,
  `urbanAirToGroundChannel`, `benchmarkSensor`, `benchmarkActuator`,
  `zeroInputCostBenchmark_sanity`.

## Source correspondence

- Section II, `\eqref{sta_elv}`: `LtiPlant`, `ltiTrajectory`.
- Section II, LQR cost and intrinsic entropy: `lqrAvgCost`, `intrinsicEntropy`.
- Section II, `\eqref{1}`, `\eqref{2}`, `\eqref{4}`: `ClosedLoopSensor`, `ClosedLoopActuator`,
  `effectiveSensors`.
- Section II, `\eqref{5}`--`\eqref{6}`: `AirToGroundChannel`, `airToGroundSlantDist`,
  `airToGroundElevationDeg`, `airToGroundPathLossDB`, `airToGroundBeta`, `compositeChannelGain`,
  `properComplexGaussian`.
- Section II, `\eqref{8}`, `\eqref{12}`, `\eqref{eq:cner_definition}`: `ulRateCap`, `dlRateCap`,
  `compCycleTime`, `cnerValue`.
- Section II, `\eqref{13}`, differential entropy power, `\eqref{17}`, `\eqref{18}`:
  `diffEntropyPower`, `riccatiGainMat`, `IsPaperDARE`, `lqrCostBound`.
- Section IV, $\mathbf{R}_k = \mathbf{0}$ DARE simplification: `dare_zero_inputCost_eq`,
  `isPaperDARE_zero_inputCost_self`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2603_23217

/-! ### LTI plant, stochastic trajectory, LQR cost, and intrinsic entropy -/

section LtiAndLqr

/-- Discrete-time LTI plant parameters `(A, B, Q, R, noiseCov)` for a closed-loop control task
with state dimension `n` and input dimension `m`, carrying positive semidefiniteness of the
state cost `Q`, input cost `R`, and system-noise covariance `noiseCov`. -/
@[ext]
structure LtiPlant (n m : ℕ) where
  /-- State transition matrix. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- State quadratic weighting matrix. -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Control input quadratic weighting matrix. -/
  R : Matrix (Fin m) (Fin m) ℝ
  /-- Additive system-noise covariance matrix. -/
  noiseCov : Matrix (Fin n) (Fin n) ℝ
  /-- Positive semidefiniteness of the state weighting matrix. -/
  hQ : Q.PosSemidef
  /-- Positive semidefiniteness of the input weighting matrix. -/
  hR : R.PosSemidef
  /-- Positive semidefiniteness of the system-noise covariance matrix. -/
  hSigma : noiseCov.PosSemidef

/-- Discrete-time noisy LTI state trajectory starting at `x₀` under state matrix `A`, input
matrix `B`, control sequence `u`, and disturbance sequence `v`:
`x (i + 1) = A *ᵥ x i + B *ᵥ u i + v i`. -/
def ltiTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | i + 1 => A *ᵥ ltiTrajectory A B x₀ u v i + B *ᵥ u i + v i

/-- Structural recursion characterization of `ltiTrajectory`. -/
theorem ltiTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ) :
    ltiTrajectory A B x₀ u v = Nat.rec x₀ (fun i xi ↦ A *ᵥ xi + B *ᵥ u i + v i) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => simp only [ltiTrajectory, ih]

/-- At time step `0`, `ltiTrajectory` equals the initial state `x₀`. -/
@[simp, grind =]
lemma ltiTrajectory_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ) :
    ltiTrajectory A B x₀ u v 0 = x₀ := rfl

/-- One-step recursion for `ltiTrajectory`. -/
@[simp, grind =]
lemma ltiTrajectory_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ) (i : ℕ) :
    ltiTrajectory A B x₀ u v (i + 1) =
      A *ᵥ ltiTrajectory A B x₀ u v i + B *ᵥ u i + v i := rfl

/-- Under zero disturbance (`v = 0`), `ltiTrajectory` coincides with the deterministic
`Matrix.controlTrajectory`. -/
theorem ltiTrajectory_zero_noise_eq_controlTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    ltiTrajectory A B x₀ u 0 = Matrix.controlTrajectory A B x₀ u := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => simp [ih]

/-- Long-term average LQR control cost along random state and input processes `x` and `u` under
measure `P`. -/
noncomputable def lqrAvgCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : Ω → ℕ → Fin n → ℝ) (u : Ω → ℕ → Fin m → ℝ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ ∫ ω, ((N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
    (x ω i ⬝ᵥ (Q *ᵥ x ω i) + u ω i ⬝ᵥ (R *ᵥ u ω i))) ∂P) atTop

/-- Definitional formula for `lqrAvgCost`. -/
theorem lqrAvgCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : Ω → ℕ → Fin n → ℝ) (u : Ω → ℕ → Fin m → ℝ) :
    lqrAvgCost P Q R x u =
      Filter.limsup (fun N : ℕ ↦ ∫ ω, ((N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
        (x ω i ⬝ᵥ (Q *ᵥ x ω i) + u ω i ⬝ᵥ (R *ᵥ u ω i))) ∂P) atTop := rfl

/-- Nonnegativity of `lqrAvgCost` when `Q` and `R` are positive semidefinite, under explicit
integrability and `limsup` upper-boundedness guards. -/
theorem lqrAvgCost_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {x : Ω → ℕ → Fin n → ℝ} {u : Ω → ℕ → Fin m → ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hInt : ∀ N : ℕ, Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
      (x ω i ⬝ᵥ (Q *ᵥ x ω i) + u ω i ⬝ᵥ (R *ᵥ u ω i))) P)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ ↦ ∫ ω, ((N : ℝ)⁻¹ *
      ∑ i ∈ Finset.Icc 1 N, (x ω i ⬝ᵥ (Q *ᵥ x ω i) + u ω i ⬝ᵥ (R *ᵥ u ω i))) ∂P)) :
    0 ≤ lqrAvgCost P Q R x u := by
  rw [lqrAvgCost_def]
  refine Filter.le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun N ↦ ?_))
    hbdd
  rw [integral_eq_lintegral_of_nonneg_ae _ (hInt N).aestronglyMeasurable]
  · exact ENNReal.toReal_nonneg
  · filter_upwards with ω
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x ω i))
      (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u ω i))

/-- Intrinsic entropy rate `log_2 |det A|` measuring the instability of state matrix `A`. -/
noncomputable def intrinsicEntropy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.logb 2 |A.det|

/-- Definitional formula for `intrinsicEntropy`. -/
theorem intrinsicEntropy_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    intrinsicEntropy A = Real.logb 2 |A.det| := rfl

/-- Evaluation of `intrinsicEntropy`. -/
@[simp, grind =]
lemma intrinsicEntropy_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    intrinsicEntropy A = Real.logb 2 |A.det| := rfl

/-- Intrinsic entropy of a diagonal matrix equals `log_2 |∏ i, d i|`. -/
theorem intrinsicEntropy_diagonal {n : ℕ} (d : Fin n → ℝ) :
    intrinsicEntropy (Matrix.diagonal d) = Real.logb 2 |∏ i : Fin n, d i| := by
  rw [intrinsicEntropy_def, Matrix.det_diagonal]

/-- For a diagonal matrix with all diagonal entries nonzero, `intrinsicEntropy` splits as the sum
`∑ i, log_2 |d i|`. -/
theorem intrinsicEntropy_diagonal_of_ne_zero {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    intrinsicEntropy (Matrix.diagonal d) = ∑ i : Fin n, Real.logb 2 |d i| := by
  rw [intrinsicEntropy_diagonal, Finset.abs_prod, ← Real.log_div_log,
    Real.log_prod fun i _ ↦ abs_ne_zero.mpr (hd i), Finset.sum_div]
  simp only [Real.log_div_log]

end LtiAndLqr

/-! ### Differential entropy power -/

section EntropyPower

/-- Differential entropy power `N(g) = (2πe)⁻¹ * shannonEntropyPower g` of a density `g` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def diffEntropyPower {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (2 * Real.pi * Real.exp 1)⁻¹ * InformationTheory.shannonEntropyPower g

/-- Definitional formula for `diffEntropyPower`. -/
theorem diffEntropyPower_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    diffEntropyPower g = (2 * Real.pi * Real.exp 1)⁻¹ * InformationTheory.shannonEntropyPower g :=
  rfl

/-- Evaluation of `diffEntropyPower`. -/
@[simp, grind =]
lemma diffEntropyPower_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    diffEntropyPower g = (2 * Real.pi * Real.exp 1)⁻¹ * InformationTheory.shannonEntropyPower g :=
  rfl

/-- Positivity of `diffEntropyPower` in strictly positive dimension `0 < n`. -/
theorem diffEntropyPower_pos {n : ℕ} (hn : 0 < n) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 < diffEntropyPower g := by
  rw [diffEntropyPower_def]
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  exact mul_pos (inv_pos.mpr (by positivity)) (InformationTheory.shannonEntropyPower_pos hdim g)

/-- For an isotropic centered Gaussian density with per-coordinate variance `σ > 0` in dimension
`n > 0`, `diffEntropyPower` equals `σ`. -/
theorem diffEntropyPower_isotropicGaussianPDF {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    diffEntropyPower (InformationTheory.isotropicGaussianPDF σ : EuclideanSpace ℝ (Fin n) → ℝ) =
      σ := by
  rw [diffEntropyPower_def]
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  rw [InformationTheory.shannonEntropyPower_isotropicGaussianPDF hσ hdim]
  field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']

end EntropyPower

/-! ### Discrete-time algebraic Riccati equation and zero input-cost simplification -/

section RiccatiEquations

/-- Riccati gain matrix `S * B * (R + Bᵀ * S * B)⁻¹ * Bᵀ * S`. -/
noncomputable def riccatiGainMat {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S * B * (Matrix.lqrControlHessian B R S)⁻¹ * Bᵀ * S

/-- Definitional formula for `riccatiGainMat`. -/
theorem riccatiGainMat_def {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    riccatiGainMat B R S = S * B * (Matrix.lqrControlHessian B R S)⁻¹ * Bᵀ * S := rfl

/-- Entrywise evaluation of `riccatiGainMat`. -/
@[simp, grind =]
lemma riccatiGainMat_apply {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    riccatiGainMat B R S i j = (S * B * (Matrix.lqrControlHessian B R S)⁻¹ * Bᵀ * S) i j := rfl

/-- Coupled discrete-time algebraic Riccati system `S = Q + Aᵀ * (S - M) * A` and
`M = S * B * (R + Bᵀ * S * B)⁻¹ * Bᵀ * S`. -/
def IsPaperDARE {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (S M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S = Q + Aᵀ * (S - M) * A ∧ M = riccatiGainMat B R S

/-- Definitional unfolding of `IsPaperDARE`. -/
theorem isPaperDARE_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (S M : Matrix (Fin n) (Fin n) ℝ) :
    IsPaperDARE A B Q R S M =
      (S = Q + Aᵀ * (S - M) * A ∧ M = riccatiGainMat B R S) := rfl

/-- Characterization of `IsPaperDARE`. -/
@[simp, grind =]
lemma isPaperDARE_iff {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {S M : Matrix (Fin n) (Fin n) ℝ} :
    IsPaperDARE A B Q R S M ↔ S = Q + Aᵀ * (S - M) * A ∧ M = riccatiGainMat B R S :=
  Iff.rfl

/-- Equivalence between `IsPaperDARE` and fixed-point form `S = Matrix.riccatiStep A B Q R S`
paired with `M = riccatiGainMat B R S`. -/
theorem isPaperDARE_iff_riccatiStep {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {S M : Matrix (Fin n) (Fin n) ℝ} :
    IsPaperDARE A B Q R S M ↔
      S = Matrix.riccatiStep A B Q R S ∧ M = riccatiGainMat B R S := by
  rw [isPaperDARE_iff, Matrix.riccatiStep_def]
  constructor
  · rintro ⟨hS, hM⟩
    refine ⟨?_, hM⟩
    rw [hM, riccatiGainMat_def] at hS
    calc
      S = Q + Aᵀ * (S - S * B * (Matrix.lqrControlHessian B R S)⁻¹ * Bᵀ * S) * A := hS
      _ = Q + Aᵀ * S * A -
            Aᵀ * S * B * (Matrix.lqrControlHessian B R S)⁻¹ * (Bᵀ * S * A) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
  · rintro ⟨hS, hM⟩
    refine ⟨?_, hM⟩
    rw [hM, riccatiGainMat_def]
    calc
      S = Q + Aᵀ * S * A -
            Aᵀ * S * B * (Matrix.lqrControlHessian B R S)⁻¹ * (Bᵀ * S * A) := hS
      _ = Q + Aᵀ * (S - S * B * (Matrix.lqrControlHessian B R S)⁻¹ * Bᵀ * S) * A := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel

private lemma isUnit_transpose_mul_mul {n : ℕ} {B S : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (hS : IsUnit S) : IsUnit (Bᵀ * S * B) := by
  have hBt : IsUnit Bᵀ := (Matrix.isUnit_iff_isUnit_det Bᵀ).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det B).mp hB)
  exact (hBt.mul hS).mul hB

private lemma riccatiGainMat_zero_eq_self {n : ℕ} {B S : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (hS : IsUnit S) : riccatiGainMat B 0 S = S := by
  have hH : IsUnit (Bᵀ * S * B) := isUnit_transpose_mul_mul hB hS
  have hHess : Matrix.lqrControlHessian B 0 S = Bᵀ * S * B := by
    rw [Matrix.lqrControlHessian_def, zero_add]
  have hInv : (Bᵀ * S * B)⁻¹ * (Bᵀ * S * B) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  have hmul : riccatiGainMat B 0 S * B = S * B := by
    rw [riccatiGainMat_def, hHess]
    calc
      S * B * (Bᵀ * S * B)⁻¹ * Bᵀ * S * B
          = S * B * ((Bᵀ * S * B)⁻¹ * (Bᵀ * S * B)) := by simp only [Matrix.mul_assoc]
      _ = S * B * 1 := by rw [hInv]
      _ = S * B := Matrix.mul_one _
  calc
    riccatiGainMat B 0 S = riccatiGainMat B 0 S * B * B⁻¹ :=
      (Matrix.mul_nonsing_inv_cancel_right B _ ((Matrix.isUnit_iff_isUnit_det B).mp hB)).symm
    _ = S * B * B⁻¹ := by rw [hmul]
    _ = S := Matrix.mul_nonsing_inv_cancel_right B S ((Matrix.isUnit_iff_isUnit_det B).mp hB)

/-- Zero input-cost DARE simplification: when `R = 0`, `B` is square and invertible, and `S` is
invertible, any solution `(S, M)` of `IsPaperDARE A B Q 0 S M` satisfies invertibility of
`Bᵀ * S * B` and `S = M = Q`, independently of `A` and `B`. -/
theorem dare_zero_inputCost_eq {n : ℕ} {A B Q S M : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (hS : IsUnit S) (hDARE : IsPaperDARE A B Q 0 S M) :
    IsUnit (Bᵀ * S * B) ∧ M = S ∧ S = Q ∧ M = Q := by
  rcases isPaperDARE_iff.mp hDARE with ⟨hS_eq, hM_eq⟩
  have hM : M = S := hM_eq.trans (riccatiGainMat_zero_eq_self hB hS)
  have hSQ : S = Q := by
    simpa [hM, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero] using hS_eq
  exact ⟨isUnit_transpose_mul_mul hB hS, hM, hSQ, hM.trans hSQ⟩

/-- Whenever `B` and `Q` are square invertible matrices, `(S, M) = (Q, Q)` satisfies the zero
input-cost DARE `IsPaperDARE A B Q 0 Q Q`, and `Bᵀ * Q * B` is invertible. -/
theorem isPaperDARE_zero_inputCost_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {B Q : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B) (hQ : IsUnit Q) :
    IsPaperDARE A B Q 0 Q Q ∧ IsUnit (Bᵀ * Q * B) := by
  refine ⟨isPaperDARE_iff.mpr ⟨?_, (riccatiGainMat_zero_eq_self hB hQ).symm⟩,
    isUnit_transpose_mul_mul hB hQ⟩
  simp [sub_self]

end RiccatiEquations

/-! ### Sensors, actuators, effective sensor set, and composite channel -/

section NetworkAndChannel

/-- Sensor attributes `{q_s, r_s, h_s^u, p_{s,max}^u, D_s^s, γ_s, ρ_s}`. -/
@[ext]
structure ClosedLoopSensor where
  /-- Horizontal planar coordinates `(x, y)` in meters. -/
  pos : EuclideanSpace ℝ (Fin 2)
  /-- Sensing radius in meters. -/
  sensingRange : ℝ
  /-- Complex uplink channel gain to the EIH. -/
  ulGain : ℂ
  /-- Maximum uplink transmit power in watts. -/
  maxUlPower : ℝ
  /-- Sensing cycle data volume in bits per cycle. -/
  sensingCycleRate : ℝ
  /-- Computational complexity in CPU cycles per bit. -/
  compIntensity : ℝ
  /-- Information extraction ratio in `(0, 1]`. -/
  infoRatio : ℝ

/-- Actuator attributes `{q_k, h_k^d, A_k, B_k, Q_k, R_k, Σ_{v_k}}` for state dimension `n` and
control dimension `m`. -/
@[ext]
structure ClosedLoopActuator (n m : ℕ) where
  /-- Horizontal planar coordinates `(x, y)` in meters. -/
  pos : EuclideanSpace ℝ (Fin 2)
  /-- Complex downlink channel gain from the EIH. -/
  dlGain : ℂ
  /-- Controlled LTI plant parameters. -/
  plant : LtiPlant n m

/-- Air-to-ground path-loss, EIH geometry, and noise spectral density parameters. -/
@[ext]
structure AirToGroundChannel where
  /-- Horizontal planar coordinates of the airborne EIH in meters. -/
  eihPos : EuclideanSpace ℝ (Fin 2)
  /-- Altitude of the airborne EIH in meters. -/
  eihHeight : ℝ
  /-- Carrier frequency in hertz. -/
  carrierFreq : ℝ
  /-- Speed of light in meters per second. -/
  speedOfLight : ℝ
  /-- Excess LOS path-loss parameter in decibels. -/
  etaLos : ℝ
  /-- Excess NLOS path-loss parameter in decibels. -/
  etaNlos : ℝ
  /-- Environment sigmoid parameter `a`. -/
  envA : ℝ
  /-- Environment sigmoid parameter `b`. -/
  envB : ℝ
  /-- Noise power spectral density `N_0`. -/
  noisePsd : ℝ

/-- Effective sensor set of actuator `k`, consisting of all sensors `s` whose Euclidean distance to
actuator `k` does not exceed the sensing range of sensor `s`. -/
noncomputable def effectiveSensors {S K : ℕ} {n m : Fin K → ℕ}
    (sensors : Fin S → ClosedLoopSensor)
    (actuators : ∀ k : Fin K, ClosedLoopActuator (n k) (m k))
    (k : Fin K) : Finset (Fin S) :=
  Finset.univ.filter fun s ↦ ‖(sensors s).pos - (actuators k).pos‖ ≤ (sensors s).sensingRange

/-- Definitional formula for `effectiveSensors`. -/
theorem effectiveSensors_def {S K : ℕ} {n m : Fin K → ℕ}
    (sensors : Fin S → ClosedLoopSensor)
    (actuators : ∀ k : Fin K, ClosedLoopActuator (n k) (m k)) (k : Fin K) :
    effectiveSensors sensors actuators k =
      Finset.univ.filter fun s ↦ ‖(sensors s).pos - (actuators k).pos‖ ≤ (sensors s).sensingRange :=
  rfl

/-- Membership characterization for `effectiveSensors` in terms of Euclidean norm. -/
@[simp, grind =]
lemma mem_effectiveSensors_iff {S K : ℕ} {n m : Fin K → ℕ}
    {sensors : Fin S → ClosedLoopSensor}
    {actuators : ∀ k : Fin K, ClosedLoopActuator (n k) (m k)} {k : Fin K} {s : Fin S} :
    s ∈ effectiveSensors sensors actuators k ↔
      ‖(sensors s).pos - (actuators k).pos‖ ≤ (sensors s).sensingRange := by
  simp [effectiveSensors]

/-- Membership characterization for `effectiveSensors` in terms of metric distance. -/
theorem mem_effectiveSensors_dist_iff {S K : ℕ} {n m : Fin K → ℕ}
    {sensors : Fin S → ClosedLoopSensor}
    {actuators : ∀ k : Fin K, ClosedLoopActuator (n k) (m k)} {k : Fin K} {s : Fin S} :
    s ∈ effectiveSensors sensors actuators k ↔
      dist (sensors s).pos (actuators k).pos ≤ (sensors s).sensingRange := by
  rw [mem_effectiveSensors_iff, dist_eq_norm]

/-- Three-dimensional slant distance `d = sqrt(‖pos - eihPos‖^2 + h^2)` from the airborne EIH to
a ground node at horizontal position `pos`. -/
noncomputable def airToGroundSlantDist (p : AirToGroundChannel)
    (pos : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (‖pos - p.eihPos‖ ^ 2 + p.eihHeight ^ 2)

/-- Definitional formula for `airToGroundSlantDist`. -/
theorem airToGroundSlantDist_def (p : AirToGroundChannel) (pos : EuclideanSpace ℝ (Fin 2)) :
    airToGroundSlantDist p pos = Real.sqrt (‖pos - p.eihPos‖ ^ 2 + p.eihHeight ^ 2) := rfl

/-- Strict positivity of `airToGroundSlantDist` and domination `h ≤ d` when `0 < p.eihHeight`. -/
theorem airToGroundSlantDist_pos {p : AirToGroundChannel} (hh : 0 < p.eihHeight)
    (pos : EuclideanSpace ℝ (Fin 2)) :
    0 < airToGroundSlantDist p pos ∧ p.eihHeight ≤ airToGroundSlantDist p pos := by
  rw [airToGroundSlantDist_def]
  have hpos : 0 < ‖pos - p.eihPos‖ ^ 2 + p.eihHeight ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- The elevation sine ratio `h / d` lies in `(0, 1]` whenever `0 < p.eihHeight`. -/
theorem elevation_mem_Ioc {p : AirToGroundChannel} (hh : 0 < p.eihHeight)
    (pos : EuclideanSpace ℝ (Fin 2)) :
    p.eihHeight / airToGroundSlantDist p pos ∈ Set.Ioc 0 1 := by
  obtain ⟨hd_pos, h_le_d⟩ := airToGroundSlantDist_pos hh pos
  exact ⟨div_pos hh hd_pos, (div_le_one hd_pos).mpr h_le_d⟩

/-- Elevation angle `ρ = (180 / π) * arcsin (h / d)` in degrees. -/
noncomputable def airToGroundElevationDeg (p : AirToGroundChannel)
    (pos : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (180 / Real.pi) * Real.arcsin (p.eihHeight / airToGroundSlantDist p pos)

/-- Definitional formula for `airToGroundElevationDeg`. -/
theorem airToGroundElevationDeg_def (p : AirToGroundChannel) (pos : EuclideanSpace ℝ (Fin 2)) :
    airToGroundElevationDeg p pos =
      (180 / Real.pi) * Real.arcsin (p.eihHeight / airToGroundSlantDist p pos) := rfl

/-- For `0 < p.eihHeight`, the elevation angle lies in `(0, 90]` degrees. -/
theorem airToGroundElevationDeg_mem_Ioc {p : AirToGroundChannel} (hh : 0 < p.eihHeight)
    (pos : EuclideanSpace ℝ (Fin 2)) :
    airToGroundElevationDeg p pos ∈ Set.Ioc 0 90 := by
  have hmem := elevation_mem_Ioc hh pos
  have ha_pos : 0 < Real.arcsin (p.eihHeight / airToGroundSlantDist p pos) :=
    Real.arcsin_pos.mpr hmem.1
  have ha_le : Real.arcsin (p.eihHeight / airToGroundSlantDist p pos) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  rw [airToGroundElevationDeg_def]
  refine ⟨mul_pos (div_pos (by norm_num) Real.pi_pos) ha_pos, ?_⟩
  calc
    (180 / Real.pi) * Real.arcsin (p.eihHeight / airToGroundSlantDist p pos)
        ≤ (180 / Real.pi) * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left ha_le (div_nonneg (by norm_num) Real.pi_pos.le)
    _ = 90 := by field_simp [Real.pi_ne_zero]; norm_num

/-- Air-to-ground path loss in decibels:
`β[dB] = (η_LOS - η_NLOS) / (1 + a exp(-b(ρ - a))) + 20 log_10(d) + 20 log_10(4π f_c / c) +
η_NLOS`. -/
noncomputable def airToGroundPathLossDB (p : AirToGroundChannel)
    (pos : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p.etaLos - p.etaNlos) /
      (1 + p.envA * Real.exp (-p.envB * (airToGroundElevationDeg p pos - p.envA))) +
    (20 * Real.logb 10 (airToGroundSlantDist p pos) +
      20 * Real.logb 10 (4 * Real.pi * p.carrierFreq / p.speedOfLight) + p.etaNlos)

/-- Definitional formula for `airToGroundPathLossDB`. -/
theorem airToGroundPathLossDB_def (p : AirToGroundChannel) (pos : EuclideanSpace ℝ (Fin 2)) :
    airToGroundPathLossDB p pos =
      (p.etaLos - p.etaNlos) /
          (1 + p.envA * Real.exp (-p.envB * (airToGroundElevationDeg p pos - p.envA))) +
        (20 * Real.logb 10 (airToGroundSlantDist p pos) +
          20 * Real.logb 10 (4 * Real.pi * p.carrierFreq / p.speedOfLight) + p.etaNlos) := rfl

/-- Linear large-scale fading coefficient `β = 10 ^ (-β[dB] / 10)`. -/
noncomputable def airToGroundBeta (p : AirToGroundChannel) (pos : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (10 : ℝ) ^ (-(airToGroundPathLossDB p pos / 10))

/-- Definitional formula for `airToGroundBeta`. -/
theorem airToGroundBeta_def (p : AirToGroundChannel) (pos : EuclideanSpace ℝ (Fin 2)) :
    airToGroundBeta p pos = (10 : ℝ) ^ (-(airToGroundPathLossDB p pos / 10)) := rfl

/-- Friis and excess-attenuation factorization of `airToGroundBeta` under physical positivity
`0 < h`, `0 < f_c`, `0 < c`. -/
theorem airToGroundBeta_eq {p : AirToGroundChannel} (hh : 0 < p.eihHeight)
    (hfc : 0 < p.carrierFreq) (hc : 0 < p.speedOfLight)
    (pos : EuclideanSpace ℝ (Fin 2)) :
    airToGroundBeta p pos =
      (airToGroundSlantDist p pos) ^ (-2 : ℝ) *
        (4 * Real.pi * p.carrierFreq / p.speedOfLight) ^ (-2 : ℝ) *
        (10 : ℝ) ^ (-(((p.etaLos - p.etaNlos) /
          (1 + p.envA * Real.exp (-p.envB * (airToGroundElevationDeg p pos - p.envA))) +
            p.etaNlos) / 10)) := by
  have hd : 0 < airToGroundSlantDist p pos := (airToGroundSlantDist_pos hh pos).1
  have hk : 0 < 4 * Real.pi * p.carrierFreq / p.speedOfLight := by positivity
  have hexp_d : (10 : ℝ) ^ (-(2 * Real.logb 10 (airToGroundSlantDist p pos))) =
      (airToGroundSlantDist p pos) ^ (-2 : ℝ) := by
    rw [show -(2 * Real.logb 10 (airToGroundSlantDist p pos)) =
        Real.logb 10 (airToGroundSlantDist p pos) * (-2 : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hd]
  have hexp_k :
      (10 : ℝ) ^ (-(2 * Real.logb 10 (4 * Real.pi * p.carrierFreq / p.speedOfLight))) =
        (4 * Real.pi * p.carrierFreq / p.speedOfLight) ^ (-2 : ℝ) := by
    rw [show -(2 * Real.logb 10 (4 * Real.pi * p.carrierFreq / p.speedOfLight)) =
        Real.logb 10 (4 * Real.pi * p.carrierFreq / p.speedOfLight) * (-2 : ℝ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk]
  rw [airToGroundBeta_def, airToGroundPathLossDB_def]
  rw [show -(((p.etaLos - p.etaNlos) /
      (1 + p.envA * Real.exp (-p.envB * (airToGroundElevationDeg p pos - p.envA))) +
        (20 * Real.logb 10 (airToGroundSlantDist p pos) +
          20 * Real.logb 10 (4 * Real.pi * p.carrierFreq / p.speedOfLight) + p.etaNlos)) / 10) =
      -(2 * Real.logb 10 (airToGroundSlantDist p pos)) +
        -(2 * Real.logb 10 (4 * Real.pi * p.carrierFreq / p.speedOfLight)) +
        -(((p.etaLos - p.etaNlos) /
          (1 + p.envA * Real.exp (-p.envB * (airToGroundElevationDeg p pos - p.envA))) +
            p.etaNlos) / 10) by ring]
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), hexp_d, hexp_k]

/-- Strict positivity of the large-scale fading coefficient `airToGroundBeta` under physical
positivity `0 < h`, `0 < f_c`, `0 < c`. -/
theorem airToGroundBeta_pos {p : AirToGroundChannel} (hh : 0 < p.eihHeight)
    (hfc : 0 < p.carrierFreq) (hc : 0 < p.speedOfLight)
    (pos : EuclideanSpace ℝ (Fin 2)) :
    0 < airToGroundBeta p pos := by
  have hd : 0 < airToGroundSlantDist p pos := (airToGroundSlantDist_pos hh pos).1
  have hk : 0 < 4 * Real.pi * p.carrierFreq / p.speedOfLight := by positivity
  rw [airToGroundBeta_eq hh hfc hc pos]
  positivity

/-- Composite complex channel gain `h = α * sqrt β`. -/
noncomputable def compositeChannelGain (α : ℂ) (β : ℝ) : ℂ :=
  α * (Real.sqrt β : ℂ)

/-- Definitional formula for `compositeChannelGain`. -/
theorem compositeChannelGain_def (α : ℂ) (β : ℝ) :
    compositeChannelGain α β = α * (Real.sqrt β : ℂ) := rfl

/-- Evaluation of `compositeChannelGain`. -/
@[simp, grind =]
lemma compositeChannelGain_apply (α : ℂ) (β : ℝ) :
    compositeChannelGain α β = α * (Real.sqrt β : ℂ) := rfl

/-- Squared modulus of the composite channel gain for `0 ≤ β`: `‖α * sqrt β‖^2 = ‖α‖^2 * β`. -/
theorem normSq_compositeChannelGain (α : ℂ) {β : ℝ} (hβ : 0 ≤ β) :
    ‖compositeChannelGain α β‖ ^ 2 = ‖α‖ ^ 2 * β := by
  rw [compositeChannelGain_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg β), mul_pow, Real.sq_sqrt hβ]

/-- Standard circularly symmetric complex Gaussian distribution `CN(0, 1)` on `ℂ`, defined as the
pushforward of `N(0, 1/2) × N(0, 1/2)` along `(x, y) ↦ ⟨x, y⟩`. -/
noncomputable def properComplexGaussian : Measure ℂ :=
  ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
    Complex.measurableEquivRealProd.symm

/-- Definitional formula for `properComplexGaussian`. -/
theorem properComplexGaussian_def :
    properComplexGaussian =
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
        Complex.measurableEquivRealProd.symm := rfl

/-- `properComplexGaussian` is a probability measure on `ℂ`. -/
instance instIsProbabilityMeasureProperComplexGaussian :
    IsProbabilityMeasure properComplexGaussian :=
  ⟨by
    rw [properComplexGaussian_def,
      Measure.map_apply Complex.measurableEquivRealProd.symm.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- The second moment `E[|α|^2]` of a standard proper complex Gaussian `α ∼ CN(0, 1)` equals
`1`. -/
theorem integral_norm_sq_properComplexGaussian :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂properComplexGaussian = 1 := by
  let μ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hint1 : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod μ) := hint1.comp_fst μ
  have hp2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod μ) := hint1.comp_snd μ
  rw [properComplexGaussian_def,
    integral_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hnorm : (fun p : ℝ × ℝ ↦ ‖Complex.measurableEquivRealProd.symm p‖ ^ 2) =
      fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by
    funext p
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.measurableEquivRealProd_symm_apply]
    simp [sq]
  change ∫ p : ℝ × ℝ, ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 ∂(μ.prod μ) = 1
  rw [hnorm, integral_add hp1 hp2, integral_prod _ hp1, integral_prod _ hp2]
  simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_mul]
  dsimp only [μ]
  rw [TauCeti.Probability.integral_sq_gaussianReal]
  norm_num

end NetworkAndChannel

/-! ### Cycle rates, computing latency, CNER, and LQR lower bound -/

section CnerAndBounds

/-- Uplink transmission capacity per cycle for duration `tU`, bandwidth `B`, transmit power `pU`,
squared channel gain `hGainSq`, and noise power spectral density `N0`. Note that at `B = 0` this
evaluates to `0`. -/
noncomputable def ulRateCap (tU B pU hGainSq N0 : ℝ) : ℝ :=
  tU * B * Real.logb 2 (1 + pU * hGainSq / (N0 * B))

/-- Definitional formula for `ulRateCap`. -/
theorem ulRateCap_def (tU B pU hGainSq N0 : ℝ) :
    ulRateCap tU B pU hGainSq N0 = tU * B * Real.logb 2 (1 + pU * hGainSq / (N0 * B)) := rfl

/-- Evaluation of `ulRateCap`. -/
@[simp, grind =]
lemma ulRateCap_apply (tU B pU hGainSq N0 : ℝ) :
    ulRateCap tU B pU hGainSq N0 = tU * B * Real.logb 2 (1 + pU * hGainSq / (N0 * B)) := rfl

/-- At zero bandwidth `B = 0`, `ulRateCap` vanishes. -/
theorem ulRateCap_zero_bandwidth (tU pU hGainSq N0 : ℝ) :
    ulRateCap tU 0 pU hGainSq N0 = 0 := by
  rw [ulRateCap_def]; simp

/-- Nonnegativity of `ulRateCap` under nonnegative parameters. -/
theorem ulRateCap_nonneg {tU B pU hGainSq N0 : ℝ} (ht : 0 ≤ tU) (hB : 0 ≤ B)
    (hp : 0 ≤ pU) (hh : 0 ≤ hGainSq) (hN : 0 ≤ N0) :
    0 ≤ ulRateCap tU B pU hGainSq N0 := by
  rw [ulRateCap_def]
  refine mul_nonneg (mul_nonneg ht hB) (Real.logb_nonneg (by norm_num) ?_)
  linarith [div_nonneg (mul_nonneg hp hh) (mul_nonneg hN hB)]

/-- Strict positivity of `ulRateCap` when all parameters are strictly positive. -/
theorem ulRateCap_pos {tU B pU hGainSq N0 : ℝ} (ht : 0 < tU) (hB : 0 < B)
    (hp : 0 < pU) (hh : 0 < hGainSq) (hN : 0 < N0) :
    0 < ulRateCap tU B pU hGainSq N0 := by
  rw [ulRateCap_def]
  refine mul_pos (mul_pos ht hB) (Real.logb_pos (by norm_num) ?_)
  linarith [div_pos (mul_pos hp hh) (mul_pos hN hB)]

/-- Downlink transmission capacity per cycle for duration `tD`, bandwidth `B`, transmit power `pD`,
squared channel gain `hGainSq`, and noise power spectral density `N0`. -/
noncomputable def dlRateCap (tD B pD hGainSq N0 : ℝ) : ℝ :=
  tD * B * Real.logb 2 (1 + pD * hGainSq / (N0 * B))

/-- Definitional formula for `dlRateCap`. -/
theorem dlRateCap_def (tD B pD hGainSq N0 : ℝ) :
    dlRateCap tD B pD hGainSq N0 = tD * B * Real.logb 2 (1 + pD * hGainSq / (N0 * B)) := rfl

/-- Evaluation of `dlRateCap`. -/
@[simp, grind =]
lemma dlRateCap_apply (tD B pD hGainSq N0 : ℝ) :
    dlRateCap tD B pD hGainSq N0 = tD * B * Real.logb 2 (1 + pD * hGainSq / (N0 * B)) := rfl

/-- At zero bandwidth `B = 0`, `dlRateCap` vanishes. -/
theorem dlRateCap_zero_bandwidth (tD pD hGainSq N0 : ℝ) :
    dlRateCap tD 0 pD hGainSq N0 = 0 := by
  rw [dlRateCap_def]; simp

/-- Nonnegativity of `dlRateCap` under nonnegative parameters. -/
theorem dlRateCap_nonneg {tD B pD hGainSq N0 : ℝ} (ht : 0 ≤ tD) (hB : 0 ≤ B)
    (hp : 0 ≤ pD) (hh : 0 ≤ hGainSq) (hN : 0 ≤ N0) :
    0 ≤ dlRateCap tD B pD hGainSq N0 :=
  ulRateCap_nonneg ht hB hp hh hN

/-- Strict positivity of `dlRateCap` when all parameters are strictly positive. -/
theorem dlRateCap_pos {tD B pD hGainSq N0 : ℝ} (ht : 0 < tD) (hB : 0 < B)
    (hp : 0 < pD) (hh : 0 < hGainSq) (hN : 0 < N0) :
    0 < dlRateCap tD B pD hGainSq N0 :=
  ulRateCap_pos ht hB hp hh hN

/-- EIH computing latency `(∑ s, a s * γ s) * Du / f` for loop `k` given computational intensities
`γ`, pairing column `a`, uplink cycle rate `Du`, and CPU frequency `f`. -/
noncomputable def compCycleTime {S : ℕ} (γ a : Fin S → ℝ) (Du f : ℝ) : ℝ :=
  (∑ s : Fin S, a s * γ s) * Du / f

/-- Definitional formula for `compCycleTime`. -/
theorem compCycleTime_def {S : ℕ} (γ a : Fin S → ℝ) (Du f : ℝ) :
    compCycleTime γ a Du f = (∑ s : Fin S, a s * γ s) * Du / f := rfl

/-- Linearization of the computing-latency bound for strictly positive CPU frequency `0 < f`. -/
theorem compCycleTime_le_iff {S : ℕ} (γ a : Fin S → ℝ) (Du : ℝ) {f tC : ℝ} (hf : 0 < f) :
    compCycleTime γ a Du f ≤ tC ↔ (∑ s : Fin S, a s * γ s) * Du ≤ tC * f := by
  rw [compCycleTime_def, div_le_iff₀ hf]

/-- Closed-loop negentropy rate (CNER) `min ((∑ s, a s k * ρ s) * Du k) (Dd k)` for loop `k`. -/
def cnerValue {S K : ℕ} (ρ : Fin S → ℝ) (a : Fin S → Fin K → ℝ)
    (Du Dd : Fin K → ℝ) (k : Fin K) : ℝ :=
  min ((∑ s : Fin S, a s k * ρ s) * Du k) (Dd k)

/-- Definitional formula for `cnerValue`. -/
theorem cnerValue_def {S K : ℕ} (ρ : Fin S → ℝ) (a : Fin S → Fin K → ℝ)
    (Du Dd : Fin K → ℝ) (k : Fin K) :
    cnerValue ρ a Du Dd k = min ((∑ s : Fin S, a s k * ρ s) * Du k) (Dd k) := rfl

/-- Evaluation of `cnerValue`. -/
@[simp, grind =]
lemma cnerValue_apply {S K : ℕ} (ρ : Fin S → ℝ) (a : Fin S → Fin K → ℝ)
    (Du Dd : Fin K → ℝ) (k : Fin K) :
    cnerValue ρ a Du Dd k = min ((∑ s : Fin S, a s k * ρ s) * Du k) (Dd k) := rfl

/-- `cnerValue` is bounded above by the processed uplink cycle rate. -/
theorem cnerValue_le_left {S K : ℕ} (ρ : Fin S → ℝ) (a : Fin S → Fin K → ℝ)
    (Du Dd : Fin K → ℝ) (k : Fin K) :
    cnerValue ρ a Du Dd k ≤ (∑ s : Fin S, a s k * ρ s) * Du k :=
  min_le_left _ _

/-- `cnerValue` is bounded above by the downlink cycle rate. -/
theorem cnerValue_le_right {S K : ℕ} (ρ : Fin S → ℝ) (a : Fin S → Fin K → ℝ)
    (Du Dd : Fin K → ℝ) (k : Fin K) :
    cnerValue ρ a Du Dd k ≤ Dd k :=
  min_le_right _ _

/-- When actuator `k` is uniquely paired with sensor `s₀` (`a s k = if s = s₀ then 1 else 0`),
`cnerValue` simplifies to `min (ρ s₀ * Du k) (Dd k)`. -/
theorem cnerValue_eq_of_pairing {S K : ℕ} (ρ : Fin S → ℝ) (a : Fin S → Fin K → ℝ)
    (Du Dd : Fin K → ℝ) (k : Fin K) (s₀ : Fin S)
    (ha : ∀ s : Fin S, a s k = if s = s₀ then 1 else 0) :
    cnerValue ρ a Du Dd k = min (ρ s₀ * Du k) (Dd k) := by
  classical
  rw [cnerValue_def]
  simp only [ha, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Information-theoretic LQR cost lower bound as a function of state dimension `n`, noise
differential entropy power `Nv`, `det M`, `det A`, trace term `Tr(Σ_v S)`, and CNER `D`. -/
noncomputable def lqrCostBound (n : ℕ) (Nv detM detA trSigmaS D : ℝ) : ℝ :=
  (n : ℝ) * Nv * |detM| ^ (1 / (n : ℝ)) /
    ((2 : ℝ) ^ ((2 / (n : ℝ)) * (D - Real.logb 2 |detA|)) - 1) + trSigmaS

/-- Definitional formula for `lqrCostBound`. -/
theorem lqrCostBound_def (n : ℕ) (Nv detM detA trSigmaS D : ℝ) :
    lqrCostBound n Nv detM detA trSigmaS D =
      (n : ℝ) * Nv * |detM| ^ (1 / (n : ℝ)) /
        ((2 : ℝ) ^ ((2 / (n : ℝ)) * (D - Real.logb 2 |detA|)) - 1) + trSigmaS := rfl

/-- Evaluation of `lqrCostBound`. -/
@[simp, grind =]
lemma lqrCostBound_apply (n : ℕ) (Nv detM detA trSigmaS D : ℝ) :
    lqrCostBound n Nv detM detA trSigmaS D =
      (n : ℝ) * Nv * |detM| ^ (1 / (n : ℝ)) /
        ((2 : ℝ) ^ ((2 / (n : ℝ)) * (D - Real.logb 2 |detA|)) - 1) + trSigmaS := rfl

private lemma two_rpow_sub_one_pos {n : ℕ} (hn : 0 < n) {detA D : ℝ}
    (hstab : Real.logb 2 |detA| < D) :
    0 < (2 : ℝ) ^ ((2 / (n : ℝ)) * (D - Real.logb 2 |detA|)) - 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : 0 < (2 / (n : ℝ)) * (D - Real.logb 2 |detA|) :=
    mul_pos (div_pos two_pos hn_pos) (sub_pos.mpr hstab)
  have hgt : (1 : ℝ) < (2 : ℝ) ^ ((2 / (n : ℝ)) * (D - Real.logb 2 |detA|)) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
  linarith

/-- In the stability region `D > log_2 |det A|`, `lqrCostBound` strictly exceeds `trSigmaS`
whenever `0 < n`, `0 < Nv`, and `detM ≠ 0`. -/
theorem lqrCostBound_gt_tr {n : ℕ} (hn : 0 < n) {Nv detM detA trSigmaS D : ℝ}
    (hNv : 0 < Nv) (hM : detM ≠ 0) (hstab : Real.logb 2 |detA| < D) :
    trSigmaS < lqrCostBound n Nv detM detA trSigmaS D := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : 0 < (n : ℝ) * Nv * |detM| ^ (1 / (n : ℝ)) :=
    mul_pos (mul_pos hn_pos hNv) (Real.rpow_pos_of_pos (abs_pos.mpr hM) _)
  have hden : 0 < (2 : ℝ) ^ ((2 / (n : ℝ)) * (D - Real.logb 2 |detA|)) - 1 :=
    two_rpow_sub_one_pos hn hstab
  rw [lqrCostBound_def]
  exact lt_add_of_pos_left trSigmaS (div_pos hnum hden)

/-- Monotone decrease (`AntitoneOn`) of `lqrCostBound` with respect to CNER `D` on the stability
region `D > log_2 |det A|` whenever `0 < n` and `0 ≤ Nv`. -/
theorem lqrCostBound_antitoneOn {n : ℕ} (hn : 0 < n) {Nv : ℝ} (hNv : 0 ≤ Nv)
    (detM detA trSigmaS : ℝ) :
    AntitoneOn (fun D : ℝ ↦ lqrCostBound n Nv detM detA trSigmaS D)
      (Set.Ioi (Real.logb 2 |detA|)) := by
  intro D₁ hD₁ D₂ hD₂ hle
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden₁ : 0 < (2 : ℝ) ^ ((2 / (n : ℝ)) * (D₁ - Real.logb 2 |detA|)) - 1 :=
    two_rpow_sub_one_pos hn hD₁
  have hexp_le : (2 / (n : ℝ)) * (D₁ - Real.logb 2 |detA|) ≤
      (2 / (n : ℝ)) * (D₂ - Real.logb 2 |detA|) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) (div_nonneg two_pos.le hn_pos.le)
  have hden_le : (2 : ℝ) ^ ((2 / (n : ℝ)) * (D₁ - Real.logb 2 |detA|)) - 1 ≤
      (2 : ℝ) ^ ((2 / (n : ℝ)) * (D₂ - Real.logb 2 |detA|)) - 1 :=
    sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le) 1
  have hnum_nn : 0 ≤ (n : ℝ) * Nv * |detM| ^ (1 / (n : ℝ)) :=
    mul_nonneg (mul_nonneg hn_pos.le hNv) (Real.rpow_nonneg (abs_nonneg detM) _)
  dsimp only
  rw [lqrCostBound_def, lqrCostBound_def]
  exact add_le_add (div_le_div_of_nonneg_left hnum_nn hden₁ hden_le) le_rfl

/-- LQR cost lower bound specialized directly to an `LtiPlant` and Riccati matrices `(S, M)`. -/
noncomputable def plantLqrCostBound {n m : ℕ} (plant : LtiPlant n m) (Nv : ℝ)
    (S M : Matrix (Fin n) (Fin n) ℝ) (D : ℝ) : ℝ :=
  lqrCostBound n Nv M.det plant.A.det (Matrix.trace (plant.noiseCov * S)) D

/-- Definitional formula for `plantLqrCostBound`. -/
theorem plantLqrCostBound_def {n m : ℕ} (plant : LtiPlant n m) (Nv : ℝ)
    (S M : Matrix (Fin n) (Fin n) ℝ) (D : ℝ) :
    plantLqrCostBound plant Nv S M D =
      lqrCostBound n Nv M.det plant.A.det (Matrix.trace (plant.noiseCov * S)) D := rfl

end CnerAndBounds

/-! ### Non-vacuity benchmark instantiations -/

section BenchmarkWitnesses

/-- Three-dimensional LTI benchmark plant with `A = diag(2, 1.2, 0.3)` and `B = Q = R = Σ_v = I_3`,
used in the SDP tightness comparison. -/
noncomputable def threeDimBenchmarkPlant : LtiPlant 3 3 where
  A := Matrix.diagonal ![2, 6 / 5, 3 / 10]
  B := 1
  Q := 1
  R := 1
  noiseCov := 1
  hQ := Matrix.PosSemidef.one
  hR := Matrix.PosSemidef.one
  hSigma := Matrix.PosSemidef.one

/-- Simulation plant of dimension `n` with `Q = I_n`, `R = 0`, and `Σ_v = 0.01 • I_n`, matching
the zero-input-cost simulation regime. -/
noncomputable def zeroInputCostBenchmarkPlant (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    LtiPlant n n where
  A := A
  B := B
  Q := 1
  R := 0
  noiseCov := ((1 / 100 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  hQ := Matrix.PosSemidef.one
  hR := Matrix.PosSemidef.zero
  hSigma := Matrix.PosSemidef.one.smul (by norm_num)

/-- Benchmark air-to-ground path-loss parameters with EIH at `[2000, 2000]` m and altitude
`300` m, carrier frequency `2000` MHz, speed of light `3e8` m/s, and urban environment
constants. -/
noncomputable def urbanAirToGroundChannel : AirToGroundChannel where
  eihPos := !₂[2000, 2000]
  eihHeight := 300
  carrierFreq := 2000000000
  speedOfLight := 300000000
  etaLos := 1 / 10
  etaNlos := 21
  envA := 50188 / 10000
  envB := 3511 / 10000
  noisePsd := 1

/-- Non-degenerate benchmark sensor at position `pos` with sensing range `1000` m, unit channel
gain, max power `0.1` W, and information extraction ratio `0.01`. -/
noncomputable def benchmarkSensor (pos : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) : ClosedLoopSensor where
  pos := pos
  sensingRange := 1000
  ulGain := 1
  maxUlPower := 1 / 10
  sensingCycleRate := 1000000
  compIntensity := γ
  infoRatio := 1 / 100

/-- Non-degenerate benchmark actuator at position `pos` controlling
`zeroInputCostBenchmarkPlant`. -/
noncomputable def benchmarkActuator (n : ℕ) (pos : EuclideanSpace ℝ (Fin 2))
    (A B : Matrix (Fin n) (Fin n) ℝ) : ClosedLoopActuator n n where
  pos := pos
  dlGain := 1
  plant := zeroInputCostBenchmarkPlant n A B

/-- Sanity check on the simulation configuration (`n = 100`, `R = 0`, `Q = I`, `Σ_v = 0.01 I`):
`S = M = I` solves `IsPaperDARE`, `N(v) = 0.01`, and the path-loss coefficient `β` is positive. -/
theorem zeroInputCostBenchmark_sanity (A B : Matrix (Fin 100) (Fin 100) ℝ) (hB : IsUnit B)
    (pos : EuclideanSpace ℝ (Fin 2)) :
    IsPaperDARE A B (zeroInputCostBenchmarkPlant 100 A B).Q
        (zeroInputCostBenchmarkPlant 100 A B).R 1 1 ∧
      diffEntropyPower
        (InformationTheory.isotropicGaussianPDF (1 / 100 : ℝ) :
          EuclideanSpace ℝ (Fin 100) → ℝ) = 1 / 100 ∧
      0 < airToGroundBeta urbanAirToGroundChannel pos := by
  refine ⟨?_, diffEntropyPower_isotropicGaussianPDF (by norm_num) (by norm_num),
    airToGroundBeta_pos (by norm_num [urbanAirToGroundChannel])
      (by norm_num [urbanAirToGroundChannel]) (by norm_num [urbanAirToGroundChannel]) pos⟩
  exact (isPaperDARE_zero_inputCost_self A hB isUnit_one).1

end BenchmarkWitnesses

end Papers.arxiv_2603_23217
