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

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Online Gaussian Monitoring Model, Relative Covariance, and Shrinkage (`arXiv:2609.14506v1`)

This module formalizes Section 2.1 (`\label{eq:model}`–`\label{eq:relative-pop}`) and the linear
shrinkage estimator of Section 2.3 (`\label{eq:shrinkage}`) of Mehmet Sıddık Çadırcı and
Martin Singull, *Bootstrap-Calibrated Spectral Divergence Tests for Online Detection of Covariance
Matrix Changes* (`arXiv:2609.14506v1`, `main.tex` lines 187–225
and 297–309).

## Main declarations

* `Papers.«arxiv-2609.14506».GaussianChangeProcess`,
  `Papers.«arxiv-2609.14506».GaussianChangeProcess.finTwoWitness`,
  `Papers.«arxiv-2609.14506».GaussianChangeProcess.finTwoWitness_cov_ne`: independent Gaussian
  covariance change-point stream switching at `changeTime` from `cov0` to `cov1`, with a
  two-dimensional non-degenerate witness.
* `Papers.«arxiv-2609.14506».windowSample`, `Papers.«arxiv-2609.14506».windowMatrix`,
  `Papers.«arxiv-2609.14506».windowSampleCov`, `Papers.«arxiv-2609.14506».windowSampleMean`,
  `Papers.«arxiv-2609.14506».centeredWindowMatrix`,
  `Papers.«arxiv-2609.14506».centeredWindowSampleCov`: sliding window samples, centered-series
  sample covariance via `Matrix.sampleCovariance`, sample-mean-centered sample covariance, and full
  translation and linear-map equivariance laws.
* `Papers.«arxiv-2609.14506».relativeCov`, `Papers.«arxiv-2609.14506».relativeCov_eq_one_iff`,
  `Papers.«arxiv-2609.14506».orthogonal_congruence_relativeCov`,
  `Papers.«arxiv-2609.14506».covSqrt_mul_relativeCov_mul_covSqrt`: relative covariance operator
  $S_0^{-1/2} S_1 S_0^{-1/2}$, null equivalence, and orthogonal similarity under invertible
  congruence.
* `Papers.«arxiv-2609.14506».shrinkageCov`,
  `Papers.«arxiv-2609.14506».shrinkageCov_eq_covShrinkage`,
  `Papers.«arxiv-2609.14506».posDef_shrinkageCov`,
  `Papers.«arxiv-2609.14506».posDef_shrinkageCov_of_trace_pos`: Ledoit–Wolf-type linear shrinkage
  bridged to `ProbabilityTheory.covShrinkage`.

## Source correspondence

* Section 2.1 (`\label{eq:model}`–`\label{eq:relative-pop}`): `GaussianChangeProcess`,
  `windowSample`, `windowMatrix`, `windowSampleCov`, `centeredWindowSampleCov`, `relativeCov`,
  `relativeCov_eq_one_iff`, `orthogonal_congruence_relativeCov`.
* Section 2.3 (`\label{eq:shrinkage}`): `shrinkageCov`, `posDef_shrinkageCov`,
  `posDef_shrinkageCov_of_trace_pos`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_14506

/-! ### 1. Online Gaussian Covariance Monitoring Process and Sliding Windows -/

section MonitoringProcess

/-- **Online Gaussian covariance monitoring process** (`\label{eq:model}`): an independent
sequence `{X t}_{t ≥ 1}` of `p`-dimensional random vectors in `EuclideanSpace ℝ (Fin p)` with
constant mean `mean`, in-control positive-definite covariance `cov0` before change time
`changeTime` (`1 ≤ t < changeTime`), and post-change positive-definite covariance `cov1` from
`changeTime` onward (`changeTime ≤ t`). -/
@[ext]
structure GaussianChangeProcess (Ω : Type*) [MeasurableSpace Ω] (p : ℕ) where
  /-- Ambient probability measure on `Ω`. -/
  P : Measure Ω
  /-- Proof that `P` is a probability measure. -/
  [isProbabilityMeasure : IsProbabilityMeasure P]
  /-- Discrete-time `p`-dimensional observation stream `{X t}_{t ≥ 1}`. -/
  X : ℕ → Ω → EuclideanSpace ℝ (Fin p)
  /-- Constant mean vector `μ`. -/
  mean : EuclideanSpace ℝ (Fin p)
  /-- In-control covariance matrix `Σ₀`. -/
  cov0 : Matrix (Fin p) (Fin p) ℝ
  /-- Post-change covariance matrix `Σ₁`. -/
  cov1 : Matrix (Fin p) (Fin p) ℝ
  /-- Unknown change time `τ`. -/
  changeTime : ℕ
  /-- `cov0` is positive definite. -/
  posDefCov0 : cov0.PosDef
  /-- `cov1` is positive definite. -/
  posDefCov1 : cov1.PosDef
  /-- Observations `{X t}` are mutually independent under `P`. -/
  indep : iIndepFun X P
  /-- Pre-change distribution `X t ~ N_p(mean, cov0)` for `1 ≤ t < changeTime`. -/
  lawPre : ∀ t, 1 ≤ t → t < changeTime → HasLaw (X t) (multivariateGaussian mean cov0) P
  /-- Post-change distribution `X t ~ N_p(mean, cov1)` for `changeTime ≤ t`. -/
  lawPost : ∀ t, 1 ≤ t → changeTime ≤ t → HasLaw (X t) (multivariateGaussian mean cov1) P

/-- The ambient measure `G.P` of a `GaussianChangeProcess` is a probability measure. -/
instance instIsProbabilityMeasureGaussianChangeProcess {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (G : GaussianChangeProcess Ω p) : IsProbabilityMeasure G.P :=
  G.isProbabilityMeasure

/-- **Non-degenerate two-dimensional witness for `GaussianChangeProcess`**: an independent process
in `EuclideanSpace ℝ (Fin 2)` switching at `changeTime = 5` from standard covariance `I₂` to
`diag(2, 1)`, verifying that `GaussianChangeProcess` is jointly inhabited with `cov1 ≠ cov0`. -/
def GaussianChangeProcess.finTwoWitness :
    GaussianChangeProcess (ℕ → EuclideanSpace ℝ (Fin 2)) 2 :=
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let tau : ℕ := 5
  let laws : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun t ↦ if t < tau then multivariateGaussian 0 S₀ else multivariateGaussian 0 S₁
  { P := Measure.infinitePi laws
    isProbabilityMeasure := inferInstance
    X := fun t ω ↦ ω t
    mean := 0
    cov0 := S₀
    cov1 := S₁
    changeTime := tau
    posDefCov0 := Matrix.PosDef.one
    posDefCov1 := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    indep := TauCeti.Probability.iIndepFun_eval_infinitePi laws
    lawPre := fun t _ ht ↦
      HasLaw.mk (measurable_pi_apply t).aemeasurable
        (by simpa [laws, ht] using Measure.infinitePi_map_eval laws t)
    lawPost := fun t _ ht ↦
      have hnot : ¬ t < tau := not_lt.mpr ht
      HasLaw.mk (measurable_pi_apply t).aemeasurable
        (by simpa [laws, hnot] using Measure.infinitePi_map_eval laws t) }

/-- Verification that `cov1 ≠ cov0` on `GaussianChangeProcess.finTwoWitness`. -/
theorem GaussianChangeProcess.finTwoWitness_cov_ne :
    GaussianChangeProcess.finTwoWitness.cov1 ≠ GaussianChangeProcess.finTwoWitness.cov0 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  norm_num [GaussianChangeProcess.finTwoWitness] at h00

/-- Monitoring window `W_t(k) = {X_t, ..., X_{t + k - 1}}` of length `k` starting at time `t`. -/
def windowSample {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    Fin k → EuclideanSpace ℝ ι :=
  fun j ↦ X (t + j.1) ω

/-- Unfolding lemma for `windowSample`. -/
theorem windowSample_def {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    windowSample X t k ω = fun j ↦ X (t + j.1) ω :=
  rfl

/-- Pointwise evaluation of `windowSample`. -/
@[simp, grind =]
theorem windowSample_apply {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω)
    (j : Fin k) :
    windowSample X t k ω j = X (t + j.1) ω :=
  rfl

/-- Data matrix `X_{t, k}(ω) : Matrix ι (Fin k) ℝ` whose `k` columns are
`X_t(ω), ..., X_{t+k-1}(ω)`. -/
def windowMatrix {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    Matrix ι (Fin k) ℝ :=
  Matrix.of fun i (j : Fin k) ↦ X (t + j.1) ω i

/-- Unfolding lemma for `windowMatrix`. -/
theorem windowMatrix_def {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    windowMatrix X t k ω = Matrix.of fun i (j : Fin k) ↦ X (t + j.1) ω i :=
  rfl

/-- Entrywise evaluation of `windowMatrix`. -/
@[simp, grind =]
theorem windowMatrix_apply {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω)
    (i : ι) (j : Fin k) :
    windowMatrix X t k ω i j = X (t + j.1) ω i :=
  rfl

/-- Sample covariance matrix `Σ̂_t(k) = k⁻¹ ∑_{j=0}^{k-1} X_{t+j} X_{t+j}ᵀ` of window `W_t(k)`
for a centered observation stream, via `Matrix.sampleCovariance`. -/
def windowSampleCov {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    Matrix ι ι ℝ :=
  Matrix.sampleCovariance (windowMatrix X t k ω)

/-- Unfolding lemma for `windowSampleCov`. -/
theorem windowSampleCov_def {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    windowSampleCov X t k ω = Matrix.sampleCovariance (windowMatrix X t k ω) :=
  rfl

/-- Symmetry of `windowSampleCov X t k ω`. -/
theorem isSymm_windowSampleCov {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    (windowSampleCov X t k ω).IsSymm :=
  (Matrix.isHermitian_sampleCovariance (windowMatrix X t k ω)).eq

/-- Positive semidefiniteness of `windowSampleCov X t k ω`. -/
theorem posSemidef_windowSampleCov {Ω ι : Type*} [Finite ι]
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    (windowSampleCov X t k ω).PosSemidef :=
  Matrix.posSemidef_sampleCovariance (windowMatrix X t k ω)

/-- Sample mean `X̄_{t, k}(ω) = k⁻¹ ∑_{j=0}^{k-1} X_{t+j}(ω)` of window `W_t(k)`. -/
def windowSampleMean {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  ((k : ℝ)⁻¹) • ∑ j : Fin k, X (t + j.1) ω

/-- Unfolding lemma for `windowSampleMean`. -/
theorem windowSampleMean_def {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    windowSampleMean X t k ω = ((k : ℝ)⁻¹) • ∑ j : Fin k, X (t + j.1) ω :=
  rfl

/-- Coordinatewise evaluation of `windowSampleMean`. -/
@[simp, grind =]
theorem windowSampleMean_apply {Ω ι : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) (i : ι) :
    windowSampleMean X t k ω i = (k : ℝ)⁻¹ * ∑ j : Fin k, X (t + j.1) ω i := by
  rw [windowSampleMean_def, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

/-- Mean-centered window data matrix whose `(i, j)` entry is `X_{t+j}(ω)_i - X̄_{t,k}(ω)_i`. -/
def centeredWindowMatrix {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    Matrix ι (Fin k) ℝ :=
  Matrix.of fun i (j : Fin k) ↦ X (t + j.1) ω i - windowSampleMean X t k ω i

/-- Unfolding lemma for `centeredWindowMatrix`. -/
theorem centeredWindowMatrix_def {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ)
    (ω : Ω) :
    centeredWindowMatrix X t k ω =
      Matrix.of fun i (j : Fin k) ↦ X (t + j.1) ω i - windowSampleMean X t k ω i :=
  rfl

/-- Entrywise evaluation of `centeredWindowMatrix`. -/
@[simp, grind =]
theorem centeredWindowMatrix_apply {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ)
    (ω : Ω) (i : ι) (j : Fin k) :
    centeredWindowMatrix X t k ω i j = X (t + j.1) ω i - windowSampleMean X t k ω i :=
  rfl

/-- Mean-centered sample covariance matrix
`k⁻¹ ∑_{j=0}^{k-1} (X_{t+j} - X̄_{t,k}) (X_{t+j} - X̄_{t,k})ᵀ` of window `W_t(k)`
(`\label{eq:model}`). -/
def centeredWindowSampleCov {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    Matrix ι ι ℝ :=
  Matrix.sampleCovariance (centeredWindowMatrix X t k ω)

/-- Unfolding lemma for `centeredWindowSampleCov`. -/
theorem centeredWindowSampleCov_def {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ)
    (ω : Ω) :
    centeredWindowSampleCov X t k ω = Matrix.sampleCovariance (centeredWindowMatrix X t k ω) :=
  rfl

/-- Symmetry of `centeredWindowSampleCov X t k ω`. -/
theorem isSymm_centeredWindowSampleCov {Ω ι : Type*} (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ)
    (ω : Ω) :
    (centeredWindowSampleCov X t k ω).IsSymm :=
  (Matrix.isHermitian_sampleCovariance (centeredWindowMatrix X t k ω)).eq

/-- Positive semidefiniteness of `centeredWindowSampleCov X t k ω`. -/
theorem posSemidef_centeredWindowSampleCov {Ω ι : Type*} [Finite ι]
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    (centeredWindowSampleCov X t k ω).PosSemidef :=
  Matrix.posSemidef_sampleCovariance (centeredWindowMatrix X t k ω)

private lemma sampleCovariance_mul_left_real {p q n : Type*} [Fintype q] [Fintype n]
    (A : Matrix p q ℝ) (Z : Matrix q n ℝ) :
    Matrix.sampleCovariance (A * Z) = A * Matrix.sampleCovariance Z * Aᵀ := by
  calc Matrix.sampleCovariance (A * Z)
      = (1 / (Fintype.card n : ℝ)) • ((A * Z) * (Zᴴ * Aᴴ)) := by
        rw [Matrix.sampleCovariance_def, Matrix.conjTranspose_mul]
    _ = (1 / (Fintype.card n : ℝ)) • (A * (Z * Zᴴ) * Aᵀ) := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        simp only [Matrix.mul_assoc]
    _ = A * ((1 / (Fintype.card n : ℝ)) • (Z * Zᴴ)) * Aᵀ := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = A * Matrix.sampleCovariance Z * Aᵀ := by
        rw [← Matrix.sampleCovariance_def]

/-- **Translation invariance of `centeredWindowMatrix`**: shifting observations by a constant
vector `c` leaves the mean-centered data matrix unchanged for every window size `k`. -/
theorem centeredWindowMatrix_add_const {Ω ι : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    centeredWindowMatrix (fun s u ↦ X s u + c) t k ω = centeredWindowMatrix X t k ω := by
  by_cases hk : k = 0
  · subst hk
    ext i j
    exact Fin.elim0 j
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    ext i j
    simp only [centeredWindowMatrix_apply, windowSampleMean_apply, PiLp.add_apply,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add]
    rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
    ring

/-- **Translation invariance of `centeredWindowSampleCov`**: shifting observations by a constant
vector `c` leaves the mean-centered sample covariance matrix invariant. -/
theorem centeredWindowSampleCov_add_const {Ω ι : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) (t k : ℕ) (ω : Ω) :
    centeredWindowSampleCov (fun s u ↦ X s u + c) t k ω = centeredWindowSampleCov X t k ω := by
  rw [centeredWindowSampleCov_def, centeredWindowMatrix_add_const, ← centeredWindowSampleCov_def]

/-- **Affine equivariance of `centeredWindowMatrix`**: under `X ↦ A.toEuclideanLin X + b`,
the centered data matrix transforms by left multiplication by `A`. -/
theorem centeredWindowMatrix_affine {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (t k : ℕ) (ω : Ω) :
    centeredWindowMatrix (fun s u ↦ A.toEuclideanLin (X s u) + b) t k ω =
      A * centeredWindowMatrix X t k ω := by
  rw [centeredWindowMatrix_add_const]
  ext r j
  simp only [centeredWindowMatrix_apply, windowSampleMean_apply, Matrix.mul_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- **Affine equivariance of `centeredWindowSampleCov`**: under `X ↦ A.toEuclideanLin X + b`,
the centered sample covariance transforms by congruence `A * S * Aᵀ`. -/
theorem centeredWindowSampleCov_affine {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (t k : ℕ) (ω : Ω) :
    centeredWindowSampleCov (fun s u ↦ A.toEuclideanLin (X s u) + b) t k ω =
      A * centeredWindowSampleCov X t k ω * Aᵀ := by
  rw [centeredWindowSampleCov_def, centeredWindowMatrix_affine, sampleCovariance_mul_left_real,
    ← centeredWindowSampleCov_def]

/-- Algebraic decomposition of `centeredWindowSampleCov X t k ω` around an arbitrary center `μ`
for nonzero window length `k ≠ 0`:
`centeredWindowSampleCov X t k ω i j = windowSampleCov (fun s u ↦ X s u - μ) t k ω i j -
(windowSampleMean X t k ω i - μ i) * (windowSampleMean X t k ω j - μ j)`. -/
theorem centeredWindowSampleCov_eq_sub {Ω ι : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ ι) (t : ℕ) {k : ℕ} (hk : k ≠ 0)
    (ω : Ω) (i j : ι) :
    centeredWindowSampleCov X t k ω i j =
      windowSampleCov (fun s u ↦ X s u - μ) t k ω i j -
        (windowSampleMean X t k ω i - μ i) * (windowSampleMean X t k ω j - μ j) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  set d : ι → ℝ := fun r ↦ windowSampleMean X t k ω r - μ r
  have hsum_dev : ∀ r, ∑ m : Fin k, (X (t + m.1) ω r - μ r) = (k : ℝ) * d r := fun r ↦ by
    simp only [d, windowSampleMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
  rw [centeredWindowSampleCov_def, windowSampleCov_def, Matrix.sampleCovariance_apply,
    Matrix.sampleCovariance_apply]
  simp only [centeredWindowMatrix_apply, windowMatrix_apply, smul_eq_mul, star_trivial,
    PiLp.sub_apply, Fintype.card_fin]
  have hterm : ∀ m : Fin k,
      (X (t + m.1) ω i - windowSampleMean X t k ω i) *
        (X (t + m.1) ω j - windowSampleMean X t k ω j) =
      (X (t + m.1) ω i - μ i) * (X (t + m.1) ω j - μ j) -
        d j * (X (t + m.1) ω i - μ i) - d i * (X (t + m.1) ω j - μ j) + d i * d j :=
    fun m ↦ by
      simp only [d]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_dev]
  have hdiff :
      (k : ℝ)⁻¹ *
          ((∑ m : Fin k, (X (t + m.1) ω i - μ i) * (X (t + m.1) ω j - μ j)) -
            d j * ((k : ℝ) * d i) - d i * ((k : ℝ) * d j) + d i * ((k : ℝ) * d j)) =
        (k : ℝ)⁻¹ * (∑ m : Fin k, (X (t + m.1) ω i - μ i) * (X (t + m.1) ω j - μ j)) -
          d i * d j := by
    field_simp [hk_ne]
    ring
  simpa only [one_div, d] using hdiff

end MonitoringProcess

/-! ### 2. Relative Covariance Operator and Orthogonal Congruence -/

section RelativeCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **relative covariance operator** `S₀⁻¹/² * S₁ * S₀⁻¹/²` (`\label{eq:Rhat}` and
`\label{eq:relative-pop}`), using the canonical symmetric inverse square root
`Matrix.posDefInvSqrt S₀`. -/
def relativeCov (S₀ S₁ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.posDefInvSqrt S₀ * S₁ * Matrix.posDefInvSqrt S₀

/-- Definitional unfolding of `relativeCov`. -/
theorem relativeCov_def (S₀ S₁ : Matrix ι ι ℝ) :
    relativeCov S₀ S₁ = Matrix.posDefInvSqrt S₀ * S₁ * Matrix.posDefInvSqrt S₀ :=
  rfl

/-- When `S₀` is positive definite and `S₁` is symmetric, `relativeCov S₀ S₁` is symmetric. -/
theorem isSymm_relativeCov {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.IsSymm) :
    (relativeCov S₀ S₁).IsSymm := by
  have h0 : (Matrix.posDefInvSqrt S₀)ᵀ = Matrix.posDefInvSqrt S₀ := hS₀.isSymm_posDefInvSqrt
  rw [Matrix.IsSymm, relativeCov_def, Matrix.transpose_mul, Matrix.transpose_mul, h0, hS₁.eq,
    Matrix.mul_assoc]

/-- When `S₀` is positive definite and `S₁` is positive semidefinite, `relativeCov S₀ S₁` is
positive semidefinite. -/
theorem posSemidef_relativeCov {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosSemidef) :
    (relativeCov S₀ S₁).PosSemidef := by
  have hstar : star (Matrix.posDefInvSqrt S₀) = Matrix.posDefInvSqrt S₀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      hS₀.isSymm_posDefInvSqrt.eq]
  rw [relativeCov_def]
  nth_rewrite 2 [← hstar]
  exact hS₁.mul_mul_conjTranspose_same (Matrix.posDefInvSqrt S₀)

/-- When both `S₀` and `S₁` are positive definite, `relativeCov S₀ S₁` is positive definite. -/
theorem posDef_relativeCov {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (relativeCov S₀ S₁).PosDef := by
  have hu : IsUnit (Matrix.posDefInvSqrt S₀) := hS₀.posDef_posDefInvSqrt.isUnit
  have hstar : star (Matrix.posDefInvSqrt S₀) = Matrix.posDefInvSqrt S₀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      hS₀.isSymm_posDefInvSqrt.eq]
  rw [relativeCov_def]
  nth_rewrite 2 [← hstar]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu (x := S₁)).mpr hS₁

/-- Reconstruction `S₀¹/² * relativeCov S₀ S₁ * S₀¹/² = S₁` (`\label{eq:pi-k}` alternative
covariance identity). -/
theorem covSqrt_mul_relativeCov_mul_covSqrt {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (S₁ : Matrix ι ι ℝ) :
    Matrix.covSqrt S₀ * relativeCov S₀ S₁ * Matrix.covSqrt S₀ = S₁ := by
  calc Matrix.covSqrt S₀ * relativeCov S₀ S₁ * Matrix.covSqrt S₀
      = (Matrix.covSqrt S₀ * Matrix.posDefInvSqrt S₀) * S₁ *
          (Matrix.posDefInvSqrt S₀ * Matrix.covSqrt S₀) := by
        rw [relativeCov_def]
        simp only [Matrix.mul_assoc]
    _ = S₁ := by
        rw [hS₀.covSqrt_mul_posDefInvSqrt, hS₀.posDefInvSqrt_mul_covSqrt, Matrix.one_mul,
          Matrix.mul_one]

/-- At `S₁ = S₀` (`S₀.PosDef`), `relativeCov S₀ S₀ = 1`. -/
@[simp, grind =]
theorem relativeCov_self {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    relativeCov S₀ S₀ = 1 := by
  calc relativeCov S₀ S₀
      = Matrix.posDefInvSqrt S₀ * (Matrix.covSqrt S₀ * Matrix.covSqrt S₀) *
          Matrix.posDefInvSqrt S₀ := by
        rw [relativeCov_def, hS₀.posSemidef.covSqrt_mul_self]
    _ = (Matrix.posDefInvSqrt S₀ * Matrix.covSqrt S₀) *
          (Matrix.covSqrt S₀ * Matrix.posDefInvSqrt S₀) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hS₀.posDefInvSqrt_mul_covSqrt, hS₀.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]

/-- **Null-hypothesis equivalence** (`\label{eq:hypothesis}`): for positive-definite `S₀`,
`relativeCov S₀ S₁ = 1 ↔ S₁ = S₀`. -/
@[simp, grind =]
theorem relativeCov_eq_one_iff {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    relativeCov S₀ S₁ = 1 ↔ S₁ = S₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, relativeCov_self hS₀]⟩
  calc S₁
      = Matrix.covSqrt S₀ * relativeCov S₀ S₁ * Matrix.covSqrt S₀ :=
        (covSqrt_mul_relativeCov_mul_covSqrt hS₀ S₁).symm
    _ = S₀ := by
        rw [h, Matrix.mul_one, hS₀.posSemidef.covSqrt_mul_self]

/-- Trace of `relativeCov S₀ S₁`: `(relativeCov S₀ S₁).trace = (S₀⁻¹ * S₁).trace`. -/
theorem trace_relativeCov {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (S₁ : Matrix ι ι ℝ) :
    (relativeCov S₀ S₁).trace = (S₀⁻¹ * S₁).trace := by
  rw [relativeCov_def, Matrix.trace_mul_cycle, hS₀.posDefInvSqrt_mul_self, Matrix.trace_mul_comm]

/-- Determinant of `relativeCov S₀ S₁`: `(relativeCov S₀ S₁).det = S₁.det / S₀.det`. -/
theorem det_relativeCov {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (S₁ : Matrix ι ι ℝ) :
    (relativeCov S₀ S₁).det = S₁.det / S₀.det := by
  have hinv_sq : (Matrix.posDefInvSqrt S₀).det * (Matrix.posDefInvSqrt S₀).det = (S₀⁻¹).det := by
    rw [← Matrix.det_mul, hS₀.posDefInvSqrt_mul_self]
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at hinv_sq
  rw [relativeCov_def, Matrix.det_mul, Matrix.det_mul]
  calc (Matrix.posDefInvSqrt S₀).det * S₁.det * (Matrix.posDefInvSqrt S₀).det
      = ((Matrix.posDefInvSqrt S₀).det * (Matrix.posDefInvSqrt S₀).det) * S₁.det := by ring
    _ = S₀.det⁻¹ * S₁.det := by rw [hinv_sq]
    _ = S₁.det / S₀.det := by rw [div_eq_mul_inv, mul_comm]

/-- Congruence by an invertible matrix `A` (`IsUnit A.det`) preserves positive definiteness. -/
theorem posDef_congruence {S A : Matrix ι ι ℝ} (hS : S.PosDef) (hA : IsUnit A.det) :
    (A * S * Aᵀ).PosDef := by
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  have hstar : star A = Aᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← hstar]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hAu (x := S)).mpr hS

/-- **Orthogonal similarity under nonsingular affine transformations**: for positive-definite
`S₀` and invertible `A`, `relativeCov (A * S₀ * Aᵀ) (A * S₁ * Aᵀ)` is orthogonally similar
to `relativeCov S₀ S₁` via `U = (A * S₀ * Aᵀ)⁻¹/² * A * S₀¹/²`. -/
theorem orthogonal_congruence_relativeCov {S₀ S₁ A : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) (hA : IsUnit A.det) :
    let U := Matrix.posDefInvSqrt (A * S₀ * Aᵀ) * A * Matrix.covSqrt S₀
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      relativeCov (A * S₀ * Aᵀ) (A * S₁ * Aᵀ) = U * relativeCov S₀ S₁ * Uᵀ := by
  intro U
  have hAS₀ : (A * S₀ * Aᵀ).PosDef := posDef_congruence hS₀ hA
  have hsym0 : (Matrix.covSqrt S₀)ᵀ = Matrix.covSqrt S₀ := (Matrix.isSymm_covSqrt S₀).eq
  have hsymA0 : (Matrix.posDefInvSqrt (A * S₀ * Aᵀ))ᵀ = Matrix.posDefInvSqrt (A * S₀ * Aᵀ) :=
    hAS₀.isSymm_posDefInvSqrt.eq
  have hUt : Uᵀ = Matrix.covSqrt S₀ * Aᵀ * Matrix.posDefInvSqrt (A * S₀ * Aᵀ) := by
    calc (Matrix.posDefInvSqrt (A * S₀ * Aᵀ) * A * Matrix.covSqrt S₀)ᵀ
        = (Matrix.covSqrt S₀)ᵀ * (Matrix.posDefInvSqrt (A * S₀ * Aᵀ) * A)ᵀ :=
          Matrix.transpose_mul _ _
      _ = Matrix.covSqrt S₀ * (Aᵀ * (Matrix.posDefInvSqrt (A * S₀ * Aᵀ))ᵀ) := by
          rw [hsym0, Matrix.transpose_mul]
      _ = Matrix.covSqrt S₀ * Aᵀ * Matrix.posDefInvSqrt (A * S₀ * Aᵀ) := by
          rw [hsymA0]
          exact (Matrix.mul_assoc _ _ _).symm
  have hUUt : U * Uᵀ = 1 := by
    calc U * Uᵀ
        = Matrix.posDefInvSqrt (A * S₀ * Aᵀ) *
            (A * (Matrix.covSqrt S₀ * Matrix.covSqrt S₀) * Aᵀ) *
            Matrix.posDefInvSqrt (A * S₀ * Aᵀ) := by
          rw [hUt]
          simp only [U, Matrix.mul_assoc]
      _ = relativeCov (A * S₀ * Aᵀ) (A * S₀ * Aᵀ) := by
          rw [hS₀.posSemidef.covSqrt_mul_self, relativeCov_def]
      _ = 1 := relativeCov_self hAS₀
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUUt
  refine ⟨hUUt, hUtU, ?_⟩
  calc relativeCov (A * S₀ * Aᵀ) (A * S₁ * Aᵀ)
      = Matrix.posDefInvSqrt (A * S₀ * Aᵀ) *
          (A * ((Matrix.covSqrt S₀ * Matrix.posDefInvSqrt S₀) * S₁ *
            (Matrix.posDefInvSqrt S₀ * Matrix.covSqrt S₀)) * Aᵀ) *
          Matrix.posDefInvSqrt (A * S₀ * Aᵀ) := by
        rw [relativeCov_def, hS₀.covSqrt_mul_posDefInvSqrt, hS₀.posDefInvSqrt_mul_covSqrt,
          Matrix.one_mul, Matrix.mul_one]
    _ = U * relativeCov S₀ S₁ * Uᵀ := by
        rw [hUt, relativeCov_def]
        simp only [U, Matrix.mul_assoc]

end RelativeCovariance

/-! ### 3. Linear Covariance Shrinkage (`\label{eq:shrinkage}`) -/

section ShrinkageEstimator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear shrinkage covariance estimator (`\label{eq:shrinkage}`):
`Σ̂^(ρ) = (1 - ρ) • S + ρ • ((tr(S) / p) • I_p)`. -/
def shrinkageCov (ρ : ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ProbabilityTheory.covShrinkage ρ S ((S.trace / Fintype.card ι) • (1 : Matrix ι ι ℝ))

/-- Unfolding lemma for `shrinkageCov`. -/
theorem shrinkageCov_def (ρ : ℝ) (S : Matrix ι ι ℝ) :
    shrinkageCov ρ S = (1 - ρ) • S + ρ • ((S.trace / Fintype.card ι) • (1 : Matrix ι ι ℝ)) :=
  rfl

/-- Bridge expressing `shrinkageCov ρ S` directly via `ProbabilityTheory.covShrinkage`. -/
theorem shrinkageCov_eq_covShrinkage (ρ : ℝ) (S : Matrix ι ι ℝ) :
    shrinkageCov ρ S =
      ProbabilityTheory.covShrinkage ρ S ((S.trace / Fintype.card ι) • (1 : Matrix ι ι ℝ)) :=
  rfl

/-- At shrinkage weight `ρ = 0`, `shrinkageCov 0 S = S`. -/
@[simp, grind =]
theorem shrinkageCov_zero (S : Matrix ι ι ℝ) : shrinkageCov 0 S = S :=
  ProbabilityTheory.covShrinkage_zero S _

/-- Linear shrinkage `shrinkageCov ρ S` preserves matrix symmetry for every real `ρ`. -/
theorem isSymm_shrinkageCov {S : Matrix ι ι ℝ} (ρ : ℝ) (hS : S.IsSymm) :
    (shrinkageCov ρ S).IsSymm :=
  ProbabilityTheory.isSymm_covShrinkage ρ hS
    ((Matrix.isSymm_one (n := ι) (α := ℝ)).smul (S.trace / Fintype.card ι))

/-- Trace preservation under shrinkage: for nonempty `ι`, `(shrinkageCov ρ S).trace = S.trace`. -/
theorem trace_shrinkageCov [Nonempty ι] (ρ : ℝ) (S : Matrix ι ι ℝ) :
    (shrinkageCov ρ S).trace = S.trace := by
  have hp : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shrinkageCov_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one]
  simp only [smul_eq_mul]
  field_simp [hp]
  ring

/-- Convex shrinkage (`0 ≤ ρ ≤ 1`) preserves positive semidefiniteness. -/
theorem posSemidef_shrinkageCov {ρ : ℝ} {S : Matrix ι ι ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hS : S.PosSemidef) :
    (shrinkageCov ρ S).PosSemidef := by
  have htr_nn : 0 ≤ S.trace := hS.trace_nonneg
  have htarget : ((S.trace / Fintype.card ι) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg htr_nn (Nat.cast_nonneg _))
  exact ProbabilityTheory.PosSemidef.covShrinkage h0 h1 hS htarget

/-- Sub-unit shrinkage (`0 ≤ ρ < 1`) preserves positive definiteness (`\label{eq:shrinkage}`). -/
theorem posDef_shrinkageCov {ρ : ℝ} {S : Matrix ι ι ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hS : S.PosDef) :
    (shrinkageCov ρ S).PosDef := by
  have htarget : ((S.trace / Fintype.card ι) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg hS.posSemidef.trace_nonneg (Nat.cast_nonneg _))
  exact ProbabilityTheory.PosDef.posDef_covShrinkage_left h0 h1 hS htarget

/-- Regularization of singular sample covariances: shrinking any positive-semidefinite matrix `S`
with strictly positive trace (`0 < S.trace`) by `0 < ρ ≤ 1` yields a strictly positive-definite
matrix. -/
theorem posDef_shrinkageCov_of_trace_pos {ρ : ℝ} {S : Matrix ι ι ℝ} (h0 : 0 < ρ)
    (h1 : ρ ≤ 1) (hS : S.PosSemidef) (htr : 0 < S.trace) :
    (shrinkageCov ρ S).PosDef := by
  have hne : Nonempty ι := by
    by_contra hemp
    have hempty : IsEmpty ι := not_nonempty_iff.mp hemp
    have htr0 : S.trace = 0 := by simp [Matrix.trace]
    linarith
  have hp : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have htarget : ((S.trace / Fintype.card ι) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (div_pos htr hp)
  exact ProbabilityTheory.PosSemidef.posDef_covShrinkage_right h0 h1 hS htarget

end ShrinkageEstimator

end Papers.arxiv_2609_14506

end
