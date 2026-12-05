module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu
   Mei, "Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified
   Framework for Spatial Partitioning Toward xURLLC", arXiv:2604.06657 (v1),
   https://arxiv.org/abs/2604.06657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06657.ChannelModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Section V: LMMSE Uplink Channel Estimation, Moments, and Proper Complex Gaussian Laws

This module formalizes the uplink LMMSE channel estimation identities and distributional
characterizations from Section V (`Eqs. (11)-(12)`, `bare_jrnl.tex:893–925`) of `arXiv:2604.06657v1`
on top of `Papers.arxiv_2604_06657.ChannelModel` and
`TauCeti.Probability.Distributions.Gaussian.ProperComplex.{Affine,Moments}`, using standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Proper complex Gaussian `HasLaw` laws**: `hasLaw_channelMeasure`,
  `hasLaw_mulVec_channelMeasure`, `hasLaw_aggChannelVec`, `hasLaw_processedAgg`,
  `hasLaw_aggLmmseEstimate`, `hasLaw_aggEstError`, and per-AP `hasLaw_apChannelVec`,
  `hasLaw_apLmmseEstimate`, `hasLaw_apEstError`.
- **Coordinate `MemLp` & zero means**: `memLp_channelVec`, `memLp_processedSignal`,
  `memLp_lmmseEstimate`, `memLp_estError`, `integral_channelVec`, `integral_processedSignal`,
  `integral_lmmseEstimate`, `integral_estError`, `integral_aggChannelVec`,
  `integral_aggLmmseEstimate`, `integral_aggEstError`.
- **Second moments, LMMSE orthogonality, and Eqs. (11)–(12)**:
  `integral_channel_mul_conj_processed`, `integral_conj_channel_mul_processed`,
  `integral_normSq_channelVec`, `integral_normSq_processed`, `lmmse_orthogonality`,
  `lmmse_orthogonality_cross`, `integral_normSq_lmmseEstimate`, `integral_normSq_estError`,
  `integral_conj_channel_mul_lmmseEstimate`, `lmmseEstimate_eq_cov_mul_inv`.
-/

namespace Papers.arxiv_2604_06657

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped Matrix ComplexOrder ENNReal

private def rowGain {M K : ℕ} (l : Fin M → Fin K → ℝ) (m : Fin M) : Fin M → Fin K → ℝ :=
  fun _ i ↦ l m i

private lemma lmmseDenom_rowGain {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) :
    lmmseDenom (rowGain l m) ψ ρ_tr m k = lmmseDenom l ψ ρ_tr m k := by
  simp [lmmseDenom_def, rowGain]

private lemma channelVec_rowGain {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (m : Fin M)
    (k : Fin K) (n : Fin N) (ω : ChannelSampleSpace M K N τ_tr) :
    channelVec (rowGain l m) m k n ω = channelVec l m k n ω := by
  simp [channelVec_def, rowGain]

private lemma processedSignal_rowGain {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (ω : ChannelSampleSpace M K N τ_tr) :
    processedSignal (rowGain l m) ψ ρ_tr m k n ω = processedSignal l ψ ρ_tr m k n ω := by
  simp [processedSignal_def, channelVec_def, rowGain]

private lemma lmmseEstimate_rowGain {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (ω : ChannelSampleSpace M K N τ_tr) :
    lmmseEstimate (rowGain l m) ψ ρ_tr m k n ω = lmmseEstimate l ψ ρ_tr m k n ω := by
  simp [lmmseEstimate_def, lmmseScale_def, lmmseDenom_rowGain, processedSignal_rowGain, rowGain]

private lemma estError_rowGain {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (ω : ChannelSampleSpace M K N τ_tr) :
    estError (rowGain l m) ψ ρ_tr m k n ω = estError l ψ ρ_tr m k n ω := by
  simp [estError_def, channelVec_rowGain, lmmseEstimate_rowGain]

/-! ### Proper Complex Gaussian Laws for Aggregate and Per-AP Vectors -/

/-- The identity map on `ChannelSampleSpace M K N τ_tr` has centered standard proper complex
Gaussian law `CN(0, I)` under `channelMeasure M K N τ_tr`. -/
theorem hasLaw_channelMeasure (M K N τ_tr : ℕ) :
    HasLaw (id : ChannelSampleSpace M K N τ_tr → ChannelSampleSpace M K N τ_tr)
      (properComplexGaussianMeasure (0 : ChannelIdx M K N τ_tr → ℂ) 1)
      (channelMeasure M K N τ_tr) := by
  refine ⟨aemeasurable_id, ?_⟩
  rw [channelMeasure_def, Measure.map_id]

/-- Any complex linear image `ω ↦ A *ᵥ ω` of `channelMeasure M K N τ_tr` is centered proper complex
Gaussian with covariance `A * Aᴴ`. -/
theorem hasLaw_mulVec_channelMeasure {M K N τ_tr : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ (ChannelIdx M K N τ_tr) ℂ) :
    HasLaw (fun ω ↦ A *ᵥ ω) (properComplexGaussianMeasure 0 (A * Aᴴ))
      (channelMeasure M K N τ_tr) := by
  simpa only [id_eq, Matrix.mulVec_zero, add_zero, Matrix.mul_one] using
    (hasLaw_channelMeasure M K N τ_tr).affine_properComplexGaussianMeasure
      Matrix.PosSemidef.one A 0

/-- Under nonnegative large-scale fading coefficients `0 ≤ l m k`, the aggregated true channel
vector `aggChannelVec l k` is centered proper complex Gaussian with covariance
`covChannelMat N l k`. -/
theorem hasLaw_aggChannelVec {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ} {k : Fin K}
    (hl : ∀ m, 0 ≤ l m k) :
    HasLaw (aggChannelVec l k) (properComplexGaussianMeasure 0 (covChannelMat N l k))
      (channelMeasure M K N τ_tr) := by
  rw [← channelProjMat_mul_conjTranspose N τ_tr k hl]
  simpa only [channelProjMat_mulVec] using
    hasLaw_mulVec_channelMeasure (channelProjMat N τ_tr l k)

/-- Under `1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative large-scale fading coefficients `l`, and unit-norm
pilot `ψ k`, the aggregated projected training observation `processedProjMat N l ψ ρ_tr k *ᵥ ω`
is centered proper complex Gaussian with covariance `lmmseDenomMat N l ψ ρ_tr k`. -/
theorem hasLaw_processedAgg {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} {k : Fin K}
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ m i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    HasLaw (fun ω ↦ processedProjMat N l ψ ρ_tr k *ᵥ ω)
      (properComplexGaussianMeasure 0 (lmmseDenomMat N l ψ ρ_tr k))
      (channelMeasure M K N τ_tr) := by
  rw [← processedProjMat_mul_conjTranspose N ψ hτ hρ hl hψk]
  exact hasLaw_mulVec_channelMeasure (processedProjMat N l ψ ρ_tr k)

/-- Under `1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative large-scale fading coefficients `l`, and unit-norm
pilot `ψ k`, the aggregated LMMSE channel estimate `aggLmmseEstimate l ψ ρ_tr k` is centered
proper complex Gaussian with covariance `covEstMat N l ψ ρ_tr k`. -/
theorem hasLaw_aggLmmseEstimate {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} {k : Fin K}
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ m i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    HasLaw (aggLmmseEstimate l ψ ρ_tr k)
      (properComplexGaussianMeasure 0 (covEstMat N l ψ ρ_tr k))
      (channelMeasure M K N τ_tr) := by
  rw [← estProjMat_mul_conjTranspose N ψ hτ hρ hl hψk]
  simpa only [estProjMat_mulVec] using
    hasLaw_mulVec_channelMeasure (estProjMat N l ψ ρ_tr k)

/-- Under `1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative large-scale fading coefficients `l`, and unit-norm
pilot `ψ k`, the aggregated LMMSE estimation error `aggEstError l ψ ρ_tr k` is centered proper
complex Gaussian with covariance `covChannelMat N l k - covEstMat N l ψ ρ_tr k`. -/
theorem hasLaw_aggEstError {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} {k : Fin K}
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ m i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    HasLaw (aggEstError l ψ ρ_tr k)
      (properComplexGaussianMeasure 0 (covChannelMat N l k - covEstMat N l ψ ρ_tr k))
      (channelMeasure M K N τ_tr) := by
  rw [← errProjMat_mul_conjTranspose N ψ hτ hρ hl hψk]
  simpa only [errProjMat_mulVec] using
    hasLaw_mulVec_channelMeasure (errProjMat N l ψ ρ_tr k)

/-- Under `0 ≤ l m k`, the per-AP true channel vector `n ↦ channelVec l m k n ω` is centered
proper complex Gaussian with scalar covariance `(l m k : ℂ) • 1`. -/
theorem hasLaw_apChannelVec {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    (m : Fin M) {k : Fin K} (hl : 0 ≤ l m k) :
    HasLaw (fun ω (n : Fin N) ↦ channelVec l m k n ω)
      (properComplexGaussianMeasure 0 ((l m k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
      (channelMeasure M K N τ_tr) := by
  have hl' : ∀ m', 0 ≤ rowGain l m m' k := fun _ ↦ hl
  have hsub : (covChannelMat N (rowGain l m) k).submatrix (fun n : Fin N ↦ (m, n))
      (fun n : Fin N ↦ (m, n)) = (l m k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j; simp [rowGain, Matrix.one_apply]
  have heq : (fun (ω : ChannelSampleSpace M K N τ_tr) (n : Fin N) ↦
      aggChannelVec (rowGain l m) k ω (m, n)) = fun ω n ↦ channelVec l m k n ω :=
    funext fun ω ↦ funext fun n ↦ by simp [aggChannelVec_apply, channelVec_rowGain]
  have hzero : (0 : Fin M × Fin N → ℂ) ∘ (fun n : Fin N ↦ (m, n)) = 0 := rfl
  have hres := (hasLaw_aggChannelVec (N := N) (τ_tr := τ_tr) hl').comp_properComplexGaussianMeasure
    (covChannelMat_posSemidef N k hl') (fun n : Fin N ↦ (m, n))
  rw [hzero, hsub] at hres
  simpa only [Function.comp_def, heq] using hres

/-- Under `1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative `l m i`, and unit-norm pilot `ψ k`, the per-AP
LMMSE channel estimate `n ↦ lmmseEstimate l ψ ρ_tr m k n ω` is centered proper complex Gaussian
with scalar covariance `(estVar l ψ ρ_tr m k : ℂ) • 1`. -/
theorem hasLaw_apLmmseEstimate {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) {k : Fin K}
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    HasLaw (fun ω (n : Fin N) ↦ lmmseEstimate l ψ ρ_tr m k n ω)
      (properComplexGaussianMeasure 0
        ((estVar l ψ ρ_tr m k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
      (channelMeasure M K N τ_tr) := by
  have hl' : ∀ m' i, 0 ≤ rowGain l m m' i := fun _ i ↦ hl i
  have hsub : (covEstMat N (rowGain l m) ψ ρ_tr k).submatrix (fun n : Fin N ↦ (m, n))
      (fun n : Fin N ↦ (m, n)) =
      (estVar l ψ ρ_tr m k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j; simp [estVar_def, lmmseDenom_rowGain, Matrix.one_apply, rowGain]
  have heq : (fun (ω : ChannelSampleSpace M K N τ_tr) (n : Fin N) ↦
      aggLmmseEstimate (rowGain l m) ψ ρ_tr k ω (m, n)) =
      fun ω n ↦ lmmseEstimate l ψ ρ_tr m k n ω :=
    funext fun ω ↦ funext fun n ↦ by simp [aggLmmseEstimate_apply, lmmseEstimate_rowGain]
  have hzero : (0 : Fin M × Fin N → ℂ) ∘ (fun n : Fin N ↦ (m, n)) = 0 := rfl
  have hres := (hasLaw_aggLmmseEstimate (N := N) hτ hρ hl' hψk).comp_properComplexGaussianMeasure
    (covEstMat_posSemidef N ψ hτ hρ hl' k) (fun n : Fin N ↦ (m, n))
  rw [hzero, hsub] at hres
  simpa only [Function.comp_def, heq] using hres

/-- Under `1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative `l m i`, and unit-norm pilot `ψ k`, the per-AP
LMMSE estimation error `n ↦ estError l ψ ρ_tr m k n ω` is centered proper complex Gaussian with
scalar covariance `(errVar l ψ ρ_tr m k : ℂ) • 1`. -/
theorem hasLaw_apEstError {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) {k : Fin K}
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    HasLaw (fun ω (n : Fin N) ↦ estError l ψ ρ_tr m k n ω)
      (properComplexGaussianMeasure 0
        ((errVar l ψ ρ_tr m k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
      (channelMeasure M K N τ_tr) := by
  have hl' : ∀ m' i, 0 ≤ rowGain l m m' i := fun _ i ↦ hl i
  have hsub : (covChannelMat N (rowGain l m) k - covEstMat N (rowGain l m) ψ ρ_tr k).submatrix
      (fun n : Fin N ↦ (m, n)) (fun n : Fin N ↦ (m, n)) =
      (errVar l ψ ρ_tr m k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, errVar_def, estVar_def, lmmseDenom_rowGain, rowGain]
  have heq : (fun (ω : ChannelSampleSpace M K N τ_tr) (n : Fin N) ↦
      aggEstError (rowGain l m) ψ ρ_tr k ω (m, n)) = fun ω n ↦ estError l ψ ρ_tr m k n ω :=
    funext fun ω ↦ funext fun n ↦ by simp [aggEstError_apply, estError_rowGain]
  have hzero : (0 : Fin M × Fin N → ℂ) ∘ (fun n : Fin N ↦ (m, n)) = 0 := rfl
  have hres := (hasLaw_aggEstError (N := N) hτ hρ hl' hψk).comp_properComplexGaussianMeasure
    (covChannelMat_sub_covEstMat_posSemidef N ψ hτ hρ hl' hψk) (fun n : Fin N ↦ (m, n))
  rw [hzero, hsub] at hres
  simpa only [Function.comp_def, heq] using hres

/-! ### Coordinate-Level `MemLp` and Zero Means -/

private lemma memLp_mulVec_apply {M K N τ_tr : ℕ}
    (A : Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ) (q : Fin M × Fin N)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (A *ᵥ ω) q) p (channelMeasure M K N τ_tr) :=
  (hasLaw_mulVec_channelMeasure A).memLp_comp
    (memLp_apply_properComplexGaussianMeasure 0 (A * Aᴴ) q p hp)

/-- Every channel entry `channelVec l m k n` belongs to `L^p(channelMeasure M K N τ_tr)` for all
finite `p`. -/
theorem memLp_channelVec {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (n : Fin N) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (channelVec l m k n) p (channelMeasure M K N τ_tr) := by
  simpa only [channelProjMat_mulVec, aggChannelVec_apply] using
    memLp_mulVec_apply (channelProjMat N τ_tr l k) (m, n) hp

/-- Every processed uplink observation `processedSignal l ψ ρ_tr m k n` belongs to
`L^p(channelMeasure M K N τ_tr)` for all finite `p`. -/
theorem memLp_processedSignal {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (processedSignal l ψ ρ_tr m k n) p (channelMeasure M K N τ_tr) := by
  simpa only [processedProjMat_mulVec_apply] using
    memLp_mulVec_apply (processedProjMat N l ψ ρ_tr k) (m, n) hp

/-- Every LMMSE channel estimate `lmmseEstimate l ψ ρ_tr m k n` belongs to
`L^p(channelMeasure M K N τ_tr)` for all finite `p`. -/
theorem memLp_lmmseEstimate {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (lmmseEstimate l ψ ρ_tr m k n) p (channelMeasure M K N τ_tr) := by
  simpa only [estProjMat_mulVec, aggLmmseEstimate_apply] using
    memLp_mulVec_apply (estProjMat N l ψ ρ_tr k) (m, n) hp

/-- Every LMMSE estimation error `estError l ψ ρ_tr m k n` belongs to
`L^p(channelMeasure M K N τ_tr)` for all finite `p`. -/
theorem memLp_estError {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (estError l ψ ρ_tr m k n) p (channelMeasure M K N τ_tr) := by
  simpa only [errProjMat_mulVec, aggEstError_apply] using
    memLp_mulVec_apply (errProjMat N l ψ ρ_tr k) (m, n) hp

private lemma integral_mulVec {M K N τ_tr : ℕ}
    (A : Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ) :
    ∫ ω, A *ᵥ ω ∂channelMeasure M K N τ_tr = 0 := by
  have h := (hasLaw_mulVec_channelMeasure A).integral_comp measurable_id.aestronglyMeasurable
  change ∫ ω, A *ᵥ ω ∂channelMeasure M K N τ_tr = _ at h
  simp only [id_eq] at h
  rw [h, integral_id_properComplexGaussianMeasure]

private lemma integral_mulVec_apply {M K N τ_tr : ℕ}
    (A : Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ) (q : Fin M × Fin N) :
    ∫ ω, (A *ᵥ ω) q ∂channelMeasure M K N τ_tr = 0 := by
  have hint : Integrable (fun z : (Fin M × Fin N) → ℂ ↦ z)
      (properComplexGaussianMeasure 0 (A * Aᴴ)) :=
    (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  have h := (hasLaw_mulVec_channelMeasure A).integral_comp
    (continuous_apply q).aestronglyMeasurable
  change ∫ ω, (A *ᵥ ω) q ∂channelMeasure M K N τ_tr = _ at h
  rw [h]
  change ∫ z : (Fin M × Fin N) → ℂ,
      (ContinuousLinearMap.proj (R := ℝ) q : ((Fin M × Fin N) → ℂ) →L[ℝ] ℂ) z
      ∂properComplexGaussianMeasure 0 (A * Aᴴ) = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hint, integral_id_properComplexGaussianMeasure]
  rfl

/-- Every channel coefficient `channelVec l m k n` has zero mean under `channelMeasure`. -/
theorem integral_channelVec {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (n : Fin N) : ∫ ω, channelVec l m k n ω ∂channelMeasure M K N τ_tr = 0 := by
  simpa only [channelProjMat_mulVec, aggChannelVec_apply] using
    integral_mulVec_apply (channelProjMat N τ_tr l k) (m, n)

/-- Every processed uplink observation `processedSignal l ψ ρ_tr m k n` has zero mean under
`channelMeasure`. -/
theorem integral_processedSignal {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N) :
    ∫ ω, processedSignal l ψ ρ_tr m k n ω ∂channelMeasure M K N τ_tr = 0 := by
  simpa only [processedProjMat_mulVec_apply] using
    integral_mulVec_apply (processedProjMat N l ψ ρ_tr k) (m, n)

/-- Every LMMSE channel estimate `lmmseEstimate l ψ ρ_tr m k n` has zero mean under
`channelMeasure`. -/
theorem integral_lmmseEstimate {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N) :
    ∫ ω, lmmseEstimate l ψ ρ_tr m k n ω ∂channelMeasure M K N τ_tr = 0 := by
  simpa only [estProjMat_mulVec, aggLmmseEstimate_apply] using
    integral_mulVec_apply (estProjMat N l ψ ρ_tr k) (m, n)

/-- Every LMMSE estimation error `estError l ψ ρ_tr m k n` has zero mean under
`channelMeasure`. -/
theorem integral_estError {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N) :
    ∫ ω, estError l ψ ρ_tr m k n ω ∂channelMeasure M K N τ_tr = 0 := by
  simpa only [errProjMat_mulVec, aggEstError_apply] using
    integral_mulVec_apply (errProjMat N l ψ ρ_tr k) (m, n)

/-- The aggregated channel vector `aggChannelVec l k` has zero mean under `channelMeasure`. -/
theorem integral_aggChannelVec {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (k : Fin K) :
    ∫ ω, aggChannelVec l k ω ∂channelMeasure M K N τ_tr = 0 := by
  simpa only [channelProjMat_mulVec] using integral_mulVec (channelProjMat N τ_tr l k)

/-- The aggregated LMMSE channel estimate `aggLmmseEstimate l ψ ρ_tr k` has zero mean under
`channelMeasure`. -/
theorem integral_aggLmmseEstimate {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    ∫ ω, aggLmmseEstimate l ψ ρ_tr k ω ∂channelMeasure M K N τ_tr = 0 := by
  simpa only [estProjMat_mulVec] using integral_mulVec (estProjMat N l ψ ρ_tr k)

/-- The aggregated LMMSE estimation error `aggEstError l ψ ρ_tr k` has zero mean under
`channelMeasure`. -/
theorem integral_aggEstError {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    ∫ ω, aggEstError l ψ ρ_tr k ω ∂channelMeasure M K N τ_tr = 0 := by
  simpa only [errProjMat_mulVec] using integral_mulVec (errProjMat N l ψ ρ_tr k)

/-! ### Second Moments, Cross-Covariances, and LMMSE Equations -/

private lemma integral_mulVec_mul_star_mulVec {M K N τ_tr : ℕ}
    (A B : Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ) (p q : Fin M × Fin N) :
    ∫ ω, (A *ᵥ ω) p * star ((B *ᵥ ω) q) ∂channelMeasure M K N τ_tr = (A * Bᴴ) p q := by
  let L : Matrix ((Fin M × Fin N) ⊕ (Fin M × Fin N)) (ChannelIdx M K N τ_tr) ℂ :=
    Matrix.of fun x a ↦ Sum.elim (fun r ↦ A r a) (fun r ↦ B r a) x
  have hL := hasLaw_mulVec_channelMeasure L
  have hinl (ω : ChannelSampleSpace M K N τ_tr) : (L *ᵥ ω) (.inl p) = (A *ᵥ ω) p := by
    simp [L, Matrix.mulVec, dotProduct]
  have hinr (ω : ChannelSampleSpace M K N τ_tr) : (L *ᵥ ω) (.inr q) = (B *ᵥ ω) q := by
    simp [L, Matrix.mulVec, dotProduct]
  have hcov : (L * Lᴴ) (.inl p) (.inr q) = (A * Bᴴ) p q := by
    simp [L, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hae : AEStronglyMeasurable
      (fun z : ((Fin M × Fin N) ⊕ (Fin M × Fin N)) → ℂ ↦ z (.inl p) * star (z (.inr q)))
      (properComplexGaussianMeasure 0 (L * Lᴴ)) := by
    simpa only [Pi.zero_apply, sub_zero] using
      (integrable_mul_conj_sub_properComplexGaussianMeasure 0 (L * Lᴴ) (.inl p)
        (.inr q)).aestronglyMeasurable
  have hlaw := hL.integral_comp hae
  calc ∫ ω, (A *ᵥ ω) p * star ((B *ᵥ ω) q) ∂channelMeasure M K N τ_tr
      = ∫ ω, ((fun z : ((Fin M × Fin N) ⊕ (Fin M × Fin N)) → ℂ ↦
          z (.inl p) * star (z (.inr q))) ∘ (fun ω ↦ L *ᵥ ω)) ω
          ∂channelMeasure M K N τ_tr := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp [hinl, hinr]
    _ = ∫ z : ((Fin M × Fin N) ⊕ (Fin M × Fin N)) → ℂ, z (.inl p) * star (z (.inr q))
          ∂properComplexGaussianMeasure 0 (L * Lᴴ) := hlaw
    _ = (L * Lᴴ) (.inl p) (.inr q) := by
        simpa only [Pi.zero_apply, sub_zero] using
          integral_mul_conj_sub_properComplexGaussianMeasure 0
            (Matrix.posSemidef_self_mul_conjTranspose L) (.inl p) (.inr q)
    _ = (A * Bᴴ) p q := hcov

private lemma integral_normSq_mulVec_apply {M K N τ_tr : ℕ}
    (A : Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ) (q : Fin M × Fin N) :
    ∫ ω, ‖(A *ᵥ ω) q‖ ^ 2 ∂channelMeasure M K N τ_tr = ((A * Aᴴ) q q).re := by
  have hae : AEStronglyMeasurable (fun z : (Fin M × Fin N) → ℂ ↦ ‖z q‖ ^ 2)
      (properComplexGaussianMeasure 0 (A * Aᴴ)) := by
    simpa only [Pi.zero_apply, sub_zero] using
      (integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 (A * Aᴴ)
        q).aestronglyMeasurable
  have h := (hasLaw_mulVec_channelMeasure A).integral_comp hae
  change ∫ ω, ‖(A *ᵥ ω) q‖ ^ 2 ∂channelMeasure M K N τ_tr = _ at h
  rw [h]
  simpa only [Pi.zero_apply, sub_zero] using
    integral_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (Matrix.posSemidef_self_mul_conjTranspose A) q

private lemma integral_star_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω → ℂ) :
    ∫ ω, star (f ω) ∂μ = star (∫ ω, f ω ∂μ) := by
  change ∫ ω, starRingEnd ℂ (f ω) ∂μ = starRingEnd ℂ (∫ ω, f ω ∂μ)
  exact integral_conj

/-- Cross-covariance `E[h_{mk,n} * y_tilde_{mk,n}^*] = l_{mk}` under `0 ≤ l m k` and unit-norm
pilot `ψ k`. -/
theorem integral_channel_mul_conj_processed {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) (k : Fin K) (n : Fin N)
    (hl : 0 ≤ l m k) (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, channelVec l m k n ω * star (processedSignal l ψ ρ_tr m k n ω)
        ∂channelMeasure M K N τ_tr = (l m k : ℂ) := by
  have heq : (fun ω ↦ channelVec l m k n ω * star (processedSignal l ψ ρ_tr m k n ω)) =
      fun ω ↦ (channelProjMat N τ_tr l k *ᵥ ω) (m, n) *
        star ((processedProjMat N l ψ ρ_tr k *ᵥ ω) (m, n)) :=
    funext fun ω ↦ by simp [channelProjMat_mulVec, processedProjMat_mulVec_apply]
  rw [heq, integral_mulVec_mul_star_mulVec, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, channelProjMat_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, processedProjMat_apply_inl,
    and_self, pilotInner_self hψk, mul_one, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hl]

/-- Cross-covariance `E[h_{mk,n}^* * y_tilde_{mk,n}] = l_{mk}` under `0 ≤ l m k` and unit-norm
pilot `ψ k`. -/
theorem integral_conj_channel_mul_processed {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) (k : Fin K) (n : Fin N)
    (hl : 0 ≤ l m k) (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, star (channelVec l m k n ω) * processedSignal l ψ ρ_tr m k n ω
        ∂channelMeasure M K N τ_tr = (l m k : ℂ) := by
  have hstar : (fun ω ↦ star (channelVec l m k n ω) * processedSignal l ψ ρ_tr m k n ω) =
      fun ω ↦ star (channelVec l m k n ω * star (processedSignal l ψ ρ_tr m k n ω)) :=
    funext fun ω ↦ by simp [mul_comm]
  rw [hstar, integral_star_eq, integral_channel_mul_conj_processed m k n hl hψk]
  simp

/-- Second moment `E[‖h_{mk,n}‖^2] = l_{mk}` under `0 ≤ l m k`. -/
theorem integral_normSq_channelVec {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    (m : Fin M) (k : Fin K) (n : Fin N) (hl : 0 ≤ l m k) :
    ∫ ω, ‖channelVec l m k n ω‖ ^ 2 ∂channelMeasure M K N τ_tr = l m k := by
  have hl' : ∀ m', 0 ≤ rowGain l m m' k := fun _ ↦ hl
  have heq : (fun ω ↦ ‖channelVec l m k n ω‖ ^ 2) =
      fun ω ↦ ‖(channelProjMat N τ_tr (rowGain l m) k *ᵥ ω) (m, n)‖ ^ 2 :=
    funext fun ω ↦ by simp [channelProjMat_mulVec, channelVec_rowGain]
  rw [heq, integral_normSq_mulVec_apply, channelProjMat_mul_conjTranspose N τ_tr k hl']
  simp [rowGain]

/-- Second moment `E[‖y_tilde_{mk,n}‖^2] = d_{mk}` under `1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative
`l m i`, and unit-norm pilot `ψ k`. -/
theorem integral_normSq_processed {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) (k : Fin K) (n : Fin N)
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, ‖processedSignal l ψ ρ_tr m k n ω‖ ^ 2 ∂channelMeasure M K N τ_tr =
      lmmseDenom l ψ ρ_tr m k := by
  have hl' : ∀ m' i, 0 ≤ rowGain l m m' i := fun _ i ↦ hl i
  have heq : (fun ω ↦ ‖processedSignal l ψ ρ_tr m k n ω‖ ^ 2) =
      fun ω ↦ ‖(processedProjMat N (rowGain l m) ψ ρ_tr k *ᵥ ω) (m, n)‖ ^ 2 :=
    funext fun ω ↦ by simp [processedProjMat_mulVec_apply, processedSignal_rowGain]
  rw [heq, integral_normSq_mulVec_apply, processedProjMat_mul_conjTranspose N ψ hτ hρ hl' hψk]
  simp [lmmseDenom_def, rowGain, -Complex.ofReal_pow]

/-- Full cross-AP LMMSE orthogonality `E[h_hat_{m₁k,n₁} * e_tilde_{m₂k,n₂}^*] = 0` under
`1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative `l`, and unit-norm pilot `ψ k`. -/
theorem lmmse_orthogonality_cross {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m₁ m₂ : Fin M) (k : Fin K) (n₁ n₂ : Fin N)
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ m i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, lmmseEstimate l ψ ρ_tr m₁ k n₁ ω * star (estError l ψ ρ_tr m₂ k n₂ ω)
        ∂channelMeasure M K N τ_tr = 0 := by
  have heq : (fun ω ↦ lmmseEstimate l ψ ρ_tr m₁ k n₁ ω *
        star (estError l ψ ρ_tr m₂ k n₂ ω)) =
      fun ω ↦ (estProjMat N l ψ ρ_tr k *ᵥ ω) (m₁, n₁) *
        star ((errProjMat N l ψ ρ_tr k *ᵥ ω) (m₂, n₂)) :=
    funext fun ω ↦ by simp [estProjMat_mulVec, errProjMat_mulVec]
  rw [heq, integral_mulVec_mul_star_mulVec,
    estProjMat_mul_errProjMat_conjTranspose N ψ hτ hρ hl hψk]
  simp

/-- LMMSE orthogonality principle `E[h_hat_{mk,n}^* * e_tilde_{mk,n}] = 0` under `1 ≤ τ_tr`,
`0 < ρ_tr`, nonnegative `l m i`, and unit-norm pilot `ψ k`. -/
theorem lmmse_orthogonality {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) (k : Fin K) (n : Fin N)
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, star (lmmseEstimate l ψ ρ_tr m k n ω) * estError l ψ ρ_tr m k n ω
        ∂channelMeasure M K N τ_tr = 0 := by
  have hl' : ∀ m' i, 0 ≤ rowGain l m m' i := fun _ i ↦ hl i
  have hstar : (fun ω ↦ star (lmmseEstimate l ψ ρ_tr m k n ω) * estError l ψ ρ_tr m k n ω) =
      fun ω ↦ star (lmmseEstimate (rowGain l m) ψ ρ_tr m k n ω *
        star (estError (rowGain l m) ψ ρ_tr m k n ω)) :=
    funext fun ω ↦ by simp [lmmseEstimate_rowGain, estError_rowGain, mul_comm]
  rw [hstar, integral_star_eq, lmmse_orthogonality_cross m m k n n hτ hρ hl' hψk, star_zero]

/-- Second moment of the LMMSE channel estimate `E[‖h_hat_{mk,n}‖^2] = σ_{mk}^2` under
`1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative `l m i`, and unit-norm pilot `ψ k`. -/
theorem integral_normSq_lmmseEstimate {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) (k : Fin K) (n : Fin N)
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, ‖lmmseEstimate l ψ ρ_tr m k n ω‖ ^ 2 ∂channelMeasure M K N τ_tr =
      estVar l ψ ρ_tr m k := by
  have hl' : ∀ m' i, 0 ≤ rowGain l m m' i := fun _ i ↦ hl i
  have heq : (fun ω ↦ ‖lmmseEstimate l ψ ρ_tr m k n ω‖ ^ 2) =
      fun ω ↦ ‖(estProjMat N (rowGain l m) ψ ρ_tr k *ᵥ ω) (m, n)‖ ^ 2 :=
    funext fun ω ↦ by simp [estProjMat_mulVec, lmmseEstimate_rowGain]
  rw [heq, integral_normSq_mulVec_apply, estProjMat_mul_conjTranspose N ψ hτ hρ hl' hψk]
  simp [estVar_def, lmmseDenom_rowGain, rowGain, -Complex.ofReal_pow]

/-- Second moment of the LMMSE estimation error `E[‖e_tilde_{mk,n}‖^2] = σ_tilde_{mk}^2` under
`1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative `l m i`, and unit-norm pilot `ψ k`. -/
theorem integral_normSq_estError {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) (k : Fin K) (n : Fin N)
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, ‖estError l ψ ρ_tr m k n ω‖ ^ 2 ∂channelMeasure M K N τ_tr =
      errVar l ψ ρ_tr m k := by
  have hl' : ∀ m' i, 0 ≤ rowGain l m m' i := fun _ i ↦ hl i
  have heq : (fun ω ↦ ‖estError l ψ ρ_tr m k n ω‖ ^ 2) =
      fun ω ↦ ‖(errProjMat N (rowGain l m) ψ ρ_tr k *ᵥ ω) (m, n)‖ ^ 2 :=
    funext fun ω ↦ by simp [errProjMat_mulVec, estError_rowGain]
  rw [heq, integral_normSq_mulVec_apply, errProjMat_mul_conjTranspose N ψ hτ hρ hl' hψk]
  simp [errVar_def, estVar_def, lmmseDenom_rowGain, rowGain, -Complex.ofReal_pow]

/-- Channel-estimate cross-covariance `E[h_{mk,n}^* * h_hat_{mk,n}] = σ_{mk}^2` under
`0 ≤ l m k` and unit-norm pilot `ψ k`. -/
theorem integral_conj_channel_mul_lmmseEstimate {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) (k : Fin K) (n : Fin N)
    (hl : 0 ≤ l m k) (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, star (channelVec l m k n ω) * lmmseEstimate l ψ ρ_tr m k n ω
        ∂channelMeasure M K N τ_tr = (estVar l ψ ρ_tr m k : ℂ) := by
  have heq : (fun ω ↦ star (channelVec l m k n ω) * lmmseEstimate l ψ ρ_tr m k n ω) =
      fun ω ↦ (lmmseScale l ψ ρ_tr m k : ℂ) *
        (star (channelVec l m k n ω) * processedSignal l ψ ρ_tr m k n ω) :=
    funext fun ω ↦ by simp [lmmseEstimate_def]; ring
  rw [heq, integral_const_mul, integral_conj_channel_mul_processed m k n hl hψk,
    lmmseScale_def, estVar_def]
  push_cast; ring

/-- LMMSE estimator identity `E[h_{mk,n} * y_tilde_{mk,n}^*] * (E[‖y_tilde_{mk,n}‖^2])⁻¹ *
y_tilde_{mk,n} = h_hat_{mk,n}` under `1 ≤ τ_tr`, `0 < ρ_tr`, nonnegative `l m i`, and unit-norm
pilot `ψ k`. -/
theorem lmmseEstimate_eq_cov_mul_inv {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (m : Fin M) (k : Fin K) (n : Fin N)
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ i, 0 ≤ l m i)
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) (ω : ChannelSampleSpace M K N τ_tr) :
    (∫ ω', channelVec l m k n ω' * star (processedSignal l ψ ρ_tr m k n ω')
        ∂channelMeasure M K N τ_tr) *
      ((∫ ω', ‖processedSignal l ψ ρ_tr m k n ω'‖ ^ 2
          ∂channelMeasure M K N τ_tr : ℝ) : ℂ)⁻¹ *
      processedSignal l ψ ρ_tr m k n ω =
      lmmseEstimate l ψ ρ_tr m k n ω := by
  rw [integral_channel_mul_conj_processed m k n (hl k) hψk,
    integral_normSq_processed m k n hτ hρ hl hψk, lmmseEstimate_def, lmmseScale_def]
  push_cast
  rw [div_eq_mul_inv]

end

end Papers.arxiv_2604_06657
