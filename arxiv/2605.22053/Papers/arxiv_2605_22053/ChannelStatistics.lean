module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Stacked
   Intelligent Metasurface-Assisted Fluid Antenna Systems: Outage Probability", arXiv:2605.22053
   (v1), https://arxiv.org/abs/2605.22053. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22053.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Rice
public import TauCeti.Probability.Distributions.NoncentralChi.PDF

/-!
# Effective Channel Statistics and Rician Envelope Densities for SIM–FAS

Formalizes the statistical distribution of the effective SIM-precoded fluid-antenna port channels,
the joint BDMA channel probability space, and the conditional and marginal Rician envelope
densities under the block-diagonal matrix approximation (BDMA):

1. **Effective channel decomposition and proper complex Gaussian projection**:
   decomposes the $k$-th port complex gain $\mathbf{h}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}$
   within the $b$-th BDMA block into the deterministic line-of-sight (LoS) projection $\delta$,
   the intra-block common component $\mu_b Z_1$, and the per-port independent component
   $\sqrt{1 - \mu_b^2}\,Z_2$; proves that the linear projection
   $z \mapsto z^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}$ of a circularly symmetric complex Gaussian
   vector $\mathcal{CN}(\mathbf{0}, \frac{\alpha}{K+1}\mathbf{I}_M)$ has 1D proper complex Gaussian
   law $\mathcal{CN}(0, \tilde{\sigma}^2)$ with effective variance
   $\tilde{\sigma}^2 = \frac{\alpha}{K+1}\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$; and derives the
   canonical Rician (`TauCeti.Probability.noncentralChiMeasure 2`) modulus laws of
   $\Delta_b = |\delta + \mu_b Z_1|$ and conditioned $C_k = |w + \sqrt{1 - \mu_b^2}\,Z_2|$.
2. **Conditional and marginal Rician envelope densities**:
   bridges `condPortEnvelopePDF` ($f_{C_k \mid \Delta_b}(r_k \mid r_b)$) and
   `blockCommonEnvelopePDF` ($f_{\Delta_b}(r_b)$) to
   `TauCeti.Probability.noncentralChiPDFReal 2`, establishing nonnegativity, strict positivity on
   $(0, \infty)$, integrability, unit total probability mass
   $\int_0^\infty f_{C_k \mid \Delta_b}(r_k \mid r_b)\,\mathrm{d}r_k = 1$ and
   $\int_0^\infty f_{\Delta_b}(r_b)\,\mathrm{d}r_b = 1$, and the product structure of the
   conditional joint block density `jointCondBlockEnvelopePDF`.
3. **Joint BDMA probability measure and conditional block law**:
   constructs the product probability measure `bdmaChannelMeasure` for the mutually independent
   common block vectors $\tilde{\mathbf{h}}_b \sim \mathcal{CN}(\mathbf{0},
   \frac{\alpha}{K+1}\mathbf{I}_M)$ and per-port vectors $\mathbf{e}_{b,k} \sim
   \mathcal{CN}(\mathbf{0}, \frac{\alpha}{K+1}\mathbf{I}_M)$, and proves that conditioned on
   $\tilde{\mathbf{h}}_b$, the port envelopes within block $b$ are jointly distributed with product
   conditional CDFs and conditional density `jointCondBlockEnvelopePDF`.

## Main declarations

* `Papers.«arxiv-2605.22053».portComplexGain_bdmaEquivChannel`,
  `Papers.«arxiv-2605.22053».effectiveVariance_nonneg`,
  `Papers.«arxiv-2605.22053».effectiveVariance_pos`,
  `Papers.«arxiv-2605.22053».map_dotProduct_properComplexGaussianMeasure`,
  `Papers.«arxiv-2605.22053».map_norm_affine_dotProduct_properComplexGaussianMeasure`,
  `Papers.«arxiv-2605.22053».map_blockCommonEnvelope_properComplexGaussianMeasure`,
  `Papers.«arxiv-2605.22053».map_condPortEnvelope_properComplexGaussianMeasure`.
* `Papers.«arxiv-2605.22053».condPortEnvelopePDF_eq_noncentralChiPDFReal`,
  `Papers.«arxiv-2605.22053».condPortEnvelopePDF_nonneg`,
  `Papers.«arxiv-2605.22053».condPortEnvelopePDF_pos`,
  `Papers.«arxiv-2605.22053».integrableOn_condPortEnvelopePDF_Ioi`,
  `Papers.«arxiv-2605.22053».integral_condPortEnvelopePDF_eq_one`.
* `Papers.«arxiv-2605.22053».blockCommonEnvelopePDF_eq_noncentralChiPDFReal`,
  `Papers.«arxiv-2605.22053».blockCommonEnvelopePDF_nonneg`,
  `Papers.«arxiv-2605.22053».blockCommonEnvelopePDF_pos`,
  `Papers.«arxiv-2605.22053».integrableOn_blockCommonEnvelopePDF_Ioi`,
  `Papers.«arxiv-2605.22053».integral_blockCommonEnvelopePDF_eq_one`,
  `Papers.«arxiv-2605.22053».jointCondBlockEnvelopePDF_nonneg`,
  `Papers.«arxiv-2605.22053».jointCondBlockEnvelopePDF_pos`,
  `Papers.«arxiv-2605.22053».jointCondBlockEnvelopePDF_const`.
* `Papers.«arxiv-2605.22053».nlosVecMeasure`,
  `Papers.«arxiv-2605.22053».bdmaBlockMeasure`,
  `Papers.«arxiv-2605.22053».bdmaChannelMeasure`,
  `Papers.«arxiv-2605.22053».bdmaPortGain`,
  `Papers.«arxiv-2605.22053».bdmaPortGainVec`,
  `Papers.«arxiv-2605.22053».condPortEnvelopes_measure_le`,
  `Papers.«arxiv-2605.22053».condPortEnvelopes_measure_lt`.

## Source correspondence

* `FAS_SIM_SPL.tex` (`arXiv:2605.22053v1`, Section II–III):
  - `\label{eq:h_equiv}` (Eq. (7)), `\label{eq:effective_channel}` (Eq. (10)), Eq. (11):
    `portComplexGain_bdmaEquivChannel`, `effectiveVariance_nonneg`, `effectiveVariance_pos`,
    `map_dotProduct_properComplexGaussianMeasure`,
    `map_norm_affine_dotProduct_properComplexGaussianMeasure`,
    `map_blockCommonEnvelope_properComplexGaussianMeasure`,
    `map_condPortEnvelope_properComplexGaussianMeasure`, `nlosVecMeasure`, `bdmaBlockMeasure`,
    `bdmaChannelMeasure`, `bdmaPortGain`, `bdmaPortGainVec`.
  - `\label{eq:ak_pdf}` (Eq. (12)): `integrableOn_noncentralChiPDFReal`,
    `setIntegral_noncentralChiPDFReal_eq_measureReal`,
    `integral_noncentralChiPDFReal_Ioi_eq_one`, `condPortEnvelopePDF_eq_noncentralChiPDFReal`,
    `condPortEnvelopePDF_nonneg`, `condPortEnvelopePDF_pos`,
    `integrableOn_condPortEnvelopePDF_Ioi`, `integral_condPortEnvelopePDF_eq_one`.
  - `\label{eq:lambda_pdf}` (Eq. (13)): `blockCommonEnvelopePDF_eq_noncentralChiPDFReal`,
    `blockCommonEnvelopePDF_nonneg`, `blockCommonEnvelopePDF_pos`,
    `integrableOn_blockCommonEnvelopePDF_Ioi`, `integral_blockCommonEnvelopePDF_eq_one`.
  - `\label{eq:joint_pdf_Ak}` (Eq. (14)): `jointCondBlockEnvelopePDF_nonneg`,
    `jointCondBlockEnvelopePDF_pos`, `jointCondBlockEnvelopePDF_const`,
    `condPortEnvelopes_measure_le`, `condPortEnvelopes_measure_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_22053

open MeasureTheory ProbabilityTheory Filter Set Complex Matrix TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder Real Topology ENNReal NNReal

/-! ### 1. Effective channel decomposition and complex Gaussian projection -/

section EffectiveChannelAndGaussian

variable {M : ℕ}

/-- Decomposes the complex port gain $\mathbf{h}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}$ of the
equivalent BDMA channel into the deterministic LoS component $\delta$, the intra-block common
component $\mu_b (\tilde{\mathbf{h}}_b^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}})$, and the per-port
independent component $\sqrt{1 - \mu_b^2}\,(\mathbf{e}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}})$. -/
theorem portComplexGain_bdmaEquivChannel (α K μb : ℝ)
    (hBar hTildeB eK gSIM : Fin M → ℂ) :
    portComplexGain (bdmaEquivChannel α K μb hBar hTildeB eK) gSIM =
      losComponent α K hBar gSIM + (μb : ℂ) * (hTildeB ⬝ᵥ gSIM) +
        (Real.sqrt (1 - μb ^ 2) : ℂ) * (eK ⬝ᵥ gSIM) := by
  rw [portComplexGain_def, bdmaEquivChannel_def, losComponent_def,
    add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- The effective NLoS variance
$\tilde{\sigma}^2 = \frac{\alpha}{K+1}\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$ is nonnegative whenever
$\alpha \ge 0$ and $K \ge 0$. -/
theorem effectiveVariance_nonneg {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (gSIM : Fin M → ℂ) :
    0 ≤ effectiveVariance α K gSIM := by
  rw [effectiveVariance_def]
  refine mul_nonneg (div_nonneg hα (by linarith)) ?_
  exact Finset.sum_nonneg fun m _ ↦ sq_nonneg ‖gSIM m‖

/-- The effective NLoS variance
$\tilde{\sigma}^2 = \frac{\alpha}{K+1}\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$ is strictly positive
whenever $\alpha > 0$, $K \ge 0$, and $\mathbf{g}_{\mathrm{SIM}} \ne 0$. -/
theorem effectiveVariance_pos {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0) :
    0 < effectiveVariance α K gSIM := by
  rw [effectiveVariance_def]
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hg
  have hsum : 0 < ∑ i : Fin M, ‖gSIM i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖gSIM i‖)
      ⟨m, Finset.mem_univ m, sq_pos_of_pos (norm_pos_iff.mpr hm)⟩
  exact mul_pos (div_pos hα (by linarith)) hsum

/-- Positive semidefiniteness of the isotropic NLoS channel covariance matrix
$\frac{\alpha}{K+1}\mathbf{I}_M$ for $\alpha \ge 0$ and $K \ge 0$. -/
theorem posSemidef_nlosChannelCovariance {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K) :
    ((α / (K + 1) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  have hcast : (α / (K + 1) : ℂ) = ((α / (K + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.coe_smul]
  exact Matrix.PosSemidef.one.smul (div_nonneg hα (by linarith))

private theorem scaledProj_covariance_eq (α K a : ℝ) (gSIM : Fin M → ℂ) :
    (Matrix.of fun _ : Fin 1 ↦ fun m : Fin M ↦ (a : ℂ) * gSIM m) *
      ((α / (K + 1) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *
      (Matrix.of fun _ : Fin 1 ↦ fun m : Fin M ↦ (a : ℂ) * gSIM m)ᴴ =
      Matrix.of fun _ _ : Fin 1 ↦ (a ^ 2 * effectiveVariance α K gSIM : ℂ) := by
  ext i j
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, effectiveVariance_def]
  have hterm : ∀ m : Fin M,
      (a : ℂ) * gSIM m * star ((a : ℂ) * gSIM m) = (a : ℂ) ^ 2 * (‖gSIM m‖ : ℂ) ^ 2 := by
    intro m
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hnorm : gSIM m * (starRingEnd ℂ) (gSIM m) = (‖gSIM m‖ : ℂ) ^ 2 :=
      Complex.mul_conj' (gSIM m)
    linear_combination (a : ℂ) ^ 2 * hnorm
  simp_rw [hterm, ← Finset.mul_sum]
  push_cast
  ring

/-- Affine linear projection of a circularly symmetric proper complex Gaussian vector
$\mathcal{CN}(\mathbf{0}, \frac{\alpha}{K+1}\mathbf{I}_M)$ along $\mathbf{g}_{\mathrm{SIM}}$ with
real scale $a$ and complex offset $c$ has 1D proper complex Gaussian law
$\mathcal{CN}(c, a^2 \tilde{\sigma}^2)$. -/
theorem map_affine_dotProduct_properComplexGaussianMeasure {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (a : ℝ) (c : ℂ) (gSIM : Fin M → ℂ) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((α / (K + 1) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map
        (fun z : Fin M → ℂ ↦ fun _ : Fin 1 ↦ c + (a : ℂ) * (z ⬝ᵥ gSIM)) =
      properComplexGaussianMeasure (fun _ : Fin 1 ↦ c)
        (Matrix.of fun _ _ : Fin 1 ↦ (a ^ 2 * effectiveVariance α K gSIM : ℂ)) := by
  let L : Matrix (Fin 1) (Fin M) ℂ := Matrix.of fun _ m ↦ (a : ℂ) * gSIM m
  have hmap : (fun z : Fin M → ℂ ↦ fun _ : Fin 1 ↦ c + (a : ℂ) * (z ⬝ᵥ gSIM)) =
      fun z : Fin M → ℂ ↦ L *ᵥ z + fun _ : Fin 1 ↦ c := by
    ext z i
    simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
    rw [Finset.mul_sum]
    ac_rfl
  rw [hmap, map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ)
    (posSemidef_nlosChannelCovariance hα hK) L (fun _ : Fin 1 ↦ c),
    Matrix.mulVec_zero, zero_add, scaledProj_covariance_eq α K a gSIM]

/-- Linear projection theorem for $Z_1 = \tilde{\mathbf{h}}_b^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}$
and $Z_2 = \mathbf{e}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}$: when a random vector in
$\mathbb{C}^M$ follows $\mathcal{CN}(\mathbf{0}, \frac{\alpha}{K+1}\mathbf{I}_M)$, its inner product
with $\mathbf{g}_{\mathrm{SIM}}$ follows the 1D proper complex Gaussian distribution
$\mathcal{CN}(0, \tilde{\sigma}^2)$ with variance
$\tilde{\sigma}^2 = \frac{\alpha}{K+1}\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$. -/
theorem map_dotProduct_properComplexGaussianMeasure {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (gSIM : Fin M → ℂ) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((α / (K + 1) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map
        (fun z : Fin M → ℂ ↦ fun _ : Fin 1 ↦ z ⬝ᵥ gSIM) =
      properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        (Matrix.of fun _ _ : Fin 1 ↦ (effectiveVariance α K gSIM : ℂ)) := by
  have h := map_affine_dotProduct_properComplexGaussianMeasure hα hK 1 0 gSIM
  have h0 : (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 := rfl
  simpa only [Complex.ofReal_one, one_mul, zero_add, one_pow, h0] using h

/-- Rice modulus law for an affine-shifted complex Gaussian projection
$|c + a(\mathbf{z}^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}})|$ under
$\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \frac{\alpha}{K+1}\mathbf{I}_M)$. -/
theorem map_norm_affine_dotProduct_properComplexGaussianMeasure {α K a : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (ha : a ≠ 0) (c : ℂ) {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((α / (K + 1) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map
        (fun z : Fin M → ℂ ↦ ‖c + (a : ℂ) * (z ⬝ᵥ gSIM)‖) =
      noncentralChiMeasure 2
        (‖c‖₊ / (Real.sqrt (a ^ 2 * effectiveVariance α K gSIM / 2)).toNNReal)
        (Real.sqrt (a ^ 2 * effectiveVariance α K gSIM / 2)) := by
  have hvar : 0 < a ^ 2 * effectiveVariance α K gSIM :=
    mul_pos (sq_pos_of_ne_zero ha) (effectiveVariance_pos hα hK hg)
  have hre : ((a ^ 2 * effectiveVariance α K gSIM : ℂ)).re =
      a ^ 2 * effectiveVariance α K gSIM := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hC1 : (Matrix.of fun _ _ : Fin 1 ↦
      (a ^ 2 * effectiveVariance α K gSIM : ℂ)).PosSemidef := by
    have heq : (Matrix.of fun _ _ : Fin 1 ↦
        (a ^ 2 * effectiveVariance α K gSIM : ℂ)) =
        (a ^ 2 * effectiveVariance α K gSIM) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      fin_cases i
      fin_cases j
      simp [← Complex.coe_smul]
    rw [heq]
    exact Matrix.PosSemidef.one.smul hvar.le
  have hcomp : (fun z : Fin M → ℂ ↦ ‖c + (a : ℂ) * (z ⬝ᵥ gSIM)‖) =
      (fun w : Fin 1 → ℂ ↦ ‖w 0‖) ∘
        (fun z : Fin M → ℂ ↦ fun _ : Fin 1 ↦ c + (a : ℂ) * (z ⬝ᵥ gSIM)) := by rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_affine_dotProduct_properComplexGaussianMeasure hα.le hK a c gSIM,
    map_norm_eval_properComplexGaussianMeasure (fun _ : Fin 1 ↦ c) hC1 0
      (by simpa [hre] using hvar)]
  simp only [Matrix.of_apply, hre]

/-- Marginal Rician law of the common intra-block envelope
$\Delta_b = |\delta + \mu_b(\tilde{\mathbf{h}}_b^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}})|$ when
$\tilde{\mathbf{h}}_b \sim \mathcal{CN}(\mathbf{0}, \frac{\alpha}{K+1}\mathbf{I}_M)$. -/
theorem map_blockCommonEnvelope_properComplexGaussianMeasure {α K μb : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hμ : μb ≠ 0) (hBar : Fin M → ℂ)
    {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((α / (K + 1) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map
        (fun hTildeB : Fin M → ℂ ↦
          ‖losComponent α K hBar gSIM + (μb : ℂ) * (hTildeB ⬝ᵥ gSIM)‖) =
      noncentralChiMeasure 2
        (‖losComponent α K hBar gSIM‖₊ /
          (Real.sqrt (effectiveVariance α K gSIM * μb ^ 2 / 2)).toNNReal)
        (Real.sqrt (effectiveVariance α K gSIM * μb ^ 2 / 2)) := by
  simpa [mul_comm (μb ^ 2)] using
    map_norm_affine_dotProduct_properComplexGaussianMeasure hα hK hμ
      (losComponent α K hBar gSIM) hg

/-- Conditional Rician law of the port envelope
$C_k = |w + \sqrt{1 - \mu_b^2}\,(\mathbf{e}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}})|$ given the
conditioned intra-block complex value $w = \delta + \mu_b Z_1$ with $|w| = r_b$, when
$\mathbf{e}_k \sim \mathcal{CN}(\mathbf{0}, \frac{\alpha}{K+1}\mathbf{I}_M)$. -/
theorem map_condPortEnvelope_properComplexGaussianMeasure {α K μb : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hμ : |μb| < 1) (w : ℂ)
    {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((α / (K + 1) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map
        (fun eK : Fin M → ℂ ↦
          ‖w + (Real.sqrt (1 - μb ^ 2) : ℂ) * (eK ⬝ᵥ gSIM)‖) =
      noncentralChiMeasure 2
        (‖w‖₊ / (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)).toNNReal)
        (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)) := by
  have h1μ : 0 < 1 - μb ^ 2 := by
    rw [sub_pos, ← sq_abs]
    nlinarith [abs_nonneg μb]
  have hsqrt_ne : Real.sqrt (1 - μb ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1μ).ne'
  have hlaw := map_norm_affine_dotProduct_properComplexGaussianMeasure hα hK hsqrt_ne w hg
  rwa [Real.sq_sqrt h1μ.le, mul_comm (1 - μb ^ 2)] at hlaw

end EffectiveChannelAndGaussian

/-! ### 2. Conditional and marginal Rician envelope probability density functions -/

section RicianEnvelopePDFs

private theorem one_sub_sq_pos_of_abs_lt_one {μb : ℝ} (hμ : |μb| < 1) :
    0 < 1 - μb ^ 2 := by
  rw [sub_pos, ← sq_abs]
  nlinarith [abs_nonneg μb]

/-- `TauCeti.Probability.noncentralChiPDFReal` is integrable on any measurable set
$S \subseteq \mathbb{R}$ for degree $k > 0$ and scale $s > 0$. -/
theorem integrableOn_noncentralChiPDFReal (k : ℝ) (hk : 0 < k) (δ : ℝ≥0)
    {s : ℝ} (hs : 0 < s) (S : Set ℝ) (hS : MeasurableSet S) :
    IntegrableOn (noncentralChiPDFReal k δ s) S := by
  have := isProbabilityMeasure_noncentralChiMeasure (δ := δ) hk.le hs
  refine ⟨(measurable_noncentralChiPDFReal k δ s).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x ↦ noncentralChiPDFReal_nonneg k δ s x)]
  have hlt : noncentralChiMeasure k δ s S < ⊤ := measure_lt_top _ S
  rw [noncentralChiMeasure_eq_withDensity hk hs, withDensity_apply _ hS] at hlt
  simpa only [noncentralChiPDF_eq_ofReal] using hlt

/-- The integral of `TauCeti.Probability.noncentralChiPDFReal` over a measurable set $S$ coincides
with the real measure `(noncentralChiMeasure k δ s).real S`. -/
theorem setIntegral_noncentralChiPDFReal_eq_measureReal (k : ℝ) (hk : 0 < k) (δ : ℝ≥0)
    {s : ℝ} (hs : 0 < s) (S : Set ℝ) (hS : MeasurableSet S) :
    ∫ x in S, noncentralChiPDFReal k δ s x = (noncentralChiMeasure k δ s).real S := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ noncentralChiPDFReal_nonneg k δ s x)
    (measurable_noncentralChiPDFReal k δ s).aestronglyMeasurable,
    measureReal_def, noncentralChiMeasure_eq_withDensity hk hs, withDensity_apply _ hS]
  simp only [noncentralChiPDF_eq_ofReal]

/-- `TauCeti.Probability.noncentralChiPDFReal` integrates to $1$ over $(0, \infty)$ for $k > 0$ and
$s > 0$. -/
theorem integral_noncentralChiPDFReal_Ioi_eq_one (k : ℝ) (hk : 0 < k) (δ : ℝ≥0)
    {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), noncentralChiPDFReal k δ s x = 1 := by
  have := isProbabilityMeasure_noncentralChiMeasure (δ := δ) hk.le hs
  rw [setIntegral_noncentralChiPDFReal_eq_measureReal k hk δ hs (Ioi 0) measurableSet_Ioi]
  have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[noncentralChiMeasure k δ s] univ := by
    filter_upwards [ae_pos_noncentralChiMeasure hk δ s] with x hx
    simp [hx]
  rw [measureReal_congr hae, probReal_univ]

/-- Bridges the conditional port envelope PDF $f_{C_k \mid \Delta_b}(r_k \mid r_b)$ on $(0, \infty)$
to `TauCeti.Probability.noncentralChiPDFReal 2` with scale
$s = \sqrt{\tilde{\sigma}^2(1 - \mu_b^2) / 2}$ and noncentrality $r_b / s$. -/
theorem condPortEnvelopePDF_eq_noncentralChiPDFReal {σTildeSq μb rb rk : ℝ}
    (hσ : 0 < σTildeSq) (hμ : |μb| < 1) (hrb : 0 ≤ rb) (hrk : 0 < rk) :
    condPortEnvelopePDF σTildeSq μb rb rk =
      noncentralChiPDFReal 2
        (rb.toNNReal / (Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2)).toNNReal)
        (Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2)) rk := by
  have h1μ : 0 < 1 - μb ^ 2 := one_sub_sq_pos_of_abs_lt_one hμ
  have hvar : 0 < σTildeSq * (1 - μb ^ 2) := mul_pos hσ h1μ
  have hs : 0 < Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2) :=
    Real.sqrt_pos.mpr (half_pos hvar)
  rw [noncentralChiPDFReal_two_div_scale_eq_besselI rb.toNNReal hs hrk,
    condPortEnvelopePDF_def, Real.coe_toNNReal rb hrb, Real.sq_sqrt (half_pos hvar).le]
  have h1 : 2 * rk / (σTildeSq * (1 - μb ^ 2)) = rk / (σTildeSq * (1 - μb ^ 2) / 2) := by
    field_simp [hvar.ne']
  have h2 : -(rk ^ 2 + rb ^ 2) / (σTildeSq * (1 - μb ^ 2)) =
      -(rk ^ 2 + rb ^ 2) / (2 * (σTildeSq * (1 - μb ^ 2) / 2)) := by
    field_simp [hvar.ne']
  have h3 : 2 * rk * rb / (σTildeSq * (1 - μb ^ 2)) =
      rk * rb / (σTildeSq * (1 - μb ^ 2) / 2) := by
    field_simp [hvar.ne']
  rw [h1, h2, h3]

/-- The conditional port envelope PDF $f_{C_k \mid \Delta_b}(r_k \mid r_b)$ is nonnegative for
$r_k \ge 0$ when $\tilde{\sigma}^2 > 0$ and $|\mu_b| < 1$. -/
theorem condPortEnvelopePDF_nonneg {σTildeSq μb : ℝ} (hσ : 0 < σTildeSq) (hμ : |μb| < 1)
    (rb : ℝ) {rk : ℝ} (hrk : 0 ≤ rk) :
    0 ≤ condPortEnvelopePDF σTildeSq μb rb rk := by
  rw [condPortEnvelopePDF_def]
  have h1μ : 0 < 1 - μb ^ 2 := one_sub_sq_pos_of_abs_lt_one hμ
  have hB := (Real.besselI_zero_left_pos (2 * rk * rb / (σTildeSq * (1 - μb ^ 2)))).le
  positivity

/-- The conditional port envelope PDF $f_{C_k \mid \Delta_b}(r_k \mid r_b)$ is strictly positive for
$r_k > 0$ when $\tilde{\sigma}^2 > 0$ and $|\mu_b| < 1$. -/
theorem condPortEnvelopePDF_pos {σTildeSq μb : ℝ} (hσ : 0 < σTildeSq) (hμ : |μb| < 1)
    (rb : ℝ) {rk : ℝ} (hrk : 0 < rk) :
    0 < condPortEnvelopePDF σTildeSq μb rb rk := by
  rw [condPortEnvelopePDF_def]
  have h1μ : 0 < 1 - μb ^ 2 := one_sub_sq_pos_of_abs_lt_one hμ
  have hB := Real.besselI_zero_left_pos (2 * rk * rb / (σTildeSq * (1 - μb ^ 2)))
  positivity

/-- The conditional port envelope PDF $f_{C_k \mid \Delta_b}(\cdot \mid r_b)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_condPortEnvelopePDF_Ioi {σTildeSq μb rb : ℝ}
    (hσ : 0 < σTildeSq) (hμ : |μb| < 1) (hrb : 0 ≤ rb) :
    IntegrableOn (condPortEnvelopePDF σTildeSq μb rb) (Ioi 0) := by
  have hs : 0 < Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2) :=
    Real.sqrt_pos.mpr (half_pos (mul_pos hσ (one_sub_sq_pos_of_abs_lt_one hμ)))
  refine (integrableOn_noncentralChiPDFReal 2 two_pos
    (rb.toNNReal / (Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2)).toNNReal) hs
    (Ioi 0) measurableSet_Ioi).congr_fun
    (fun rk hrk ↦ (condPortEnvelopePDF_eq_noncentralChiPDFReal hσ hμ hrb hrk).symm)
    measurableSet_Ioi

/-- The conditional port envelope PDF integrates to $1$ on $(0, \infty)$:
$\int_0^\infty f_{C_k \mid \Delta_b}(r_k \mid r_b)\,\mathrm{d}r_k = 1$. -/
theorem integral_condPortEnvelopePDF_eq_one {σTildeSq μb rb : ℝ}
    (hσ : 0 < σTildeSq) (hμ : |μb| < 1) (hrb : 0 ≤ rb) :
    ∫ rk in Ioi (0 : ℝ), condPortEnvelopePDF σTildeSq μb rb rk = 1 := by
  have hs : 0 < Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2) :=
    Real.sqrt_pos.mpr (half_pos (mul_pos hσ (one_sub_sq_pos_of_abs_lt_one hμ)))
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun rk hrk ↦ condPortEnvelopePDF_eq_noncentralChiPDFReal hσ hμ hrb hrk)]
  exact integral_noncentralChiPDFReal_Ioi_eq_one 2 two_pos _ hs

/-- Bridges the marginal block-common envelope PDF $f_{\Delta_b}(r_b)$ on $(0, \infty)$ to
`TauCeti.Probability.noncentralChiPDFReal 2` with scale
$s_b = \sqrt{\tilde{\sigma}^2 \mu_b^2 / 2}$ and noncentrality $|\delta| / s_b$. -/
theorem blockCommonEnvelopePDF_eq_noncentralChiPDFReal {σTildeSq μb absDelta rb : ℝ}
    (hσ : 0 < σTildeSq) (hμ : μb ≠ 0) (hδ : 0 ≤ absDelta) (hrb : 0 < rb) :
    blockCommonEnvelopePDF σTildeSq μb absDelta rb =
      noncentralChiPDFReal 2
        (absDelta.toNNReal / (Real.sqrt (σTildeSq * μb ^ 2 / 2)).toNNReal)
        (Real.sqrt (σTildeSq * μb ^ 2 / 2)) rb := by
  have hvar : 0 < σTildeSq * μb ^ 2 := mul_pos hσ (sq_pos_of_ne_zero hμ)
  have hs : 0 < Real.sqrt (σTildeSq * μb ^ 2 / 2) := Real.sqrt_pos.mpr (half_pos hvar)
  rw [noncentralChiPDFReal_two_div_scale_eq_besselI absDelta.toNNReal hs hrb,
    blockCommonEnvelopePDF_def, Real.coe_toNNReal absDelta hδ,
    Real.sq_sqrt (half_pos hvar).le]
  have h1 : 2 * rb / (σTildeSq * μb ^ 2) = rb / (σTildeSq * μb ^ 2 / 2) := by
    field_simp [hvar.ne']
  have h2 : -(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2) =
      -(rb ^ 2 + absDelta ^ 2) / (2 * (σTildeSq * μb ^ 2 / 2)) := by
    field_simp [hvar.ne']
  have h3 : 2 * rb * absDelta / (σTildeSq * μb ^ 2) =
      rb * absDelta / (σTildeSq * μb ^ 2 / 2) := by
    field_simp [hvar.ne']
  rw [h1, h2, h3]

/-- The marginal block-common envelope PDF $f_{\Delta_b}(r_b)$ is nonnegative for $r_b \ge 0$ when
$\tilde{\sigma}^2 > 0$ and $\mu_b \ne 0$. -/
theorem blockCommonEnvelopePDF_nonneg {σTildeSq μb : ℝ} (hσ : 0 < σTildeSq) (hμ : μb ≠ 0)
    (absDelta : ℝ) {rb : ℝ} (hrb : 0 ≤ rb) :
    0 ≤ blockCommonEnvelopePDF σTildeSq μb absDelta rb := by
  rw [blockCommonEnvelopePDF_def]
  have hμ2 : 0 < μb ^ 2 := sq_pos_of_ne_zero hμ
  have hB := (Real.besselI_zero_left_pos (2 * rb * absDelta / (σTildeSq * μb ^ 2))).le
  positivity

/-- The marginal block-common envelope PDF $f_{\Delta_b}(r_b)$ is strictly positive for $r_b > 0$
when $\tilde{\sigma}^2 > 0$ and $\mu_b \ne 0$. -/
theorem blockCommonEnvelopePDF_pos {σTildeSq μb : ℝ} (hσ : 0 < σTildeSq) (hμ : μb ≠ 0)
    (absDelta : ℝ) {rb : ℝ} (hrb : 0 < rb) :
    0 < blockCommonEnvelopePDF σTildeSq μb absDelta rb := by
  rw [blockCommonEnvelopePDF_def]
  have hμ2 : 0 < μb ^ 2 := sq_pos_of_ne_zero hμ
  have hB := Real.besselI_zero_left_pos (2 * rb * absDelta / (σTildeSq * μb ^ 2))
  positivity

/-- The marginal block-common envelope PDF $f_{\Delta_b}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_blockCommonEnvelopePDF_Ioi {σTildeSq μb absDelta : ℝ}
    (hσ : 0 < σTildeSq) (hμ : μb ≠ 0) (hδ : 0 ≤ absDelta) :
    IntegrableOn (blockCommonEnvelopePDF σTildeSq μb absDelta) (Ioi 0) := by
  have hs : 0 < Real.sqrt (σTildeSq * μb ^ 2 / 2) :=
    Real.sqrt_pos.mpr (half_pos (mul_pos hσ (sq_pos_of_ne_zero hμ)))
  refine (integrableOn_noncentralChiPDFReal 2 two_pos
    (absDelta.toNNReal / (Real.sqrt (σTildeSq * μb ^ 2 / 2)).toNNReal) hs
    (Ioi 0) measurableSet_Ioi).congr_fun
    (fun rb hrb ↦ (blockCommonEnvelopePDF_eq_noncentralChiPDFReal hσ hμ hδ hrb).symm)
    measurableSet_Ioi

/-- The marginal block-common envelope PDF integrates to $1$ on $(0, \infty)$:
$\int_0^\infty f_{\Delta_b}(r_b)\,\mathrm{d}r_b = 1$. -/
theorem integral_blockCommonEnvelopePDF_eq_one {σTildeSq μb absDelta : ℝ}
    (hσ : 0 < σTildeSq) (hμ : μb ≠ 0) (hδ : 0 ≤ absDelta) :
    ∫ rb in Ioi (0 : ℝ), blockCommonEnvelopePDF σTildeSq μb absDelta rb = 1 := by
  have hs : 0 < Real.sqrt (σTildeSq * μb ^ 2 / 2) :=
    Real.sqrt_pos.mpr (half_pos (mul_pos hσ (sq_pos_of_ne_zero hμ)))
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun rb hrb ↦ blockCommonEnvelopePDF_eq_noncentralChiPDFReal hσ hμ hδ hrb)]
  exact integral_noncentralChiPDFReal_Ioi_eq_one 2 two_pos _ hs

/-- The conditional joint block PDF is nonnegative when all port arguments $r_k$ are nonnegative. -/
theorem jointCondBlockEnvelopePDF_nonneg {Lb : ℕ} {σTildeSq μb : ℝ}
    (hσ : 0 < σTildeSq) (hμ : |μb| < 1) (rb : ℝ) {r : Fin Lb → ℝ} (hr : ∀ k, 0 ≤ r k) :
    0 ≤ jointCondBlockEnvelopePDF σTildeSq μb rb r := by
  rw [jointCondBlockEnvelopePDF_def]
  exact Finset.prod_nonneg fun k _ ↦ condPortEnvelopePDF_nonneg hσ hμ rb (hr k)

/-- The conditional joint block PDF is strictly positive when all port arguments $r_k$ are
strictly positive. -/
theorem jointCondBlockEnvelopePDF_pos {Lb : ℕ} {σTildeSq μb : ℝ}
    (hσ : 0 < σTildeSq) (hμ : |μb| < 1) (rb : ℝ) {r : Fin Lb → ℝ} (hr : ∀ k, 0 < r k) :
    0 < jointCondBlockEnvelopePDF σTildeSq μb rb r := by
  rw [jointCondBlockEnvelopePDF_def]
  exact Finset.prod_pos fun k _ ↦ condPortEnvelopePDF_pos hσ hμ rb (hr k)

/-- Evaluating the conditional joint block PDF at an identical envelope argument $r_k$ across all
$L_b$ ports yields the $L_b$-th power of the single-port conditional PDF. -/
@[simp]
theorem jointCondBlockEnvelopePDF_const (Lb : ℕ) (σTildeSq μb rb rk : ℝ) :
    jointCondBlockEnvelopePDF σTildeSq μb rb (fun _ : Fin Lb ↦ rk) =
      condPortEnvelopePDF σTildeSq μb rb rk ^ Lb := by
  rw [jointCondBlockEnvelopePDF_def]
  simp

end RicianEnvelopePDFs

/-! ### 3. Joint BDMA channel probability measure and conditional block law -/

section JointBDMAMeasure

/-- Isotropic proper complex Gaussian law $\mathcal{CN}(\mathbf{0}, \frac{\alpha}{K+1}\mathbf{I}_M)$
of each NLoS channel vector $\tilde{\mathbf{h}}_b$ and $\mathbf{e}_{b,k}$ in the BDMA model. -/
def nlosVecMeasure (M : ℕ) (α K : ℝ) : Measure (Fin M → ℂ) :=
  properComplexGaussianMeasure (0 : Fin M → ℂ)
    ((α / (K + 1) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))

/-- Unfolds `nlosVecMeasure` to `properComplexGaussianMeasure`. -/
theorem nlosVecMeasure_def (M : ℕ) (α K : ℝ) :
    nlosVecMeasure M α K =
      properComplexGaussianMeasure (0 : Fin M → ℂ)
        ((α / (K + 1) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by rfl

instance isProbabilityMeasure_nlosVecMeasure (M : ℕ) (α K : ℝ) :
    IsProbabilityMeasure (nlosVecMeasure M α K) := by
  rw [nlosVecMeasure_def]
  infer_instance

/-- Joint probability measure of a single BDMA block of $L_b$ ports, carrying the independent common
vector $\tilde{\mathbf{h}}_b \sim \mathcal{CN}(\mathbf{0}, \frac{\alpha}{K+1}\mathbf{I}_M)$ and
the $L_b$ independent per-port vectors $\mathbf{e}_{b,k} \sim \mathcal{CN}(\mathbf{0},
\frac{\alpha}{K+1}\mathbf{I}_M)$. -/
def bdmaBlockMeasure (M Lb : ℕ) (α K : ℝ) :
    Measure ((Fin M → ℂ) × (Fin Lb → Fin M → ℂ)) :=
  (nlosVecMeasure M α K).prod (Measure.pi fun _ : Fin Lb ↦ nlosVecMeasure M α K)

/-- Unfolds `bdmaBlockMeasure` to the product of the common and per-port NLoS measures. -/
theorem bdmaBlockMeasure_def (M Lb : ℕ) (α K : ℝ) :
    bdmaBlockMeasure M Lb α K =
      (nlosVecMeasure M α K).prod (Measure.pi fun _ : Fin Lb ↦ nlosVecMeasure M α K) := by rfl

instance isProbabilityMeasure_bdmaBlockMeasure (M Lb : ℕ) (α K : ℝ) :
    IsProbabilityMeasure (bdmaBlockMeasure M Lb α K) := by
  rw [bdmaBlockMeasure_def]
  infer_instance

/-- Joint probability measure of the full $B$-block BDMA channel across all $N = \sum_{b=1}^{B} L_b$
ports, with mutually independent blocks. -/
def bdmaChannelMeasure {B : ℕ} (M : ℕ) (L : Fin B → ℕ) (α K : ℝ) :
    Measure (∀ b : Fin B, (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ)) :=
  Measure.pi fun b : Fin B ↦ bdmaBlockMeasure M (L b) α K

/-- Unfolds `bdmaChannelMeasure` to the product measure across the $B$ BDMA blocks. -/
theorem bdmaChannelMeasure_def {B : ℕ} (M : ℕ) (L : Fin B → ℕ) (α K : ℝ) :
    bdmaChannelMeasure M L α K =
      Measure.pi fun b : Fin B ↦ bdmaBlockMeasure M (L b) α K := by rfl

instance isProbabilityMeasure_bdmaChannelMeasure {B : ℕ} (M : ℕ) (L : Fin B → ℕ) (α K : ℝ) :
    IsProbabilityMeasure (bdmaChannelMeasure M L α K) := by
  rw [bdmaChannelMeasure_def]
  infer_instance

/-- Random complex scalar gain $C_{b,k} = \mathbf{h}_{b,k}^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}$
at port $k$ of a BDMA block given realization `ωb = (hTildeB, eB)`. -/
def bdmaPortGain {M Lb : ℕ} (α K μb : ℝ) (hBar gSIM : Fin M → ℂ)
    (ωb : (Fin M → ℂ) × (Fin Lb → Fin M → ℂ)) (k : Fin Lb) : ℂ :=
  portComplexGain (bdmaEquivChannel α K μb hBar ωb.1 (ωb.2 k)) gSIM

/-- Unfolds `bdmaPortGain` to `portComplexGain` of `bdmaEquivChannel`. -/
theorem bdmaPortGain_def {M Lb : ℕ} (α K μb : ℝ) (hBar gSIM : Fin M → ℂ)
    (ωb : (Fin M → ℂ) × (Fin Lb → Fin M → ℂ)) (k : Fin Lb) :
    bdmaPortGain α K μb hBar gSIM ωb k =
      portComplexGain (bdmaEquivChannel α K μb hBar ωb.1 (ωb.2 k)) gSIM := by rfl

/-- Vector of all $N = \sum_{b=1}^{B} L_b$ random complex port gains across the $B$ BDMA blocks. -/
def bdmaPortGainVec {B M : ℕ} {L : Fin B → ℕ} (α K : ℝ) (μ : Fin B → ℝ) (hBar gSIM : Fin M → ℂ)
    (ω : ∀ b : Fin B, (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ))
    (p : Σ b : Fin B, Fin (L b)) : ℂ :=
  bdmaPortGain α K (μ p.1) hBar gSIM (ω p.1) p.2

/-- Unfolds `bdmaPortGainVec` at port `⟨b, k⟩` to `bdmaPortGain`. -/
theorem bdmaPortGainVec_apply {B M : ℕ} {L : Fin B → ℕ} (α K : ℝ) (μ : Fin B → ℝ)
    (hBar gSIM : Fin M → ℂ)
    (ω : ∀ b : Fin B, (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ))
    (b : Fin B) (k : Fin (L b)) :
    bdmaPortGainVec α K μ hBar gSIM ω ⟨b, k⟩ =
      bdmaPortGain α K (μ b) hBar gSIM (ω b) k := by rfl

/-- Conditioned on the common intra-block complex value $w = \delta + \mu_b Z_1$, the $L_b$ port
envelopes $C_k = |w + \sqrt{1 - \mu_b^2}(\mathbf{e}_k^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}})|$
within block $b$ are conditionally independent Rician variables
(Eq. (14), `\label{eq:joint_pdf_Ak}`), so their joint upper-bounded event probability factors as
the product of conditional Rician CDFs. -/
theorem condPortEnvelopes_measure_le {M Lb : ℕ} {α K μb : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hμ : |μb| < 1) (w : ℂ)
    {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0) (r : Fin Lb → ℝ) :
    (Measure.pi fun _ : Fin Lb ↦ nlosVecMeasure M α K)
      {e : Fin Lb → Fin M → ℂ |
        ∀ k : Fin Lb, ‖w + (Real.sqrt (1 - μb ^ 2) : ℂ) * (e k ⬝ᵥ gSIM)‖ ≤ r k} =
      ∏ k : Fin Lb,
        noncentralChiMeasure 2
          (‖w‖₊ / (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)).toNNReal)
          (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)) (Iic (r k)) := by
  have hset :
      {e : Fin Lb → Fin M → ℂ |
        ∀ k : Fin Lb, ‖w + (Real.sqrt (1 - μb ^ 2) : ℂ) * (e k ⬝ᵥ gSIM)‖ ≤ r k} =
      Set.univ.pi (fun k : Fin Lb ↦
        (fun eK : Fin M → ℂ ↦ ‖w + (Real.sqrt (1 - μb ^ 2) : ℂ) * (eK ⬝ᵥ gSIM)‖) ⁻¹'
          Iic (r k)) := by
    ext e
    simp
  rw [hset, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmeas : Measurable
      (fun eK : Fin M → ℂ ↦ ‖w + (Real.sqrt (1 - μb ^ 2) : ℂ) * (eK ⬝ᵥ gSIM)‖) := by
    fun_prop
  rw [← Measure.map_apply hmeas measurableSet_Iic, nlosVecMeasure_def,
    map_condPortEnvelope_properComplexGaussianMeasure hα hK hμ w hg]

/-- Strict-inequality counterpart of `condPortEnvelopes_measure_le`: because the degree-2
noncentral chi (Rice) measure has no point masses, replacing $\le r_k$ by $< r_k$ yields the exact
same conditional product probability. -/
theorem condPortEnvelopes_measure_lt {M Lb : ℕ} {α K μb : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hμ : |μb| < 1) (w : ℂ)
    {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0) (r : Fin Lb → ℝ) :
    (Measure.pi fun _ : Fin Lb ↦ nlosVecMeasure M α K)
      {e : Fin Lb → Fin M → ℂ |
        ∀ k : Fin Lb, ‖w + (Real.sqrt (1 - μb ^ 2) : ℂ) * (e k ⬝ᵥ gSIM)‖ < r k} =
      ∏ k : Fin Lb,
        noncentralChiMeasure 2
          (‖w‖₊ / (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)).toNNReal)
          (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)) (Iic (r k)) := by
  have hset :
      {e : Fin Lb → Fin M → ℂ |
        ∀ k : Fin Lb, ‖w + (Real.sqrt (1 - μb ^ 2) : ℂ) * (e k ⬝ᵥ gSIM)‖ < r k} =
      Set.univ.pi (fun k : Fin Lb ↦
        (fun eK : Fin M → ℂ ↦ ‖w + (Real.sqrt (1 - μb ^ 2) : ℂ) * (eK ⬝ᵥ gSIM)‖) ⁻¹'
          Iio (r k)) := by
    ext e
    simp
  rw [hset, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmeas : Measurable
      (fun eK : Fin M → ℂ ↦ ‖w + (Real.sqrt (1 - μb ^ 2) : ℂ) * (eK ⬝ᵥ gSIM)‖) := by
    fun_prop
  rw [← Measure.map_apply hmeas measurableSet_Iio, nlosVecMeasure_def,
    map_condPortEnvelope_properComplexGaussianMeasure hα hK hμ w hg]
  have := nullSingletonClass_noncentralChiMeasure two_pos
    (‖w‖₊ / (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)).toNNReal)
    (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2))
  have hunion : Iio (r k) ∪ {r k} = Iic (r k) := Iio_union_right
  rw [← hunion, measure_union (Set.disjoint_singleton_right.mpr (by simp))
    (measurableSet_singleton _), measure_singleton, add_zero]

end JointBDMAMeasure

end Papers.arxiv_2605_22053
