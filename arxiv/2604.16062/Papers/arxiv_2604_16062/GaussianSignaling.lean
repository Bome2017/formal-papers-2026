module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "VLSF Decoding with Reliability Guarantees over Correlated
   Noncoherent Fading Channels", arXiv:2604.16062 (v1), https://arxiv.org/abs/2604.16062.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_16062.InfoDensityBounds
public import «Papers».arxiv_2604_16062.RenyiPenalty
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian Signaling Specialization, Computable Bounds, and Section 4 Verification

This module formalizes Lemma 2 (`\label{lemma:envelop}`), Corollary 1 (`\label{col:lower_bound}`),
Remark 3 (tractable Gaussian upper bound and two-sided information density sandwich), and the
Section 4 (`\label{sec:numerical}`) concrete parameter instantiation of `arXiv:2604.16062v1`:
1. **Lemma 2 (`\label{lemma:envelop}`, Hölder Envelope under Gaussian Signaling)**:
   under i.i.d. Gaussian signaling $X_k \sim \mathcal{N}(0, P_0)$, the conditional output law
   given $H_k = h_k$ is $P_{Y_k \mid H_k = h_k} = \mathcal{N}(0, v_k)$ with
   $v_k = \sigma_z^2 + P_0 h_k^2$ (Eq. (22)), $f_{Y^n \mid H^n}(y^n \mid h^n) =
   \prod_{k=1}^n \phi_{v_k}(y_k)$ (`\label{eq:prod_density}`, Eq. (23)),
   $(f_{Y^n \mid H^n}(y^n \mid h^n))^s = \prod_{k=1}^n c_{s, v_k} \phi_{v_k / s}(y_k)$ with
   $c_{s, v} = (s (2\pi v)^{s - 1})^{-1/2}$ (`\label{eq:s_power_clean}`, Eq. (24)), and under
   $Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$ the $n$-dimensional Hölder envelope expectation
   factorizes into $n$ finite, strictly positive 1D Gaussian integrals
   (`\label{eq:holder_factorized}`, Eq. (25)).
2. **Corollary 1 (`\label{col:lower_bound}`, Computable Information Density Lower Bound
   $\psi(x^n, y^n)$)**: combining Theorem 2 (`\label{thm:lower_bound}`) with Lemma 1
   (`\label{lemma:renyi_penalty}`) and Lemma 2 (`\label{lemma:envelop}`) yields
   $\imath(x^n; y^n) \ge \psi(x^n, y^n)$ (`\label{eq:def_lower_bound_phi}`, Eq. (28)) for all
   $(x^n, y^n) \in \mathbb{R}^n \times \mathbb{R}^n$, together with the threshold-based VLSF
   decoding error probability guarantee $\mathbb{P}[\tau < \infty,\, \hat{W} \ne W] \le
   (M - 1) e^{-\gamma} \le \epsilon$.
3. **Remark 3 (Tractable Gaussian Upper Bound $\varphi_{\mathrm{G}}(x^n, y^n)$ and Two-Sided
   Information Density Sandwich)**: coordinatewise factorization and integrability of
   $\mathbb{E}_{Q_{H^n}}[\log f_{Y^n \mid H^n}(y^n \mid H^n)] =
   \sum_{k=1}^n \int \log \phi_{v_k}(y_k)\,\phi_{\sigma_h^2}(h_k)\,\mathrm{d}h_k$ and the uniform
   two-sided sandwich $\psi(x^n, y^n) \le \imath(x^n; y^n) \le \varphi_{\mathrm{G}}(x^n, y^n)$.
4. **Section 4 (`\label{sec:numerical}`, Concrete Parameter Non-Vacuity Verification)**:
   joint verification of the feasibility condition, the two-sided information density sandwich,
   and the VLSF decoding error probability bound $\le 10^{-3}$ on the paper's simulation parameters
   $(\rho = 0.3,\; P_0 = 100,\; \sigma_z = 1,\; M = 2^{10},\; \epsilon = 10^{-3},\;
   \gamma = \log \frac{2^{10} - 1}{10^{-3}},\; r = 2,\; \sigma_h = \sqrt{2})$.
-/

@[expose] public section
noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_16062

/-! ### 1. Lemma 2: Hölder envelope under Gaussian signaling -/

section Lemma2GaussianEnvelope

/-- Single-letter Gaussian signaling distribution $P_X = \mathcal{N}(0, P_0)$ on $\mathbb{R}$. -/
def gaussianSignalingMeasure (P_0 : ℝ) : Measure ℝ := gaussianReal 0 P_0.toNNReal
/-- Definitional unfolding of `gaussianSignalingMeasure`. -/
theorem gaussianSignalingMeasure_def (P_0 : ℝ) :
    gaussianSignalingMeasure P_0 = gaussianReal 0 P_0.toNNReal := rfl
/-- `gaussianSignalingMeasure P_0` is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_gaussianSignalingMeasure (P_0 : ℝ) :
    IsProbabilityMeasure (gaussianSignalingMeasure P_0) := by
  rw [gaussianSignalingMeasure_def]; infer_instance

/-- Blocklength-$n$ i.i.d. Gaussian input distribution $P_{X^n} = \mathcal{N}(0, P_0)^{\otimes n}$
on `EuclideanSpace ℝ (Fin n)`. -/
def gaussianInputPrefixMeasure (P_0 : ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  inputPrefixMeasure (gaussianSignalingMeasure P_0) n
/-- Definitional unfolding of `gaussianInputPrefixMeasure`. -/
theorem gaussianInputPrefixMeasure_def (P_0 : ℝ) (n : ℕ) :
    gaussianInputPrefixMeasure P_0 n = inputPrefixMeasure (gaussianSignalingMeasure P_0) n := rfl
/-- `gaussianInputPrefixMeasure P_0 n` is a probability measure on `EuclideanSpace ℝ (Fin n)`. -/
instance isProbabilityMeasure_gaussianInputPrefixMeasure (P_0 : ℝ) (n : ℕ) :
    IsProbabilityMeasure (gaussianInputPrefixMeasure P_0 n) := by
  rw [gaussianInputPrefixMeasure_def]; infer_instance

/-- Zero-mean 1D Gaussian probability density function
$\phi_v(y) = \frac{1}{\sqrt{2\pi v}} \exp\bigl(-\frac{y^2}{2v}\bigr)$ from Section 3.2. -/
def zeroMeanGaussianPDF (v y : ℝ) : ℝ := gaussianPDFReal 0 v.toNNReal y
/-- Definitional unfolding of `zeroMeanGaussianPDF`. -/
theorem zeroMeanGaussianPDF_def (v y : ℝ) :
    zeroMeanGaussianPDF v y = gaussianPDFReal 0 v.toNNReal y := rfl
/-- Explicit formula $\phi_v(y) = (\sqrt{2\pi v})^{-1} \exp(-y^2 / (2v))$ for $v \ge 0$. -/
theorem zeroMeanGaussianPDF_eq {v : ℝ} (hv : 0 ≤ v) (y : ℝ) :
    zeroMeanGaussianPDF v y = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y ^ 2 / (2 * v)) := by
  rw [zeroMeanGaussianPDF_def, gaussianPDFReal, Real.coe_toNNReal v hv, sub_zero]
/-- Nonnegativity of $\phi_v(y)$. -/
theorem zeroMeanGaussianPDF_nonneg (v y : ℝ) : 0 ≤ zeroMeanGaussianPDF v y :=
  gaussianPDFReal_nonneg 0 v.toNNReal y
/-- Strict positivity $\phi_v(y) > 0$ for $v > 0$. -/
theorem zeroMeanGaussianPDF_pos {v : ℝ} (hv : 0 < v) (y : ℝ) : 0 < zeroMeanGaussianPDF v y :=
  gaussianPDFReal_pos 0 v.toNNReal y (Real.toNNReal_pos.mpr hv).ne'
/-- Peak bound $\phi_v(y) \le (\sqrt{2\pi v})^{-1}$ for $v \ge 0$. -/
theorem zeroMeanGaussianPDF_le_peak {v : ℝ} (hv : 0 ≤ v) (y : ℝ) :
    zeroMeanGaussianPDF v y ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  rw [zeroMeanGaussianPDF_eq hv]
  have h1 : Real.exp (-y ^ 2 / (2 * v)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) (by positivity))
  exact mul_le_of_le_one_right (by positivity) h1
/-- Joint measurability of $(v, y) \mapsto \phi_v(y)$ on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop] theorem measurable_zeroMeanGaussianPDF_uncurry :
    Measurable fun p : ℝ × ℝ ↦ zeroMeanGaussianPDF p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ zeroMeanGaussianPDF p.1 p.2) = fun p : ℝ × ℝ ↦
      (Real.sqrt (2 * Real.pi * max p.1 0))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * max p.1 0)) := by
    ext p; rw [zeroMeanGaussianPDF_def, gaussianPDFReal, Real.coe_toNNReal', sub_zero]
  rw [heq]; fun_prop
/-- Measurability of $y \mapsto \phi_v(y)$. -/
@[fun_prop] theorem measurable_zeroMeanGaussianPDF (v : ℝ) : Measurable (zeroMeanGaussianPDF v) :=
  measurable_zeroMeanGaussianPDF_uncurry.comp (continuous_const.prodMk continuous_id).measurable

/-- For $v > 0$, `gaussianReal 0 v.toNNReal` is Lebesgue measure with density $\phi_v$. -/
theorem gaussianReal_zero_eq_withDensity {v : ℝ} (hv : 0 < v) :
    gaussianReal 0 v.toNNReal =
      volume.withDensity (fun x ↦ ENNReal.ofReal (zeroMeanGaussianPDF v x)) := by
  rw [gaussianReal_of_var_ne_zero 0 (Real.toNNReal_pos.mpr hv).ne', gaussianPDF_def]; rfl
/-- Expectation against $\mathcal{N}(0, v)$ as a Lebesgue integral against $\phi_v$ for $v > 0$. -/
theorem integral_gaussianReal_zero_eq_integral_mul {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gaussianReal 0 v.toNNReal) = ∫ x, f x * zeroMeanGaussianPDF v x := by
  have hm := (measurable_zeroMeanGaussianPDF v).ennreal_ofReal
  rw [gaussianReal_zero_eq_withDensity hv, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (zeroMeanGaussianPDF_nonneg v x), smul_eq_mul, mul_comm]
/-- Integrability against $\mathcal{N}(0, v)$ is equivalent to Lebesgue integrability against
$\phi_v$ for $v > 0$. -/
theorem integrable_gaussianReal_zero_iff {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    Integrable f (gaussianReal 0 v.toNNReal) ↔
      Integrable (fun x ↦ f x * zeroMeanGaussianPDF v x) := by
  have hm := (measurable_zeroMeanGaussianPDF v).ennreal_ofReal
  rw [gaussianReal_zero_eq_withDensity hv, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (zeroMeanGaussianPDF_nonneg v x), smul_eq_mul, mul_comm]

/-- Conditional 1D channel output variance $v_k = \sigma_z^2 + P_0 h_k^2$ given fading coefficient
$H_k = h_k$ under Gaussian signaling $X_k \sim \mathcal{N}(0, P_0)$ (Lemma 2, Eq. (22)). -/
def fadingCondOutputVar (σ_z P_0 h_k : ℝ) : ℝ := σ_z ^ 2 + P_0 * h_k ^ 2
/-- Definitional unfolding of `fadingCondOutputVar`. -/
theorem fadingCondOutputVar_def (σ_z P_0 h_k : ℝ) :
    fadingCondOutputVar σ_z P_0 h_k = σ_z ^ 2 + P_0 * h_k ^ 2 := rfl
/-- Lower bound $\sigma_z^2 \le v_k = \sigma_z^2 + P_0 h_k^2$ for $P_0 \ge 0$. -/
theorem sq_le_fadingCondOutputVar {P_0 : ℝ} (hP : 0 ≤ P_0) (σ_z h_k : ℝ) :
    σ_z ^ 2 ≤ fadingCondOutputVar σ_z P_0 h_k := by
  rw [fadingCondOutputVar_def]; linarith [mul_nonneg hP (sq_nonneg h_k)]
/-- Nonnegativity $0 \le v_k$ for $P_0 \ge 0$. -/
theorem fadingCondOutputVar_nonneg {P_0 : ℝ} (hP : 0 ≤ P_0) (σ_z h_k : ℝ) :
    0 ≤ fadingCondOutputVar σ_z P_0 h_k :=
  le_trans (sq_nonneg σ_z) (sq_le_fadingCondOutputVar hP σ_z h_k)
/-- Strict positivity $0 < v_k$ for $P_0 \ge 0$ and $\sigma_z \ne 0$. -/
theorem fadingCondOutputVar_pos {P_0 σ_z : ℝ} (hP : 0 ≤ P_0) (hσ : σ_z ≠ 0) (h_k : ℝ) :
    0 < fadingCondOutputVar σ_z P_0 h_k :=
  lt_of_lt_of_le (sq_pos_of_ne_zero hσ) (sq_le_fadingCondOutputVar hP σ_z h_k)
/-- Continuity of $h_k \mapsto v_k = \sigma_z^2 + P_0 h_k^2$. -/
@[fun_prop] theorem continuous_fadingCondOutputVar (σ_z P_0 : ℝ) :
    Continuous (fadingCondOutputVar σ_z P_0) := by unfold fadingCondOutputVar; fun_prop

/-- **Lemma 2 Eq. (22) (1D conditional output distribution under Gaussian signaling)**:
for $X_k \sim \mathcal{N}(0, P_0)$ ($P_0 \ge 0$) independent of
$Z_k \sim \mathcal{N}(0, \sigma_z^2)$, $Y_k = h_k X_k + Z_k$ has conditional distribution
$P_{Y_k \mid H_k = h_k} = \mathcal{N}(0, \sigma_z^2 + P_0 h_k^2)$. -/
theorem gaussianSignalingMeasure_map_mul_conv_gaussianReal {P_0 : ℝ} (hP : 0 ≤ P_0)
    (σ_z h_k : ℝ) :
    ((gaussianSignalingMeasure P_0).map (fun x : ℝ ↦ h_k * x)) ∗
        gaussianReal 0 (σ_z ^ 2).toNNReal =
      gaussianReal 0 (fadingCondOutputVar σ_z P_0 h_k).toNNReal := by
  rw [gaussianSignalingMeasure_def, gaussianReal_map_const_mul, mul_zero,
    gaussianReal_conv_gaussianReal, zero_add]
  congr 1; apply NNReal.coe_injective
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal P_0 hP,
    Real.coe_toNNReal (σ_z ^ 2) (sq_nonneg σ_z),
    Real.coe_toNNReal _ (fadingCondOutputVar_nonneg hP σ_z h_k), fadingCondOutputVar_def]
  ring

/-- **1D Gaussian convolution density identity for Lemma 2**:
for $P_0 > 0$ and $\sigma_z \ne 0$, averaging $\phi_{\sigma_z^2}(y_k - x h_k)$ over
$x \sim \mathcal{N}(0, P_0)$ yields $\phi_{\sigma_z^2 + P_0 h_k^2}(y_k)$. -/
theorem integral_zeroMeanGaussianPDF_sub_mul_gaussianSignalingMeasure
    {P_0 σ_z : ℝ} (hP : 0 < P_0) (hσ : σ_z ≠ 0) (h_k y_k : ℝ) :
    (∫ x : ℝ, zeroMeanGaussianPDF (σ_z ^ 2) (y_k - x * h_k) ∂(gaussianSignalingMeasure P_0)) =
      zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k := by
  have hvz : 0 < σ_z ^ 2 := sq_pos_of_ne_zero hσ
  set vk := fadingCondOutputVar σ_z P_0 h_k
  have hvk : 0 < vk := fadingCondOutputVar_pos hP.le hσ h_k
  set b := vk / (2 * P_0 * σ_z ^ 2)
  set m := P_0 * h_k * y_k / vk
  have hb : 0 < b := by positivity
  rw [gaussianSignalingMeasure_def, integral_gaussianReal_zero_eq_integral_mul hP]
  have hpt : ∀ x : ℝ, zeroMeanGaussianPDF (σ_z ^ 2) (y_k - x * h_k) * zeroMeanGaussianPDF P_0 x =
      (zeroMeanGaussianPDF vk y_k * (Real.sqrt (Real.pi / b))⁻¹) *
        Real.exp (-b * (x - m) ^ 2) := fun x ↦ by
    rw [zeroMeanGaussianPDF_eq hvz.le, zeroMeanGaussianPDF_eq hP.le, zeroMeanGaussianPDF_eq hvk.le]
    have hq : -(y_k - x * h_k) ^ 2 / (2 * σ_z ^ 2) + -x ^ 2 / (2 * P_0) =
        -y_k ^ 2 / (2 * vk) + (-b * (x - m) ^ 2) := by
      have hvk_ne : σ_z ^ 2 + P_0 * h_k ^ 2 ≠ 0 := hvk.ne'
      dsimp only [b, m, vk, fadingCondOutputVar]; field_simp [hP.ne', hvz.ne', hvk_ne]; ring
    have hrad : (2 * Real.pi * vk) * (Real.pi / b) =
        (2 * Real.pi * σ_z ^ 2) * (2 * Real.pi * P_0) := by
      dsimp only [b]; field_simp [hP.ne', hvz.ne', hvk.ne']
    have hsqrt : (Real.sqrt (2 * Real.pi * σ_z ^ 2))⁻¹ * (Real.sqrt (2 * Real.pi * P_0))⁻¹ =
        (Real.sqrt (2 * Real.pi * vk))⁻¹ * (Real.sqrt (Real.pi / b))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity), hrad]
    calc (Real.sqrt (2 * Real.pi * σ_z ^ 2))⁻¹ * Real.exp (-(y_k - x * h_k) ^ 2 / (2 * σ_z ^ 2)) *
          ((Real.sqrt (2 * Real.pi * P_0))⁻¹ * Real.exp (-x ^ 2 / (2 * P_0))) =
        ((Real.sqrt (2 * Real.pi * σ_z ^ 2))⁻¹ * (Real.sqrt (2 * Real.pi * P_0))⁻¹) *
          Real.exp (-(y_k - x * h_k) ^ 2 / (2 * σ_z ^ 2) + -x ^ 2 / (2 * P_0)) := by
            rw [Real.exp_add]; ring
      _ = _ := by rw [hsqrt, hq, Real.exp_add]; ring
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ Real.exp (-b * u ^ 2)) m,
    integral_gaussian b, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
    mul_one]

/-- **Product factorization of $f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n)$**:
for $\sigma_z \ne 0$, $f_{Y^n \mid X^n, H^n}(y^n \mid x^n, h^n) =
\prod_{k=1}^n \phi_{\sigma_z^2}(y_k - x_k h_k)$. -/
theorem condOutputDensityGivenInputFading_eq_prod {n : ℕ} {σ_z : ℝ} (hσ : σ_z ≠ 0)
    (x h y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenInputFading σ_z x h y =
      ∏ k : Fin n, zeroMeanGaussianPDF (σ_z ^ 2) (y k - x k * h k) := by
  set vz := σ_z ^ 2
  have hvz : 0 < vz := sq_pos_of_ne_zero hσ
  have h2pivz : 0 < 2 * Real.pi * vz := by positivity
  have hdet : ((vz • (1 : Matrix (Fin n) (Fin n) ℝ)).det) = vz ^ n := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hinv : (vz • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = vz⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hvz.ne', Matrix.mul_one, one_smul])
  have hone : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v :=
    fun v ↦ by ext i; simp [Matrix.toEuclideanLin]
  have hquad : -⟪y - diagMulVec x h,
      ((vz • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin (y - diagMulVec x h)⟫ / 2 =
      ∑ k : Fin n, -(y k - x k * h k) ^ 2 / (2 * vz) := by
    rw [hinv, map_smul, LinearMap.smul_apply, hone, real_inner_smul_right, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, diagMulVec_apply, ← sq]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hsqrt_inv : (Real.sqrt (2 * Real.pi * vz))⁻¹ = (2 * Real.pi * vz) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pivz.le]; congr 1; ring
  have hconst : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (vz ^ n) ^ (-(1 : ℝ) / 2) =
      ∏ _k : Fin n, (Real.sqrt (2 * Real.pi * vz))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsqrt_inv,
      ← Real.rpow_natCast ((2 * Real.pi * vz) ^ (-(1 : ℝ) / 2)) n,
      ← Real.rpow_mul h2pivz.le, Real.mul_rpow (by positivity) hvz.le,
      ← Real.rpow_natCast vz n, ← Real.rpow_mul hvz.le]
    congr 2 <;> ring
  rw [condOutputDensityGivenInputFading_def]
  have hdef := congrFun (multivariateGaussianPDFReal_def (diagMulVec x h)
    (vz • (1 : Matrix (Fin n) (Fin n) ℝ))) y
  rw [hdef, Fintype.card_fin, hdet, hquad, hconst, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [zeroMeanGaussianPDF_eq hvz.le]

/-- Product factorization of the reference fading density
$q_{H^n}(h^n) = \prod_{k=1}^n \phi_{\sigma_h^2}(h_k)$ for $\sigma_h \ne 0$. -/
theorem refFadingDensity_eq_prod {n : ℕ} {σ_h : ℝ} (hσh : σ_h ≠ 0)
    (h : EuclideanSpace ℝ (Fin n)) :
    refFadingDensity n σ_h h = ∏ k : Fin n, zeroMeanGaussianPDF (σ_h ^ 2) (h k) := by
  have heq : refFadingDensity n σ_h h = condOutputDensityGivenInputFading σ_h 0 0 h := by
    have h0 : diagMulVec (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by ext k; simp
    rw [refFadingDensity, refFadingCovMatrix, condOutputDensityGivenInputFading_def, h0]
  rw [heq, condOutputDensityGivenInputFading_eq_prod hσh]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; simp

/-- **Lemma 2 Eq. (23) (`\label{eq:prod_density}`, Product conditional output density under
Gaussian signaling)**: for $P_0 > 0$ and $\sigma_z \ne 0$,
$f_{Y^n \mid H^n}(y^n \mid h^n) = \prod_{k=1}^n \phi_{v_k}(y_k)$
with $v_k = \sigma_z^2 + P_0 h_k^2$. -/
theorem condOutputDensityGivenFading_gaussianSignaling {n : ℕ}
    {P_0 σ_z : ℝ} (hP : 0 < P_0) (hσ : σ_z ≠ 0) (h y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenFading (gaussianInputPrefixMeasure P_0 n) σ_z h y =
      ∏ k : Fin n, zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 (h k)) (y k) := by
  rw [condOutputDensityGivenFading_def, gaussianInputPrefixMeasure_def, inputPrefixMeasure,
    integral_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ))]
  simp_rw [condOutputDensityGivenInputFading_eq_prod hσ]
  change (∫ x : Fin n → ℝ, (∏ k : Fin n, zeroMeanGaussianPDF (σ_z ^ 2) (y k - x k * h k))
      ∂(Measure.pi fun _ : Fin n ↦ gaussianSignalingMeasure P_0)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (k : Fin n) (x_k : ℝ) ↦ zeroMeanGaussianPDF (σ_z ^ 2) (y k - x_k * h k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact integral_zeroMeanGaussianPDF_sub_mul_gaussianSignalingMeasure hP hσ (h k) (y k)

/-- Scale factor $c_{s, v} = \frac{1}{\sqrt{s (2\pi v)^{s - 1}}}$ for the $s$-th power of a
zero-mean Gaussian density (Lemma 2, Eq. (24)). -/
def gaussianPowerScale (s v : ℝ) : ℝ := (Real.sqrt (s * (2 * Real.pi * v) ^ (s - 1)))⁻¹
/-- Definitional unfolding of `gaussianPowerScale`. -/
theorem gaussianPowerScale_def (s v : ℝ) :
    gaussianPowerScale s v = (Real.sqrt (s * (2 * Real.pi * v) ^ (s - 1)))⁻¹ := rfl
/-- Strict positivity $c_{s, v} > 0$ for $s > 0$ and $v > 0$. -/
theorem gaussianPowerScale_pos {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    0 < gaussianPowerScale s v := by rw [gaussianPowerScale_def]; positivity

/-- **1D Gaussian $s$-th power identity** (Lemma 2 proof, Eq. (26)):
for $s > 0$ and $v > 0$, $(\phi_v(y))^s = c_{s, v}\,\phi_{v / s}(y)$. -/
theorem zeroMeanGaussianPDF_rpow {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (y : ℝ) :
    zeroMeanGaussianPDF v y ^ s = gaussianPowerScale s v * zeroMeanGaussianPDF (v / s) y := by
  set a := 2 * Real.pi * v
  have ha : 0 < a := by positivity
  have hvs : 0 < v / s := div_pos hv hs
  rw [zeroMeanGaussianPDF_eq hv.le, zeroMeanGaussianPDF_eq hvs.le, gaussianPowerScale_def,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  have hexp : (-y ^ 2 / (2 * v)) * s = -y ^ 2 / (2 * (v / s)) := by field_simp [hs.ne', hv.ne']
  have hrad : (s * a ^ (s - 1)) * (2 * Real.pi * (v / s)) = (Real.sqrt a ^ s) ^ 2 := by
    have h1 : (s * a ^ (s - 1)) * (2 * Real.pi * (v / s)) = a ^ (s - 1) * a := by
      dsimp only [a]; field_simp [hs.ne']
    rw [h1, ← Real.rpow_add_one ha.ne', sub_add_cancel, ← Real.rpow_two,
      ← Real.rpow_mul (Real.sqrt_nonneg a), mul_comm s 2,
      Real.rpow_mul (Real.sqrt_nonneg a), Real.rpow_two, Real.sq_sqrt ha.le]
  have hconst : ((Real.sqrt a)⁻¹) ^ s =
      (Real.sqrt (s * a ^ (s - 1)))⁻¹ * (Real.sqrt (2 * Real.pi * (v / s)))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity), hrad,
      Real.sqrt_sq (Real.rpow_nonneg (Real.sqrt_nonneg a) s), Real.inv_rpow (Real.sqrt_nonneg a)]
  rw [hexp, hconst, mul_assoc]

private lemma finset_prod_rpow {ι : Type*} (t : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ t, 0 ≤ f i) (s : ℝ) : (∏ i ∈ t, f i) ^ s = ∏ i ∈ t, f i ^ s := by
  induction t using Finset.cons_induction_on with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.forall_mem_cons] at hf
    rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow hf.1 (Finset.prod_nonneg hf.2), ih hf.2]

/-- **Lemma 2 Eq. (24) (`\label{eq:s_power_clean}`, $s$-th power of the conditional output density
under Gaussian signaling)**: for $P_0 > 0$, $\sigma_z \ne 0$, and $s > 0$,
$\bigl(f_{Y^n \mid H^n}(y^n \mid h^n)\bigr)^s = \prod_{k=1}^n c_{s, v_k}\,\phi_{v_k / s}(y_k)$. -/
theorem condOutputDensityGivenFading_gaussianSignaling_rpow {n : ℕ}
    {P_0 σ_z s : ℝ} (hP : 0 < P_0) (hσ : σ_z ≠ 0) (hs : 0 < s)
    (h y : EuclideanSpace ℝ (Fin n)) :
    condOutputDensityGivenFading (gaussianInputPrefixMeasure P_0 n) σ_z h y ^ s =
      ∏ k : Fin n, (gaussianPowerScale s (fadingCondOutputVar σ_z P_0 (h k)) *
        zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 (h k) / s) (y k)) := by
  rw [condOutputDensityGivenFading_gaussianSignaling hP hσ,
    finset_prod_rpow _ (fun k _ ↦ zeroMeanGaussianPDF_nonneg _ _) s]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact zeroMeanGaussianPDF_rpow hs (fadingCondOutputVar_pos hP.le hσ (h k)) (y k)

/-- 1D scalar Hölder envelope integral
$\int_{\mathbb{R}} c_{s, v_k}\,\phi_{v_k / s}(y_k)\,\phi_{\sigma_h^2}(h_k)\,\mathrm{d}h_k$
with $v_k = \sigma_z^2 + P_0 h_k^2$ (Lemma 2, Eq. (25) and Corollary 1, Eq. (29)). -/
def scalarHolderEnvelope (σ_z P_0 σ_h s y_k : ℝ) : ℝ :=
  ∫ h_k : ℝ, gaussianPowerScale s (fadingCondOutputVar σ_z P_0 h_k) *
    zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k / s) y_k *
    zeroMeanGaussianPDF (σ_h ^ 2) h_k
/-- Definitional unfolding of `scalarHolderEnvelope`. -/
theorem scalarHolderEnvelope_def (σ_z P_0 σ_h s y_k : ℝ) :
    scalarHolderEnvelope σ_z P_0 σ_h s y_k =
      ∫ h_k : ℝ, gaussianPowerScale s (fadingCondOutputVar σ_z P_0 h_k) *
        zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k / s) y_k *
        zeroMeanGaussianPDF (σ_h ^ 2) h_k := rfl

/-- Product Hölder envelope $q_s(y^n) = \prod_{k=1}^n \mathrm{scalarHolderEnvelope}(y_k)$
from Lemma 2 Eq. (25) (`\label{eq:holder_factorized}`) and Corollary 1 Eq. (29). -/
def gaussianHolderEnvelope {n : ℕ} (σ_z P_0 σ_h s : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ k : Fin n, scalarHolderEnvelope σ_z P_0 σ_h s (y k)
/-- Definitional unfolding of `gaussianHolderEnvelope`. -/
theorem gaussianHolderEnvelope_def {n : ℕ} (σ_z P_0 σ_h s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussianHolderEnvelope σ_z P_0 σ_h s y =
      ∏ k : Fin n, scalarHolderEnvelope σ_z P_0 σ_h s (y k) := rfl

/-- Pointwise bound on $\phi_{v_k}(y_k)^s = c_{s, v_k} \phi_{v_k / s}(y_k)$ by the noise-only peak
$(2\pi \sigma_z^2)^{-s/2}$. -/
theorem zeroMeanGaussianPDF_fadingCondOutputVar_rpow_le
    {P_0 σ_z s : ℝ} (hP : 0 ≤ P_0) (hσ : σ_z ≠ 0) (hs : 0 < s) (h_k y_k : ℝ) :
    zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k ^ s ≤
      ((Real.sqrt (2 * Real.pi * σ_z ^ 2))⁻¹) ^ s := by
  have hσ2 : 0 < σ_z ^ 2 := sq_pos_of_ne_zero hσ
  have hvk : 0 < fadingCondOutputVar σ_z P_0 h_k := fadingCondOutputVar_pos hP hσ h_k
  have hle : zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k ≤
      (Real.sqrt (2 * Real.pi * σ_z ^ 2))⁻¹ :=
    le_trans (zeroMeanGaussianPDF_le_peak hvk.le y_k)
      (inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (sq_le_fadingCondOutputVar hP σ_z h_k) (by positivity))))
  exact Real.rpow_le_rpow (zeroMeanGaussianPDF_nonneg _ _) hle hs.le

/-- Integrability of $h_k \mapsto c_{s, v_k} \phi_{v_k / s}(y_k)$ under
$\mathcal{N}(0, \sigma_h^2)$. -/
theorem integrable_gaussianPowerScale_mul_zeroMeanGaussianPDF_gaussianReal
    {P_0 σ_z s : ℝ} (hP : 0 ≤ P_0) (hσ : σ_z ≠ 0) (hs : 0 < s) (σ_h y_k : ℝ) :
    Integrable (fun h_k : ℝ ↦ gaussianPowerScale s (fadingCondOutputVar σ_z P_0 h_k) *
        zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k / s) y_k)
      (gaussianReal 0 (σ_h ^ 2).toNNReal) := by
  have heq : (fun h_k : ℝ ↦ gaussianPowerScale s (fadingCondOutputVar σ_z P_0 h_k) *
        zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k / s) y_k) =
      fun h_k : ℝ ↦ zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k ^ s := by
    ext h_k; exact (zeroMeanGaussianPDF_rpow hs (fadingCondOutputVar_pos hP hσ h_k) y_k).symm
  rw [heq]
  have hm : Measurable fun h_k : ℝ ↦
      zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k ^ s :=
    (measurable_zeroMeanGaussianPDF_uncurry.comp
      ((continuous_fadingCondOutputVar σ_z P_0).prodMk continuous_const).measurable).pow_const s
  refine Integrable.of_bound hm.aestronglyMeasurable
    (((Real.sqrt (2 * Real.pi * σ_z ^ 2))⁻¹) ^ s) (Filter.Eventually.of_forall fun h_k ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zeroMeanGaussianPDF_nonneg _ _) s)]
  exact zeroMeanGaussianPDF_fadingCondOutputVar_rpow_le hP hσ hs h_k y_k

/-- **Finiteness (Lebesgue integrability) of the 1D Hölder envelope integrand in Lemma 2 Eq. (25)**
(`\label{eq:holder_factorized}`). -/
theorem integrable_scalarHolderEnvelope_integrand
    {P_0 σ_z σ_h s : ℝ} (hP : 0 ≤ P_0) (hσ : σ_z ≠ 0) (hσh : σ_h ≠ 0) (hs : 0 < s) (y_k : ℝ) :
    Integrable (fun h_k : ℝ ↦ gaussianPowerScale s (fadingCondOutputVar σ_z P_0 h_k) *
      zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k / s) y_k *
      zeroMeanGaussianPDF (σ_h ^ 2) h_k) :=
  (integrable_gaussianReal_zero_iff (sq_pos_of_ne_zero hσh) _).mp
    (integrable_gaussianPowerScale_mul_zeroMeanGaussianPDF_gaussianReal hP hσ hs σ_h y_k)

/-- Representation of `scalarHolderEnvelope` as an expectation under $\mathcal{N}(0, \sigma_h^2)$
for $\sigma_h \ne 0$. -/
theorem scalarHolderEnvelope_eq_integral_gaussianReal
    {σ_h : ℝ} (hσh : σ_h ≠ 0) (σ_z P_0 s y_k : ℝ) :
    scalarHolderEnvelope σ_z P_0 σ_h s y_k =
      ∫ h_k : ℝ, gaussianPowerScale s (fadingCondOutputVar σ_z P_0 h_k) *
        zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k / s) y_k
        ∂(gaussianReal 0 (σ_h ^ 2).toNNReal) :=
  (integral_gaussianReal_zero_eq_integral_mul (sq_pos_of_ne_zero hσh) _).symm

/-- Strict positivity `0 < scalarHolderEnvelope σ_z P_0 σ_h s y_k` for
$P_0 \ge 0$, $\sigma_z \ne 0$, $\sigma_h \ne 0$, and $s > 0$. -/
theorem scalarHolderEnvelope_pos
    {P_0 σ_z σ_h s : ℝ} (hP : 0 ≤ P_0) (hσ : σ_z ≠ 0) (hσh : σ_h ≠ 0) (hs : 0 < s) (y_k : ℝ) :
    0 < scalarHolderEnvelope σ_z P_0 σ_h s y_k := by
  rw [scalarHolderEnvelope_eq_integral_gaussianReal hσh]
  have hpos_pt : ∀ h_k : ℝ, 0 < gaussianPowerScale s (fadingCondOutputVar σ_z P_0 h_k) *
      zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k / s) y_k := fun h_k ↦ by
    have hvk := fadingCondOutputVar_pos hP hσ h_k
    exact mul_pos (gaussianPowerScale_pos hs hvk) (zeroMeanGaussianPDF_pos (div_pos hvk hs) y_k)
  rw [integral_pos_iff_support_of_nonneg (fun h_k ↦ (hpos_pt h_k).le)
    (integrable_gaussianPowerScale_mul_zeroMeanGaussianPDF_gaussianReal hP hσ hs σ_h y_k)]
  have hsupp : Function.support (fun h_k : ℝ ↦
      gaussianPowerScale s (fadingCondOutputVar σ_z P_0 h_k) *
        zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k / s) y_k) = Set.univ :=
    Set.eq_univ_of_forall fun h_k ↦ (hpos_pt h_k).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Strict positivity `0 < gaussianHolderEnvelope σ_z P_0 σ_h s y` for
$P_0 \ge 0$, $\sigma_z \ne 0$, $\sigma_h \ne 0$, and $s > 0$. -/
theorem gaussianHolderEnvelope_pos {n : ℕ}
    {P_0 σ_z σ_h s : ℝ} (hP : 0 ≤ P_0) (hσ : σ_z ≠ 0) (hσh : σ_h ≠ 0) (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < gaussianHolderEnvelope σ_z P_0 σ_h s y :=
  Finset.prod_pos fun k _ ↦ scalarHolderEnvelope_pos hP hσ hσh hs (y k)

/-- **Product-measure factorization of the i.i.d. reference Gaussian fading law
$Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$**:
`refFadingMeasure n σ_h` is the pushforward along `MeasurableEquiv.toLp 2 (Fin n → ℝ)` of the
$n$-fold product measure $\bigotimes_{k=1}^n \mathcal{N}(0, \sigma_h^2)$. -/
theorem refFadingMeasure_eq_map_pi (n : ℕ) (σ_h : ℝ) :
    refFadingMeasure n σ_h =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (σ_h ^ 2).toNNReal).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by
  have hsmul : (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)).map
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n)) + σ_h • z) =
      refFadingMeasure n σ_h := by
    simpa [refFadingMeasure, refFadingCovMatrix] using
      map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 σ_h
  have hpi : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (fun (x : Fin n → ℝ) (i : Fin n) ↦ σ_h * x i) =
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 (σ_h ^ 2).toNNReal := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    have h1 : NNReal.mk (σ_h ^ 2) (sq_nonneg σ_h) * 1 = (σ_h ^ 2).toNNReal :=
      NNReal.coe_injective (by rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one,
        Real.coe_toNNReal (σ_h ^ 2) (sq_nonneg σ_h)])
    simp_rw [gaussianReal_map_const_mul, mul_zero, h1]
  have hm_toLp := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  rw [← hsmul, multivariateGaussian_one_eq_map_pi 0, ← hpi,
    ← MeasurableEquiv.coe_toLp 2 (Fin n → ℝ)]
  simp only [PiLp.zero_apply]
  rw [Measure.map_map (by fun_prop) hm_toLp, Measure.map_map hm_toLp (by fun_prop)]
  congr 1; ext x i; simp

/-- **Lemma 2 Eq. (25) (`\label{eq:holder_factorized}`, Factorization of the $n$-dimensional
Hölder envelope under $Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$)**:
for $P_0 > 0$, $\sigma_z \ne 0$, $\sigma_h \ne 0$, and $s > 0$,
$\int_{\mathbb{R}^n} f_{Y^n \mid H^n}(y^n \mid h^n)^s\,\mathrm{d}Q_{H^n}(h^n) =
  \prod_{k=1}^n \int_{\mathbb{R}} c_{s, v_k}\,\phi_{v_k / s}(y_k)\,\phi_{\sigma_h^2}(h_k)\,
    \mathrm{d}h_k$. -/
theorem integral_condOutputDensityGivenFading_rpow_refFadingMeasure {n : ℕ}
    {P_0 σ_z σ_h s : ℝ} (hP : 0 < P_0) (hσ : σ_z ≠ 0) (hσh : σ_h ≠ 0) (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∫ h, condOutputDensityGivenFading (gaussianInputPrefixMeasure P_0 n) σ_z h y ^ s
      ∂(refFadingMeasure n σ_h)) = gaussianHolderEnvelope σ_z P_0 σ_h s y := by
  rw [refFadingMeasure_eq_map_pi n σ_h, integral_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ))]
  simp_rw [condOutputDensityGivenFading_gaussianSignaling_rpow hP hσ hs]
  change (∫ h : Fin n → ℝ, (∏ k : Fin n, (gaussianPowerScale s (fadingCondOutputVar σ_z P_0 (h k)) *
      zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 (h k) / s) (y k)))
      ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 (σ_h ^ 2).toNNReal)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (k : Fin n) (h_k : ℝ) ↦ gaussianPowerScale s (fadingCondOutputVar σ_z P_0 h_k) *
      zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k / s) (y k)), gaussianHolderEnvelope_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact (scalarHolderEnvelope_eq_integral_gaussianReal hσh σ_z P_0 s (y k)).symm

end Lemma2GaussianEnvelope

/-! ### 2. Corollary 1: Computable information density lower bound $\psi(x^n, y^n)$ -/

section Corollary1GaussianLowerBound

/-- Computable information density lower bound $\psi(x^n, y^n)$ from Corollary 1
(`\label{col:lower_bound}`, Eq. (28) `\label{eq:def_lower_bound_phi}`):
$\psi(x^n, y^n) = \log f_{Y^n \mid X^n}(y^n \mid x^n) - \frac{1}{s} \log q_s(y^n) -
  \frac{r - 1}{r} D_r(P_{H^n} \Vert Q_{H^n})$
with $s = \frac{r}{r - 1}$ and $q_s(y^n) = \mathrm{gaussianHolderEnvelope}(\sigma_z, P_0,
\sigma_h, s, y^n)$. -/
def gaussianInfoDensityLowerBound {n : ℕ} (P_0 ρ σ_z σ_h r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let s := r / (r - 1)
  Real.log (condOutputDensityGivenInput ρ σ_z x y) -
    (1 / s) * Real.log (gaussianHolderEnvelope σ_z P_0 σ_h s y) -
    ((r - 1) / r) * (InformationTheory.renyiDiv (ENNReal.ofReal r)
      (fadingMeasure n ρ) (refFadingMeasure n σ_h)).toReal
/-- Definitional unfolding of `gaussianInfoDensityLowerBound`. -/
theorem gaussianInfoDensityLowerBound_def {n : ℕ} (P_0 ρ σ_z σ_h r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r x y =
      let s := r / (r - 1)
      Real.log (condOutputDensityGivenInput ρ σ_z x y) -
        (1 / s) * Real.log (gaussianHolderEnvelope σ_z P_0 σ_h s y) -
        ((r - 1) / r) * (InformationTheory.renyiDiv (ENNReal.ofReal r)
          (fadingMeasure n ρ) (refFadingMeasure n σ_h)).toReal := rfl

/-- Explicit closed-form Rényi penalty expansion of $\psi(x^n, y^n)$ via Lemma 1 Eq. (18)
(`gaussianRenyiMomentClosedForm`). -/
theorem gaussianInfoDensityLowerBound_eq_closedForm {n : ℕ}
    {P_0 ρ σ_z σ_h r : ℝ} (hr : 1 < r) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσh : σ_h ≠ 0)
    (hM : (renyiFadingMatrix n r ρ σ_h).PosDef) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r x y =
      Real.log (condOutputDensityGivenInput ρ σ_z x y) -
        (1 / (r / (r - 1))) *
          Real.log (gaussianHolderEnvelope σ_z P_0 σ_h (r / (r - 1)) y) -
        (1 / r) * Real.log (gaussianRenyiMomentClosedForm n r ρ σ_h) := by
  have hr1 : r - 1 ≠ 0 := by linarith
  rw [gaussianInfoDensityLowerBound_def]; dsimp only
  rw [toReal_renyiDiv_fadingMeasure_refFadingMeasure hr hρ₀ hρ₁ hσh hM]; congr 1; field_simp [hr1]

/-- Exact identification of `gaussianInfoDensityLowerBound` ($\psi(x^n, y^n)$ in Eq. (28)) with
the Theorem 2 bound `holderInfoDensityLowerBound` specialized to
$P_{X^n} = \mathcal{N}(0, P_0)^{\otimes n}$ and $Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$. -/
theorem gaussianInfoDensityLowerBound_eq_holderInfoDensityLowerBound {n : ℕ}
    {P_0 ρ σ_z σ_h r : ℝ} (hP : 0 < P_0) (hσ : σ_z ≠ 0) (hσh : σ_h ≠ 0) (hr : 1 < r)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r x y =
      holderInfoDensityLowerBound (gaussianInputPrefixMeasure P_0 n)
        (refFadingMeasure n σ_h) ρ σ_z r x y := by
  have hs : 0 < r / (r - 1) := (Real.HolderConjugate.conjExponent hr).symm.pos
  rw [gaussianInfoDensityLowerBound_def, holderInfoDensityLowerBound_def]; dsimp only
  rw [integral_condOutputDensityGivenFading_rpow_refFadingMeasure hP hσ hσh hs y]; ring

/-- **Corollary 1 (`\label{col:lower_bound}`, Information Density Lower Bound under Strict
Feasibility $\sigma_h^2 > \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$)**:
for $P_0 > 0$, $\rho \in [0, 1)$, $\sigma_z \ne 0$, $r > 1$, and
$\sigma_h^2 > \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$, every $(x^n, y^n) \in \mathbb{R}^n
\times \mathbb{R}^n$ satisfies $\psi(x^n, y^n) \le \imath(x^n; y^n)$. -/
theorem infoDensity_ge_gaussianInfoDensityLowerBound {n : ℕ}
    {P_0 ρ σ_z σ_h r : ℝ} (hP : 0 < P_0) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_z ≠ 0) (hr : 1 < r)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r x y ≤
      infoDensity (gaussianInputPrefixMeasure P_0 n) ρ σ_z x y := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have hσh : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  have hM := posDef_renyiFadingMatrix_of_lt n hr hρ₀ hρ₁ hfeas
  rw [gaussianInfoDensityLowerBound_eq_holderInfoDensityLowerBound hP hσ hσh hr]
  exact infoDensity_ge_holderInfoDensityLowerBound
    (gaussianInputPrefixMeasure P_0 n) (refFadingMeasure n σ_h) hρ₀ hρ₁.le hσ hr
    (fadingMeasure_absolutelyContinuous_refFadingMeasure hρ₀ hρ₁ hσh)
    (hellingerIntegral_fadingMeasure_refFadingMeasure_ne_top hr₀ hρ₀ hρ₁ hσh hM) x y

/-- **Corollary 1 (`\label{col:lower_bound}`, Information Density Lower Bound under Non-Strict
Feasibility $\sigma_h^2 \ge \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$ for $\rho \in (0, 1)$)**:
for $P_0 > 0$, $\rho \in (0, 1)$, $\sigma_z \ne 0$, $r > 1$, and
$\sigma_h^2 \ge \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$, every $(x^n, y^n) \in \mathbb{R}^n
\times \mathbb{R}^n$ satisfies $\psi(x^n, y^n) \le \imath(x^n; y^n)$. -/
theorem infoDensity_ge_gaussianInfoDensityLowerBound_of_le {n : ℕ}
    {P_0 ρ σ_z σ_h r : ℝ} (hP : 0 < P_0) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hσ : σ_z ≠ 0) (hr : 1 < r)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) ≤ σ_h ^ 2) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r x y ≤
      infoDensity (gaussianInputPrefixMeasure P_0 n) ρ σ_z x y := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hσ2 : 0 < σ_h ^ 2 := lt_of_lt_of_le (by positivity) hfeas
  have hσh : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  have hM := posDef_renyiFadingMatrix_of_le n hr hρ₀ hρ₁ hfeas
  rw [gaussianInfoDensityLowerBound_eq_holderInfoDensityLowerBound hP hσ hσh hr]
  exact infoDensity_ge_holderInfoDensityLowerBound
    (gaussianInputPrefixMeasure P_0 n) (refFadingMeasure n σ_h) hρ₀.le hρ₁.le hσ hr
    (fadingMeasure_absolutelyContinuous_refFadingMeasure hρ₀.le hρ₁ hσh)
    (hellingerIntegral_fadingMeasure_refFadingMeasure_ne_top hr₀ hρ₀.le hρ₁ hσh hM) x y

/-- Extended-real (`EReal`) computable information density lower bound $\psi(x^n, y^n)$ from
Corollary 1 (`\label{col:lower_bound}`, Eq. (28)), faithfully assigning $-\infty$ when
$D_r(P_{H^n} \Vert Q_{H^n}) = \infty$ (such as the boundary $\rho = 0$,
$\sigma_h^2 = \frac{r - 1}{r}$). -/
def gaussianInfoDensityLowerBoundEReal {n : ℕ} (P_0 ρ σ_z σ_h r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EReal :=
  let s := r / (r - 1)
  ((Real.log (condOutputDensityGivenInput ρ σ_z x y) -
      (1 / s) * Real.log (gaussianHolderEnvelope σ_z P_0 σ_h s y) : ℝ) : EReal) -
    (((r - 1) / r : ℝ) : EReal) *
      (InformationTheory.renyiDiv (ENNReal.ofReal r)
        (fadingMeasure n ρ) (refFadingMeasure n σ_h) : EReal)

/-- **Corollary 1 (`\label{col:lower_bound}`, Extended-Real Form for All $\rho \in [0, 1)$,
$\sigma_h \ne 0$, $r > 1$)**:
holds unconditionally across the full parameter domain, including the boundary
$\rho = 0, \sigma_h^2 = \frac{r - 1}{r}$ where $D_r(P_{H^n} \Vert Q_{H^n}) = \infty$ and
$\psi(x^n, y^n) = -\infty$. -/
theorem infoDensity_ge_gaussianInfoDensityLowerBoundEReal {n : ℕ}
    {P_0 ρ σ_z σ_h r : ℝ} (hP : 0 < P_0) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_z ≠ 0)
    (hσh : σ_h ≠ 0) (hr : 1 < r) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityLowerBoundEReal P_0 ρ σ_z σ_h r x y ≤
      (infoDensity (gaussianInputPrefixMeasure P_0 n) ρ σ_z x y : EReal) := by
  have hs : 0 < r / (r - 1) := (Real.HolderConjugate.conjExponent hr).symm.pos
  have hEq : gaussianInfoDensityLowerBoundEReal P_0 ρ σ_z σ_h r x y =
      holderInfoDensityLowerBoundOfEReal (gaussianInputPrefixMeasure P_0 n)
        (fadingMeasure n ρ) (refFadingMeasure n σ_h) σ_z r x y := by
    rw [gaussianInfoDensityLowerBoundEReal, holderInfoDensityLowerBoundOfEReal,
      condOutputDensityGivenInputOf_fadingMeasure hρ₀ hρ₁.le hσ x y,
      integral_condOutputDensityGivenFading_rpow_refFadingMeasure hP hσ hσh hs y]
  rw [hEq, ← infoDensityOf_fadingMeasure (gaussianInputPrefixMeasure P_0 n) hρ₀ hρ₁.le hσ x y]
  exact infoDensityOf_ge_holderInfoDensityLowerBoundOfEReal
    (gaussianInputPrefixMeasure P_0 n) (fadingMeasure n ρ) (refFadingMeasure n σ_h) hσ hr
    (fadingMeasure_absolutelyContinuous_refFadingMeasure hρ₀ hρ₁ hσh) x y

/-- **VLSF Decoding Reliability Guarantee for the Computable Lower Bound $\psi(x^n, y^n)$
(Fixed Message)** (Corollary 1 combined with Theorem 1 `\label{thm:threshold_based_rule}`):
driving the threshold-based VLSF decoder by $\psi(x^n, y^n)$ at threshold
$\gamma \ge \log \frac{M - 1}{\epsilon}$ guarantees stopping error probability
$\le (M - 1) e^{-\gamma} \le \epsilon$. -/
theorem vlsfSampleMeasure_gaussianInfoDensityLowerBound_stopping_error_prob_le
    {P_0 ρ σ_z σ_h r : ℝ} (hP : 0 < P_0) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_z ≠ 0) (hr : 1 < r)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2)
    {M : ℕ} (hM : 0 < M) {ε γ : ℝ} (hε : 0 < ε) (hγ : Real.log (((M : ℝ) - 1) / ε) ≤ γ)
    (m : Fin M) :
    (vlsfSampleMeasure M (gaussianSignalingMeasure P_0))
        {ω | vlsfScoreStoppingTime
            (fun _ ↦ gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r) γ
            (vlsfSampleCodebook ω) (vlsfSampleOutput ρ σ_z m ω) < ⊤ ∧
          vlsfScoreDecodedMessage
            (fun _ ↦ gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r) γ
            (vlsfSampleCodebook ω) (vlsfSampleOutput ρ σ_z m ω) ≠ some m} ≤
      ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ∧
    ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ≤ ENNReal.ofReal ε := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have hσh : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  have hscore : (fun k : ℕ ↦ gaussianInfoDensityLowerBound (n := k) P_0 ρ σ_z σ_h r) =
      fun k : ℕ ↦ holderInfoDensityLowerBound
        (inputPrefixMeasure (gaussianSignalingMeasure P_0) k)
        (refFadingMeasure k σ_h) ρ σ_z r := by
    ext k x y
    exact gaussianInfoDensityLowerBound_eq_holderInfoDensityLowerBound hP hσ hσh hr x y
  rw [hscore]
  exact vlsfSampleMeasure_holderInfoDensityLowerBound_stopping_error_prob_le
    (gaussianSignalingMeasure P_0) (fun k ↦ refFadingMeasure k σ_h) hρ₀ hρ₁.le hσ hr
    (fun k _ ↦ fadingMeasure_absolutelyContinuous_refFadingMeasure hρ₀ hρ₁ hσh)
    (fun k _ ↦ hellingerIntegral_fadingMeasure_refFadingMeasure_ne_top hr₀ hρ₀ hρ₁ hσh
      (posDef_renyiFadingMatrix_of_lt k hr hρ₀ hρ₁ hfeas))
    hM hε hγ m

/-- **VLSF Decoding Reliability Guarantee for the Computable Lower Bound $\psi(x^n, y^n)$
(Uniform Random Message $W$)** (Corollary 1 combined with Theorem 1):
taking probability jointly over the uniform message $W$, random codebook, fading process, and
noise, driving VLSF decoding by $\psi$ at threshold $\gamma \ge \log \frac{M - 1}{\epsilon}$
guarantees $\mathbb{P}[\tau < \infty \wedge \hat{W} \ne \mathrm{some}\, W] \le
(M - 1) e^{-\gamma} \le \epsilon$. -/
theorem vlsfJointMeasure_gaussianInfoDensityLowerBound_stopping_error_prob_le
    {P_0 ρ σ_z σ_h r : ℝ} (hP : 0 < P_0) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_z ≠ 0) (hr : 1 < r)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2)
    {M : ℕ} (hM : 0 < M) {ε γ : ℝ} (hε : 0 < ε) (hγ : Real.log (((M : ℝ) - 1) / ε) ≤ γ) :
    (vlsfJointMeasure M (gaussianSignalingMeasure P_0))
        {ω | vlsfScoreStoppingTime
            (fun _ ↦ gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r) γ
            (vlsfJointCodebook ω) (vlsfJointOutput ρ σ_z ω) < ⊤ ∧
          vlsfScoreDecodedMessage
            (fun _ ↦ gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r) γ
            (vlsfJointCodebook ω) (vlsfJointOutput ρ σ_z ω) ≠ some (vlsfJointMessage ω)} ≤
      ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ∧
    ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ≤ ENNReal.ofReal ε := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have hσh : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  have hscore : (fun k : ℕ ↦ gaussianInfoDensityLowerBound (n := k) P_0 ρ σ_z σ_h r) =
      fun k : ℕ ↦ holderInfoDensityLowerBound
        (inputPrefixMeasure (gaussianSignalingMeasure P_0) k)
        (refFadingMeasure k σ_h) ρ σ_z r := by
    ext k x y
    exact gaussianInfoDensityLowerBound_eq_holderInfoDensityLowerBound hP hσ hσh hr x y
  rw [hscore]
  exact vlsfJointMeasure_holderInfoDensityLowerBound_stopping_error_prob_le
    (gaussianSignalingMeasure P_0) (fun k ↦ refFadingMeasure k σ_h) hρ₀ hρ₁.le hσ hr
    (fun k _ ↦ fadingMeasure_absolutelyContinuous_refFadingMeasure hρ₀ hρ₁ hσh)
    (fun k _ ↦ hellingerIntegral_fadingMeasure_refFadingMeasure_ne_top hr₀ hρ₀ hρ₁ hσh
      (posDef_renyiFadingMatrix_of_lt k hr hρ₀ hρ₁ hfeas))
    hM hε hγ

end Corollary1GaussianLowerBound

/-! ### 3. Remark 3: Tractable Gaussian upper bound and two-sided information density sandwich -/

section Remark3GaussianUpperBound

/-- 1D scalar log-envelope integral
$\int_{\mathbb{R}} \log \phi_{v_k}(y_k)\,\phi_{\sigma_h^2}(h_k)\,\mathrm{d}h_k$
with $v_k = \sigma_z^2 + P_0 h_k^2$ (Remark 3). -/
def scalarLogEnvelope (σ_z P_0 σ_h y_k : ℝ) : ℝ :=
  ∫ h_k : ℝ, Real.log (zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k) *
    zeroMeanGaussianPDF (σ_h ^ 2) h_k
/-- Definitional unfolding of `scalarLogEnvelope`. -/
theorem scalarLogEnvelope_def (σ_z P_0 σ_h y_k : ℝ) :
    scalarLogEnvelope σ_z P_0 σ_h y_k =
      ∫ h_k : ℝ, Real.log (zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k) *
        zeroMeanGaussianPDF (σ_h ^ 2) h_k := rfl

/-- Additive $n$-dimensional Gaussian log-envelope
$\sum_{k=1}^n \int_{\mathbb{R}} \log \phi_{v_k}(y_k)\,\phi_{\sigma_h^2}(h_k)\,\mathrm{d}h_k$
evaluating $\mathbb{E}_{Q_{H^n}}[\log f_{Y^n \mid H^n}(y^n \mid H^n)]$ under Gaussian signaling
$P_X = \mathcal{N}(0, P_0)$ and $Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$ (Remark 3). -/
def gaussianLogEnvelope {n : ℕ} (σ_z P_0 σ_h : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin n, scalarLogEnvelope σ_z P_0 σ_h (y k)
/-- Definitional unfolding of `gaussianLogEnvelope`. -/
theorem gaussianLogEnvelope_def {n : ℕ} (σ_z P_0 σ_h : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussianLogEnvelope σ_z P_0 σ_h y = ∑ k : Fin n, scalarLogEnvelope σ_z P_0 σ_h (y k) := rfl

/-- Explicit expansion of $\log \phi_{v_k}(y_k)$ for $P_0 \ge 0$ and $\sigma_z \ne 0$:
$\log \phi_{v_k}(y_k) = -\frac{1}{2} \log(2\pi v_k) - \frac{y_k^2}{2 v_k}$. -/
theorem log_zeroMeanGaussianPDF_fadingCondOutputVar
    {P_0 σ_z : ℝ} (hP : 0 ≤ P_0) (hσ : σ_z ≠ 0) (h_k y_k : ℝ) :
    Real.log (zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * fadingCondOutputVar σ_z P_0 h_k) -
        y_k ^ 2 / (2 * fadingCondOutputVar σ_z P_0 h_k) := by
  have hvk : 0 < fadingCondOutputVar σ_z P_0 h_k := fadingCondOutputVar_pos hP hσ h_k
  have h2pivk : 0 < 2 * Real.pi * fadingCondOutputVar σ_z P_0 h_k := by positivity
  rw [zeroMeanGaussianPDF_eq hvk.le,
    Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr h2pivk)).ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt h2pivk.le, Real.log_exp]
  ring

/-- Quadratic growth bound on $|\log \phi_{v_k}(y_k)|$ for $P_0 \ge 0$ and $\sigma_z \ne 0$. -/
private lemma norm_log_zeroMeanGaussianPDF_fadingCondOutputVar_le
    {P_0 σ_z : ℝ} (hP : 0 ≤ P_0) (hσ : σ_z ≠ 0) (h_k y_k : ℝ) :
    ‖Real.log (zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k)‖ ≤
      (|Real.log (2 * Real.pi * σ_z ^ 2)| + Real.pi * σ_z ^ 2 +
        y_k ^ 2 / (2 * σ_z ^ 2)) + (Real.pi * P_0) * h_k ^ 2 := by
  set vk := fadingCondOutputVar σ_z P_0 h_k
  have hσ2 : 0 < σ_z ^ 2 := sq_pos_of_ne_zero hσ
  have hle_vk : σ_z ^ 2 ≤ vk := sq_le_fadingCondOutputVar hP σ_z h_k
  have hvk : 0 < vk := lt_of_lt_of_le hσ2 hle_vk
  have h2pivk : 0 < 2 * Real.pi * vk := by positivity
  have hlog_low : Real.log (2 * Real.pi * σ_z ^ 2) ≤ Real.log (2 * Real.pi * vk) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hle_vk (by positivity))
  have hlog_high : Real.log (2 * Real.pi * vk) ≤ 2 * Real.pi * vk :=
    le_trans (Real.log_le_sub_one_of_pos h2pivk) (by linarith)
  have hlog_abs : |Real.log (2 * Real.pi * vk)| ≤
      |Real.log (2 * Real.pi * σ_z ^ 2)| + 2 * Real.pi * vk := by
    rw [abs_le]
    have h1 := neg_abs_le (Real.log (2 * Real.pi * σ_z ^ 2))
    have h2 := le_abs_self (Real.log (2 * Real.pi * σ_z ^ 2))
    constructor <;> linarith
  have hdiv_le : y_k ^ 2 / (2 * vk) ≤ y_k ^ 2 / (2 * σ_z ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg y_k) (by positivity) (by linarith)
  have hdiv_nonneg : 0 ≤ y_k ^ 2 / (2 * vk) := by positivity
  rw [log_zeroMeanGaussianPDF_fadingCondOutputVar hP hσ h_k y_k, Real.norm_eq_abs]
  change |-(1 / 2 : ℝ) * Real.log (2 * Real.pi * vk) - y_k ^ 2 / (2 * vk)| ≤ _
  have habs : |-(1 / 2 : ℝ) * Real.log (2 * Real.pi * vk) - y_k ^ 2 / (2 * vk)| ≤
      (1 / 2 : ℝ) * |Real.log (2 * Real.pi * vk)| + y_k ^ 2 / (2 * vk) := by
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hdiv_nonneg]
  have h2pi_vk : 2 * Real.pi * vk = 2 * (Real.pi * σ_z ^ 2 + (Real.pi * P_0) * h_k ^ 2) := by
    dsimp [vk, fadingCondOutputVar]; ring
  have habs_nn : 0 ≤ |Real.log (2 * Real.pi * σ_z ^ 2)| := abs_nonneg _
  linarith

/-- Integrability of $h_k \mapsto \log \phi_{v_k}(y_k)$ under $\mathcal{N}(0, \sigma_h^2)$. -/
theorem integrable_log_zeroMeanGaussianPDF_gaussianReal
    {P_0 σ_z : ℝ} (hP : 0 ≤ P_0) (hσ : σ_z ≠ 0) (σ_h y_k : ℝ) :
    Integrable
      (fun h_k : ℝ ↦ Real.log (zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k))
      (gaussianReal 0 (σ_h ^ 2).toNNReal) := by
  have hm : Measurable fun h_k : ℝ ↦
      Real.log (zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k) :=
    Real.measurable_log.comp (measurable_zeroMeanGaussianPDF_uncurry.comp
      ((continuous_fadingCondOutputVar σ_z P_0).prodMk continuous_const).measurable)
  have hsq : Integrable (fun h_k : ℝ ↦ h_k ^ 2) (gaussianReal 0 (σ_h ^ 2).toNNReal) :=
    (memLp_id_gaussianReal (2 : ℝ≥0)).integrable_sq
  have hdom : Integrable
      (fun h_k : ℝ ↦ (|Real.log (2 * Real.pi * σ_z ^ 2)| + Real.pi * σ_z ^ 2 +
        y_k ^ 2 / (2 * σ_z ^ 2)) + (Real.pi * P_0) * h_k ^ 2)
      (gaussianReal 0 (σ_h ^ 2).toNNReal) :=
    (integrable_const _).add (hsq.const_mul (Real.pi * P_0))
  exact hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun h_k ↦
    norm_log_zeroMeanGaussianPDF_fadingCondOutputVar_le hP hσ h_k y_k)

/-- Representation of `scalarLogEnvelope` as an expectation under $\mathcal{N}(0, \sigma_h^2)$
for $\sigma_h \ne 0$. -/
theorem scalarLogEnvelope_eq_integral_gaussianReal
    {σ_h : ℝ} (hσh : σ_h ≠ 0) (σ_z P_0 y_k : ℝ) :
    scalarLogEnvelope σ_z P_0 σ_h y_k =
      ∫ h_k : ℝ, Real.log (zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 h_k) y_k)
        ∂(gaussianReal 0 (σ_h ^ 2).toNNReal) :=
  (integral_gaussianReal_zero_eq_integral_mul (sq_pos_of_ne_zero hσh) _).symm

/-- **Integrability of $h^n \mapsto \log f_{Y^n \mid H^n}(y^n \mid h^n)$ under
$Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$ for Gaussian signaling** (Remark 3). -/
theorem integrable_log_condOutputDensityGivenFading_refFadingMeasure {n : ℕ}
    {P_0 σ_z : ℝ} (hP : 0 < P_0) (hσ : σ_z ≠ 0) (σ_h : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun h : EuclideanSpace ℝ (Fin n) ↦
        Real.log (condOutputDensityGivenFading (gaussianInputPrefixMeasure P_0 n) σ_z h y))
      (refFadingMeasure n σ_h) := by
  rw [refFadingMeasure_eq_map_pi n σ_h, integrable_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ))]
  have hsum : (fun h : Fin n → ℝ ↦ Real.log (condOutputDensityGivenFading
        (gaussianInputPrefixMeasure P_0 n) σ_z (WithLp.toLp 2 h) y)) =
      fun h : Fin n → ℝ ↦ ∑ k : Fin n,
        Real.log (zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 (h k)) (y k)) := by
    ext h; rw [condOutputDensityGivenFading_gaussianSignaling hP hσ, Real.log_prod fun k _ ↦
      (zeroMeanGaussianPDF_pos (fadingCondOutputVar_pos hP.le hσ (h k)) (y k)).ne']
  change Integrable (fun h : Fin n → ℝ ↦ Real.log (condOutputDensityGivenFading
      (gaussianInputPrefixMeasure P_0 n) σ_z (WithLp.toLp 2 h) y))
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (σ_h ^ 2).toNNReal)
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun k _ ↦ MeasureTheory.integrable_comp_eval
    (μ := fun _ : Fin n ↦ gaussianReal 0 (σ_h ^ 2).toNNReal)
    (integrable_log_zeroMeanGaussianPDF_gaussianReal hP.le hσ σ_h (y k))

/-- **Remark 3 coordinatewise factorization of
$\mathbb{E}_{Q_{H^n}}[\log f_{Y^n \mid H^n}(y^n \mid H^n)]$**:
for $P_0 > 0$, $\sigma_z \ne 0$, and $\sigma_h \ne 0$,
$\int_{\mathbb{R}^n} \log f_{Y^n \mid H^n}(y^n \mid h^n)\,\mathrm{d}Q_{H^n}(h^n) =
  \sum_{k=1}^n \int_{\mathbb{R}} \log \phi_{v_k}(y_k)\,\phi_{\sigma_h^2}(h_k)\,\mathrm{d}h_k$. -/
theorem integral_log_condOutputDensityGivenFading_refFadingMeasure {n : ℕ}
    {P_0 σ_z σ_h : ℝ} (hP : 0 < P_0) (hσ : σ_z ≠ 0) (hσh : σ_h ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∫ h, Real.log (condOutputDensityGivenFading (gaussianInputPrefixMeasure P_0 n) σ_z h y)
      ∂(refFadingMeasure n σ_h)) = gaussianLogEnvelope σ_z P_0 σ_h y := by
  rw [refFadingMeasure_eq_map_pi n σ_h, integral_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ))]
  have hsum : (fun h : Fin n → ℝ ↦ Real.log (condOutputDensityGivenFading
        (gaussianInputPrefixMeasure P_0 n) σ_z (WithLp.toLp 2 h) y)) =
      fun h : Fin n → ℝ ↦ ∑ k : Fin n,
        Real.log (zeroMeanGaussianPDF (fadingCondOutputVar σ_z P_0 (h k)) (y k)) := by
    ext h; rw [condOutputDensityGivenFading_gaussianSignaling hP hσ, Real.log_prod fun k _ ↦
      (zeroMeanGaussianPDF_pos (fadingCondOutputVar_pos hP.le hσ (h k)) (y k)).ne']
  change (∫ h : Fin n → ℝ, Real.log (condOutputDensityGivenFading
      (gaussianInputPrefixMeasure P_0 n) σ_z (WithLp.toLp 2 h) y)
      ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 (σ_h ^ 2).toNNReal)) = _
  rw [hsum, integral_finsetSum Finset.univ fun k _ ↦
      MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 (σ_h ^ 2).toNNReal)
        (integrable_log_zeroMeanGaussianPDF_gaussianReal hP.le hσ σ_h (y k)),
    gaussianLogEnvelope_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin n ↦ gaussianReal 0 (σ_h ^ 2).toNNReal)
      (integrable_log_zeroMeanGaussianPDF_gaussianReal hP.le hσ σ_h (y k)).aestronglyMeasurable,
    ← scalarLogEnvelope_eq_integral_gaussianReal hσh]

/-- Tractable Gaussian information density upper bound $\varphi_{\mathrm{G}}(x^n, y^n)$
(Theorem 3 + Remark 3 with the repaired KL divergence $D(Q_{H^n} \Vert P_{H^n})$):
$\varphi_{\mathrm{G}}(x^n, y^n) = \log f_{Y^n \mid X^n}(y^n \mid x^n) +
  D(Q_{H^n} \Vert P_{H^n}) -
  \sum_{k=1}^n \int_{\mathbb{R}} \log \phi_{v_k}(y_k)\,\phi_{\sigma_h^2}(h_k)\,\mathrm{d}h_k$. -/
def gaussianInfoDensityUpperBound {n : ℕ} (P_0 ρ σ_z σ_h : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (condOutputDensityGivenInput ρ σ_z x y) +
    (InformationTheory.klDiv (refFadingMeasure n σ_h) (fadingMeasure n ρ)).toReal -
    gaussianLogEnvelope σ_z P_0 σ_h y
/-- Definitional unfolding of `gaussianInfoDensityUpperBound`. -/
theorem gaussianInfoDensityUpperBound_def {n : ℕ} (P_0 ρ σ_z σ_h : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityUpperBound P_0 ρ σ_z σ_h x y =
      Real.log (condOutputDensityGivenInput ρ σ_z x y) +
        (InformationTheory.klDiv (refFadingMeasure n σ_h) (fadingMeasure n ρ)).toReal -
        gaussianLogEnvelope σ_z P_0 σ_h y := rfl

/-- Printed-direction Gaussian upper bound $\varphi_{\mathrm{G,paper}}(x^n, y^n)$ with forward KL
divergence $D(P_{H^n} \Vert Q_{H^n})$ from Eq. (31) (`\label{eq:def_upper_bound_psi}`) and
Remark 3. -/
def gaussianInfoDensityUpperBoundPaper {n : ℕ} (P_0 ρ σ_z σ_h : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (condOutputDensityGivenInput ρ σ_z x y) +
    (InformationTheory.klDiv (fadingMeasure n ρ) (refFadingMeasure n σ_h)).toReal -
    gaussianLogEnvelope σ_z P_0 σ_h y

/-- Exact identification of `gaussianInfoDensityUpperBound` with `klInfoDensityUpperBound` under
Gaussian signaling $P_{X^n} = \mathcal{N}(0, P_0)^{\otimes n}$ and
$Q_{H^n} = \mathcal{N}(0, \sigma_h^2 I_n)$. -/
theorem gaussianInfoDensityUpperBound_eq_klInfoDensityUpperBound {n : ℕ}
    {P_0 ρ σ_z σ_h : ℝ} (hP : 0 < P_0) (hσ : σ_z ≠ 0) (hσh : σ_h ≠ 0)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityUpperBound P_0 ρ σ_z σ_h x y =
      klInfoDensityUpperBound (gaussianInputPrefixMeasure P_0 n)
        (refFadingMeasure n σ_h) ρ σ_z x y := by
  rw [gaussianInfoDensityUpperBound_def, klInfoDensityUpperBound_def,
    integral_log_condOutputDensityGivenFading_refFadingMeasure hP hσ hσh y]

/-- Closed-form KL expansion of `gaussianInfoDensityUpperBound` for $n \ge 1$, $\rho \in [0, 1)$,
and $\sigma_h \ne 0$, using the explicit precision trace
$\mathrm{tr}(\Sigma_{H^n}^{-1}) = \frac{n + (n - 2)\rho^2}{1 - \rho^2}$. -/
theorem gaussianInfoDensityUpperBound_eq_closedForm {n : ℕ} (hn : 0 < n)
    {P_0 ρ σ_z σ_h : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσh : σ_h ≠ 0)
    (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityUpperBound P_0 ρ σ_z σ_h x y =
      Real.log (condOutputDensityGivenInput ρ σ_z x y) +
        2⁻¹ * (((n - 1 : ℕ) : ℝ) * Real.log (1 - ρ ^ 2) - (n : ℝ) * Real.log (σ_h ^ 2) -
          (n : ℝ) + (σ_h ^ 2) * (((n : ℝ) + ((n : ℝ) - 2) * ρ ^ 2) / (1 - ρ ^ 2))) -
        gaussianLogEnvelope σ_z P_0 σ_h y := by
  rw [gaussianInfoDensityUpperBound_def,
    toReal_klDiv_refFadingMeasure_fadingMeasure hn hρ₀ hρ₁ hσh]

/-- **Theorem 3 + Remark 3 Tractable Gaussian Information Density Upper Bound**:
for $P_0 > 0$, $\rho \in [0, 1)$, $\sigma_z \ne 0$, and $\sigma_h \ne 0$, every input–output
realization $(x^n, y^n) \in \mathbb{R}^n \times \mathbb{R}^n$ satisfies
$\imath(x^n; y^n) \le \varphi_{\mathrm{G}}(x^n, y^n)$. -/
theorem infoDensity_le_gaussianInfoDensityUpperBound {n : ℕ}
    {P_0 ρ σ_z σ_h : ℝ} (hP : 0 < P_0) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hσ : σ_z ≠ 0) (hσh : σ_h ≠ 0) (x y : EuclideanSpace ℝ (Fin n)) :
    infoDensity (gaussianInputPrefixMeasure P_0 n) ρ σ_z x y ≤
      gaussianInfoDensityUpperBound P_0 ρ σ_z σ_h x y := by
  have hS_Q := posDef_refFadingCovMatrix n hσh
  have hS_P := posDef_fadingCovMatrix n hρ₀ hρ₁
  rw [gaussianInfoDensityUpperBound_eq_klInfoDensityUpperBound hP hσ hσh]
  exact infoDensity_le_klInfoDensityUpperBound
    (gaussianInputPrefixMeasure P_0 n) (refFadingMeasure n σ_h) hρ₀ hρ₁.le hσ
    (fadingMeasure_absolutelyContinuous_refFadingMeasure hρ₀ hρ₁ hσh)
    (InformationTheory.klDiv_multivariateGaussian_ne_top hS_Q hS_P) x y
    (integrable_log_condOutputDensityGivenFading_refFadingMeasure hP hσ σ_h y)

/-- **Two-Sided Information Density Sandwich under Gaussian Signaling**
(Corollary 1 + Theorem 3 + Remark 3):
for $P_0 > 0$, $\rho \in [0, 1)$, $\sigma_z \ne 0$, $r > 1$, and
$\sigma_h^2 > \frac{r - 1}{r} \frac{1 + \rho}{1 - \rho}$, every input–output realization
$(x^n, y^n) \in \mathbb{R}^n \times \mathbb{R}^n$ satisfies
$\psi(x^n, y^n) \le \imath(x^n; y^n) \le \varphi_{\mathrm{G}}(x^n, y^n)$. -/
theorem gaussianInfoDensity_sandwich {n : ℕ}
    {P_0 ρ σ_z σ_h r : ℝ} (hP : 0 < P_0) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : σ_z ≠ 0) (hr : 1 < r)
    (hfeas : ((r - 1) / r) * ((1 + ρ) / (1 - ρ)) < σ_h ^ 2) (x y : EuclideanSpace ℝ (Fin n)) :
    gaussianInfoDensityLowerBound P_0 ρ σ_z σ_h r x y ≤
        infoDensity (gaussianInputPrefixMeasure P_0 n) ρ σ_z x y ∧
      infoDensity (gaussianInputPrefixMeasure P_0 n) ρ σ_z x y ≤
        gaussianInfoDensityUpperBound P_0 ρ σ_z σ_h x y := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hσ2 : 0 < σ_h ^ 2 := lt_trans (by positivity) hfeas
  have hσh : σ_h ≠ 0 := fun h ↦ by simp [h] at hσ2
  exact ⟨infoDensity_ge_gaussianInfoDensityLowerBound hP hρ₀ hρ₁ hσ hr hfeas x y,
    infoDensity_le_gaussianInfoDensityUpperBound hP hρ₀ hρ₁ hσ hσh x y⟩

end Remark3GaussianUpperBound

/-! ### 4. Section 4 (`\label{sec:numerical}`): Concrete parameter instantiation and non-vacuity -/

section Section4NumericalParameters

/-- **Section 4 (`\label{sec:numerical}`) Concrete Simulation Parameter Verification**:
for the paper's numerical parameters $\rho = 0.3 = \frac{3}{10}$, $P_0 = 100$, $\sigma_z = 1$,
$M = 2^{10} = 1024$ ($\log_2 M = 10$ bits), $\epsilon = 10^{-3}$,
$\gamma = \log \frac{2^{10} - 1}{10^{-3}}$, $r = 2$, and $\sigma_h = \sqrt{2}$:
1. the feasibility threshold evaluates to
   $\frac{r - 1}{r} \frac{1 + \rho}{1 - \rho} = \frac{13}{14} < 2 = \sigma_h^2$,
2. the two-sided information density sandwich
   $\psi(x^n, y^n) \le \imath(x^n; y^n) \le \varphi_{\mathrm{G}}(x^n, y^n)$
   holds for every blocklength $n \in \mathbb{N}$ and all $(x^n, y^n) \in \mathbb{R}^n \times
   \mathbb{R}^n$,
3. for every transmitted message $m \in \mathrm{Fin}(2^{10})$, the threshold-based VLSF decoder
   driven by $\psi$ achieves stopping error probability $\le 10^{-3}$, and
4. over the full joint space with uniform random message $W \in \mathrm{Fin}(2^{10})$,
   $\mathbb{P}[\tau < \infty \wedge \hat{W} \ne \mathrm{some}\, W] \le 10^{-3}$. -/
theorem section4_numerical_parameters_verification :
    (((2 : ℝ) - 1) / 2) * ((1 + 3 / 10) / (1 - 3 / 10)) = 13 / 14 ∧
    (13 / 14 : ℝ) < (Real.sqrt 2) ^ 2 ∧
    (∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)),
      gaussianInfoDensityLowerBound 100 (3 / 10) 1 (Real.sqrt 2) 2 x y ≤
          infoDensity (gaussianInputPrefixMeasure 100 n) (3 / 10) 1 x y ∧
        infoDensity (gaussianInputPrefixMeasure 100 n) (3 / 10) 1 x y ≤
          gaussianInfoDensityUpperBound 100 (3 / 10) 1 (Real.sqrt 2) x y) ∧
    (∀ m : Fin (2 ^ 10),
      let γ := Real.log ((((2 ^ 10 : ℕ) : ℝ) - 1) / (10 ^ (-3 : ℤ) : ℝ))
      (vlsfSampleMeasure (2 ^ 10) (gaussianSignalingMeasure 100))
          {ω | vlsfScoreStoppingTime
              (fun _ ↦ gaussianInfoDensityLowerBound 100 (3 / 10) 1 (Real.sqrt 2) 2) γ
              (vlsfSampleCodebook ω) (vlsfSampleOutput (3 / 10) 1 m ω) < ⊤ ∧
            vlsfScoreDecodedMessage
              (fun _ ↦ gaussianInfoDensityLowerBound 100 (3 / 10) 1 (Real.sqrt 2) 2) γ
              (vlsfSampleCodebook ω) (vlsfSampleOutput (3 / 10) 1 m ω) ≠ some m} ≤
        ENNReal.ofReal (10 ^ (-3 : ℤ) : ℝ)) ∧
    (let γ := Real.log ((((2 ^ 10 : ℕ) : ℝ) - 1) / (10 ^ (-3 : ℤ) : ℝ));
      (vlsfJointMeasure (2 ^ 10) (gaussianSignalingMeasure 100))
          {ω | vlsfScoreStoppingTime
              (fun _ ↦ gaussianInfoDensityLowerBound 100 (3 / 10) 1 (Real.sqrt 2) 2) γ
              (vlsfJointCodebook ω) (vlsfJointOutput (3 / 10) 1 ω) < ⊤ ∧
            vlsfScoreDecodedMessage
              (fun _ ↦ gaussianInfoDensityLowerBound 100 (3 / 10) 1 (Real.sqrt 2) 2) γ
              (vlsfJointCodebook ω) (vlsfJointOutput (3 / 10) 1 ω) ≠
                some (vlsfJointMessage ω)} ≤
        ENNReal.ofReal (10 ^ (-3 : ℤ) : ℝ)) := by
  have hthresh : (((2 : ℝ) - 1) / 2) * ((1 + 3 / 10) / (1 - 3 / 10)) = 13 / 14 := by norm_num
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : (13 / 14 : ℝ) < (Real.sqrt 2) ^ 2 := by rw [hsq]; norm_num
  have hfeas : (((2 : ℝ) - 1) / 2) * ((1 + 3 / 10) / (1 - 3 / 10)) < (Real.sqrt 2) ^ 2 := by
    rw [hthresh]; exact hlt
  refine ⟨hthresh, hlt, fun n x y ↦ gaussianInfoDensity_sandwich
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfeas x y,
    fun m ↦ ?_, ?_⟩
  · have hrel := vlsfSampleMeasure_gaussianInfoDensityLowerBound_stopping_error_prob_le
      (P_0 := 100) (ρ := 3 / 10) (σ_z := 1) (σ_h := Real.sqrt 2) (r := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfeas
      (M := 2 ^ 10) (by positivity) (ε := (10 ^ (-3 : ℤ) : ℝ))
      (γ := Real.log ((((2 ^ 10 : ℕ) : ℝ) - 1) / (10 ^ (-3 : ℤ) : ℝ)))
      (by norm_num) le_rfl m
    exact hrel.1.trans hrel.2
  · have hrel := vlsfJointMeasure_gaussianInfoDensityLowerBound_stopping_error_prob_le
      (P_0 := 100) (ρ := 3 / 10) (σ_z := 1) (σ_h := Real.sqrt 2) (r := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfeas
      (M := 2 ^ 10) (by positivity) (ε := (10 ^ (-3 : ℤ) : ℝ))
      (γ := Real.log ((((2 ^ 10 : ℕ) : ℝ) - 1) / (10 ^ (-3 : ℤ) : ℝ)))
      (by norm_num) le_rfl
    exact hrel.1.trans hrel.2

end Section4NumericalParameters

end Papers.arxiv_2604_16062
