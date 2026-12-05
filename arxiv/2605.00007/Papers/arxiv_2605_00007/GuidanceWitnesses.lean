module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2605_00007.Defs
public import Papers.arxiv_2605_00007.GoverningEquations
public import Papers.arxiv_2605_00007.LQGReduction
public import Papers.arxiv_2605_00007.LinearGuidance
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Regularity Helpers and Joint LQG Non-Vacuity Witnesses

Provides Gaussian density/polynomial integrability helpers and explicit finite-dimensional
non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` for the linear mean-field guidance theory
(`thm:linear-guidance`, `cor:delta-IC`, `mf_arXiv02_23_26.tex`, lines 640--726 and 1292--1421,
`arXiv:2605.00007` (v1)):

* `linearGuidance_joint_lqg_witness`: joint KFP and MF-HJB solution `(p, J)` for isotropic
  quadratic interaction `β = 4`, discharging every regularity hypothesis of
  `thm_linear_guidance_effectivePotential` and deriving `HasDerivAt ... 0` and linear mean
  interpolation via that theorem.
* `thm_linear_guidance_guided_joint_witness` and `cor_delta_IC_joint_witness`: joint witnesses
  discharging `thm_linear_guidance_guided` and `cor_delta_IC`.

Formalization notes: None.
-/

public section

namespace Papers.arxiv_2605_00007

open MeasureTheory InnerProductSpace Filter ProbabilityTheory TauCeti.PDE
open scoped RealInnerProductSpace Laplacian Matrix Gradient Topology NNReal

section JointWitnesses

lemma multivariateGaussianPDFReal_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {Sig : Matrix ι ι ℝ} (hSig : Sig.PosDef) :
    volume.withDensity (fun y ↦ ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal m Sig y)) =
        ProbabilityTheory.multivariateGaussian m Sig ∧
      Integrable (TauCeti.Probability.multivariateGaussianPDFReal m Sig) ∧
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m Sig x = 1 ∧
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m Sig x • x = m := by
  let pDens := TauCeti.Probability.multivariateGaussianPDFReal m Sig
  have hp_nn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m Sig
  have hp_meas := TauCeti.Probability.measurable_multivariateGaussianPDFReal m Sig
  have hμ : volume.withDensity (fun y ↦ ENNReal.ofReal (pDens y)) =
      ProbabilityTheory.multivariateGaussian m Sig := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hSig m]
    congr 1 with y; exact (TauCeti.Probability.multivariateGaussianPDF_def m Sig ▸ rfl)
  have hlint : ∫⁻ y, ENNReal.ofReal (pDens y) ∂volume = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] using
      congrArg (fun ν : Measure (EuclideanSpace ℝ ι) ↦ ν Set.univ) hμ
  refine ⟨hμ, ⟨hp_meas.aestronglyMeasurable, ?_⟩, ?_, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]; simp_rw [Real.norm_eq_abs, fun y ↦ abs_of_nonneg (hp_nn y)]
    rw [hlint]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hp_nn) hp_meas.aestronglyMeasurable,
      hlint, ENNReal.toReal_one]
  · have h1 : ∫ x, x ∂ProbabilityTheory.multivariateGaussian m Sig = m :=
      ProbabilityTheory.integral_id_multivariateGaussian
    rw [← hμ, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    conv_rhs => rw [← h1]
    exact integral_congr_ae (.of_forall fun y ↦ by simp [ENNReal.toReal_ofReal (hp_nn y)])

lemma integrable_exp_neg_mul_norm_sq_mul_poly {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-c * ‖x‖ ^ 2) * (1 + ‖x‖ ^ 3)) := by
  let Sigc : Matrix (Fin 2) (Fin 2) ℝ := (1 / (2 * c)) • 1
  have hSigc : Sigc.PosDef := Matrix.PosDef.one.smul (by positivity)
  let μ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) Sigc
  have h3 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (3 : ℝ)) μ :=
    TauCeti.integrable_norm_rpow_of_memLp_id_ofReal (by norm_num)
      (ProbabilityTheory.IsGaussian.memLp_id μ (ENNReal.ofReal 3) ENNReal.ofReal_ne_top)
  have hsum : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) + ‖x‖ ^ 3) μ := by
    simpa [Real.rpow_natCast] using (integrable_const (1 : ℝ)).add h3
  obtain ⟨hμ, _, _, _⟩ := multivariateGaussianPDFReal_props (0 : EuclideanSpace ℝ (Fin 2)) hSigc
  rw [show μ = volume.withDensity (fun y ↦ ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal 0 Sigc y)) from hμ.symm,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).aemeasurable
      (.of_forall fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)] at hsum
  have hinv : Sigc⁻¹ = (2 * c) • 1 := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sigc] <;> field_simp [hc.ne'])
  let k : ℝ := (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Sigc.det ^ (-(1 : ℝ) / 2)
  have hk_pos : 0 < k := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hSigc.det_pos _)
  have hpdf : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.Probability.multivariateGaussianPDFReal 0 Sigc x = k * Real.exp (-c * ‖x‖ ^ 2) :=
    fun x ↦ by
      simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hinv,
        sub_zero, show ((2 * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin x =
          (2 * c) • x by ext i; simp [Matrix.toEuclideanLin],
        inner_smul_right, real_inner_self_eq_norm_sq, k, Nat.cast_ofNat]
      congr 2; ring
  exact (hsum.const_mul k⁻¹).congr (.of_forall fun x ↦ by
    dsimp only; rw [smul_eq_mul, hpdf x, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne',
      one_mul])

lemma one_add_norm_cube_le (x : EuclideanSpace ℝ (Fin 2)) :
    (1 + ‖x‖) ^ 3 ≤ 8 * (1 + ‖x‖ ^ 3) := by
  rcases le_total ‖x‖ 1 with h1 | h1
  · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) 3
    nlinarith [pow_nonneg (norm_nonneg x) 3]
  · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) 3
    nlinarith [pow_nonneg (norm_nonneg x) 3]

lemma integrable_of_bound_exp_mul_poly {F : Type*} [NormedAddCommGroup F]
    {g : EuclideanSpace ℝ (Fin 2) → F} (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hg : Continuous g)
    (k : ℕ) (hk : k ≤ 3)
    (hbd : ∀ x, ‖g x‖ ≤ C * (Real.exp (-c * ‖x‖ ^ 2) * (1 + ‖x‖) ^ k)) :
    Integrable g :=
  ((integrable_exp_neg_mul_norm_sq_mul_poly hc).const_mul (8 * C)).mono'
    hg.aestronglyMeasurable (.of_forall fun x ↦ (hbd x).trans (by
      have h1 := (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hk).trans
        (one_add_norm_cube_le x)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
        hC).trans_eq (by ring)))

lemma integrable_norm_mul_norm {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {c Ca Cb : ℝ} (hc : 0 < c) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    {a : EuclideanSpace ℝ (Fin 2) → F} {b : EuclideanSpace ℝ (Fin 2) → G}
    (ha : Continuous a) (hb : Continuous b) (ka kb : ℕ) (hk : ka + kb ≤ 3)
    (hba : ∀ x, ‖a x‖ ≤ Ca * (1 + ‖x‖) ^ ka)
    (hbb : ∀ x, ‖b x‖ ≤ Cb * (Real.exp (-c * ‖x‖ ^ 2) * (1 + ‖x‖) ^ kb)) :
    Integrable (fun x ↦ ‖a x‖ * ‖b x‖) :=
  integrable_of_bound_exp_mul_poly c (Ca * Cb) hc (mul_nonneg hCa hCb) (ha.norm.mul hb.norm)
    (ka + kb) hk fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
        pow_add]
      nlinarith [mul_le_mul (hba x) (hbb x) (norm_nonneg _) (by positivity)]

lemma gaussian_constCov_integrability_aux (a_drift s_ctrl : ℝ)
    (m s : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hp_nn : ∀ τ x, 0 ≤ p τ x) (hp_cd : ∀ τ, ContDiff ℝ 2 (p τ)) (hcont_u : ∀ τ, Continuous (u τ))
    {t : ℝ} (hcont_dp : Continuous (fun x ↦ deriv (fun τ' ↦ p τ' x) t))
    (hu_eq : ∀ τ z, u τ z = (-s_ctrl) • z - s τ) (hf_eq : ∀ τ z, f τ z = a_drift • z)
    (hfd_u : ∀ τ x, fderiv ℝ (u τ) x = (-s_ctrl) • ContinuousLinearMap.id ℝ _)
    (hlap_u : ∀ τ x, Δ (u τ) x = 0)
    (hdiv_fu : ∀ τ x, pointwiseDiv (fun z ↦ f τ z + u τ z) x = 2 * (a_drift - s_ctrl))
    (hgrad_p : ∀ τ x, ∇ (p τ) x = (-4 * p τ x) • (x - m τ))
    (hlap_p : ∀ τ x, Δ (p τ) x = 16 * p τ x * ‖x - m τ‖ ^ 2 - 8 * p τ x)
    {D Kxm Ku Kfu Kdp : ℝ} (hD_pos : 0 ≤ D) (hKxm_nn : 0 ≤ Kxm) (hKu_nn : 0 ≤ Ku)
    (hKfu_nn : 0 ≤ Kfu) (hKdp_nn : 0 ≤ Kdp)
    {I_t : Set ℝ} (hI_mem : I_t ∈ 𝓝 t) (ht_icc : t ∈ Set.Icc (-1 : ℝ) 2)
    (hI_icc : ∀ {τ}, τ ∈ I_t → τ ∈ Set.Icc (-1 : ℝ) 2)
    (hp_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x, p τ x ≤ D * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))
    (hxm_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x, ‖x - m τ‖ ≤ Kxm * (1 + ‖x‖))
    (hu_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x, ‖u τ x‖ ≤ Ku * (1 + ‖x‖))
    (hfu_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x, ‖f τ x + u τ x‖ ≤ Kfu * (1 + ‖x‖))
    (hp_der_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x,
      |deriv (fun τ' ↦ p τ' x) τ| ≤ Kdp * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖))) :
    Integrable (fun x ↦ deriv (fun τ ↦ p τ x) t • u t x) ∧
      (∀ᶠ τ in 𝓝 t, Integrable (fun x ↦ p τ x • x)) ∧
      (∀ᶠ τ in 𝓝 t, Integrable (fun x ↦ p τ x • u τ x)) ∧
      Integrable (fun x ↦ ‖x‖ * ‖p t x • (f t x + u t x)‖) ∧
      Integrable (fun x ↦ ‖x‖ * |pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x|) ∧
      Integrable (fun x ↦ ‖x‖ * ‖∇ (p t) x‖) ∧ Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖p t x • (f t x + u t x)‖) ∧
      Integrable (fun x ↦ ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x|) ∧
      Integrable (fun x ↦ ‖fderiv ℝ (u t) x‖ * ‖p t x • (f t x + u t x)‖) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖) ∧
      Integrable (fun x ↦ |p t x| * ‖fderiv ℝ (u t) x‖) ∧
      Integrable (fun x ↦ ‖u t x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖) := by
  have hc_half : (0 : ℝ) < 1 / 2 := by norm_num
  have h1x : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ 1 + ‖x‖ :=
    fun x ↦ le_add_of_nonneg_right (norm_nonneg x)
  have hcont_fu : Continuous (fun x ↦ f t x + u t x) := by
    rw [show (fun x ↦ f t x + u t x) = fun x ↦ (a_drift - s_ctrl) • x - s t from funext fun x ↦ by
      rw [hf_eq t x, hu_eq t x]; module]
    exact (continuous_id.const_smul (a_drift - s_ctrl)).sub continuous_const
  have hcont_gp : Continuous (∇ (p t)) := by
    rw [show ∇ (p t) = fun x ↦ (-4 * p t x) • (x - m t) from funext (hgrad_p t)]
    exact (continuous_const.mul (hp_cd t).continuous).smul (continuous_id.sub continuous_const)
  have hcont_lp : Continuous (Δ (p t)) := by
    rw [show Δ (p t) = fun x ↦ 16 * p t x * ‖x - m t‖ ^ 2 - 8 * p t x from funext (hlap_p t)]
    exact ((continuous_const.mul (hp_cd t).continuous).mul
      ((continuous_id.sub continuous_const).norm.pow 2)).sub
        (continuous_const.mul (hp_cd t).continuous)
  have hfu_diff : ∀ x, DifferentiableAt ℝ (fun z ↦ f t z + u t z) x := fun x ↦ by
    rw [show (fun z ↦ f t z + u t z) = fun z ↦ (a_drift - s_ctrl) • z - s t from funext fun z ↦ by
      rw [hf_eq t z, hu_eq t z]; module]
    exact ((differentiableAt_fun_id (𝕜 := ℝ)).const_smul (a_drift - s_ctrl)).sub_const (s t)
  have hcont_div : Continuous (pointwiseDiv (fun z ↦ p t z • (f t z + u t z))) := by
    rw [show pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) = fun x ↦
        ⟪∇ (p t) x, f t x + u t x⟫ + p t x * (2 * (a_drift - s_ctrl)) from funext fun x ↦ by
      rw [pointwiseDiv_smul (((hp_cd t).of_le (by simp)).differentiable one_ne_zero x) (hfu_diff x),
        hdiv_fu]]
    exact (hcont_gp.inner hcont_fu).add ((hp_cd t).continuous.mul_const _)
  have hcont_fdu : Continuous (fun x ↦ fderiv ℝ (u t) x) :=
    continuous_const.congr fun x ↦ (hfd_u t x).symm
  have hfd_u_bd : ∀ x, ‖fderiv ℝ (u t) x‖ ≤ |s_ctrl| * (1 + ‖x‖) ^ 0 := fun x ↦ by
    rw [hfd_u t x, norm_smul, Real.norm_eq_abs, abs_neg, pow_zero, mul_one]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have hp_grad_bd : ∀ x,
      ‖∇ (p t) x‖ ≤ (4 * Kxm * D) * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 1) :=
    fun x ↦ by
      rw [hgrad_p, norm_smul, Real.norm_eq_abs, abs_mul, show |(-4 : ℝ)| = 4 by norm_num,
        abs_of_nonneg (hp_nn t x), pow_one]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd t ht_icc x) (by norm_num))
        (hxm_bd t ht_icc x) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  let Kdiv : ℝ := 4 * Kxm * D * Kfu + 2 * |a_drift - s_ctrl| * D
  have hKdiv_nn : 0 ≤ Kdiv := by positivity
  have hdiv_bd : ∀ x, ‖pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x‖ ≤
      Kdiv * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) := fun x ↦ by
    rw [Real.norm_eq_abs,
      pointwiseDiv_smul (((hp_cd t).of_le (by simp)).differentiable one_ne_zero x) (hfu_diff x),
      hdiv_fu]
    have h1 : |⟪∇ (p t) x, f t x + u t x⟫| ≤
        4 * Kxm * D * Kfu * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) := by
      have hgp := hp_grad_bd x; rw [pow_one] at hgp
      have hmul := mul_le_mul hgp (hfu_bd t ht_icc x) (norm_nonneg _) (by positivity)
      nlinarith [abs_real_inner_le_norm (∇ (p t) x) (f t x + u t x),
        show (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖)) * (Kfu * (1 + ‖x‖)) =
          Kfu * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) by ring]
    have h2 : |p t x * (2 * (a_drift - s_ctrl))| ≤
        2 * |a_drift - s_ctrl| * D * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (hp_nn t x), abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have h12 := le_mul_of_one_le_right (Real.exp_pos (-(1 / 2 : ℝ) * ‖x‖ ^ 2)).le
        (one_le_pow₀ (n := 2) (h1x x))
      exact (mul_le_mul_of_nonneg_right ((hp_bd t ht_icc x).trans
        (mul_le_mul_of_nonneg_left h12 hD_pos)) (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by dsimp only [Kdiv]; linarith)
  let Klap : ℝ := (16 * Kxm ^ 2 + 8) * D
  have hKlap_nn : 0 ≤ Klap := by positivity
  have hlap_bd : ∀ x,
      ‖Δ (p t) x‖ ≤ Klap * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) := fun x ↦ by
    rw [Real.norm_eq_abs, hlap_p]
    have h1 : |16 * p t x * ‖x - m t‖ ^ 2| ≤
        16 * Kxm ^ 2 * D * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) := by
      rw [abs_mul, abs_mul, show |(16 : ℝ)| = 16 by norm_num, abs_of_nonneg (hp_nn t x),
        abs_of_nonneg (sq_nonneg _)]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hp_bd t ht_icc x) (by norm_num : (0 : ℝ) ≤
          16)) (pow_le_pow_left₀ (norm_nonneg _) (hxm_bd t ht_icc x) 2)
        (sq_nonneg _) (by positivity)
      exact hm.trans_eq (by ring)
    have h2 : |8 * p t x| ≤ 8 * D * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) := by
      rw [abs_mul, show |(8 : ℝ)| = 8 by norm_num, abs_of_nonneg (hp_nn t x)]
      exact (mul_le_mul_of_nonneg_left ((hp_bd t ht_icc x).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (n := 2) (h1x x))) hD_pos))
        (by norm_num)).trans_eq (by ring)
    exact (abs_sub _ _).trans (by dsimp only [Klap]; linarith)
  have hpfu_bd : ∀ x, ‖p t x • (f t x + u t x)‖ ≤
      (D * Kfu) * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 1) := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn t x), pow_one]
    linarith [mul_le_mul (hp_bd t ht_icc x) (hfu_bd t ht_icc x) (norm_nonneg _) (by positivity)]
  have hcont_pfu : Continuous (fun x ↦ p t x • (f t x + u t x)) :=
    (hp_cd t).continuous.smul hcont_fu
  have hx_bd : ∀ x : EuclideanSpace ℝ (Fin 2), ‖(id : _ → _) x‖ ≤ 1 * (1 + ‖x‖) ^ 1 :=
    fun x ↦ by dsimp; linarith
  have hu_bd1 : ∀ x, ‖u t x‖ ≤ Ku * (1 + ‖x‖) ^ 1 := fun x ↦ by
    rw [pow_one]; exact hu_bd t ht_icc x
  have hcont_id : Continuous (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    continuous_id
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine integrable_of_bound_exp_mul_poly (1 / 2) (Kdp * Ku) hc_half (by positivity)
      (hcont_dp.smul (hcont_u t)) 2 (by norm_num) fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hp_der_bd t ht_icc x) (hu_bd t ht_icc x) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · refine Filter.eventually_of_mem hI_mem fun τ hτ ↦ integrable_of_bound_exp_mul_poly (1 / 2) D
      hc_half hD_pos ((hp_cd τ).continuous.smul continuous_id) 1 (by norm_num) fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn τ x), pow_one]
    exact (mul_le_mul (hp_bd τ (hI_icc hτ) x) (show ‖x‖ ≤ 1 + ‖x‖ by linarith)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · refine Filter.eventually_of_mem hI_mem fun τ hτ ↦ integrable_of_bound_exp_mul_poly (1 / 2)
      (Ku * D) hc_half (by positivity) ((hp_cd τ).continuous.smul (hcont_u τ)) 1 (by norm_num)
      fun x ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn τ x), pow_one]
    exact (mul_le_mul (hp_bd τ (hI_icc hτ) x) (hu_bd τ (hI_icc hτ) x) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · exact integrable_norm_mul_norm hc_half zero_le_one (by positivity) hcont_id hcont_pfu 1 1
      (by norm_num) hx_bd hpfu_bd
  · simpa only [Real.norm_eq_abs, id_eq] using integrable_norm_mul_norm hc_half zero_le_one
      hKdiv_nn hcont_id hcont_div 1 2 (by norm_num) hx_bd hdiv_bd
  · exact integrable_norm_mul_norm hc_half zero_le_one (by positivity) hcont_id hcont_gp 1 1
      (by norm_num) hx_bd hp_grad_bd
  · simpa only [Real.norm_eq_abs, id_eq] using integrable_norm_mul_norm hc_half zero_le_one
      hKlap_nn hcont_id hcont_lp 1 2 (by norm_num) hx_bd hlap_bd
  · exact integrable_norm_mul_norm hc_half hKu_nn (by positivity) (hcont_u t) hcont_pfu 1 1
      (by norm_num) hu_bd1 hpfu_bd
  · simpa only [Real.norm_eq_abs] using integrable_norm_mul_norm hc_half hKu_nn hKdiv_nn
      (hcont_u t) hcont_div 1 2 (by norm_num) hu_bd1 hdiv_bd
  · exact integrable_norm_mul_norm hc_half (abs_nonneg _) (by positivity) hcont_fdu hcont_pfu 0 1
      (by norm_num) hfd_u_bd hpfu_bd
  · exact integrable_norm_mul_norm hc_half hKu_nn (by positivity) (hcont_u t) hcont_gp 1 1
      (by norm_num) hu_bd1 hp_grad_bd
  · simpa only [mul_comm, Real.norm_eq_abs] using integrable_norm_mul_norm hc_half
      (abs_nonneg _) hD_pos hcont_fdu (hp_cd t).continuous 0 0 (by norm_num) hfd_u_bd fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hp_nn t x), pow_zero, mul_one]
        exact hp_bd t ht_icc x
  · simpa only [Real.norm_eq_abs] using integrable_norm_mul_norm hc_half hKu_nn hKlap_nn
      (hcont_u t) hcont_lp 1 2 (by norm_num) hu_bd1 hlap_bd
  · simp_rw [hlap_u, norm_zero, mul_zero]; exact integrable_zero _ _ _

lemma gaussian_constCov_reg_aux (a_drift s_ctrl : ℝ)
    (m m' s s' : ℝ → EuclideanSpace ℝ (Fin 2)) (r : ℝ → ℝ)
    (hm_deriv : ∀ t, HasDerivAt m (m' t) t) (hs_deriv : ∀ t, HasDerivAt s (s' t) t)
    (hm'_cont : Continuous m') (hs'_cont : Continuous s')
    (hs_cd : ContDiff ℝ 2 s) (hr_cd : ContDiff ℝ 2 r) :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := s_ctrl • 1
    let p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ TauCeti.Probability.multivariateGaussianPDFReal (m t) Sig x
    let J : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ lqgCostToGo S (s t) (r t) x
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t z ↦ -∇ (J t) z
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z ↦ (a_drift • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ I_t ∈ 𝓝 t, ∃ bound_m bound : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x)) ∧ ContDiff ℝ 3 (J t) ∧
      ContDiff ℝ 2 (p t) ∧ (∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ p τ x • x) volume) ∧
      Integrable (fun x ↦ p t x • x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun τ ↦ p τ x) t • x) volume ∧ Integrable bound_m ∧
      (∀ᵐ x ∂volume, ∀ τ ∈ I_t, ‖deriv (fun τ' ↦ p τ' x) τ • x‖ ≤ bound_m x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun τ ↦ p τ x) t • u t x +
        p t x • deriv (fun τ ↦ u τ x) t) volume ∧ Integrable bound ∧ (∀ᵐ x ∂volume, ∀ τ ∈ I_t,
        ‖deriv (fun τ' ↦ p τ' x) τ • u τ x + p τ x • deriv (fun τ' ↦ u τ' x) τ‖ ≤ bound x) ∧
      (∀ᵐ x ∂volume, ∀ τ ∈ I_t, DifferentiableAt ℝ (fun τ' ↦ p τ' x) τ) ∧
      (∀ᵐ x ∂volume, ∀ τ ∈ I_t, DifferentiableAt ℝ (fun τ' ↦ u τ' x) τ) ∧
      Integrable (fun x ↦ deriv (fun τ ↦ p τ x) t • u t x) ∧
      (∀ᶠ τ in 𝓝 t, Integrable (fun x ↦ p τ x • x)) ∧
      (∀ᶠ τ in 𝓝 t, Integrable (fun x ↦ p τ x • u τ x)) ∧
      Integrable (fun x ↦ ‖x‖ * ‖p t x • (f t x + u t x)‖) ∧
      Integrable (fun x ↦ ‖x‖ * |pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x|) ∧
      Integrable (fun x ↦ ‖x‖ * ‖∇ (p t) x‖) ∧ Integrable (fun x ↦ ‖x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖p t x • (f t x + u t x)‖) ∧
      Integrable (fun x ↦ ‖u t x‖ * |pointwiseDiv (fun z ↦ p t z • (f t z + u t z)) x|) ∧
      Integrable (fun x ↦ ‖fderiv ℝ (u t) x‖ * ‖p t x • (f t x + u t x)‖) ∧
      Integrable (fun x ↦ ‖u t x‖ * ‖∇ (p t) x‖) ∧
      Integrable (fun x ↦ |p t x| * ‖fderiv ℝ (u t) x‖) ∧
      Integrable (fun x ↦ ‖u t x‖ * |Δ (p t) x|) ∧
      Integrable (fun x ↦ |p t x| * ‖Δ (u t) x‖) ∧
      (∀ y, 0 ≤ p t y) ∧ Integrable (p t) ∧ ∫ y, p t y = 1 ∧
      MemLp id 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (p t y))) := by
  intro Sig S p J u f t ht
  have hm_cont : Continuous m := continuous_iff_continuousAt.mpr fun τ ↦ (hm_deriv τ).continuousAt
  obtain ⟨Cm0, hCm0⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont.continuousOn
  obtain ⟨Cm'0, hCm'0⟩ := isCompact_Icc.exists_bound_of_continuousOn hm'_cont.continuousOn
  obtain ⟨Cs0, hCs0⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cd.continuous.continuousOn
  obtain ⟨Cs'0, hCs'0⟩ := isCompact_Icc.exists_bound_of_continuousOn hs'_cont.continuousOn
  have hSig_pos : Sig.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)
  have hS_symm : S.IsSymm := by change Sᵀ = S; simp [S, Matrix.transpose_smul]
  have hSig_inv : Sig⁻¹ = (4 : ℝ) • 1 :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Sig])
  let c₀ : ℝ := (2 * Real.pi) ^ (-(2 : ℝ) / 2) * Sig.det ^ (-(1 : ℝ) / 2)
  have hc₀_pos : 0 < c₀ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hSig_pos.det_pos _)
  have hp_eq : ∀ τ x, p τ x = c₀ * Real.exp (-2 * ‖x - m τ‖ ^ 2) := fun τ x ↦ by
    simp only [p, TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hSig_inv,
      show ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (x - m τ) =
        (4 : ℝ) • (x - m τ) by ext i; simp [Matrix.toEuclideanLin],
      inner_smul_right, real_inner_self_eq_norm_sq, c₀, Nat.cast_ofNat]
    congr 2; ring
  have hp_nn : ∀ τ x, 0 ≤ p τ x := fun τ x ↦
    TauCeti.Probability.multivariateGaussianPDFReal_nonneg (m τ) Sig x
  have hu_eq : ∀ τ z, u τ z = (-s_ctrl) • z - s τ := fun τ z ↦ by
    simp only [u, J, gradient_lqgCostToGo hS_symm, S]
    rw [show (s_ctrl • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z = s_ctrl • z by
      ext i; simp [Matrix.toEuclideanLin], neg_add, ← neg_smul]; abel
  have hf_eq : ∀ τ z, f τ z = a_drift • z := fun _ z ↦ by ext i; simp [f, Matrix.toEuclideanLin]
  have hu_t_deriv : ∀ τ x, HasDerivAt (fun τ' ↦ u τ' x) (-s' τ) τ := fun τ x ↦ by
    rw [show (fun τ' ↦ u τ' x) = fun τ' ↦ (-s_ctrl) • x - s τ' from funext (hu_eq · x)]
    exact ((hasDerivAt_const τ ((-s_ctrl) • x)).sub (hs_deriv τ)).congr_deriv (by simp)
  have hfd_u : ∀ τ x, fderiv ℝ (u τ) x = (-s_ctrl) • ContinuousLinearMap.id ℝ _ := fun τ x ↦ by
    rw [show u τ = fun z ↦ (-s_ctrl) • z - s τ from funext (hu_eq τ)]
    exact (((hasFDerivAt_id x).const_smul (-s_ctrl)).sub_const _).fderiv
  have hlap_u : ∀ τ x, Δ (u τ) x = 0 := fun τ x ↦ by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (u τ) = fun _ ↦
      (-s_ctrl) • ContinuousLinearMap.id ℝ _ from funext (hfd_u τ), fderiv_const_apply, map_zero]
  have hdiv_fu : ∀ τ x, pointwiseDiv (fun z ↦ f τ z + u τ z) x = 2 * (a_drift - s_ctrl) :=
    fun τ x ↦ by
      rw [show (fun z ↦ f τ z + u τ z) = fun z ↦
          ((a_drift - s_ctrl) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z + (-s τ) from
        funext fun z ↦ by rw [hf_eq τ z, hu_eq τ z]; ext i; simp [Matrix.toEuclideanLin]; ring,
        pointwiseDiv_affine_toEuclideanLin]
      simp [Matrix.trace]; ring
  have hp_t_deriv : ∀ τ x,
      HasDerivAt (fun τ' ↦ p τ' x) (4 * ⟪x - m τ, m' τ⟫ * p τ x) τ := fun τ x ↦ by
    have hsub := ((hasDerivAt_const τ x).sub (hm_deriv τ)).congr_deriv (by simp : 0 - m' τ = -m' τ)
    have hnorm : HasDerivAt (fun τ' ↦ ‖x - m τ'‖ ^ 2) (-2 * ⟪x - m τ, m' τ⟫) τ := by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact (hsub.inner ℝ hsub).congr_deriv (by
        simp only [Pi.sub_apply, inner_neg_right, inner_neg_left,
          real_inner_comm (m' τ) (x - m τ)]; ring)
    rw [show (fun τ' ↦ p τ' x) = fun τ' ↦ c₀ * Real.exp (-2 * ‖x - m τ'‖ ^ 2) from
      funext fun τ' ↦ hp_eq τ' x]
    exact ((hnorm.const_mul (-2 : ℝ)).exp.const_mul c₀).congr_deriv (by rw [hp_eq]; ring)
  have hgrad_p : ∀ τ x, ∇ (p τ) x = (-4 * p τ x) • (x - m τ) := fun τ x ↦ by
    have heq : p τ = fun z ↦ c₀ * Real.exp (guidedQuadPotential (-4) (m τ) z) :=
      funext fun z ↦ by rw [hp_eq, guidedQuadPotential_apply]; congr 2; ring
    have hg := ((Real.hasDerivAt_exp (guidedQuadPotential (-4) (m τ) x)).const_mul
      c₀).comp_hasGradientAt (hasGradientAt_guidedQuadPotential (-4) (m τ) x)
    change HasGradientAt (fun z ↦ c₀ * Real.exp (guidedQuadPotential (-4) (m τ) z)) _ _ at hg
    rw [← heq] at hg; rw [hg.gradient, smul_smul]; congr 1
    rw [hp_eq, guidedQuadPotential_apply,
      show (-4 : ℝ) / 2 * ‖x - m τ‖ ^ 2 = -2 * ‖x - m τ‖ ^ 2 by ring]; ring
  have hp_cd : ∀ τ, ContDiff ℝ 2 (p τ) := fun τ ↦ by
    rw [show p τ = fun x ↦ c₀ * Real.exp (-2 * ⟪x - m τ, x - m τ⟫) from funext fun x ↦ by
      rw [hp_eq, real_inner_self_eq_norm_sq]]
    exact contDiff_const.mul ((contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
      (contDiff_id.sub contDiff_const))).exp)
  have hlap_p : ∀ τ x, Δ (p τ) x = 16 * p τ x * ‖x - m τ‖ ^ 2 - 8 * p τ x := fun τ x ↦ by
    rw [← pointwiseDiv_gradient, show ∇ (p τ) = fun z ↦ (-4 * p τ z) • (z - m τ) from
      funext (hgrad_p τ), pointwiseDiv_smul (φ := fun z ↦ -4 * p τ z) (u := fun z ↦ z - m τ)
        (((hp_cd τ).of_le (by simp)).differentiable one_ne_zero x |>.const_mul (-4))
        (differentiableAt_fun_id.sub_const _)]
    have hg4 : ∇ (fun z ↦ -4 * p τ z) x = (-4 : ℝ) • ∇ (p τ) x := by
      change ∇ ((-4 : ℝ) • p τ) x = _; rw [TauCeti.gradient_const_smul (𝕜 := ℝ)]; simp
    have hd : pointwiseDiv (fun z ↦ z - m τ) x = 2 := by
      rw [show (fun z ↦ z - m τ) = fun z ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin z +
        (-m τ) from funext fun z ↦ by ext i; simp [Matrix.toEuclideanLin, sub_eq_add_neg],
        pointwiseDiv_affine_toEuclideanLin]
      simp [Matrix.trace]
    rw [hg4, hgrad_p, hd, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  let Cm : ℝ := max Cm0 0; let Cm' : ℝ := max Cm'0 0
  let Cs : ℝ := max Cs0 0; let Cs' : ℝ := max Cs'0 0
  have hCm : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ‖m τ‖ ≤ Cm := fun τ hτ ↦ (hCm0 τ hτ).trans (le_max_left _ _)
  have hCm' : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ‖m' τ‖ ≤ Cm' :=
    fun τ hτ ↦ (hCm'0 τ hτ).trans (le_max_left _ _)
  have hCs : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ‖s τ‖ ≤ Cs := fun τ hτ ↦ (hCs0 τ hτ).trans (le_max_left _ _)
  have hCs' : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ‖s' τ‖ ≤ Cs' :=
    fun τ hτ ↦ (hCs'0 τ hτ).trans (le_max_left _ _)
  let D : ℝ := c₀ * Real.exp (2 * Cm ^ 2)
  have hD_pos : 0 ≤ D := mul_nonneg hc₀_pos.le (Real.exp_pos _).le
  have hp_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x, p τ x ≤ D * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    fun τ hτ x ↦ by
      have htri : ‖x‖ ≤ ‖x - m τ‖ + ‖m τ‖ := by simpa using norm_add_le (x - m τ) (m τ)
      have hsq : ‖x‖ ^ 2 ≤ 2 * ‖x - m τ‖ ^ 2 + 2 * ‖m τ‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x - m τ‖ - ‖m τ‖), norm_nonneg x]
      have hm_sq : ‖m τ‖ ^ 2 ≤ Cm ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hCm τ hτ) 2
      rw [hp_eq τ x, show D * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) =
        c₀ * (Real.exp (2 * Cm ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) by ring, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by linarith [sq_nonneg ‖x - m τ‖, sq_nonneg Cm])) hc₀_pos.le
  let Kxm : ℝ := 1 + Cm; let Ku : ℝ := |s_ctrl| + Cs
  let Kfu : ℝ := |a_drift| + Ku; let Kdp : ℝ := 4 * Kxm * Cm' * D
  have hxm_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x, ‖x - m τ‖ ≤ Kxm * (1 + ‖x‖) := fun τ hτ x ↦ by
    have h1 := norm_sub_le x (m τ); have h2 := hCm τ hτ
    dsimp only [Kxm]; nlinarith [norm_nonneg x, le_max_right Cm0 (0 : ℝ)]
  have hu_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x, ‖u τ x‖ ≤ Ku * (1 + ‖x‖) := fun τ hτ x ↦ by
    have h2 := hCs τ hτ
    have hns : ‖u τ x‖ ≤ |s_ctrl| * ‖x‖ + ‖s τ‖ := by
      rw [hu_eq, ← show ‖(-s_ctrl) • x‖ = |s_ctrl| * ‖x‖ by simp [norm_smul]]; exact norm_sub_le _ _
    dsimp only [Ku]; nlinarith [abs_nonneg s_ctrl, norm_nonneg x, le_max_right Cs0 (0 : ℝ)]
  have hfu_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x, ‖f τ x + u τ x‖ ≤ Kfu * (1 + ‖x‖) :=
    fun τ hτ x ↦ by
      have hn : ‖f τ x‖ = |a_drift| * ‖x‖ := by rw [hf_eq τ x, norm_smul, Real.norm_eq_abs]
      have hadd := norm_add_le (f τ x) (u τ x); have hu := hu_bd τ hτ x
      dsimp only [Kfu]; nlinarith [abs_nonneg a_drift, norm_nonneg x]
  have hp_der_bd : ∀ τ ∈ Set.Icc (-1 : ℝ) 2, ∀ x,
      |deriv (fun τ' ↦ p τ' x) τ| ≤ Kdp * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖)) :=
    fun τ hτ x ↦ by
      rw [(hp_t_deriv τ x).deriv, abs_mul, abs_mul, abs_of_nonneg (hp_nn τ x),
        show |(4 : ℝ)| = 4 by norm_num]
      have hi : |⟪x - m τ, m' τ⟫| ≤ Kxm * Cm' * (1 + ‖x‖) := (abs_real_inner_le_norm _ _).trans
        (by linarith [mul_le_mul (hxm_bd τ hτ x) (hCm' τ hτ) (norm_nonneg _) (by positivity)])
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num)) (hp_bd τ hτ x) (hp_nn τ x)
        (by positivity)).trans_eq (by dsimp only [Kdp]; ring)
  let I_t : Set ℝ := Set.Ioo (t - 1) (t + 1)
  have hI_mem : I_t ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have ht_icc : t ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI_icc : ∀ {τ}, τ ∈ I_t → τ ∈ Set.Icc (-1 : ℝ) 2 := fun hτ ↦
    ⟨by linarith [ht.1, hτ.1], by linarith [ht.2, hτ.2]⟩
  have h1x : ∀ x : EuclideanSpace ℝ (Fin 2), 1 ≤ 1 + ‖x‖ :=
    fun x ↦ le_add_of_nonneg_right (norm_nonneg x)
  have h8 : ∀ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x‖) ^ 2 ≤ 8 * (1 + ‖x‖ ^ 3) := fun x ↦
    (pow_le_pow_right₀ (h1x x) (by norm_num : 2 ≤ 3)).trans (one_add_norm_cube_le x)
  let B : ℝ := 8 * (Kdp * Ku + Cs' * D + Kdp)
  let bnd : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ B * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖ ^ 3))
  have hbnd_int : Integrable bnd :=
    (integrable_exp_neg_mul_norm_sq_mul_poly (by norm_num : (0 : ℝ) < 1 / 2)).const_mul B
  let SCLM := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hJ_cd2 : ∀ x, ContDiffAt ℝ 2 (Function.uncurry J) (t, x) := fun x ↦ by
    rw [show Function.uncurry J = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ⟪q.2, SCLM q.2⟫ + ⟪s q.1, q.2⟫ + r q.1 from funext fun q ↦ by
      simp [Function.uncurry, J, lqgCostToGo_apply, SCLM, Matrix.toEuclideanCLM_apply]]
    exact (((contDiff_const.mul (contDiff_snd.inner ℝ (SCLM.contDiff.comp contDiff_snd))).add
      ((hs_cd.comp contDiff_fst).inner ℝ contDiff_snd)).add (hr_cd.comp contDiff_fst)).contDiffAt
  have hJ_x3 : ContDiff ℝ 3 (J t) := by
    rw [show J t = fun x ↦ (1 / 2 : ℝ) * ⟪x, SCLM x⟫ + ⟪s t, x⟫ + r t from funext fun x ↦ by
      simp [J, lqgCostToGo_apply, SCLM, Matrix.toEuclideanCLM_apply]]
    exact ((contDiff_const.mul (contDiff_id.inner ℝ SCLM.contDiff)).add
      (contDiff_const.inner ℝ contDiff_id)).add contDiff_const
  have hcont_u : ∀ τ, Continuous (u τ) := fun τ ↦ by
    rw [show u τ = fun z ↦ (-s_ctrl) • z - s τ from funext (hu_eq τ)]
    exact (continuous_id.const_smul (-s_ctrl)).sub continuous_const
  have hcont_dp : Continuous (fun x ↦ deriv (fun τ' ↦ p τ' x) t) := by
    rw [show (fun x ↦ deriv (fun τ' ↦ p τ' x) t) = fun x ↦ 4 * ⟪x - m t, m' t⟫ * p t x from
      funext fun x ↦ (hp_t_deriv t x).deriv]
    exact (continuous_const.mul ((continuous_id.sub continuous_const).inner
      continuous_const)).mul (hp_cd t).continuous
  have hpx_int : Integrable (fun x ↦ p t x • x) :=
    integrable_of_bound_exp_mul_poly (1 / 2) D (by norm_num) hD_pos
      ((hp_cd t).continuous.smul continuous_id) 1 (by norm_num) fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn t x), pow_one]
        exact (mul_le_mul (hp_bd t ht_icc x) (show ‖x‖ ≤ (1 + ‖x‖) ^ 1 by rw [pow_one]; linarith)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hint := gaussian_constCov_integrability_aux a_drift s_ctrl m s p u f hp_nn hp_cd hcont_u
    hcont_dp hu_eq hf_eq hfd_u hlap_u hdiv_fu hgrad_p hlap_p hD_pos (by positivity) (by positivity)
    (by positivity) (by positivity) hI_mem ht_icc hI_icc hp_bd hxm_bd hu_bd hfu_bd hp_der_bd
  refine ⟨I_t, hI_mem, bnd, bnd, hJ_cd2, hJ_x3, hp_cd t,
    .of_forall fun τ ↦ ((hp_cd τ).continuous.smul continuous_id).aestronglyMeasurable,
    hpx_int, (hcont_dp.smul continuous_id).aestronglyMeasurable, hbnd_int,
    .of_forall fun x τ hτ ↦ ?_,
    ((hcont_dp.smul (hcont_u t)).add ((hp_cd t).continuous.smul
      (continuous_const (y := -s' t)))).aestronglyMeasurable.congr
        (.of_forall fun x ↦ by simp [(hu_t_deriv t x).deriv]), hbnd_int,
    .of_forall fun x τ hτ ↦ ?_, .of_forall fun x τ _ ↦ (hp_t_deriv τ x).differentiableAt,
    .of_forall fun x τ _ ↦ (hu_t_deriv τ x).differentiableAt, hint.1, hint.2.1, hint.2.2.1,
    hint.2.2.2.1, hint.2.2.2.2.1, hint.2.2.2.2.2.1, hint.2.2.2.2.2.2.1, hint.2.2.2.2.2.2.2.1,
    hint.2.2.2.2.2.2.2.2.1, hint.2.2.2.2.2.2.2.2.2.1, hint.2.2.2.2.2.2.2.2.2.2.1,
    hint.2.2.2.2.2.2.2.2.2.2.2.1, hint.2.2.2.2.2.2.2.2.2.2.2.2.1, hint.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hp_nn t, (multivariateGaussianPDFReal_props (m t) hSig_pos).2.1,
    (multivariateGaussianPDFReal_props (m t) hSig_pos).2.2.1,
    by rw [(multivariateGaussianPDFReal_props (m t) hSig_pos).1]
       exact ProbabilityTheory.IsGaussian.memLp_two_id⟩
  · rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul (hp_der_bd τ (hI_icc hτ) x) (show ‖x‖ ≤ 1 + ‖x‖ by linarith)
      (norm_nonneg _) (by positivity)
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h8 x)
      (Real.exp_pos (-(1 / 2 : ℝ) * ‖x‖ ^ 2)).le) (show 0 ≤ Kdp by positivity)
    have hexp : 0 ≤ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖ ^ 3) := by positivity
    have hk : 0 ≤ Kdp * Ku + Cs' * D := by positivity
    dsimp only [bnd, B]; nlinarith
  · have hτ' := hI_icc hτ; rw [(hu_t_deriv τ x).deriv]
    refine (norm_add_le _ _).trans ?_
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nn τ x), norm_neg]
    have h1 := mul_le_mul (hp_der_bd τ hτ' x) (hu_bd τ hτ' x) (norm_nonneg _) (by positivity)
    have h2 : p τ x * ‖s' τ‖ ≤ Cs' * D * (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2) := by
      have hm := mul_le_mul (hp_bd τ hτ' x) (hCs' τ hτ') (norm_nonneg _) (by positivity)
      have h12 := le_mul_of_one_le_right (Real.exp_pos (-(1 / 2 : ℝ) * ‖x‖ ^ 2)).le
        (one_le_pow₀ (n := 2) (h1x x))
      exact (hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hD_pos)
        (by positivity))).trans_eq (by ring)
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h8 x)
      (Real.exp_pos (-(1 / 2 : ℝ) * ‖x‖ ^ 2)).le) (show 0 ≤ Kdp * Ku + Cs' * D by positivity)
    have hexp : 0 ≤ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * (1 + ‖x‖ ^ 3) := by positivity
    dsimp only [bnd, B]; nlinarith [show 0 ≤ Kdp by positivity]

/-- Control gain matrix $S = 2I$ for the $\beta = 4$ joint LQG witness. -/
noncomputable abbrev lqgBeta4S : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
/-- Constant covariance $\Sigma = \frac{1}{4} I$ for the $\beta = 4$ joint LQG witness. -/
noncomputable abbrev lqgBeta4Sig : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
/-- Target mean $\bar m^{(\mathrm{tar})} = (2, -1)$ for the $\beta = 4$ joint LQG witness. -/
noncomputable abbrev lqgBeta4mTar : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
/-- Linear mean trajectory $m_t = t\,\bar m^{(\mathrm{tar})}$. -/
noncomputable abbrev lqgBeta4m : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • lqgBeta4mTar
/-- Linear costate $s_t = (-2t - 1)\bar m^{(\mathrm{tar})}$. -/
noncomputable abbrev lqgBeta4s : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t ↦ (-2 * t - 1) • lqgBeta4mTar
/-- Scalar remainder $r_t = 5t^2 - \frac{1}{2}t$ for the $\beta = 4$ joint LQG witness. -/
noncomputable abbrev lqgBeta4r : ℝ → ℝ := fun t ↦ 5 * t ^ 2 - (1 / 2 : ℝ) * t
/-- Time-dependent Gaussian marginal density $p_t = \mathcal{N}(m_t, \Sigma)$. -/
noncomputable abbrev lqgBeta4p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun t x ↦ TauCeti.Probability.multivariateGaussianPDFReal (lqgBeta4m t) lqgBeta4Sig x
/-- Quadratic LQG cost-to-go $J_t(x)$ for the $\beta = 4$ joint LQG witness. -/
noncomputable abbrev lqgBeta4J : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun t x ↦ lqgCostToGo lqgBeta4S (lqgBeta4s t) (lqgBeta4r t) x
/-- Optimal feedback control $u_t(x) = -\nabla J_t(x)$ for the $\beta = 4$ joint LQG witness. -/
noncomputable abbrev lqgBeta4u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun t x ↦ -∇ (lqgBeta4J t) x

private lemma lqg_beta4_kfp_hjb :
    lqgBeta4mTar ≠ 0 ∧ lqgBeta4Sig.PosDef ∧
      (∀ t x, IsKFPSolutionAt 0 (fun r' z ↦ -∇ (lqgBeta4J r') z) lqgBeta4p t x) ∧
      (∀ t x, IsMFHJBSolutionAt
        (fun r' z ↦ effectivePotentialDensity (isotropicQuadPotential 4) (lqgBeta4p r') z)
        0 lqgBeta4J t x) ∧
      (∀ t x, IsMFHJBSolutionAt (fun r' z ↦ guidedQuadPotential 4 (lqgBeta4m r') z + 1)
        0 lqgBeta4J t x) ∧
      (∀ t, ∫ x, lqgBeta4p t x • x = lqgBeta4m t) := by
  have hSig_pos : lqgBeta4Sig.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)
  have hS_symm : lqgBeta4S.IsSymm := by change lqgBeta4Sᵀ = lqgBeta4S; simp
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  have hQ_symm : Q.IsSymm := by change Qᵀ = Q; simp [Q]
  have hm_deriv : ∀ t, HasDerivAt lqgBeta4m lqgBeta4mTar t := fun t ↦ by
    simpa using (hasDerivAt_id t).smul_const lqgBeta4mTar
  have hs_deriv : ∀ t, HasDerivAt lqgBeta4s ((-2 : ℝ) • lqgBeta4mTar) t := fun t ↦
    ((((hasDerivAt_id t).const_mul (-2 : ℝ)).sub_const 1).smul_const lqgBeta4mTar).congr_deriv
      (by simp)
  have hkfp : ∀ t x, IsKFPSolutionAt 0 (fun r' z ↦ -∇ (lqgBeta4J r') z) lqgBeta4p t x :=
    fun t x ↦ by
      have hk := gaussian_isKFPSolutionAt (A := fun _ ↦ 0) (S := fun _ ↦ lqgBeta4S)
        (Sig := fun _ ↦ lqgBeta4Sig) (B := fun _ ↦ 0) (s := lqgBeta4s) (m := lqgBeta4m)
        (t := t) hSig_pos (hm_deriv t) (fun i j ↦ hasDerivAt_const t (lqgBeta4Sig i j))
        (by ext i; simp [Matrix.toEuclideanLin]; ring) (by ext i j; simp; ring) x
      simpa [show (fun r' z ↦ -∇ (lqgBeta4J r') z) =
          fun r' z ↦ -(lqgBeta4S.toEuclideanLin z + lqgBeta4s r') from
        funext fun r' ↦ funext fun z ↦ by rw [gradient_lqgCostToGo hS_symm],
        isKFPSolutionAt_iff] using hk
  have hmTar_norm_sq : ‖lqgBeta4mTar‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq]; norm_num [Fin.sum_univ_two]
  have hguid : ∀ r' z, guidedQuadPotential 4 (lqgBeta4m r') z + 1 =
      (1 / 2 : ℝ) * ⟪z - lqgBeta4m r', Q.toEuclideanLin (z - lqgBeta4m r')⟫ +
        (1 / 2 : ℝ) * (Q * lqgBeta4Sig).trace :=
    fun r' z ↦ by
      rw [guidedQuadPotential_apply,
        show (1 / 2 : ℝ) * ⟪z - lqgBeta4m r', Q.toEuclideanLin (z - lqgBeta4m r')⟫ =
          (4 / 2 : ℝ) * ‖z - lqgBeta4m r'‖ ^ 2 by
          simp [Q, Matrix.toEuclideanLin, inner_smul_right]; ring,
        show (1 / 2 : ℝ) * (Q * lqgBeta4Sig).trace = 1 by
          rw [show Q * lqgBeta4Sig = 1 from by ext i j; fin_cases i <;> fin_cases j <;> simp [Q],
            Matrix.trace_one, Fintype.card_fin]; norm_num]
  have hhjb_guid : ∀ t x, IsMFHJBSolutionAt
      (fun r' z ↦ guidedQuadPotential 4 (lqgBeta4m r') z + 1) 0 lqgBeta4J t x := fun t x ↦ by
    have hr_deriv : HasDerivAt lqgBeta4r (10 * t - 1 / 2) t :=
      (((hasDerivAt_pow 2 t).const_mul (5 : ℝ)).sub
        ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
    have hns : ∀ a : ℝ, ‖a • lqgBeta4mTar‖ ^ 2 = 5 * a ^ 2 := fun a ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hmTar_norm_sq]; ring
    have hh := (lqg_mfhjb_iff (Q := fun _ ↦ Q) (A := fun _ ↦ 0) (S := fun _ ↦ lqgBeta4S)
      (B := fun _ ↦ 0) (s := lqgBeta4s) (m := lqgBeta4m) (Sig := fun _ ↦ lqgBeta4Sig)
      (r := lqgBeta4r) (t := t) (fun i j ↦ hasDerivAt_const t (lqgBeta4S i j))
      (hs_deriv t) hr_deriv hS_symm Matrix.isSymm_zero hQ_symm).mpr
      ⟨by change -(0 : Matrix (Fin 2) (Fin 2) ℝ) = _; rw [neg_zero]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Q] <;> norm_num,
       by ext i; simp [Q, Matrix.toEuclideanLin]; ring, by
        have hQS : (Q * lqgBeta4Sig).trace = 2 := by
          rw [show Q * lqgBeta4Sig = 1 from by ext i j; fin_cases i <;> fin_cases j <;> simp [Q],
            Matrix.trace_one, Fintype.card_fin]; norm_num
        have hS_tr : lqgBeta4S.trace = 4 := by
          rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num
        have hmQ : ⟪lqgBeta4m t, Q.toEuclideanLin (lqgBeta4m t)⟫ = 4 * ‖lqgBeta4m t‖ ^ 2 := by
          rw [show Q.toEuclideanLin (lqgBeta4m t) = (4 : ℝ) • lqgBeta4m t by
            ext i; simp [Q, Matrix.toEuclideanLin]; ring]
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
        rw [hmQ, hns t, hns (-2 * t - 1), hQS, hS_tr, inner_zero_left]; ring⟩ x
    rw [show (fun r' z ↦ guidedQuadPotential 4 (lqgBeta4m r') z + 1) = fun r' z ↦
        (1 / 2 : ℝ) * ⟪z - lqgBeta4m r', Q.toEuclideanLin (z - lqgBeta4m r')⟫ +
          (1 / 2 : ℝ) * (Q * lqgBeta4Sig).trace from funext fun r' ↦ funext (hguid r')]
    simpa only [isMFHJBSolutionAt_iff, map_zero, LinearMap.zero_apply, zero_add,
      Pi.zero_apply] using hh
  have hhjb_eff : ∀ t x, IsMFHJBSolutionAt
      (fun r' z ↦ effectivePotentialDensity (isotropicQuadPotential 4) (lqgBeta4p r') z)
      0 lqgBeta4J t x := by
    have heff : ∀ r' z,
        effectivePotentialDensity (isotropicQuadPotential 4) (lqgBeta4p r') z =
          guidedQuadPotential 4 (lqgBeta4m r') z + 1 := fun r' z ↦ by
      obtain ⟨hμ, hp_int, hp_one, hm_eq⟩ :=
        multivariateGaussianPDFReal_props (lqgBeta4m r') hSig_pos
      have hcov :
          TauCeti.covMatrix (volume.withDensity fun y ↦ ENNReal.ofReal (lqgBeta4p r' y)) =
            lqgBeta4Sig := by
        rw [hμ]; exact TauCeti.Probability.covMatrix_multivariateGaussian _ hSig_pos.posSemidef
      rw [effectivePotentialDensity_isotropicQuad 4
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (lqgBeta4m r') lqgBeta4Sig)
        hp_int hp_one (by rw [hμ]; exact ProbabilityTheory.IsGaussian.memLp_two_id) z, hm_eq, hcov,
        show lqgBeta4Sig.trace = 1 / 2 by
          rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; norm_num]
      norm_num
    intro t x
    rw [show (fun r' z ↦ effectivePotentialDensity (isotropicQuadPotential 4) (lqgBeta4p r') z) =
      fun r' z ↦ guidedQuadPotential 4 (lqgBeta4m r') z + 1 from funext fun r' ↦ funext (heff r')]
    exact hhjb_guid t x
  exact ⟨fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0,
    hSig_pos, hkfp, hhjb_eff, hhjb_guid,
    fun t ↦ (multivariateGaussianPDFReal_props (lqgBeta4m t) hSig_pos).2.2.2⟩

private lemma lqg_beta4_reg_icc :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ I_t ∈ 𝓝 t, ∃ bound_m bound : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x, IsKFPSolutionAt 0 lqgBeta4u lqgBeta4p t x) ∧
      (∀ x, ∀ᶠ q in 𝓝 (t, x), IsMFHJBSolutionAt
        (fun s z ↦ effectivePotentialDensity (isotropicQuadPotential 4) (lqgBeta4p s) z)
        0 lqgBeta4J q.1 q.2) ∧
      (∀ x, ∀ᶠ q in 𝓝 (t, x),
        IsMFHJBSolutionAt (fun s z ↦ guidedQuadPotential 4 (lqgBeta4m s) z + 1)
          0 lqgBeta4J q.1 q.2) ∧
      (∀ x, ContDiffAt ℝ 2 (Function.uncurry lqgBeta4J) (t, x)) ∧
      ContDiff ℝ 3 (lqgBeta4J t) ∧ ContDiff ℝ 2 (lqgBeta4p t) ∧
      (∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ lqgBeta4p s x • x) volume) ∧
      Integrable (fun x ↦ lqgBeta4p t x • x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ lqgBeta4p s x) t • x) volume ∧
      Integrable bound_m ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun s' ↦ lqgBeta4p s' x) s • x‖ ≤ bound_m x) ∧
      AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ lqgBeta4p s x) t • lqgBeta4u t x +
        lqgBeta4p t x • deriv (fun s ↦ lqgBeta4u s x) t) volume ∧
      Integrable bound ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, ‖deriv (fun r ↦ lqgBeta4p r x) s • lqgBeta4u s x +
        lqgBeta4p s x • deriv (fun r ↦ lqgBeta4u r x) s‖ ≤ bound x) ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ lqgBeta4p r x) s) ∧
      (∀ᵐ x ∂volume, ∀ s ∈ I_t, DifferentiableAt ℝ (fun r ↦ lqgBeta4u r x) s) ∧
      Integrable (fun x ↦ deriv (fun s ↦ lqgBeta4p s x) t • lqgBeta4u t x) ∧
      (∀ᶠ s in 𝓝 t, Integrable (fun x ↦ lqgBeta4p s x • lqgBeta4u s x)) ∧
      Integrable (fun x ↦ ‖x‖ * ‖lqgBeta4p t x • lqgBeta4u t x‖) ∧
      Integrable (fun x ↦ ‖x‖ * |pointwiseDiv (fun z ↦ lqgBeta4p t z • lqgBeta4u t z) x|) ∧
      Integrable (fun x ↦ ‖x‖ * ‖∇ (lqgBeta4p t) x‖) ∧
      Integrable (fun x ↦ ‖x‖ * |Δ (lqgBeta4p t) x|) ∧
      Integrable (fun x ↦ ‖lqgBeta4u t x‖ * ‖lqgBeta4p t x • lqgBeta4u t x‖) ∧
      Integrable (fun x ↦
        ‖lqgBeta4u t x‖ * |pointwiseDiv (fun z ↦ lqgBeta4p t z • lqgBeta4u t z) x|) ∧
      Integrable (fun x ↦ ‖fderiv ℝ (lqgBeta4u t) x‖ * ‖lqgBeta4p t x • lqgBeta4u t x‖) ∧
      Integrable (fun x ↦ ‖lqgBeta4u t x‖ * ‖∇ (lqgBeta4p t) x‖) ∧
      Integrable (fun x ↦ |lqgBeta4p t x| * ‖fderiv ℝ (lqgBeta4u t) x‖) ∧
      Integrable (fun x ↦ ‖lqgBeta4u t x‖ * |Δ (lqgBeta4p t) x|) ∧
      Integrable (fun x ↦ |lqgBeta4p t x| * ‖Δ (lqgBeta4u t) x‖) ∧
      (∀ y, 0 ≤ lqgBeta4p t y) ∧ Integrable (lqgBeta4p t) ∧ ∫ y, lqgBeta4p t y = 1 ∧
      MemLp id 2 (volume.withDensity (fun y ↦ ENNReal.ofReal (lqgBeta4p t y))) := by
  intro t ht
  obtain ⟨_, _, hkfp_all, hhjb_eff, hhjb_guid, _⟩ := lqg_beta4_kfp_hjb
  have hm_deriv : ∀ τ, HasDerivAt lqgBeta4m lqgBeta4mTar τ := fun τ ↦ by
    simpa using (hasDerivAt_id τ).smul_const lqgBeta4mTar
  have hs_deriv : ∀ τ, HasDerivAt lqgBeta4s ((-2 : ℝ) • lqgBeta4mTar) τ := fun τ ↦
    ((((hasDerivAt_id τ).const_mul (-2 : ℝ)).sub_const 1).smul_const lqgBeta4mTar).congr_deriv
      (by simp)
  have hs_cd : ContDiff ℝ 2 lqgBeta4s :=
    (((contDiff_const.mul contDiff_id).sub contDiff_const).smul contDiff_const)
  have hr_cd : ContDiff ℝ 2 lqgBeta4r :=
    (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul contDiff_id)
  have haux := gaussian_constCov_reg_aux 0 2 lqgBeta4m (fun _ ↦ lqgBeta4mTar) lqgBeta4s
    (fun _ ↦ (-2 : ℝ) • lqgBeta4mTar) lqgBeta4r hm_deriv hs_deriv continuous_const
    continuous_const hs_cd hr_cd t ht
  have hf_zero : ∀ _ : ℝ, ∀ z : EuclideanSpace ℝ (Fin 2),
      ((0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z = 0 := fun _ _ ↦ by simp
  obtain ⟨I_t, hI_t, bm, bd, h1, h2, h3, h4, hpx, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩ := haux
  simp only [zero_smul, map_zero, LinearMap.zero_apply, zero_add] at h16 h17 h20 h21 h22
  exact ⟨I_t, hI_t, bm, bd, hkfp_all t, fun _ ↦ .of_forall fun q ↦ hhjb_eff q.1 q.2,
    fun _ ↦ .of_forall fun q ↦ hhjb_guid q.1 q.2, h1, h2, h3, h4, hpx, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩

private lemma lqg_beta4_witness_bundle :
    (lqgBeta4mTar ≠ 0 ∧ lqgBeta4Sig.PosDef ∧
        (∀ t x, IsKFPSolutionAt 0 (fun r' z ↦ -∇ (lqgBeta4J r') z) lqgBeta4p t x) ∧
        (∀ t x, IsMFHJBSolutionAt
          (fun r' z ↦ effectivePotentialDensity (isotropicQuadPotential 4) (lqgBeta4p r') z)
          0 lqgBeta4J t x) ∧
        lqgBeta4m 0 = 0 ∧ lqgBeta4m 1 = lqgBeta4mTar ∧
        (∀ t, ∫ x, lqgBeta4p t x • x = lqgBeta4m t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun r' ↦ ∫ x, lqgBeta4p r' x • (-∇ (lqgBeta4J r') x)) 0 t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, lqgBeta4m t = linearInterpolant 0 lqgBeta4mTar t)) ∧
      (lqgBeta4mTar ≠ 0 ∧ lqgBeta4Sig.PosDef ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ ∫ x, lqgBeta4p s x • lqgBeta4u s x)
          ((4 : ℝ) • ((∫ x, lqgBeta4p t x • x) - lqgBeta4m t)) t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (fun s ↦ ∫ x, lqgBeta4p s x • lqgBeta4u s x) 0 t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, lqgBeta4m t = linearInterpolant 0 lqgBeta4mTar t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, lqgBeta4m t = linearInterpolant 0 lqgBeta4mTar t)) ∧
      (lqgBeta4mTar ≠ 0 ∧
        lqgBeta4m 0 = ∫ x, x ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, lqgBeta4m t = t • lqgBeta4mTar)) := by
  obtain ⟨hm_ne, hSig_pos, hkfp_all, hhjb_all, _, hm_int⟩ := lqg_beta4_kfp_hjb
  have hm_cont : ContinuousOn lqgBeta4m (Set.Icc (0 : ℝ) 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hm0 : lqgBeta4m 0 = 0 := by simp
  have hm1 : lqgBeta4m 1 = lqgBeta4mTar := by simp
  have hm0_dirac : lqgBeta4m 0 = ∫ x, x ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) := by simp
  have hthm := thm_linear_guidance_effectivePotential (β := fun _ ↦ (4 : ℝ)) (u := lqgBeta4u)
    (J := lqgBeta4J) (p := lqgBeta4p) (mIn := 0) (mTar := lqgBeta4mTar) (fun _ _ ↦ rfl)
    hm_cont (fun t _ ↦ (hm_int t).symm) hm0 hm1 fun t ht ↦ by
      obtain ⟨I_t, hI_t, bm, bd, h1, h2, _, h3, h4, h5, h6, _, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ :=
        lqg_beta4_reg_icc t (Set.Ioo_subset_Icc_self ht)
      exact ⟨I_t, hI_t, bm, bd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩
  have hdd_icc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r' ↦ ∫ x, lqgBeta4p r' x • (-∇ (lqgBeta4J r') x)) 0 t := fun t ht ↦ by
    obtain ⟨I_t, hI_t, _, bd, h1, h2, _, h3, h4, h5, _, _, _, _, _, h9, h10, h11, h12, h13, h15,
      h16, _, _, _, _, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ :=
      lqg_beta4_reg_icc t ht
    have hveff_diff : ∀ x,
        DifferentiableAt ℝ (effectivePotentialDensity (isotropicQuadPotential 4) (lqgBeta4p t))
          x := fun x ↦
      ((hasGradientAt_guidedQuadPotential 4 (∫ y, lqgBeta4p t y • y) x).hasFDerivAt.add_const
        ((4 / 2 : ℝ) * (TauCeti.covMatrix (volume.withDensity fun y ↦
          ENNReal.ofReal (lqgBeta4p t y))).trace)).differentiableAt.congr_of_eventuallyEq
        (.of_forall fun z ↦ effectivePotentialDensity_isotropicQuad 4 h28 h29 h30 h31 z)
    have hstep3 := hasDerivAt_meanVec_deriv_of_kfp_hjb_zero_drift hI_t (fun _ _ ↦ rfl) h1 h2 h3 h4
      hveff_diff h5 h9 h10 h11 h12 h13 h15 h16 h21 h22 h23 h24 h25 h26 h27
    rwa [integral_smul_gradient_effectivePotential_isotropicQuad 4 h28 h29 h30 h31] at hstep3
  have hguid := thm_linear_guidance_guided (β := fun _ ↦ (4 : ℝ)) (c := fun _ ↦ (1 : ℝ))
    (ν := lqgBeta4m) (u := lqgBeta4u) (J := lqgBeta4J) (p := lqgBeta4p) (m := lqgBeta4m)
    (mIn := 0) (mTar := lqgBeta4mTar) (fun _ _ ↦ rfl) hm_cont (fun t _ ↦ (hm_int t).symm)
    hm0 hm1 (fun t _ ↦ (hm_int t).symm) fun t ht ↦ by
      obtain ⟨I_t, hI_t, bm, bd, h1, _, h2, h3, h4, h5, h6, hpx, h7, h8, h9, h10, h11, h12, h13,
        h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, _, h29, h30, _⟩ :=
        lqg_beta4_reg_icc t (Set.Ioo_subset_Icc_self ht)
      exact ⟨I_t, hI_t, bm, bd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29, h30, hpx⟩
  have hcor := cor_delta_IC (β := fun _ ↦ (4 : ℝ)) (u := lqgBeta4u) (J := lqgBeta4J)
    (p := lqgBeta4p) (m := lqgBeta4m) (mTar := lqgBeta4mTar) (fun _ _ ↦ rfl) hm_cont
    (fun t _ ↦ (hm_int t).symm) hm0_dirac hm1 fun t ht ↦ by
      obtain ⟨I_t, hI_t, bm, bd, h1, h2, _, h3, h4, h5, h6, _, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ :=
        lqg_beta4_reg_icc t (Set.Ioo_subset_Icc_self ht)
      exact ⟨I_t, hI_t, bm, bd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩
  exact ⟨⟨hm_ne, hSig_pos, hkfp_all, hhjb_all, hm0, hm1, hm_int, hdd_icc, hthm.2⟩,
    ⟨hm_ne, hSig_pos, hguid.1, hguid.2.1, hguid.2.2.1, hguid.2.2.2⟩, ⟨hm_ne, hm0_dirac, hcor⟩⟩

/-- **Joint LQG non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with $\beta = 4$,
$S = 2 I$, $\Sigma = \frac{1}{4} I$, $\bar m^{(\mathrm{tar})} = (2, -1) \neq 0$,
$m_t = t\,\bar m^{(\mathrm{tar})}$, $s_t = (-2t - 1)\bar m^{(\mathrm{tar})}$, and
$r_t = 5 t^2 - \frac{1}{2} t$, `(p, J)` jointly solve KFP and MF-HJB with
$V_t^{(\mathrm{eff})}$, satisfy all regularity hypotheses of
`thm_linear_guidance_effectivePotential`, and yield $\ddot m_t = 0$ and linear interpolation. -/
theorem linearGuidance_joint_lqg_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
    let mTar : EuclideanSpace ℝ (Fin 2) := !₂[2, -1]
    let m : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • mTar
    let s : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-2 * t - 1) • mTar
    let r : ℝ → ℝ := fun t ↦ 5 * t ^ 2 - (1 / 2 : ℝ) * t
    let p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ TauCeti.Probability.multivariateGaussianPDFReal (m t) Sig x
    let J : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦ lqgCostToGo S (s t) (r t) x
    mTar ≠ 0 ∧ Sig.PosDef ∧ (∀ t x, IsKFPSolutionAt 0 (fun r' z ↦ -∇ (J r') z) p t x) ∧
      (∀ t x, IsMFHJBSolutionAt (fun r' z ↦ effectivePotentialDensity (isotropicQuadPotential 4)
        (p r') z) 0 J t x) ∧ m 0 = 0 ∧ m 1 = mTar ∧ (∀ t, ∫ x, p t x • x = m t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun r' ↦ ∫ x, p r' x • (-∇ (J r') x)) 0 t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, m t = linearInterpolant 0 mTar t) := by
  exact lqg_beta4_witness_bundle.1

/-- **Guided H-PID joint non-vacuity witness (`thm_linear_guidance_guided`)**:
on `EuclideanSpace ℝ (Fin 2)` with $\beta = 4$, $S = 2 I$, $\Sigma = \frac{1}{4} I$,
$\bar m^{(\mathrm{tar})} = (2, -1) \neq 0$, $\nu_t = m_t = t\,\bar m^{(\mathrm{tar})}$, and
$c_t = 1$, `(p, J)` discharges every hypothesis of `thm_linear_guidance_guided` and yields
$\ddot m_t = 0$ and $\nu_t = m_t = t\,\bar m^{(\mathrm{tar})}$. -/
theorem thm_linear_guidance_guided_joint_witness :
    lqgBeta4mTar ≠ 0 ∧ lqgBeta4Sig.PosDef ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ ∫ x, lqgBeta4p s x • lqgBeta4u s x)
          ((4 : ℝ) • ((∫ x, lqgBeta4p t x • x) - lqgBeta4m t)) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ ∫ x, lqgBeta4p s x • lqgBeta4u s x) 0 t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, lqgBeta4m t = linearInterpolant 0 lqgBeta4mTar t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, lqgBeta4m t = linearInterpolant 0 lqgBeta4mTar t) := by
  exact lqg_beta4_witness_bundle.2.1

/-- **Singular initial-condition witness (`cor:delta-IC`)**:
on `EuclideanSpace ℝ (Fin 2)` with $p_0 = \delta_0$, $\beta = 4$, $S = 2 I$,
$\Sigma = \frac{1}{4} I$, $\bar m^{(\mathrm{tar})} = (2, -1) \neq 0$,
$m_t = t\,\bar m^{(\mathrm{tar})}$, discharging every hypothesis of `cor_delta_IC` yields
$m_t = t\,\bar m^{(\mathrm{tar})}$ for all $t \in [0, 1]$. -/
theorem cor_delta_IC_joint_witness :
    lqgBeta4mTar ≠ 0 ∧
      lqgBeta4m 0 = ∫ x, x ∂(Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, lqgBeta4m t = t • lqgBeta4mTar) := by
  exact lqg_beta4_witness_bundle.2.2

end JointWitnesses

end Papers.arxiv_2605_00007
