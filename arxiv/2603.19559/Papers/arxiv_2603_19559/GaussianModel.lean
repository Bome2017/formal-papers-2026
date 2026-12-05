module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19559.CompandingQuantizer
public import Papers.arxiv_2603_19559.GaussianPhaseTransition
public import Papers.arxiv_2603_19559.HighRateDecoupling
public import Papers.arxiv_2603_19559.ScalarHighRate
public import Papers.arxiv_2603_19559.VarianceDecomposition
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Density

/-!
# Canonical Gaussian Bridges, Tail Regularity, and High-Rate Instantiation

Connects the correlated bivariate Gaussian model of `arXiv:2603.19559v1` to Mathlib and TauCeti
Gaussian carriers (`ProbabilityTheory.gaussianPDFReal`,
`TauCeti.Probability.multivariateGaussianPDFReal`), verifies `IsPointDensity`,
`HasRegularCompandingTail`, `IsHighRateRegularJointDensity`, and `IsCompandingRegularPair` for
the Gaussian model and its closed-form optimal point densities, constructs an explicit
`IsPairIIDModel` witness on a product probability space, and instantiates the high-rate matrix
multiplication MSE asymptotics (`matMulMSE_optimalCompanding_tendsto_bivarGauss` and
`cor_gaussian_equalRate_matMulMSE_tendsto`) under standard Lean axioms.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter ProbabilityTheory Topology
open scoped Matrix RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2603_19559

private lemma one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have : ρ ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ); linarith

private lemma quad_factor_pos' {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ) :
    0 < (1 - ρ ^ 2) + ρ ^ 2 * u ^ 2 := by have := one_sub_sq_pos hρ; positivity

/-! ### Part 1: Canonical Gaussian Carrier Bridges -/

/-- Exact agreement between `gaussDensity μ σ` and Mathlib's `ProbabilityTheory.gaussianPDFReal`.
-/
theorem gaussDensity_eq_gaussianPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussDensity μ σ x = ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  rw [gaussDensity_def, ProbabilityTheory.gaussianPDFReal_def μ ⟨σ ^ 2, sq_nonneg σ⟩]
  change 1 / (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) =
    (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le, one_div]

/-- `2 × 2` covariance matrix of a zero-mean correlated bivariate Gaussian pair `(X, Y)`. -/
@[expose] def bivarGaussCovMatrix (σ_X σ_Y ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ_X ^ 2, ρ * σ_X * σ_Y; ρ * σ_X * σ_Y, σ_Y ^ 2]

/-- Defining formula for `bivarGaussCovMatrix`. -/
theorem bivarGaussCovMatrix_def (σ_X σ_Y ρ : ℝ) :
    bivarGaussCovMatrix σ_X σ_Y ρ =
      !![σ_X ^ 2, ρ * σ_X * σ_Y; ρ * σ_X * σ_Y, σ_Y ^ 2] := rfl

/-- Positive definiteness of `bivarGaussCovMatrix σ_X σ_Y ρ` for `0 < σ_X`, `0 < σ_Y`, `|ρ| < 1`.
-/
theorem bivarGaussCovMatrix_posDef {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    (bivarGaussCovMatrix σ_X σ_Y ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bivarGaussCovMatrix_def]) fun x hx ↦ ?_
  let u : ℝ := σ_X * x 0; let v : ℝ := σ_Y * x 1
  have huv : 0 < u ^ 2 + v ^ 2 := lt_of_le_of_ne (by positivity) fun h ↦ hx (funext fun i ↦ by
    fin_cases i
    · exact (mul_eq_zero.mp (by nlinarith [sq_nonneg u, sq_nonneg v] : u = 0)).resolve_left
        hσX.ne'
    · exact (mul_eq_zero.mp (by nlinarith [sq_nonneg u, sq_nonneg v] : v = 0)).resolve_left
        hσY.ne')
  have hquad : star x ⬝ᵥ (bivarGaussCovMatrix σ_X σ_Y ρ *ᵥ x) =
      ((1 - ρ ^ 2) * (u ^ 2 + v ^ 2) + (ρ * u + v) ^ 2 + (u + ρ * v) ^ 2) / 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, bivarGaussCovMatrix_def,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    dsimp [u, v]; ring
  rw [hquad]; have := mul_pos (one_sub_sq_pos hρ) huv
  nlinarith [sq_nonneg (ρ * u + v), sq_nonneg (u + ρ * v)]

/-- Bridge identifying `bivarGaussDensity σ_X σ_Y ρ x y` with TauCeti's canonical
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem bivarGaussDensity_eq_multivariateGaussianPDFReal {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x y : ℝ) :
    bivarGaussDensity σ_X σ_Y ρ x y =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (bivarGaussCovMatrix σ_X σ_Y ρ)
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]) := by
  have h1ρ := one_sub_sq_pos hρ; let S := bivarGaussCovMatrix σ_X σ_Y ρ
  have hdet : S.det = σ_X ^ 2 * σ_Y ^ 2 * (1 - ρ ^ 2) := by
    dsimp [S]; rw [bivarGaussCovMatrix_def, Matrix.det_fin_two_of]; ring
  have hrpow : S.det ^ (-(1 : ℝ) / 2) = (σ_X * σ_Y * Real.sqrt (1 - ρ ^ 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by rw [hdet]; positivity),
      ← Real.sqrt_eq_rpow, hdet,
      show σ_X ^ 2 * σ_Y ^ 2 * (1 - ρ ^ 2) = (σ_X * σ_Y) ^ 2 * (1 - ρ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hσX hσY).le]
  let z : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]
  have hSinv : S⁻¹ = S.det⁻¹ • !![σ_Y ^ 2, -(ρ * σ_X * σ_Y); -(ρ * σ_X * σ_Y), σ_X ^ 2] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]; congr 1
    simp [S, bivarGaussCovMatrix_def, Matrix.adjugate_fin_two]
  have h00 : S⁻¹ 0 0 = σ_Y ^ 2 / S.det := by simp [hSinv, inv_mul_eq_div]
  have h01 : S⁻¹ 0 1 = -(ρ * σ_X * σ_Y) / S.det := by simp [hSinv, inv_mul_eq_div, neg_div]
  have h10 : S⁻¹ 1 0 = S⁻¹ 0 1 := by simp [hSinv]
  have h11 : S⁻¹ 1 1 = σ_X ^ 2 / S.det := by simp [hSinv, inv_mul_eq_div]
  have hinner : ⟪z - 0, S⁻¹.toEuclideanLin (z - 0)⟫ =
      ((x / σ_X) ^ 2 - 2 * ρ * (x / σ_X) * (y / σ_Y) + (y / σ_Y) ^ 2) / (1 - ρ ^ 2) := by
    have hz0 : z.ofLp 0 = x := rfl; have hz1 : z.ofLp 1 = y := rfl
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, h00, h01, h10, h11, hz0, hz1, hdet]
    field_simp [hσX.ne', hσY.ne', h1ρ.ne']; ring
  rw [bivarGaussDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [Fintype.card_fin, Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num,
    Real.rpow_neg_one, hrpow, hinner]; congr 1; · ring
  field_simp [hσX.ne', hσY.ne', h1ρ.ne']

/-! ### Part 2: Optimal Point Density Smoothness and Tail Regularity -/

/-- `gaussOptimalDensityNorm ρ` satisfies `IsPointDensity` for every `|ρ| < 1`. -/
theorem isPointDensity_gaussOptimalDensityNorm {ρ : ℝ} (hρ : |ρ| < 1) :
    IsPointDensity (gaussOptimalDensityNorm ρ) := by
  rw [isPointDensity_iff]
  have heq : gaussOptimalDensityNorm ρ = fun u : ℝ ↦
      Real.exp (-u ^ 2 / 6 + (1 / 3 : ℝ) * Real.log ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2)) /
        gaussNormalizerJ ρ := funext fun u ↦ by
    rw [gaussOptimalDensityNorm_def, ← exp_gaussLogDensity hρ u, gaussLogDensity_def]
  refine ⟨heq ▸ (ContDiff.exp ((by fun_prop : ContDiff ℝ 1 fun u : ℝ ↦ -u ^ 2 / 6).add
      (contDiff_const.mul (ContDiff.log (by fun_prop) fun u ↦ (quad_factor_pos' hρ
        u).ne')))).div_const _, gaussOptimalDensityNorm_pos hρ,
    (funext (gaussOptimalDensityNorm_def ρ)).symm ▸
      (integrable_gaussDensityKernel hρ).div_const _, integral_gaussOptimalDensityNorm_eq_one hρ⟩

/-- `gaussOptimalDensityX σ_X ρ` satisfies `IsPointDensity` for `0 < σ_X` and `|ρ| < 1`. -/
theorem isPointDensity_gaussOptimalDensityX {σ_X ρ : ℝ} (hσX : 0 < σ_X) (hρ : |ρ| < 1) :
    IsPointDensity (gaussOptimalDensityX σ_X ρ) := by
  rw [isPointDensity_iff]; have hn := isPointDensity_gaussOptimalDensityNorm hρ
  have heq : gaussOptimalDensityX σ_X ρ = fun x ↦ gaussOptimalDensityNorm ρ (x / σ_X) / σ_X :=
    funext (gaussOptimalDensityX_eq_norm_div hσX ρ)
  exact ⟨heq ▸ (hn.contDiff.comp (contDiff_id.div_const σ_X)).div_const σ_X,
    fun x ↦ heq ▸ div_pos (hn.pos _) hσX, heq ▸ (hn.integrable.comp_div hσX.ne').div_const σ_X,
    integral_gaussOptimalDensityX_eq_one hσX hρ⟩

/-- `gaussOptimalDensityY σ_Y ρ` satisfies `IsPointDensity` for `0 < σ_Y` and `|ρ| < 1`. -/
theorem isPointDensity_gaussOptimalDensityY {σ_Y ρ : ℝ} (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    IsPointDensity (gaussOptimalDensityY σ_Y ρ) :=
  (funext (gaussOptimalDensityY_def σ_Y ρ)).symm ▸ isPointDensity_gaussOptimalDensityX hσY hρ

private lemma compressorCDF_neg_of_even {lam : ℝ → ℝ} (hlam : IsPointDensity lam)
    (heven : ∀ t : ℝ, lam (-t) = lam t) (u : ℝ) :
    compressorCDF lam (-u) = 1 - compressorCDF lam u := by
  have hsp := integral_add_compl (s := Iic u) measurableSet_Iic hlam.integrable
  rw [compressorCDF_def, ← integral_comp_neg_Ioi,
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ heven t, ← compl_Iic]
  rw [hlam.integral_eq_one] at hsp
  rw [compressorCDF_def]
  linarith

private lemma strictMonoOn_gaussOptimalDensityNorm_Iic_neg_two {ρ : ℝ} (hρ : |ρ| < 1) :
    StrictMonoOn (gaussOptimalDensityNorm ρ) (Iic (-2)) := by
  have hd : Differentiable ℝ (gaussLogDensity ρ) := fun u ↦
    (hasDerivAt_gaussLogDensity hρ u).differentiableAt
  exact fun u₁ hu₁ u₂ hu₂ hlt ↦ (gaussOptimalDensityNorm_lt_iff_gaussLogDensity_lt hρ u₁ u₂).mpr
    (strictMonoOn_of_deriv_pos (convex_Iic (-2)) hd.continuous.continuousOn (fun u hu ↦ by
      rw [interior_Iic, mem_Iio] at hu; rw [deriv_gaussLogDensity_factored hρ u]
      have : 0 < 3 * ((1 - ρ ^ 2) + ρ ^ 2 * u ^ 2) := by
        have := quad_factor_pos' hρ u; positivity
      have : 0 ≤ ρ ^ 2 * (u ^ 2 - 3) := mul_nonneg (sq_nonneg ρ) (by nlinarith)
      exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) ‹_›) hu₁ hu₂ hlt)

private lemma gaussOptimalDensityNorm_lower_tail {ρ : ℝ} (hρ : |ρ| < 1) {x : ℝ} (hx : x ≤ -2) :
    Real.exp (-3 / 8) * gaussOptimalDensityNorm ρ x / (-x) ≤
      compressorCDF (gaussOptimalDensityNorm ρ) x := by
  have hlam := isPointDensity_gaussOptimalDensityNorm hρ; let lam := gaussOptimalDensityNorm ρ
  have hx0 : x ≠ 0 := by linarith
  have h1x_le : x + 1 / x ≤ x := by linarith [div_neg_of_pos_of_neg one_pos (by linarith : x < 0)]
  have hpt : ∀ t ∈ Ioc (x + 1 / x) x, Real.exp (-3 / 8) * lam x ≤ lam t := fun t ht ↦ by
    have hxt := ht.1.le; have htx := ht.2
    have hinv2 : 1 / x ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hid : (x + 1 / x) ^ 2 = x ^ 2 + 2 + 1 / x ^ 2 := by field_simp [hx0]; ring
    have hsq : x ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ x ^ 2 + 9 / 4 := ⟨by nlinarith, by nlinarith⟩
    dsimp [lam]; rw [gaussOptimalDensityNorm_def, gaussOptimalDensityNorm_def,
      gaussDensityKernel_def, gaussDensityKernel_def, mul_div_assoc',
      div_le_div_iff_of_pos_right (gaussNormalizerJ_pos hρ), ← mul_assoc]
    exact mul_le_mul ((Real.exp_add _ _).symm ▸ Real.exp_le_exp.mpr (by linarith))
      (Real.rpow_le_rpow (quad_factor_pos' hρ x).le (by nlinarith [sq_nonneg ρ]) (by norm_num))
      (Real.rpow_nonneg (quad_factor_pos' hρ x).le _) (Real.exp_pos _).le
  have hconst : (∫ _ in Ioc (x + 1 / x) x, Real.exp (-3 / 8) * lam x) =
      Real.exp (-3 / 8) * lam x / (-x) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le h1x_le, smul_eq_mul]; field_simp [hx0]; ring
  have h1 := setIntegral_mono_on (integrableOn_const (by simp))
    hlam.integrable.integrableOn measurableSet_Ioc hpt
  have h2 : (∫ t in Ioc (x + 1 / x) x, lam t) ≤ compressorCDF lam x :=
    compressorCDF_def lam x ▸ setIntegral_mono_set hlam.integrable.integrableOn
      (Eventually.of_forall hlam.nonneg) Ioc_subset_Iic_self.eventuallySubset
  linarith

private lemma gaussOptimalDensityNorm_upper_tail {ρ : ℝ} (hρ : |ρ| < 1) {x : ℝ} (hx : x ≤ -2) :
    compressorCDF (gaussOptimalDensityNorm ρ) x ≤ 6 * gaussOptimalDensityNorm ρ x / (-x) := by
  have hlam := isPointDensity_gaussOptimalDensityNorm hρ
  let lam := gaussOptimalDensityNorm ρ; let a : ℝ := (-x) / 6
  have ha : 0 < a := by dsimp [a]; linarith
  let d : ℝ → ℝ := fun s ↦ s * (-1 / 3 + 2 * ρ ^ 2 / (3 * ((1 - ρ ^ 2) + ρ ^ 2 * s ^ 2)))
  have hd_ge : ∀ s : ℝ, s ≤ x → a ≤ d s := fun s hs ↦ by
    have := quad_factor_pos' hρ s; have := one_sub_sq_pos hρ; have : 4 ≤ s ^ 2 := by nlinarith
    have hdiv : 2 * ρ ^ 2 / (3 * ((1 - ρ ^ 2) + ρ ^ 2 * s ^ 2)) ≤ 1 / 6 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ρ])
    exact (show a ≤ s * (-1 / 6) by dsimp [a]; linarith).trans
      (mul_le_mul_of_nonpos_left (by linarith) (by linarith))
  have hcont_d : Continuous fun s : ℝ ↦ lam s * d s :=
    hlam.continuous.mul (continuous_id.mul (continuous_const.add (continuous_const.div
      (by fun_prop) fun s ↦ by have := quad_factor_pos' hρ s; positivity)))
  have hle : ∀ R : ℝ, R ≤ x →
      compressorCDF lam x - compressorCDF lam R ≤ 6 * lam x / (-x) := fun R hRx ↦ by
    have hmono : (∫ s in R..x, a * lam s) ≤ ∫ s in R..x, lam s * d s :=
      intervalIntegral.integral_mono_on hRx ((hlam.continuous.const_mul a).intervalIntegrable R x)
        (hcont_d.intervalIntegrable R x) fun s hs ↦
          (mul_comm a _).symm ▸ mul_le_mul_of_nonneg_left (hd_ge s hs.2) (hlam.nonneg s)
    have hftc : (∫ s in R..x, lam s * d s) = lam x - lam R :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
        have heq : lam = fun t ↦ Real.exp (gaussLogDensity ρ t) / gaussNormalizerJ ρ :=
          funext fun t ↦ by dsimp [lam]; rw [gaussOptimalDensityNorm_def, exp_gaussLogDensity hρ]
        rw [heq]; convert ((hasDerivAt_gaussLogDensity hρ s).exp.div_const
          (gaussNormalizerJ ρ)) using 1; ring) (hcont_d.intervalIntegrable R x)
    have h1 : a * (compressorCDF lam x - compressorCDF lam R) ≤ lam x := by
      rw [compressorCDF_sub_compressorCDF hlam R x, ← intervalIntegral.integral_const_mul]
      exact hmono.trans (hftc ▸ by linarith [hlam.nonneg R])
    exact ((le_div_iff₀' ha).mpr h1).trans_eq (by dsimp [a]; field_simp [show x ≠ 0 by linarith])
  exact le_of_tendsto (by simpa using tendsto_const_nhds.sub (tendsto_compressorCDF_atBot hlam))
    ((eventually_le_atBot x).mono hle)

/-- `gaussOptimalDensityNorm ρ` satisfies `HasRegularCompandingTail` for every `|ρ| < 1`. -/
theorem hasRegularCompandingTail_gaussOptimalDensityNorm {ρ : ℝ} (hρ : |ρ| < 1) :
    HasRegularCompandingTail (gaussOptimalDensityNorm ρ) := by
  have hlam := isPointDensity_gaussOptimalDensityNorm hρ
  let lam := gaussOptimalDensityNorm ρ; let G := compressorCDF lam
  have heven_G := compressorCDF_neg_of_even hlam (gaussOptimalDensityNorm_neg ρ)
  have hG0 : G 0 = 1 / 2 := by have h0 := heven_G 0; rw [neg_zero] at h0; linarith
  obtain ⟨M_raw, hM_raw⟩ := ((tendsto_order.1 (tendsto_compressorCDF_atBot hlam)).2
    (G (-2) / 2) (half_pos (compressorCDF_pos hlam (-2)))).exists
  let M : ℝ := max (-M_raw) 2; have hM2 : 2 ≤ M := le_max_right _ _
  have hG_negM : G (-M) < G (-2) / 2 := ((strictMono_compressorCDF hlam).monotone
    (by linarith [le_max_left (-M_raw) 2])).trans_lt hM_raw
  have hG_M : 3 / 4 < G M := by
    have h1 := heven_G (-M); rw [neg_neg] at h1
    linarith [hG0, (strictMono_compressorCDF hlam).monotone (by norm_num : (-2 : ℝ) ≤ 0)]
  have h0_mem : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith, by linarith⟩
  obtain ⟨x_min, _, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hlam.continuous.continuousOn
  obtain ⟨x_max, _, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ hlam.continuous.continuousOn
  let m_min := lam x_min; let m_max := lam x_max
  let c : ℝ := min (Real.exp (-3 / 8) / 12) (m_min / m_max)
  have hc_pos : 0 < c := lt_min (by positivity) (div_pos (hlam.pos _) (hlam.pos _))
  have hc_le1 : c ≤ 1 := (min_le_right _ _).trans ((div_le_one (hlam.pos _)).mpr
    ((hx_min h0_mem).trans (hx_max h0_mem)))
  have hleft : ∀ x y : ℝ, x ≤ 0 → G x / 2 ≤ G y → G y ≤ 1 - (1 - G x) / 2 →
      c * lam x ≤ lam y := fun x y hx0 hxy1 hxy2 ↦ by
    have hGx_le : G x ≤ 1 / 2 := hG0 ▸ (strictMono_compressorCDF hlam).monotone hx0
    have hy_le : y ≤ M := (strictMono_compressorCDF hlam).le_iff_le.mp (hxy2.trans (by linarith))
    by_cases hcomp : -2 ≤ x ∨ -2 ≤ y
    · have hy_ge : -M ≤ y := by
        rcases hcomp with hx2 | hy2
        · exact ((strictMono_compressorCDF hlam).lt_iff_lt.mp (hG_negM.trans_le
            ((div_le_div_of_nonneg_right ((strictMono_compressorCDF hlam).monotone hx2)
              (by norm_num)).trans hxy1))).le
        · linarith
      have hx_ub : lam x ≤ m_max := by
        by_cases hx2 : -2 ≤ x
        · exact hx_max ⟨by linarith, by linarith⟩
        · exact ((strictMonoOn_gaussOptimalDensityNorm_Iic_neg_two hρ).monotoneOn
            (mem_Iic.mpr (by linarith)) (mem_Iic.mpr le_rfl) (by linarith)).trans
            (hx_max ⟨by linarith, by linarith⟩)
      exact (mul_le_mul (min_le_right _ _) hx_ub (hlam.nonneg x)
        (div_pos (hlam.pos _) (hlam.pos _)).le).trans
        ((div_mul_cancel₀ _ (hlam.ne_zero _)).le.trans (hx_min ⟨hy_ge, hy_le⟩))
    · push Not at hcomp
      rcases le_or_gt x y with hxy | hyx
      · exact (mul_le_of_le_one_left (hlam.nonneg x) hc_le1).trans
          ((strictMonoOn_gaussOptimalDensityNorm_Iic_neg_two hρ).monotoneOn
            hcomp.1.le hcomp.2.le hxy)
      · have hlow := gaussOptimalDensityNorm_lower_tail hρ hcomp.1.le
        have hup := gaussOptimalDensityNorm_upper_tail hρ hcomp.2.le
        have hstep1 : Real.exp (-3 / 8) * lam x / (2 * (-y)) ≤
            Real.exp (-3 / 8) * lam x / (2 * (-x)) :=
          div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (hlam.nonneg x))
            (by linarith) (by linarith)
        have hstep2 : Real.exp (-3 / 8) * lam x / (2 * (-x)) ≤ 6 * lam y / (-y) := by
          rw [show Real.exp (-3 / 8) * lam x / (2 * (-x)) =
            (Real.exp (-3 / 8) * lam x / (-x)) / 2 by ring]
          exact ((div_le_div_of_nonneg_right hlow (by norm_num)).trans_eq (by ring)).trans
            (hxy1.trans hup)
        have h1 : (Real.exp (-3 / 8) * lam x / 2) / (-y) ≤ (6 * lam y) / (-y) := by
          rw [div_div (Real.exp (-3 / 8) * lam x) 2 (-y)]; exact hstep1.trans hstep2
        have h2 := (div_le_div_iff_of_pos_right (by linarith : 0 < -y)).mp h1
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hlam.nonneg x)).trans (by linarith)
  refine ⟨c, hc_pos, fun x y h1 h2 ↦ ?_⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · exact hleft x y hx0 h1 h2
  · dsimp only [G, lam] at hleft
    simpa [lam, gaussOptimalDensityNorm_neg] using hleft (-x) (-y) (by linarith)
      (by rw [heven_G x, heven_G y]; linarith) (by rw [heven_G x, heven_G y]; linarith)

private lemma compressorCDF_scale {lam : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    compressorCDF (fun t : ℝ ↦ lam (t / σ) / σ) x = compressorCDF lam (x / σ) := by
  rw [compressorCDF_def, compressorCDF_def, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  have hind : (fun t : ℝ ↦ (Iic x).indicator (fun s : ℝ ↦ lam (s / σ) / σ) t) =
      fun t : ℝ ↦ (Iic (x / σ)).indicator lam (t / σ) / σ := by
    ext t; by_cases ht : t ≤ x
    · simp [ht, div_le_div_of_nonneg_right ht hσ.le]
    · simp [ht, show ¬ t / σ ≤ x / σ from fun h ↦ ht ((div_le_div_iff_of_pos_right hσ).mp h)]
  rw [hind, integral_div, Measure.integral_comp_div ((Iic (x / σ)).indicator lam) σ,
    smul_eq_mul, abs_of_pos hσ, mul_div_cancel_left₀ _ hσ.ne']

/-- `gaussOptimalDensityX σ_X ρ` satisfies `HasRegularCompandingTail` for `0 < σ_X`, `|ρ| < 1`.
-/
theorem hasRegularCompandingTail_gaussOptimalDensityX {σ_X ρ : ℝ}
    (hσX : 0 < σ_X) (hρ : |ρ| < 1) :
    HasRegularCompandingTail (gaussOptimalDensityX σ_X ρ) := by
  obtain ⟨c, hc_pos, htail⟩ := hasRegularCompandingTail_gaussOptimalDensityNorm hρ
  have heq : gaussOptimalDensityX σ_X ρ = fun t ↦ gaussOptimalDensityNorm ρ (t / σ_X) / σ_X :=
    funext (gaussOptimalDensityX_eq_norm_div hσX ρ)
  refine ⟨c, hc_pos, fun x y h1 h2 ↦ ?_⟩
  rw [heq, compressorCDF_scale hσX x, compressorCDF_scale hσX y] at h1 h2
  rw [heq]; dsimp only; rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (htail (x / σ_X) (y / σ_X) h1 h2) hσX.le

/-- `gaussOptimalDensityY σ_Y ρ` satisfies `HasRegularCompandingTail` for `0 < σ_Y`, `|ρ| < 1`.
-/
theorem hasRegularCompandingTail_gaussOptimalDensityY {σ_Y ρ : ℝ}
    (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    HasRegularCompandingTail (gaussOptimalDensityY σ_Y ρ) :=
  (funext (gaussOptimalDensityY_def σ_Y ρ)).symm ▸
    hasRegularCompandingTail_gaussOptimalDensityX hσY hρ

/-! ### Part 3: Gaussian Moment, Decoupling Tail Integrabilities, and `IsPairIIDModel` -/

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ |x| ^ r * Real.exp (-b * x ^ 2)) := by
  let k : ℕ := Nat.ceil r
  have hpow : Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-b * x ^ 2)) :=
    (integrable_rpow_mul_exp_neg_mul_sq hb
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)] : (-1 : ℝ) < ((2 * k : ℕ) : ℝ))).congr
      (Eventually.of_forall fun x ↦ by simp only [Real.rpow_natCast])
  refine ((integrable_exp_neg_mul_sq hb).add hpow).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) r) (Real.exp_pos _).le)]
  have h_abs : |x| ^ r ≤ 1 + x ^ (2 * k) := by
    by_cases hx1 : |x| ≤ 1
    · linarith [Real.rpow_le_one (abs_nonneg x) hx1 hr, Even.pow_nonneg (even_two_mul k) x]
    · have hx1' : 1 ≤ |x| := (not_le.mp hx1).le
      calc |x| ^ r ≤ |x| ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' (Nat.le_ceil r)
        _ ≤ |x| ^ (2 * k) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ hx1' (by omega)
        _ ≤ 1 + x ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]; linarith
  exact (mul_le_mul_of_nonneg_right h_abs (Real.exp_pos _).le).trans_eq (by dsimp; ring)

/-- All polynomial absolute moments `∫ |x|^k λ_X*(x) dx` of `gaussOptimalDensityX σ_X ρ`
are finite for `0 < σ_X` and `|ρ| < 1`. -/
theorem integrable_pow_mul_gaussOptimalDensityX {σ_X ρ : ℝ}
    (hσX : 0 < σ_X) (hρ : |ρ| < 1) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * gaussOptimalDensityX σ_X ρ x) := by
  let b : ℝ := 1 / (6 * σ_X ^ 2); have hb : 0 < b := by positivity
  let c : ℝ := 1 / (gaussNormalizerJ ρ * σ_X); have hJ := gaussNormalizerJ_pos hρ
  have hlam := isPointDensity_gaussOptimalDensityX hσX hρ
  have hdom : Integrable (fun x : ℝ ↦
      c * (|x| ^ (k : ℝ) * Real.exp (-b * x ^ 2)) +
        (c / σ_X ^ 2) * (|x| ^ ((k + 2 : ℕ) : ℝ) * Real.exp (-b * x ^ 2))) :=
    ((integrable_abs_rpow_mul_exp_neg_mul_sq hb (Nat.cast_nonneg k)).const_mul c).add
      ((integrable_abs_rpow_mul_exp_neg_mul_sq hb (Nat.cast_nonneg (k + 2))).const_mul _)
  refine hdom.mono' ((continuous_abs.pow k).mul hlam.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (hlam.nonneg x)),
    gaussOptimalDensityX_eq_norm_div hσX ρ, gaussOptimalDensityNorm_def, gaussDensityKernel_def]
  have hq : (1 - ρ ^ 2) + ρ ^ 2 * (x / σ_X) ^ 2 ≤ 1 + (x / σ_X) ^ 2 := by
    have := one_sub_sq_pos hρ; nlinarith [sq_nonneg (x / σ_X)]
  have hquad : ((1 - ρ ^ 2) + ρ ^ 2 * (x / σ_X) ^ 2) ^ ((1 : ℝ) / 3) ≤ 1 + (x / σ_X) ^ 2 :=
    (Real.rpow_le_rpow (quad_factor_pos' hρ _).le hq (by norm_num)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (x / σ_X)])
        (by norm_num)).trans_eq (Real.rpow_one _))
  rw [show -(x / σ_X) ^ 2 / 6 = -b * x ^ 2 by dsimp [b]; ring, Real.rpow_natCast,
    Real.rpow_natCast, pow_add, sq_abs]
  exact (le_of_eq (by ring)).trans ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad (Real.exp_pos (-b * x ^ 2)).le)
    (pow_nonneg (abs_nonneg x) k)) hJ.le) hσX.le).trans_eq (by
      dsimp [c]; field_simp [hJ.ne', hσX.ne']))

private lemma gaussOptimalDensityX_ge_exp {σ_X ρ : ℝ} (hσX : 0 < σ_X) (hρ : |ρ| < 1) (x : ℝ) :
    ((1 - ρ ^ 2) ^ ((1 : ℝ) / 3) / (gaussNormalizerJ ρ * σ_X)) *
        Real.exp (-(x / σ_X) ^ 2 / 6) ≤ gaussOptimalDensityX σ_X ρ x := by
  have h1ρ := one_sub_sq_pos hρ; have hJ := gaussNormalizerJ_pos hρ
  rw [gaussOptimalDensityX_eq_norm_div hσX ρ, gaussOptimalDensityNorm_def, gaussDensityKernel_def]
  exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1ρ.le (le_add_of_nonneg_right
      (by positivity : 0 ≤ ρ ^ 2 * (x / σ_X) ^ 2)) (by norm_num : (0 : ℝ) ≤ 1 / 3))
      (Real.exp_pos (-(x / σ_X) ^ 2 / 6)).le) hJ.le) hσX.le)

private lemma marginalX_bivarGauss_ne_zero {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x : ℝ) :
    marginalX (bivarGaussDensity σ_X σ_Y ρ) x ≠ 0 :=
  (marginalX_def (bivarGaussDensity σ_X σ_Y ρ) x).symm ▸
    (integral_bivarGaussDensity_right hσX hσY hρ x).symm ▸ (gaussDensity_pos 0 hσX x).ne'

/-- Integrability of the weighted marginals `f_X * w_X`, `(f_X * w_X) * x^2`, `f_Y * w_Y`, and
`(f_Y * w_Y) * y^2` for `f = bivarGaussDensity σ_X σ_Y ρ`. -/
theorem integrable_bivarGauss_weighted_marginals {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    let f := bivarGaussDensity σ_X σ_Y ρ
    Integrable (fun x : ℝ ↦ marginalX f x * condSecondMomentX f x) ∧
      Integrable (fun x : ℝ ↦ (marginalX f x * condSecondMomentX f x) * x ^ 2) ∧
      Integrable (fun y : ℝ ↦ marginalY f y * condSecondMomentY f y) ∧
      Integrable (fun y : ℝ ↦ (marginalY f y * condSecondMomentY f y) * y ^ 2) := by
  have aux : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → 0 < s₂ → let g := bivarGaussDensity s₁ s₂ ρ
      Integrable (fun x : ℝ ↦ marginalX g x * condSecondMomentX g x) ∧
        Integrable (fun x : ℝ ↦ (marginalX g x * condSecondMomentX g x) * x ^ 2) := by
    intro s₁ s₂ hs₁ hs₂ g
    let a : ℝ := s₂ ^ 2 * (1 - ρ ^ 2); let b : ℝ := ρ ^ 2 * (s₂ ^ 2 / s₁ ^ 2)
    have heq : ∀ x : ℝ, marginalX g x * condSecondMomentX g x =
        a * gaussDensity 0 s₁ x + b * (x ^ 2 * gaussDensity 0 s₁ x) := fun x ↦ by
      dsimp only [g, a, b]
      rw [marginalX_mul_condSecondMomentX _ x (marginalX_bivarGauss_ne_zero hs₁ hs₂ hρ x),
        integral_sq_mul_bivarGaussDensity_right hs₁ hs₂ hρ x, gaussCondSecondMomentX_def]; ring
    have h4 : Integrable (fun x : ℝ ↦ x ^ 4 * gaussDensity 0 s₁ x) :=
      ((integrable_abs_rpow_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * s₁ ^ 2))
        (by norm_num : (0 : ℝ) ≤ 4)).const_mul (1 / (Real.sqrt (2 * Real.pi) * s₁))).congr
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [gaussDensity_def, sub_zero,
            show |x| ^ (4 : ℝ) = x ^ 4 by norm_cast; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
              sq_abs, ← pow_mul],
            show -(1 / (2 * s₁ ^ 2)) * x ^ 2 = -x ^ 2 / (2 * s₁ ^ 2) by ring]; ring)
    exact ⟨(((integrable_gaussDensity 0 hs₁).const_mul a).add
        ((integrable_sq_mul_gaussDensity 0 hs₁).const_mul b)).congr
        (Eventually.of_forall fun x ↦ (heq x).symm),
      (((integrable_sq_mul_gaussDensity 0 hs₁).const_mul a).add (h4.const_mul b)).congr
        (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; rw [heq x]; ring)⟩
  obtain ⟨hx1, hx2⟩ := aux hσX hσY; obtain ⟨hy1, hy2⟩ := aux hσY hσX
  have hY : ∀ y : ℝ, marginalY (bivarGaussDensity σ_X σ_Y ρ) y *
      condSecondMomentY (bivarGaussDensity σ_X σ_Y ρ) y =
      marginalX (bivarGaussDensity σ_Y σ_X ρ) y *
        condSecondMomentX (bivarGaussDensity σ_Y σ_X ρ) y := fun y ↦ by
    simp_rw [marginalY_def, condSecondMomentY_def, marginalY_def, marginalX_def,
      condSecondMomentX_def, marginalX_def, bivarGaussDensity_symm σ_X σ_Y ρ]
  exact ⟨hx1, hx2, hy1.congr (Eventually.of_forall fun y ↦ (hY y).symm),
    hy2.congr (Eventually.of_forall fun y ↦ by dsimp only; rw [hY y])⟩

/-- Integrability of the conditional first-moment tail quotients `|f_X μ_{Y|X}| / λ_X*` and
`|f_Y μ_{X|Y}| / λ_Y*` for the correlated bivariate Gaussian model. -/
theorem integrable_bivarGauss_firstMoment_div {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    let f := bivarGaussDensity σ_X σ_Y ρ
    Integrable (fun x : ℝ ↦
        |marginalX f x * condMeanYGivenX f x| / gaussOptimalDensityX σ_X ρ x) ∧
      Integrable (fun y : ℝ ↦
        |marginalY f y * condMeanXGivenY f y| / gaussOptimalDensityY σ_Y ρ y) := by
  have aux : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → 0 < s₂ → let g := bivarGaussDensity s₁ s₂ ρ
      Integrable (fun x : ℝ ↦
        |marginalX g x * condMeanYGivenX g x| / gaussOptimalDensityX s₁ ρ x) := by
    intro s₁ s₂ hs₁ hs₂ g
    have h1ρ := one_sub_sq_pos hρ; have hJ := gaussNormalizerJ_pos hρ
    have hlam := isPointDensity_gaussOptimalDensityX hs₁ hρ
    let C : ℝ := |ρ * (s₂ / s₁)| * (gaussNormalizerJ ρ * s₁) /
        ((Real.sqrt (2 * Real.pi) * s₁) * (1 - ρ ^ 2) ^ ((1 : ℝ) / 3))
    let b : ℝ := 1 / (3 * s₁ ^ 2)
    have hnum : ∀ x : ℝ, marginalX g x * condMeanYGivenX g x =
        gaussDensity 0 s₁ x * (ρ * (s₂ / s₁) * x) := fun x ↦ by
      dsimp only [g]; rw [marginalX_mul_condMeanYGivenX _ x
        (marginalX_bivarGauss_ne_zero hs₁ hs₂ hρ x),
        integral_mul_bivarGaussDensity_right hs₁ hs₂ hρ x]
    have hcont : Continuous fun x : ℝ ↦ |marginalX g x * condMeanYGivenX g x| := by
      simp_rw [hnum, gaussDensity_def]; fun_prop
    refine ((integrable_abs_rpow_mul_exp_neg_mul_sq (by positivity : 0 < b)
      (by norm_num : (0 : ℝ) ≤ 1)).const_mul C).mono'
      (hcont.div hlam.continuous hlam.ne_zero).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (hlam.nonneg x)),
      hnum x, abs_mul, abs_of_pos (gaussDensity_pos 0 hs₁ x), gaussDensity_def, sub_zero, abs_mul]
    have hden : 0 < ((1 - ρ ^ 2) ^ ((1 : ℝ) / 3) / (gaussNormalizerJ ρ * s₁)) *
        Real.exp (-(x / s₁) ^ 2 / 6) := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) hden
      (gaussOptimalDensityX_ge_exp hs₁ hρ x)).trans_eq ?_
    rw [Real.rpow_one, ← (by rw [← Real.exp_sub]; congr 1; dsimp [b]; ring :
      Real.exp (-x ^ 2 / (2 * s₁ ^ 2)) / Real.exp (-(x / s₁) ^ 2 / 6) = Real.exp (-b * x ^ 2))]
    dsimp [C]; field_simp [hs₁.ne', (by positivity : Real.sqrt (2 * Real.pi) ≠ 0),
      (Real.rpow_pos_of_pos h1ρ ((1 : ℝ) / 3)).ne', hJ.ne']
  refine ⟨aux hσX hσY, ?_⟩
  have heq : (fun y : ℝ ↦ |marginalY (bivarGaussDensity σ_X σ_Y ρ) y *
      condMeanXGivenY (bivarGaussDensity σ_X σ_Y ρ) y| / gaussOptimalDensityY σ_Y ρ y) =
      fun y ↦ |marginalX (bivarGaussDensity σ_Y σ_X ρ) y *
        condMeanYGivenX (bivarGaussDensity σ_Y σ_X ρ) y| / gaussOptimalDensityX σ_Y ρ y := by
    ext y; simp_rw [marginalY_def, condMeanXGivenY_def, marginalY_def, marginalX_def,
      condMeanYGivenX_def, marginalX_def, bivarGaussDensity_symm σ_X σ_Y ρ,
      gaussOptimalDensityY_def]
  exact heq ▸ aux hσY hσX

private lemma quad_form_symm_lower {ρ : ℝ} (hρ : |ρ| < 1) (u v : ℝ) :
    (u ^ 2 + v ^ 2) / (2 * (1 + |ρ|)) ≤ (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) := by
  have h1abs : 0 < 1 - |ρ| := sub_pos.mpr hρ
  have huv : (1 - |ρ|) * (u ^ 2 + v ^ 2) ≤ u ^ 2 - 2 * ρ * u * v + v ^ 2 := by
    have hsq1 : |u| ^ 2 = u ^ 2 := sq_abs u
    have hsq2 : |v| ^ 2 = v ^ 2 := sq_abs v
    have hsq3 : 0 ≤ (|u| - |v|) ^ 2 := sq_nonneg (|u| - |v|)
    have huv2 : 2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left huv2 (abs_nonneg ρ)
    have h3 : 2 * ρ * u * v ≤ 2 * |ρ| * |u| * |v| := (le_abs_self _).trans_eq
      (by simp [abs_mul])
    linarith
  have hid : (u ^ 2 + v ^ 2) / (2 * (1 + |ρ|)) =
      ((1 - |ρ|) * (u ^ 2 + v ^ 2)) / (2 * ((1 - |ρ|) * (1 + |ρ|))) := by
    field_simp [h1abs.ne', (by positivity : (0 : ℝ) < 1 + |ρ|).ne']
  rw [show 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) by rw [← sq_abs ρ]; ring, hid]
  exact div_le_div_of_nonneg_right huv (by positivity)

private lemma quad_form_asym_lower {ρ : ℝ} (hρ : |ρ| < 1) (u v : ℝ) :
    ((1 - ρ ^ 2) / 18) * (u ^ 2 + v ^ 2) ≤
      (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) - u ^ 2 / 3 - v ^ 2 / 6 := by
  have h1ρ := one_sub_sq_pos hρ
  have h1 : (1 - ρ ^ 2) / 9 * u ^ 2 ≤
      (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) - u ^ 2 / 3 - v ^ 2 / 6 := by
    have hid : (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) - u ^ 2 / 3 - v ^ 2 / 6 -
        (1 - ρ ^ 2) / (3 * (2 + ρ ^ 2)) * u ^ 2 =
        (2 + ρ ^ 2) / (6 * (1 - ρ ^ 2)) * (v - 3 * ρ / (2 + ρ ^ 2) * u) ^ 2 := by
      field_simp [h1ρ.ne', (by positivity : (2 + ρ ^ 2) ≠ 0)]; ring
    nlinarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h1ρ.le (by positivity)
      (by linarith : 3 * (2 + ρ ^ 2) ≤ 9)) (sq_nonneg u),
      show 0 ≤ (2 + ρ ^ 2) / (6 * (1 - ρ ^ 2)) * (v - 3 * ρ / (2 + ρ ^ 2) * u) ^ 2 by positivity]
  have h2 : (1 - ρ ^ 2) / 9 * v ^ 2 ≤
      (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) - u ^ 2 / 3 - v ^ 2 / 6 := by
    have hid : (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) - u ^ 2 / 3 - v ^ 2 / 6 -
        (1 - ρ ^ 2) / (3 * (1 + 2 * ρ ^ 2)) * v ^ 2 =
        (1 + 2 * ρ ^ 2) / (6 * (1 - ρ ^ 2)) * (u - 3 * ρ / (1 + 2 * ρ ^ 2) * v) ^ 2 := by
      field_simp [h1ρ.ne', (by positivity : (1 + 2 * ρ ^ 2) ≠ 0)]; ring
    nlinarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h1ρ.le (by positivity)
      (by linarith : 3 * (1 + 2 * ρ ^ 2) ≤ 9)) (sq_nonneg v), show 0 ≤
      (1 + 2 * ρ ^ 2) / (6 * (1 - ρ ^ 2)) * (u - 3 * ρ / (1 + 2 * ρ ^ 2) * v) ^ 2 by positivity]
  linarith

private lemma integrable_bivarGauss_cross_tail_dom {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1)
    (p q rX rY a : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hrX : 0 ≤ rX) (hrY : 0 ≤ rY) (ha : 0 < a)
    (hquad : ∀ u v : ℝ, a * (u ^ 2 + v ^ 2) ≤
      (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) - p * u ^ 2 / 6 - q * v ^ 2 / 6) :
    Integrable (fun z : ℝ × ℝ ↦ |z.1| ^ rX * |z.2| ^ rY * bivarGaussDensity σ_X σ_Y ρ z.1 z.2 /
      (gaussOptimalDensityX σ_X ρ z.1 ^ p * gaussOptimalDensityY σ_Y ρ z.2 ^ q)) := by
  have h1ρ := one_sub_sq_pos hρ; have hJ := gaussNormalizerJ_pos hρ
  have hlamX := isPointDensity_gaussOptimalDensityX hσX hρ
  have hlamY := isPointDensity_gaussOptimalDensityY hσY hρ
  have hXY : ∀ {s r : ℝ}, 0 < s → 0 ≤ r →
      Integrable (fun x : ℝ ↦ |x| ^ r * Real.exp (-a * (x / s) ^ 2)) := fun {s r} hs hr ↦
    (integrable_abs_rpow_mul_exp_neg_mul_sq (by positivity : 0 < a / s ^ 2) hr).congr
      (Eventually.of_forall fun x ↦ by dsimp only; congr 2; ring)
  let c_of : ℝ → ℝ := fun s ↦ (1 - ρ ^ 2) ^ ((1 : ℝ) / 3) / (gaussNormalizerJ ρ * s)
  let C : ℝ := (1 / (2 * Real.pi * σ_X * σ_Y * Real.sqrt (1 - ρ ^ 2))) /
    (c_of σ_X ^ p * c_of σ_Y ^ q)
  have pow_le : ∀ {s t r : ℝ}, 0 < s → 0 ≤ r →
      c_of s ^ r * Real.exp (-r * (t / s) ^ 2 / 6) ≤ gaussOptimalDensityX s ρ t ^ r :=
    fun {s t r} hs hr ↦ by
      have hc : 0 < c_of s := by dsimp [c_of]; positivity
      have h1 := Real.rpow_le_rpow (by positivity) (gaussOptimalDensityX_ge_exp hs hρ t) hr
      rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul] at h1
      exact h1.trans_eq' (by congr 2; ring)
  have hden_pos : ∀ z : ℝ × ℝ,
      0 < gaussOptimalDensityX σ_X ρ z.1 ^ p * gaussOptimalDensityY σ_Y ρ z.2 ^ q := fun z ↦
    mul_pos (Real.rpow_pos_of_pos (hlamX.pos _) _) (Real.rpow_pos_of_pos (hlamY.pos _) _)
  have hm : Continuous fun z : ℝ × ℝ ↦
      |z.1| ^ rX * |z.2| ^ rY * bivarGaussDensity σ_X σ_Y ρ z.1 z.2 /
        (gaussOptimalDensityX σ_X ρ z.1 ^ p * gaussOptimalDensityY σ_Y ρ z.2 ^ q) :=
    Continuous.div ((((continuous_fst.abs.rpow_const fun _ ↦ Or.inr hrX).mul
      (continuous_snd.abs.rpow_const fun _ ↦ Or.inr hrY)).mul (by
      simp_rw [bivarGaussDensity_def]; fun_prop)))
      (((hlamX.continuous.comp continuous_fst).rpow_const fun _ ↦ Or.inr hp).mul
        ((hlamY.continuous.comp continuous_snd).rpow_const fun _ ↦ Or.inr hq))
      fun z ↦ (hden_pos z).ne'
  refine (((hXY hσX hrX).mul_prod (hXY hσY hrY)).const_mul C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  have hcY : 0 < c_of σ_Y := by dsimp [c_of]; positivity
  have hc_pow : 0 < c_of σ_X ^ p * c_of σ_Y ^ q := by dsimp [c_of]; positivity
  have hnum : bivarGaussDensity σ_X σ_Y ρ z.1 z.2 ≤
      (1 / (2 * Real.pi * σ_X * σ_Y * Real.sqrt (1 - ρ ^ 2))) *
        (Real.exp (-p * (z.1 / σ_X) ^ 2 / 6) * Real.exp (-q * (z.2 / σ_Y) ^ 2 / 6)) *
        (Real.exp (-a * (z.1 / σ_X) ^ 2) * Real.exp (-a * (z.2 / σ_Y) ^ 2)) := by
    rw [bivarGaussDensity_def σ_X σ_Y ρ z.1 z.2,
      mul_assoc (1 / (2 * Real.pi * σ_X * σ_Y * Real.sqrt (1 - ρ ^ 2)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [← Real.exp_add, Real.exp_le_exp, neg_mul, neg_div]
    linarith [hquad (z.1 / σ_X) (z.2 / σ_Y), show a * ((z.1 / σ_X) ^ 2 + (z.2 / σ_Y) ^ 2) =
      a * (z.1 / σ_X) ^ 2 + a * (z.2 / σ_Y) ^ 2 by ring]
  have hden : c_of σ_X ^ p * c_of σ_Y ^ q *
      (Real.exp (-p * (z.1 / σ_X) ^ 2 / 6) * Real.exp (-q * (z.2 / σ_Y) ^ 2 / 6)) ≤
      gaussOptimalDensityX σ_X ρ z.1 ^ p * gaussOptimalDensityY σ_Y ρ z.2 ^ q :=
    (le_of_eq (by ring)).trans (mul_le_mul (pow_le hσX hp)
      ((gaussOptimalDensityY_def σ_Y ρ z.2).symm ▸ pow_le hσY hq (t := z.2))
      (mul_nonneg (Real.rpow_nonneg hcY.le _) (Real.exp_pos _).le)
      (Real.rpow_nonneg (hlamX.nonneg z.1) p))
  have hdiv : bivarGaussDensity σ_X σ_Y ρ z.1 z.2 /
      (gaussOptimalDensityX σ_X ρ z.1 ^ p * gaussOptimalDensityY σ_Y ρ z.2 ^ q) ≤
      C * (Real.exp (-a * (z.1 / σ_X) ^ 2) * Real.exp (-a * (z.2 / σ_Y) ^ 2)) :=
    (div_le_div_of_nonneg_left (by rw [bivarGaussDensity_def]; positivity)
      (by positivity) hden).trans
      ((div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
        (by dsimp [C]; field_simp [hc_pow.ne']))
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)) (by rw [bivarGaussDensity_def]; positivity))
    (hden_pos z).le), mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hdiv (mul_nonneg (Real.rpow_nonneg (abs_nonneg z.1) rX)
    (Real.rpow_nonneg (abs_nonneg z.2) rY))).trans_eq (by ring)

/-- All five bivariate Gaussian cross-tail integrabilities required for high-rate decoupling and
remainder bounds under `HasRegularCompandingTail`. -/
theorem integrable_bivarGauss_cross_tails {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    let f := bivarGaussDensity σ_X σ_Y ρ
    let lamX := gaussOptimalDensityX σ_X ρ
    let lamY := gaussOptimalDensityY σ_Y ρ
    Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 / (lamX p.1 * lamY p.2)) ∧
      Integrable (fun p : ℝ × ℝ ↦ |p.1 * p.2| * f p.1 p.2 / (lamX p.1 * lamY p.2)) ∧
      Integrable (fun p : ℝ × ℝ ↦ |p.2| * f p.1 p.2 / (lamX p.1 ^ 2 * lamY p.2)) ∧
      Integrable (fun p : ℝ × ℝ ↦ |p.1| * f p.1 p.2 / (lamX p.1 * lamY p.2 ^ 2)) ∧
      Integrable (fun p : ℝ × ℝ ↦
        (1 + |p.1| ^ ((1 : ℝ) / 2)) * (1 + |p.2| ^ ((1 : ℝ) / 2)) * f p.1 p.2 /
          (lamX p.1 ^ ((3 : ℝ) / 2) * lamY p.2 ^ ((3 : ℝ) / 2))) := by
  intro f lamX lamY; have h1ρ := one_sub_sq_pos hρ
  have hinv : 1 / 4 < 1 / (2 * (1 + |ρ|)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let δ : ℝ := 1 / (2 * (1 + |ρ|)) - 1 / 4; have hδ : 0 < δ := by dsimp [δ]; linarith
  let dom := integrable_bivarGauss_cross_tail_dom hσX hσY hρ
  have hsymm_q : ∀ (p q a : ℝ), a ≤ 1 / (2 * (1 + |ρ|)) - p / 6 →
      a ≤ 1 / (2 * (1 + |ρ|)) - q / 6 → ∀ u v : ℝ, a * (u ^ 2 + v ^ 2) ≤
      (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) - p * u ^ 2 / 6 - q * v ^ 2 / 6 :=
    fun p q a hp hq u v ↦ by
      linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg u),
        mul_le_mul_of_nonneg_right hq (sq_nonneg v), quad_form_symm_lower hρ u v,
        show a * (u ^ 2 + v ^ 2) = a * u ^ 2 + a * v ^ 2 by ring,
        show (1 / (2 * (1 + |ρ|)) - p / 6) * u ^ 2 + (1 / (2 * (1 + |ρ|)) - q / 6) * v ^ 2 =
          (u ^ 2 + v ^ 2) / (2 * (1 + |ρ|)) - p * u ^ 2 / 6 - q * v ^ 2 / 6 by ring]
  have h5 : ∀ rX rY : ℝ, 0 ≤ rX → 0 ≤ rY → Integrable (fun p : ℝ × ℝ ↦
      |p.1| ^ rX * |p.2| ^ rY * f p.1 p.2 /
        (lamX p.1 ^ ((3 : ℝ) / 2) * lamY p.2 ^ ((3 : ℝ) / 2))) :=
    fun rX rY hrX hrY ↦ dom ((3 : ℝ) / 2) ((3 : ℝ) / 2) rX rY δ (by norm_num) (by norm_num)
      hrX hrY hδ (hsymm_q ((3 : ℝ) / 2) ((3 : ℝ) / 2) δ (by dsimp [δ]; linarith)
      (by dsimp [δ]; linarith))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (dom 1 1 0 0 (1 / 12) zero_le_one zero_le_one le_rfl le_rfl (by norm_num)
      (hsymm_q 1 1 (1 / 12) (by linarith) (by linarith))).congr
      (Eventually.of_forall fun p ↦ by dsimp only [f, lamX, lamY]; simp)
  · exact (dom 1 1 1 1 (1 / 12) zero_le_one zero_le_one zero_le_one zero_le_one (by norm_num)
      (hsymm_q 1 1 (1 / 12) (by linarith) (by linarith))).congr
      (Eventually.of_forall fun p ↦ by dsimp only [f, lamX, lamY]; simp [abs_mul])
  · exact (dom 2 1 0 1 ((1 - ρ ^ 2) / 18) (by norm_num) zero_le_one le_rfl zero_le_one
      (by positivity) (fun u v ↦ by linarith [quad_form_asym_lower hρ u v])).congr
      (Eventually.of_forall fun p ↦ by
        dsimp only [f, lamX, lamY]; simp only [Real.rpow_zero, Real.rpow_one, one_mul,
          Real.rpow_two])
  · exact (dom 1 2 1 0 ((1 - ρ ^ 2) / 18) zero_le_one (by norm_num) zero_le_one le_rfl
      (by positivity) (fun u v ↦ by
        linarith [quad_form_asym_lower hρ v u, show u ^ 2 + v ^ 2 = v ^ 2 + u ^ 2 by ring,
          show (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) - 1 * u ^ 2 / 6 -
            2 * v ^ 2 / 6 = (v ^ 2 - 2 * ρ * v * u + u ^ 2) / (2 * (1 - ρ ^ 2)) -
            v ^ 2 / 3 - u ^ 2 / 6 by ring])).congr (Eventually.of_forall fun p ↦ by
        dsimp only [f, lamX, lamY]; simp only [Real.rpow_zero, Real.rpow_one, mul_one,
          Real.rpow_two])
  · exact ((((h5 0 0 le_rfl le_rfl).add (h5 (1 / 2) 0 (by norm_num) le_rfl)).add
      (h5 0 (1 / 2) le_rfl (by norm_num))).add (h5 (1 / 2) (1 / 2) (by norm_num)
      (by norm_num))).congr (Eventually.of_forall fun p ↦ by
        dsimp only [Pi.add_apply]; simp only [Real.rpow_zero, one_mul, mul_one]; ring)

/-- All real polynomial moments `|x|^r` and `|y|^r` (`0 ≤ r`) are integrable against
`bivarGaussDensity σ_X σ_Y ρ` on `ℝ × ℝ` (in particular yielding finite `(4 + ε)` moments). -/
theorem integrable_rpow_bivarGauss {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ r * bivarGaussDensity σ_X σ_Y ρ p.1 p.2) ∧
      Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ r * bivarGaussDensity σ_X σ_Y ρ p.1 p.2) := by
  have hquad : ∀ u v : ℝ, (1 / (2 * (1 + |ρ|))) * (u ^ 2 + v ^ 2) ≤
      (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2)) - 0 * u ^ 2 / 6 - 0 * v ^ 2 / 6 :=
    fun u v ↦ by
      linarith [quad_form_symm_lower hρ u v,
        show (1 / (2 * (1 + |ρ|))) * (u ^ 2 + v ^ 2) = (u ^ 2 + v ^ 2) / (2 * (1 + |ρ|)) by ring]
  refine ⟨(integrable_bivarGauss_cross_tail_dom hσX hσY hρ 0 0 r 0 (1 / (2 * (1 + |ρ|)))
    le_rfl le_rfl hr le_rfl (by positivity) hquad).congr (Eventually.of_forall fun p ↦ by simp),
    (integrable_bivarGauss_cross_tail_dom hσX hσY hρ 0 0 0 r (1 / (2 * (1 + |ρ|)))
    le_rfl le_rfl le_rfl hr (by positivity) hquad).congr (Eventually.of_forall fun p ↦ by simp)⟩

private lemma bivarGaussDensity_integrable {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    Integrable (fun p : ℝ × ℝ ↦ bivarGaussDensity σ_X σ_Y ρ p.1 p.2) :=
  (integrable_rpow_bivarGauss hσX hσY hρ le_rfl).1.congr
    (Eventually.of_forall fun p ↦ by simp only [Real.rpow_zero, one_mul])

/-- The joint bivariate Gaussian density `bivarGaussDensity σ_X σ_Y ρ` integrates to `1`. -/
theorem integral_bivarGaussDensity_eq_one {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    (∫ p : ℝ × ℝ, bivarGaussDensity σ_X σ_Y ρ p.1 p.2) = 1 := by
  change (∫ p : ℝ × ℝ, bivarGaussDensity σ_X σ_Y ρ p.1 p.2 ∂(volume.prod volume)) = 1
  rw [integral_prod _ (bivarGaussDensity_integrable hσX hσY hρ)]
  simp_rw [integral_bivarGaussDensity_right hσX hσY hρ]
  exact integral_gaussDensity_eq_one 0 hσX

/-- Joint bivariate Gaussian probability measure on `ℝ × ℝ`. -/
@[expose] def bivarGaussMeasure (σ_X σ_Y ρ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivarGaussDensity σ_X σ_Y ρ p.1 p.2)

/-- Defining formula for `bivarGaussMeasure`. -/
theorem bivarGaussMeasure_def (σ_X σ_Y ρ : ℝ) :
    bivarGaussMeasure σ_X σ_Y ρ =
      volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivarGaussDensity σ_X σ_Y ρ p.1 p.2) :=
  rfl

/-- `bivarGaussMeasure σ_X σ_Y ρ` is a probability measure for `0 < σ_X`, `0 < σ_Y`, `|ρ| < 1`. -/
theorem isProbabilityMeasure_bivarGaussMeasure {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    IsProbabilityMeasure (bivarGaussMeasure σ_X σ_Y ρ) := by
  refine ⟨?_⟩
  rw [bivarGaussMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (bivarGaussDensity_integrable hσX hσY hρ)
      (ae_of_all _ fun p ↦ by
        change 0 ≤ bivarGaussDensity σ_X σ_Y ρ p.1 p.2; rw [bivarGaussDensity_def]; positivity),
    integral_bivarGaussDensity_eq_one hσX hσY hρ, ENNReal.ofReal_one]

/-- Canonical product-space `IsPairIIDModel` witness for `bivarGaussDensity σ_X σ_Y ρ`. -/
theorem isPairIIDModel_bivarGauss (m n : ℕ) {k : ℕ} (hk : 0 < k)
    {σ_X σ_Y ρ : ℝ} (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    IsPairIIDModel
      (Measure.pi fun _ : Fin k ↦ bivarGaussMeasure σ_X σ_Y ρ)
      (fun ω ↦ Matrix.of fun (_i : Fin m) (ℓ : Fin k) ↦ (ω ℓ).1)
      (fun ω ↦ Matrix.of fun (ℓ : Fin k) (_j : Fin n) ↦ (ω ℓ).2)
      (fun ℓ ω ↦ (ω ℓ).1) (fun ℓ ω ↦ (ω ℓ).2)
      (fun ω ↦ (ω ⟨0, hk⟩).1) (fun ω ↦ (ω ⟨0, hk⟩).2) := by
  let instProb := isProbabilityMeasure_bivarGaussMeasure hσX hσY hρ
  let μ : Measure (Fin k → ℝ × ℝ) := Measure.pi fun _ : Fin k ↦ bivarGaussMeasure σ_X σ_Y ρ
  obtain ⟨hr1, hr2⟩ := integrable_rpow_bivarGauss hσX hσY hρ (by norm_num : (0 : ℝ) ≤ (4 : ℝ) + 1)
  have hmp := measurePreserving_eval (fun _ : Fin k ↦ bivarGaussMeasure σ_X σ_Y ρ) ⟨0, hk⟩
  have mk_int : ∀ {g : ℝ × ℝ → ℝ},
      Integrable (fun p ↦ g p * bivarGaussDensity σ_X σ_Y ρ p.1 p.2) volume →
      Integrable g (bivarGaussMeasure σ_X σ_Y ρ) := fun hg ↦
    (bivarGaussMeasure_def σ_X σ_Y ρ).symm ▸
      (TauCeti.Probability.integrable_withDensity_ofReal_iff
        (by simp_rw [bivarGaussDensity_def]; fun_prop)
        (ae_of_all _ fun p ↦ by rw [bivarGaussDensity_def]; positivity)).mpr
        (hg.congr (Eventually.of_forall fun p ↦ by simp [smul_eq_mul, mul_comm]))
  exact isPairIIDModel_of_replicatedPairs μ m n (fun ℓ ω ↦ (ω ℓ).1) (fun ℓ ω ↦ (ω ℓ).2)
    (fun ω ↦ (ω ⟨0, hk⟩).1) (fun ω ↦ (ω ⟨0, hk⟩).2)
    (fun ℓ ↦ (measurable_fst.comp (measurable_pi_apply ℓ)).aemeasurable)
    (fun ℓ ↦ (measurable_snd.comp (measurable_pi_apply ℓ)).aemeasurable)
    (fun ℓ ↦ ⟨(measurable_pi_apply ℓ).aemeasurable,
      (measurable_pi_apply (⟨0, hk⟩ : Fin k)).aemeasurable, by
        rw [(measurePreserving_eval (fun _ : Fin k ↦ bivarGaussMeasure σ_X σ_Y ρ) ℓ).map_eq,
          hmp.map_eq]⟩)
    (iIndepFun_pi (μ := fun _ : Fin k ↦ bivarGaussMeasure σ_X σ_Y ρ) fun _ ↦
      measurable_id.aemeasurable)
    ⟨1, one_pos, hmp.integrable_comp_of_integrable (mk_int hr1),
      hmp.integrable_comp_of_integrable (mk_int hr2)⟩

/-! ### Part 4: High-Rate Regularity and End-to-End Gaussian MSE Asymptotics -/

private lemma condMeanYGivenX_bivarGauss {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (x : ℝ) :
    condMeanYGivenX (bivarGaussDensity σ_X σ_Y ρ) x = ρ * (σ_Y / σ_X) * x := by
  have hm := marginalX_mul_condMeanYGivenX (bivarGaussDensity σ_X σ_Y ρ) x
    (marginalX_bivarGauss_ne_zero hσX hσY hρ x)
  rw [integral_mul_bivarGaussDensity_right hσX hσY hρ x,
    marginalX_def, integral_bivarGaussDensity_right hσX hσY hρ x] at hm
  exact mul_left_cancel₀ (gaussDensity_pos 0 hσX x).ne' hm

private lemma condMeanXGivenY_bivarGauss {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) (y : ℝ) :
    condMeanXGivenY (bivarGaussDensity σ_X σ_Y ρ) y = ρ * (σ_X / σ_Y) * y := by
  have heq : condMeanXGivenY (bivarGaussDensity σ_X σ_Y ρ) y =
      condMeanYGivenX (bivarGaussDensity σ_Y σ_X ρ) y := by
    simp_rw [condMeanXGivenY_def, marginalY_def, condMeanYGivenX_def, marginalX_def,
      bivarGaussDensity_symm σ_X σ_Y ρ]
  rw [heq, condMeanYGivenX_bivarGauss hσY hσX hρ y]

private lemma integrable_bivarGauss_cubeRootX {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    Integrable (fun x : ℝ ↦
      (marginalX (bivarGaussDensity σ_X σ_Y ρ) x *
        condSecondMomentX (bivarGaussDensity σ_X σ_Y ρ) x) ^ ((1 : ℝ) / 3)) := by
  let b : ℝ := 1 / (6 * σ_X ^ 2)
  let c0 : ℝ := (1 / (Real.sqrt (2 * Real.pi) * σ_X)) ^ ((1 : ℝ) / 3)
  let c1 : ℝ := 1 + σ_Y ^ 2 * (1 - ρ ^ 2)
  let c2 : ℝ := ρ ^ 2 * (σ_Y ^ 2 / σ_X ^ 2)
  have h1ρ := one_sub_sq_pos hρ
  have hdom : Integrable (fun x : ℝ ↦
      (c0 * c1) * (|x| ^ (0 : ℝ) * Real.exp (-b * x ^ 2)) +
        (c0 * c2) * (|x| ^ (2 : ℝ) * Real.exp (-b * x ^ 2))) :=
    ((integrable_abs_rpow_mul_exp_neg_mul_sq (by positivity) le_rfl).const_mul _).add
      ((integrable_abs_rpow_mul_exp_neg_mul_sq (by positivity) (by norm_num)).const_mul _)
  have hcont : Continuous fun x : ℝ ↦
      (marginalX (bivarGaussDensity σ_X σ_Y ρ) x *
        condSecondMomentX (bivarGaussDensity σ_X σ_Y ρ) x) ^ ((1 : ℝ) / 3) := by
    have heq : (fun x : ℝ ↦
        (marginalX (bivarGaussDensity σ_X σ_Y ρ) x *
          condSecondMomentX (bivarGaussDensity σ_X σ_Y ρ) x) ^ ((1 : ℝ) / 3)) =
        fun x : ℝ ↦ (gaussDensity 0 σ_X x * gaussCondSecondMomentX σ_X σ_Y ρ x) ^ ((1 : ℝ) / 3) :=
      funext fun x ↦ by
        rw [condSecondMomentX_def, marginalX_def, condSecondMomentX_bivarGauss hσX hσY hρ x,
          integral_bivarGaussDensity_right hσX hσY hρ x]
    rw [heq]
    have hg_eq : (fun x : ℝ ↦
        (gaussDensity 0 σ_X x * gaussCondSecondMomentX σ_X σ_Y ρ x) ^ ((1 : ℝ) / 3)) =
        fun x : ℝ ↦ ((1 / (Real.sqrt (2 * Real.pi) * σ_X) *
          Real.exp (-(x - 0) ^ 2 / (2 * σ_X ^ 2))) *
          (σ_Y ^ 2 * (1 - ρ ^ 2) + ρ ^ 2 * (σ_Y ^ 2 / σ_X ^ 2) * x ^ 2)) ^ ((1 : ℝ) / 3) :=
      funext fun x ↦ by rw [gaussDensity_def, gaussCondSecondMomentX_def]
    rw [hg_eq]; fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [condSecondMomentX_def, marginalX_def, condSecondMomentX_bivarGauss hσX hσY hρ x,
    integral_bivarGaussDensity_right hσX hσY hρ x]
  have hw0 : 0 ≤ gaussCondSecondMomentX σ_X σ_Y ρ x := by
    rw [gaussCondSecondMomentX_def]; positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (gaussDensity_pos 0 hσX x).le hw0) _),
    Real.mul_rpow (gaussDensity_pos 0 hσX x).le hw0]
  have hg : (gaussDensity 0 σ_X x) ^ ((1 : ℝ) / 3) = c0 * Real.exp (-b * x ^ 2) := by
    rw [gaussDensity_def, sub_zero,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    dsimp [c0, b]; congr 2; ring
  have hw_le : (gaussCondSecondMomentX σ_X σ_Y ρ x) ^ ((1 : ℝ) / 3) ≤
      1 + gaussCondSecondMomentX σ_X σ_Y ρ x := by
    rcases le_or_gt (gaussCondSecondMomentX σ_X σ_Y ρ x) 1 with hle | hgt
    · linarith [Real.rpow_le_one hw0 hle (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    · exact (Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num : (1 : ℝ) / 3 ≤ 1)).trans
        (by simp)
  rw [hg]
  have h1 : c0 * Real.exp (-b * x ^ 2) *
      (gaussCondSecondMomentX σ_X σ_Y ρ x) ^ ((1 : ℝ) / 3) ≤
      c0 * Real.exp (-b * x ^ 2) * (1 + gaussCondSecondMomentX σ_X σ_Y ρ x) :=
    mul_le_mul_of_nonneg_left hw_le (by positivity)
  refine h1.trans_eq ?_
  rw [gaussCondSecondMomentX_def]
  dsimp [c1, c2]; simp only [Real.rpow_zero, Real.rpow_two, sq_abs]; ring

/-- The correlated bivariate Gaussian density `bivarGaussDensity σ_X σ_Y ρ` satisfies all
high-rate regularity conditions of `IsHighRateRegularJointDensity` for `0 < σ_X`, `0 < σ_Y`,
and `|ρ| < 1`. -/
theorem isHighRateRegularJointDensity_bivarGauss {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    IsHighRateRegularJointDensity (bivarGaussDensity σ_X σ_Y ρ) where
  nonneg x y := by rw [bivarGaussDensity_def]; positivity
  contDiff_joint := by
    have heq : Function.uncurry (bivarGaussDensity σ_X σ_Y ρ) = fun p : ℝ × ℝ ↦
        (1 / (2 * Real.pi * σ_X * σ_Y * Real.sqrt (1 - ρ ^ 2))) *
          Real.exp (-((p.1 / σ_X) ^ 2 - 2 * ρ * (p.1 / σ_X) * (p.2 / σ_Y) + (p.2 / σ_Y) ^ 2) /
            (2 * (1 - ρ ^ 2))) :=
      funext fun p ↦ by rw [Function.uncurry_apply_pair, bivarGaussDensity_def]
    rw [heq]; fun_prop
  continuous_marginalX := by
    have heq : marginalX (bivarGaussDensity σ_X σ_Y ρ) = fun x : ℝ ↦
        1 / (Real.sqrt (2 * Real.pi) * σ_X) * Real.exp (-(x - 0) ^ 2 / (2 * σ_X ^ 2)) :=
      funext fun x ↦ by
        rw [marginalX_def, integral_bivarGaussDensity_right hσX hσY hρ x, gaussDensity_def]
    rw [heq]; fun_prop
  continuous_marginalY := by
    have heq : marginalY (bivarGaussDensity σ_X σ_Y ρ) = fun y : ℝ ↦
        1 / (Real.sqrt (2 * Real.pi) * σ_Y) * Real.exp (-(y - 0) ^ 2 / (2 * σ_Y ^ 2)) :=
      funext fun y ↦ by
        rw [marginalY_def]; simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ]
        rw [integral_bivarGaussDensity_right hσY hσX hρ y, gaussDensity_def]
    rw [heq]; fun_prop
  continuous_condSecondMomentX := by
    have heq : condSecondMomentX (bivarGaussDensity σ_X σ_Y ρ) = fun x : ℝ ↦
        σ_Y ^ 2 * (1 - ρ ^ 2) + ρ ^ 2 * (σ_Y ^ 2 / σ_X ^ 2) * x ^ 2 :=
      funext fun x ↦ by
        rw [condSecondMomentX_def, marginalX_def,
          condSecondMomentX_bivarGauss hσX hσY hρ x, gaussCondSecondMomentX_def]
    rw [heq]; fun_prop
  continuous_condSecondMomentY := by
    have heq : condSecondMomentY (bivarGaussDensity σ_X σ_Y ρ) = fun y : ℝ ↦
        σ_X ^ 2 * (1 - ρ ^ 2) + ρ ^ 2 * (σ_X ^ 2 / σ_Y ^ 2) * y ^ 2 :=
      funext fun y ↦ by
        rw [condSecondMomentY_def, marginalY_def]
        simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ]
        rw [condSecondMomentX_bivarGauss hσY hσX hρ y, gaussCondSecondMomentX_def]
    rw [heq]; fun_prop
  marginalX_pos x := by
    rw [marginalX_def, integral_bivarGaussDensity_right hσX hσY hρ x]
    exact gaussDensity_pos 0 hσX x
  marginalY_pos y := by
    rw [marginalY_def]; simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ]
    rw [integral_bivarGaussDensity_right hσY hσX hρ y]
    exact gaussDensity_pos 0 hσY y
  condSecondMomentX_pos x := by
    rw [condSecondMomentX_def, marginalX_def, condSecondMomentX_bivarGauss hσX hσY hρ x,
      gaussCondSecondMomentX_def]
    have := one_sub_sq_pos hρ; positivity
  condSecondMomentY_pos y := by
    rw [condSecondMomentY_def, marginalY_def]; simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ]
    rw [condSecondMomentX_bivarGauss hσY hσX hρ y, gaussCondSecondMomentX_def]
    have := one_sub_sq_pos hρ; positivity
  integrable_cubeRootX := integrable_bivarGauss_cubeRootX hσX hσY hρ
  integrable_cubeRootY := by
    have heq : (fun y : ℝ ↦ (marginalY (bivarGaussDensity σ_X σ_Y ρ) y *
        condSecondMomentY (bivarGaussDensity σ_X σ_Y ρ) y) ^ ((1 : ℝ) / 3)) =
        fun y : ℝ ↦ (marginalX (bivarGaussDensity σ_Y σ_X ρ) y *
          condSecondMomentX (bivarGaussDensity σ_Y σ_X ρ) y) ^ ((1 : ℝ) / 3) := funext fun y ↦ by
      simp_rw [marginalY_def, condSecondMomentY_def, marginalY_def, marginalX_def,
        condSecondMomentX_def, marginalX_def, bivarGaussDensity_symm σ_X σ_Y ρ]
    rw [heq]; exact integrable_bivarGauss_cubeRootX hσY hσX hρ
  contDiff_condMeanYGivenX := by
    have heq : condMeanYGivenX (bivarGaussDensity σ_X σ_Y ρ) =
        fun x : ℝ ↦ ρ * (σ_Y / σ_X) * x :=
      funext (condMeanYGivenX_bivarGauss hσX hσY hρ)
    rw [heq]; fun_prop
  contDiff_condMeanXGivenY := by
    have heq : condMeanXGivenY (bivarGaussDensity σ_X σ_Y ρ) =
        fun y : ℝ ↦ ρ * (σ_X / σ_Y) * y :=
      funext (condMeanXGivenY_bivarGauss hσX hσY hρ)
    rw [heq]; fun_prop
  contDiff_weightedMeanX := by
    have heq : (fun x : ℝ ↦ marginalX (bivarGaussDensity σ_X σ_Y ρ) x *
        condMeanYGivenX (bivarGaussDensity σ_X σ_Y ρ) x) =
        fun x : ℝ ↦ (1 / (Real.sqrt (2 * Real.pi) * σ_X) *
          Real.exp (-(x - 0) ^ 2 / (2 * σ_X ^ 2))) * (ρ * (σ_Y / σ_X) * x) :=
      funext fun x ↦ by
        rw [marginalX_def, integral_bivarGaussDensity_right hσX hσY hρ x,
          condMeanYGivenX_bivarGauss hσX hσY hρ x, gaussDensity_def]
    rw [heq]; fun_prop
  contDiff_weightedMeanY := by
    have heq : (fun y : ℝ ↦ marginalY (bivarGaussDensity σ_X σ_Y ρ) y *
        condMeanXGivenY (bivarGaussDensity σ_X σ_Y ρ) y) =
        fun y : ℝ ↦ (1 / (Real.sqrt (2 * Real.pi) * σ_Y) *
          Real.exp (-(y - 0) ^ 2 / (2 * σ_Y ^ 2))) * (ρ * (σ_X / σ_Y) * y) :=
      funext fun y ↦ by
        rw [marginalY_def]; simp_rw [bivarGaussDensity_symm σ_X σ_Y ρ]
        rw [integral_bivarGaussDensity_right hσY hσX hρ y,
          condMeanXGivenY_bivarGauss hσX hσY hρ y, gaussDensity_def]
    rw [heq]; fun_prop

/-- The pair of closed-form Gaussian optimal point densities
`(gaussOptimalDensityX σ_X ρ, gaussOptimalDensityY σ_Y ρ)` satisfies `IsCompandingRegularPair`
relative to `bivarGaussDensity σ_X σ_Y ρ` for `0 < σ_X`, `0 < σ_Y`, and `|ρ| < 1`. -/
theorem isCompandingRegularPair_bivarGauss {σ_X σ_Y ρ : ℝ}
    (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    IsCompandingRegularPair (bivarGaussDensity σ_X σ_Y ρ)
      (gaussOptimalDensityX σ_X ρ) (gaussOptimalDensityY σ_Y ρ) where
  isPointDensity_X := isPointDensity_gaussOptimalDensityX hσX hρ
  isPointDensity_Y := isPointDensity_gaussOptimalDensityY hσY hρ
  hasRegularTail_X := hasRegularCompandingTail_gaussOptimalDensityX hσX hρ
  hasRegularTail_Y := hasRegularCompandingTail_gaussOptimalDensityY hσY hρ
  integrable_sq_X := (integrable_pow_mul_gaussOptimalDensityX hσX hρ 2).congr
    (Eventually.of_forall fun x ↦ by dsimp only; rw [sq_abs, mul_comm])
  integrable_sq_Y := (integrable_pow_mul_gaussOptimalDensityX hσY hρ 2).congr
    (Eventually.of_forall fun y ↦ by
      dsimp only; rw [gaussOptimalDensityY_def, sq_abs, mul_comm])
  integrable_firstMomentX_div := (integrable_bivarGauss_firstMoment_div hσX hσY hρ).1
  integrable_firstMomentY_div := (integrable_bivarGauss_firstMoment_div hσX hσY hρ).2
  integrable_cross_div := (integrable_bivarGauss_cross_tails hσX hσY hρ).1
  integrable_xy_cross_div := (integrable_bivarGauss_cross_tails hσX hσY hρ).2.1
  integrable_y_asym_div := (integrable_bivarGauss_cross_tails hσX hσY hρ).2.2.1
  integrable_x_asym_div := (integrable_bivarGauss_cross_tails hσX hσY hρ).2.2.2.1
  integrable_interp_div := (integrable_bivarGauss_cross_tails hσX hσY hρ).2.2.2.2.congr
    (Eventually.of_forall fun p ↦ by dsimp only; ring)

/-- End-to-end high-rate matrix multiplication MSE expansion on the canonical correlated
bivariate Gaussian product model using the closed-form optimal companding point densities
`gaussOptimalDensityX σ_X ρ` and `gaussOptimalDensityY σ_Y ρ`. -/
theorem matMulMSE_optimalCompanding_tendsto_bivarGauss (m n : ℕ) {k : ℕ} (hk : 0 < k)
    {σ_X σ_Y ρ : ℝ} (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    let μ : Measure (Fin k → ℝ × ℝ) := Measure.pi fun _ : Fin k ↦ bivarGaussMeasure σ_X σ_Y ρ
    let A : (Fin k → ℝ × ℝ) → Matrix (Fin m) (Fin k) ℝ :=
      fun ω ↦ Matrix.of fun (_i : Fin m) (ℓ : Fin k) ↦ (ω ℓ).1
    let B : (Fin k → ℝ × ℝ) → Matrix (Fin k) (Fin n) ℝ :=
      fun ω ↦ Matrix.of fun (ℓ : Fin k) (_j : Fin n) ↦ (ω ℓ).2
    let C_G : ℝ := ((m : ℝ) * (k : ℝ) * (n : ℝ) * σ_X ^ 2 * σ_Y ^ 2 /
      (12 * Real.sqrt (2 * Real.pi))) * gaussNormalizerJ ρ ^ 3
    Tendsto (fun K : ℕ × ℕ ↦
      (matMulMSE μ (compandingQuantizer (gaussOptimalDensityX σ_X ρ) K.1)
          (compandingQuantizer (gaussOptimalDensityY σ_Y ρ) K.2) A B -
        C_G * (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  intro μ A B C_G
  let instProb := isProbabilityMeasure_bivarGaussMeasure hσX hσY hρ
  have hoptX : optimalDensityX (bivarGaussDensity σ_X σ_Y ρ) = gaussOptimalDensityX σ_X ρ :=
    funext fun x ↦ by
      rw [optimalDensityX_def, integralConstX_def]
      simp_rw [condSecondMomentX_def, marginalX_def]
      exact thm_closedform_density_X hσX hσY hρ x
  have hoptY : optimalDensityY (bivarGaussDensity σ_X σ_Y ρ) = gaussOptimalDensityY σ_Y ρ :=
    funext fun y ↦ by
      rw [optimalDensityY_def, integralConstY_def]
      simp_rw [condSecondMomentY_def, marginalY_def]
      exact thm_closedform_density_Y hσX hσY hρ y
  have hLaw : HasLaw (fun ω : Fin k → ℝ × ℝ ↦ ((ω ⟨0, hk⟩).1, (ω ⟨0, hk⟩).2))
      (volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivarGaussDensity σ_X σ_Y ρ p.1 p.2)) μ :=
    ⟨(measurable_pi_apply (⟨0, hk⟩ : Fin k)).aemeasurable,
      ((measurePreserving_eval (fun _ : Fin k ↦ bivarGaussMeasure σ_X σ_Y ρ) ⟨0, hk⟩).map_eq).trans
        (bivarGaussMeasure_def σ_X σ_Y ρ)⟩
  have hmain := matMulMSE_optimalCompanding_tendsto μ A B
    (fun ℓ ω ↦ (ω ℓ).1) (fun ℓ ω ↦ (ω ℓ).2)
    (fun ω ↦ (ω ⟨0, hk⟩).1) (fun ω ↦ (ω ⟨0, hk⟩).2)
    (bivarGaussDensity σ_X σ_Y ρ)
    (isPairIIDModel_bivarGauss m n hk hσX hσY hρ) hLaw
    (isHighRateRegularJointDensity_bivarGauss hσX hσY hρ)
    (hoptX ▸ hoptY ▸ isCompandingRegularPair_bivarGauss hσX hσY hρ)
  have hconst : (m : ℝ) * (n : ℝ) * (k : ℝ) *
      ((integralConstX (bivarGaussDensity σ_X σ_Y ρ)) ^ 3 / 12 +
        (integralConstY (bivarGaussDensity σ_X σ_Y ρ)) ^ 3 / 12) = 2 * C_G := by
    have hcor := cor_gaussian_constant m k n hσX hσY hρ
    dsimp at hcor
    rw [integralConstX_def, integralConstY_def]
    simp_rw [condSecondMomentX_def, marginalX_def, condSecondMomentY_def, marginalY_def]
    rw [hcor]
    dsimp [C_G]; ring
  have hIXY : (integralConstX (bivarGaussDensity σ_X σ_Y ρ)) ^ 3 =
      (integralConstY (bivarGaussDensity σ_X σ_Y ρ)) ^ 3 := by
    rw [integralConstX_def, integralConstY_def]
    simp_rw [condSecondMomentX_def, marginalX_def, condSecondMomentY_def, marginalY_def]
    rw [integral_rpow_one_third_bivarGauss_X hσX hσY hρ,
      integral_rpow_one_third_bivarGauss_Y hσX hσY hρ]
  refine hmain.congr fun K ↦ ?_
  rw [hoptX, hoptY]
  congr 2
  linear_combination (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) / 2 * hconst +
    ((m : ℝ) * (n : ℝ) * (k : ℝ) / 24 *
      (1 / (K.1 : ℝ) ^ 2 - 1 / (K.2 : ℝ) ^ 2)) * hIXY

/-- Equal-rate specialization (`K_X = K_Y = K`, Corollary 3 `\label{cor:gaussian_constant}`):
`K^2 * matMulMSE μ Q_X* Q_Y* A B → ((m * k * n * σ_X^2 * σ_Y^2) / (6 * √(2π))) * J(ρ)^3`
as `K → ∞`. -/
theorem cor_gaussian_equalRate_matMulMSE_tendsto (m n : ℕ) {k : ℕ} (hk : 0 < k)
    {σ_X σ_Y ρ : ℝ} (hσX : 0 < σ_X) (hσY : 0 < σ_Y) (hρ : |ρ| < 1) :
    let μ : Measure (Fin k → ℝ × ℝ) := Measure.pi fun _ : Fin k ↦ bivarGaussMeasure σ_X σ_Y ρ
    let A : (Fin k → ℝ × ℝ) → Matrix (Fin m) (Fin k) ℝ :=
      fun ω ↦ Matrix.of fun (_i : Fin m) (ℓ : Fin k) ↦ (ω ℓ).1
    let B : (Fin k → ℝ × ℝ) → Matrix (Fin k) (Fin n) ℝ :=
      fun ω ↦ Matrix.of fun (ℓ : Fin k) (_j : Fin n) ↦ (ω ℓ).2
    Tendsto (fun K : ℕ ↦
      (K : ℝ) ^ 2 * matMulMSE μ (compandingQuantizer (gaussOptimalDensityX σ_X ρ) K)
        (compandingQuantizer (gaussOptimalDensityY σ_Y ρ) K) A B) atTop
      (𝓝 (((m : ℝ) * (k : ℝ) * (n : ℝ) * σ_X ^ 2 * σ_Y ^ 2 /
        (6 * Real.sqrt (2 * Real.pi))) * gaussNormalizerJ ρ ^ 3)) := by
  intro μ A B
  let C_G : ℝ := ((m : ℝ) * (k : ℝ) * (n : ℝ) * σ_X ^ 2 * σ_Y ^ 2 /
    (12 * Real.sqrt (2 * Real.pi))) * gaussNormalizerJ ρ ^ 3
  have hdiag : Tendsto (fun K : ℕ ↦ (K, K)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_id
  have h1 := ((matMulMSE_optimalCompanding_tendsto_bivarGauss m n hk hσX hσY hρ).comp
    hdiag).const_mul 2
  rw [mul_zero] at h1
  have h2 := h1.add_const (2 * C_G)
  rw [zero_add] at h2
  have hlim : 2 * C_G = ((m : ℝ) * (k : ℝ) * (n : ℝ) * σ_X ^ 2 * σ_Y ^ 2 /
      (6 * Real.sqrt (2 * Real.pi))) * gaussNormalizerJ ρ ^ 3 := by
    dsimp [C_G]; ring
  rw [hlim] at h2
  refine h2.congr' ((eventually_ge_atTop 1).mono fun K hK ↦ ?_)
  dsimp only [Function.comp_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hK2 : (K : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hK2]
  ring

end Papers.arxiv_2603_19559
