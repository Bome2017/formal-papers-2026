module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent
   Metasurfaces", arXiv:2602.20983 (v1), https://arxiv.org/abs/2602.20983. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2602_20983.Defs

import PaperLib.Probability.Moments.ProperComplexQuadratic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Papers.arxiv_2602_20983.ChannelEstimation
import Papers.arxiv_2602_20983.SpectralEfficiency
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Non-Linear Energy Harvesting Analysis and Proposition 2 RF Energy Bounds

Non-linear energy harvesting (NLEH) monotonicity, saturation bounds, low-power convexity and
saturation concavity (Remark 4 Jensen bounds), fourth-order proper complex Gaussian moments, exact
`N = 1` and universal arbitrary-`N` (`N ≥ 1`) Proposition 2 (`\label{Theorem:RF:MRT}`) derivations
under the unprojected MRT (`B_m = I_N`, equivalently `K_I = 0` via `irNullProjection_zero_ir` and
`pmrtPrecoder_zero_ir`, or the paper's Appendix C `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N`
approximation), and passive-SIM genuine-carrier counterexamples for Section III-B and Appendix C of
`arXiv:2602.20983v1`, proved under standard Lean axioms.

In particular, `counterexample_prop2_pmrt_N1_zero_projection` demonstrates at `N = 1, K_I = 1,
K_E = 1` that for every full-rank IR channel estimate `GhatI` (`GhatI 0 0 ≠ 0`),
`irNullProjection GhatI = 0` and `pmrtPrecoder alpha GhatI GhatE 0 = 0`, so true projected PMRT
delivers zero RF signal energy whereas `averageRfEnergy` on a genuine passive SIM is strictly
positive. Complementing `ChannelEstimation.lean:counterexample_irNullProjection_ne_one`
(`\mathbb{E}\{\mathbf{B}_m\} \neq \mathbf{I}_N` at finite `N`), this confirms that Proposition 2
is exact at `N = 1` only in the unprojected MRT (`B_m = I_N` / `K_I = 0`) model, not for
projected PMRT when `K_I ≥ 1`.

## Source correspondence

* `arXiv:2602.20983v1`, Section III-B (`\label{eq:NLEH:av}`, `\label{eq:El_average}`, Remark 4,
  Proposition 2 `\label{Theorem:RF:MRT}`, `\label{eq:El_average:PMRT}`).
* `arXiv:2602.20983v1`, Appendix C (`\label{appendix:C}`, `\label{eq:Exgmjwemj}`,
  `\label{eq:Exgmjwemjp1}`, `\label{eq:Exgmjwemjp2}`, `\label{eq:thirdExp}`).
-/

public section
namespace Papers.arxiv_2602_20983
open MeasureTheory TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix ComplexConjugate Matrix.Norms.L2Operator

/-! ### 1. NLEH Logistic Properties, Convexity/Concavity, and Remark 4 Jensen Bounds -/

/-- Zero-input calibration constant satisfies `0 < nlehOmega xi chi < 1` for all parameters. -/
theorem nlehOmega_pos_lt_one (xi chi : ℝ) : 0 < nlehOmega xi chi ∧ nlehOmega xi chi < 1 := by
  rw [nlehOmega_apply]; have := Real.exp_pos (xi * chi)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Zero input RF power yields zero calibrated harvested energy. -/
theorem nlehHarvestedEnergy_zero (phi xi chi : ℝ) :
    nlehHarvestedEnergy phi xi chi 0 = 0 := by
  rw [nlehHarvestedEnergy_apply, nlehLogistic_apply, nlehOmega_apply,
    show -xi * (0 - chi) = xi * chi by ring, div_eq_mul_inv, div_eq_mul_inv, sub_self, zero_mul]

/-- Strict monotonicity of calibrated `nlehHarvestedEnergy phi xi chi` for `0 < phi, 0 < xi`. -/
theorem nlehHarvestedEnergy_strictMono {phi xi : ℝ} (chi : ℝ) (hphi : 0 < phi) (hxi : 0 < xi) :
    StrictMono (nlehHarvestedEnergy phi xi chi) := fun x y hxy ↦ by
  rw [nlehHarvestedEnergy_apply, nlehHarvestedEnergy_apply, nlehLogistic_apply, nlehLogistic_apply]
  exact div_lt_div_of_pos_right (sub_lt_sub_right (div_lt_div_of_pos_left hphi (by positivity)
    (by linarith [Real.exp_lt_exp.mpr (by nlinarith : -xi * (y - chi) < -xi * (x - chi))])) _)
    (sub_pos.mpr (nlehOmega_pos_lt_one xi chi).2)

/-- Nonnegativity and strict saturation cap `0 ≤ nlehHarvestedEnergy phi xi chi q < phi`. -/
theorem nlehHarvestedEnergy_bounds {phi xi : ℝ} (chi : ℝ) (hphi : 0 < phi) (hxi : 0 < xi)
    {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ nlehHarvestedEnergy phi xi chi q ∧ nlehHarvestedEnergy phi xi chi q < phi := by
  refine ⟨by simpa only [nlehHarvestedEnergy_zero] using
    (nlehHarvestedEnergy_strictMono chi hphi hxi).monotone hq, ?_⟩
  rw [nlehHarvestedEnergy_apply, nlehLogistic_apply,
    div_lt_iff₀ (sub_pos.mpr (nlehOmega_pos_lt_one xi chi).2)]
  have hlt : phi / (1 + Real.exp (-xi * (q - chi))) < phi :=
    div_lt_self hphi (by linarith [Real.exp_pos (-xi * (q - chi))])
  linarith [nlehOmega_pos_lt_one xi chi]

private noncomputable def stdSigmoid (xi chi q : ℝ) : ℝ := (1 + Real.exp (-xi * (q - chi)))⁻¹

private lemma stdSigmoid_bounds (xi chi q : ℝ) :
    0 < stdSigmoid xi chi q ∧ stdSigmoid xi chi q < 1 :=
  ⟨by dsimp only [stdSigmoid]; positivity,
   inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-xi * (q - chi))])⟩

private lemma hasDerivAt_stdSigmoid (xi chi q : ℝ) :
    HasDerivAt (stdSigmoid xi chi) (xi * stdSigmoid xi chi q * (1 - stdSigmoid xi chi q)) q := by
  have harg : HasDerivAt (fun x : ℝ ↦ -xi * (x - chi)) (-xi) q := by
    simpa only [mul_one] using ((hasDerivAt_id' q).sub_const chi).const_mul (-xi)
  have hne : 1 + Real.exp (-xi * (q - chi)) ≠ 0 := by positivity
  refine ((harg.exp.const_add (1 : ℝ)).inv hne).congr_deriv ?_
  change -(Real.exp (-xi * (q - chi)) * -xi) / (1 + Real.exp (-xi * (q - chi))) ^ 2 =
    xi * (1 + Real.exp (-xi * (q - chi)))⁻¹ * (1 - (1 + Real.exp (-xi * (q - chi)))⁻¹)
  field_simp [hne]; ring

private lemma nlehLogistic_deriv2_and_diff (phi xi chi : ℝ) :
    Differentiable ℝ (nlehLogistic phi xi chi) ∧
      Differentiable ℝ (deriv (nlehLogistic phi xi chi)) ∧
      ∀ x, (deriv^[2] (nlehLogistic phi xi chi)) x =
        phi * (xi ^ 2 * stdSigmoid xi chi x * (1 - stdSigmoid xi chi x) *
          (1 - 2 * stdSigmoid xi chi x)) := by
  have hfn : nlehLogistic phi xi chi = fun q ↦ phi * stdSigmoid xi chi q :=
    funext fun q ↦ by rw [nlehLogistic_apply, div_eq_mul_inv]; rfl
  have hd2 (q : ℝ) : HasDerivAt (fun x ↦ xi * stdSigmoid xi chi x * (1 - stdSigmoid xi chi x))
      (xi ^ 2 * stdSigmoid xi chi q * (1 - stdSigmoid xi chi q) *
        (1 - 2 * stdSigmoid xi chi q)) q := by
    convert ((hasDerivAt_stdSigmoid xi chi q).const_mul xi).mul
      ((hasDerivAt_stdSigmoid xi chi q).const_sub (1 : ℝ)) using 1; ring
  have hd : deriv (nlehLogistic phi xi chi) =
      fun y ↦ phi * (xi * stdSigmoid xi chi y * (1 - stdSigmoid xi chi y)) :=
    funext fun y ↦ by rw [hfn]; exact ((hasDerivAt_stdSigmoid xi chi y).const_mul phi).deriv
  refine ⟨?_, ?_, ?_⟩
  · intro x; rw [hfn]; exact ((hasDerivAt_stdSigmoid xi chi x).const_mul phi).differentiableAt
  · intro x; rw [hd]; exact ((hd2 x).const_mul phi).differentiableAt
  · intro x
    change deriv (deriv (nlehLogistic phi xi chi)) x = _
    rw [hd]; exact ((hd2 x).const_mul phi).deriv

/-- Low-power convexity (Remark 4): `nlehLogistic phi xi chi` is convex on `Set.Iic chi`. -/
theorem convexOn_nlehLogistic_Iic {phi xi : ℝ} (chi : ℝ) (hphi : 0 ≤ phi) (hxi : 0 ≤ xi) :
    ConvexOn ℝ (Set.Iic chi) (nlehLogistic phi xi chi) := by
  obtain ⟨hd1, hd2, hd_eq⟩ := nlehLogistic_deriv2_and_diff phi xi chi
  refine convexOn_of_deriv2_nonneg' (convex_Iic chi) hd1.differentiableOn hd2.differentiableOn
    fun x hx ↦ ?_
  rw [hd_eq]
  have hexp : 1 ≤ Real.exp (-xi * (x - chi)) :=
    Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hxi) (sub_nonpos.mpr hx))
  have hs_le : stdSigmoid xi chi x ≤ 1 / 2 := by
    dsimp only [stdSigmoid]; rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  obtain ⟨hs0, hs1⟩ := stdSigmoid_bounds xi chi x
  exact mul_nonneg hphi (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg xi) hs0.le)
    (sub_nonneg.mpr hs1.le)) (by linarith))

/-- Saturation concavity (Remark 4): `nlehLogistic phi xi chi` is concave on `Set.Ici chi`. -/
theorem concaveOn_nlehLogistic_Ici {phi xi : ℝ} (chi : ℝ) (hphi : 0 ≤ phi) (hxi : 0 ≤ xi) :
    ConcaveOn ℝ (Set.Ici chi) (nlehLogistic phi xi chi) := by
  obtain ⟨hd1, hd2, hd_eq⟩ := nlehLogistic_deriv2_and_diff phi xi chi
  refine concaveOn_of_deriv2_nonpos' (convex_Ici chi) hd1.differentiableOn hd2.differentiableOn
    fun x hx ↦ ?_
  rw [hd_eq]
  have hexp : Real.exp (-xi * (x - chi)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hxi) (sub_nonneg.mpr hx))
  have hs_ge : 1 / 2 ≤ stdSigmoid xi chi x := by
    simpa only [stdSigmoid, one_div] using
      inv_anti₀ (by positivity) (by linarith : 1 + Real.exp (-xi * (x - chi)) ≤ 2)
  obtain ⟨hs0, hs1⟩ := stdSigmoid_bounds xi chi x
  exact mul_nonpos_of_nonneg_of_nonpos hphi (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (sq_nonneg xi) hs0.le) (sub_nonneg.mpr hs1.le)) (by linarith))

private lemma nlehHarvestedEnergy_eq_affine_nlehLogistic (phi xi chi : ℝ) :
    nlehHarvestedEnergy phi xi chi = fun q ↦
      (1 - nlehOmega xi chi)⁻¹ • (nlehLogistic phi xi chi q + (-phi * nlehOmega xi chi)) := by
  ext q; rw [nlehHarvestedEnergy_apply, smul_eq_mul]; ring

/-- Low-power convexity of calibrated `nlehHarvestedEnergy` on `Set.Iic chi`. -/
theorem convexOn_nlehHarvestedEnergy_Iic {phi xi : ℝ} (chi : ℝ) (hphi : 0 ≤ phi) (hxi : 0 ≤ xi) :
    ConvexOn ℝ (Set.Iic chi) (nlehHarvestedEnergy phi xi chi) := by
  rw [nlehHarvestedEnergy_eq_affine_nlehLogistic]
  exact ((convexOn_nlehLogistic_Iic chi hphi hxi).add_const _).smul
    (inv_nonneg.mpr (sub_nonneg.mpr (nlehOmega_pos_lt_one xi chi).2.le))

/-- Saturation-regime concavity of calibrated `nlehHarvestedEnergy` on `Set.Ici chi`. -/
theorem concaveOn_nlehHarvestedEnergy_Ici {phi xi : ℝ} (chi : ℝ) (hphi : 0 ≤ phi) (hxi : 0 ≤ xi) :
    ConcaveOn ℝ (Set.Ici chi) (nlehHarvestedEnergy phi xi chi) := by
  rw [nlehHarvestedEnergy_eq_affine_nlehLogistic]
  exact ((concaveOn_nlehLogistic_Ici chi hphi hxi).add_const _).smul
    (inv_nonneg.mpr (sub_nonneg.mpr (nlehOmega_pos_lt_one xi chi).2.le))

private lemma continuous_nlehHarvestedEnergy (phi xi chi : ℝ) :
    Continuous (nlehHarvestedEnergy phi xi chi) := by
  rw [show nlehHarvestedEnergy phi xi chi =
      fun q ↦ (phi / (1 + Real.exp (-xi * (q - chi))) - phi * nlehOmega xi chi) /
        (1 - nlehOmega xi chi) by ext q; rw [nlehHarvestedEnergy_apply, nlehLogistic_apply]]
  exact Continuous.div_const ((continuous_const.div (continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))))
    fun q ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne').sub continuous_const) _

private lemma integrable_nlehHarvestedEnergy_comp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (phi xi chi : ℝ) {E : Ω → ℝ} (hE : Integrable E μ) :
    Integrable (nlehHarvestedEnergy phi xi chi ∘ E) μ := by
  have hom := nlehOmega_pos_lt_one xi chi
  refine Integrable.of_bound ((continuous_nlehHarvestedEnergy phi xi chi).comp_aestronglyMeasurable
    hE.aestronglyMeasurable) ((|phi| + |phi * nlehOmega xi chi|) / (1 - nlehOmega xi chi))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Function.comp_apply, nlehHarvestedEnergy_apply, nlehLogistic_apply, Real.norm_eq_abs, abs_div,
    abs_of_pos (sub_pos.mpr hom.2)]
  have hdiv : |phi / (1 + Real.exp (-xi * (E ω - chi)))| ≤ |phi| := by
    rw [abs_div, abs_of_pos (add_pos zero_lt_one (Real.exp_pos _))]
    exact div_le_self (abs_nonneg phi) (by linarith [Real.exp_pos (-xi * (E ω - chi))])
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hdiv le_rfl))
    (sub_pos.mpr hom.2).le

/-- Remark 4 (low-power Jensen lower bound) when `E ≤ chi` a.e. -/
theorem nlehHarvestedEnergy_le_integral_of_ae_le_chi {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {phi xi chi : ℝ} (hphi : 0 ≤ phi) (hxi : 0 ≤ xi)
    {E : Ω → ℝ} (hE_int : Integrable E μ) (hE_le : ∀ᵐ ω ∂μ, E ω ≤ chi) :
    nlehHarvestedEnergy phi xi chi (∫ ω, E ω ∂μ) ≤ ∫ ω, nlehHarvestedEnergy phi xi chi (E ω) ∂μ :=
  (convexOn_nlehHarvestedEnergy_Iic chi hphi hxi).map_integral_le
    (continuous_nlehHarvestedEnergy phi xi chi).continuousOn isClosed_Iic hE_le hE_int
    (integrable_nlehHarvestedEnergy_comp μ phi xi chi hE_int)

/-- Remark 4 (saturation-regime Jensen upper bound) when `chi ≤ E` a.e. -/
theorem integral_le_nlehHarvestedEnergy_of_ae_ge_chi {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {phi xi chi : ℝ} (hphi : 0 ≤ phi) (hxi : 0 ≤ xi)
    {E : Ω → ℝ} (hE_int : Integrable E μ) (hE_ge : ∀ᵐ ω ∂μ, chi ≤ E ω) :
    ∫ ω, nlehHarvestedEnergy phi xi chi (E ω) ∂μ ≤ nlehHarvestedEnergy phi xi chi (∫ ω, E ω ∂μ) :=
  (concaveOn_nlehHarvestedEnergy_Ici chi hphi hxi).le_map_integral
    (continuous_nlehHarvestedEnergy phi xi chi).continuousOn isClosed_Ici hE_ge hE_int
    (integrable_nlehHarvestedEnergy_comp μ phi xi chi hE_int)

/-! ### 2. Fourth-Order Gaussian Moments, Appendix C, and Proposition 2 (`Theorem:RF:MRT`) -/

/-- Exact fourth-order norm moment $\bar{a}_{m, k_e} = \mathbb{E}\{\|\hat{\mathbf{g}}\|^4\}$
under `properComplexGaussianMeasure gBar Sigma`. -/
theorem integral_norm_pow_four_eq_fourthMomentSelf {N : ℕ} (gBar : Fin N → ℂ)
    {Sigma : Matrix (Fin N) (Fin N) ℂ} (hSigma : Sigma.PosSemidef) :
    ∫ gHat, (∑ n : Fin N, ‖gHat n‖ ^ 2) ^ 2 ∂properComplexGaussianMeasure gBar Sigma =
      fourthMomentSelf gBar Sigma := by
  rw [fourthMomentSelf_apply]
  exact ProbabilityTheory.integral_sum_norm_sq_pow_two_properComplexGaussianMeasure gBar hSigma

/-- Exact collinear pilot-sharing cross fourth-order moment `fourthMomentPilotCross`. -/
theorem integral_pilot_cross_eq_fourthMomentPilotCross {N : ℕ} (barBetaKe barBetaKe' : ℝ)
    (gBarKe gBarKe' : Fin N → ℂ) {SigmaKe : Matrix (Fin N) (Fin N) ℂ}
    (hSigma : SigmaKe.PosSemidef) :
    ∫ u, ‖star (gBarKe + u) ⬝ᵥ (gBarKe' + (barBetaKe' / barBetaKe) • u)‖ ^ 2
        ∂properComplexGaussianMeasure 0 SigmaKe =
      fourthMomentPilotCross barBetaKe barBetaKe' gBarKe gBarKe' SigmaKe := by
  rw [fourthMomentPilotCross_apply]
  exact ProbabilityTheory.integral_norm_sq_dotProduct_collinear_properComplexGaussianMeasure
    gBarKe gBarKe' (barBetaKe' / barBetaKe) hSigma

/-- Consistency of `fourthMomentPilotCross` with `fourthMomentSelf` when `ke' = ke`. -/
theorem fourthMomentPilotCross_self {N : ℕ} {barBetaKe : ℝ} (hbar : barBetaKe ≠ 0)
    (gBar : Fin N → ℂ) (SigmaKe : Matrix (Fin N) (Fin N) ℂ) :
    fourthMomentPilotCross barBetaKe barBetaKe gBar gBar SigmaKe =
      fourthMomentSelf gBar SigmaKe := by
  rw [fourthMomentPilotCross_apply, fourthMomentSelf_apply, div_self hbar,
    dotProduct_self_eq_ofReal_sum_norm_sq, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Complex.ofReal_re]; ring

private lemma half_eye_l2_opNorm_lt_one :
    ‖(((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))‖ < 1 := by
  rw [show (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      Matrix.diagonal (fun _ ↦ ((1 / 2 : ℝ) : ℂ)) from by
        ext i j; fin_cases i; fin_cases j; simp,
    Matrix.l2_opNorm_diagonal]
  exact ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
    (fun _ ↦ by norm_num)).trans_lt (by norm_num)

/-- Counterexample with passive `‖F‖ < 1`, unit-modulus `zBar`, `kappa = 1`, nonzero `gBar`,
and MMSE covariance `Sigma = mmseEstCovMatrix 1 1 1 1 5 F > 0` showing Proposition 2's squared-ratio
`bBar` formula gives `497 / 324 ≠ 85 / 162`. -/
theorem counterexample_prop2_fourthMomentPilotCross_paper :
    let F : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
    let zBar : Fin 1 → ℂ := fun _ ↦ 1
    let gBar := losChannelMean 1 1 F zBar
    let gBar' := losChannelMean 4 1 F zBar
    let Sigma := mmseEstCovMatrix 1 1 1 1 5 F
    let r : ℝ := 4 / 1
    let exactMoment := ∫ u, ‖star (gBar + u) ⬝ᵥ (gBar' + r • u)‖ ^ 2
      ∂properComplexGaussianMeasure 0 Sigma
    let paperFormula := ‖star gBar ⬝ᵥ gBar'‖ ^ 2 +
      2 * (r ^ 2) * (star gBar ⬝ᵥ gBar').re * Sigma.trace.re +
      (r ^ 4) * (Sigma.trace.re ^ 2 + (Sigma * Sigma).trace.re) +
      2 * (r ^ 2) * (star gBar ⬝ᵥ (Sigma *ᵥ gBar')).re
    ‖F‖ < 1 ∧ (∀ s, ‖zBar s‖ = 1) ∧ gBar ≠ 0 ∧ gBar' ≠ 0 ∧ Sigma.PosDef ∧
      exactMoment = fourthMomentPilotCross 1 4 gBar gBar' Sigma ∧
      exactMoment = 85 / 162 ∧ paperFormula = 497 / 324 ∧ exactMoment ≠ paperFormula := by
  intro F zBar gBar gBar' Sigma r exactMoment paperFormula
  have hF_norm : ‖F‖ < 1 := half_eye_l2_opNorm_lt_one
  have hFF : Fᴴ * F = ((1 / 4 : ℝ) : ℂ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [F]; norm_num
  have hden_inv : (mmsePilotDenomMatrix 1 1 1 5 F)⁻¹ = ((4 / 9 : ℝ) : ℂ) • 1 := by
    apply Matrix.inv_eq_right_inv; rw [mmsePilotDenomMatrix_def, hFF]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
  have hSig : Sigma = ((1 / 36 : ℝ) : ℂ) • 1 := by
    dsimp only [Sigma]
    rw [mmseEstCovMatrix_def, mmseFilterMatrix_def, hden_inv, hFF]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
  have hSig_pd : Sigma.PosDef := by
    rw [hSig, show ((1 / 36 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.diagonal (fun _ ↦ ((1 / 36 : ℝ) : ℂ)) from by ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.PosDef.diagonal fun _ ↦ RCLike.pos_iff.2 ⟨by norm_num, rfl⟩
  have hgBar : gBar = fun _ ↦ (1 / 2 : ℂ) := by
    ext i; fin_cases i
    simp [gBar, losChannelMean_apply, F, zBar, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hgBar' : gBar' = fun _ ↦ (1 : ℂ) := by
    ext i; fin_cases i
    simp [gBar', losChannelMean_apply, F, zBar, Matrix.smul_mulVec, Matrix.one_mulVec,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]]
  have hex : exactMoment = fourthMomentPilotCross 1 4 gBar gBar' Sigma :=
    integral_pilot_cross_eq_fourthMomentPilotCross 1 4 gBar gBar' hSig_pd.posSemidef
  have hval : exactMoment = 85 / 162 := by
    rw [hex, fourthMomentPilotCross_apply, hgBar, hgBar', hSig]
    simp [dotProduct, Matrix.mulVec, Matrix.trace]; norm_num
  have hpf : paperFormula = 497 / 324 := by
    dsimp only [paperFormula, r]
    rw [hgBar, hgBar', hSig]; simp [dotProduct, Matrix.mulVec, Matrix.trace]; norm_num
  refine ⟨hF_norm, fun _ ↦ norm_one, ?_, ?_, hSig_pd, hex, hval, hpf, by rw [hval, hpf]; norm_num⟩
  · intro h0; have := congrFun h0 0; rw [hgBar] at this; norm_num at this
  · intro h0; have := congrFun h0 0; rw [hgBar'] at this; norm_num at this

/-- Pre-expectation average received RF energy $\mathcal{Q}_{k_e}$ defined by Eq. (28). -/
noncomputable def expectedRfEnergy {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD : ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) (selfExp : Fin M → Fin K_E → ℝ)
    (crossEExp : Fin M → Fin K_E → Fin K_E → ℝ) (crossIExp : Fin M → Fin K_I → Fin K_E → ℝ)
    (ke : Fin K_E) : ℝ :=
  (tauC - tau) * sigmaSq * rhoD *
    ((∑ m : Fin M, (1 - a m) * etaE m ke * selfExp m ke) +
      (∑ ke' ∈ Finset.univ.erase ke, ∑ m : Fin M, (1 - a m) * etaE m ke' * crossEExp m ke ke') +
      (∑ ki : Fin K_I, ∑ m : Fin M, a m * etaI m ki * crossIExp m ki ke) + 1 / rhoD)
theorem expectedRfEnergy_def {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD : ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) (selfExp : Fin M → Fin K_E → ℝ)
    (crossEExp : Fin M → Fin K_E → Fin K_E → ℝ) (crossIExp : Fin M → Fin K_I → Fin K_E → ℝ) :
    expectedRfEnergy tau tauC sigmaSq rhoD a etaI etaE selfExp crossEExp crossIExp = fun ke ↦
      (tauC - tau) * sigmaSq * rhoD *
        ((∑ m : Fin M, (1 - a m) * etaE m ke * selfExp m ke) +
          (∑ ke' ∈ Finset.univ.erase ke,
            ∑ m : Fin M, (1 - a m) * etaE m ke' * crossEExp m ke ke') +
          (∑ ki : Fin K_I, ∑ m : Fin M, a m * etaI m ki * crossIExp m ki ke) + 1 / rhoD) := by rfl
@[simp] theorem expectedRfEnergy_apply {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD : ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (selfExp : Fin M → Fin K_E → ℝ) (crossEExp : Fin M → Fin K_E → Fin K_E → ℝ)
    (crossIExp : Fin M → Fin K_I → Fin K_E → ℝ) (ke : Fin K_E) :
    expectedRfEnergy tau tauC sigmaSq rhoD a etaI etaE selfExp crossEExp crossIExp ke =
      (tauC - tau) * sigmaSq * rhoD *
        ((∑ m : Fin M, (1 - a m) * etaE m ke * selfExp m ke) +
          (∑ ke' ∈ Finset.univ.erase ke,
            ∑ m : Fin M, (1 - a m) * etaE m ke' * crossEExp m ke ke') +
          (∑ ki : Fin K_I, ∑ m : Fin M, a m * etaI m ki * crossIExp m ki ke) + 1 / rhoD) := by rfl

private lemma sum_norm_sq_losChannelMean_eq {S N : ℕ} {kappa barBeta : ℝ} (hkappa : 0 ≤ kappa)
    (hbarBeta : 0 ≤ barBeta) (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ) :
    ∑ n : Fin N, ‖losChannelMean barBeta kappa F zBar n‖ ^ 2 =
      kappa * barBeta * losTraceGain F zBar := by
  have htr : ((F * Fᴴ) * Matrix.vecMulVec zBar (star zBar)).trace =
      ((∑ n : Fin N, ‖(Fᴴ *ᵥ zBar) n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm (F * Fᴴ) _, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Complex.ofReal_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show ((‖(Fᴴ *ᵥ zBar) n‖ ^ 2 : ℝ) : ℂ) = (Fᴴ *ᵥ zBar) n * star ((Fᴴ *ᵥ zBar) n) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
      Complex.star_def, star_sum, star_mul', Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlos : losTraceGain F zBar = ∑ n : Fin N, ‖(Fᴴ *ᵥ zBar) n‖ ^ 2 := by
    rw [losTraceGain_apply, htr, Complex.ofReal_re]
  simp only [losChannelMean_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hbarBeta hkappa),
    ← Finset.mul_sum, ← hlos]; ring

private lemma trace_re_mul_le_mul_trace_re {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A * B).trace.re ≤ A.trace.re * B.trace.re := by
  let U := hA.isHermitian.eigenvectorUnitary; let Umat : Matrix (Fin N) (Fin N) ℂ := U
  let lam := hA.isHermitian.eigenvalues
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ ((lam i : ℝ) : ℂ))
  let Btil : Matrix (Fin N) (Fin N) ℂ := Umatᴴ * B * Umat
  have hBtil : Btil.PosSemidef := hB.conjTranspose_mul_mul_same Umat
  have hUs : Umat * Umatᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  have htr_Btil : Btil.trace.re = B.trace.re := by
    have htr : Btil.trace = B.trace :=
      (Matrix.trace_mul_comm (Umatᴴ * B) Umat).trans
        (by rw [← Matrix.mul_assoc, hUs, Matrix.one_mul])
    rw [htr]
  have hA_spec : A = Umat * D * Umatᴴ := by
    simpa only [Umat, D, lam, U, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hA.isHermitian.spectral_theorem
  have htr_AB : (A * B).trace.re = ∑ i : Fin N, lam i * (Btil i i).re := by
    have h1 : (A * B).trace = (D * Btil).trace := by
      calc (A * B).trace = ((Umat * D * Umatᴴ) * B).trace := by rw [hA_spec]
        _ = (B * (Umat * D * Umatᴴ)).trace := Matrix.trace_mul_comm _ B
        _ = ((B * Umat * D) * Umatᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Umatᴴ * (B * Umat * D)).trace := Matrix.trace_mul_comm _ Umatᴴ
        _ = (Btil * D).trace := by simp only [Btil, Matrix.mul_assoc]
        _ = (D * Btil).trace := Matrix.trace_mul_comm Btil D
    rw [h1]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum,
      Complex.re_ofReal_mul]
  rw [htr_AB, trace_re_eq_sum_eigenvalues hA.isHermitian, ← htr_Btil, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hA.eigenvalues_nonneg i)
  have hnn (j : Fin N) : 0 ≤ (Btil j j).re := by
    rw [← RCLike.re_eq_complex_re]; exact (RCLike.nonneg_iff.mp (hBtil.diag_nonneg (i := j))).1
  rw [show Btil.trace.re = ∑ j : Fin N, (Btil j j).re by simp [Matrix.trace]]
  exact Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)

private lemma re_sesquilinear_los_le {S N : ℕ} {kappa barBeta : ℝ} (hkappa : 0 ≤ kappa)
    (hbar : 0 ≤ barBeta) (F : Matrix (Fin S) (Fin N) ℂ) (zBar : Fin S → ℂ)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) :
    (star (losChannelMean barBeta kappa F zBar) ⬝ᵥ
        (C *ᵥ losChannelMean barBeta kappa F zBar)).re ≤
      C.trace.re * (kappa * barBeta * losTraceGain F zBar) := by
  rw [← sum_norm_sq_losChannelMean_eq hkappa hbar F zBar]
  exact re_sesquilinear_le_trace_mul_sum_norm_sq hC _

private lemma trace_re_mul_finOne {A B : Matrix (Fin 1) (Fin 1) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : (A * B).trace.re = A.trace.re * B.trace.re := by
  have him {M : Matrix (Fin 1) (Fin 1) ℂ} (hM : M.PosSemidef) : (M 0 0).im = 0 := by
    have h := congrArg Complex.im (hM.isHermitian.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply, Complex.mul_re,
    him hA, him hB, mul_zero, sub_zero]

private lemma re_sesquilinear_finOne {C : Matrix (Fin 1) (Fin 1) ℂ} (hC : C.PosSemidef)
    (v : Fin 1 → ℂ) : (star v ⬝ᵥ (C *ᵥ v)).re = (∑ n : Fin 1, ‖v n‖ ^ 2) * C.trace.re := by
  have him : (C 0 0).im = 0 := by
    have h := congrArg Complex.im (hC.isHermitian.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, Matrix.trace, Matrix.diag,
    Complex.mul_re, Complex.mul_im, him, Complex.star_def, Complex.conj_re, Complex.conj_im,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma integral_norm_sq_dotProduct_gaussian {N : ℕ} (m : Fin N → ℂ)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (x : Fin N → ℂ) :
    Integrable (fun y : Fin N → ℂ ↦ ‖star y ⬝ᵥ x‖ ^ 2) (properComplexGaussianMeasure m C) ∧
      ∫ y, ‖star y ⬝ᵥ x‖ ^ 2 ∂properComplexGaussianMeasure m C =
        ‖star m ⬝ᵥ x‖ ^ 2 + (star x ⬝ᵥ (C *ᵥ x)).re := by
  have hmap := (ProbabilityTheory.map_add_const_properComplexGaussianMeasure m hC).symm
  have hint : Integrable (fun y : Fin N → ℂ ↦ ‖star y ⬝ᵥ x‖ ^ 2)
      (properComplexGaussianMeasure m C) :=
    ((ProbabilityTheory.integrable_sum_norm_sq_properComplexGaussianMeasure m C).mul_const
      (∑ n : Fin N, ‖x n‖ ^ 2)).mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_dotProduct_le_sum_sq z x)
  refine ⟨hint, ?_⟩
  rw [hmap] at hint ⊢; rw [integral_map (by fun_prop) hint.aestronglyMeasurable]
  simp_rw [add_comm _ m]
  simpa using ProbabilityTheory.integral_norm_sq_dotProduct_collinear_properComplexGaussianMeasure
    m x 0 hC

private lemma integral_re_sesquilinear {N : ℕ} (gBar : Fin N → ℂ)
    {Sigma C : Matrix (Fin N) (Fin N) ℂ} (hSigma : Sigma.PosSemidef) :
    Integrable (fun z : Fin N → ℂ ↦ (star z ⬝ᵥ (C *ᵥ z)).re)
        (properComplexGaussianMeasure gBar Sigma) ∧
      ∫ z, (star z ⬝ᵥ (C *ᵥ z)).re ∂properComplexGaussianMeasure gBar Sigma =
        (star gBar ⬝ᵥ (C *ᵥ gBar)).re + (Sigma * C).trace.re := by
  have hint := ProbabilityTheory.integrable_sesquilinear_properComplexGaussianMeasure gBar Sigma C
  have hre := integral_re hint
  rw [RCLike.re_eq_complex_re,
    ProbabilityTheory.integral_sesquilinear_properComplexGaussianMeasure gBar hSigma C,
    Complex.add_re, Matrix.trace_mul_comm C Sigma] at hre
  exact ⟨hint.re, hre⟩

private lemma norm_sq_dotProduct_smul {N : ℕ} (alpha : ℝ) (u v : Fin N → ℂ) :
    ‖star u ⬝ᵥ (alpha • v)‖ ^ 2 = alpha ^ 2 * ‖star u ⬝ᵥ v‖ ^ 2 := by
  rw [show alpha • v = (alpha : ℂ) • v from rfl, dotProduct_smul, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma re_sesquilinear_smul_right {N : ℕ} (alpha : ℝ) (C : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → ℂ) :
    (star (alpha • v) ⬝ᵥ (C *ᵥ (alpha • v))).re = alpha ^ 2 * (star v ⬝ᵥ (C *ᵥ v)).re := by
  rw [show alpha • v = (alpha : ℂ) • v from rfl, Matrix.mulVec_smul, dotProduct_smul, star_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

private lemma posSemidef_ofReal_smul {N : ℕ} {c : ℝ} (hc : 0 ≤ c) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.PosSemidef) : (((c : ℝ) : ℂ) • M).PosSemidef := by
  rw [show ((c : ℝ) : ℂ) • M = c • M from rfl]; exact hM.smul hc

private lemma integral_prod_norm_sq_shift_error {N : ℕ} (μ₁ : Measure (Fin N → ℂ))
    [IsProbabilityMeasure μ₁] {C₂ : Matrix (Fin N) (Fin N) ℂ} (hC₂ : C₂.PosSemidef) (alpha : ℝ)
    {z w : (Fin N → ℂ) → Fin N → ℂ} (_hz : Continuous z) (_hw : Continuous w)
    (hint1 : Integrable (fun x ↦ ‖star (z x) ⬝ᵥ w x‖ ^ 2) μ₁)
    (hint2 : Integrable (fun x ↦ ∑ n : Fin N, ‖w x n‖ ^ 2) μ₁)
    (hint3 : Integrable (fun x ↦ (star (w x) ⬝ᵥ (C₂ *ᵥ w x)).re) μ₁) :
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), ‖star (z p.1 + p.2) ⬝ᵥ (alpha • w p.1)‖ ^ 2
        ∂(μ₁.prod (properComplexGaussianMeasure 0 C₂)) =
      alpha ^ 2 *
        ((∫ x, ‖star (z x) ⬝ᵥ w x‖ ^ 2 ∂μ₁) + ∫ x, (star (w x) ⬝ᵥ (C₂ *ᵥ w x)).re ∂μ₁) := by
  let μ₂ := properComplexGaussianMeasure (0 : Fin N → ℂ) C₂
  have hid (x : Fin N → ℂ) : ∫ u, ‖star (z x + u) ⬝ᵥ (alpha • w x)‖ ^ 2 ∂μ₂ =
      alpha ^ 2 * (‖star (z x) ⬝ᵥ w x‖ ^ 2 + (star (w x) ⬝ᵥ (C₂ *ᵥ w x)).re) := by
    have h0 :=
      ProbabilityTheory.integral_norm_sq_dotProduct_collinear_properComplexGaussianMeasure
        (z x) (alpha • w x) 0 hC₂
    simp only [zero_smul, add_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h0
    rw [h0, norm_sq_dotProduct_smul, re_sesquilinear_smul_right, mul_add]
  have hp_int : Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      ‖star (z p.1 + p.2) ⬝ᵥ (alpha • w p.1)‖ ^ 2) (μ₁.prod μ₂) := by
    have hm2 : Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
        (∑ n : Fin N, ‖p.2 n‖ ^ 2) * (∑ n : Fin N, ‖w p.1 n‖ ^ 2)) (μ₁.prod μ₂) := by
      simpa only [mul_comm] using hint2.mul_prod
        (ProbabilityTheory.integrable_sum_norm_sq_properComplexGaussianMeasure (0 : Fin N → ℂ) C₂)
    refine (((hint1.comp_fst μ₂).add hm2).const_mul (2 * alpha ^ 2)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖star (z p.1 + p.2) ⬝ᵥ (alpha • w p.1)‖ ^ 2 ≤
        2 * ‖star (z p.1) ⬝ᵥ (alpha • w p.1)‖ ^ 2 + 2 * ‖star p.2 ⬝ᵥ (alpha • w p.1)‖ ^ 2 := by
      rw [star_add, add_dotProduct]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖star (z p.1) ⬝ᵥ (alpha • w p.1)‖ -
          ‖star p.2 ⬝ᵥ (alpha • w p.1)‖)])
    have hcs1 : ‖star (z p.1) ⬝ᵥ (alpha • w p.1)‖ ^ 2 = alpha ^ 2 * ‖star (z p.1) ⬝ᵥ w p.1‖ ^ 2 :=
      norm_sq_dotProduct_smul _ _ _
    have hcs2 : ‖star p.2 ⬝ᵥ (alpha • w p.1)‖ ^ 2 ≤
        alpha ^ 2 * ((∑ n : Fin N, ‖p.2 n‖ ^ 2) * (∑ n : Fin N, ‖w p.1 n‖ ^ 2)) := by
      rw [norm_sq_dotProduct_smul]
      exact mul_le_mul_of_nonneg_left (norm_sq_dotProduct_le_sum_sq p.2 (w p.1)) (sq_nonneg _)
    linarith
  rw [integral_prod _ hp_int]; simp_rw [hid]; rw [integral_const_mul, integral_add hint1 hint3]

/-- When `K_I = 0`, no information-receiver channels are nulled, so
`irNullProjection GhatI = 1` (`B_m = I_N`). -/
theorem irNullProjection_zero_ir {N : ℕ} (GhatI : Matrix (Fin N) (Fin 0) ℂ) :
    irNullProjection GhatI = 1 := by
  ext i j
  simp [irNullProjection_apply]

/-- When `K_I = 0` (`B_m = I_N` via `irNullProjection_zero_ir`), `pmrtPrecoder` reduces
identically to the unprojected MRT precoder `(alpha : ℂ) • fun n ↦ GhatE n ke`. -/
theorem pmrtPrecoder_zero_ir {N K_E : ℕ} (alpha : ℝ) (GhatI : Matrix (Fin N) (Fin 0) ℂ)
    (GhatE : Matrix (Fin N) (Fin K_E) ℂ) (ke : Fin K_E) :
    pmrtPrecoder alpha GhatI GhatE ke = (alpha : ℂ) • fun n ↦ GhatE n ke := by
  ext n
  rw [pmrtPrecoder_apply, pmrtRawPrecoder_apply, irNullProjection_zero_ir, Matrix.one_mul,
    Matrix.mulVec, dotProduct]
  simp [Pi.single_apply]

/-- Exact Appendix C Eq. (53) expectation (`\label{eq:Exgmjwemj}`) in the unprojected MRT
regime (`B_m = I_N`, equivalently `K_I = 0` via `pmrtPrecoder_zero_ir`, or Appendix C's
`\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N` approximation at line 2884), rather than projected
PMRT with `K_I ≥ 1` (see `counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem eq_Exgmjwemj_exact {S N : ℕ} (barBetaKe kappa : ℝ) (F : Matrix (Fin S) (Fin N) ℂ)
    (zBarKe : Fin S → ℂ) {SigmaKe CerrKe : Matrix (Fin N) (Fin N) ℂ}
    (hSigma : SigmaKe.PosSemidef) (hCerr : CerrKe.PosSemidef) (alphaPMRTKe : ℝ) :
    let gBarKe := losChannelMean barBetaKe kappa F zBarKe
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), ‖star (p.1 + p.2) ⬝ᵥ (alphaPMRTKe • p.1)‖ ^ 2
        ∂((properComplexGaussianMeasure gBarKe SigmaKe).prod
          (properComplexGaussianMeasure 0 CerrKe)) =
      alphaPMRTKe ^ 2 * ((SigmaKe * CerrKe).trace.re + (star gBarKe ⬝ᵥ (CerrKe *ᵥ gBarKe)).re +
        fourthMomentSelf gBarKe SigmaKe) := by
  intro gBarKe
  have hself (x : Fin N → ℂ) : ‖star x ⬝ᵥ x‖ ^ 2 = (∑ n : Fin N, ‖x n‖ ^ 2) ^ 2 := by
    rw [dotProduct_self_eq_ofReal_sum_norm_sq, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hint1 : Integrable (fun x : Fin N → ℂ ↦ ‖star x ⬝ᵥ x‖ ^ 2)
      (properComplexGaussianMeasure gBarKe SigmaKe) := by
    simp_rw [hself]
    exact ProbabilityTheory.integrable_sum_norm_sq_pow_two_properComplexGaussianMeasure gBarKe
      SigmaKe
  have h := integral_prod_norm_sq_shift_error (properComplexGaussianMeasure gBarKe SigmaKe) hCerr
    alphaPMRTKe continuous_id continuous_id hint1
    (ProbabilityTheory.integrable_sum_norm_sq_properComplexGaussianMeasure gBarKe SigmaKe)
    (integral_re_sesquilinear gBarKe (C := CerrKe) hSigma).1
  simp only [id_eq] at h; rw [h, (integral_re_sesquilinear gBarKe (C := CerrKe) hSigma).2,
    ← integral_norm_pow_four_eq_fourthMomentSelf gBarKe hSigma]; simp_rw [hself]; ring

/-- Exact Appendix C Eq. (53) (`\label{eq:Exgmjwemj}`) at `N = 1`, matching `heSelfCoeff`, for
unprojected MRT (`B_m = I_N`, equivalently `K_I = 0` via `pmrtPrecoder_zero_ir`, or Appendix C's
`\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N` approximation), rather than projected PMRT with
`K_I ≥ 1` (see `counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem eq_Exgmjwemj {S : ℕ} {kappa barBetaKe gammaKe : ℝ} (hkappa : 0 ≤ kappa)
    (hbarBeta : 0 ≤ barBetaKe) (F : Matrix (Fin S) (Fin 1) ℂ) (zBarKe : Fin S → ℂ)
    {SigmaKe CerrKe : Matrix (Fin 1) (Fin 1) ℂ} (hSigma : SigmaKe.PosSemidef)
    (hCerr : CerrKe.PosSemidef) (htrSigma : SigmaKe.trace.re = gammaKe)
    (htrCerr : CerrKe.trace.re = barBetaKe * simTraceGain F - gammaKe) (alphaPMRTKe : ℝ) :
    let gBarKe := losChannelMean barBetaKe kappa F zBarKe
    ∫ p : (Fin 1 → ℂ) × (Fin 1 → ℂ), ‖star (p.1 + p.2) ⬝ᵥ (alphaPMRTKe • p.1)‖ ^ 2
        ∂((properComplexGaussianMeasure gBarKe SigmaKe).prod
          (properComplexGaussianMeasure 0 CerrKe)) =
      heSelfCoeff alphaPMRTKe kappa barBetaKe F zBarKe gammaKe
        (fourthMomentSelf gBarKe SigmaKe) := by
  intro gBarKe
  rw [eq_Exgmjwemj_exact barBetaKe kappa F zBarKe hSigma hCerr alphaPMRTKe, heSelfCoeff_apply,
    trace_re_mul_finOne hSigma hCerr, re_sesquilinear_finOne hCerr,
    sum_norm_sq_losChannelMean_eq hkappa hbarBeta F zBarKe, htrSigma, htrCerr]; ring

/-- Universal upper bound on Appendix C Eq. (53) (`\label{eq:Exgmjwemj}`) for all antenna counts
`N : ℕ` in the unprojected MRT model (`B_m = I_N`, equivalently `K_I = 0` via
`pmrtPrecoder_zero_ir`, or Appendix C's `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N`
approximation), rather than projected PMRT with `K_I ≥ 1` (see
`counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem eq_Exgmjwemj_le {S N : ℕ} {kappa barBetaKe gammaKe : ℝ} (hkappa : 0 ≤ kappa)
    (hbarBeta : 0 ≤ barBetaKe) (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe : Fin S → ℂ)
    {SigmaKe CerrKe : Matrix (Fin N) (Fin N) ℂ} (hSigma : SigmaKe.PosSemidef)
    (hCerr : CerrKe.PosSemidef) (htrSigma : SigmaKe.trace.re = gammaKe)
    (htrCerr : CerrKe.trace.re = barBetaKe * simTraceGain F - gammaKe) (alphaPMRTKe : ℝ) :
    let gBarKe := losChannelMean barBetaKe kappa F zBarKe
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), ‖star (p.1 + p.2) ⬝ᵥ (alphaPMRTKe • p.1)‖ ^ 2
        ∂((properComplexGaussianMeasure gBarKe SigmaKe).prod
          (properComplexGaussianMeasure 0 CerrKe)) ≤
      heSelfCoeff alphaPMRTKe kappa barBetaKe F zBarKe gammaKe
        (fourthMomentSelf gBarKe SigmaKe) := by
  intro gBarKe
  rw [eq_Exgmjwemj_exact barBetaKe kappa F zBarKe hSigma hCerr alphaPMRTKe, heSelfCoeff_apply]
  have h1 := (trace_re_mul_le_mul_trace_re hSigma hCerr).trans_eq (by rw [htrSigma, htrCerr])
  have h2 := (re_sesquilinear_los_le hkappa hbarBeta F zBarKe hCerr).trans_eq (by rw [htrCerr])
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- Exact Appendix C Eq. (54) expectation (`\label{eq:Exgmjwemjp1}`) for pilot-sharing ERs in
the unprojected MRT model (`B_m = I_N`, equivalently `K_I = 0` via `pmrtPrecoder_zero_ir`, or
Appendix C's `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N` approximation at line 2884), rather
than projected PMRT with `K_I ≥ 1` (see `counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem eq_Exgmjwemjp_sharedPilot_exact {S N : ℕ} (barBetaKe barBetaKe' kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe zBarKe' : Fin S → ℂ)
    {SigmaKe CerrKe : Matrix (Fin N) (Fin N) ℂ} (hSigma : SigmaKe.PosSemidef)
    (hCerr : CerrKe.PosSemidef) (alphaPMRTKe' : ℝ) :
    let gBarKe := losChannelMean barBetaKe kappa F zBarKe
    let gBarKe' := losChannelMean barBetaKe' kappa F zBarKe'
    let r := barBetaKe' / barBetaKe
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        ‖star (gBarKe + p.1 + p.2) ⬝ᵥ (alphaPMRTKe' • (gBarKe' + r • p.1))‖ ^ 2
        ∂((properComplexGaussianMeasure 0 SigmaKe).prod (properComplexGaussianMeasure 0 CerrKe)) =
      alphaPMRTKe' ^ 2 * (fourthMomentPilotCross barBetaKe barBetaKe' gBarKe gBarKe' SigmaKe +
        (star gBarKe' ⬝ᵥ (CerrKe *ᵥ gBarKe')).re + r ^ 2 * (SigmaKe * CerrKe).trace.re) := by
  intro gBarKe gBarKe' r
  let μU := properComplexGaussianMeasure (0 : Fin N → ℂ) SigmaKe
  let w (u : Fin N → ℂ) := gBarKe' + r • u
  have hint2 : Integrable (fun u : Fin N → ℂ ↦ ∑ n : Fin N, ‖w u n‖ ^ 2) μU := by
    refine ((integrable_const (2 * ∑ n : Fin N, ‖gBarKe' n‖ ^ 2)).add
      ((ProbabilityTheory.integrable_sum_norm_sq_properComplexGaussianMeasure 0 SigmaKe).const_mul
        (2 * r ^ 2))).mono' (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hrn : ‖(r : ℂ) * u n‖ ^ 2 = r ^ 2 * ‖u n‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (gBarKe' n) ((r : ℂ) * u n)) 2
    dsimp only [w, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    nlinarith [sq_nonneg (‖gBarKe' n‖ - ‖(r : ℂ) * u n‖)]
  have hmap := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) hSigma
    ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) gBarKe'
  have haff : (fun u : Fin N → ℂ ↦ ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ u + gBarKe') =
      w := by
    funext u; ext n; simp [w, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.real_smul, add_comm]
  have hmat : ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * SigmaKe *
      ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ = ((r ^ 2 : ℝ) : ℂ) • SigmaKe := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, sq]
  rw [haff, Matrix.mulVec_zero, zero_add, hmat] at hmap
  obtain ⟨hint_w, heval_w⟩ := integral_re_sesquilinear gBarKe' (C := CerrKe)
    (posSemidef_ofReal_smul (sq_nonneg r) hSigma)
  have hmeas_w : AEStronglyMeasurable (fun x : Fin N → ℂ ↦ (star x ⬝ᵥ (CerrKe *ᵥ x)).re)
      (μU.map w) := by rw [hmap]; exact hint_w.aestronglyMeasurable
  have hint3 : Integrable (fun u : Fin N → ℂ ↦ (star (w u) ⬝ᵥ (CerrKe *ᵥ w u)).re) μU := by
    rw [← hmap] at hint_w; exact (integrable_map_measure hmeas_w (by fun_prop)).mp hint_w
  have heval3 : ∫ u, (star (w u) ⬝ᵥ (CerrKe *ᵥ w u)).re ∂μU =
      (star gBarKe' ⬝ᵥ (CerrKe *ᵥ gBarKe')).re + r ^ 2 * (SigmaKe * CerrKe).trace.re := by
    rw [← integral_map (by fun_prop) hmeas_w, hmap, heval_w, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
  have h := integral_prod_norm_sq_shift_error μU hCerr alphaPMRTKe'
    (z := fun u ↦ gBarKe + u) (by fun_prop) (by fun_prop)
    (ProbabilityTheory.integrable_norm_sq_dotProduct_collinear_properComplexGaussianMeasure
      gBarKe gBarKe' r SigmaKe) hint2 hint3
  rw [h, heval3, integral_pilot_cross_eq_fourthMomentPilotCross barBetaKe barBetaKe' gBarKe gBarKe'
    hSigma]; ring

/-- Exact Appendix C Eq. (54) (`\label{eq:Exgmjwemjp1}`) at `N = 1`, matching
`hePilotCrossCoeff`, for unprojected MRT (`B_m = I_N`, equivalently `K_I = 0` via
`pmrtPrecoder_zero_ir`, or Appendix C's `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N`
approximation), rather than projected PMRT with `K_I ≥ 1` (see
`counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem eq_Exgmjwemjp_sharedPilot {S : ℕ} {kappa barBetaKe barBetaKe' gammaKe gammaKe' : ℝ}
    (hkappa : 0 ≤ kappa) (_hbarKe : barBetaKe ≠ 0) (hbarKe' : 0 ≤ barBetaKe')
    (F : Matrix (Fin S) (Fin 1) ℂ) (zBarKe zBarKe' : Fin S → ℂ)
    {SigmaKe CerrKe : Matrix (Fin 1) (Fin 1) ℂ} (hSigma : SigmaKe.PosSemidef)
    (hCerr : CerrKe.PosSemidef) (htrSigma : SigmaKe.trace.re = gammaKe)
    (htrCerr : CerrKe.trace.re = barBetaKe * simTraceGain F - gammaKe)
    (hcol : gammaKe' = (barBetaKe' / barBetaKe) ^ 2 * gammaKe) (alphaPMRTKe' : ℝ) :
    let gBarKe := losChannelMean barBetaKe kappa F zBarKe
    let gBarKe' := losChannelMean barBetaKe' kappa F zBarKe'
    let r := barBetaKe' / barBetaKe
    ∫ p : (Fin 1 → ℂ) × (Fin 1 → ℂ),
        ‖star (gBarKe + p.1 + p.2) ⬝ᵥ (alphaPMRTKe' • (gBarKe' + r • p.1))‖ ^ 2
        ∂((properComplexGaussianMeasure 0 SigmaKe).prod (properComplexGaussianMeasure 0 CerrKe)) =
      hePilotCrossCoeff alphaPMRTKe' kappa barBetaKe barBetaKe' F zBarKe' gammaKe gammaKe'
        (fourthMomentPilotCross barBetaKe barBetaKe' gBarKe gBarKe' SigmaKe) := by
  intro gBarKe gBarKe' r
  rw [eq_Exgmjwemjp_sharedPilot_exact barBetaKe barBetaKe' kappa F zBarKe zBarKe' hSigma hCerr
      alphaPMRTKe', hePilotCrossCoeff_apply, trace_re_mul_finOne hSigma hCerr,
    re_sesquilinear_finOne hCerr, sum_norm_sq_losChannelMean_eq hkappa hbarKe' F zBarKe',
    htrSigma, htrCerr, hcol]; dsimp only [r, gBarKe, gBarKe']; ring

/-- Universal upper bound on Appendix C Eq. (54) (`\label{eq:Exgmjwemjp1}`) for all `N : ℕ` in
the unprojected MRT model (`B_m = I_N`, equivalently `K_I = 0` via `pmrtPrecoder_zero_ir`, or
Appendix C's `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N` approximation), rather than projected
PMRT with `K_I ≥ 1` (see `counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem eq_Exgmjwemjp_sharedPilot_le {S N : ℕ} {kappa barBetaKe barBetaKe' gammaKe gammaKe' : ℝ}
    (hkappa : 0 ≤ kappa) (_hbarKe : barBetaKe ≠ 0) (hbarKe' : 0 ≤ barBetaKe')
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe zBarKe' : Fin S → ℂ)
    {SigmaKe CerrKe : Matrix (Fin N) (Fin N) ℂ}
    (hSigma : SigmaKe.PosSemidef) (hCerr : CerrKe.PosSemidef)
    (htrSigma : SigmaKe.trace.re = gammaKe)
    (htrCerr : CerrKe.trace.re = barBetaKe * simTraceGain F - gammaKe)
    (hcol : gammaKe' = (barBetaKe' / barBetaKe) ^ 2 * gammaKe) (alphaPMRTKe' : ℝ) :
    let gBarKe := losChannelMean barBetaKe kappa F zBarKe
    let gBarKe' := losChannelMean barBetaKe' kappa F zBarKe'
    let r := barBetaKe' / barBetaKe
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
        ‖star (gBarKe + p.1 + p.2) ⬝ᵥ (alphaPMRTKe' • (gBarKe' + r • p.1))‖ ^ 2
        ∂((properComplexGaussianMeasure 0 SigmaKe).prod (properComplexGaussianMeasure 0 CerrKe)) ≤
      hePilotCrossCoeff alphaPMRTKe' kappa barBetaKe barBetaKe' F zBarKe' gammaKe gammaKe'
        (fourthMomentPilotCross barBetaKe barBetaKe' gBarKe gBarKe' SigmaKe) := by
  intro gBarKe gBarKe' r
  rw [eq_Exgmjwemjp_sharedPilot_exact barBetaKe barBetaKe' kappa F zBarKe zBarKe' hSigma hCerr
      alphaPMRTKe', hePilotCrossCoeff_apply]
  have h1 := (trace_re_mul_le_mul_trace_re hSigma hCerr).trans_eq (by rw [htrSigma, htrCerr])
  have h2 := (re_sesquilinear_los_le hkappa hbarKe' F zBarKe' hCerr).trans_eq (by rw [htrCerr])
  have heq : r ^ 2 * (gammaKe * (barBetaKe * simTraceGain F - gammaKe)) +
      (barBetaKe * simTraceGain F - gammaKe) * (kappa * barBetaKe' * losTraceGain F zBarKe') =
      (kappa * barBetaKe' * losTraceGain F zBarKe' + gammaKe') *
        (barBetaKe * simTraceGain F - gammaKe) := by rw [hcol]; ring
  exact mul_le_mul_of_nonneg_left
    (by linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]) (sq_nonneg _)

private lemma half_eye_mmse_one {F : Matrix (Fin 1) (Fin 1) ℂ} {zBar : Fin 1 → ℂ}
    (hF : F = ((1 / 2 : ℝ) : ℂ) • 1) (hz : zBar = fun _ ↦ 1) :
    simTraceGain F = 1 / 4 ∧ mmseEstCovMatrix 1 1 1 1 1 F = ((1 / 20 : ℝ) : ℂ) • 1 ∧
      mmseErrorCovMatrix 1 1 1 1 1 F = ((1 / 5 : ℝ) : ℂ) • 1 ∧
      (mmseEstCovMatrix 1 1 1 1 1 F).PosDef ∧ (mmseErrorCovMatrix 1 1 1 1 1 F).PosDef ∧
      mmseGamma 1 1 1 1 1 F = 1 / 20 ∧
      losChannelMean 1 1 F zBar = (fun _ ↦ (1 / 2 : ℂ)) ∧ losTraceGain F zBar = 1 / 4 ∧
      fourthMomentSelf (losChannelMean 1 1 F zBar) (mmseEstCovMatrix 1 1 1 1 1 F) = 47 / 400 := by
  subst hF; subst hz
  have htrF : simTraceGain (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 / 4 := by
    rw [simTraceGain_apply]; simp [Matrix.trace]; norm_num
  have hFF : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
      (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = ((1 / 4 : ℝ) : ℂ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hden_inv :
      (mmsePilotDenomMatrix 1 1 1 1 (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))⁻¹ =
        ((4 / 5 : ℝ) : ℂ) • 1 := by
    apply Matrix.inv_eq_right_inv; rw [mmsePilotDenomMatrix_def, hFF]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
  have hSig : mmseEstCovMatrix 1 1 1 1 1 (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      ((1 / 20 : ℝ) : ℂ) • 1 := by
    rw [mmseEstCovMatrix_def, mmseFilterMatrix_def, hden_inv, hFF]
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
  have hCerr : mmseErrorCovMatrix 1 1 1 1 1 (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      ((1 / 5 : ℝ) : ℂ) • 1 := by
    rw [mmseErrorCovMatrix_def, hSig, hFF]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hSig_pd :
      (mmseEstCovMatrix 1 1 1 1 1 (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).PosDef := by
    rw [hSig, show ((1 / 20 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.diagonal (fun _ ↦ ((1 / 20 : ℝ) : ℂ)) from by ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.PosDef.diagonal fun _ ↦ RCLike.pos_iff.2 ⟨by norm_num, rfl⟩
  have hCerr_pd : (mmseErrorCovMatrix 1 1 1 1 1
      (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).PosDef := by
    rw [hCerr, show ((1 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      Matrix.diagonal (fun _ ↦ ((1 / 5 : ℝ) : ℂ)) from by ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.PosDef.diagonal fun _ ↦ RCLike.pos_iff.2 ⟨by norm_num, rfl⟩
  have hgam : mmseGamma 1 1 1 1 1 (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      1 / 20 := by
    rw [mmseGamma_apply, htrF]; norm_num
  have hgBar : losChannelMean 1 1 (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ ↦ 1) = fun _ ↦ (1 / 2 : ℂ) := by
    ext i; fin_cases i
    simp [losChannelMean_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hlos : losTraceGain (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ ↦ 1) = 1 / 4 := by
    rw [losTraceGain_apply]; simp [Matrix.trace, Matrix.vecMulVec_apply]; norm_num
  have h4 : fourthMomentSelf
      (losChannelMean 1 1 (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ 1))
      (mmseEstCovMatrix 1 1 1 1 1 (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
      47 / 400 := by
    rw [fourthMomentSelf_apply, hgBar, hSig]
    simp [dotProduct, Matrix.mulVec, Matrix.trace]; norm_num
  exact ⟨htrF, hSig, hCerr, hSig_pd, hCerr_pd, hgam, hgBar, hlos, h4⟩

/-- Counterexample with passive `‖F‖ < 1`, unit-modulus `zBar`, `kappa = 1`, positive MMSE
covariances `SigmaKe = (1/20) • 1 > 0` and `CerrKe = (1/5) • 1 > 0` showing `hePilotCrossCoeff`
scales with `alphaKe' ^ 2` rather than `alphaKe ^ 2`. -/
theorem counterexample_prop2_wrong_alpha_index :
    let F : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
    let zBar : Fin 1 → ℂ := fun _ ↦ 1
    let SigmaKe := mmseEstCovMatrix 1 1 1 1 1 F
    let CerrKe := mmseErrorCovMatrix 1 1 1 1 1 F
    let gamma := mmseGamma 1 1 1 1 1 F
    let alphaKe : ℝ := 1
    let alphaKe' : ℝ := 2
    let gBar : Fin 1 → ℂ := losChannelMean 1 1 F zBar
    let exactCross := ∫ p : (Fin 1 → ℂ) × (Fin 1 → ℂ),
      ‖star (gBar + p.1 + p.2) ⬝ᵥ (alphaKe' • (gBar + (1 / 1 : ℝ) • p.1))‖ ^ 2
        ∂((properComplexGaussianMeasure 0 SigmaKe).prod (properComplexGaussianMeasure 0 CerrKe))
    ‖F‖ < 1 ∧ (∀ s, ‖zBar s‖ = 1) ∧ SigmaKe.PosDef ∧ CerrKe.PosDef ∧ gamma = 1 / 20 ∧
      exactCross = hePilotCrossCoeff alphaKe' 1 1 1 F zBar gamma gamma
        (fourthMomentPilotCross 1 1 gBar gBar SigmaKe) ∧
      exactCross = 71 / 100 ∧
      hePilotCrossCoeff alphaKe 1 1 1 F zBar gamma gamma
        (fourthMomentPilotCross 1 1 gBar gBar SigmaKe) = 71 / 400 ∧
      exactCross ≠ hePilotCrossCoeff alphaKe 1 1 1 F zBar gamma gamma
        (fourthMomentPilotCross 1 1 gBar gBar SigmaKe) := by
  intro F zBar SigmaKe CerrKe gamma alphaKe alphaKe' gBar exactCross
  obtain ⟨htrF, hSig, hCerr, hSig_pd, hCerr_pd, hgam₀, hgBar, hlos, h4s⟩ :=
    half_eye_mmse_one (F := F) (zBar := zBar) rfl rfl
  have hgam : gamma = 1 / 20 := hgam₀
  have hex : exactCross = hePilotCrossCoeff alphaKe' 1 1 1 F zBar gamma gamma
      (fourthMomentPilotCross 1 1 gBar gBar SigmaKe) :=
    eq_Exgmjwemjp_sharedPilot (gammaKe := gamma) (gammaKe' := gamma) zero_le_one one_ne_zero
      zero_le_one F zBar zBar hSig_pd.posSemidef hCerr_pd.posSemidef
      (by rw [hSig, hgam]; simp [Matrix.trace])
      (by rw [hCerr, htrF, hgam]; simp [Matrix.trace]; norm_num)
      (by norm_num) alphaKe'
  have h4 : fourthMomentPilotCross 1 1 gBar gBar SigmaKe = 47 / 400 := by
    rw [fourthMomentPilotCross_self one_ne_zero, h4s]
  have h71 : exactCross = 71 / 100 := by
    rw [hex, hePilotCrossCoeff_apply, h4, hlos, htrF, hgam]; norm_num [alphaKe']
  have h400 : hePilotCrossCoeff alphaKe 1 1 1 F zBar gamma gamma
      (fourthMomentPilotCross 1 1 gBar gBar SigmaKe) = 71 / 400 := by
    rw [hePilotCrossCoeff_apply, h4, hlos, htrF, hgam]; norm_num [alphaKe]
  exact ⟨half_eye_l2_opNorm_lt_one, fun _ ↦ norm_one, hSig_pd, hCerr_pd, hgam, hex, h71, h400,
    by rw [h71, h400]; norm_num⟩

/-- Exact Appendix C Eq. (55) expectation (`\label{eq:Exgmjwemjp2}`) for orthogonal-pilot ERs in
the unprojected MRT model (`B_m = I_N`, equivalently `K_I = 0` via `pmrtPrecoder_zero_ir`, or
Appendix C's `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N` approximation at line 2884), rather
than projected PMRT with `K_I ≥ 1` (see `counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem eq_Exgmjwemjp_orthPilot_exact {S N : ℕ} (barBetaKe barBetaKe' kappa : ℝ)
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe zBarKe' : Fin S → ℂ)
    {SigmaKe' : Matrix (Fin N) (Fin N) ℂ} (hBarPos : (0 : ℝ) ≤ barBetaKe)
    (hSigma' : SigmaKe'.PosSemidef) (alphaPMRTKe' : ℝ) :
    let gBarKe := losChannelMean barBetaKe kappa F zBarKe
    let gBarKe' := losChannelMean barBetaKe' kappa F zBarKe'
    let RKe : Matrix (Fin N) (Fin N) ℂ := ((barBetaKe : ℝ) : ℂ) • (Fᴴ * F)
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), ‖star p.1 ⬝ᵥ (alphaPMRTKe' • p.2)‖ ^ 2
        ∂((properComplexGaussianMeasure gBarKe RKe).prod
          (properComplexGaussianMeasure gBarKe' SigmaKe')) =
      alphaPMRTKe' ^ 2 * ((star gBarKe ⬝ᵥ (SigmaKe' *ᵥ gBarKe)).re + (RKe * SigmaKe').trace.re +
        ‖star gBarKe ⬝ᵥ gBarKe'‖ ^ 2 + (star gBarKe' ⬝ᵥ (RKe *ᵥ gBarKe')).re) := by
  intro gBarKe gBarKe' RKe
  have hRKe : RKe.PosSemidef :=
    posSemidef_ofReal_smul hBarPos (Matrix.posSemidef_conjTranspose_mul_self F)
  let μ₁ := properComplexGaussianMeasure gBarKe RKe
  let μ₂ := properComplexGaussianMeasure gBarKe' SigmaKe'
  have hp_int : Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      ‖star p.1 ⬝ᵥ (alphaPMRTKe' • p.2)‖ ^ 2) (μ₁.prod μ₂) := by
    refine (((ProbabilityTheory.integrable_sum_norm_sq_properComplexGaussianMeasure gBarKe
      RKe).mul_prod (ProbabilityTheory.integrable_sum_norm_sq_properComplexGaussianMeasure
      gBarKe' SigmaKe')).const_mul (alphaPMRTKe' ^ 2)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_dotProduct_smul]
    exact mul_le_mul_of_nonneg_left (norm_sq_dotProduct_le_sum_sq p.1 p.2) (sq_nonneg _)
  have hsymm (x y : Fin N → ℂ) : ‖star x ⬝ᵥ y‖ = ‖star y ⬝ᵥ x‖ := by
    rw [← norm_star (star x ⬝ᵥ y)]; congr 1
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]
  have hid (x : Fin N → ℂ) : ∫ y, ‖star x ⬝ᵥ (alphaPMRTKe' • y)‖ ^ 2 ∂μ₂ =
      alphaPMRTKe' ^ 2 * (‖star x ⬝ᵥ gBarKe'‖ ^ 2 + (star x ⬝ᵥ (SigmaKe' *ᵥ x)).re) := by
    simp_rw [norm_sq_dotProduct_smul, integral_const_mul, hsymm x]
    rw [(integral_norm_sq_dotProduct_gaussian gBarKe' hSigma' x).2, hsymm gBarKe' x]
  obtain ⟨hint_a, heval_a⟩ := integral_norm_sq_dotProduct_gaussian gBarKe hRKe gBarKe'
  obtain ⟨hint_b, heval_b⟩ := integral_re_sesquilinear gBarKe (C := SigmaKe') hRKe
  rw [integral_prod _ hp_int]; simp_rw [hid, integral_const_mul]
  rw [integral_add hint_a hint_b, heval_a, heval_b]; ring

/-- Exact Appendix C Eq. (55) (`\label{eq:Exgmjwemjp2}`) at `N = 1`, matching
`heOrthCrossCoeff`, for unprojected MRT (`B_m = I_N`, equivalently `K_I = 0` via
`pmrtPrecoder_zero_ir`, or Appendix C's `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N`
approximation), rather than projected PMRT with `K_I ≥ 1` (see
`counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem eq_Exgmjwemjp_orthPilot {S : ℕ} {kappa barBetaKe barBetaKe' gammaKe' : ℝ}
    (hkappa : 0 ≤ kappa) (hbarKe : 0 ≤ barBetaKe) (hbarKe' : 0 ≤ barBetaKe')
    (F : Matrix (Fin S) (Fin 1) ℂ) (zBarKe zBarKe' : Fin S → ℂ)
    {SigmaKe' : Matrix (Fin 1) (Fin 1) ℂ} (hSigma' : SigmaKe'.PosSemidef)
    (htrSigma' : SigmaKe'.trace.re = gammaKe') (alphaPMRTKe' : ℝ) :
    let gBarKe := losChannelMean barBetaKe kappa F zBarKe
    let gBarKe' := losChannelMean barBetaKe' kappa F zBarKe'
    let RKe : Matrix (Fin 1) (Fin 1) ℂ := ((barBetaKe : ℝ) : ℂ) • (Fᴴ * F)
    ∫ p : (Fin 1 → ℂ) × (Fin 1 → ℂ), ‖star p.1 ⬝ᵥ (alphaPMRTKe' • p.2)‖ ^ 2
        ∂((properComplexGaussianMeasure gBarKe RKe).prod
          (properComplexGaussianMeasure gBarKe' SigmaKe')) =
      heOrthCrossCoeff alphaPMRTKe' kappa barBetaKe barBetaKe' F zBarKe zBarKe' gammaKe' := by
  intro gBarKe gBarKe' RKe
  have hRKe : RKe.PosSemidef :=
    posSemidef_ofReal_smul hbarKe (Matrix.posSemidef_conjTranspose_mul_self F)
  have htrR : RKe.trace.re = barBetaKe * simTraceGain F := by
    rw [simTraceGain_apply, Matrix.trace_mul_comm F Fᴴ]; simp [RKe, Matrix.trace_smul]
  have hdot1 : ‖star gBarKe ⬝ᵥ gBarKe'‖ ^ 2 =
      (∑ n : Fin 1, ‖gBarKe n‖ ^ 2) * (∑ n : Fin 1, ‖gBarKe' n‖ ^ 2) := by
    simp only [dotProduct, Pi.star_apply, Fin.sum_univ_one, norm_mul, norm_star, mul_pow]
  rw [eq_Exgmjwemjp_orthPilot_exact barBetaKe barBetaKe' kappa F zBarKe zBarKe' hbarKe hSigma'
      alphaPMRTKe', heOrthCrossCoeff_apply, trace_re_mul_finOne hRKe hSigma',
    re_sesquilinear_finOne hSigma', re_sesquilinear_finOne hRKe, hdot1,
    sum_norm_sq_losChannelMean_eq hkappa hbarKe F zBarKe,
    sum_norm_sq_losChannelMean_eq hkappa hbarKe' F zBarKe', htrR, htrSigma']; ring

/-- Universal upper bound on Appendix C Eq. (55) (`\label{eq:Exgmjwemjp2}`) for all `N : ℕ` in
the unprojected MRT model (`B_m = I_N`, equivalently `K_I = 0` via `pmrtPrecoder_zero_ir`, or
Appendix C's `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N` approximation), rather than projected
PMRT with `K_I ≥ 1` (see `counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem eq_Exgmjwemjp_orthPilot_le {S N : ℕ} {kappa barBetaKe barBetaKe' gammaKe' : ℝ}
    (hkappa : 0 ≤ kappa) (hbarKe : 0 ≤ barBetaKe) (hbarKe' : 0 ≤ barBetaKe')
    (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe zBarKe' : Fin S → ℂ)
    {SigmaKe' : Matrix (Fin N) (Fin N) ℂ} (hSigma' : SigmaKe'.PosSemidef)
    (htrSigma' : SigmaKe'.trace.re = gammaKe') (alphaPMRTKe' : ℝ) :
    let gBarKe := losChannelMean barBetaKe kappa F zBarKe
    let gBarKe' := losChannelMean barBetaKe' kappa F zBarKe'
    let RKe : Matrix (Fin N) (Fin N) ℂ := ((barBetaKe : ℝ) : ℂ) • (Fᴴ * F)
    ∫ p : (Fin N → ℂ) × (Fin N → ℂ), ‖star p.1 ⬝ᵥ (alphaPMRTKe' • p.2)‖ ^ 2
        ∂((properComplexGaussianMeasure gBarKe RKe).prod
          (properComplexGaussianMeasure gBarKe' SigmaKe')) ≤
      heOrthCrossCoeff alphaPMRTKe' kappa barBetaKe barBetaKe' F zBarKe zBarKe' gammaKe' := by
  intro gBarKe gBarKe' RKe
  have hRKe : RKe.PosSemidef :=
    posSemidef_ofReal_smul hbarKe (Matrix.posSemidef_conjTranspose_mul_self F)
  have htrR : RKe.trace.re = barBetaKe * simTraceGain F := by
    rw [simTraceGain_apply, Matrix.trace_mul_comm F Fᴴ]; simp [RKe, Matrix.trace_smul]
  have h1 := (re_sesquilinear_los_le hkappa hbarKe F zBarKe hSigma').trans_eq (by rw [htrSigma'])
  have h2 := (trace_re_mul_le_mul_trace_re hRKe hSigma').trans_eq (by rw [htrR, htrSigma'])
  have h3 : ‖star gBarKe ⬝ᵥ gBarKe'‖ ^ 2 ≤
      (kappa * barBetaKe * losTraceGain F zBarKe) *
        (kappa * barBetaKe' * losTraceGain F zBarKe') := by
    rw [← sum_norm_sq_losChannelMean_eq hkappa hbarKe F zBarKe,
      ← sum_norm_sq_losChannelMean_eq hkappa hbarKe' F zBarKe']
    exact norm_sq_dotProduct_le_sum_sq gBarKe gBarKe'
  have h4 := (re_sesquilinear_los_le hkappa hbarKe' F zBarKe' hRKe).trans_eq (by rw [htrR])
  rw [eq_Exgmjwemjp_orthPilot_exact barBetaKe barBetaKe' kappa F zBarKe zBarKe' hbarKe hSigma'
    alphaPMRTKe', heOrthCrossCoeff_apply]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- Exact Appendix C Eq. (56) (`\label{eq:thirdExp}`) for ALL antenna counts `N ≥ 1`
(exact for the isotropic PPZF precoder `w_I`, with no `B_m` projection gap). -/
theorem eq_thirdExp_irCross {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {S N : ℕ} (_hN : 0 < N) {kappa barBetaKe : ℝ} (hkappa : 0 ≤ kappa)
    (hbarBeta : 0 ≤ barBetaKe) (F : Matrix (Fin S) (Fin N) ℂ) (zBarKe : Fin S → ℂ)
    (w : W → Fin N → ℂ) (hw : ∀ n, MemLp (fun x ↦ w x n) 2 μW)
    (hiso : ∀ n₁ n₂ : Fin N, ∫ x, w x n₁ * star (w x n₂) ∂μW =
      if n₁ = n₂ then ((1 / (N : ℝ) : ℝ) : ℂ) else 0) :
    ∫ p : (Fin N → ℂ) × W, ‖star p.1 ⬝ᵥ w p.2‖ ^ 2
        ∂((channelLaw barBetaKe kappa F zBarKe).prod μW) =
      (1 / (N : ℝ)) * heIrCrossCoeff kappa barBetaKe F zBarKe := by
  rw [channelLaw_def, heIrCrossCoeff_apply]
  let gBarKe := losChannelMean barBetaKe kappa F zBarKe
  let RKe : Matrix (Fin N) (Fin N) ℂ := ((barBetaKe : ℝ) : ℂ) • (Fᴴ * F)
  let μG := properComplexGaussianMeasure gBarKe RKe
  let Ciso : Matrix (Fin N) (Fin N) ℂ := ((1 / (N : ℝ) : ℝ) : ℂ) • 1
  have hRKe : RKe.PosSemidef :=
    posSemidef_ofReal_smul hbarBeta (Matrix.posSemidef_conjTranspose_mul_self F)
  have hp_int : Integrable (fun p : (Fin N → ℂ) × W ↦ ‖star p.1 ⬝ᵥ w p.2‖ ^ 2) (μG.prod μW) := by
    have h2 : Integrable (fun x : W ↦ ∑ n : Fin N, ‖w x n‖ ^ 2) μW :=
      integrable_finsetSum Finset.univ fun n _ ↦ (hw n).integrable_norm_pow (by positivity)
    have haes : AEStronglyMeasurable (fun p : (Fin N → ℂ) × W ↦ star p.1 ⬝ᵥ w p.2)
        (μG.prod μW) := by
      simp only [dotProduct, Pi.star_apply]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun n _ ↦ AEStronglyMeasurable.mul
        ((continuous_apply n).star.aestronglyMeasurable.comp_fst)
        ((hw n).aestronglyMeasurable.comp_snd)
    refine ((ProbabilityTheory.integrable_sum_norm_sq_properComplexGaussianMeasure gBarKe
      RKe).mul_prod h2).mono' (haes.norm.pow 2) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_dotProduct_le_sum_sq p.1 (w p.2)
  have hid (g : Fin N → ℂ) :
      ∫ x, ‖star g ⬝ᵥ w x‖ ^ 2 ∂μW = (1 / (N : ℝ)) * ∑ n : Fin N, ‖g n‖ ^ 2 := by
    have hcov (n₁ n₂ : Fin N) : ∫ x, w x n₁ * star (w x n₂) ∂μW = Ciso n₁ n₂ := by
      rw [hiso n₁ n₂]; by_cases h : n₁ = n₂ <;> simp [Ciso, h]
    rw [(integral_norm_sq_dotProduct_of_cov μW Ciso hw hcov g).2]
    simp only [Ciso, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_self_eq_ofReal_sum_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [integral_prod _ hp_int]; simp_rw [hid, integral_const_mul]
  rw [ProbabilityTheory.integral_sum_norm_sq_properComplexGaussianMeasure gBarKe hRKe,
    sum_norm_sq_losChannelMean_eq hkappa hbarBeta F zBarKe, simTraceGain_apply,
    Matrix.trace_mul_comm F Fᴴ]
  simp only [RKe, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Partition identity proving Eq. (28) (`expectedRfEnergy`) equals `averageRfEnergy`. -/
theorem expectedRfEnergy_eq_averageRfEnergy_of_moments {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD : ℝ)
    (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) (selfExp : Fin M → Fin K_E → ℝ)
    (crossEExp : Fin M → Fin K_E → Fin K_E → ℝ) (crossIExp : Fin M → Fin K_I → Fin K_E → ℝ)
    (ke : Fin K_E) (hke : ke ∈ PsetE ke) (hself : ∀ m, selfExp m ke = dBar m ke)
    (hshared : ∀ m, ∀ ke' ∈ (PsetE ke).erase ke, crossEExp m ke ke' = eBar m ke ke')
    (horth : ∀ m, ∀ ke' ∈ Finset.univ \ PsetE ke, crossEExp m ke ke' = fBar m ke ke')
    (hir : ∀ m ki, crossIExp m ki ke = (1 / (N : ℝ)) * hBar m ke) :
    expectedRfEnergy tau tauC sigmaSq rhoD a etaI etaE selfExp crossEExp crossIExp ke =
      averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a etaI etaE ke := by
  rw [expectedRfEnergy_apply, averageRfEnergy_apply]
  have hpart := finset_univ_erase_eq_union_sdiff hke
  have hs1 : ∑ m : Fin M, (1 - a m) * etaE m ke * selfExp m ke =
      ∑ m : Fin M, (1 - a m) * etaE m ke * dBar m ke :=
    Finset.sum_congr rfl fun m _ ↦ by rw [hself m]
  have hs2 :
      (∑ ke' ∈ Finset.univ.erase ke, ∑ m : Fin M, (1 - a m) * etaE m ke' * crossEExp m ke ke') =
      (∑ m : Fin M, ∑ ke' ∈ (PsetE ke).erase ke, (1 - a m) * etaE m ke' * eBar m ke ke') +
        (∑ m : Fin M, ∑ ke' ∈ Finset.univ \ PsetE ke, (1 - a m) * etaE m ke' * fBar m ke ke') := by
    rw [hpart.1, Finset.sum_union hpart.2, Finset.sum_comm,
      Finset.sum_comm (s := Finset.univ \ PsetE ke)]
    congr 1
    · exact Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun ke' hke' ↦ by rw [hshared m ke' hke']
    · exact Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun ke' hke' ↦ by rw [horth m ke' hke']
  have hs3 : (∑ ki : Fin K_I, ∑ m : Fin M, a m * etaI m ki * crossIExp m ki ke) =
      ∑ m : Fin M, ∑ ki : Fin K_I, a m * etaI m ki * (1 / (N : ℝ)) * hBar m ke := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun ki _ ↦ by rw [hir m ki]; ring
  rw [hs1, hs2, hs3]; ring

/-- Proposition 2 (`\label{Theorem:RF:MRT}`) upper bound for ALL antenna counts `N ≥ 1` in the
unprojected MRT model (`B_m = I_N`, equivalently `K_I = 0` via `pmrtPrecoder_zero_ir`, or
Appendix C's `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N` approximation at line 2884), rather
than projected PMRT with `K_I ≥ 1` (see `counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem expectedRfEnergy_le_averageRfEnergy {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M S N K_I K_E : ℕ} (hN : 0 < N)
    {tau tauC sigmaSq rhoD kappa : ℝ}
    (hpre : 0 ≤ (tauC - tau) * sigmaSq * rhoD) (hkappa : 0 ≤ kappa)
    (PsetE : Fin K_E → Finset (Fin K_E)) (barBetaE : Fin M → Fin K_E → ℝ)
    (hbarBeta : ∀ m ke', 0 ≤ barBetaE m ke') (F : Fin M → Matrix (Fin S) (Fin N) ℂ)
    (zBarE : Fin M → Fin K_E → Fin S → ℂ)
    (SigmaE CerrE : Fin M → Fin K_E → Matrix (Fin N) (Fin N) ℂ)
    (hSigma : ∀ m ke', (SigmaE m ke').PosSemidef) (hCerr : ∀ m ke', (CerrE m ke').PosSemidef)
    (gammaE : Fin M → Fin K_E → ℝ) (htrSigma : ∀ m ke', (SigmaE m ke').trace.re = gammaE m ke')
    (htrCerr : ∀ m ke',
      (CerrE m ke').trace.re = barBetaE m ke' * simTraceGain (F m) - gammaE m ke')
    (alphaPMRT : Fin M → Fin K_E → ℝ) (a : Fin M → ℝ) (ha1 : ∀ m, a m ≤ 1)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) (hetaE : ∀ m ke', 0 ≤ etaE m ke')
    (wI : W → Fin M → Fin K_I → Fin N → ℂ) (hwI : ∀ m ki n, MemLp (fun x ↦ wI x m ki n) 2 μW)
    (hwI_iso : ∀ m ki n₁ n₂, ∫ x, wI x m ki n₁ * star (wI x m ki n₂) ∂μW =
      if n₁ = n₂ then ((1 / (N : ℝ) : ℝ) : ℂ) else 0)
    (ke : Fin K_E) (hke : ke ∈ PsetE ke) (hbarNe : ∀ m, barBetaE m ke ≠ 0)
    (hcol : ∀ m, ∀ ke' ∈ (PsetE ke).erase ke,
      gammaE m ke' = (barBetaE m ke' / barBetaE m ke) ^ 2 * gammaE m ke) :
    let gBar m ke' := losChannelMean (barBetaE m ke') kappa (F m) (zBarE m ke')
    let RKe m := ((barBetaE m ke : ℝ) : ℂ) • ((F m)ᴴ * F m)
    let selfExp m ke' := ∫ p : (Fin N → ℂ) × (Fin N → ℂ),
      ‖star (p.1 + p.2) ⬝ᵥ (alphaPMRT m ke' • p.1)‖ ^ 2
        ∂((properComplexGaussianMeasure (gBar m ke') (SigmaE m ke')).prod
          (properComplexGaussianMeasure 0 (CerrE m ke')))
    let crossEExp m ke0 ke' := if ke' ∈ (PsetE ke0).erase ke0 then
      ∫ p : (Fin N → ℂ) × (Fin N → ℂ), ‖star (gBar m ke0 + p.1 + p.2) ⬝ᵥ
          (alphaPMRT m ke' • (gBar m ke' + (barBetaE m ke' / barBetaE m ke0) • p.1))‖ ^ 2
        ∂((properComplexGaussianMeasure 0 (SigmaE m ke0)).prod
          (properComplexGaussianMeasure 0 (CerrE m ke0)))
      else ∫ p : (Fin N → ℂ) × (Fin N → ℂ), ‖star p.1 ⬝ᵥ (alphaPMRT m ke' • p.2)‖ ^ 2
        ∂((properComplexGaussianMeasure (gBar m ke0) (RKe m)).prod
          (properComplexGaussianMeasure (gBar m ke') (SigmaE m ke')))
    let crossIExp m ki ke0 := ∫ p : (Fin N → ℂ) × W, ‖star p.1 ⬝ᵥ wI p.2 m ki‖ ^ 2
      ∂((channelLaw (barBetaE m ke0) kappa (F m) (zBarE m ke0)).prod μW)
    let dBar m ke' := heSelfCoeff (alphaPMRT m ke') kappa (barBetaE m ke') (F m) (zBarE m ke')
      (gammaE m ke') (fourthMomentSelf (gBar m ke') (SigmaE m ke'))
    let eBar m ke0 ke' := hePilotCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke0)
      (barBetaE m ke') (F m) (zBarE m ke') (gammaE m ke0) (gammaE m ke')
      (fourthMomentPilotCross (barBetaE m ke0) (barBetaE m ke') (gBar m ke0) (gBar m ke')
        (SigmaE m ke0))
    let fBar m ke0 ke' := heOrthCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke0)
      (barBetaE m ke') (F m) (zBarE m ke0) (zBarE m ke') (gammaE m ke')
    let hBar m ke0 := heIrCrossCoeff kappa (barBetaE m ke0) (F m) (zBarE m ke0)
    expectedRfEnergy tau tauC sigmaSq rhoD a etaI etaE selfExp crossEExp crossIExp ke ≤
      averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a etaI etaE ke := by
  intro gBar RKe selfExp crossEExp crossIExp dBar eBar fBar hBar
  have h1 : ∑ m : Fin M, (1 - a m) * etaE m ke * selfExp m ke ≤
      ∑ m : Fin M, (1 - a m) * etaE m ke * dBar m ke := Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left (eq_Exgmjwemj_le hkappa (hbarBeta m ke) (F m) (zBarE m ke)
      (hSigma m ke) (hCerr m ke) (htrSigma m ke) (htrCerr m ke) (alphaPMRT m ke))
      (mul_nonneg (sub_nonneg.mpr (ha1 m)) (hetaE m ke))
  have hpart := finset_univ_erase_eq_union_sdiff hke
  have h2a :
      ∑ ke' ∈ (PsetE ke).erase ke, ∑ m : Fin M, (1 - a m) * etaE m ke' * crossEExp m ke ke' ≤
        ∑ m : Fin M, ∑ ke' ∈ (PsetE ke).erase ke, (1 - a m) * etaE m ke' * eBar m ke ke' := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun ke' hke' ↦ ?_
    dsimp only [crossEExp]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hke' h]
    exact mul_le_mul_of_nonneg_left (eq_Exgmjwemjp_sharedPilot_le hkappa (hbarNe m)
      (hbarBeta m ke') (F m) (zBarE m ke) (zBarE m ke') (hSigma m ke) (hCerr m ke)
      (htrSigma m ke) (htrCerr m ke) (hcol m ke' hke') (alphaPMRT m ke'))
      (mul_nonneg (sub_nonneg.mpr (ha1 m)) (hetaE m ke'))
  have h2b :
      ∑ ke' ∈ Finset.univ \ PsetE ke, ∑ m : Fin M, (1 - a m) * etaE m ke' * crossEExp m ke ke' ≤
        ∑ m : Fin M, ∑ ke' ∈ Finset.univ \ PsetE ke, (1 - a m) * etaE m ke' * fBar m ke ke' := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun ke' hke' ↦ ?_
    have hnot : ke' ∉ (PsetE ke).erase ke :=
      fun hc ↦ (Finset.mem_sdiff.mp hke').2 (Finset.mem_of_mem_erase hc)
    dsimp only [crossEExp]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact mul_le_mul_of_nonneg_left (eq_Exgmjwemjp_orthPilot_le hkappa (hbarBeta m ke)
      (hbarBeta m ke') (F m) (zBarE m ke) (zBarE m ke') (hSigma m ke') (htrSigma m ke')
      (alphaPMRT m ke')) (mul_nonneg (sub_nonneg.mpr (ha1 m)) (hetaE m ke'))
  have h3 : ∑ ki : Fin K_I, ∑ m : Fin M, a m * etaI m ki * crossIExp m ki ke =
      ∑ m : Fin M, ∑ ki : Fin K_I, a m * etaI m ki * (1 / (N : ℝ)) * hBar m ke := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun ki _ ↦ ?_
    dsimp only [crossIExp, hBar]
    rw [eq_thirdExp_irCross μW hN hkappa (hbarBeta m ke) (F m) (zBarE m ke) (fun x ↦ wI x m ki)
      (hwI m ki) (hwI_iso m ki)]; ring
  rw [expectedRfEnergy_apply, averageRfEnergy_apply, hpart.1, Finset.sum_union hpart.2, h3]
  exact mul_le_mul_of_nonneg_left (by linarith) hpre

/-- Exact Proposition 2 (`\label{Theorem:RF:MRT}`) equality at `N = 1` in the unprojected MRT
regime (`B_m = I_N`, equivalently `K_I = 0` via `pmrtPrecoder_zero_ir`, or Appendix C's
`\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N` approximation at line 2884); this `N = 1` equality
does NOT hold for projected PMRT when `K_I ≥ 1` (see
`counterexample_prop2_pmrt_N1_zero_projection`). -/
theorem expectedRfEnergy_eq_averageRfEnergy {W : Type*} [MeasurableSpace W] (μW : Measure W)
    [IsProbabilityMeasure μW] {M S K_I K_E : ℕ} (tau tauC sigmaSq rhoD : ℝ) {kappa : ℝ}
    (hkappa : 0 ≤ kappa) (PsetE : Fin K_E → Finset (Fin K_E)) (barBetaE : Fin M → Fin K_E → ℝ)
    (ke : Fin K_E) (hke : ke ∈ PsetE ke) (hbarNe : ∀ m, barBetaE m ke ≠ 0)
    (hbarBeta : ∀ m ke', 0 ≤ barBetaE m ke') (F : Fin M → Matrix (Fin S) (Fin 1) ℂ)
    (zBarE : Fin M → Fin K_E → Fin S → ℂ)
    (SigmaE CerrE : Fin M → Fin K_E → Matrix (Fin 1) (Fin 1) ℂ)
    (hSigma : ∀ m ke', (SigmaE m ke').PosSemidef) (hCerr : ∀ m ke', (CerrE m ke').PosSemidef)
    (gammaE : Fin M → Fin K_E → ℝ) (htrSigma : ∀ m ke', (SigmaE m ke').trace.re = gammaE m ke')
    (htrCerr : ∀ m ke',
      (CerrE m ke').trace.re = barBetaE m ke' * simTraceGain (F m) - gammaE m ke')
    (alphaPMRT : Fin M → Fin K_E → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (wI : W → Fin M → Fin K_I → Fin 1 → ℂ)
    (hwI : ∀ m ki n, MemLp (fun x ↦ wI x m ki n) 2 μW)
    (hwI_iso : ∀ m ki n₁ n₂, ∫ x, wI x m ki n₁ * star (wI x m ki n₂) ∂μW =
      if n₁ = n₂ then ((1 / ((1 : ℕ) : ℝ) : ℝ) : ℂ) else 0)
    (hcol : ∀ m, ∀ ke' ∈ (PsetE ke).erase ke,
      gammaE m ke' = (barBetaE m ke' / barBetaE m ke) ^ 2 * gammaE m ke) :
    let gBar m ke' := losChannelMean (barBetaE m ke') kappa (F m) (zBarE m ke')
    let RKe m := ((barBetaE m ke : ℝ) : ℂ) • ((F m)ᴴ * F m)
    let selfExp m ke' := ∫ p : (Fin 1 → ℂ) × (Fin 1 → ℂ),
      ‖star (p.1 + p.2) ⬝ᵥ (alphaPMRT m ke' • p.1)‖ ^ 2
        ∂((properComplexGaussianMeasure (gBar m ke') (SigmaE m ke')).prod
          (properComplexGaussianMeasure 0 (CerrE m ke')))
    let crossEExp m ke0 ke' := if ke' ∈ (PsetE ke0).erase ke0 then
      ∫ p : (Fin 1 → ℂ) × (Fin 1 → ℂ), ‖star (gBar m ke0 + p.1 + p.2) ⬝ᵥ
          (alphaPMRT m ke' • (gBar m ke' + (barBetaE m ke' / barBetaE m ke0) • p.1))‖ ^ 2
        ∂((properComplexGaussianMeasure 0 (SigmaE m ke0)).prod
          (properComplexGaussianMeasure 0 (CerrE m ke0)))
      else ∫ p : (Fin 1 → ℂ) × (Fin 1 → ℂ), ‖star p.1 ⬝ᵥ (alphaPMRT m ke' • p.2)‖ ^ 2
        ∂((properComplexGaussianMeasure (gBar m ke0) (RKe m)).prod
          (properComplexGaussianMeasure (gBar m ke') (SigmaE m ke')))
    let crossIExp m ki ke0 := ∫ p : (Fin 1 → ℂ) × W, ‖star p.1 ⬝ᵥ wI p.2 m ki‖ ^ 2
      ∂((channelLaw (barBetaE m ke0) kappa (F m) (zBarE m ke0)).prod μW)
    let dBar m ke' := heSelfCoeff (alphaPMRT m ke') kappa (barBetaE m ke') (F m) (zBarE m ke')
      (gammaE m ke') (fourthMomentSelf (gBar m ke') (SigmaE m ke'))
    let eBar m ke0 ke' := hePilotCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke0)
      (barBetaE m ke') (F m) (zBarE m ke') (gammaE m ke0) (gammaE m ke')
      (fourthMomentPilotCross (barBetaE m ke0) (barBetaE m ke') (gBar m ke0) (gBar m ke')
        (SigmaE m ke0))
    let fBar m ke0 ke' := heOrthCrossCoeff (alphaPMRT m ke') kappa (barBetaE m ke0)
      (barBetaE m ke') (F m) (zBarE m ke0) (zBarE m ke') (gammaE m ke')
    let hBar m ke0 := heIrCrossCoeff kappa (barBetaE m ke0) (F m) (zBarE m ke0)
    expectedRfEnergy tau tauC sigmaSq rhoD a etaI etaE selfExp crossEExp crossIExp ke =
      averageRfEnergy tau tauC sigmaSq rhoD 1 PsetE dBar eBar fBar hBar a etaI etaE ke := by
  intro gBar RKe selfExp crossEExp crossIExp dBar eBar fBar hBar
  refine expectedRfEnergy_eq_averageRfEnergy_of_moments tau tauC sigmaSq rhoD 1 PsetE
    dBar eBar fBar hBar a etaI etaE selfExp crossEExp crossIExp ke hke ?_ ?_ ?_ ?_
  · exact fun m ↦ eq_Exgmjwemj hkappa (hbarBeta m ke) (F m) (zBarE m ke) (hSigma m ke)
      (hCerr m ke) (htrSigma m ke) (htrCerr m ke) (alphaPMRT m ke)
  · intro m ke' hke'; dsimp only [crossEExp]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hke' h]
    exact eq_Exgmjwemjp_sharedPilot hkappa (hbarNe m) (hbarBeta m ke') (F m) (zBarE m ke)
      (zBarE m ke') (hSigma m ke) (hCerr m ke) (htrSigma m ke) (htrCerr m ke) (hcol m ke' hke')
      (alphaPMRT m ke')
  · intro m ke' hke'
    have hnot : ke' ∉ (PsetE ke).erase ke :=
      fun hc ↦ (Finset.mem_sdiff.mp hke').2 (Finset.mem_of_mem_erase hc)
    dsimp only [crossEExp]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact eq_Exgmjwemjp_orthPilot hkappa (hbarBeta m ke) (hbarBeta m ke') (F m) (zBarE m ke)
      (zBarE m ke') (hSigma m ke') (htrSigma m ke') (alphaPMRT m ke')
  · exact fun m ki ↦ eq_thirdExp_irCross μW Nat.one_pos hkappa (hbarBeta m ke) (F m)
      (zBarE m ke) (fun x ↦ wI x m ki) (hwI m ki) (hwI_iso m ki)

/-- Counterexample at `N = 1, K_I = 1, K_E = 1` with genuine passive SIM `F = (1/2) • 1`
(`‖F‖ < 1`), unit-modulus LoS vector `zBar = 1`, positive-definite MMSE covariances
`SigmaKe = (1/20) • 1 > 0` and `CerrKe = (1/5) • 1 > 0`, and unit channel/noise parameters
(`barBeta = 1, kappa = 1, sigmaSq = 1, rhoD = 1, tau = 1, tauC = 2`): for every full-rank
(nonzero) IR channel estimate `GhatI : Matrix (Fin 1) (Fin 1) ℂ` (`GhatI 0 0 ≠ 0`),
`GhatIᴴ * GhatI` has unit determinant and `irNullProjection GhatI = 0`, so true projected PMRT
yields `pmrtPrecoder alpha GhatI GhatE 0 = 0` and zero RF signal energy
(`‖star g ⬝ᵥ pmrtPrecoder alpha GhatI GhatE 0‖ ^ 2 = 0` and projected-PMRT `expectedRfEnergy = 1`,
solely thermal noise), whereas `averageRfEnergy = 471 / 400 > 0` (with positive direct PMRT term
`dBar 0 0 = 71 / 400`). Thus Appendix C's `\mathbb{E}\{\mathbf{B}_m\} = \mathbf{I}_N`
approximation (line 2884) makes Proposition 2 exact at `N = 1` only for unprojected MRT
(`B_m = I_N`, e.g., `K_I = 0` via `pmrtPrecoder_zero_ir`), not for projected PMRT when `K_I ≥ 1`. -/
theorem counterexample_prop2_pmrt_N1_zero_projection :
    let F : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
    let PsetE : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let etaI : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let etaE : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let zBar : Fin 1 → ℂ := fun _ ↦ 1
    let gBar := losChannelMean 1 1 F zBar
    let gamma := mmseGamma 1 1 1 1 1 F
    let SigmaKe := mmseEstCovMatrix 1 1 1 1 1 F
    let CerrKe := mmseErrorCovMatrix 1 1 1 1 1 F
    let dBar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦
      heSelfCoeff 1 1 1 F zBar gamma (fourthMomentSelf gBar SigmaKe)
    let eBar : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦
      hePilotCrossCoeff 1 1 1 1 F zBar gamma gamma
        (fourthMomentPilotCross 1 1 gBar gBar SigmaKe)
    let fBar : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦
      heOrthCrossCoeff 1 1 1 1 F zBar zBar gamma
    let hBar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ heIrCrossCoeff 1 1 F zBar
    let avgE := averageRfEnergy 1 2 1 1 1 PsetE dBar eBar fBar hBar a etaI etaE 0
    ‖F‖ < 1 ∧ (∀ s, ‖zBar s‖ = 1) ∧ SigmaKe.PosDef ∧ CerrKe.PosDef ∧
      0 < dBar 0 0 ∧ dBar 0 0 = 71 / 400 ∧ 0 < avgE ∧ avgE = 471 / 400 ∧
      ∀ (GhatI : Matrix (Fin 1) (Fin 1) ℂ), GhatI 0 0 ≠ 0 →
        IsUnit (GhatIᴴ * GhatI).det ∧ irNullProjection GhatI = 0 ∧
          (∀ (alpha : ℝ) (GhatE : Matrix (Fin 1) (Fin 1) ℂ) (g : Fin 1 → ℂ),
            pmrtPrecoder alpha GhatI GhatE 0 = 0 ∧
              ‖star g ⬝ᵥ pmrtPrecoder alpha GhatI GhatE 0‖ ^ 2 = 0) ∧
          (let selfExpPMRT : Fin 1 → Fin 1 → ℝ := fun _ _ ↦
            ∫ p : (Fin 1 → ℂ) × (Fin 1 → ℂ),
              ‖star (p.1 + p.2) ⬝ᵥ
                pmrtPrecoder 1 GhatI (Matrix.of fun n (_ : Fin 1) ↦ p.1 n) 0‖ ^ 2
              ∂((properComplexGaussianMeasure gBar SigmaKe).prod
                (properComplexGaussianMeasure 0 CerrKe))
          selfExpPMRT 0 0 = 0 ∧
            expectedRfEnergy 1 2 1 1 a etaI etaE selfExpPMRT (fun _ _ _ ↦ 0)
              (fun _ _ _ ↦ 0) 0 = 1 ∧
            expectedRfEnergy 1 2 1 1 a etaI etaE selfExpPMRT (fun _ _ _ ↦ 0)
              (fun _ _ _ ↦ 0) 0 < avgE) := by
  intro F PsetE a etaI etaE zBar gBar gamma SigmaKe CerrKe dBar eBar fBar hBar avgE
  obtain ⟨htrF, _, _, hSig_pd, hCerr_pd, hgam₀, _, hlos, h4⟩ :=
    half_eye_mmse_one (F := F) (zBar := zBar) rfl rfl
  have hgam : gamma = 1 / 20 := hgam₀
  have hdBar : dBar 0 0 = 71 / 400 := by
    dsimp only [dBar]; rw [heSelfCoeff_apply, htrF, hlos, h4, hgam]; norm_num
  have havgE : avgE = 471 / 400 := by
    dsimp only [avgE]; rw [averageRfEnergy_apply]
    simp [PsetE, a, etaE, hdBar]; norm_num
  refine ⟨half_eye_l2_opNorm_lt_one, fun _ ↦ norm_one, hSig_pd, hCerr_pd,
    by rw [hdBar]; norm_num, hdBar, by rw [havgE]; norm_num, havgE, ?_⟩
  intro GhatI hG
  have hdet_eq : (GhatIᴴ * GhatI).det = star (GhatI 0 0) * GhatI 0 0 := by
    rw [Matrix.det_fin_one, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
  have hdet : IsUnit (GhatIᴴ * GhatI).det := by
    rw [hdet_eq]; exact (mul_ne_zero (star_ne_zero.mpr hG) hG).isUnit
  have hUnit : IsUnit (GhatIᴴ * GhatI) := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  have hB0 : irNullProjection GhatI = 0 := by
    have htr := trace_irNullProjection hUnit
    rw [sub_self] at htr
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.trace] using htr
  have hzero (alpha : ℝ) (GhatE : Matrix (Fin 1) (Fin 1) ℂ) (g : Fin 1 → ℂ) :
      pmrtPrecoder alpha GhatI GhatE 0 = 0 ∧
        ‖star g ⬝ᵥ pmrtPrecoder alpha GhatI GhatE 0‖ ^ 2 = 0 := by
    have hpmrt : pmrtPrecoder alpha GhatI GhatE 0 = 0 := by
      rw [pmrtPrecoder_def, pmrtRawPrecoder_def, hB0, Matrix.zero_mul, Matrix.zero_mulVec,
        smul_zero]
    exact ⟨hpmrt, by rw [hpmrt, dotProduct_zero, norm_zero]; norm_num⟩
  refine ⟨hdet, hB0, hzero, ?_⟩
  intro selfExpPMRT
  have hself : selfExpPMRT 0 0 = 0 := by
    dsimp only [selfExpPMRT]
    simp_rw [fun p : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦
      (hzero 1 (Matrix.of fun n _ ↦ p.1 n) (p.1 + p.2)).2]
    exact integral_zero _ _
  have hexp : expectedRfEnergy 1 2 1 1 a etaI etaE selfExpPMRT (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0) 0 = 1 := by
    rw [expectedRfEnergy_apply]; simp [a, etaI, etaE, hself]; norm_num
  exact ⟨hself, hexp, by rw [hexp, havgE]; norm_num⟩

/-- Counterexample with passive `‖F‖ < 1`, unit-modulus `zBar`, `kappa = 1`, positive MMSE
covariances `SigmaKe = (1/20) • 1 > 0` and `CerrKe = (1/5) • 1 > 0` showing Proposition 2's
printed `dBar` missing `+` (`3 / 25`) differs from Eq. (53) (`71 / 400`). -/
theorem counterexample_prop2_dBar_missing_plus :
    let F : Matrix (Fin 1) (Fin 1) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
    let zBar : Fin 1 → ℂ := fun _ ↦ 1
    let SigmaKe := mmseEstCovMatrix 1 1 1 1 1 F
    let CerrKe := mmseErrorCovMatrix 1 1 1 1 1 F
    let gamma := mmseGamma 1 1 1 1 1 F
    let gBar := losChannelMean 1 1 F zBar
    let exactSelf := ∫ p : (Fin 1 → ℂ) × (Fin 1 → ℂ), ‖star (p.1 + p.2) ⬝ᵥ ((1 : ℝ) • p.1)‖ ^ 2
      ∂((properComplexGaussianMeasure gBar SigmaKe).prod (properComplexGaussianMeasure 0 CerrKe))
    let paperDBar := (1 : ℝ) ^ 2 *
      ((1 * simTraceGain F - gamma) * ((1 * 1 * losTraceGain F zBar) * gamma) +
        fourthMomentSelf gBar SigmaKe)
    ‖F‖ < 1 ∧ (∀ s, ‖zBar s‖ = 1) ∧ SigmaKe.PosDef ∧ CerrKe.PosDef ∧ gamma = 1 / 20 ∧
      exactSelf = heSelfCoeff 1 1 1 F zBar gamma (fourthMomentSelf gBar SigmaKe) ∧
      exactSelf = 71 / 400 ∧ paperDBar = 3 / 25 ∧ exactSelf ≠ paperDBar := by
  intro F zBar SigmaKe CerrKe gamma gBar exactSelf paperDBar
  obtain ⟨htrF₀, hSig₀, hCerr₀, hSig_pd, hCerr_pd, hgam₀, _, hlos, h4⟩ :=
    half_eye_mmse_one (F := F) (zBar := zBar) rfl rfl
  have htrF : simTraceGain F = 1 / 4 := htrF₀
  have hSig : SigmaKe = ((1 / 20 : ℝ) : ℂ) • 1 := hSig₀
  have hCerr : CerrKe = ((1 / 5 : ℝ) : ℂ) • 1 := hCerr₀
  have hgam : gamma = 1 / 20 := hgam₀
  have hex : exactSelf = heSelfCoeff 1 1 1 F zBar gamma (fourthMomentSelf gBar SigmaKe) :=
    eq_Exgmjwemj (gammaKe := gamma) (F := F) (SigmaKe := SigmaKe) (CerrKe := CerrKe)
      zero_le_one zero_le_one zBar hSig_pd.posSemidef hCerr_pd.posSemidef
      (by rw [hSig, hgam]; simp [Matrix.trace])
      (by rw [hCerr, htrF, hgam]; simp [Matrix.trace]; norm_num)
      1
  have hval : exactSelf = 71 / 400 := by
    rw [hex, heSelfCoeff_apply, htrF, hlos, h4, hgam]; norm_num
  have hpf : paperDBar = 3 / 25 := by
    dsimp only [paperDBar]; rw [htrF, hlos, h4, hgam]; norm_num
  exact ⟨half_eye_l2_opNorm_lt_one, fun _ ↦ norm_one, hSig_pd, hCerr_pd, hgam, hex, hval, hpf,
    by rw [hval, hpf]; norm_num⟩

/-- Counterexample showing `ke' ∉ (PsetE ke).erase ke` falsely includes `ke' = ke`. -/
theorem counterexample_prop2_orthPilot_index_set :
    let PsetE : Fin 2 → Finset (Fin 2) := fun _ ↦ {0, 1}
    let ke : Fin 2 := 0
    ke ∉ (PsetE ke).erase ke ∧ ke ∈ Finset.univ.filter (fun ke' ↦ ke' ∉ (PsetE ke).erase ke) ∧
      (Finset.univ \ PsetE ke) = ∅ ∧
      (PsetE ke).erase ke ∪ (Finset.univ \ PsetE ke) = Finset.univ.erase ke := by
  intro PsetE ke
  refine ⟨Finset.notMem_erase ke _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.notMem_erase ke _⟩, ?_,
    (finset_univ_erase_eq_union_sdiff (by simp [PsetE, ke] : ke ∈ PsetE ke)).1.symm⟩
  ext x; fin_cases x <;> simp [PsetE]

end Papers.arxiv_2602_20983
