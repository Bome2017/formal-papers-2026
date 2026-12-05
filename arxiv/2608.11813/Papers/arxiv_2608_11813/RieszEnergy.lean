module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung-Soo Byun, Yong-Woo Lee, Eui Yoo,
   "Confinement transitions in half-space constrained Riesz gases", arXiv:2608.11813 (v1),
   https://arxiv.org/abs/2608.11813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11813.RieszEnergyBasic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Riesz Energy Uniqueness, Euler–Lagrange Conditions, and Hypersingular Blow-Up

Completes the variational framework for the weighted Riesz energy functional `I_V[μ]` of
*Confinement transitions in half-space constrained Riesz gases* (`arXiv:2608.11813v1`, standard
Lean axioms):

1. Gaussian spectral representation (`gaussianVecMeasure`, `charFun_gaussianVecMeasure`,
   Gaussian kernel identities for `s > 0`, `s = 0` via Frullani, and `-2 < s < 0`), cross-term
   integrability (`integrable_rieszKernelReal_prod_of_self`), and strict positive definiteness
   (`rieszBilin`, `rieszBilin_sub_nonneg`, `rieszBilin_sub_eq_zero_iff`).
2. Uniqueness (`isRieszEquilibriumMeasure_unique`), Frostman Euler–Lagrange sufficiency
   (`isRieszEquilibriumMeasure_of_eulerLagrange`), Fubini potential symmetry
   (`integral_rieszPotential_eq_rieszBilin`), and variational necessity
   (`not_isRieszEquilibriumMeasure_of_exists_test_measure`,
   `not_isRieszEquilibriumMeasure_of_ball_lt`).
3. Hypersingular hyperplane blow-up (`rieszEnergy_halfSpace_eq_top_of_wallMass_eq_one`,
   `wallMass_lt_one_of_isRieszEquilibriumMeasure_hypersingular`) and wall-mass reduction
   (`rieszEnergy_halfSpace_eq_wall_of_wallMass_eq_one`, `eq_confinedMeasure_of_wallMass_eq_one`).

## Source correspondence & errata

`main.tex` (`arXiv:2608.11813v1`): Sections 2–4 (`eq:EL condition`
and hypersingular blow-up). Errata: None.
-/

public section

namespace Papers.arxiv_2608_11813

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### Section 1: Gaussian Spectral Representation & Strict Positive Definiteness -/

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private lemma rieszKernelReal_prod_meas {d : ℕ} (s : ℝ) :
    Measurable fun p : Euc d × Euc d ↦ rieszKernelReal s (p.1 - p.2) :=
  (measurable_rieszKernelReal s).comp (measurable_fst.sub measurable_snd)
/-- Centered isotropic Gaussian probability measure on `ℝ^d` with coordinate variance `2 * t`
(for `t > 0`), having characteristic function `z ↦ exp (-t * ‖z‖ ^ 2)`. -/
noncomputable def gaussianVecMeasure (d : ℕ) (t : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 (2 * t).toNNReal).map
    (WithLp.toLp 2)
/-- Definitional unfolding of `gaussianVecMeasure`. -/
theorem gaussianVecMeasure_def (d : ℕ) (t : ℝ) : gaussianVecMeasure d t =
    (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 (2 * t).toNNReal).map
      (WithLp.toLp 2) := by rfl
/-- `gaussianVecMeasure d t` is a probability measure. -/
instance instIsProbabilityMeasureGaussianVecMeasure (d : ℕ) (t : ℝ) :
    IsProbabilityMeasure (gaussianVecMeasure d t) :=
  ⟨by rw [gaussianVecMeasure_def, Measure.map_apply
    (PiLp.volume_preserving_toLp (Fin d)).measurable MeasurableSet.univ]; simp⟩
/-- Characteristic function of `gaussianVecMeasure d t`:
`charFun (gaussianVecMeasure d t) z = Real.exp (-t * ‖z‖ ^ 2)` for `t ≥ 0`. -/
theorem charFun_gaussianVecMeasure (d : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin d)) :
    charFun (gaussianVecMeasure d t) z = ((Real.exp (-t * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [gaussianVecMeasure_def, charFun_pi]
  have hterm (i : Fin d) : charFun (ProbabilityTheory.gaussianReal 0 (2 * t).toNNReal) (z i) =
      Complex.exp (-((t * z i ^ 2 : ℝ) : ℂ)) := by
    rw [ProbabilityTheory.charFun_gaussianReal, Real.coe_toNNReal (2 * t) (by linarith)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_mul]
    congr 1; push_cast; ring
  simp_rw [hterm, ← Complex.exp_sum, Finset.sum_neg_distrib, ← Complex.ofReal_sum,
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, ← Complex.ofReal_neg, Complex.ofReal_exp]
  congr 2; ring
private lemma gaussianVecMeasure_ac_iff {d : ℕ} {t : ℝ} (ht : 0 < t) :
    gaussianVecMeasure d t ≪ volume ∧ volume ≪ gaussianVecMeasure d t := by
  have hp := (Real.toNNReal_pos.mpr (mul_pos two_pos ht)).ne'
  have hm := (PiLp.volume_preserving_toLp (Fin d)).measurable
  have h1 := (Measure.AbsolutelyContinuous.pi fun _ : Fin d ↦
    ProbabilityTheory.gaussianReal_absolutelyContinuous 0 hp).map hm
  have h2 := (Measure.AbsolutelyContinuous.pi fun _ : Fin d ↦
    ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 hp).map hm
  rw [show (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) = volume from rfl,
    (PiLp.volume_preserving_toLp (Fin d)).map_eq, ← gaussianVecMeasure_def] at h1 h2
  exact ⟨h1, h2⟩
/-- `gaussianVecMeasure d t` is absolutely continuous with respect to `volume` for `t > 0`. -/
theorem gaussianVecMeasure_absolutelyContinuous_volume (d : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussianVecMeasure d t ≪ volume := (gaussianVecMeasure_ac_iff ht).1
/-- Lebesgue `volume` is absolutely continuous with respect to `gaussianVecMeasure d t` for
`t > 0`. -/
theorem volume_absolutelyContinuous_gaussianVecMeasure (d : ℕ) {t : ℝ} (ht : 0 < t) :
    volume ≪ gaussianVecMeasure d t := (gaussianVecMeasure_ac_iff ht).2
/-- Any `volume`-null set has `gaussianVecMeasure d t`-measure zero for `t > 0`. -/
theorem gaussianVecMeasure_null_of_volume_null {d : ℕ} {t : ℝ} (ht : 0 < t)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : volume S = 0) : gaussianVecMeasure d t S = 0 :=
  gaussianVecMeasure_absolutelyContinuous_volume d ht hS
/-- If the squared `L^2(gaussianVecMeasure d t)` distance between `charFun μ` and `charFun ν`
vanishes for some `t > 0`, then `charFun μ = charFun ν` everywhere. -/
theorem charFun_eq_of_integral_norm_sq_gaussianVecMeasure_eq_zero {d : ℕ} {t : ℝ} (ht : 0 < t)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h0 : ∫ z, ‖charFun μ z - charFun ν z‖ ^ 2 ∂(gaussianVecMeasure d t) = 0) :
    charFun μ = charFun ν := by
  have hc : Continuous (fun z ↦ ‖charFun μ z - charFun ν z‖ ^ 2) :=
    (continuous_charFun.sub continuous_charFun).norm.pow 2
  have hi : Integrable (fun z ↦ ‖charFun μ z - charFun ν z‖ ^ 2) (gaussianVecMeasure d t) :=
    (integrable_const ((μ.real univ + ν.real univ) ^ 2)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀
        (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (norm_charFun_le z)
          (norm_charFun_le z))) 2))
  have := (volume_absolutelyContinuous_gaussianVecMeasure d ht).isOpenPosMeasure
  funext z; have hz := congrFun ((hc.ae_eq_iff_eq _ continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi).mp h0)) z
  rwa [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hz

/-! #### Gaussian Integral Representations of the Riesz Kernel -/
private lemma mul_rpow_sub_one {t a : ℝ} (ht : 0 < t) : t * t ^ (a - 1) = t ^ a := by
  nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht, add_sub_cancel]
private lemma one_sub_exp_neg_nonneg_le {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ min 1 u :=
  ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)],
    le_min (by linarith [Real.exp_pos (-u)]) (by linarith [Real.add_one_le_exp (-u)])⟩
private lemma abs_exp_neg_sub_one_le {t r : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-t * r ^ 2) - 1| ≤ min 1 (t * r ^ 2) := by
  have h := one_sub_exp_neg_nonneg_le (mul_nonneg ht (sq_nonneg r))
  rw [abs_sub_comm, abs_of_nonneg (by simpa [neg_mul] using h.1)]; simpa [neg_mul] using h.2
private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
    abs_of_nonpos (sub_nonpos.mpr hab)]
  have h1 := one_sub_exp_neg_nonneg_le (by linarith : 0 ≤ b - a)
  nlinarith [Real.exp_pos (-a), Real.exp_le_one_iff.mpr (by linarith : -a ≤ 0), h1.1,
    h1.2.trans (min_le_right _ _), show Real.exp (-a) - Real.exp (-b) = Real.exp (-a) *
      (1 - Real.exp (-(b - a))) by rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) :=
  IntegrableOn.congr_fun (((integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) 0 hr).mpr (by
      rw [mul_zero]; exact Real.GammaIntegral_convergent ha)).const_mul (r ^ (-(a - 1))))
    (fun t (ht : 0 < t) ↦ by
      rw [Real.mul_rpow hr.le ht.le, mul_left_comm (r ^ (-(a - 1))), ← mul_assoc (r ^ (-(a - 1))),
        ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]; ring) measurableSet_Ioi
/-- Gaussian integral identity for `r ^ (-s)` when `0 < s` and `0 < r`. -/
theorem rpow_neg_eq_gamma_integral {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : r ^ (-s) =
    (Real.Gamma (s / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t * r ^ 2) := by
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s / 2) (r := r ^ 2)
    (by positivity) (sq_pos_of_pos hr)
  have hp : (1 / r ^ 2) ^ (s / 2) = r ^ (-s) := by
    rw [one_div, Real.inv_rpow (sq_nonneg r), ← Real.rpow_neg (sq_nonneg r),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ by rw [show -_ * r ^ 2 = -(r ^ 2 * _)
    by ring]), hi, hp, mul_comm (r ^ (-s)), ← mul_assoc,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos (by positivity)).ne', one_mul]
/-- Gaussian integral representation of `rieszKernelReal s x` for `0 < s` and `x ≠ 0`. -/
theorem rieszKernelReal_eq_gaussian_integral_pos {d : ℕ} {s : ℝ} (hs : 0 < s)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : rieszKernelReal s x =
    (s * Real.Gamma (s / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) := by
  rw [rieszKernelReal_of_ne_zero hs.ne', rpow_neg_eq_gamma_integral hs (norm_pos_iff.mpr hx),
    one_div, mul_inv, mul_assoc]
private lemma integrableOn_frullani_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t * a) - Real.exp (-t * b)) / t) (Ioi 0) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ (Real.exp (-t * a) - Real.exp (-t * b)) / t)
      volume := (by fun_prop : Measurable _).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ((integrableOn_const (C := |a - b|)
    (hs := measure_Ioc_lt_top.ne)).mono' hm.restrict ((ae_restrict_mem measurableSet_Ioc).mono
      fun t h ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos h.1, div_le_iff₀ h.1, neg_mul, neg_mul]
        exact (abs_exp_neg_sub_exp_neg_le (mul_nonneg h.1.le ha.le) (mul_nonneg h.1.le
          hb.le)).trans (by rw [← mul_sub, abs_mul, abs_of_pos h.1, mul_comm])))
    (((integrableOn_exp_mul_Ioi (a := -a) (by linarith) 1).add (integrableOn_exp_mul_Ioi
      (a := -b) (by linarith) 1)).mono' hm.restrict ((ae_restrict_mem measurableSet_Ioi).mono
      fun t (ht1 : 1 < t) ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans ht1),
          div_le_iff₀ (zero_lt_one.trans ht1)]
        refine (abs_sub _ _).trans (le_trans (by rw [Real.abs_exp, Real.abs_exp]) ?_)
        dsimp only [Pi.add_apply]; rw [show -t * a = -a * t by ring, show -t * b = -b * t by ring]
        exact le_mul_of_one_le_right (by positivity) ht1.le))
/-- Frullani integral identity for `-Real.log r` (`s = 0`, `r > 0`). -/
theorem neg_log_eq_frullani_integral {r : ℝ} (hr : 0 < r) : -Real.log r =
    (1 / 2) * ∫ t in Ioi (0 : ℝ), (Real.exp (-t * r ^ 2) - Real.exp (-t)) / t := by
  have hfr := Frullani.integral_Ioi_eq ((Real.continuous_exp.comp
    continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi) (sq_pos_of_pos hr) one_pos
    (by simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.comp
      (continuousAt_neg (x := (0 : ℝ)))).mono_left nhdsWithin_le_nhds)
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) (IntegrableOn.congr_fun
      (integrableOn_frullani_exp (sq_pos_of_pos hr) one_pos) (fun _ _ ↦ by
        simp only [smul_eq_mul, one_mul, mul_one, Function.comp_apply, div_eq_inv_mul]
        rw [show -_ * r ^ 2 = -(r ^ 2 * _) by ring]) measurableSet_Ioi)
  simp only [smul_eq_mul, Function.comp_apply, one_mul, sub_zero] at hfr
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ show (Real.exp (-_ * r ^ 2) -
    Real.exp (-_)) / _ = _⁻¹ * (Real.exp (-(r ^ 2 * _)) - Real.exp (-_)) by ring_nf), hfr,
    mul_one, Real.log_div one_ne_zero (pow_ne_zero 2 hr.ne'), Real.log_one, zero_sub,
    Real.log_pow, Nat.cast_ofNat]; ring
/-- Frullani Gaussian integral representation of `rieszKernelReal 0 x` for `x ≠ 0`. -/
theorem rieszKernelReal_zero_eq_frullani_integral {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : rieszKernelReal 0 x =
    (1 / 2) * ∫ t in Ioi (0 : ℝ), (Real.exp (-t * ‖x‖ ^ 2) - Real.exp (-t)) / t := by
  rw [rieszKernelReal_zero, neg_log_eq_frullani_integral (norm_pos_iff.mpr hx)]
/-- Gaussian integral identity for `(1 / s) * r ^ (-s)` when `-2 < s < 0` and `0 < r`. -/
theorem inv_mul_rpow_neg_eq_gamma_integral {s r : ℝ} (hs_low : -2 < s) (hs_high : s < 0)
    (hr : 0 < r) : (1 / s) * r ^ (-s) = (2 * Real.Gamma (1 + s / 2))⁻¹ *
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t * r ^ 2) - 1) * t ^ (s / 2 - 1) := by
  let F (t : ℝ) : ℝ := (2 / s) * (Real.exp (-t * r ^ 2) - 1) * t ^ (s / 2)
  have h2s : |2 / s| = 2 / (-s) := by rw [abs_div, abs_of_pos two_pos, abs_of_neg hs_high]
  have h2s_nn : 0 ≤ 2 / (-s) := div_nonneg zero_le_two (by linarith)
  have hF_bd {t : ℝ} (ht : 0 ≤ t) :
      ‖F t‖ = (2 / (-s)) * |Real.exp (-t * r ^ 2) - 1| * t ^ (s / 2) := by
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht _), h2s]
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [ContinuousWithinAt, show F 0 = 0 by simp [F], tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 ≤ t) ↦ ?_)
      (by simpa [Real.zero_rpow (by linarith : 1 + s / 2 ≠ 0)] using
        (((continuous_const (y := 2 / (-s) * r ^ 2)).mul (continuous_id.rpow_const fun _ ↦
          Or.inr (by linarith : 0 ≤ 1 + s / 2))).tendsto 0).mono_left nhdsWithin_le_nhds)
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simp [F, Real.zero_rpow (by linarith : 1 + s / 2 ≠ 0)]
    rw [hF_bd ht]; refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((abs_exp_neg_sub_one_le ht).trans (min_le_right _ _)) h2s_nn)
      (Real.rpow_nonneg ht _)).trans_eq (by
        dsimp only [Pi.mul_apply]; rw [Real.rpow_add ht0 1 (s / 2), Real.rpow_one]; ring)
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (-(2 / s) * r ^ 2 *
      (t ^ ((1 + s / 2) - 1) * Real.exp (-(r ^ 2 * t))) +
      (Real.exp (-t * r ^ 2) - 1) * t ^ (s / 2 - 1)) t := fun t (ht : 0 < t) ↦ by
    convert (((((hasDerivAt_neg t).mul_const (r ^ 2)).exp.sub_const 1).const_mul (2 / s))).mul
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')) using 1
    rw [show t ^ ((1 + s / 2) - 1) = t ^ (s / 2) by congr 1; ring]; field_simp [hs_high.ne]
  have hF_top : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [mul_zero] using
        (tendsto_rpow_neg_atTop (show 0 < -(s / 2) by linarith)).const_mul (2 / (-s)))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [hF_bd ht.le]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h2s_nn
      ((abs_exp_neg_sub_one_le ht.le).trans (min_le_left _ _))) (Real.rpow_nonneg ht.le _)
  have hint1 := (integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 + s / 2) (by linarith)
    (sq_pos_of_pos hr)).const_mul (-(2 / s) * r ^ 2)
  have hint2 : IntegrableOn (fun t : ℝ ↦ (Real.exp (-t * r ^ 2) - 1) * t ^ (s / 2 - 1))
      (Ioi 0) := by
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ (Real.exp (-t * r ^ 2) - 1) * t ^ (s / 2 - 1))
        volume := (by fun_prop : Measurable _).aestronglyMeasurable
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    refine IntegrableOn.union ((((intervalIntegral.intervalIntegrable_rpow' (r := s / 2) (a := 0)
      (b := 1) (by linarith)).1).const_mul (r ^ 2)).mono' hm.restrict
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ⟨ht0, _⟩ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
          exact (mul_le_mul_of_nonneg_right ((abs_exp_neg_sub_one_le ht0.le).trans
            (min_le_right _ _)) (Real.rpow_nonneg ht0.le _)).trans_eq
            (by rw [mul_comm t, mul_assoc, mul_rpow_sub_one ht0, mul_comm])))
      (((integrableOn_Ioi_rpow_iff (s := s / 2 - 1) one_pos).mpr (by linarith)).mono' hm.restrict
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht1 : 1 < t) ↦ by
          have ht0 := zero_lt_one.trans ht1
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _)
            ((abs_exp_neg_sub_one_le ht0.le).trans (min_le_left _ _))))
  have hadd := (integral_add hint1 hint2).symm.trans
    (integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv (hint1.add hint2) hF_top)
  simp only [F, neg_zero, zero_mul, Real.exp_zero, sub_self, mul_zero] at hadd
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 + s / 2) (r := r ^ 2)
    (by linarith) (sq_pos_of_pos hr)] at hadd
  have hI : ∫ t in Ioi (0 : ℝ), (Real.exp (-t * r ^ 2) - 1) * t ^ (s / 2 - 1) =
      (2 / s) * r ^ 2 * (1 / r ^ 2) ^ (1 + s / 2) * Real.Gamma (1 + s / 2) := by linarith
  rw [hI, mul_assoc (2 / s) (r ^ 2), show r ^ 2 * (1 / r ^ 2) ^ (1 + s / 2) = r ^ (-s) by
    rw [one_div, Real.inv_rpow (sq_nonneg r), ← Real.rpow_neg (sq_nonneg r),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, mul_comm, ← Real.rpow_add hr]
    congr 1; ring]
  field_simp [hs_high.ne]; rw [show (2 + s) / 2 = 1 + s / 2 by ring]
  exact (div_self (Real.Gamma_pos_of_pos (by linarith)).ne').symm
/-- Gaussian integral representation of `rieszKernelReal s x` for all `x` when `-2 < s < 0`. -/
theorem rieszKernelReal_eq_gaussian_integral_neg {d : ℕ} {s : ℝ} (hs_low : -2 < s)
    (hs_high : s < 0) (x : EuclideanSpace ℝ (Fin d)) : rieszKernelReal s x =
    (2 * Real.Gamma (1 + s / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t * ‖x‖ ^ 2) - 1) * t ^ (s / 2 - 1) := by
  by_cases hx : x = 0
  · subst hx; simp [rieszKernelReal_of_ne_zero hs_high.ne, Real.zero_rpow (by linarith : -s ≠ 0)]
  · rw [rieszKernelReal_of_ne_zero hs_high.ne,
      inv_mul_rpow_neg_eq_gamma_integral hs_low hs_high (norm_pos_iff.mpr hx)]

/-! #### Characteristic Function Fubini Formula & Cross-Term Integrability -/
private lemma exp_neg_mul_sq_le_one {t r : ℝ} (ht : 0 ≤ t) : Real.exp (-t * r ^ 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))
private lemma integrable_charFun_mul_conj {d : ℕ} (t : ℝ) (ρ₁ ρ₂ : Measure (Euc d))
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    Integrable (fun w ↦ charFun ρ₁ w * starRingEnd ℂ (charFun ρ₂ w)) (gaussianVecMeasure d t) :=
  (integrable_const (1 : ℝ)).mono' (continuous_charFun.mul
    (Complex.continuous_conj.comp continuous_charFun)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by
      simpa [norm_mul, Complex.norm_conj] using mul_le_mul
        (norm_charFun_le_one w) (norm_charFun_le_one w) (norm_nonneg _) zero_le_one)
private lemma integral_exp_neg_mul_norm_sq_eq {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (μ ν : Measure (Euc d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν) =
      ∫ w, (charFun μ w * starRingEnd ℂ (charFun ν w)).re ∂(gaussianVecMeasure d t) := by
  let F (p : Euc d × Euc d) (w : Euc d) : ℂ := Complex.exp (⟪w, p.1 - p.2⟫ * Complex.I)
  have hF : Integrable (Function.uncurry F) ((μ.prod ν).prod (gaussianVecMeasure d t)) :=
    (integrable_const (1 : ℝ)).mono' (by dsimp only [F, Function.uncurry]; fun_prop)
      (ae_of_all _ fun _ ↦ by rw [Function.uncurry_apply_pair, Complex.norm_exp_ofReal_mul_I])
  have hlhs : ∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν) =
      (∫ p, ∫ w, F p w ∂(gaussianVecMeasure d t) ∂(μ.prod ν)).re := by
    have hre := integral_re hF.integral_prod_left; dsimp only [RCLike.re_to_complex] at hre
    refine (integral_congr_ae (ae_of_all _ fun p ↦ ?_)).trans hre
    have hcf := congrArg Complex.re (charFun_gaussianVecMeasure d ht (p.1 - p.2))
    rw [charFun_apply, Complex.ofReal_re] at hcf; exact hcf.symm
  have hrhs : (fun w : Euc d ↦ ∫ p, F p w ∂(μ.prod ν)) =
      fun w ↦ charFun μ w * starRingEnd ℂ (charFun ν w) := funext fun w ↦ by
    simp_rw [show ∀ p : Euc d × Euc d, F p w = Complex.exp (⟪p.1, w⟫ * Complex.I) *
      starRingEnd ℂ (Complex.exp (⟪p.2, w⟫ * Complex.I)) from fun p ↦ by
        dsimp only [F]; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          ← Complex.exp_add, inner_sub_right, real_inner_comm w p.1, real_inner_comm w p.2]
        congr 1; push_cast; ring]
    rw [integral_prod_mul (f := fun x : Euc d ↦ Complex.exp (⟪x, w⟫ * Complex.I))
      (g := fun y : Euc d ↦ starRingEnd ℂ (Complex.exp (⟪y, w⟫ * Complex.I))),
      ← charFun_apply, integral_conj, ← charFun_apply]
  rw [hlhs, integral_integral_swap hF, hrhs]
  exact (integral_re (integrable_charFun_mul_conj t μ ν)).symm
private lemma integrableOn_weighted_charFun_diff {d : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hS_nn : ∀ t ∈ S, 0 ≤ t) {w c : ℝ → ℝ} (μ ν : Measure (Euc d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h1 : IntegrableOn (fun t ↦ w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ) - c t)) S)
    (h2 : IntegrableOn (fun t ↦ w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν) - c t)) S)
    (h3 : IntegrableOn
      (fun t ↦ w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν) - c t)) S) :
    IntegrableOn (fun t ↦ w t *
      ∫ z, ‖charFun μ z - charFun ν z‖ ^ 2 ∂(gaussianVecMeasure d t)) S ∧
      ∫ t in S, w t * ∫ z, ‖charFun μ z - charFun ν z‖ ^ 2 ∂(gaussianVecMeasure d t) =
        (∫ t in S, w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ) - c t)) +
        (∫ t in S, w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν) - c t)) -
        2 * ∫ t in S, w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν) - c t) := by
  have hquad {t : ℝ} (ht : 0 ≤ t) :
      ∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ) +
        ∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν) -
        2 * ∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν) =
        ∫ z, ‖charFun μ z - charFun ν z‖ ^ 2 ∂(gaussianVecMeasure d t) := by
    rw [integral_exp_neg_mul_norm_sq_eq ht μ μ, integral_exp_neg_mul_norm_sq_eq ht ν ν,
      integral_exp_neg_mul_norm_sq_eq ht μ ν]
    have hre (ρ₁ ρ₂ : Measure (Euc d)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
        Integrable (fun z ↦ (charFun ρ₁ z * starRingEnd ℂ (charFun ρ₂ z)).re)
          (gaussianVecMeasure d t) := by
      simpa only [RCLike.re_to_complex] using (integrable_charFun_mul_conj t ρ₁ ρ₂).re
    have hsub := integral_sub ((hre μ μ).add (hre ν ν)) ((hre μ ν).const_mul 2)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hsub
    rw [← integral_const_mul 2 _, ← integral_add (hre μ μ) (hre ν ν), ← hsub]
    refine integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only [Pi.sub_apply]; rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]; ring)
  let g (ρ₁ ρ₂ : Measure (Euc d)) (t : ℝ) :=
    w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ρ₁.prod ρ₂) - c t)
  have hcongr : EqOn (fun t ↦ w t *
      ∫ z, ‖charFun μ z - charFun ν z‖ ^ 2 ∂(gaussianVecMeasure d t))
      (fun t ↦ (g μ μ t + g ν ν t) - 2 * g μ ν t) S := fun t ht ↦ by
    dsimp only [g]; rw [← hquad (hS_nn t ht)]; ring
  refine ⟨((h1.add h2).sub (h3.const_mul 2)).congr_fun hcongr.symm hS, ?_⟩
  have hsub := integral_sub (h1.add h2) (h3.const_mul 2)
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsub
  rw [setIntegral_congr_fun hS hcongr]; dsimp only [g] at hsub ⊢
  rw [hsub, integral_add h1 h2, integral_const_mul 2]
private lemma integrable_norm_sub_sq {d : ℕ} {ρ₁ ρ₂ : Measure (Euc d)}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h1 : Integrable (fun x ↦ ‖x‖ ^ 2) ρ₁) (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) ρ₂) :
    Integrable (fun p : Euc d × Euc d ↦ ‖p.1 - p.2‖ ^ 2) (ρ₁.prod ρ₂) :=
  (((h1.comp_fst ρ₂).add (h2.comp_snd ρ₁)).const_mul 2).mono' (by fun_prop)
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le p.1 p.2) 2,
        sq_nonneg (‖p.1‖ - ‖p.2‖)])
private lemma fubini_weighted_exp_sub {d : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (hS_nn : ∀ t ∈ S, 0 ≤ t) (w c B : ℝ → ℝ) (hw_meas : Measurable w) (hc_meas : Measurable c)
    (hB : IntegrableOn B S) {M : Euc d × Euc d → ℝ} (ρ₁ ρ₂ : Measure (Euc d))
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] (hM : Integrable M (ρ₁.prod ρ₂))
    (hbd : ∀ t ∈ S, ∀ p, |w t * (Real.exp (-t * ‖p.1 - p.2‖ ^ 2) - c t)| ≤ B t * M p) :
    Integrable (fun p ↦ ∫ t in S, w t * (Real.exp (-t * ‖p.1 - p.2‖ ^ 2) - c t)) (ρ₁.prod ρ₂) ∧
      IntegrableOn (fun t ↦ w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ρ₁.prod ρ₂) - c t)) S ∧
      ∫ t in S, w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ρ₁.prod ρ₂) - c t) =
        ∫ p, (∫ t in S, w t * (Real.exp (-t * ‖p.1 - p.2‖ ^ 2) - c t)) ∂(ρ₁.prod ρ₂) := by
  let F (t : ℝ) (p : Euc d × Euc d) : ℝ := w t * (Real.exp (-t * ‖p.1 - p.2‖ ^ 2) - c t)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict S).prod (ρ₁.prod ρ₂)) :=
    (hB.norm.mul_prod hM.norm).mono' ((hw_meas.comp measurable_fst).mul ((by fun_prop : Measurable
      fun q : ℝ × Euc d × Euc d ↦ Real.exp (-q.1 * ‖q.2.1 - q.2.2‖ ^ 2)).sub
      (hc_meas.comp measurable_fst))).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS)).mono fun ⟨t, p⟩ ht ↦ by
        dsimp only [Function.uncurry, F]; simp only [Real.norm_eq_abs]
        exact (hbd t ht p).trans_eq
          (by rw [← abs_of_nonneg ((abs_nonneg _).trans (hbd t ht p)), abs_mul]))
  have hcongr : EqOn (fun t ↦ ∫ p, F t p ∂(ρ₁.prod ρ₂))
      (fun t ↦ w t * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ρ₁.prod ρ₂) - c t)) S :=
    fun t ht ↦ by
      have hexp : Integrable (fun p : Euc d × Euc d ↦ Real.exp (-t * ‖p.1 - p.2‖ ^ 2))
          (ρ₁.prod ρ₂) := (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_neg_mul_sq_le_one (hS_nn t ht))
      dsimp only [F]; rw [integral_const_mul, integral_sub hexp (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ⟨hF_int.integral_prod_right, IntegrableOn.congr_fun hF_int.integral_prod_left hcongr hS,
    by rw [← setIntegral_congr_fun hS hcongr, integral_integral_swap hF_int]⟩
private abbrev ProdRep (d : ℕ) (s c : ℝ) (μ ν : Measure (Euc d)) : Prop :=
  (∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤) ∧
    Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod ν) ∧
    IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) *
      ∫ w, ‖charFun μ w - charFun ν w‖ ^ 2 ∂(gaussianVecMeasure d t)) (Ioi 0) ∧
    ∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod μ) +
        ∫ p, rieszKernelReal s (p.1 - p.2) ∂(ν.prod ν) -
      2 * ∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod ν) = c * ∫ t in Ioi (0 : ℝ),
        t ^ (s / 2 - 1) * ∫ w, ‖charFun μ w - charFun ν w‖ ^ 2 ∂(gaussianVecMeasure d t)
private lemma prod_exp_tail_of_self {d : ℕ} {a : ℝ} (ha : 0 ≤ a) {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nn : ∀ t, a < t → 0 ≤ w t)
    (hw_Ioc : ∀ M : ℕ, IntegrableOn w (Ioc a (a + M)))
    (hw_div : ∫⁻ t in Ioi a, ENNReal.ofReal (w t) = ⊤) {T : Euc d → ℝ} (hT_meas : Measurable T)
    (hT_int_z : ∀ {z : Euc d}, z ≠ 0 →
      IntegrableOn (fun t ↦ w t * Real.exp (-t * ‖z‖ ^ 2)) (Ioi a))
    (hT_eq_int : ∀ {z : Euc d}, z ≠ 0 → T z = ∫ t in Ioi a, w t * Real.exp (-t * ‖z‖ ^ 2))
    {μ ν : Measure (Euc d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_nz : ∀ᵐ p ∂(μ.prod μ), p.1 - p.2 ≠ 0) (hν_nz : ∀ᵐ p ∂(ν.prod ν), p.1 - p.2 ≠ 0)
    (hμ_int : Integrable (fun p ↦ T (p.1 - p.2)) (μ.prod μ))
    (hν_int : Integrable (fun p ↦ T (p.1 - p.2)) (ν.prod ν)) :
    (∀ᵐ p ∂(μ.prod ν), p.1 - p.2 ≠ 0) ∧ Integrable (fun p ↦ T (p.1 - p.2)) (μ.prod ν) ∧
      IntegrableOn (fun t : ℝ ↦ w t *
        ∫ z, ‖charFun μ z - charFun ν z‖ ^ 2 ∂(gaussianVecMeasure d t)) (Ioi a) ∧
      ∫ p, T (p.1 - p.2) ∂(μ.prod μ) + ∫ p, T (p.1 - p.2) ∂(ν.prod ν) -
        2 * ∫ p, T (p.1 - p.2) ∂(μ.prod ν) =
        ∫ t in Ioi a, w t * ∫ z, ‖charFun μ z - charFun ν z‖ ^ 2 ∂(gaussianVecMeasure d t) := by
  let K_M (M : ℕ) (z : Euc d) : ℝ := ∫ t in Ioc a (a + (M : ℝ)), w t * Real.exp (-t * ‖z‖ ^ 2)
  have hwt_nn {t : ℝ} (ht : a < t) (z : Euc d) : 0 ≤ w t * Real.exp (-t * ‖z‖ ^ 2) :=
    mul_nonneg (hw_nn _ ht) (Real.exp_pos _).le
  have hK_m : Measurable (fun q : Euc d × ℝ ↦ w q.2 * Real.exp (-q.2 * ‖q.1‖ ^ 2)) :=
    (hw_meas.comp measurable_snd).mul (by fun_prop)
  have hKM_nn (M : ℕ) (z : Euc d) : 0 ≤ K_M M z :=
    setIntegral_nonneg measurableSet_Ioc fun _ ht ↦ hwt_nn ht.1 z
  have hKM_int (M : ℕ) (z : Euc d) : IntegrableOn (fun t : ℝ ↦ w t * Real.exp (-t * ‖z‖ ^ 2))
      (Ioc a (a + (M : ℝ))) := (hw_Ioc M).mono' (hK_m.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ⟨ht0, _⟩ ↦
      (Real.norm_of_nonneg (hwt_nn ht0 z)).trans_le
        (mul_le_of_le_one_right (hw_nn t ht0) (exp_neg_mul_sq_le_one (ha.trans ht0.le))))
  have hKM_le_T (M : ℕ) {z : Euc d} (hz : z ≠ 0) : K_M M z ≤ T z := (hT_eq_int hz).symm ▸
    setIntegral_mono_set (hT_int_z hz) ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      hwt_nn ht z) (ae_of_all _ fun _ h ↦ Ioc_subset_Ioi_self h)
  have hT_eq (z : Euc d) : (⨆ M : ℕ, ENNReal.ofReal (K_M M z)) =
      if z = 0 then ⊤ else ENNReal.ofReal (T z) := by
    let g (t : ℝ) := ENNReal.ofReal (w t * Real.exp (-t * ‖z‖ ^ 2))
    have hzm : Measurable g := (hw_meas.mul (by fun_prop)).ennreal_ofReal
    dsimp only [K_M]; simp_rw [ofReal_integral_eq_lintegral_ofReal (hKM_int _ z)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ hwt_nn ht.1 z),
      ← lintegral_indicator measurableSet_Ioc]
    have heq_sup : ∫⁻ t, ⨆ M : ℕ, (Ioc a (a + (M : ℝ))).indicator g t = ∫⁻ t in Ioi a, g t := by
      rw [← lintegral_indicator measurableSet_Ioi]; congr 1; ext t
      by_cases ht : a < t; swap; · simp [ht]
      obtain ⟨M, hM⟩ := exists_nat_ge (t - a)
      exact le_antisymm (iSup_le fun _ ↦ indicator_le_indicator_of_subset Ioc_subset_Ioi_self
        (fun _ ↦ bot_le) _) (le_iSup_of_le M (by simp [ht, show t ≤ a + (M : ℝ) by linarith]))
    rw [← lintegral_iSup (fun M ↦ hzm.indicator measurableSet_Ioc) (fun _ _ _ t ↦
      indicator_le_indicator_of_subset (Ioc_subset_Ioc_right (by gcongr)) (fun _ ↦ bot_le) t),
      heq_sup]; by_cases hz : z = 0; · subst hz; simp [g, hw_div]
    simp only [hz, ↓reduceIte, hT_eq_int hz]; exact (ofReal_integral_eq_lintegral_ofReal
      (hT_int_z hz) ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ hwt_nn ht z)).symm
  let H (t : ℝ) : ℝ := w t * ∫ z, ‖charFun μ z - charFun ν z‖ ^ 2 ∂(gaussianVecMeasure d t)
  have hH_nn {t : ℝ} (ht : a < t) : 0 ≤ H t :=
    mul_nonneg (hw_nn t ht) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hfub (ρ₁ ρ₂ : Measure (Euc d)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
      (M : ℕ) := fubini_weighted_exp_sub (measurableSet_Ioc (a := a) (b := a + (M : ℝ)))
    (fun _ ht ↦ ha.trans ht.1.le) w (fun _ ↦ 0) w hw_meas measurable_const (hw_Ioc M) ρ₁ ρ₂
    (integrable_const (1 : ℝ)) fun t ⟨ht0, _⟩ _ ↦ by
      rw [sub_zero, abs_mul, abs_of_pos (Real.exp_pos _), mul_one, abs_of_nonneg (hw_nn t ht0)]
      exact mul_le_of_le_one_right (hw_nn t ht0) (exp_neg_mul_sq_le_one (ha.trans ht0.le))
  have hM_eq (M : ℕ) : IntegrableOn H (Ioc a (a + (M : ℝ))) ∧ ∫ t in Ioc a (a + (M : ℝ)), H t =
      ∫ p, K_M M (p.1 - p.2) ∂(μ.prod μ) + ∫ p, K_M M (p.1 - p.2) ∂(ν.prod ν) -
        2 * ∫ p, K_M M (p.1 - p.2) ∂(μ.prod ν) := by
    obtain ⟨hH, heq⟩ := integrableOn_weighted_charFun_diff measurableSet_Ioc
      (fun _ ht ↦ ha.trans ht.1.le) μ ν (hfub μ μ M).2.1 (hfub ν ν M).2.1 (hfub μ ν M).2.1
    rw [(hfub μ μ M).2.2, (hfub ν ν M).2.2, (hfub μ ν M).2.2] at heq
    exact ⟨hH, by simpa only [sub_zero] using heq⟩
  have hself_bd (ρ : Measure (Euc d)) [IsProbabilityMeasure ρ]
      (htop : ∀ᵐ p ∂(ρ.prod ρ), p.1 - p.2 ≠ 0)
      (hint : Integrable (fun p ↦ T (p.1 - p.2)) (ρ.prod ρ)) (M : ℕ) := integral_mono_ae
    (by simpa only [sub_zero] using (hfub ρ ρ M).1) hint (htop.mono fun _ hp ↦ hKM_le_T M hp)
  let B : ℝ := (∫ p, T (p.1 - p.2) ∂(μ.prod μ) + ∫ p, T (p.1 - p.2) ∂(ν.prod ν)) / 2
  have hKM_prod_le (M : ℕ) : ∫ p, K_M M (p.1 - p.2) ∂(μ.prod ν) ≤ B := by
    have hnn := setIntegral_nonneg (μ := volume) (s := Ioc a (a + (M : ℝ))) measurableSet_Ioc
      fun _ ht ↦ hH_nn ht.1
    rw [(hM_eq M).2] at hnn; dsimp only [B]; linarith [hself_bd μ hμ_nz hμ_int M,
      hself_bd ν hν_nz hν_int M]
  let G (p : Euc d × Euc d) : ℝ≥0∞ := if p.1 - p.2 = 0 then ⊤ else ENNReal.ofReal (T (p.1 - p.2))
  have hKM_m (M) : Measurable (K_M M) := hK_m.stronglyMeasurable.integral_prod_right.measurable
  have hKM_m_pair (M) : Measurable fun p : Euc d × Euc d ↦ ENNReal.ofReal (K_M M (p.1 - p.2)) :=
    ((hKM_m M).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hlint_lt_top : ∫⁻ p, G p ∂(μ.prod ν) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))
    simp_rw [show ∀ p, G p = ⨆ M : ℕ, ENNReal.ofReal (K_M M (p.1 - p.2)) from
      fun p ↦ (hT_eq (p.1 - p.2)).symm]
    rw [lintegral_iSup hKM_m_pair fun _ _ _ p ↦ ENNReal.ofReal_le_ofReal
      (setIntegral_mono_set (hKM_int _ (p.1 - p.2)) ((ae_restrict_mem measurableSet_Ioc).mono
        fun _ ht ↦ hwt_nn ht.1 _) (ae_of_all _ fun _ h ↦ Ioc_subset_Ioc_right (by gcongr) h))]
    exact iSup_le fun M ↦ (ofReal_integral_eq_lintegral_ofReal
      (by simpa only [sub_zero] using (hfub μ ν M).1)
      (ae_of_all _ fun _ ↦ hKM_nn M _)).symm ▸ ENNReal.ofReal_le_ofReal (hKM_prod_le M)
  have hμν_nz : ∀ᵐ p ∂(μ.prod ν), p.1 - p.2 ≠ 0 := (ae_lt_top (Measurable.ite
    ((measurable_fst.sub measurable_snd) (measurableSet_singleton 0)) measurable_const
    (hT_meas.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal) hlint_lt_top.ne).mono
    fun _ hp h0 ↦ by simp [h0] at hp
  have hμν_int : Integrable (fun p ↦ T (p.1 - p.2)) (μ.prod ν) :=
    ⟨(hT_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable, lt_of_le_of_lt
      (lintegral_mono_ae (hμν_nz.mono fun p hp ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ T (p.1 - p.2) from
          (hT_eq_int hp).symm ▸ setIntegral_nonneg measurableSet_Ioi fun _ ht ↦ hwt_nn ht _)]
        simp [G, hp])) hlint_lt_top⟩
  have hb_top : Tendsto (fun M : ℕ ↦ a + (M : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ le_add_of_nonneg_left ha) tendsto_natCast_atTop_atTop
  have hKM_lim (ρ ρ' : Measure (Euc d)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
      (hnz : ∀ᵐ p ∂(ρ.prod ρ'), p.1 - p.2 ≠ 0) (hint : Integrable (fun p ↦ T (p.1 - p.2))
        (ρ.prod ρ')) : Tendsto (fun M : ℕ ↦ ∫ p, K_M M (p.1 - p.2) ∂(ρ.prod ρ')) atTop
      (𝓝 (∫ p, T (p.1 - p.2) ∂(ρ.prod ρ'))) :=
    tendsto_integral_of_dominated_convergence (fun p ↦ T (p.1 - p.2))
      (fun M ↦ ((hKM_m M).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable) hint
      (fun M ↦ hnz.mono fun p hp ↦ (Real.norm_of_nonneg (hKM_nn M _)).trans_le (hKM_le_T M hp))
      (hnz.mono fun p hp ↦ (hT_eq_int hp).symm ▸ (intervalIntegral_tendsto_integral_Ioi a
        (hT_int_z hp) hb_top).congr fun M ↦ intervalIntegral.integral_of_le (by simp))
  have hH_int : IntegrableOn H (Ioi a) := integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (2 * B) a (fun M ↦ (hM_eq M).1) hb_top (Eventually.of_forall fun M ↦ by
      rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_fun measurableSet_Ioc
        fun _ ⟨ht0, _⟩ ↦ Real.norm_of_nonneg (hH_nn ht0), (hM_eq M).2]
      dsimp only [B]; linarith [hself_bd μ hμ_nz hμ_int M, hself_bd ν hν_nz hν_int M,
        (integral_nonneg fun _ ↦ hKM_nn M _ : 0 ≤ ∫ p, K_M M (p.1 - p.2) ∂(μ.prod ν))])
  exact ⟨hμν_nz, hμν_int, hH_int, (tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi a
    hH_int hb_top).congr fun M ↦ intervalIntegral.integral_of_le (by linarith)) ((((hKM_lim μ μ
      hμ_nz hμ_int).add (hKM_lim ν ν hν_nz hν_int)).sub ((hKM_lim μ ν hμν_nz hμν_int).const_mul
      2)).congr fun M ↦ ((hM_eq M).2).symm)).symm⟩
private lemma prodRep_of_self {d : ℕ} {s : ℝ} (hs : -2 < s) {μ ν : Measure (Euc d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_sq : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (hν_sq : Integrable (fun x ↦ ‖x‖ ^ 2) ν)
    (hμ_top : ∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hν_top : ∀ᵐ p ∂(ν.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμ_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod μ))
    (hν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (ν.prod ν)) :
    ∃ c > 0, ProdRep d s c μ ν := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · let c : ℝ := (2 * Real.Gamma (1 + s / 2))⁻¹
    let w0 : ℝ → ℝ := fun t ↦ if t ≤ 1 then t ^ (s / 2) else t ^ (s / 2 - 1)
    have hw0_int : IntegrableOn w0 (Ioi 0) := Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1) ▸
      ((intervalIntegral.intervalIntegrable_rpow' (r := s / 2) (a := 0) (b := 1)
        (by linarith)).1.congr_fun (fun _ ht ↦ by simp [w0, ht.2]) measurableSet_Ioc).union
      (((integrableOn_Ioi_rpow_iff (s := s / 2 - 1) one_pos).mpr (by linarith)).congr_fun
        (fun _ (ht : 1 < _) ↦ by simp [w0, not_le.mpr ht]) measurableSet_Ioi)
    have hker_int : Integrable (fun p : Euc d × Euc d ↦ rieszKernelReal s (p.1 - p.2))
        (μ.prod ν) := (((integrable_const (1 : ℝ)).add (integrable_norm_sub_sq hμ_sq
          hν_sq)).const_mul (1 / (-s))).mono' (rieszKernelReal_prod_meas s).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [rieszKernelReal_of_ne_zero h.ne, Real.norm_eq_abs, abs_mul, abs_of_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _), abs_div, abs_one, abs_of_neg h]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (by linarith))
        dsimp only [Pi.add_apply]; rcases le_or_gt ‖p.1 - p.2‖ 1 with hle | hgt
        · linarith [Real.rpow_le_one (norm_nonneg _) hle (by linarith : 0 ≤ -s),
            sq_nonneg ‖p.1 - p.2‖]
        · have hp := Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : -s ≤ 2)
          rw [Real.rpow_two] at hp; linarith)
    have hfub (ρ₁ ρ₂ : Measure (Euc d)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
        (h1 : Integrable (fun x ↦ ‖x‖ ^ 2) ρ₁) (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) ρ₂) :
        IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) *
            (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ρ₁.prod ρ₂) - 1)) (Ioi 0) ∧
          ∫ p, rieszKernelReal s (p.1 - p.2) ∂(ρ₁.prod ρ₂) = c * ∫ t in Ioi (0 : ℝ),
            t ^ (s / 2 - 1) * (∫ p, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ρ₁.prod ρ₂) - 1) := by
      obtain ⟨_, hiG, hsG⟩ := fubini_weighted_exp_sub measurableSet_Ioi (fun _ ht ↦ ht.le)
        (fun t : ℝ ↦ t ^ (s / 2 - 1)) (fun _ ↦ (1 : ℝ)) w0 (measurable_id.pow_const (s / 2 - 1))
        measurable_const hw0_int ρ₁ ρ₂ ((integrable_norm_sub_sq h1 h2).add (integrable_const 1))
        fun t (ht0 : 0 < t) p ↦ by
          have h1b := abs_exp_neg_sub_one_le (r := ‖p.1 - p.2‖) ht0.le
          dsimp only [Pi.add_apply]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
          rcases le_or_gt t 1 with ht1 | ht1
          · simp only [w0, ht1, ↓reduceIte]
            exact ((mul_le_mul_of_nonneg_left (h1b.trans (min_le_right _ _)) (Real.rpow_nonneg
              ht0.le _)).trans_eq (by rw [← mul_assoc, mul_comm (t ^ (s / 2 - 1)) t,
                mul_rpow_sub_one ht0])).trans (mul_le_mul_of_nonneg_left (by linarith)
              (Real.rpow_nonneg ht0.le _))
          · simp only [w0, not_le.mpr ht1, ↓reduceIte]
            exact (mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (h1b.trans
              (min_le_left _ _))).trans (le_mul_of_one_le_right (Real.rpow_nonneg ht0.le _)
              (by linarith [sq_nonneg ‖p.1 - p.2‖]))
      refine ⟨hiG, ?_⟩
      rw [show (fun p : Euc d × Euc d ↦ rieszKernelReal s (p.1 - p.2)) = fun p ↦ c *
          ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * (Real.exp (-t * ‖p.1 - p.2‖ ^ 2) - 1) from
        funext fun p ↦ (rieszKernelReal_eq_gaussian_integral_neg hs h (p.1 - p.2)).trans
          (congrArg (c * ·) (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _)),
        integral_const_mul, ← hsG]
    obtain ⟨hi_μμ, hs_μμ⟩ := hfub μ μ hμ_sq hμ_sq; obtain ⟨hi_νν, hs_νν⟩ := hfub ν ν hν_sq hν_sq
    obtain ⟨hi_μν, hs_μν⟩ := hfub μ ν hμ_sq hν_sq
    obtain ⟨hH_int, hH_eq⟩ := integrableOn_weighted_charFun_diff measurableSet_Ioi
      (fun _ ht ↦ ht.le) (w := fun t : ℝ ↦ t ^ (s / 2 - 1)) (c := fun _ ↦ 1) μ ν
      hi_μμ hi_νν hi_μν
    refine ⟨c, inv_pos.mpr (mul_pos two_pos (Real.Gamma_pos_of_pos (by linarith))),
      ae_of_all _ fun _ ↦ by rw [rieszKernel_of_neg h]; exact EReal.coe_ne_top _,
      hker_int, hH_int, ?_⟩; rw [hH_eq, hs_μμ, hs_νν, hs_μν]; dsimp only [c]; ring
  · refine ⟨1 / 2, by norm_num, ?_⟩
    let A (z : Euc d) : ℝ := ∫ t in Ioc (0 : ℝ) 1, t⁻¹ * (Real.exp (-t * ‖z‖ ^ 2) - Real.exp (-t))
    let c_inf : ℝ := ∫ t in Ioi (1 : ℝ), t⁻¹ * Real.exp (-t)
    let T (z : Euc d) : ℝ := 2 * rieszKernelReal 0 z - A z + c_inf
    have hA_m : Measurable A := (by fun_prop : Measurable fun q : Euc d × ℝ ↦ q.2⁻¹ *
      (Real.exp (-q.2 * ‖q.1‖ ^ 2) - Real.exp (-q.2))).stronglyMeasurable.integral_prod_right
      |>.measurable
    have hA_fub (ρ₁ ρ₂ : Measure (Euc d)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
        (h1 : Integrable (fun x ↦ ‖x‖ ^ 2) ρ₁) (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) ρ₂) :=
      fubini_weighted_exp_sub (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (fun _ ht ↦ ht.1.le)
        (fun t : ℝ ↦ t⁻¹) (fun t ↦ Real.exp (-t)) (fun _ ↦ 1) measurable_id.inv (by fun_prop)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ρ₁ ρ₂
        ((integrable_norm_sub_sq h1 h2).add (integrable_const 1)) fun t ⟨ht0, _⟩ p ↦ by
          rw [abs_mul, abs_inv, abs_of_pos ht0, inv_mul_le_iff₀ ht0, neg_mul]
          refine (abs_exp_neg_sub_exp_neg_le (mul_nonneg ht0.le (sq_nonneg _)) ht0.le).trans ?_
          rw [show t * ‖p.1 - p.2‖ ^ 2 - t = t * (‖p.1 - p.2‖ ^ 2 - 1) by ring, abs_mul,
            abs_of_pos ht0, one_mul]; gcongr; exact (abs_sub _ _).trans_eq (by simp)
    obtain ⟨hA_μμ, hi01_μμ, hs01_μμ⟩ := hA_fub μ μ hμ_sq hμ_sq
    obtain ⟨hA_νν, hi01_νν, hs01_νν⟩ := hA_fub ν ν hν_sq hν_sq
    obtain ⟨hA_μν, hi01_μν, hs01_μν⟩ := hA_fub μ ν hμ_sq hν_sq
    obtain ⟨hIoc01_H, hIoc01_eq⟩ := integrableOn_weighted_charFun_diff measurableSet_Ioc
      (fun _ ht ↦ ht.1.le) (w := fun t : ℝ ↦ t⁻¹) (c := fun t ↦ Real.exp (-t)) μ ν
      hi01_μμ hi01_νν hi01_μν; rw [hs01_μμ, hs01_νν, hs01_μν] at hIoc01_eq
    have hIoi1 {r} (hr : 0 < r) : IntegrableOn (fun t : ℝ ↦ t⁻¹ * Real.exp (-t * r)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (a := -r) (by linarith) 1).mono' (Measurable.aestronglyMeasurable
        (by fun_prop)).restrict ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht1 : 1 < t) ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact (mul_le_mul_of_nonneg_right
            (inv_le_one_of_one_le₀ ht1.le) (by positivity)).trans_eq (by ring_nf))
    have hT_eq_Ioi {z : Euc d} (hz : z ≠ 0) :
        T z = ∫ t in Ioi (1 : ℝ), t⁻¹ * Real.exp (-t * ‖z‖ ^ 2) := by
      have hfr := integrableOn_frullani_exp (sq_pos_of_pos (norm_pos_iff.mpr hz)) one_pos
      have hsp := (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)) ▸ setIntegral_union
        (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hfr.mono_set Ioc_subset_Ioi_self)
        (hfr.mono_set (Ioi_subset_Ioi zero_le_one)); simp only [mul_one] at hsp
      rw [setIntegral_congr_fun measurableSet_Ioc (fun _ _ ↦ div_eq_inv_mul _ _),
        setIntegral_congr_fun (s := Ioi (1 : ℝ)) measurableSet_Ioi (fun _ _ ↦ by
          rw [sub_div, div_eq_inv_mul, div_eq_inv_mul])] at hsp
      rw [integral_sub (hIoi1 (sq_pos_of_pos (norm_pos_iff.mpr hz))) ((hIoi1 one_pos).congr_fun
        (fun _ _ ↦ by dsimp only; rw [mul_one]) measurableSet_Ioi)] at hsp
      have h2 := rieszKernelReal_zero_eq_frullani_integral hz; dsimp only [T] at h2 ⊢; linarith
    have hw_div : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal t⁻¹ = ⊤ := by_contradiction fun hne ↦
      (integrableOn_Ioi_rpow_iff (s := -1) one_pos).not.mpr (by norm_num)
        ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable.restrict, lt_of_le_of_lt
          (setLIntegral_mono' measurableSet_Ioi fun t (_ : 1 < t) ↦ by
            dsimp only
            rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), Real.rpow_neg_one])
          (lt_top_iff_ne_top.mpr hne)⟩
    obtain ⟨hμν_nz, hμν_intT, hIoi1_H, heq1⟩ := prod_exp_tail_of_self (w := fun t : ℝ ↦ t⁻¹)
      (T := T) zero_le_one measurable_id.inv (fun _ ht ↦ by positivity)
      (fun M ↦ (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono'
        measurable_id.inv.aestronglyMeasurable.restrict ((ae_restrict_mem measurableSet_Ioc).mono
          fun t h ↦ (Real.norm_of_nonneg (inv_nonneg.mpr (zero_lt_one.trans h.1).le)).trans_le
            (inv_le_one_of_one_le₀ h.1.le))) hw_div
      ((((measurable_rieszKernelReal 0).const_mul 2).sub hA_m).add measurable_const) (fun {z} hz ↦
        hIoi1 (sq_pos_of_pos (norm_pos_iff.mpr hz))) hT_eq_Ioi (hμ_top.mono fun _ hp h0 ↦ hp (by
        rw [h0, rieszKernel_zero_of_nonneg le_rfl])) (hν_top.mono fun _ hp h0 ↦ hp (by rw [h0,
        rieszKernel_zero_of_nonneg le_rfl])) (((hμ_int.const_mul 2).sub hA_μμ).add
        (integrable_const c_inf)) (((hν_int.const_mul 2).sub hA_νν).add (integrable_const c_inf))
    have hμν_int : Integrable (fun p ↦ rieszKernelReal 0 (p.1 - p.2)) (μ.prod ν) :=
      (((hμν_intT.sub (integrable_const c_inf)).add hA_μν).const_mul (1 / 2)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply, T]; ring)
    have hcr : EqOn (fun t : ℝ ↦ t ^ ((0 : ℝ) / 2 - 1) * ∫ w, ‖charFun μ w - charFun ν w‖ ^ 2
        ∂(gaussianVecMeasure d t)) (fun t : ℝ ↦ t⁻¹ * ∫ w, ‖charFun μ w - charFun ν w‖ ^ 2
          ∂(gaussianVecMeasure d t)) (Ioi 0) := fun _ _ ↦ by simp [Real.rpow_neg_one]
    refine ⟨hμν_nz.mono fun _ hp ↦ rieszKernel_of_ne_zero 0 hp ▸ EReal.coe_ne_top _,
      hμν_int, ((Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)) ▸
        hIoc01_H.union hIoi1_H).congr_fun hcr.symm measurableSet_Ioi, ?_⟩
    have hsp := (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)) ▸ setIntegral_union
      (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc01_H hIoi1_H
    change _ = ∫ p, A (p.1 - p.2) ∂(μ.prod μ) + ∫ p, A (p.1 - p.2) ∂(ν.prod ν) -
      2 * ∫ p, A (p.1 - p.2) ∂(μ.prod ν) at hIoc01_eq
    rw [setIntegral_congr_fun measurableSet_Ioi hcr, hsp, hIoc01_eq, ← heq1]
    have hT (ρ₁ ρ₂ : Measure (Euc d)) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
        (hg : Integrable (fun p ↦ rieszKernelReal 0 (p.1 - p.2)) (ρ₁.prod ρ₂))
        (ha : Integrable (fun p ↦ A (p.1 - p.2)) (ρ₁.prod ρ₂)) :
        ∫ p, T (p.1 - p.2) ∂(ρ₁.prod ρ₂) = 2 * ∫ p, rieszKernelReal 0 (p.1 - p.2) ∂(ρ₁.prod ρ₂) -
          ∫ p, A (p.1 - p.2) ∂(ρ₁.prod ρ₂) + c_inf := by
      dsimp only [T]; have h1 := integral_add ((hg.const_mul 2).sub ha) (integrable_const c_inf)
      dsimp only [Pi.sub_apply] at h1; rw [h1, integral_sub (hg.const_mul 2) ha,
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hT μ μ hμ_int hA_μμ, hT ν ν hν_int hA_νν, hT μ ν hμν_int hA_μν]; linarith
  · let c : ℝ := (s * Real.Gamma (s / 2))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (mul_pos h (Real.Gamma_pos_of_pos (by positivity)))
    have hdiv : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s / 2 - 1)) = ⊤ :=
      by_contradiction fun hne ↦ not_integrableOn_Ioi_rpow (s / 2 - 1) ⟨(measurable_id.pow_const
        (s / 2 - 1)).aestronglyMeasurable.restrict, lt_of_le_of_lt (setLIntegral_mono'
          measurableSet_Ioi fun t (ht : 0 < t) ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)])
        (lt_top_iff_ne_top.mpr hne)⟩
    obtain ⟨hμν_nz, hμν_intT, hH_int, heq⟩ := prod_exp_tail_of_self
      (w := fun t : ℝ ↦ t ^ (s / 2 - 1)) le_rfl (by fun_prop)
      (fun t ht ↦ Real.rpow_nonneg ht.le _)
      (fun M ↦ by rw [zero_add]; exact (intervalIntegral.intervalIntegrable_rpow'
        (r := s / 2 - 1) (a := 0) (b := M) (by linarith)).1)
      hdiv ((measurable_rieszKernelReal s).const_mul c⁻¹) (fun {z} hz ↦
        (integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s / 2) (r := ‖z‖ ^ 2) (by positivity)
          (sq_pos_of_pos (norm_pos_iff.mpr hz))).congr_fun (fun _ _ ↦ by ring_nf)
          measurableSet_Ioi)
      (fun {z} hz ↦ by
        rw [rieszKernelReal_eq_gaussian_integral_pos h hz]; dsimp only [c]
        rw [inv_inv, ← mul_assoc,
          mul_inv_cancel₀ (mul_pos h (Real.Gamma_pos_of_pos (by positivity))).ne', one_mul])
      (hμ_top.mono fun _ hp h0 ↦ hp (by rw [h0, rieszKernel_zero_of_nonneg h.le]))
      (hν_top.mono fun _ hp h0 ↦ hp (by rw [h0, rieszKernel_zero_of_nonneg h.le]))
      (hμ_int.const_mul c⁻¹) (hν_int.const_mul c⁻¹)
    refine ⟨c, hc_pos, hμν_nz.mono fun _ hp ↦ rieszKernel_of_ne_zero s hp ▸ EReal.coe_ne_top _,
      (hμν_intT.const_mul c).congr (ae_of_all _ fun _ ↦ mul_inv_cancel_left₀ hc_pos.ne' _),
      hH_int, ?_⟩
    simp only [integral_const_mul] at heq; rw [← heq]
    simp only [mul_sub, mul_add, mul_left_comm c 2, mul_inv_cancel_left₀ hc_pos.ne']

/-! ##### Cross-Term Integrability and Strict Positive Definiteness -/
/-- If `μ` and `ν` are probability measures with finite second moments and finite self-energies,
then `rieszKernelReal s (p.1 - p.2)` is integrable on `μ × ν` and `rieszKernel s (p.1 - p.2) ≠ ⊤`
`(μ × ν)`-a.e. for every `s > -2`. -/
theorem integrable_rieszKernelReal_prod_of_self {d : ℕ} {s : ℝ} (hs : -2 < s)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_sq : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (hν_sq : Integrable (fun x ↦ ‖x‖ ^ 2) ν)
    (hμ_top : ∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hν_top : ∀ᵐ p ∂(ν.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμ_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod μ))
    (hν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (ν.prod ν)) :
    (∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤) ∧
      Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod ν) :=
  have ⟨_, _, h1, h2, _⟩ := prodRep_of_self hs hμ_sq hν_sq hμ_top hν_top hμ_int hν_int
  ⟨h1, h2⟩
/-- The Riesz bilinear interaction form `B_s(μ, ν) = ∬ g_s(x - y) dμ(x) dν(y)`. -/
noncomputable def rieszBilin {d : ℕ} (s : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod ν)
/-- Definitional unfolding of `rieszBilin`. -/
theorem rieszBilin_def {d : ℕ} (s : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    rieszBilin s μ ν = ∫ p, rieszKernelReal s (p.1 - p.2) ∂(μ.prod ν) := by rfl
/-- Symmetry `rieszBilin s μ ν = rieszBilin s ν μ`. -/
theorem rieszBilin_symm {d : ℕ} (s : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] [SFinite ν] :
    rieszBilin s μ ν = rieszBilin s ν μ := by
  rw [rieszBilin_def, rieszBilin_def]; conv_rhs => rw [← Measure.prod_swap (μ := μ) (ν := ν)]
  rw [integral_map continuous_swap.measurable.aemeasurable
    (rieszKernelReal_prod_meas s).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only [Prod.swap]; rw [← rieszKernelReal_neg, neg_sub])
/-- Positive semidefiniteness of the Riesz interaction form for `s > -2`:
`0 ≤ rieszBilin s μ μ + rieszBilin s ν ν - 2 * rieszBilin s μ ν`. -/
theorem rieszBilin_sub_nonneg {d : ℕ} {s : ℝ} (hs : -2 < s)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_sq : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (hν_sq : Integrable (fun x ↦ ‖x‖ ^ 2) ν)
    (hμ_top : ∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hν_top : ∀ᵐ p ∂(ν.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμ_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod μ))
    (hν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (ν.prod ν)) :
    0 ≤ rieszBilin s μ μ + rieszBilin s ν ν - 2 * rieszBilin s μ ν := by
  obtain ⟨c, hc, _, _, _, heq⟩ :=
    prodRep_of_self hs hμ_sq hν_sq hμ_top hν_top hμ_int hν_int
  simp only [rieszBilin_def, heq]
  exact mul_nonneg hc.le (setIntegral_nonneg measurableSet_Ioi fun t (ht0 : 0 < t) ↦
    mul_nonneg (Real.rpow_nonneg ht0.le _) (integral_nonneg fun _ ↦ sq_nonneg _))
/-- Strict positive definiteness of the Riesz interaction form for `s > -2`:
`rieszBilin s μ μ + rieszBilin s ν ν - 2 * rieszBilin s μ ν = 0 ↔ μ = ν`. -/
theorem rieszBilin_sub_eq_zero_iff {d : ℕ} {s : ℝ} (hs : -2 < s)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_sq : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (hν_sq : Integrable (fun x ↦ ‖x‖ ^ 2) ν)
    (hμ_top : ∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hν_top : ∀ᵐ p ∂(ν.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμ_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod μ))
    (hν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (ν.prod ν)) :
    rieszBilin s μ μ + rieszBilin s ν ν - 2 * rieszBilin s μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; ring⟩
  obtain ⟨c, hc, _, _, hint, heq⟩ :=
    prodRep_of_self hs hμ_sq hν_sq hμ_top hν_top hμ_int hν_int
  simp only [rieszBilin_def, heq, mul_eq_zero, or_iff_right hc.ne'] at h0
  have hae := (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun t (ht0 : 0 < t) ↦ mul_nonneg (Real.rpow_nonneg ht0.le _)
      (integral_nonneg fun _ ↦ sq_nonneg _)) hint).mp h0
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.mpr (by simp)
  obtain ⟨t, ht0, hpt⟩ := ((ae_restrict_mem measurableSet_Ioi).and hae).exists
  rw [Pi.zero_apply, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos ht0 _).ne'] at hpt
  exact Measure.ext_of_charFun (charFun_eq_of_integral_norm_sq_gaussianVecMeasure_eq_zero ht0 hpt)

/-! ### Section 2: Uniqueness, Euler–Lagrange Conditions, and Variational Necessity -/
private lemma rieszPotential_ereal_props {d : ℕ} {s : ℝ} (hs : -2 < s)
    {μ : Measure (Euc d)} [IsProbabilityMeasure μ] (hμ_sq : Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    (y : Euc d) : rieszPotential s μ y ≠ ⊥ ∧ (rieszPotential s μ y ≠ ⊤ →
      (∀ᵐ x ∂μ, rieszKernel s (x - y) ≠ ⊤) ∧ Integrable (fun x ↦ rieszKernelReal s (x - y)) μ ∧
        rieszPotential s μ y = ((∫ x, rieszKernelReal s (x - y) ∂μ : ℝ) : EReal)) := by
  obtain ⟨M, _, hM⟩ := rieszKernel_lower_bound (d := d) hs one_pos
  let f (x : Euc d) : EReal := rieszKernel s (x - y)
  have hf : AEMeasurable f μ :=
    ((measurable_rieszKernel s).comp (measurable_id.sub measurable_const)).aemeasurable
  have hg : Integrable (fun x ↦ -(‖x‖ ^ 2 + ‖y‖ ^ 2) - M) μ :=
    ((hμ_sq.add (integrable_const (‖y‖ ^ 2))).neg).sub (integrable_const M)
  have hle (x) : ((-(‖x‖ ^ 2 + ‖y‖ ^ 2) - M : ℝ) : EReal) ≤ f x := by simpa [f] using hM x y
  have hB_lt : ∫⁻ x, (-f x).toENNReal ∂μ < ⊤ := (lintegral_mono fun x ↦
    (EReal.toENNReal_le_toENNReal (EReal.coe_neg _ ▸ EReal.neg_le_neg_iff.mpr (hle x))).trans (by
      rw [EReal.real_coe_toENNReal, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _))).trans_lt hg.hasFiniteIntegral
  have toC {r : ℝ≥0∞} (hr : r ≠ ⊤) : (r : EReal) = ((r.toReal : ℝ) : EReal) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hr]; simp [ENNReal.toReal_nonneg]
  have hB := toC hB_lt.ne; rw [rieszPotential_def]; refine ⟨?_, fun hfin ↦ ?_⟩
  · by_cases hA : ∫⁻ x, (f x).toENNReal ∂μ = ⊤
    · rw [erealIntegral_def, hA, EReal.coe_ennreal_top, hB, EReal.top_sub_coe]; exact top_ne_bot
    · rw [erealIntegral_def, toC hA, hB, ← EReal.coe_sub]; exact EReal.coe_ne_bot _
  · have hA_lt : ∫⁻ x, (f x).toENNReal ∂μ < ⊤ := lt_top_iff_ne_top.mpr fun ht ↦
      hfin (by rw [erealIntegral_def, ht, EReal.coe_ennreal_top, hB, EReal.top_sub_coe])
    have htop : ∀ᵐ x ∂μ, f x ≠ ⊤ := (ae_lt_top' hf.ereal_toENNReal hA_lt.ne).mono
      fun _ hx hfx ↦ lt_irrefl ⊤ (by rwa [hfx, EReal.toENNReal_top] at hx)
    have hint : Integrable (fun x ↦ (f x).toReal) μ := ⟨hf.ereal_toReal.aestronglyMeasurable,
      lt_of_le_of_lt ((lintegral_mono fun x ↦ by
        dsimp only; induction f x using EReal.rec with
        | bot | top => simp
        | coe r =>
          rw [EReal.toReal_coe, Real.eNorm_eq_ofReal_abs, ← EReal.coe_neg,
            EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
          rcases le_total 0 r with hr | hr <;> [rw [abs_of_nonneg hr]; rw [abs_of_nonpos hr]] <;>
            [exact le_self_add; exact le_add_self]).trans_eq (lintegral_add_left'
        hf.ereal_toENNReal _)) (ENNReal.add_lt_top.mpr ⟨hA_lt, hB_lt⟩)⟩
    have hae : (fun x ↦ (f x).toReal) =ᵐ[μ] fun x ↦ rieszKernelReal s (x - y) := htop.mono
      fun x hx ↦ by dsimp only [f]; rw [rieszKernel_eq_coe_of_ne_top hx, EReal.toReal_coe]
    exact ⟨htop, hint.congr hae, by rw [erealIntegral_of_integrable μ
      (ae_of_all _ fun _ ↦ rieszKernel_ne_bot _ _) htop hint, integral_congr_ae hae]⟩
/-- For `s > -2` and `μ` with finite second moment, `rieszPotential s μ y ≠ ⊥` everywhere. -/
theorem rieszPotential_ne_bot {d : ℕ} {s : ℝ} (hs : -2 < s)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_sq : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (y : EuclideanSpace ℝ (Fin d)) :
    rieszPotential s μ y ≠ ⊥ := (rieszPotential_ereal_props hs hμ_sq y).1
/-- Whenever `rieszPotential s μ y ≠ ⊤` (for `s > -2` and `μ` with finite second moment), it
equals the Bochner integral `(∫ x, rieszKernelReal s (x - y) ∂μ : EReal)`. -/
theorem rieszPotential_eq_coe_integral_of_ne_top {d : ℕ} {s : ℝ} (hs : -2 < s)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ_sq : Integrable (fun x ↦ ‖x‖ ^ 2) μ) {y : EuclideanSpace ℝ (Fin d)}
    (hfin : rieszPotential s μ y ≠ ⊤) : (∀ᵐ x ∂μ, rieszKernel s (x - y) ≠ ⊤) ∧
      Integrable (fun x ↦ rieszKernelReal s (x - y)) μ ∧
        rieszPotential s μ y = ((∫ x, rieszKernelReal s (x - y) ∂μ : ℝ) : EReal) :=
  (rieszPotential_ereal_props hs hμ_sq y).2 hfin
private lemma ae_swap_rieszKernel_ne_top {d : ℕ} {s : ℝ} {μ ν : Measure (Euc d)} [SFinite μ]
    [SFinite ν] (h : ∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤) :
    ∀ᵐ q ∂(ν.prod μ), rieszKernel s (q.1 - q.2) ≠ ⊤ := by
  have hm : MeasurableSet {p : Euc d × Euc d | ¬rieszKernel s (p.1 - p.2) ≠ ⊤} := by
    simp only [Classical.not_not]; exact ((measurable_rieszKernel s).comp
      (measurable_fst.sub measurable_snd)) (measurableSet_singleton ⊤)
  rw [← Measure.prod_swap (μ := μ) (ν := ν), ae_iff, Measure.map_apply continuous_swap.measurable
    hm, show Prod.swap ⁻¹' {p : Euc d × Euc d | ¬rieszKernel s (p.1 - p.2) ≠ ⊤} =
      {p : Euc d × Euc d | ¬rieszKernel s (p.1 - p.2) ≠ ⊤} from by
        ext p; dsimp; rw [← neg_sub p.1 p.2, rieszKernel_neg], ← ae_iff]; exact h
private lemma ae_rieszPotential_eq_coe_of_prod {d : ℕ} {s : ℝ} {μ ν : Measure (Euc d)}
    [SFinite μ] [SFinite ν] (hμν_top : ∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod ν)) :
    ∀ᵐ y ∂ν, rieszPotential s μ y ≠ ⊤ ∧
      rieszPotential s μ y = ((∫ x, rieszKernelReal s (x - y) ∂μ : ℝ) : EReal) := by
  filter_upwards [Measure.ae_ae_of_ae_prod ((ae_swap_rieszKernel_ne_top hμν_top).mono fun _ hq ↦
    by rwa [← neg_sub _ _, rieszKernel_neg] at hq), hμν_int.prod_left_ae] with y hy_top hy_int
  have hae : (fun x ↦ (rieszKernel s (x - y)).toReal) =ᵐ[μ] fun x ↦ rieszKernelReal s (x - y) :=
    hy_top.mono fun x hx ↦ by dsimp only; rw [rieszKernel_eq_coe_of_ne_top hx, EReal.toReal_coe]
  have heq : rieszPotential s μ y = ((∫ x, rieszKernelReal s (x - y) ∂μ : ℝ) : EReal) := by
    rw [rieszPotential_def, erealIntegral_of_integrable μ (ae_of_all _ fun _ ↦
      rieszKernel_ne_bot _ _) hy_top (hy_int.congr hae.symm), integral_congr_ae hae]
  exact ⟨heq ▸ EReal.coe_ne_top _, heq⟩
private lemma ae_integral_rieszKernelReal_eq_rieszPotential {d : ℕ} {s : ℝ}
    {μ ν : Measure (Euc d)} [SFinite μ] [SFinite ν]
    (hμν_top : ∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod ν)) :
    (fun y ↦ ∫ x, rieszKernelReal s (x - y) ∂μ) =ᵐ[ν] fun y ↦ (rieszPotential s μ y).toReal :=
  (ae_rieszPotential_eq_coe_of_prod hμν_top hμν_int).mono fun _ hy ↦ by
    dsimp only; rw [hy.2, EReal.toReal_coe]
/-- Integrability of `y ↦ (rieszPotential s μ y).toReal` against `ν` when the product kernel is
finite a.e. and integrable on `μ × ν`. -/
theorem integrable_rieszPotential_toReal {d : ℕ} {s : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ] [SFinite ν]
    (hμν_top : ∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod ν)) :
    Integrable (fun y ↦ (rieszPotential s μ y).toReal) ν :=
  hμν_int.integral_prod_right.congr
    (ae_integral_rieszKernelReal_eq_rieszPotential hμν_top hμν_int)
/-- Fubini symmetry `∫ y, (rieszPotential s μ y).toReal ∂ν = rieszBilin s μ ν`. -/
theorem integral_rieszPotential_eq_rieszBilin {d : ℕ} {s : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ] [SFinite ν]
    (hμν_top : ∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod ν)) :
    ∫ y, (rieszPotential s μ y).toReal ∂ν = rieszBilin s μ ν := by
  rw [← integral_congr_ae (ae_integral_rieszKernelReal_eq_rieszPotential hμν_top hμν_int),
    ← integral_prod_symm _ hμν_int, rieszBilin_def]
private lemma rieszEnergy_finite_data {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : Euc d → EReal} (hV_meas : Measurable V) (hV : ∀ x, quadPotential C x ≤ V x)
    {μ : Measure (Euc d)} [IsProbabilityMeasure μ] (hμ : rieszEnergy s V μ ≠ ⊤) :
    Integrable (fun x ↦ ‖x‖ ^ 2) μ ∧ Integrable (fun x ↦ (V x).toReal) μ ∧
      (∀ᵐ p ∂(μ.prod μ), rieszKernel s (p.1 - p.2) ≠ ⊤) ∧
      Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod μ) ∧
      (∀ x, (0 : EReal) ≤ V x) ∧ (∀ x, V x ≠ ⊥) ∧ (∀ᵐ x ∂μ, V x ≠ ⊤) :=
  have hV_nn (x) : (0 : EReal) ≤ V x := le_trans
    (by rw [quadPotential_def]; exact EReal.coe_le_coe_iff.mpr (by positivity)) (hV x)
  ⟨integrable_norm_sq_of_rieszEnergy_ne_top hs hC hV_meas hV hμ,
    integrable_potential_toReal_of_rieszEnergy_ne_top hs hC hV_meas hV hμ,
    ae_rieszKernel_ne_top_self_of_rieszEnergy_ne_top hs hC hV_meas hV hμ,
    integrable_rieszKernelReal_self_of_rieszEnergy_ne_top hs hC hV_meas hV hμ, hV_nn,
    fun x h ↦ absurd (h ▸ hV_nn x) (not_le_of_gt (EReal.bot_lt_coe 0)), by
      rw [ae_iff]; simpa only [Classical.not_not] using
        measure_potential_eq_top_of_rieszEnergy_ne_top hs hC hV_meas hV hμ⟩
private lemma rieszEnergy_pair_cross {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : Euc d → EReal} (hV_meas : Measurable V) (hV : ∀ x, quadPotential C x ≤ V x)
    {μ ν : Measure (Euc d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : rieszEnergy s V μ ≠ ⊤) (hν : rieszEnergy s V ν ≠ ⊤) :
    (∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤) ∧
      Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod ν) :=
  have ⟨hμ_sq, _, hμμ_top, hμμ_int, _⟩ := rieszEnergy_finite_data hs hC hV_meas hV hμ
  have ⟨hν_sq, _, hνν_top, hνν_int, _⟩ := rieszEnergy_finite_data hs hC hV_meas hV hν
  integrable_rieszKernelReal_prod_of_self hs hμ_sq hν_sq hμμ_top hνν_top hμμ_int hνν_int
/-- Finite-energy version of Fubini potential symmetry: for any two finite-energy probability
measures `μ` and `ν`, `∫ y, (rieszPotential s μ y).toReal ∂ν = rieszBilin s μ ν`. -/
theorem integral_rieszPotential_eq_rieszBilin_of_rieszEnergy {d : ℕ} {s C : ℝ} (hs : -2 < s)
    (hC : 0 < C) {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x) {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : rieszEnergy s V μ ≠ ⊤) (hν : rieszEnergy s V ν ≠ ⊤) :
    ∫ y, (rieszPotential s μ y).toReal ∂ν = rieszBilin s μ ν :=
  have ⟨htop, hint⟩ := rieszEnergy_pair_cross hs hC hV_meas hV hμ hν
  integral_rieszPotential_eq_rieszBilin htop hint
private lemma ae_smul_meas {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop}
    (c : ℝ≥0∞) (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂(c • μ), p x := by rw [ae_iff] at h ⊢; simp [h]
private lemma rieszEnergy_convex_combination {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : Euc d → EReal} (hV_meas : Measurable V) (hV : ∀ x, quadPotential C x ≤ V x)
    {μ ν : Measure (Euc d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : rieszEnergy s V μ ≠ ⊤) (hν : rieszEnergy s V ν ≠ ⊤) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : let ρ := ENNReal.ofReal (1 - θ) • μ + ENNReal.ofReal θ • ν
    IsProbabilityMeasure ρ ∧ rieszEnergy s V ρ ≠ ⊤ ∧ rieszEnergy s V ρ =
      (((1 - θ) * (rieszBilin s μ μ + ∫ x, (V x).toReal ∂μ) +
        θ * (rieszBilin s ν ν + ∫ x, (V x).toReal ∂ν) - θ * (1 - θ) *
          (rieszBilin s μ μ + rieszBilin s ν ν - 2 * rieszBilin s μ ν) : ℝ) : EReal) := by
  intro ρ; let a := ENNReal.ofReal (1 - θ); let b := ENNReal.ofReal θ
  have hprob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hθ0, sub_add_cancel, ENNReal.ofReal_one]⟩
  obtain ⟨_, hμ_V, hμμ_top, hμμ_int, _, hV_nb, hV_top_μ⟩ :=
    rieszEnergy_finite_data hs hC hV_meas hV hμ
  obtain ⟨_, hν_V, hνν_top, hνν_int, _, _, hV_top_ν⟩ :=
    rieszEnergy_finite_data hs hC hV_meas hV hν
  obtain ⟨hμν_top, hμν_int⟩ := rieszEnergy_pair_cross hs hC hV_meas hV hμ hν
  have hνμ_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (ν.prod μ) :=
    (Measure.prod_swap (μ := μ) (ν := ν) ▸ (integrable_map_measure (rieszKernelReal_prod_meas
      s).aestronglyMeasurable continuous_swap.measurable.aemeasurable)).mpr (hμν_int.congr
      (ae_of_all _ fun _ ↦ by
        dsimp only [Function.comp_apply, Prod.swap]; rw [← rieszKernelReal_neg, neg_sub]))
  have hV_top_ρ := ae_add_measure_iff.mpr ⟨ae_smul_meas a hV_top_μ, ae_smul_meas b hV_top_ν⟩
  have hV_int_ρ : Integrable (fun x ↦ (V x).toReal) ρ := integrable_add_measure.mpr
    ⟨hμ_V.smul_measure ENNReal.ofReal_ne_top, hν_V.smul_measure ENNReal.ofReal_ne_top⟩
  have hprod_eq : ρ.prod ρ = (a * a) • (μ.prod μ) + (b * a) • (μ.prod ν) +
      ((a * b) • (ν.prod μ) + (b * b) • (ν.prod ν)) := by
    rw [Measure.add_prod, Measure.prod_add, Measure.prod_add]
    simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]; rfl
  have hg_top_ρ : ∀ᵐ p ∂(ρ.prod ρ), rieszKernel s (p.1 - p.2) ≠ ⊤ := hprod_eq ▸
    ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨ae_smul_meas _ hμμ_top, ae_smul_meas _
      hμν_top⟩, ae_add_measure_iff.mpr ⟨ae_smul_meas _ (ae_swap_rieszKernel_ne_top hμν_top),
        ae_smul_meas _ hνν_top⟩⟩
  have ha_n : a ≠ ⊤ := ENNReal.ofReal_ne_top; have hb_n : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have h11 := hμμ_int.smul_measure (c := a * a) (ENNReal.mul_ne_top ha_n ha_n)
  have h12 := hμν_int.smul_measure (c := b * a) (ENNReal.mul_ne_top hb_n ha_n)
  have h21 := hνμ_int.smul_measure (c := a * b) (ENNReal.mul_ne_top ha_n hb_n)
  have h22 := hνν_int.smul_measure (c := b * b) (ENNReal.mul_ne_top hb_n hb_n)
  have hg1 := integrable_add_measure.mpr ⟨h11, h12⟩
  have hg2 := integrable_add_measure.mpr ⟨h21, h22⟩
  have hg_int_ρ : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (ρ.prod ρ) :=
    hprod_eq ▸ integrable_add_measure.mpr ⟨hg1, hg2⟩
  have hK_ae : ∀ᵐ p ∂(ρ.prod ρ), rieszKernel s (p.1 - p.2) + ((1 / 2 : ℝ) : EReal) *
      (V p.1 + V p.2) = ((rieszKernelReal s (p.1 - p.2) + (1 / 2) * ((V p.1).toReal +
        (V p.2).toReal) : ℝ) : EReal) := by
    filter_upwards [hg_top_ρ, Measure.quasiMeasurePreserving_fst.ae hV_top_ρ,
      Measure.quasiMeasurePreserving_snd.ae hV_top_ρ] with p h1 h2 h3
    conv_lhs => rw [rieszKernel_eq_coe_of_ne_top h1, ← EReal.coe_toReal h2 (hV_nb p.1),
      ← EReal.coe_toReal h3 (hV_nb p.2), ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
  have henergy_ne : rieszEnergy s V ρ ≠ ⊤ := by
    rw [rieszEnergy_def, erealIntegral_of_integrable (ρ.prod ρ)
      (hK_ae.mono fun _ h ↦ h ▸ EReal.coe_ne_bot _) (hK_ae.mono fun _ h ↦ h ▸ EReal.coe_ne_top _)
      ((hg_int_ρ.add (((hV_int_ρ.comp_fst ρ).add (hV_int_ρ.comp_snd ρ)).const_mul
        (1 / 2))).congr (hK_ae.mono fun _ h ↦ by
          dsimp only [Pi.add_apply]; rw [h, EReal.toReal_coe]))]; exact EReal.coe_ne_top _
  refine ⟨hprob, henergy_ne, ?_⟩; rw [rieszEnergy_eq_coe_integral_add hs hC hV_meas hV henergy_ne]
  have hg_split : ∫ p, rieszKernelReal s (p.1 - p.2) ∂(ρ.prod ρ) = (1 - θ) ^ 2 * rieszBilin s μ μ
      + 2 * θ * (1 - θ) * rieszBilin s μ ν + θ ^ 2 * rieszBilin s ν ν := by
    rw [hprod_eq, integral_add_measure hg1 hg2, integral_add_measure h11 h12,
      integral_add_measure h21 h22]
    simp only [a, b, integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by linarith : 0 ≤ 1 - θ), ENNReal.toReal_ofReal hθ0, smul_eq_mul, ← rieszBilin_def,
      rieszBilin_symm s ν μ]; ring
  rw [hg_split, show ∫ x, (V x).toReal ∂ρ = (1 - θ) * ∫ x, (V x).toReal ∂μ +
      θ * ∫ x, (V x).toReal ∂ν by
    dsimp only [ρ]; rw [integral_add_measure (hμ_V.smul_measure ENNReal.ofReal_ne_top)
      (hν_V.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hθ0, smul_eq_mul, smul_eq_mul]]
  congr 1; ring
/-- Uniqueness of the Riesz equilibrium measure for `s > -2` and quadratically coercive `V`. -/
theorem isRieszEquilibriumMeasure_unique {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x) {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsRieszEquilibriumMeasure s V μ) (hν : IsRieszEquilibriumMeasure s V ν) : μ = ν := by
  rw [isRieszEquilibriumMeasure_iff] at hμ hν; have := hμ.1; have := hν.1
  obtain ⟨hμ_sq, _, hμμ_top, hμμ_int, _⟩ := rieszEnergy_finite_data hs hC hV_meas hV hμ.2.1
  obtain ⟨hν_sq, _, hνν_top, hνν_int, _⟩ := rieszEnergy_finite_data hs hC hV_meas hV hν.2.1
  obtain ⟨hρ_p, _, hρ_eq⟩ := rieszEnergy_convex_combination hs hC hV_meas hV hμ.2.1 hν.2.1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h1 := hμ.2.2 ν hν.1; have h2 := hν.2.2 μ hμ.1; have hmin := hμ.2.2 _ hρ_p
  simp only [rieszEnergy_eq_coe_integral_add hs hC hV_meas hV hμ.2.1,
    rieszEnergy_eq_coe_integral_add hs hC hV_meas hV hν.2.1, ← rieszBilin_def, hρ_eq,
    EReal.coe_le_coe_iff] at h1 h2 hmin
  exact (rieszBilin_sub_eq_zero_iff hs hμ_sq hν_sq hμμ_top hνν_top hμμ_int hνν_int).mp
    (by linarith [rieszBilin_sub_nonneg hs hμ_sq hν_sq hμμ_top hνν_top hμμ_int hνν_int])
private lemma twoPot_int_eq {d : ℕ} {s : ℝ} {V : Euc d → EReal} {μ ν : Measure (Euc d)}
    [SFinite μ] [SFinite ν] (hμν_top : ∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod ν))
    (hν_V : Integrable (fun y ↦ (V y).toReal) ν) :
    Integrable (fun y ↦ 2 * (rieszPotential s μ y).toReal + (V y).toReal) ν ∧
      ∫ y, (2 * (rieszPotential s μ y).toReal + (V y).toReal) ∂ν =
        2 * rieszBilin s μ ν + ∫ y, (V y).toReal ∂ν :=
  ⟨((integrable_rieszPotential_toReal hμν_top hμν_int).const_mul 2).add hν_V, by
    rw [integral_add ((integrable_rieszPotential_toReal hμν_top hμν_int).const_mul 2) hν_V,
      integral_const_mul, integral_rieszPotential_eq_rieszBilin hμν_top hμν_int]⟩
private lemma ae_two_potential_ereal_toReal {d : ℕ} {s : ℝ} (hs : -2 < s) {V : Euc d → EReal}
    {μ ν : Measure (Euc d)} [IsProbabilityMeasure μ] [SFinite ν]
    (hμ_sq : Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    (hμν_top : ∀ᵐ p ∂(μ.prod ν), rieszKernel s (p.1 - p.2) ≠ ⊤)
    (hμν_int : Integrable (fun p ↦ rieszKernelReal s (p.1 - p.2)) (μ.prod ν))
    (hV_nb : ∀ y, V y ≠ ⊥) (hV_top : ∀ᵐ y ∂ν, V y ≠ ⊤) :
    ∀ᵐ y ∂ν, ((2 : ℝ) : EReal) * rieszPotential s μ y + V y =
      ((2 * (rieszPotential s μ y).toReal + (V y).toReal : ℝ) : EReal) :=
  (ae_rieszPotential_eq_coe_of_prod hμν_top hμν_int).and hV_top |>.mono fun y ⟨hy, hv⟩ ↦ by
    conv_lhs => rw [← EReal.coe_toReal hy.1 (rieszPotential_ne_bot hs hμ_sq y),
      ← EReal.coe_toReal hv (hV_nb y), ← EReal.coe_mul, ← EReal.coe_add]
/-- Frostman Euler–Lagrange sufficiency: if `2 U_s^μ + V ≤ c` `μ`-a.e. and `2 U_s^μ + V ≥ c`
everywhere, then `μ` is the Riesz equilibrium measure for `V`. -/
theorem isRieszEquilibriumMeasure_of_eulerLagrange {d : ℕ} {s C : ℝ} (hs : -2 < s) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ_fin : rieszEnergy s V μ ≠ ⊤) {c : ℝ}
    (h_le : ∀ᵐ x ∂μ, 2 * (rieszPotential s μ x).toReal + (V x).toReal ≤ c)
    (h_ge : ∀ y, (c : EReal) ≤ ((2 : ℝ) : EReal) * rieszPotential s μ y + V y) :
    IsRieszEquilibriumMeasure s V μ := by
  rw [isRieszEquilibriumMeasure_iff]; refine ⟨inferInstance, hμ_fin, fun ν hν ↦ ?_⟩
  by_cases hν_fin : rieszEnergy s V ν = ⊤; · rw [hν_fin]; exact le_top
  obtain ⟨hμ_sq, hμ_V, hμμ_top, hμμ_int, _⟩ := rieszEnergy_finite_data hs hC hV_meas hV hμ_fin
  obtain ⟨hν_sq, hν_V, hνν_top, hνν_int, _, hV_nb, hV_top_ν⟩ :=
    rieszEnergy_finite_data hs hC hV_meas hV hν_fin
  obtain ⟨hμν_top, hμν_int⟩ := rieszEnergy_pair_cross hs hC hV_meas hV hμ_fin hν_fin
  obtain ⟨hμi, hμe⟩ := twoPot_int_eq hμμ_top hμμ_int hμ_V
  obtain ⟨hνi, hνe⟩ := twoPot_int_eq hμν_top hμν_int hν_V
  have hint_μ : _ ≤ c := hμe ▸ (integral_mono_ae hμi (integrable_const c) h_le).trans_eq (by simp)
  have hint_ν := hνe ▸ (by simp : c ≤ ∫ _, c ∂ν).trans (integral_mono_ae (integrable_const c)
    hνi ((ae_two_potential_ereal_toReal hs hμ_sq hμν_top hμν_int hV_nb hV_top_ν).mono
      fun y hy ↦ EReal.coe_le_coe_iff.mp <| hy ▸ h_ge y))
  simp only [rieszEnergy_eq_coe_integral_add hs hC hV_meas hV hμ_fin,
    rieszEnergy_eq_coe_integral_add hs hC hV_meas hV hν_fin, ← rieszBilin_def,
    EReal.coe_le_coe_iff]
  linarith [rieszBilin_sub_nonneg hs hμ_sq hν_sq hμμ_top hνν_top hμμ_int hνν_int]
/-- Frostman Euler–Lagrange sufficiency stated on a measurable carrier set `S` with `μ Sᶜ = 0`. -/
theorem isRieszEquilibriumMeasure_of_eulerLagrange_support {d : ℕ} {s C : ℝ} (hs : -2 < s)
    (hC : 0 < C) {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ_fin : rieszEnergy s V μ ≠ ⊤)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hμS : μ Sᶜ = 0) {c : ℝ}
    (h_eq : ∀ x ∈ S, 2 * (rieszPotential s μ x).toReal + (V x).toReal = c)
    (h_ge : ∀ y, (c : EReal) ≤ ((2 : ℝ) : EReal) * rieszPotential s μ y + V y) :
    IsRieszEquilibriumMeasure s V μ :=
  isRieszEquilibriumMeasure_of_eulerLagrange hs hC hV_meas hV hμ_fin
    ((ae_iff.mpr hμS).mono fun x hx ↦ (h_eq x hx).le) h_ge
/-- Variational necessity: if a finite-energy probability measure `σ` satisfies
`∫ (2 U_s^μ + V) dσ < ∫ (2 U_s^μ + V) dμ`, then `μ` is not an equilibrium measure. -/
theorem not_isRieszEquilibriumMeasure_of_exists_test_measure {d : ℕ} {s C : ℝ} (hs : -2 < s)
    (hC : 0 < C) {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x) {μ σ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ_fin : rieszEnergy s V μ ≠ ⊤)
    [IsProbabilityMeasure σ] (hσ_fin : rieszEnergy s V σ ≠ ⊤)
    (hlt : ∫ y, (2 * (rieszPotential s μ y).toReal + (V y).toReal) ∂σ <
      ∫ x, (2 * (rieszPotential s μ x).toReal + (V x).toReal) ∂μ) :
    ¬ IsRieszEquilibriumMeasure s V μ := by
  intro hμ_eq; rw [isRieszEquilibriumMeasure_iff] at hμ_eq
  obtain ⟨hμ_sq, hμ_V, hμμ_top, hμμ_int, _⟩ := rieszEnergy_finite_data hs hC hV_meas hV hμ_fin
  obtain ⟨hσ_sq, hσ_V, hσσ_top, hσσ_int, _⟩ := rieszEnergy_finite_data hs hC hV_meas hV hσ_fin
  obtain ⟨hμσ_top, hμσ_int⟩ := rieszEnergy_pair_cross hs hC hV_meas hV hμ_fin hσ_fin
  rw [(twoPot_int_eq hμσ_top hμσ_int hσ_V).2, (twoPot_int_eq hμμ_top hμμ_int hμ_V).2] at hlt
  set Δ := (2 * rieszBilin s μ μ + ∫ x, (V x).toReal ∂μ) -
    (2 * rieszBilin s μ σ + ∫ y, (V y).toReal ∂σ)
  set Q := rieszBilin s μ μ + rieszBilin s σ σ - 2 * rieszBilin s μ σ
  have hΔ : 0 < Δ := sub_pos.mpr hlt; set θ := min (1 / 2) (Δ / (2 * (Q + 1)))
  have hQ : 0 ≤ Q := rieszBilin_sub_nonneg hs hμ_sq hσ_sq hμμ_top hσσ_top hμμ_int hσσ_int
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hΔ (by linarith))
  obtain ⟨hρ_prob, _, hρ_eq⟩ := rieszEnergy_convex_combination hs hC hV_meas hV hμ_fin hσ_fin
    hθ.le ((min_le_left _ _).trans (by norm_num))
  have hmin := hμ_eq.2.2 _ hρ_prob; rw [rieszEnergy_eq_coe_integral_add hs hC hV_meas hV hμ_fin,
    ← rieszBilin_def, hρ_eq, EReal.coe_le_coe_iff] at hmin
  nlinarith [mul_neg_of_pos_of_neg hθ (by
    have : θ * Q < Δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ).trans_lt
      (by rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) two_pos]; nlinarith)
    linarith : -Δ + θ * Q < 0), show (1 - θ) * (rieszBilin s μ μ + ∫ x, (V x).toReal ∂μ) +
      θ * (rieszBilin s σ σ + ∫ x, (V x).toReal ∂σ) - θ * (1 - θ) * Q -
      (rieszBilin s μ μ + ∫ x, (V x).toReal ∂μ) = θ * (-Δ + θ * Q) by dsimp only [Δ, Q]; ring]
/-- Ball variational necessity criterion: if `2 U_s^μ + V ≥ c` `μ`-a.e. and
`2 U_s^μ + V ≤ c - ε` on an open ball `Metric.ball y₀ δ` on which `V ≤ M_V`, then `μ` is not an
equilibrium measure. -/
theorem not_isRieszEquilibriumMeasure_of_ball_lt {d : ℕ} (hd : 1 ≤ d) {s C : ℝ}
    (hs_low : -2 < s) (hs_high : s < d) (hC : 0 < C)
    {V : EuclideanSpace ℝ (Fin d) → EReal} (hV_meas : Measurable V)
    (hV : ∀ x, quadPotential C x ≤ V x) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ_fin : rieszEnergy s V μ ≠ ⊤) {c : ℝ}
    (hμ_ge : ∀ᵐ x ∂μ, c ≤ 2 * (rieszPotential s μ x).toReal + (V x).toReal)
    {y₀ : EuclideanSpace ℝ (Fin d)} {δ M_V ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hV_ub : ∀ y ∈ Metric.ball y₀ δ, V y ≤ (M_V : EReal)) (h_lt : ∀ y ∈ Metric.ball y₀ δ,
      ((2 : ℝ) : EReal) * rieszPotential s μ y + V y ≤ ((c - ε : ℝ) : EReal)) :
    ¬ IsRieszEquilibriumMeasure s V μ := by
  obtain ⟨hσ_prob, hσ_fin⟩ := rieszEnergy_ball_ne_top hd hs_high hδ hV_ub
  let σ := (volume (Metric.ball y₀ δ))⁻¹ • volume.restrict (Metric.ball y₀ δ)
  have : IsProbabilityMeasure σ := hσ_prob
  obtain ⟨hμ_sq, hμ_V, hμμ_top, hμμ_int, _⟩ :=
    rieszEnergy_finite_data hs_low hC hV_meas hV hμ_fin
  obtain ⟨_, hσ_V, _, _, _, hV_nb, hV_top_σ⟩ :=
    rieszEnergy_finite_data hs_low hC hV_meas hV hσ_fin
  obtain ⟨hμσ_top, hμσ_int⟩ := rieszEnergy_pair_cross hs_low hC hV_meas hV hμ_fin hσ_fin
  have hσ_ball : ∀ᵐ y ∂σ, y ∈ Metric.ball y₀ δ := by
    rw [ae_iff, smul_apply, smul_eq_mul, show {y | ¬y ∈ Metric.ball y₀ δ} = (Metric.ball y₀ δ)ᶜ
      from rfl, Measure.restrict_apply measurableSet_ball.compl]; simp
  have hint_σ : ∫ y, (2 * (rieszPotential s μ y).toReal + (V y).toReal) ∂σ ≤ c - ε :=
    (integral_mono_ae (twoPot_int_eq hμσ_top hμσ_int hσ_V).1 (integrable_const _) <|
      (hσ_ball.and (ae_two_potential_ereal_toReal hs_low hμ_sq hμσ_top hμσ_int hV_nb
        hV_top_σ)).mono fun y ⟨hyb, hy⟩ ↦ EReal.coe_le_coe_iff.mp <| hy ▸ h_lt y hyb).trans_eq
      (by simp)
  exact not_isRieszEquilibriumMeasure_of_exists_test_measure hs_low hC hV_meas hV hμ_fin hσ_fin
    (lt_of_le_of_lt hint_σ (lt_of_lt_of_le (by linarith) (le_trans (by simp)
      (integral_mono_ae (integrable_const _) (twoPot_int_eq hμμ_top hμμ_int hμ_V).1 hμ_ge))))

/-! ### Section 3: Hypersingular Blow-Up and Wall-Mass Equilibrium Reduction -/
private lemma ae_last_eq_of_wallMass_eq_one {m : ℕ} {a : ℝ} {μ : Measure (Euc (m + 1))}
    [IsProbabilityMeasure μ] (hwall : wallMass m a μ = 1) : ∀ᵐ x ∂μ, x (Fin.last m) = a := by
  rw [wallMass_def, Measure.real] at hwall; have hne := measure_ne_top μ (wallHyperplane m a)
  rw [ae_iff, show {x : Euc (m + 1) | ¬x (Fin.last m) = a} = (wallHyperplane m a)ᶜ by ext; simp,
    measure_compl (measurableSet_wallHyperplane m a) hne,
    show μ (wallHyperplane m a) = 1 by rw [← ENNReal.ofReal_toReal hne, hwall]; simp]; simp
/-- Any probability measure `μ` on `ℝ^{m+1}` with `wallMass m a μ = 1` factors as the pushforward
under `appendCoord m` of `(μ.map (euclideanDropLast m)) × δ_a`. -/
theorem eq_map_appendCoord_of_wallMass_eq_one (m : ℕ) {a : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))} [IsProbabilityMeasure μ]
    (hwall : wallMass m a μ = 1) : μ = ((μ.map (euclideanDropLast m)).prod
      (Measure.dirac a)).map (fun p ↦ appendCoord m p.1 p.2) := by
  rw [Measure.prod_dirac, Measure.map_map (measurable_appendCoord m) measurable_prodMk_right,
    Measure.map_map ((measurable_appendCoord m).comp measurable_prodMk_right)
      (measurable_euclideanDropLast m)]
  exact ((Measure.map_congr ((ae_last_eq_of_wallMass_eq_one hwall).mono fun x hx ↦ by
    ext i; exact Fin.lastCases (by simp [hx]) (fun _ ↦ by simp) i)).trans Measure.map_id).symm
/-- If `wallMass m a μ = 1` and `μ.map (euclideanDropLast m) = wallMeasure m s`, then `μ` equals
the fully confined measure `confinedMeasure m s a`. -/
theorem eq_confinedMeasure_of_map_eq_wallMeasure (m : ℕ) {s a : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))} [IsProbabilityMeasure μ]
    (hwall : wallMass m a μ = 1) (hmap : μ.map (euclideanDropLast m) = wallMeasure m s) :
    μ = confinedMeasure m s a := by
  rw [confinedMeasure_def, ← hmap]; exact eq_map_appendCoord_of_wallMass_eq_one m hwall
private lemma probMeasure_fin_zero_eq_dirac (η : Measure (Euc 0)) [IsProbabilityMeasure η] :
    η = Measure.dirac 0 := by
  ext S _; by_cases h0 : (0 : Euc 0) ∈ S
  · rw [show S = univ from eq_univ_iff_forall.mpr fun y ↦ by rwa [Subsingleton.elim y 0]]; simp
  · rw [show S = ∅ from eq_empty_iff_forall_notMem.mpr fun y hy ↦
      h0 (by rwa [← Subsingleton.elim y 0])]; simp
/-- In dimension `d = 1` (`m = 0`), any probability measure `μ` with `wallMass 0 a μ = 1` equals
`confinedMeasure 0 s a` (`-2 < s < 0`). -/
theorem eq_confinedMeasure_of_wallMass_eq_one {s a : ℝ} (hs_low : -2 < s) (hs_high : s < 0)
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure μ]
    (hwall : wallMass 0 a μ = 1) : μ = confinedMeasure 0 s a := by
  have : IsProbabilityMeasure (wallMeasure 0 s) := ⟨by
    rw [wallMeasure_def, show (fun x : Euc 0 ↦ ENNReal.ofReal (wallDensity 0 s x)) = 1 from
      funext fun x ↦ by simp [wallDensity_zero_dim hs_low hs_high x], withDensity_one]
    exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (ι := Fin 0)).measure_preimage_equiv univ).trans (by
        change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1; simp)⟩
  exact eq_confinedMeasure_of_map_eq_wallMeasure 0 hwall (by rw [probMeasure_fin_zero_eq_dirac
    (μ.map (euclideanDropLast 0)), probMeasure_fin_zero_eq_dirac (wallMeasure 0 s)])
/-- Energy identity for a measure lifted from `ℝ^m` to `{x_{m+1} = a} ⊂ ℝ^{m+1}` via
`appendCoord`. -/
theorem rieszEnergy_map_appendCoord_eq (m : ℕ) {s a : ℝ} (hs_low : -2 < s)
    (hs_high : s < (m : ℝ) + 1) (ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure ν] : rieszEnergy s (halfSpacePotential m s a)
      ((ν.prod (Measure.dirac a)).map (fun p ↦ appendCoord m p.1 p.2)) =
    rieszEnergy s (quadPotential (quadConst (m + 1) s)) ν +
      ((quadConst (m + 1) s * a ^ 2 : ℝ) : EReal) := by
  let C := quadConst (m + 1) s; let φ (y : Euc m) : Euc (m + 1) := appendCoord m y a
  have hC := quadConst_pos (d := m + 1) hs_low (by push_cast; exact hs_high)
  have hφ_m : Measurable φ := (measurable_appendCoord m).comp
    (.prodMk measurable_id measurable_const)
  let K (p : Euc (m + 1) × Euc (m + 1)) : EReal := rieszKernel s (p.1 - p.2) +
    ((1 / 2 : ℝ) : EReal) * (halfSpacePotential m s a p.1 + halfSpacePotential m s a p.2)
  let f (q : Euc m × Euc m) : EReal := rieszKernel s (q.1 - q.2) +
    ((1 / 2 : ℝ) : EReal) * (quadPotential C q.1 + quadPotential C q.2)
  have hKm : Measurable K := measurable_symmKernel s (measurable_halfSpacePotential m s a)
  have hKm_neg : Measurable fun p ↦ (-K p).toENNReal := hKm.neg.ereal_toENNReal
  have hpot (y) : halfSpacePotential m s a (φ y) =
      quadPotential C y + ((C * a ^ 2 : ℝ) : EReal) := by
    dsimp only [φ]; rw [halfSpacePotential_of_ge (by simp), norm_sq_appendCoord,
      quadPotential_def, mul_add, EReal.coe_add]
  have hkz (z : Euc m) : rieszKernel s (appendCoord m z 0) = rieszKernel s z := by
    have hn : ‖appendCoord m z 0‖ = ‖z‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp)
    rcases lt_or_ge s 0 with hs | hs; · simp [rieszKernel_of_neg hs, rieszKernelReal_def, hn]
    by_cases hz : z = 0
    · subst hz; rw [show appendCoord m 0 0 = 0 from norm_eq_zero.mp (by simpa using hn),
        rieszKernel_zero_of_nonneg hs, rieszKernel_zero_of_nonneg hs]
    · rw [rieszKernel_of_ne_zero s fun h ↦ hz (norm_eq_zero.mp (hn.symm.trans (by simp [h]))),
        rieszKernel_of_ne_zero s hz, rieszKernelReal_def, rieszKernelReal_def, hn]
  have hKc (q : Euc m × Euc m) : K (φ q.1, φ q.2) = f q + ((C * a ^ 2 : ℝ) : EReal) := by
    dsimp only [K, f, φ]; rw [appendCoord_sub, sub_self, hkz, hpot, hpot, quadPotential_def,
      quadPotential_def]
    induction rieszKernel s (q.1 - q.2) using EReal.rec with
    | bot | top => simp [← EReal.coe_add, ← EReal.coe_mul]
    | coe v => simp only [← EReal.coe_add, ← EReal.coe_mul]; congr 1; ring
  rw [Measure.prod_dirac, Measure.map_map (measurable_appendCoord m) measurable_prodMk_right,
    rieszEnergy_def]; change erealIntegral ((ν.map φ).prod (ν.map φ)) K = _
  rw [erealIntegral_def, Measure.map_prod_map ν ν hφ_m hφ_m, lintegral_map hKm.ereal_toENNReal
    (hφ_m.prodMap hφ_m), lintegral_map hKm_neg (hφ_m.prodMap hφ_m)]
  simp only [Prod.map, hKc, ← erealIntegral_def]; rw [rieszEnergy_def]; change erealIntegral
    (ν.prod ν) (fun q ↦ f q + ((C * a ^ 2 : ℝ) : EReal)) = erealIntegral (ν.prod ν) f + _
  have hf : AEMeasurable f (ν.prod ν) :=
    (measurable_symmKernel s (measurable_quadPotential (d := m) C)).aemeasurable
  obtain ⟨_, _, c₂, _, hc⟩ :=
    rieszKernel_add_potential_coercive (d := m) hs_low hC fun _ ↦ le_rfl
  have hle (q) : ((-c₂ : ℝ) : EReal) ≤ f q := (EReal.coe_le_coe_iff.mpr (by
    nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖])).trans (hc q.1 q.2)
  rw [erealIntegral_eq_add_lintegral_sub (ν.prod ν) (hf.add_const _) fun q ↦
    EReal.coe_add (-c₂) (C * a ^ 2) ▸ add_le_add (hle q) le_rfl,
    erealIntegral_eq_add_lintegral_sub (ν.prod ν) hf hle]
  simp_rw [show ∀ q, (f q + ((C * a ^ 2 : ℝ) : EReal) -
      ((-c₂ + C * a ^ 2 : ℝ) : EReal)).toENNReal = (f q - ((-c₂ : ℝ) : EReal)).toENNReal from
    fun q ↦ by
      induction f q using EReal.rec with
      | bot | top => simp only [EReal.bot_add, sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]
      | coe v => simp only [← EReal.coe_add, ← EReal.coe_sub]; congr 2; ring]
  set r := ∫⁻ q, (f q - ((-c₂ : ℝ) : EReal)).toENNReal ∂(ν.prod ν)
  by_cases hr : r = ⊤; · simp only [hr, EReal.coe_ennreal_top, EReal.top_add_coe]
  rw [← ENNReal.ofReal_toReal hr, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
/-- For any probability measure `μ` carried on `{x_{m+1} = a}`, the half-space Riesz energy equals
the `m`-dimensional unconstrained Riesz energy of `μ.map (euclideanDropLast m)` shifted by
`C_{m+1, s} a^2`. -/
theorem rieszEnergy_halfSpace_eq_wall_of_wallMass_eq_one (m : ℕ) {s a : ℝ}
    (hs_low : -2 < s) (hs_high : s < (m : ℝ) + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))} [IsProbabilityMeasure μ]
    (hwall : wallMass m a μ = 1) : rieszEnergy s (halfSpacePotential m s a) μ =
    rieszEnergy s (quadPotential (quadConst (m + 1) s)) (μ.map (euclideanDropLast m)) +
      ((quadConst (m + 1) s * a ^ 2 : ℝ) : EReal) := by
  conv_lhs => rw [eq_map_appendCoord_of_wallMass_eq_one m hwall]
  exact rieszEnergy_map_appendCoord_eq m (a := a) hs_low hs_high (μ.map (euclideanDropLast m))
/-- If `μ` is a half-space equilibrium measure with `wallMass m a μ = 1`, then its projection
`μ.map (euclideanDropLast m)` is an unconstrained equilibrium measure on `ℝ^m` for
`quadPotential (quadConst (m + 1) s)`. -/
theorem isRieszEquilibriumMeasure_wall_of_wallMass_eq_one (m : ℕ) {s a : ℝ}
    (hs_low : -2 < s) (hs_high : s < (m : ℝ) + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
    (hμ : IsRieszEquilibriumMeasure s (halfSpacePotential m s a) μ)
    (hwall : wallMass m a μ = 1) : IsRieszEquilibriumMeasure s
      (quadPotential (quadConst (m + 1) s)) (μ.map (euclideanDropLast m)) := by
  rw [isRieszEquilibriumMeasure_iff] at hμ ⊢; have : IsProbabilityMeasure μ := hμ.1
  have heq := rieszEnergy_halfSpace_eq_wall_of_wallMass_eq_one m hs_low hs_high hwall
  refine ⟨inferInstance, fun htop ↦ hμ.2.1 (by rw [heq, htop, EReal.top_add_coe]), fun η _ ↦ ?_⟩
  have hle := hμ.2.2 ((η.prod (Measure.dirac a)).map fun p ↦ appendCoord m p.1 p.2) inferInstance
  rw [heq, rieszEnergy_map_appendCoord_eq m hs_low hs_high η] at hle
  by_contra hlt; exact not_lt_of_ge hle (EReal.add_lt_add_right_coe (not_le.mp hlt) _)
/-- Hypersingular hyperplane blow-up: when `(m : ℝ) ≤ s < (m : ℝ) + 1` (i.e., `s ∈ [d - 1, d)`
with `d = m + 1`), any probability measure `μ` supported entirely on the hard wall `{x_d = a}` has
infinite half-space Riesz energy `I_{V_a}[μ] = +∞`. -/
theorem rieszEnergy_halfSpace_eq_top_of_wallMass_eq_one (m : ℕ) {s a : ℝ}
    (hs_low : (m : ℝ) ≤ s) (hs_high : s < (m : ℝ) + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))} [IsProbabilityMeasure μ]
    (hwall : wallMass m a μ = 1) : rieszEnergy s (halfSpacePotential m s a) μ = ⊤ := by
  by_contra hμ_fin; have hs2 : -2 < s := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hC := quadConst_pos (d := m + 1) hs2 (by push_cast; exact hs_high)
  by_cases hm0 : m = 0
  · subst hm0; have hμ_last := ae_last_eq_of_wallMass_eq_one hwall
    have hμ_top := ae_rieszKernel_ne_top_self_of_rieszEnergy_ne_top hs2 hC
      (measurable_halfSpacePotential 0 s a)
      (fun x ↦ by rw [quadPotential_def, halfSpacePotential_def]; split_ifs <;> simp) hμ_fin
    obtain ⟨p, hp, hp1, hp2⟩ := (hμ_top.and ((Measure.quasiMeasurePreserving_fst.ae hμ_last).and
      (Measure.quasiMeasurePreserving_snd.ae hμ_last))).exists
    have hpeq : p.1 = p.2 := by
      ext i; obtain rfl : i = Fin.last 0 := Fin.ext (by omega); exact hp1.trans hp2.symm
    exact hp (by rw [hpeq, sub_self, rieszKernel_zero_of_nonneg (by simpa using hs_low)])
  let ν := μ.map (euclideanDropLast m)
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (measurable_euclideanDropLast m) MeasurableSet.univ]; simp⟩
  have hν_fin : rieszEnergy s (quadPotential (quadConst (m + 1) s)) ν ≠ ⊤ := fun htop ↦
    hμ_fin (by rw [rieszEnergy_halfSpace_eq_wall_of_wallMass_eq_one m hs2 hs_high hwall, htop,
      EReal.top_add_coe])
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hs_pos := hm_pos.trans_le hs_low
  obtain ⟨_, _, hν_top, hν_int, _⟩ := rieszEnergy_finite_data (by linarith) hC
    (measurable_quadPotential _) (fun _ ↦ le_rfl) hν_fin
  have hν_ne : ∀ᵐ p ∂(ν.prod ν), p.1 ≠ p.2 :=
    hν_top.mono fun _ hp h ↦ hp (by rw [h, sub_self, rieszKernel_zero_of_nonneg hs_pos.le])
  let B (R : ℕ) : Set (Euc m) := {x | ∀ i : Fin m, -(R : ℝ) ≤ x i ∧ x i < R}
  have hBt : Tendsto (fun R ↦ ν (B R)) atTop (𝓝 1) := by
    rw [← measure_univ (μ := ν), ← (iUnion_eq_univ_iff (f := B)).mpr fun x ↦ ⟨⌈‖x‖⌉₊ + 1,
      fun i ↦ (abs_lt.mp ((PiLp.norm_apply_le x i).trans_lt ((Nat.le_ceil _).trans_lt
        (by exact_mod_cast Nat.lt_succ_self _)))).imp le_of_lt id⟩]
    exact tendsto_measure_iUnion_atTop fun _ _ hR _ hx i ↦ ⟨by linarith [(hx i).1,
      (Nat.cast_le.mpr hR : (_ : ℝ) ≤ _)], (hx i).2.trans_le (by gcongr)⟩
  obtain ⟨R, hR1, hBR⟩ := ((eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩).and (hBt.eventually
    (Ioi_mem_nhds (ENNReal.ofReal_lt_one.mpr (by norm_num) : ENNReal.ofReal (1 / 2) < 1)))).exists
  have hBR_r : (1 / 2 : ℝ) ≤ ν.real (B R) := (ENNReal.toReal_ofReal (by norm_num)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top ν (B R)) hBR.le)
  let w (N : ℕ) : ℝ := 2 * (R : ℝ) / N
  let Q (N : ℕ) (k : Fin m → Fin N) : Set (Euc m) := {x | ∀ i : Fin m,
    -(R : ℝ) + w N * (k i : ℝ) ≤ x i ∧ x i < -(R : ℝ) + w N * ((k i : ℝ) + 1)}
  have hQ_m (N k) : MeasurableSet (Q N k) := (show Q N k = ⋂ i : Fin m, (fun x : Euc m ↦ x i) ⁻¹'
    Ico (-(R : ℝ) + w N * (k i : ℝ)) (-(R : ℝ) + w N * ((k i : ℝ) + 1)) by ext; simp [Q]) ▸
    .iInter fun i ↦ measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  have hQ_disj {N : ℕ} : Pairwise fun k₁ k₂ ↦ Disjoint (Q N k₁) (Q N k₂) := fun k₁ k₂ hne ↦
    disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; have hw : 0 ≤ w N := by positivity
      have hc (a b : Fin N) (hab : (a : ℕ) < b) : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hi) with h | h <;>
        linarith [(h1 i).1, (h1 i).2, (h2 i).1, (h2 i).2,
          mul_le_mul_of_nonneg_left (hc _ _ h) hw]
  have hB_sub {N : ℕ} (hN : 1 ≤ N) : B R ⊆ ⋃ k : Fin m → Fin N, Q N k := fun x hx ↦ by
    have hw : 0 < w N := by positivity
    have ht (i : Fin m) : 0 ≤ (x i + R) / w N := div_nonneg (by linarith [(hx i).1]) hw.le
    refine mem_iUnion.mpr ⟨fun i ↦ ⟨Nat.floor ((x i + R) / w N), (Nat.cast_lt (α := ℝ)).mp <|
      (Nat.floor_le (ht i)).trans_lt (by rw [div_lt_iff₀ hw, show (N : ℝ) * w N = 2 * R by
        dsimp only [w]; field_simp [(Nat.cast_pos.mpr hN).ne']]; linarith [(hx i).2])⟩,
      fun i ↦ ⟨by linarith [(le_div_iff₀ hw).mp (Nat.floor_le (ht i))],
        by linarith [(div_lt_iff₀ hw).mp (Nat.lt_floor_add_one ((x i + R) / w N))]⟩⟩
  let δ (N : ℕ) : ℝ := Real.sqrt m * w N
  let S (N : ℕ) : Set (Euc m × Euc m) := {p | ‖p.1 - p.2‖ ≤ δ N}
  let c₀ : ℝ := (4 * s * (Real.sqrt m) ^ s * (2 * (R : ℝ)) ^ s)⁻¹
  have hI_lb (N : ℕ) (hN : 1 ≤ N) :
      c₀ ≤ ∫ p in S N, rieszKernelReal s (p.1 - p.2) ∂(ν.prod ν) := by
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr hR1
    have hwp : 0 < w N := (by positivity); have hδp : 0 < δ N := (by positivity)
    have hQ_sub : (⋃ k, Q N k ×ˢ Q N k) ⊆ S N := iUnion_subset fun k p ⟨h1, h2⟩ ↦ le_of_sq_le_sq
      (by rw [EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply]
          exact (Finset.sum_le_sum fun i _ ↦ sq_le_sq' (b := w N) (by linarith [(h1 i).1,
            (h2 i).2]) (by linarith [(h1 i).2, (h2 i).1])).trans_eq
              (by simp [δ, mul_pow, Real.sq_sqrt hm_pos.le])) hδp.le
    have hCS : 1 / (4 * (N : ℝ) ^ m) ≤ ∑ k : Fin m → Fin N, ν.real (Q N k) ^ 2 := by
      have := (hBR_r.trans (measureReal_mono (hB_sub hN))).trans (measureReal_iUnion_fintype_le _)
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k ↦ ν.real (Q N k))
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hcs
      rw [← div_div, div_le_iff₀ (pow_pos hNp m)]; nlinarith
    have hcell (k) : (1 / s) * (δ N) ^ (-s) * ν.real (Q N k) ^ 2 ≤
        ∫ p in Q N k ×ˢ Q N k, rieszKernelReal s (p.1 - p.2) ∂(ν.prod ν) := by
      rw [← show (ν.prod ν).real (Q N k ×ˢ Q N k) = ν.real (Q N k) ^ 2 by
          rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← sq]; rfl,
        mul_comm _ ((ν.prod ν).real _), ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on_ae (integrableOn_const (hs := measure_ne_top _ _))
        hν_int.integrableOn ((hQ_m N k).prod (hQ_m N k)) (hν_ne.mono fun p hne hp ↦ ?_)
      rw [rieszKernelReal_of_ne_zero hs_pos.ne']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr
        (sub_ne_zero.mpr hne)) (hQ_sub (mem_iUnion.mpr ⟨k, hp⟩)) (by linarith)) (by positivity)
    refine ((le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (x := (N : ℝ))
      (by exact_mod_cast hN) (sub_nonneg.mpr hs_low))).trans_eq (by
        dsimp only [c₀, δ, w]; rw [Real.rpow_sub hNp, Real.rpow_natCast, Real.rpow_neg hδp.le,
          Real.mul_rpow (Real.sqrt_nonneg m) hwp.le, Real.div_rpow (by positivity) hNp.le]
        field_simp : c₀ * (N : ℝ) ^ (s - m) =
          (1 / s) * (δ N) ^ (-s) * (1 / (4 * (N : ℝ) ^ m)))).trans
      ((mul_le_mul_of_nonneg_left hCS (by positivity : 0 ≤ (1 / s) * (δ N) ^ (-s))).trans ?_)
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun k _ ↦ hcell k).trans ?_
    rw [← integral_iUnion_fintype (fun k ↦ (hQ_m N k).prod (hQ_m N k))
      (fun _ _ hne ↦ (hQ_disj hne).set_prod_left _ _) fun _ ↦ hν_int.integrableOn]
    exact setIntegral_mono_set hν_int.integrableOn (ae_of_all _ fun p ↦ by
      dsimp only [Pi.zero_apply]; rw [rieszKernelReal_of_ne_zero hs_pos.ne']; positivity)
      (ae_of_all _ fun _ h ↦ hQ_sub h)
  have hδ : Tendsto δ atTop (𝓝 0) := by simpa [δ, w, mul_zero] using ((tendsto_const_nhds
    (x := 2 * (R : ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_mul (Real.sqrt m)
  refine not_le_of_gt (by positivity : 0 < c₀) (le_of_tendsto_of_tendsto tendsto_const_nhds ?_
    (eventually_atTop.mpr ⟨1, hI_lb⟩))
  have hS_m (N) : MeasurableSet (S N) := measurableSet_le (by fun_prop) measurable_const
  simpa [integral_zero, integral_indicator, hS_m] using tendsto_integral_of_dominated_convergence
    (fun p ↦ ‖rieszKernelReal s (p.1 - p.2)‖) (fun N ↦ ((rieszKernelReal_prod_meas s).indicator
      (hS_m N)).aestronglyMeasurable) hν_int.norm (fun _ ↦ ae_of_all _ fun _ ↦
        norm_indicator_le_norm_self _ _) (hν_ne.mono fun p hp ↦ tendsto_const_nhds.congr'
      ((hδ.eventually (Iio_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hp)))).mono fun _ hN ↦
        (indicator_of_notMem (fun h ↦ not_lt_of_ge h hN) _).symm))
/-- In the hypersingular regime `s ∈ [d - 1, d)` (`d = m + 1`), the half-space equilibrium
measure always has strict partial wall mass `wallMass m a μ < 1`. -/
theorem wallMass_lt_one_of_isRieszEquilibriumMeasure_hypersingular (m : ℕ) {s a : ℝ}
    (hs_low : (m : ℝ) ≤ s) (hs_high : s < (m : ℝ) + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
    (hμ : IsRieszEquilibriumMeasure s (halfSpacePotential m s a) μ) : wallMass m a μ < 1 := by
  rw [isRieszEquilibriumMeasure_iff] at hμ; have : IsProbabilityMeasure μ := hμ.1
  exact lt_of_le_of_ne
    (by rw [wallMass_def, ← probReal_univ (μ := μ)]; exact measureReal_mono (subset_univ _))
    fun heq ↦ hμ.2.1 (rieszEnergy_halfSpace_eq_top_of_wallMass_eq_one m hs_low hs_high heq)
end Papers.arxiv_2608_11813
