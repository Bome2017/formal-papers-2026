module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.TrajectoryWitness
public import Papers.arxiv_2605_27316.ErrataCounterexamples

import Papers.arxiv_2605_27316.InvarianceExistence
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Final-Iterate Corollary Counterexamples

This module completes the Case 1 final-iterate refutation for `arXiv:2605.27316v1` under standard
Lean axioms:

- `Papers.«arxiv-2605.27316».erratum_final_iterate_corollaries`: using genuine Markov
  trajectories (`promotTrajMeasure`) on `S = [-1, 1]`, `f(x) = 2 - x²`, `p = N(0, 1)`,
  `g(θ, y) = exp(θ y)`, disproves the literal final-iterate `t = T` claims in
  `\label{cor:pgs-epgs-conv}`, `\label{cor:dimwise-rate}`, and `\label{cor:final-LOO-complexity}`
  even under all repaired standing and threshold hypotheses (justifying the `∃ t < T` repair).

For the joint non-vacuity witness across Sections 3–4, see
`Papers/arxiv-2605.27316/JointNonVacuity.lean`.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (`\label{cor:pgs-epgs-conv}`, `\label{cor:dimwise-rate}`,
  `\label{cor:final-LOO-complexity}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

/-! ### Section 1: 1D Gaussian Quadrature, Deterministic Trajectory, and `R²` Helpers -/

section FinalIterateHelpers

/-- Fourth score moment integrability for the standard 1D Gaussian kernel. -/
lemma integrable_gaussian_score_pow_four :
    Integrable (fun z : ℝ ↦
      gaussianPDFReal 0 1 z * (kernelScore (gaussianPDFReal 0 1) z) ^ 4) volume := by
  have hgauss : gaussianPDFReal 0 1 =
      fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
    funext fun t ↦ by simp [gaussianPDFReal_def]
  have hd : ∀ z : ℝ, HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
    intro z
    rw [hgauss]
    have hpow : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-z) z :=
      (((hasDerivAt_pow 2 z).fun_neg).div_const 2).congr_deriv (by ring)
    exact (hpow.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
  have heq : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * (kernelScore (gaussianPDFReal 0 1) z) ^ 4) =
      fun z : ℝ ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt 2) ^ 4 *
          (|z / Real.sqrt 2| ^ (4 : ℝ) * Real.exp (-|z / Real.sqrt 2| ^ (2 : ℝ))) := by
    ext z
    rw [kernelScore_def, (hd z).deriv, hgauss]
    have hpos := (Real.exp_pos (-z ^ 2 / 2)).ne'
    have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hr4 : |z / Real.sqrt 2| ^ (4 : ℝ) = (z / Real.sqrt 2) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |z / Real.sqrt 2| ^ 4 = ((|z / Real.sqrt 2|) ^ 2) ^ 2 by ring, sq_abs]
      ring
    have hr2 : |z / Real.sqrt 2| ^ (2 : ℝ) = z ^ 2 / 2 := by
      rw [Real.rpow_two, sq_abs, div_pow, hsq2]
    rw [hr4, hr2, show -(z ^ 2 / 2) = -z ^ 2 / 2 by ring, div_pow]
    field_simp [hpi, hpos, h2]
  rw [heq]
  have hgam : Integrable (fun u : ℝ ↦ |u| ^ (4 : ℝ) * Real.exp (-|u| ^ (2 : ℝ))) volume :=
    (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (p := 2) (q := 4) two_pos).mpr
      (by norm_num)
  exact (hgam.comp_div (Real.sqrt_pos.mpr two_pos).ne').const_mul _

private lemma isoSmoothedGrad_quad1d_neg_one_pos {c θ : ℝ} (hθ : 0 < θ) :
    0 < isoSmoothedGrad 1 (lInfCube 0 1) (fun x ↦ c - (x 0) ^ 2)
      (gaussianPDFReal 0 1) expTransform θ 1 (WithLp.toLp 2 fun _ ↦ -1) 0 := by
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ c - (x 0) ^ 2) := by
    have h0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    fun_prop
  have hmono : Monotone (expTransform θ) :=
    ((isMonotoneTransform_iff.mp isMonotoneTransform_expTransform) θ hθ).monotone
  rw [isoSmoothedGrad_lInfCube_finOne zero_le_one (fun t ↦ c - t ^ 2)
    isFisherRegularKernel_gaussian hf_cont.continuousOn hmono zero_lt_one
    (WithLp.toLp 2 fun _ ↦ -1)]
  have hp_std : gaussianPDFReal 0 1 =
      fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) :=
    funext fun z ↦ by simp [gaussianPDFReal_def]
  have hscore_eq : ∀ t : ℝ,
      kernelScore (gaussianPDFReal 0 1) ((t - (-1 : ℝ)) / 1) = -(t + 1) := fun t ↦ by
    rw [kernelScore_def, div_one]
    have hpow : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 2) (-(t + 1)) (t - (-1)) :=
      (((hasDerivAt_pow 2 (t - (-1))).fun_neg).div_const 2).congr_deriv (by ring)
    have hd : HasDerivAt (gaussianPDFReal 0 1)
        (-(t + 1) * gaussianPDFReal 0 1 (t - (-1))) (t - (-1)) := by
      rw [hp_std]
      exact (hpow.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
    rw [hd.deriv]
    have hne := (gaussianPDFReal_pos 0 1 (t - (-1)) one_ne_zero).ne'
    exact mul_div_cancel_right₀ _ hne
  have hcongr : EqOn
      (fun t : ℝ ↦ expTransform θ (c - t ^ 2) * (1⁻¹ * gaussianPDFReal 0 1 ((t - (-1 : ℝ)) / 1)) *
        -(1⁻¹ * kernelScore (gaussianPDFReal 0 1) ((t - (-1 : ℝ)) / 1)))
      (fun t : ℝ ↦ expTransform θ (c - t ^ 2) * gaussianPDFReal 0 1 (t + 1) * (t + 1))
      (Set.uIcc (-1 : ℝ) 1) := fun t _ ↦ by
    dsimp only
    rw [hscore_eq t]
    simp only [inv_one, one_mul, div_one, neg_neg, sub_neg_eq_add]
  have heq_int := intervalIntegral.integral_congr (μ := volume) hcongr
  have hcongr_simp :
      (∫ t in (-1 : ℝ)..1,
        expTransform θ (c - t ^ 2) *
          (1⁻¹ * gaussianPDFReal 0 1 ((t - (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) 0) / 1)) *
          -(1⁻¹ * kernelScore (gaussianPDFReal 0 1)
            ((t - (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ))) 0) / 1))) =
      ∫ t in (-1 : ℝ)..1, expTransform θ (c - t ^ 2) * gaussianPDFReal 0 1 (t + 1) * (t + 1) :=
    heq_int
  rw [hcongr_simp]
  have hcont_integrand : Continuous
      fun t : ℝ ↦ expTransform θ (c - t ^ 2) * gaussianPDFReal 0 1 (t + 1) * (t + 1) := by
    rw [show (fun t : ℝ ↦ expTransform θ (c - t ^ 2) * gaussianPDFReal 0 1 (t + 1) * (t + 1)) =
        fun t ↦ Real.exp (θ * (c - t ^ 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + 1) ^ 2 / 2)) * (t + 1) from
      funext fun t ↦ by simp [expTransform_apply, hp_std]]
    fun_prop
  exact intervalIntegral.integral_pos (by norm_num) hcont_integrand.continuousOn
    (fun t ht ↦ mul_nonneg (mul_nonneg (by rw [expTransform_apply]; exact (Real.exp_pos _).le)
      (gaussianPDFReal_nonneg 0 1 _)) (by linarith [ht.1]))
    ⟨0, by norm_num, mul_pos (mul_pos (by rw [expTransform_apply]; exact Real.exp_pos _)
      (gaussianPDFReal_pos 0 1 (0 + 1) one_ne_zero)) (by norm_num : (0 : ℝ) < 0 + 1)⟩

/-- By oddness, the 1D isotropic smoothed gradient of `c - x₀²` vanishes at `0`. -/
lemma isoSmoothedGrad_quad1d_zero {r c θ : ℝ} (hr : 0 ≤ r) (hθ : 0 < θ) :
    isoSmoothedGrad 1 (lInfCube 0 r) (fun x ↦ c - (x 0) ^ 2)
      (gaussianPDFReal 0 1) expTransform θ 1 0 = 0 := by
  ext i
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  simp only [PiLp.zero_apply]
  have hf_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ c - (x 0) ^ 2) := by
    have h0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    fun_prop
  have hmono : Monotone (expTransform θ) :=
    ((isMonotoneTransform_iff.mp isMonotoneTransform_expTransform) θ hθ).monotone
  rw [isoSmoothedGrad_lInfCube_finOne hr (fun t ↦ c - t ^ 2) isFisherRegularKernel_gaussian
    hf_cont.continuousOn hmono zero_lt_one 0]
  have hp_std : gaussianPDFReal 0 1 =
      fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) :=
    funext fun z ↦ by simp [gaussianPDFReal_def]
  have hscore_eq : ∀ t : ℝ, kernelScore (gaussianPDFReal 0 1) ((t - 0) / 1) = -t := fun t ↦ by
    rw [kernelScore_def, sub_zero, div_one]
    have hpow : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 2) (-t) t :=
      (((hasDerivAt_pow 2 t).fun_neg).div_const 2).congr_deriv (by ring)
    have hd : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
      rw [hp_std]
      exact (hpow.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
    rw [hd.deriv]
    have hne := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
    exact mul_div_cancel_right₀ _ hne
  have hcongr : EqOn
      (fun t : ℝ ↦ expTransform θ (c - t ^ 2) *
          (1⁻¹ * gaussianPDFReal 0 1 ((t - (0 : EuclideanSpace ℝ (Fin 1)) 0) / 1)) *
          -(1⁻¹ * kernelScore (gaussianPDFReal 0 1)
            ((t - (0 : EuclideanSpace ℝ (Fin 1)) 0) / 1)))
      (fun t : ℝ ↦ Real.exp (θ * (c - t ^ 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) * t)
      (Set.uIcc (-r) r) := fun t _ ↦ by
    simp only [PiLp.zero_apply, inv_one, one_mul, expTransform_apply]
    rw [hscore_eq t]
    simp [hp_std]
  rw [intervalIntegral.integral_congr hcongr]
  have hcont_odd : Continuous fun t : ℝ ↦ Real.exp (θ * (c - t ^ 2)) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) * t := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_odd.intervalIntegrable (-r) 0) (hcont_odd.intervalIntegrable 0 r)
  have hneg : ∫ t in (-r)..0, Real.exp (θ * (c - t ^ 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) * t =
      -(∫ t in (0 : ℝ)..r, Real.exp (θ * (c - t ^ 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) * t) := by
    have hcongr2 : EqOn
        (fun t : ℝ ↦ Real.exp (θ * (c - t ^ 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) * t)
        (fun t : ℝ ↦ -(Real.exp (θ * (c - (-t) ^ 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(-t) ^ 2 / 2)) * (-t)))
        (Set.uIcc (-r) 0) :=
      fun t _ ↦ by simp only [neg_sq]; ring
    rw [intervalIntegral.integral_congr hcongr2, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_neg (f := fun u : ℝ ↦ Real.exp (θ * (c - u ^ 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) * u),
      neg_zero, neg_neg]
  linarith

private lemma detTraj_hits_neg_one {θ : ℝ} (hθ : 0 < θ) (η : ℕ → ℝ)
    (hη_nn : ∀ t, 0 ≤ η t) (hη_le : ∀ t, η t ≤ 1) (T : ℕ) :
    let S := lInfCube (0 : EuclideanSpace ℝ (Fin 1)) 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 - (x 0) ^ 2
    ∃ μInit : EuclideanSpace ℝ (Fin 1),
      detTraj S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) μInit η T =
        WithLp.toLp 2 (fun _ ↦ -1) ∧
      ∀ t ≤ T, ‖detTraj S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) μInit η t‖ ≤
        2 + 2 * (T : ℝ) * Real.exp (2 * θ) := by
  intro S f
  have hf_cont : Continuous f := by
    dsimp [f]
    have h0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    fun_prop
  have hmax : IsUniqueGlobalMaxOn S f 0 := by
    refine isUniqueGlobalMaxOn_iff.mpr ⟨mem_lInfCube_self 0 zero_le_one, fun x _ hne ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h ↦ hne (by ext i; fin_cases i; exact h)
    dsimp [f]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    linarith [sq_pos_of_ne_zero hx0]
  have hLip := lem_lip_grad_aniso (d := 1) (S := S) (f := f) (xStar := 0)
    (p := gaussianPDFReal 0 1) (I := 1) (K := gaussianK) (g := expTransform) (θ := θ)
    (σ := fun _ ↦ 1) (isCompact_lInfCube 0 1) hf_cont.continuousOn hmax.isGlobalMaxOn
    isFisherRegularKernel_gaussian isMonotoneTransform_expTransform
    isNonnegTransform_expTransform hθ (fun _ ↦ zero_lt_one)
  set C_grad := Real.exp (2 * θ)
  have hgrad_bd : ∀ μ : EuclideanSpace ℝ (Fin 1),
      ‖smoothedGrad 1 S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) μ‖ ≤ C_grad :=
    fun μ ↦ by
      have hb := g_bounds_of_globalMax hmax.isGlobalMaxOn isMonotoneTransform_expTransform
        isNonnegTransform_expTransform hθ
      have h0 := norm_smoothedGrad_le (isCompact_lInfCube 0 1) hf_cont.continuousOn
        isFisherRegularKernel_gaussian
        ((isMonotoneTransform_iff.mp isMonotoneTransform_expTransform) θ hθ).monotone
        hb.1 hb.2 (fun _ ↦ zero_lt_one) μ
      have hsq1 : Real.sqrt (1 * ∑ _i : Fin 1, ((1 : ℝ)⁻¹) ^ 2) = 1 := by simp
      have hg2 : expTransform θ (f 0) = Real.exp (2 * θ) := by
        simp [expTransform_apply, f, mul_comm]
      rwa [hsq1, mul_one, hg2] at h0
  let φ : ℕ → ℝ → ℝ := fun t u ↦
    (detTraj S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1)
      (WithLp.toLp 2 fun _ ↦ u) η t) 0
  have hφ_cont : ∀ t : ℕ, Continuous (φ t) := fun t ↦ by
    induction t with
    | zero =>
      rw [show φ 0 = id from funext fun u ↦ by simp [φ, detTraj_zero]]
      exact continuous_id
    | succ t ih =>
      have heq : φ (t + 1) = fun u ↦ φ t u + η t *
          (smoothedGrad 1 S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1)
            (WithLp.toLp 2 fun _ ↦ φ t u)) 0 := funext fun u ↦ by
        dsimp only [φ]
        rw [detTraj_succ]
        have htoLp : detTraj S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1)
            (WithLp.toLp 2 fun _ ↦ u) η t = WithLp.toLp 2 fun _ ↦ φ t u := by
          ext i; fin_cases i; rfl
        rw [htoLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      rw [heq]
      refine ih.add (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (hLip.continuous_grad.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ ih)))))
  have hφ_zero : ∀ t : ℕ, φ t 0 = 0 := fun t ↦ by
    induction t with
    | zero => simp [φ, detTraj_zero]
    | succ t ih =>
      have h0 : detTraj S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1)
          (WithLp.toLp 2 fun _ ↦ 0) η t = 0 := by
        ext i; fin_cases i; exact ih
      dsimp only [φ]
      rw [detTraj_succ, h0]
      have hgrad0 : smoothedGrad 1 S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) 0 = 0 := by
        simpa [← isoSmoothedGrad_def] using isoSmoothedGrad_quad1d_zero (c := 2) zero_le_one hθ
      rw [hgrad0, smul_zero, add_zero, PiLp.zero_apply]
  have hφ_step_bd : ∀ (t : ℕ) (u : ℝ), |φ (t + 1) u - φ t u| ≤ C_grad := fun t u ↦ by
    dsimp only [φ]
    rw [detTraj_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (hη_nn t)]
    set μt := detTraj S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1)
      (WithLp.toLp 2 fun _ ↦ u) η t
    have hcoord_le :
        |smoothedGrad 1 S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) μt 0| ≤
          ‖smoothedGrad 1 S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) μt‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (smoothedGrad 1 S f (gaussianPDFReal 0 1) expTransform θ
          (fun _ ↦ 1) μt) 0
    have hcoord : |smoothedGrad 1 S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) μt 0| ≤
        C_grad :=
      hcoord_le.trans (hgrad_bd μt)
    calc η t * |smoothedGrad 1 S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) μt 0|
        ≤ 1 * C_grad := mul_le_mul (hη_le t) hcoord (abs_nonneg _) zero_le_one
      _ = C_grad := one_mul _
  have hφ_bound : ∀ (t : ℕ) (u : ℝ), |φ t u - u| ≤ (t : ℝ) * C_grad := fun t u ↦ by
    induction t with
    | zero => simp [φ, detTraj_zero]
    | succ t ih =>
      have htri : |φ (t + 1) u - u| ≤ |φ (t + 1) u - φ t u| + |φ t u - u| := by
        simpa [sub_add_sub_cancel] using abs_add_le (φ (t + 1) u - φ t u) (φ t u - u)
      have hstep := hφ_step_bd t u
      push_cast
      linarith
  let a : ℝ := -(2 + (T : ℝ) * C_grad)
  have ha_le0 : a ≤ 0 := by
    have : 0 ≤ (T : ℝ) * C_grad := mul_nonneg (Nat.cast_nonneg T) (Real.exp_pos _).le
    linarith
  have hφ_a : φ T a ≤ -1 := by
    have h1 := (abs_le.mp (hφ_bound T a)).2
    dsimp only [a] at h1 ⊢
    linarith
  have hφ_0 : (-1 : ℝ) ≤ φ T 0 := by rw [hφ_zero T]; norm_num
  obtain ⟨uStar, huStar_mem, huStar_eq⟩ := intermediate_value_Icc ha_le0
    (hφ_cont T).continuousOn ⟨hφ_a, hφ_0⟩
  let μInit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ uStar
  refine ⟨μInit, ?_, fun t ht ↦ ?_⟩
  · ext i; fin_cases i; exact huStar_eq
  · have hnorm_eq : ‖detTraj S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) μInit η t‖ =
        |φ t uStar| := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, φ, μInit]
    rw [hnorm_eq]
    have hu_abs : |uStar| ≤ 2 + (T : ℝ) * C_grad := abs_le.mpr
      ⟨huStar_mem.1, huStar_mem.2.trans (by positivity)⟩
    have hdiff := (abs_le.mp (hφ_bound t uStar))
    have htC : (t : ℝ) * C_grad ≤ (T : ℝ) * C_grad :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (Real.exp_pos _).le
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hu_abs]

private lemma sq_le_mul_of_R2_aux_local {E : Type*} [MeasurableSpace E] {nu : Measure E}
    {a b : E → ℝ} (_ha : Integrable (fun x ↦ a x * b x) nu)
    (_hb : Integrable (fun x ↦ ‖b x‖) nu)
    (ha2 : Integrable (fun x ↦ a x ^ 2) nu) (hb2 : Integrable (fun x ↦ b x ^ 2) nu) :
    (∫ x, a x * b x ∂nu) ^ 2 ≤ (∫ x, a x ^ 2 ∂nu) * ∫ x, b x ^ 2 ∂nu := by
  have hint_ab : Integrable (fun x ↦ a x * b x) nu := _ha
  set A := ∫ x, a x ^ 2 ∂nu
  set B := ∫ x, b x ^ 2 ∂nu
  set C := ∫ x, a x * b x ∂nu
  have hnn : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * C * t + B := fun t ↦ by
    have hquad : ∀ x, 0 ≤ t ^ 2 * a x ^ 2 + 2 * t * (a x * b x) + b x ^ 2 := fun x ↦ by
      nlinarith [sq_nonneg (t * a x + b x)]
    have h0 : 0 ≤ ∫ x, t ^ 2 * a x ^ 2 + 2 * t * (a x * b x) + b x ^ 2 ∂nu :=
      integral_nonneg fun x ↦ hquad x
    rw [integral_add (f := fun x ↦ t ^ 2 * a x ^ 2 + 2 * t * (a x * b x)) (g := fun x ↦ b x ^ 2)
        ((ha2.const_mul (t ^ 2)).add (hint_ab.const_mul (2 * t))) hb2,
      integral_add (f := fun x ↦ t ^ 2 * a x ^ 2) (g := fun x ↦ 2 * t * (a x * b x))
        (ha2.const_mul (t ^ 2)) (hint_ab.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    linarith
  rcases eq_or_lt_of_le (integral_nonneg fun x ↦ sq_nonneg (a x) : 0 ≤ A) with hA0 | hApos
  · have hA0' : A = 0 := hA0.symm
    have hC0 : C = 0 := by
      by_contra hC
      have hneg := hnn (-(B + 1) / (2 * C))
      rw [hA0', zero_mul, zero_add] at hneg
      have hid : 2 * C * (-(B + 1) / (2 * C)) = -(B + 1) := by field_simp [hC]
      rw [hid] at hneg; linarith
    rw [hC0, zero_pow two_ne_zero]
    exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  · have hmulA : 0 ≤ (A * (-C / A) ^ 2 + 2 * C * (-C / A) + B) * A :=
      mul_nonneg (hnn (-C / A)) hApos.le
    have hAne : A ≠ 0 := hApos.ne'
    have hid : (A * (-C / A) ^ 2 + 2 * C * (-C / A) + B) * A = A * B - C ^ 2 := by
      calc (A * (-C / A) ^ 2 + 2 * C * (-C / A) + B) * A
          = (-C / A * A) ^ 2 + 2 * C * (-C / A * A) + A * B := by ring
        _ = (-C) ^ 2 + 2 * C * (-C) + A * B := by rw [div_mul_cancel₀ (-C) hAne]
        _ = A * B - C ^ 2 := by ring
    rw [hid] at hmulA
    linarith

/-- Uniform positive lower bound on `R2Alignment` over a Euclidean ball for `c - x₀²`. -/
lemma r2Alignment_quad1d_ge_on_ball {r c θ R₀ : ℝ} (hr1 : 1 ≤ r) (hθ : 0 < θ)
    (hR₀ : 0 ≤ R₀) :
    let S := lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ c - (x 0) ^ 2
    ∃ c₀ > 0, c₀ ≤ 1 ∧ ∀ μ : EuclideanSpace ℝ (Fin 1), ‖μ‖ ≤ R₀ →
      c₀ ≤ R2Alignment 1 S f (gaussianPDFReal 0 1) expTransform θ (fun _ ↦ 1) μ := by
  intro S f
  set gLow : ℝ := Real.exp (θ * (c - 1))
  set gMax : ℝ := Real.exp (θ * c)
  have hgLow_pos : 0 < gLow := Real.exp_pos _
  have hgMax_pos : 0 < gMax := Real.exp_pos _
  set numLow : ℝ := (3 / 4 : ℝ) * (gaussianPDFReal 0 1 (R₀ + 1) * gLow * (1 / 16 : ℝ))
  have hnumLow_pos : 0 < numLow :=
    mul_pos (by norm_num)
      (mul_pos (mul_pos (gaussianPDFReal_pos 0 1 (R₀ + 1) one_ne_zero) hgLow_pos) (by norm_num))
  set c₀ : ℝ := min (numLow ^ 2 / gMax ^ 2) 1
  refine ⟨c₀, lt_min (div_pos (sq_pos_of_pos hnumLow_pos) (sq_pos_of_pos hgMax_pos)) zero_lt_one,
    min_le_right _ _, fun μ hμ ↦ ?_⟩
  have hmono : Monotone (expTransform θ) :=
    ((isMonotoneTransform_iff.mp isMonotoneTransform_expTransform) θ hθ).monotone
  have hf_cont : Continuous f := by
    dsimp [f]
    have h0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    fun_prop
  have hS : IsCompact S := isCompact_lInfCube 0 r
  have hmax : IsUniqueGlobalMaxOn S f 0 := by
    refine isUniqueGlobalMaxOn_iff.mpr ⟨mem_lInfCube_self 0 (by linarith), fun x _ hne ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h ↦ hne (by ext i; fin_cases i; exact h)
    dsimp [f]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    linarith [sq_pos_of_ne_zero hx0]
  have hb := g_bounds_of_globalMax hmax.isGlobalMaxOn isMonotoneTransform_expTransform
    isNonnegTransform_expTransform hθ
  have hg_f0 : expTransform θ (f 0) = gMax := by
    simp [expTransform_apply, f, gMax]
  rw [hg_f0] at hb
  have hp_std : gaussianPDFReal 0 1 =
      fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) :=
    funext fun z ↦ by simp [gaussianPDFReal_def]
  have hp_anti := (isStrictPosDecreasingKernel_iff.mp isStrictPosDecreasingKernel_gaussian).2
  have hp_symm := (isSymmUnimodalKernel_iff.mp isSymmUnimodalKernel_gaussian).1
  set ν := prodKernelMeasure 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1)
  have := isProbabilityMeasure_prodKernelMeasure isFisherRegularKernel_gaussian μ
    (fun _ ↦ zero_lt_one)
  have h2 := integrable_norm_sq_scoreVec_prodKernelMeasure isFisherRegularKernel_gaussian μ
    (fun _ : Fin 1 ↦ zero_lt_one)
  have htr := measurable_truncObj hS hf_cont.continuousOn hmono
  have hsc := measurable_scoreVec isFisherRegularKernel_gaussian μ (fun _ : Fin 1 ↦ 1)
  have hU_int : Integrable (fun x ↦ truncObj S f expTransform θ x *
      ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2) ν := by
    refine (h2.const_mul gMax).mono' (htr.mul (hsc.norm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hx0 := truncObj_nonneg (fun y hy ↦ (hb.2 y hy).1) x
    have hxM := truncObj_le hb.1 (fun y hy ↦ (hb.2 y hy).2) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx0 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hxM (sq_nonneg _)
  have hU2_int : Integrable (fun x ↦ (truncObj S f expTransform θ x) ^ 2 *
      ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2) ν := by
    refine (h2.const_mul (gMax ^ 2)).mono'
      ((htr.pow_const 2).mul (hsc.norm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hx0 := truncObj_nonneg (fun y hy ↦ (hb.2 y hy).1) x
    have hxM := truncObj_le hb.1 (fun y hy ↦ (hb.2 y hy).2) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hxM) (sq_nonneg _)
  have hV_eq : ∫ x, ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν = 1 := by
    rw [integral_norm_sq_scoreVec_eq isFisherRegularKernel_gaussian μ (fun _ ↦ zero_lt_one)]
    simp
  have hU2_le : ∫ x, (truncObj S f expTransform θ x) ^ 2 *
      ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν ≤ gMax ^ 2 := by
    calc ∫ x, (truncObj S f expTransform θ x) ^ 2 *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν
        ≤ ∫ x, gMax ^ 2 * ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν :=
          integral_mono hU2_int (h2.const_mul _) fun x ↦ by
            have hx0 := truncObj_nonneg (fun y hy ↦ (hb.2 y hy).1) x
            have hxM := truncObj_le hb.1 (fun y hy ↦ (hb.2 y hy).2) x
            exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hxM) (sq_nonneg _)
      _ = gMax ^ 2 * ∫ x, ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν :=
          integral_const_mul _ _
      _ = gMax ^ 2 := by rw [hV_eq, mul_one]
  have hμ0_bd : |μ 0| ≤ R₀ := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le μ 0).trans hμ
  have hU_ge : numLow ≤ ∫ x, truncObj S f expTransform θ x *
      ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν := by
    have hcont_p := (isFisherRegularKernel_iff.mp isFisherRegularKernel_gaussian).1.continuous
    rw [integral_prodKernelMeasure_eq hcont_p (gaussianPDFReal_nonneg 0 1) μ
      (fun _ : Fin 1 ↦ zero_lt_one)]
    have hrew_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        prodKernel 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x *
          (truncObj S f expTransform θ x *
            ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2)) volume := by
      dsimp only [ν] at hU_int
      rw [prodKernelMeasure_def] at hU_int
      exact ((integrable_withDensity_iff_integrable_smul₀'
        (continuous_prodKernel hcont_p μ (fun _ ↦ 1)).measurable.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hU_int).congr
        (ae_of_all _ fun x ↦ by
          dsimp only [smul_eq_mul]
          rw [ENNReal.toReal_ofReal (prodKernel_nonneg (gaussianPDFReal_nonneg 0 1) μ
            (fun _ ↦ zero_lt_one) x)])
    have hcube1 : lInfCube (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ S := fun x hx ↦
      mem_lInfCube_iff.mpr fun i ↦ (mem_lInfCube_iff.mp hx i).trans hr1
    have hset_ge : ∫ x in lInfCube (0 : EuclideanSpace ℝ (Fin 1)) 1,
          prodKernel 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x *
            (truncObj S f expTransform θ x *
              ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2) ≤
        ∫ x, prodKernel 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x •
            (truncObj S f expTransform θ x *
              ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2) :=
      setIntegral_le_integral hrew_int (ae_of_all _ fun x ↦ mul_nonneg
        (prodKernel_nonneg (gaussianPDFReal_nonneg 0 1) μ (fun _ ↦ zero_lt_one) x)
        (mul_nonneg (truncObj_nonneg (fun y hy ↦ (hb.2 y hy).1) x) (sq_nonneg _)))
    have hcube_eq : (∫ x in lInfCube (0 : EuclideanSpace ℝ (Fin 1)) 1,
          prodKernel 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x *
            (truncObj S f expTransform θ x *
              ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2)) =
        ∫ t in (-1 : ℝ)..1, gaussianPDFReal 0 1 (t - μ 0) *
          (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) := by
      have hsub_eq : Set.EqOn
          (fun x : EuclideanSpace ℝ (Fin 1) ↦
            prodKernel 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x *
              (truncObj S f expTransform θ x *
                ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2))
          (fun x : EuclideanSpace ℝ (Fin 1) ↦
            gaussianPDFReal 0 1 (x 0 - μ 0) *
              (Real.exp (θ * (c - (x 0) ^ 2)) * (x 0 - μ 0) ^ 2))
          (lInfCube 0 1) := fun x hx ↦ by
        have hxS : x ∈ S := hcube1 hx
        have hsc0 : kernelScore (gaussianPDFReal 0 1) (x 0 - μ 0) = -(x 0 - μ 0) := by
          rw [kernelScore_def]
          have hpow : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 2) (-(x 0 - μ 0)) (x 0 - μ 0) :=
            (((hasDerivAt_pow 2 (x 0 - μ 0)).fun_neg).div_const 2).congr_deriv (by ring)
          have hd : HasDerivAt (gaussianPDFReal 0 1)
              (-(x 0 - μ 0) * gaussianPDFReal 0 1 (x 0 - μ 0)) (x 0 - μ 0) := by
            rw [hp_std]
            exact (hpow.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
          rw [hd.deriv]
          have hne := (gaussianPDFReal_pos 0 1 (x 0 - μ 0) one_ne_zero).ne'
          exact mul_div_cancel_right₀ _ hne
        dsimp only
        rw [truncObj_of_mem hxS, prodKernel_def, Fin.prod_univ_one, norm_sq_scoreVec,
          Fin.sum_univ_one, expTransform_apply]
        simp only [inv_one, one_mul, div_one, one_pow, hsc0, neg_sq]
        rfl
      rw [setIntegral_congr_fun (measurableSet_lInfCube 0 1) hsub_eq]
      exact setIntegral_lInfCube_finOne zero_le_one
        (fun t : ℝ ↦ gaussianPDFReal 0 1 (t - μ 0) *
          (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2))
    have hcont_phi : Continuous fun t : ℝ ↦ gaussianPDFReal 0 1 (t - μ 0) *
        (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) := by
      have hp_c : Continuous (gaussianPDFReal 0 1) := by rw [hp_std]; fun_prop
      exact (hp_c.comp (continuous_id.sub continuous_const)).mul
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub (continuous_pow 2)))).mul
          ((continuous_id.sub continuous_const).pow 2))
    have hpt_low : ∀ {t : ℝ}, |t| ≤ 1 → 1 / 4 ≤ |t - μ 0| →
        gaussianPDFReal 0 1 (R₀ + 1) * gLow * (1 / 16 : ℝ) ≤
          gaussianPDFReal 0 1 (t - μ 0) * (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) := by
      intro t ht hsep
      have harg : |t - μ 0| ≤ R₀ + 1 :=
        (abs_sub t (μ 0)).trans (by linarith [abs_le.mp hμ0_bd])
      have hp_ge : gaussianPDFReal 0 1 (R₀ + 1) ≤ gaussianPDFReal 0 1 (t - μ 0) := by
        have hp_abs : gaussianPDFReal 0 1 (t - μ 0) = gaussianPDFReal 0 1 |t - μ 0| := by
          rcases le_or_gt 0 (t - μ 0) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, hp_symm]
        rw [hp_abs]
        exact hp_anti.antitoneOn (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (by linarith)) harg
      have hg_ge : gLow ≤ Real.exp (θ * (c - t ^ 2)) := by
        dsimp only [gLow]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by nlinarith [(abs_le.mp ht).1, (abs_le.mp ht).2]) hθ.le)
      have hsq_ge : (1 / 16 : ℝ) ≤ (t - μ 0) ^ 2 := by
        rw [← sq_abs (t - μ 0)]
        nlinarith
      have hmul1 : gLow * (1 / 16 : ℝ) ≤ Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2 :=
        mul_le_mul hg_ge hsq_ge (by norm_num) (Real.exp_pos _).le
      calc gaussianPDFReal 0 1 (R₀ + 1) * gLow * (1 / 16 : ℝ)
          = gaussianPDFReal 0 1 (R₀ + 1) * (gLow * (1 / 16 : ℝ)) := by ring
        _ ≤ gaussianPDFReal 0 1 (t - μ 0) * (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) :=
          mul_le_mul hp_ge hmul1 (by positivity) (gaussianPDFReal_nonneg 0 1 _)
    have hsub_ge : numLow ≤ ∫ t in (-1 : ℝ)..1, gaussianPDFReal 0 1 (t - μ 0) *
        (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) := by
      have hi_split1 : ∫ t in (-1 : ℝ)..1, gaussianPDFReal 0 1 (t - μ 0) *
            (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) =
          (∫ t in (-1 : ℝ)..(-1 / 4), gaussianPDFReal 0 1 (t - μ 0) *
            (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2)) +
          (∫ t in (-1 / 4 : ℝ)..(1 / 4), gaussianPDFReal 0 1 (t - μ 0) *
            (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2)) +
          (∫ t in (1 / 4 : ℝ)..1, gaussianPDFReal 0 1 (t - μ 0) *
            (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
            ((hcont_phi.intervalIntegrable (-1) (-1 / 4)).trans
              (hcont_phi.intervalIntegrable (-1 / 4) (1 / 4)))
            (hcont_phi.intervalIntegrable (1 / 4) 1),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hcont_phi.intervalIntegrable (-1) (-1 / 4))
            (hcont_phi.intervalIntegrable (-1 / 4) (1 / 4))]
      have hnn_int : ∀ a b : ℝ, a ≤ b →
          0 ≤ ∫ t in a..b, gaussianPDFReal 0 1 (t - μ 0) *
            (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) := fun a b hab ↦
        intervalIntegral.integral_nonneg hab fun t _ ↦
          mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      rcases le_or_gt 0 (μ 0) with hμ_nn | hμ_neg
      · have hL : numLow ≤ ∫ t in (-1 : ℝ)..(-1 / 4), gaussianPDFReal 0 1 (t - μ 0) *
            (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) := by
          calc numLow
              = ∫ _t in (-1 : ℝ)..(-1 / 4),
                  gaussianPDFReal 0 1 (R₀ + 1) * gLow * (1 / 16 : ℝ) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [numLow]; ring
            _ ≤ ∫ t in (-1 : ℝ)..(-1 / 4), gaussianPDFReal 0 1 (t - μ 0) *
                  (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) :=
                intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
                  (hcont_phi.intervalIntegrable (-1) (-1 / 4)) fun t ht ↦ hpt_low
                  (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩)
                  (le_abs.mpr (Or.inr (by linarith [ht.2, hμ_nn])))
        linarith [hnn_int (-1 / 4) (1 / 4) (by norm_num), hnn_int (1 / 4) 1 (by norm_num)]
      · have hR : numLow ≤ ∫ t in (1 / 4 : ℝ)..1, gaussianPDFReal 0 1 (t - μ 0) *
            (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) := by
          calc numLow
              = ∫ _t in (1 / 4 : ℝ)..1,
                  gaussianPDFReal 0 1 (R₀ + 1) * gLow * (1 / 16 : ℝ) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [numLow]; ring
            _ ≤ ∫ t in (1 / 4 : ℝ)..1, gaussianPDFReal 0 1 (t - μ 0) *
                  (Real.exp (θ * (c - t ^ 2)) * (t - μ 0) ^ 2) :=
                intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
                  (hcont_phi.intervalIntegrable (1 / 4) 1) fun t ht ↦ hpt_low
                  (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
                  (le_abs.mpr (Or.inl (by linarith [ht.1, hμ_neg])))
        linarith [hnn_int (-1) (-1 / 4) (by norm_num), hnn_int (-1 / 4) (1 / 4) (by norm_num)]
    exact hsub_ge.trans (hcube_eq.symm.trans_le hset_ge)
  rw [R2Alignment_def, hV_eq, mul_one]
  have hden_pos : 0 < ∫ x, (truncObj S f expTransform θ x) ^ 2 *
      ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν := by
    have hnum_sq : 0 < (∫ x, truncObj S f expTransform θ x *
        ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν) ^ 2 :=
      sq_pos_of_pos (lt_of_lt_of_le hnumLow_pos hU_ge)
    have h_norm : Integrable
        (fun x ↦ ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖) ν :=
      ((integrable_const (1 / 2 : ℝ)).add (h2.div_const 2)).mono' hsc.norm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Pi.add_apply]
          nlinarith [sq_nonneg (1 - ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖)])
    have h_ab : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (truncObj S f expTransform θ x *
            ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖) *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖) ν :=
      hU_int.congr (ae_of_all _ fun x ↦ by dsimp only; ring)
    have h_a2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (truncObj S f expTransform θ x *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖) ^ 2) ν :=
      hU2_int.congr (ae_of_all _ fun x ↦ by dsimp only; ring)
    have hcs := sq_le_mul_of_R2_aux_local h_ab h_norm.norm h_a2 h2
    by_contra! hle
    have h0 : ∫ x, (truncObj S f expTransform θ x) ^ 2 *
        ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν = 0 :=
      le_antisymm hle (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have heq_lhs : ∫ x, (truncObj S f expTransform θ x *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖) *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ∂ν =
        ∫ x, truncObj S f expTransform θ x *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    have heq_rhs : ∫ x, (truncObj S f expTransform θ x *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖) ^ 2 ∂ν =
        ∫ x, (truncObj S f expTransform θ x) ^ 2 *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    rw [heq_lhs, heq_rhs, hV_eq, h0, zero_mul] at hcs
    linarith
  have hdiv : numLow ^ 2 / gMax ^ 2 ≤
      (∫ x, truncObj S f expTransform θ x *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν) ^ 2 /
        ∫ x, (truncObj S f expTransform θ x) ^ 2 *
          ‖scoreVec 1 (gaussianPDFReal 0 1) μ (fun _ ↦ 1) x‖ ^ 2 ∂ν :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hnumLow_pos.le hU_ge 2) hden_pos hU2_le
  exact (min_le_left _ _).trans hdiv

/-- Simplification of `scaleSumSq 1 (fun _ ↦ 1)` to `1`. -/
lemma scaleSumSq_finOne_one :
    scaleSumSq 1 (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
  rw [scaleSumSq_const]; norm_num

/-- Compactness, continuity, unique global max at `0`, and positivity for `c - x₀²`. -/
lemma quad1d_standing_hyps {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    let S := lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ c - (x 0) ^ 2
    IsCompact S ∧ ContinuousOn f S ∧ IsUniqueGlobalMaxOn S f 0 ∧ 0 < f 0 := by
  intro S f
  have hf_cont : Continuous f := by
    dsimp [f]
    have h0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    fun_prop
  have hmax : IsUniqueGlobalMaxOn S f 0 := by
    refine isUniqueGlobalMaxOn_iff.mpr ⟨mem_lInfCube_self 0 hr.le, fun x _ hne ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h ↦ hne (by ext i; fin_cases i; exact h)
    dsimp [f]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    linarith [sq_pos_of_ne_zero hx0]
  exact ⟨isCompact_lInfCube 0 r, hf_cont.continuousOn, hmax, by simpa [f] using hc⟩

private lemma mc_centered_var_rpow_le {B : ℕ} (hB : 2 ≤ B) {r c θ : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hθ : 0 < θ) (μ : EuclideanSpace ℝ (Fin 1)) :
    let S := lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ c - (x 0) ^ 2
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let g : ℝ → ℝ → ℝ := expTransform
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let K_est : ℝ :=
      (2 + 2 * looSimplifiedConst 1 p 1 σ) * ((g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ)
    Integrable (fun X ↦ ‖mcScoreEstimator 1 B S f p g θ σ μ X -
        smoothedGrad 1 S f p g θ σ μ‖ ^ 2) (batchMeasure 1 B p μ σ) ∧
      ∫ X, ‖mcScoreEstimator 1 B S f p g θ σ μ X - smoothedGrad 1 S f p g θ σ μ‖ ^ 2
          ∂(batchMeasure 1 B p μ σ) ≤ K_est * (B : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro S f p g σ K_est
  obtain ⟨hS, hf, hmax, _⟩ := quad1d_standing_hyps hr hc
  have hB1 : 1 ≤ B := by omega
  have hb := g_bounds_of_globalMax hmax.isGlobalMaxOn isMonotoneTransform_expTransform
    isNonnegTransform_expTransform hθ
  have hg_mono := ((isMonotoneTransform_iff.mp isMonotoneTransform_expTransform) θ hθ).monotone
  have hsq := lem_mc_second_moment_aniso (B := B) hB1 hS hf hmax.isGlobalMaxOn
    isFisherRegularKernel_gaussian isMonotoneTransform_expTransform isNonnegTransform_expTransform
    hθ (fun _ ↦ zero_lt_one) μ
  have hest_m : Measurable (mcScoreEstimator 1 B S f p g θ σ μ) :=
    (measurable_mcScoreEstimator hS hf isFisherRegularKernel_gaussian hg_mono).comp
      (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure (batchMeasure 1 B p μ σ) := by
    rw [← batchKernel_apply_eq isFisherRegularKernel_gaussian μ (fun _ ↦ zero_lt_one)]
    have := isMarkovKernel_batchKernel (d := 1) (B := B) (σ := σ) isFisherRegularKernel_gaussian
      (fun _ ↦ zero_lt_one)
    infer_instance
  have hint_sub : Integrable (fun X ↦ ‖mcScoreEstimator 1 B S f p g θ σ μ X -
      smoothedGrad 1 S f p g θ σ μ‖ ^ 2) (batchMeasure 1 B p μ σ) := by
    refine ((hsq.1.const_mul 2).add (integrable_const
        (2 * ‖smoothedGrad 1 S f p g θ σ μ‖ ^ 2))).mono'
      ((hest_m.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    set a := mcScoreEstimator 1 B S f p g θ σ μ X
    set b := smoothedGrad 1 S f p g θ σ μ
    have htr := norm_sub_le a b
    have hsq1 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b]) htr
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  refine ⟨hint_sub, ?_⟩
  have hmc_sub := integral_norm_sq_mcScoreEstimator_sub_le hB1 hS hf isFisherRegularKernel_gaussian
    hg_mono hb.1 hb.2 (fun _ ↦ zero_lt_one) μ
  have hB_ge1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB_inv : (B : ℝ)⁻¹ ≤ (B : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hB_ge1 (by norm_num)
  have hLoo_nn : 0 ≤ looSimplifiedConst 1 p 1 σ :=
    (looSimplifiedConst_pos le_rfl (fun z ↦ gaussianPDFReal_nonneg 0 1 z) zero_lt_one
      (fun _ ↦ zero_lt_one)).le
  have hbase_nn : 0 ≤ (g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ := by
    rw [scaleSumSq_finOne_one]; positivity
  have hfac : (1 : ℝ) ≤ 2 + 2 * looSimplifiedConst 1 p 1 σ := by linarith
  calc ∫ X, ‖mcScoreEstimator 1 B S f p g θ σ μ X - smoothedGrad 1 S f p g θ σ μ‖ ^ 2
        ∂(batchMeasure 1 B p μ σ)
      ≤ (B : ℝ)⁻¹ * ((g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ) := hmc_sub
    _ ≤ (B : ℝ) ^ (-(1 / 4 : ℝ)) * ((g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ) :=
        mul_le_mul_of_nonneg_right hB_inv hbase_nn
    _ = 1 * (((g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ) * (B : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ (2 + 2 * looSimplifiedConst 1 p 1 σ) *
          (((g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ) * (B : ℝ) ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right hfac
          (mul_nonneg hbase_nn (Real.rpow_nonneg (Nat.cast_nonneg B) _))
    _ = K_est * (B : ℝ) ^ (-(1 / 4 : ℝ)) := by dsimp only [K_est]; ring

/-- Centered LOO gradient variance bound `O(B^(-1/4))` for the 1D Gaussian quadratic instance. -/
lemma loo_centered_var_rpow_le {B : ℕ} (hB : 2 ≤ B) {r c θ : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hθ : 0 < θ) (μ : EuclideanSpace ℝ (Fin 1)) :
    let S := lInfCube (0 : EuclideanSpace ℝ (Fin 1)) r
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ c - (x 0) ^ 2
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let g : ℝ → ℝ → ℝ := expTransform
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let lam : ℝ := ((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
    let K_est : ℝ :=
      (2 + 2 * looSimplifiedConst 1 p 1 σ) * ((g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ)
    Integrable (fun X ↦ ‖looScoreEstimator 1 B S f p g θ σ μ lam X -
        smoothedGrad 1 S f p g θ σ μ‖ ^ 2) (batchMeasure 1 B p μ σ) ∧
      ∫ X, ‖looScoreEstimator 1 B S f p g θ σ μ lam X - smoothedGrad 1 S f p g θ σ μ‖ ^ 2
          ∂(batchMeasure 1 B p μ σ) ≤ K_est * (B : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro S f p g σ lam K_est
  obtain ⟨hS, hf, hmax, _⟩ := quad1d_standing_hyps hr hc
  have hs0 : (0 : ℝ) < (B - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hs0 _
  have hb := g_bounds_of_globalMax hmax.isGlobalMaxOn isMonotoneTransform_expTransform
    isNonnegTransform_expTransform hθ
  have hg_mono := ((isMonotoneTransform_iff.mp isMonotoneTransform_expTransform) θ hθ).monotone
  have hsq := lem_loo_second_moment le_rfl hB hS hf hmax.isGlobalMaxOn
    isFisherRegularKernel_gaussian integrable_gaussian_score_pow_four
    isMonotoneTransform_expTransform isNonnegTransform_expTransform hθ (fun _ ↦ zero_lt_one) μ hlam
  have hest_m : Measurable (looScoreEstimator 1 B S f p g θ σ μ lam) :=
    (measurable_looScoreEstimator hS hf isFisherRegularKernel_gaussian hg_mono).comp
      (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure (batchMeasure 1 B p μ σ) := by
    rw [← batchKernel_apply_eq isFisherRegularKernel_gaussian μ (fun _ ↦ zero_lt_one)]
    have := isMarkovKernel_batchKernel (d := 1) (B := B) (σ := σ) isFisherRegularKernel_gaussian
      (fun _ ↦ zero_lt_one)
    infer_instance
  have hint_sub : Integrable (fun X ↦ ‖looScoreEstimator 1 B S f p g θ σ μ lam X -
      smoothedGrad 1 S f p g θ σ μ‖ ^ 2) (batchMeasure 1 B p μ σ) := by
    refine ((hsq.1.const_mul 2).add (integrable_const
        (2 * ‖smoothedGrad 1 S f p g θ σ μ‖ ^ 2))).mono'
      ((hest_m.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    set a := looScoreEstimator 1 B S f p g θ σ μ lam X
    set b := smoothedGrad 1 S f p g θ σ μ
    have htr := norm_sub_le a b
    have hsq1 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b]) htr
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  refine ⟨hint_sub, ?_⟩
  have hloo_sub := integral_norm_sq_looScoreEstimator_sub_le le_rfl hB hS hf hmax.isGlobalMaxOn
    isFisherRegularKernel_gaussian integrable_gaussian_score_pow_four
    isMonotoneTransform_expTransform isNonnegTransform_expTransform hθ (fun _ ↦ zero_lt_one) μ
    hlam
  have hsimp := looErrorBound_le_simplified le_rfl hB (fun z ↦ gaussianPDFReal_nonneg 0 1 z)
    zero_lt_one (fun _ : Fin 1 ↦ zero_lt_one)
  have hB_ge1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hB_inv : (B : ℝ)⁻¹ ≤ (B : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hB_ge1 (by norm_num)
  have hbase_nn : 0 ≤ (g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ := by
    rw [scaleSumSq_finOne_one]; positivity
  calc ∫ X, ‖looScoreEstimator 1 B S f p g θ σ μ lam X - smoothedGrad 1 S f p g θ σ μ‖ ^ 2
        ∂(batchMeasure 1 B p μ σ)
      ≤ (2 * (B : ℝ)⁻¹ + 2 * looErrorBound 1 B p 1 σ lam) *
          (g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ := hloo_sub
    _ ≤ (2 * (B : ℝ) ^ (-(1 / 4 : ℝ)) +
            2 * (looSimplifiedConst 1 p 1 σ * (B : ℝ) ^ (-(1 / 4 : ℝ)))) *
          (g θ (f 0)) ^ 2 * 1 * scaleSumSq 1 σ := by
        have h1 : 2 * (B : ℝ)⁻¹ + 2 * looErrorBound 1 B p 1 σ lam ≤
            2 * (B : ℝ) ^ (-(1 / 4 : ℝ)) +
              2 * (looSimplifiedConst 1 p 1 σ * (B : ℝ) ^ (-(1 / 4 : ℝ))) := by
          linarith
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 (by simpa only [mul_assoc] using
          hbase_nn)
    _ = K_est * (B : ℝ) ^ (-(1 / 4 : ℝ)) := by
        dsimp only [K_est]; ring

end FinalIterateHelpers

/-! ### Section 2: Final-Iterate Counterexamples for Sections 4.2–4.3 Corollaries -/

section FinalIterateCounterexample

private lemma final_iterate_counterexample_witness {θ : ℝ} (hθ : 0 < θ) :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := lInfCube 0 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 - (x 0) ^ 2
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let g : ℝ → ℝ → ℝ := expTransform
    let σVec : Fin 1 → ℝ := fun _ ↦ 1
    let γ : ℝ := 1 / 4
    ∃ (B T : ℕ) (ε C : ℝ),
      2 ≤ B ∧ 1 ≤ T ∧ 0 < ε ∧ 0 < C ∧
      (2 * looSimplifiedConst 1 p 1 σVec / C) ^ (4 : ℕ) ≤ (B : ℝ) ∧
      (polyStepConst γ * 1 * (g θ (f xStar) + 1 * max gaussianK 1 * (g θ (f xStar)) ^ 3) /
          (1 ^ 2 * ε)) ^ (2 / (1 - 2 * γ)) < (T : ℝ) ∧
      (polyStepConst γ * 1 *
          (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 *
            (g θ (f xStar)) ^ 3) / (1 ^ 2 * ε)) ^ (2 / (1 - 2 * γ)) < (T : ℝ) ∧
      (polyStepConst γ * scaleSumSq 1 σVec *
          (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 *
            (g θ (f xStar)) ^ 3 * (1 - C / 2)) / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
          (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin 1))),
        (∀ t : ℕ, Measurable (μSeq t)) ∧ (∀ t : ℕ, Measurable (XSeq t)) ∧
        (∀ t : ℕ, ∀ ω : Ω, μSeq (t + 1) ω = μSeq t ω +
          ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq 1 σVec)⁻¹) •
            mcScoreEstimator 1 B S f p g θ σVec (μSeq t ω) (XSeq t ω)) ∧
        (∀ t : ℕ, P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) =
          (P.map (μSeq t)) ⊗ₘ batchKernel 1 B p σVec) ∧
        ε ≤ ∫ ω, ‖smoothedGrad 1 S f p g θ σVec (μSeq T ω)‖ ^ 2 ∂P) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
          (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin 1))),
        (∀ t : ℕ, Measurable (μSeq t)) ∧ (∀ t : ℕ, Measurable (XSeq t)) ∧
        (∀ t : ℕ, ∀ ω : Ω, μSeq (t + 1) ω = μSeq t ω +
          ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq 1 σVec)⁻¹) •
            looScoreEstimator 1 B S f p g θ σVec (μSeq t ω)
              (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) (XSeq t ω)) ∧
        (∀ t : ℕ, P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) =
          (P.map (μSeq t)) ⊗ₘ batchKernel 1 B p σVec) ∧
        (∀ t < T, C ≤ ∫ ω, R2Alignment 1 S f p g θ σVec (μSeq t ω) ∂P) ∧
        ε ≤ ∫ ω, ‖smoothedGrad 1 S f p g θ σVec (μSeq T ω)‖ ^ 2 ∂P) := by
  intro S xStar f p g σVec γ
  obtain ⟨hS, hf, hmax, _⟩ := quad1d_standing_hyps (r := 1) (c := 2) zero_lt_one (by norm_num)
  have hb := g_bounds_of_globalMax hmax.isGlobalMaxOn isMonotoneTransform_expTransform
    isNonnegTransform_expTransform hθ
  have hg_mono := ((isMonotoneTransform_iff.mp isMonotoneTransform_expTransform) θ hθ).monotone
  set neg1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -1
  have hgrad_pos : 0 < isoSmoothedGrad 1 S f p g θ 1 neg1 0 :=
    isoSmoothedGrad_quad1d_neg_one_pos (c := 2) hθ
  have hnorm_grad_pos : 0 < ‖smoothedGrad 1 S f p g θ σVec neg1‖ := by
    have h0 : smoothedGrad 1 S f p g θ σVec neg1 0 = isoSmoothedGrad 1 S f p g θ 1 neg1 0 := by
      rw [isoSmoothedGrad_def]
    have hpos0 : 0 < ‖smoothedGrad 1 S f p g θ σVec neg1 0‖ := by
      rw [h0, Real.norm_eq_abs, abs_of_pos hgrad_pos]
      exact hgrad_pos
    exact lt_of_lt_of_le hpos0 (PiLp.norm_apply_le _ 0)
  set ε : ℝ := (1 / 4 : ℝ) * ‖smoothedGrad 1 S f p g θ σVec neg1‖ ^ 2
  have hε : 0 < ε := mul_pos (by norm_num) (sq_pos_of_pos hnorm_grad_pos)
  set gStar : ℝ := g θ (f xStar)
  have hgStar_pos : 0 < gStar := by simp [gStar, g, expTransform_apply, Real.exp_pos]
  set T : ℕ := Nat.ceil ((polyStepConst γ * scaleSumSq 1 σVec *
    (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) / ε) ^
      (2 / (1 - 2 * γ))) + 1
  have hT1 : 1 ≤ T := Nat.succ_le_succ (Nat.zero_le _)
  have hT_gt : (polyStepConst γ * scaleSumSq 1 σVec *
      (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) / ε) ^
        (2 / (1 - 2 * γ)) < (T : ℝ) := by
    have h1 := Nat.le_ceil ((polyStepConst γ * scaleSumSq 1 σVec *
      (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) / ε) ^
        (2 / (1 - 2 * γ)))
    push_cast [T]
    linarith
  let η : ℕ → ℝ := fun t ↦ (t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq 1 σVec)⁻¹
  have hη_nn : ∀ t : ℕ, 0 ≤ η t := fun t ↦ by
    dsimp [η]; rw [scaleSumSq_finOne_one, inv_one, mul_one]
    exact Real.rpow_nonneg (by positivity) _
  have hη_le : ∀ t : ℕ, η t ≤ 1 := fun t ↦ by
    dsimp [η]; rw [scaleSumSq_finOne_one, inv_one, mul_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) t])
      (by norm_num [γ])
  obtain ⟨μInit, hμDet_T, hμDet_bd⟩ := detTraj_hits_neg_one hθ η hη_nn hη_le T
  set R₀ : ℝ := 2 + 2 * (T : ℝ) * Real.exp (2 * θ) + 1
  have hR₀_nn : 0 ≤ R₀ := by positivity
  obtain ⟨c₀, hc₀_pos, hc₀_le1, hR2_ball⟩ :=
    r2Alignment_quad1d_ge_on_ball (r := 1) (c := 2) (R₀ := R₀) le_rfl hθ hR₀_nn
  set C : ℝ := c₀ / 2
  have hC_pos : 0 < C := by positivity
  have hC_le_half : C ≤ 1 / 2 := by dsimp [C]; linarith
  have hC_lt1 : C ≤ 1 := by linarith
  have hT_unam : (polyStepConst γ * 1 * (gStar + 1 * max gaussianK 1 * gStar ^ 3) /
      (1 ^ 2 * ε)) ^ (2 / (1 - 2 * γ)) < (T : ℝ) := by
    have hfac1 : (1 : ℝ) ≤ (1 / 2) * (1 + 1 / (2 * γ)) := by dsimp [γ]; norm_num
    have hmax_pos : 0 < max gaussianK 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hpoly_pos : 0 < polyStepConst γ := polyStepConst_pos (by dsimp [γ]; norm_num)
    have hle_base : polyStepConst γ * 1 * (gStar + 1 * max gaussianK 1 * gStar ^ 3) /
          (1 ^ 2 * ε) ≤
        polyStepConst γ * scaleSumSq 1 σVec *
          (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) / ε := by
      rw [scaleSumSq_finOne_one]
      simp only [one_pow, one_mul, mul_one]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hpoly_pos.le) hε.le
      nlinarith [pow_pos hgStar_pos 3]
    have hle_pow := Real.rpow_le_rpow
      (div_nonneg (mul_nonneg (mul_nonneg hpoly_pos.le zero_le_one)
        (add_nonneg hgStar_pos.le (mul_nonneg (mul_nonneg zero_le_one hmax_pos.le)
          (pow_nonneg hgStar_pos.le 3)))) (by positivity))
      hle_base (by dsimp [γ]; norm_num : 0 ≤ 2 / (1 - 2 * γ))
    exact hle_pow.trans_lt hT_gt
  have hT_rep : (polyStepConst γ * 1 *
      (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) /
        (1 ^ 2 * ε)) ^ (2 / (1 - 2 * γ)) < (T : ℝ) := by
    simpa only [σVec, scaleSumSq_finOne_one, mul_one, one_pow, one_mul] using hT_gt
  have hT_loo : (polyStepConst γ * scaleSumSq 1 σVec *
      (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3 * (1 - C / 2)) /
        ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ) := by
    have hmax_pos : 0 < max gaussianK 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hpoly_pos : 0 < polyStepConst γ := polyStepConst_pos (by dsimp [γ]; norm_num)
    have hle_base : polyStepConst γ * scaleSumSq 1 σVec *
          (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3 *
            (1 - C / 2)) / ε ≤
        polyStepConst γ * scaleSumSq 1 σVec *
          (gStar + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3) / ε := by
      rw [scaleSumSq_finOne_one, mul_one]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hpoly_pos.le) hε.le
      have hterm : (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3 * (1 - C / 2) ≤
          (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 * gStar ^ 3 := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (by linarith : 1 - C / 2 ≤ 1) (by dsimp [γ]; positivity)
      linarith [hterm]
    have hle_pow := Real.rpow_le_rpow
      (div_nonneg (mul_nonneg (mul_nonneg hpoly_pos.le (scaleSumSq_nonneg 1 σVec))
        (add_nonneg hgStar_pos.le (mul_nonneg (by dsimp [γ]; positivity)
          (by linarith : 0 ≤ 1 - C / 2)))) hε.le)
      hle_base (by dsimp [γ]; norm_num : 0 ≤ 2 / (1 - 2 * γ))
    exact hle_pow.trans_lt hT_gt
  have hLip := lem_lip_grad_aniso (d := 1) (S := S) (f := f) (xStar := xStar)
    (p := p) (I := 1) (K := gaussianK) (g := g) (θ := θ) (σ := σVec)
    hS hf hmax.isGlobalMaxOn isFisherRegularKernel_gaussian isMonotoneTransform_expTransform
    isNonnegTransform_expTransform hθ (fun _ ↦ zero_lt_one)
  set L : ℝ := gStar * max gaussianK 1 * scaleSumSq 1 σVec
  have hL_pos : 0 < L := by
    dsimp only [L]
    rw [scaleSumSq_finOne_one, mul_one]
    exact mul_pos hgStar_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  set A_T : ℝ := trajMseFactor η L T
  have hA_nn : 0 ≤ A_T := trajMseFactor_nonneg η L T
  set c_loo : ℝ := looSimplifiedConst 1 p 1 σVec
  have hc_loo_pos : 0 < c_loo :=
    looSimplifiedConst_pos le_rfl (fun z ↦ gaussianPDFReal_nonneg 0 1 z) zero_lt_one
      (fun _ ↦ zero_lt_one)
  set K_est : ℝ := (2 + 2 * c_loo) * (gStar ^ 2 * 1 * scaleSumSq 1 σVec)
  have hK_est_pos : 0 < K_est := by
    dsimp only [K_est]
    rw [scaleSumSq_finOne_one, mul_one]
    exact mul_pos (by linarith) (mul_pos (sq_pos_of_pos hgStar_pos) zero_lt_one)
  set δ_tgt : ℝ := min (1 / 2) (ε / L ^ 2)
  have hδ_tgt_pos : 0 < δ_tgt := lt_min (by norm_num) (div_pos hε (sq_pos_of_pos hL_pos))
  set B : ℕ := Nat.ceil (max 2 (max ((2 * c_loo / C) ^ (4 : ℕ))
    ((A_T * K_est / δ_tgt) ^ 4)))
  have hB2 : 2 ≤ B := by exact_mod_cast (le_max_left (2 : ℝ) _).trans (Nat.le_ceil _)
  have hB_loo : (2 * c_loo / C) ^ (4 : ℕ) ≤ (B : ℝ) :=
    (le_max_left _ _).trans ((le_max_right 2 _).trans (Nat.le_ceil _))
  have hB_mse : (A_T * K_est / δ_tgt) ^ 4 ≤ (B : ℝ) :=
    (le_max_right _ _).trans ((le_max_right 2 _).trans (Nat.le_ceil _))
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hV_small : A_T * (K_est * (B : ℝ) ^ (-(1 / 4 : ℝ))) ≤ δ_tgt := by
    have hpow := Real.rpow_le_rpow
      (pow_nonneg (div_nonneg (mul_nonneg hA_nn hK_est_pos.le) hδ_tgt_pos.le) 4)
      hB_mse (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (A_T * K_est / δ_tgt) 4,
      ← Real.rpow_mul (div_nonneg (mul_nonneg hA_nn hK_est_pos.le) hδ_tgt_pos.le),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
      div_le_iff₀ hδ_tgt_pos] at hpow
    have hinv_pos : 0 < (B : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hB_pos _
    rw [Real.rpow_neg hB_pos.le, ← mul_assoc, mul_inv_le_iff₀ hinv_pos]
    exact hpow.trans_eq (mul_comm _ _)
  have h_final_lb : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ_T : Ω → EuclideanSpace ℝ (Fin 1)),
      Measurable μ_T →
      Integrable (fun ω ↦ ‖μ_T ω - neg1‖ ^ 2) P →
      ∫ ω, ‖μ_T ω - neg1‖ ^ 2 ∂P ≤ ε / L ^ 2 →
      ε ≤ ∫ ω, ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ ^ 2 ∂P := by
    intro Ω _ P _ μ_T hμ_T hint_mse hmse_bd
    have hgrad_bd : ∀ μ, ‖smoothedGrad 1 S f p g θ σVec μ‖ ≤
        gStar * Real.sqrt (1 * ∑ _i : Fin 1, ((1 : ℝ)⁻¹) ^ 2) := fun μ ↦ by
      dsimp only [gStar, σVec]
      exact norm_smoothedGrad_le hS hf isFisherRegularKernel_gaussian hg_mono hb.1 hb.2
        (fun _ ↦ zero_lt_one) μ
    have hgrad_sq_int : Integrable (fun ω ↦ ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ ^ 2) P := by
      refine (integrable_const ((gStar * Real.sqrt (1 * ∑ _i : Fin 1, ((1 : ℝ)⁻¹) ^ 2)) ^ 2)).mono'
        ((hLip.continuous_grad.measurable.comp hμ_T).norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq'
        (by linarith [norm_nonneg (smoothedGrad 1 S f p g θ σVec (μ_T ω)),
          mul_nonneg hgStar_pos.le (Real.sqrt_nonneg (1 * ∑ _i : Fin 1, ((1 : ℝ)⁻¹) ^ 2))])
        (hgrad_bd (μ_T ω))
    have hpt : ∀ ω : Ω, 4 * ε ≤
        2 * ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ ^ 2 +
          2 * L ^ 2 * ‖μ_T ω - neg1‖ ^ 2 := fun ω ↦ by
      have htri : ‖smoothedGrad 1 S f p g θ σVec neg1‖ ≤
          ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ + L * ‖μ_T ω - neg1‖ := by
        calc ‖smoothedGrad 1 S f p g θ σVec neg1‖
            = ‖smoothedGrad 1 S f p g θ σVec (μ_T ω) +
                (smoothedGrad 1 S f p g θ σVec neg1 -
                  smoothedGrad 1 S f p g θ σVec (μ_T ω))‖ := by simp
          _ ≤ ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ +
                ‖smoothedGrad 1 S f p g θ σVec neg1 -
                  smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ := norm_add_le _ _
          _ ≤ ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ + L * ‖neg1 - μ_T ω‖ := by
                gcongr; exact hLip.lipschitz neg1 (μ_T ω)
          _ = ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ + L * ‖μ_T ω - neg1‖ := by
                rw [norm_sub_rev]
      have hsq_nn : 0 ≤ ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ + L * ‖μ_T ω - neg1‖ :=
        add_nonneg (norm_nonneg _) (mul_nonneg hL_pos.le (norm_nonneg _))
      have hsq1 : ‖smoothedGrad 1 S f p g θ σVec neg1‖ ^ 2 ≤
          (‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ + L * ‖μ_T ω - neg1‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (smoothedGrad 1 S f p g θ σVec neg1), hsq_nn]) htri
      have hsq2 : (‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ + L * ‖μ_T ω - neg1‖) ^ 2 ≤
          2 * ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ ^ 2 +
            2 * L ^ 2 * ‖μ_T ω - neg1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ - L * ‖μ_T ω - neg1‖)]
      have h4e : 4 * ε = ‖smoothedGrad 1 S f p g θ σVec neg1‖ ^ 2 := by dsimp [ε]; ring
      linarith
    have hint_rhs : Integrable (fun ω ↦
        2 * ‖smoothedGrad 1 S f p g θ σVec (μ_T ω)‖ ^ 2 +
          2 * L ^ 2 * ‖μ_T ω - neg1‖ ^ 2) P :=
      (hgrad_sq_int.const_mul 2).add (hint_mse.const_mul (2 * L ^ 2))
    have hint_le := integral_mono (integrable_const (4 * ε)) hint_rhs hpt
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_add (hgrad_sq_int.const_mul 2) (hint_mse.const_mul (2 * L ^ 2)),
      integral_const_mul, integral_const_mul] at hint_le
    have h2L : 2 * L ^ 2 * ∫ ω, ‖μ_T ω - neg1‖ ^ 2 ∂P ≤ 2 * ε := by
      have hmul := mul_le_mul_of_nonneg_left hmse_bd (by positivity : (0 : ℝ) ≤ 2 * L ^ 2)
      rwa [show 2 * L ^ 2 * (ε / L ^ 2) = 2 * ε by field_simp [hL_pos.ne']] at hmul
    linarith
  refine ⟨B, T, ε, C, hB2, hT1, hε, hC_pos, hB_loo, hT_unam, hT_rep, hT_loo, ?_, ?_⟩
  · let est := mcScoreEstimator 1 B S f p g θ σVec
    have hest_m : Measurable (fun q : EuclideanSpace ℝ (Fin 1) ×
        (Fin B → EuclideanSpace ℝ (Fin 1)) ↦ est q.1 q.2) :=
      measurable_mcScoreEstimator hS hf isFisherRegularKernel_gaussian hg_mono
    let Ω := ℕ → (Fin B → EuclideanSpace ℝ (Fin 1))
    let P := promotTrajMeasure p σVec μInit η est hest_m isFisherRegularKernel_gaussian
      (fun _ ↦ zero_lt_one)
    have hP_prob : IsProbabilityMeasure P :=
      isProbabilityMeasure_promotTrajMeasure isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one)
        μInit η est hest_m
    let μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ trajSeqFromBatches μInit η est ω t
    let XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin 1)) := fun t ω ↦ ω (t + 1)
    have hμ_m : ∀ t, Measurable (μSeq t) := fun t ↦
      measurable_trajSeqFromBatches μInit η est hest_m t
    have hX_m : ∀ t, Measurable (XSeq t) := fun t ↦ measurable_pi_apply (t + 1)
    have hupd : ∀ t ω, μSeq (t + 1) ω = μSeq t ω + η t • est (μSeq t ω) (XSeq t ω) :=
      fun t ω ↦ trajSeqFromBatches_succ μInit η est ω t
    have hcond : ∀ t, P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) =
        (P.map (μSeq t)) ⊗ₘ batchKernel 1 B p σVec :=
      fun t ↦ promotTrajMeasure_cond isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one)
        μInit η est hest_m t
    have hmse := traj_mse_bound isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one) hLip est
      hest_m (fun μ ↦ integral_mcScoreEstimator (by omega) hS hf isFisherRegularKernel_gaussian
        hg_mono hb.1 hb.2 (fun _ ↦ zero_lt_one) μ)
      (fun μ ↦ mc_centered_var_rpow_le hB2 zero_lt_one (by norm_num) hθ μ)
      P μSeq XSeq μInit (fun ω ↦ trajSeqFromBatches_zero μInit η est ω) hμ_m hX_m η hupd hcond T
    have hmse_le : ∫ ω, ‖μSeq T ω - neg1‖ ^ 2 ∂P ≤ ε / L ^ 2 := by
      dsimp only [neg1, S, f, p, g, σVec]
      rw [← hμDet_T]
      exact hmse.2.trans (hV_small.trans (min_le_right _ _))
    refine ⟨Ω, inferInstance, P, hP_prob, μSeq, XSeq, hμ_m, hX_m, hupd, hcond, ?_⟩
    exact h_final_lb Ω P (μSeq T) (hμ_m T)
      (by dsimp only [neg1, S, f, p, g, σVec]; rw [← hμDet_T]; exact hmse.1) hmse_le
  · let lam : ℝ := ((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
    have hs0 : (0 : ℝ) < (B - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hlam : 0 < lam := Real.rpow_pos_of_pos hs0 _
    let est := fun μ X ↦ looScoreEstimator 1 B S f p g θ σVec μ lam X
    have hest_m : Measurable (fun q : EuclideanSpace ℝ (Fin 1) ×
        (Fin B → EuclideanSpace ℝ (Fin 1)) ↦ est q.1 q.2) :=
      measurable_looScoreEstimator hS hf isFisherRegularKernel_gaussian hg_mono
    let Ω := ℕ → (Fin B → EuclideanSpace ℝ (Fin 1))
    let P := promotTrajMeasure p σVec μInit η est hest_m isFisherRegularKernel_gaussian
      (fun _ ↦ zero_lt_one)
    have hP_prob : IsProbabilityMeasure P :=
      isProbabilityMeasure_promotTrajMeasure isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one)
        μInit η est hest_m
    let μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ trajSeqFromBatches μInit η est ω t
    let XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin 1)) := fun t ω ↦ ω (t + 1)
    have hμ_m : ∀ t, Measurable (μSeq t) := fun t ↦
      measurable_trajSeqFromBatches μInit η est hest_m t
    have hX_m : ∀ t, Measurable (XSeq t) := fun t ↦ measurable_pi_apply (t + 1)
    have hupd : ∀ t ω, μSeq (t + 1) ω = μSeq t ω + η t • est (μSeq t ω) (XSeq t ω) :=
      fun t ω ↦ trajSeqFromBatches_succ μInit η est ω t
    have hcond : ∀ t, P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) =
        (P.map (μSeq t)) ⊗ₘ batchKernel 1 B p σVec :=
      fun t ↦ promotTrajMeasure_cond isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one)
        μInit η est hest_m t
    have hmse_all : ∀ t ≤ T,
        Integrable (fun ω ↦ ‖μSeq t ω - detTraj S f p g θ σVec μInit η t‖ ^ 2) P ∧
          ∫ ω, ‖μSeq t ω - detTraj S f p g θ σVec μInit η t‖ ^ 2 ∂P ≤ δ_tgt := fun t ht ↦ by
      have ht_b := traj_mse_bound isFisherRegularKernel_gaussian (fun _ ↦ zero_lt_one) hLip est
        hest_m (fun μ ↦ (lem_loo_unbiased hB2 hS hf isFisherRegularKernel_gaussian
          isMonotoneTransform_expTransform isNonnegTransform_expTransform hθ
          (fun _ ↦ zero_lt_one) μ hlam).2)
        (fun μ ↦ loo_centered_var_rpow_le hB2 zero_lt_one (by norm_num) hθ μ)
        P μSeq XSeq μInit (fun ω ↦ trajSeqFromBatches_zero μInit η est ω)
        hμ_m hX_m η hupd hcond t
      refine ⟨ht_b.1, ht_b.2.trans ?_⟩
      have hmono_A := trajMseFactor_mono η hLip.nonneg ht
      exact (mul_le_mul_of_nonneg_right hmono_A (mul_nonneg hK_est_pos.le
        (Real.rpow_nonneg hB_pos.le _))).trans hV_small
    have hR2_all : ∀ t < T, C ≤ ∫ ω, R2Alignment 1 S f p g θ σVec (μSeq t ω) ∂P := fun t ht ↦ by
      have hDet_bd : ‖detTraj S f p g θ σVec μInit η t‖ ≤ R₀ - 1 := by
        simpa [R₀] using hμDet_bd t ht.le
      exact integral_r2Alignment_ge_of_mse le_rfl hS hf isFisherRegularKernel_gaussian
        hg_mono hb.1 hb.2 integrable_gaussian_score_pow_four (fun _ ↦ zero_lt_one) hc₀_pos.le
        hR2_ball P (μSeq t) (hμ_m t) hDet_bd (hmse_all t ht.le).1
        ((hmse_all t ht.le).2.trans (min_le_left _ _))
    have hmse_T := hmse_all T le_rfl
    have hmse_le : ∫ ω, ‖μSeq T ω - neg1‖ ^ 2 ∂P ≤ ε / L ^ 2 := by
      dsimp only [neg1, S, f, p, g, σVec]
      rw [← hμDet_T]
      exact hmse_T.2.trans (min_le_right _ _)
    refine ⟨Ω, inferInstance, P, hP_prob, μSeq, XSeq, hμ_m, hX_m, hupd, hcond, hR2_all, ?_⟩
    exact h_final_lb Ω P (μSeq T) (hμ_m T)
      (by dsimp only [neg1, S, f, p, g, σVec]; rw [← hμDet_T]; exact hmse_T.1) hmse_le

/-- Counterexample refuting the literal final-iterate (`t = T`) claims in
`\label{cor:pgs-epgs-conv}` (`main.tex:697-702`), `\label{cor:dimwise-rate}` (`main.tex:708-724`),
and `\label{cor:final-LOO-complexity}` (`main.tex:813-819`). On the compact domain `S = [-1, 1]`
with `f(x) = 2 - x²`, standard Gaussian kernel `p = N(0, 1)`, and `g(θ, y) = exp(θ y)`, all
repaired standing hypotheses hold, yet genuine Markov trajectories (`promotTrajMeasure`) initialized
so that deterministic gradient ascent hits `-1` at step `T` satisfy
`ε ≤ E[‖∇G(μ_T)‖²]` for sufficiently large batch size `B`, refuting all three `t = T` bounds
under both the paper's original and repaired horizon thresholds. -/
theorem erratum_final_iterate_corollaries :
    let d : ℕ := 1
    let S : Set (EuclideanSpace ℝ (Fin 1)) := lInfCube 0 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 - (x 0) ^ 2
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let g : ℝ → ℝ → ℝ := expTransform
    let σ : ℝ := 1
    let M : ℝ := 1
    let δ : ℝ := 1 / 2
    let σVec : Fin 1 → ℝ := fun _ ↦ 1
    (IsCompact S ∧ ContinuousOn f S ∧ IsUniqueGlobalMaxOn S f xStar ∧ 0 < f xStar ∧
      IsFisherRegularKernel p 1 gaussianK ∧ IsSymmUnimodalKernel p ∧
      IsStrictPosDecreasingKernel p ∧ IsMonotoneTransform g ∧ IsNonnegTransform g ∧
      IsAmplifyingOn g (Ioi 0) ∧ 0 < σ ∧ 0 < M ∧ 0 < δ ∧ lInfCube xStar δ ⊆ S) ∧
    (¬ ∃ θ₀ > 0, ∀ θ ≥ θ₀, ∀ {B : ℕ}, 1 ≤ B → ∀ {γ ε : ℝ}, 0 < γ → γ < 1 / 2 → 0 < ε →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
        (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin 1))),
        (∀ t : ℕ, Measurable (μSeq t)) → (∀ t : ℕ, Measurable (XSeq t)) →
        (∀ t : ℕ, ∀ ω : Ω, μSeq (t + 1) ω = μSeq t ω +
          (σ ^ 2 / (d : ℝ) * (t + 1 : ℝ) ^ (-(1 / 2 + γ))) •
            mcScoreEstimator d B S f p g θ (fun _ ↦ σ) (μSeq t ω) (XSeq t ω)) →
        (∀ t : ℕ, P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) =
          (P.map (μSeq t)) ⊗ₘ batchKernel d B p (fun _ ↦ σ)) →
        ∀ {T : ℕ}, 1 ≤ T →
        (polyStepConst γ * (d : ℝ) *
          (g θ (f xStar) + 1 * max gaussianK 1 * (g θ (f xStar)) ^ 3) /
            (σ ^ 2 * ε)) ^ (2 / (1 - 2 * γ)) < (T : ℝ) →
        ∫ ω, ‖isoSmoothedGrad d S f p g θ σ (μSeq T ω)‖ ^ 2 ∂P < ε) ∧
    (¬ ∀ {θ : ℝ}, 0 < θ → ∀ {B : ℕ}, 1 ≤ B → ∀ {γ ε : ℝ}, 0 < γ → γ < 1 / 2 → 0 < ε →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
        (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin 1))),
        (∀ t : ℕ, Measurable (μSeq t)) → (∀ t : ℕ, Measurable (XSeq t)) →
        (∀ t : ℕ, ∀ ω : Ω, μSeq (t + 1) ω = μSeq t ω +
          ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σVec)⁻¹) •
            mcScoreEstimator d B S f p g θ σVec (μSeq t ω) (XSeq t ω)) →
        (∀ t : ℕ, P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) =
          (P.map (μSeq t)) ⊗ₘ batchKernel d B p σVec) →
        ∀ {T : ℕ}, 1 ≤ T →
        (polyStepConst γ * scaleSumSq d σVec *
          (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 *
            (g θ (f xStar)) ^ 3) / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ) →
        ∫ ω, ‖smoothedGrad d S f p g θ σVec (μSeq T ω)‖ ^ 2 ∂P < ε) ∧
    (¬ ∀ {θ : ℝ}, 0 < θ → ∀ {B : ℕ}, 2 ≤ B → ∀ {γ ε : ℝ}, 0 < γ → γ < 1 / 2 → 0 < ε →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (μSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
        (XSeq : ℕ → Ω → (Fin B → EuclideanSpace ℝ (Fin 1))),
        (∀ t : ℕ, Measurable (μSeq t)) → (∀ t : ℕ, Measurable (XSeq t)) →
        (∀ t : ℕ, ∀ ω : Ω, μSeq (t + 1) ω = μSeq t ω +
          ((t + 1 : ℝ) ^ (-(1 / 2 + γ)) * (scaleSumSq d σVec)⁻¹) •
            looScoreEstimator d B S f p g θ σVec (μSeq t ω)
              (((B - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) (XSeq t ω)) →
        (∀ t : ℕ, P.map (fun ω ↦ (μSeq t ω, XSeq t ω)) =
          (P.map (μSeq t)) ⊗ₘ batchKernel d B p σVec) →
        ∀ {T : ℕ}, 1 ≤ T → ∀ {C : ℝ}, 0 < C →
        (∀ t < T, C ≤ ∫ ω, R2Alignment d S f p g θ σVec (μSeq t ω) ∂P) →
        (2 * looSimplifiedConst d p 1 σVec / C) ^ (4 : ℕ) ≤ (B : ℝ) →
        (polyStepConst γ * scaleSumSq d σVec *
          (g θ (f xStar) + (1 / 2) * (1 + 1 / (2 * γ)) * 1 * max gaussianK 1 *
            (g θ (f xStar)) ^ 3 * (1 - C / 2)) / ε) ^ (2 / (1 - 2 * γ)) < (T : ℝ) →
        ∫ ω, ‖smoothedGrad d S f p g θ σVec (μSeq T ω)‖ ^ 2 ∂P < ε) := by
  intro d S xStar f p g σ M δ σVec
  obtain ⟨hS, hf, hmax, hf0⟩ := quad1d_standing_hyps (r := 1) (c := 2) zero_lt_one (by norm_num)
  have hamp : IsAmplifyingOn g (Ioi 0) := by
    rw [isAmplifyingOn_iff]
    exact fun a _ b _ hba ↦ (isAmplifyingOn_iff.mp isAmplifyingOn_expTransform) a
      (mem_univ a) b (mem_univ b) hba
  have hcube : lInfCube xStar δ ⊆ S := fun x hx ↦
    mem_lInfCube_iff.mpr fun i ↦ (mem_lInfCube_iff.mp hx i).trans (by norm_num [δ])
  refine ⟨⟨hS, hf, hmax, hf0, isFisherRegularKernel_gaussian, isSymmUnimodalKernel_gaussian,
    isStrictPosDecreasingKernel_gaussian, isMonotoneTransform_expTransform,
    isNonnegTransform_expTransform, hamp, zero_lt_one, zero_lt_one, by norm_num, hcube⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨θ₀, _, hconv⟩
    set θ : ℝ := max θ₀ 1
    have hθ_ge : θ₀ ≤ θ := le_max_left _ _
    have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨B, T, ε, _, hB2, hT1, hε, _, _, hT_unam, _, _,
      ⟨Ω, _, P, _, μSeq, XSeq, hμ_m, hX_m, hupd, hcond, hge⟩, _⟩ :=
      final_iterate_counterexample_witness hθ_pos
    have hupd' : ∀ t ω, μSeq (t + 1) ω = μSeq t ω +
        (σ ^ 2 / (d : ℝ) * (t + 1 : ℝ) ^ (-(1 / 2 + (1 / 4 : ℝ)))) •
          mcScoreEstimator d B S f p g θ (fun _ ↦ σ) (μSeq t ω) (XSeq t ω) := fun t ω ↦ by
      rw [hupd t ω]
      simp only [σ, d, Nat.cast_one, one_pow, div_one, scaleSumSq_finOne_one, inv_one, mul_one,
        one_mul]
      rfl
    have hlt := hconv θ hθ_ge (by omega : 1 ≤ B) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) hε P μSeq XSeq hμ_m hX_m hupd'
      (by simpa only [σVec, σ] using hcond) hT1
      (by simpa only [d, σ, Nat.cast_one] using hT_unam)
    have hlt' : ∫ ω, ‖smoothedGrad 1 S f p g θ σVec (μSeq T ω)‖ ^ 2 ∂P < ε := by
      simpa only [d, σ, σVec, isoSmoothedGrad_def] using hlt
    linarith
  · intro hdim
    obtain ⟨B, T, ε, _, hB2, hT1, hε, _, _, _, hT_rep, _,
      ⟨Ω, _, P, _, μSeq, XSeq, hμ_m, hX_m, hupd, hcond, hge⟩, _⟩ :=
      final_iterate_counterexample_witness zero_lt_one
    have hT_rep' : (polyStepConst (1 / 4) * scaleSumSq d σVec *
        (g 1 (f xStar) + (1 / 2) * (1 + 1 / (2 * (1 / 4))) * 1 * max gaussianK 1 *
          (g 1 (f xStar)) ^ 3) / ε) ^ (2 / (1 - 2 * (1 / 4 : ℝ))) < (T : ℝ) := by
      simpa only [d, σVec, scaleSumSq_finOne_one, mul_one, one_pow, one_mul] using hT_rep
    have hlt := hdim zero_lt_one (by omega : 1 ≤ B) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) hε P μSeq XSeq hμ_m hX_m hupd hcond hT1 hT_rep'
    linarith
  · intro hloo
    obtain ⟨B, T, ε, C, hB2, hT1, hε, hC, hB_loo, _, _, hT_loo, _,
      ⟨Ω, _, P, _, μSeq, XSeq, hμ_m, hX_m, hupd, hcond, hR2_all, hge⟩⟩ :=
      final_iterate_counterexample_witness zero_lt_one
    have hlt := hloo zero_lt_one hB2 (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1 / 2) hε P μSeq XSeq hμ_m hX_m hupd hcond hT1 hC hR2_all
      hB_loo hT_loo
    linarith

end FinalIterateCounterexample

end Papers.arxiv_2605_27316
