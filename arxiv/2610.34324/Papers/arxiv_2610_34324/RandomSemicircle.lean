module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Deterministic Semicircle Moments, Contour Resolvent Bounds, and Layer-Cake Estimates

Deterministic analytic, semicircle-moment, contour-integration, and layer-cake CDF comparison core
for the random graph Max-Cut spectral competitor:

1. **Semicircle Stieltjes transform**: `MaxCut.semicircleStieltjes w = ∫ (w - x)⁻¹ dμ_sc(x)`,
   with conjugation symmetry, Lipschitz continuity on `closedBall (2 + d) (d / 4)`, holomorphicity
   on `{w : ℂ | 2 < w.re}`, and exact higher derivatives at `2 + d`.
2. **Semicircle exterior moments**: `MaxCut.semicircleInvMoment j d = ∫ (2 + d - x)^(-j) dμ_sc(x)`,
   positivity, two-sided edge asymptotics `≍ d^(3/2 - j)` for `j ≥ 2` and `d ∈ (0, 1]`, and the
   ratio bound `a_3 / a_4 ≤ C' * d`.
3. **Matrix resolvent contour and Cauchy estimates**: invertibility, operator norm `2 / d`,
   Lipschitz bound `4 d⁻² ‖w - v‖`, conjugation symmetry, and Cauchy derivative estimates around
   `sphere (2 + d) (d / 4)` for any Hermitian matrix with spectrum in `[-(2 + d / 4), 2 + d / 4]`.
4. **Layer-cake spectral sum and vertical shift estimates**: Kolmogorov-distance bound on
   `n⁻¹ ∑ k, (2 + 3d/4 - λ_k)⁻²` and the vertical resolvent shift bound for `2 + 3d/4 ≤ Re v, Re w`.

## Main declarations

* `MaxCut.semicircleStieltjes`, `MaxCut.semicircleStieltjes_def`,
  `MaxCut.semicircleStieltjes_eq_integral`, `MaxCut.semicircleStieltjes_conj`,
  `MaxCut.norm_semicircleStieltjes_sub_le`, `MaxCut.differentiableOn_semicircleStieltjes`,
  `MaxCut.iteratedDeriv_semicircleStieltjes`.
* `MaxCut.semicircleInvMoment`, `MaxCut.semicircleInvMoment_def`,
  `MaxCut.semicircleInvMoment_pos`, `MaxCut.exists_semicircleInvMoment_asymp`,
  `MaxCut.exists_semicircleInvMoment_three_div_four_le`,
  `MaxCut.exists_semicircleInvMoment_two_three_fourths_le`.
* `MaxCut.l2_opNorm_inv_smul_one_sub_le`, `MaxCut.l2_opNorm_inv_smul_one_sub_sub_le`,
  `MaxCut.inv_star_smul_one_sub_diag`, `MaxCut.inv_star_smul_one_sub_ofReal_apply`,
  `MaxCut.norm_inv_pow_diag_sub_semicircleInvMoment_le`,
  `MaxCut.ofReal_inv_smul_one_sub_pow_apply`.
* `MaxCut.inv_sub_eigenvalues_sq_sum_le_semicircleInvMoment`,
  `MaxCut.exists_inv_sub_eigenvalues_sq_sum_le`, `MaxCut.norm_inv_smul_one_sub_diag_sub_le`.

## Source correspondence

Corresponds to `kneser.tex`, Section `\label{sec:open}`,
deterministic analytic/matrix/semicircle core of Step 3 (lines 500–524).

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

noncomputable section

open Complex MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Semicircle Stieltjes Transform -/

section SemicircleStieltjes

/-- The semicircle Stieltjes transform `q(w) = ∫ (w - x)⁻¹ dμ_sc(x)`, negated relative to
`MeasureTheory.resolventTransform`. -/
def semicircleStieltjes (w : ℂ) : ℂ :=
  -MeasureTheory.resolventTransform (TauCeti.Probability.semicircleReal 0 1) w

/-- Definitional equation for `MaxCut.semicircleStieltjes`. -/
theorem semicircleStieltjes_def (w : ℂ) :
    semicircleStieltjes w =
      -MeasureTheory.resolventTransform (TauCeti.Probability.semicircleReal 0 1) w :=
  rfl

/-- Integral representation `q(w) = ∫ (w - x)⁻¹ dμ_sc(x)`. -/
theorem semicircleStieltjes_eq_integral (w : ℂ) :
    semicircleStieltjes w =
      ∫ x : ℝ, (w - (x : ℂ))⁻¹ ∂(TauCeti.Probability.semicircleReal 0 1) := by
  rw [semicircleStieltjes_def, MeasureTheory.resolventTransform_apply, ← integral_neg]
  congr 1
  ext x
  simp [resolvent, Ring.inverse_eq_inv', neg_inv]

/-- Conjugation symmetry of `MaxCut.semicircleStieltjes`: `q(conj w) = conj (q w)`. -/
@[simp, grind =]
theorem semicircleStieltjes_conj (w : ℂ) :
    semicircleStieltjes (conj w) = conj (semicircleStieltjes w) := by
  rw [semicircleStieltjes_def, semicircleStieltjes_def,
    MeasureTheory.Measure.resolventTransform_conj, map_neg]

private lemma norm_sub_ofReal_ge_of_re_ge {w : ℂ} {r : ℝ} (hr : 2 + r ≤ w.re) {x : ℝ}
    (hx : x ∈ Icc (-2 : ℝ) 2) : r ≤ ‖w - (x : ℂ)‖ := by
  have h1 : r ≤ (w - (x : ℂ)).re := by
    simp only [sub_re, ofReal_re]
    linarith [hx.2]
  exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (w - (x : ℂ))))

private lemma re_ge_of_mem_closedBall_two_add {d : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall (2 + d : ℂ) (d / 4)) : 2 + 3 * d / 4 ≤ w.re := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hre : |w.re - (2 + d)| ≤ d / 4 := by
    have h := Complex.abs_re_le_norm (w - (2 + d : ℂ))
    simpa [sub_re] using h.trans hw
  linarith [(abs_le.mp hre).1]

private lemma notMem_ofReal_support_semicircleReal_of_re_gt_two {w : ℂ} (hw : 2 < w.re) :
    w ∉ algebraMap ℝ ℂ '' (TauCeti.Probability.semicircleReal 0 1).support := by
  rintro ⟨x, hx, rfl⟩
  rw [TauCeti.Probability.support_semicircleReal] at hx
  simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one, mem_Icc] at hx
  simp only [Complex.coe_algebraMap, Complex.ofReal_re] at hw
  linarith [hx.2]

/-- Lipschitz estimate for `MaxCut.semicircleStieltjes` on `closedBall (2 + d) (d / 4)`. -/
theorem norm_semicircleStieltjes_sub_le {d : ℝ} (hd : 0 < d) {w v : ℂ}
    (hw : w ∈ Metric.closedBall (2 + d : ℂ) (d / 4))
    (hv : v ∈ Metric.closedBall (2 + d : ℂ) (d / 4)) :
    ‖semicircleStieltjes w - semicircleStieltjes v‖ ≤ 4 / d ^ 2 * ‖w - v‖ := by
  have hw_re : 2 + 3 * d / 4 ≤ w.re := re_ge_of_mem_closedBall_two_add hw
  have hv_re : 2 + 3 * d / 4 ≤ v.re := re_ge_of_mem_closedBall_two_add hv
  have hw_not : w ∉ algebraMap ℝ ℂ '' (TauCeti.Probability.semicircleReal 0 1).support :=
    notMem_ofReal_support_semicircleReal_of_re_gt_two (by linarith)
  have hv_not : v ∉ algebraMap ℝ ℂ '' (TauCeti.Probability.semicircleReal 0 1).support :=
    notMem_ofReal_support_semicircleReal_of_re_gt_two (by linarith)
  have hiw : Integrable (fun x : ℝ ↦ (w - (x : ℂ))⁻¹) (TauCeti.Probability.semicircleReal 0 1) := by
    have h := (MeasureTheory.integrable_resolvent hw_not).neg
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp [resolvent, Ring.inverse_eq_inv', neg_inv]
  have hiv : Integrable (fun x : ℝ ↦ (v - (x : ℂ))⁻¹) (TauCeti.Probability.semicircleReal 0 1) := by
    have h := (MeasureTheory.integrable_resolvent hv_not).neg
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp [resolvent, Ring.inverse_eq_inv', neg_inv]
  rw [semicircleStieltjes_eq_integral w, semicircleStieltjes_eq_integral v, ← integral_sub hiw hiv]
  have hae : ∀ᵐ x : ℝ ∂(TauCeti.Probability.semicircleReal 0 1),
      ‖(w - (x : ℂ))⁻¹ - (v - (x : ℂ))⁻¹‖ ≤ 4 / d ^ 2 * ‖w - v‖ := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx
    simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one] at hx
    have hnw : 3 * d / 4 ≤ ‖w - (x : ℂ)‖ := norm_sub_ofReal_ge_of_re_ge hw_re hx
    have hnv : 3 * d / 4 ≤ ‖v - (x : ℂ)‖ := norm_sub_ofReal_ge_of_re_ge hv_re hx
    have hdw : w - (x : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hnw)
    have hdv : v - (x : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hnv)
    have hid : (w - (x : ℂ))⁻¹ - (v - (x : ℂ))⁻¹ =
        (v - w) * ((w - (x : ℂ))⁻¹ * (v - (x : ℂ))⁻¹) := by field_simp; ring
    rw [hid, norm_mul, norm_mul, norm_inv, norm_inv, norm_sub_rev]
    have hiw' : ‖w - (x : ℂ)‖⁻¹ ≤ 4 / (3 * d) := by
      rw [show (4 : ℝ) / (3 * d) = (3 * d / 4)⁻¹ by ring]; exact inv_anti₀ (by positivity) hnw
    have hiv' : ‖v - (x : ℂ)‖⁻¹ ≤ 4 / (3 * d) := by
      rw [show (4 : ℝ) / (3 * d) = (3 * d / 4)⁻¹ by ring]; exact inv_anti₀ (by positivity) hnv
    calc ‖w - v‖ * (‖w - (x : ℂ)‖⁻¹ * ‖v - (x : ℂ)‖⁻¹)
        ≤ ‖w - v‖ * ((4 / (3 * d)) * (4 / (3 * d))) := by gcongr
      _ ≤ ‖w - v‖ * (4 / d ^ 2) :=
          mul_le_mul_of_nonneg_left
            (by
              rw [show (4 / (3 * d)) * (4 / (3 * d)) = 16 / (9 * d ^ 2) by ring,
                show 4 / d ^ 2 = 36 / (9 * d ^ 2) by ring]
              exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
            (norm_nonneg _)
      _ = 4 / d ^ 2 * ‖w - v‖ := mul_comm _ _
  have hle := norm_integral_le_of_norm_le_const hae
  simpa using hle

/-- `MaxCut.semicircleStieltjes` is complex-differentiable on `{w : ℂ | 2 < w.re}`. -/
theorem differentiableOn_semicircleStieltjes_re_gt_two :
    DifferentiableOn ℂ semicircleStieltjes {w : ℂ | 2 < w.re} := by
  have han : AnalyticOn ℂ
      (fun w ↦ -MeasureTheory.resolventTransform (TauCeti.Probability.semicircleReal 0 1) w)
      (algebraMap ℝ ℂ '' (TauCeti.Probability.semicircleReal 0 1).support)ᶜ :=
    (MeasureTheory.analyticOn_resolventTransform (𝕜 := ℝ)
      (μ := TauCeti.Probability.semicircleReal 0 1)).neg
  have hsub : {w : ℂ | 2 < w.re} ⊆
      (algebraMap ℝ ℂ '' (TauCeti.Probability.semicircleReal 0 1).support)ᶜ :=
    fun _ hw ↦ notMem_ofReal_support_semicircleReal_of_re_gt_two hw
  exact han.differentiableOn.mono hsub

/-- `MaxCut.semicircleStieltjes` is complex-differentiable on `closedBall (2 + d) (d / 4)`. -/
theorem differentiableOn_semicircleStieltjes {d : ℝ} (hd : 0 < d) :
    DifferentiableOn ℂ semicircleStieltjes (Metric.closedBall (2 + d : ℂ) (d / 4)) :=
  differentiableOn_semicircleStieltjes_re_gt_two.mono fun _ hw ↦
    lt_of_lt_of_le (by linarith) (re_ge_of_mem_closedBall_two_add hw)

private lemma integrable_sub_zpow_complex_semicircleReal (m : ℕ) {w : ℂ} (hw : 2 < w.re) :
    Integrable (fun x : ℝ ↦ (w - (x : ℂ)) ^ (-((m + 1 : ℕ) : ℤ)))
      (TauCeti.Probability.semicircleReal 0 1) := by
  let r : ℝ := w.re - 2
  have hr : 0 < r := by dsimp [r]; linarith
  refine Integrable.mono' (integrable_const (r ^ (-((m + 1 : ℕ) : ℤ)))) ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop))
  · filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx
    simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one] at hx
    have hnorm : r ≤ ‖w - (x : ℂ)‖ := norm_sub_ofReal_ge_of_re_ge (by dsimp [r]; linarith) hx
    rw [norm_zpow, zpow_neg, zpow_neg]
    exact inv_anti₀ (zpow_pos hr _) (zpow_le_zpow_left₀ (by positivity) hr.le hnorm)

private lemma hasDerivAt_integral_sub_zpow_semicircleReal (m : ℕ) {w : ℂ} (hw : 2 < w.re) :
    HasDerivAt
      (fun v : ℂ ↦
        ∫ x : ℝ, (v - (x : ℂ)) ^ (-((m + 1 : ℕ) : ℤ))
          ∂(TauCeti.Probability.semicircleReal 0 1))
      (-((m + 1 : ℕ) : ℂ) *
        ∫ x : ℝ, (w - (x : ℂ)) ^ (-((m + 2 : ℕ) : ℤ))
          ∂(TauCeti.Probability.semicircleReal 0 1))
      w := by
  let r : ℝ := (w.re - 2) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let s : Set ℂ := Metric.ball w r
  have hs : s ∈ nhds w := Metric.ball_mem_nhds w hr
  let F : ℂ → ℝ → ℂ := fun v x ↦ (v - (x : ℂ)) ^ (-((m + 1 : ℕ) : ℤ))
  let F' : ℂ → ℝ → ℂ := fun v x ↦ -((m + 1 : ℕ) : ℂ) * (v - (x : ℂ)) ^ (-((m + 2 : ℕ) : ℤ))
  have hF_meas :
      ∀ᶠ v in nhds w, AEStronglyMeasurable (F v) (TauCeti.Probability.semicircleReal 0 1) :=
    Filter.Eventually.of_forall fun v ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have hF_int : Integrable (F w) (TauCeti.Probability.semicircleReal 0 1) :=
    integrable_sub_zpow_complex_semicircleReal m hw
  have hF'_meas : AEStronglyMeasurable (F' w) (TauCeti.Probability.semicircleReal 0 1) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have h_re_ball : ∀ v ∈ s, 2 + r ≤ v.re := fun v hv ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have hre : |v.re - w.re| ≤ r := by
      have h := Complex.abs_re_le_norm (v - w)
      simpa [sub_re] using h.trans hv.le
    dsimp [r] at *
    linarith [(abs_le.mp hre).1]
  have h_bound : ∀ᵐ x : ℝ ∂(TauCeti.Probability.semicircleReal 0 1),
      ∀ v ∈ s, ‖F' v x‖ ≤ ((m + 1 : ℝ) * r ^ (-((m + 2 : ℕ) : ℤ))) := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx v hv
    simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one] at hx
    have hnorm : r ≤ ‖v - (x : ℂ)‖ := norm_sub_ofReal_ge_of_re_ge (h_re_ball v hv) hx
    dsimp only [F']
    rw [norm_mul, norm_neg, Complex.norm_natCast, norm_zpow, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, Nat.cast_add, Nat.cast_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ (pow_pos hr (m + 2)) (pow_le_pow_left₀ hr.le hnorm (m + 2))
  have h_diff : ∀ᵐ x : ℝ ∂(TauCeti.Probability.semicircleReal 0 1),
      ∀ v ∈ s, HasDerivAt (fun z : ℂ ↦ F z x) (F' v x) v := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx v hv
    simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one] at hx
    have hne : v - (x : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hr (norm_sub_ofReal_ge_of_re_ge (h_re_ball v hv) hx))
    refine ((hasDerivAt_zpow (-((m + 1 : ℕ) : ℤ)) (v - (x : ℂ)) (Or.inl hne)).comp v
      ((hasDerivAt_id v).sub_const (x : ℂ))).congr_deriv ?_
    dsimp only [F']
    rw [show (-((m + 1 : ℕ) : ℤ)) - 1 = -((m + 2 : ℕ) : ℤ) by omega]
    push_cast; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound (integrable_const _) h_diff).2
  simpa only [F', integral_const_mul] using hres

private lemma iteratedDeriv_semicircleStieltjes_of_re_gt_two :
    ∀ (m : ℕ) {w : ℂ}, 2 < w.re →
      iteratedDeriv m semicircleStieltjes w =
        (-1 : ℂ) ^ m * m.factorial *
          ∫ x : ℝ, (w - (x : ℂ)) ^ (-((m + 1 : ℕ) : ℤ)) ∂(TauCeti.Probability.semicircleReal 0 1)
  | 0, w, _ => by simp [semicircleStieltjes_eq_integral]
  | m + 1, w, hw => by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    let g : ℂ → ℂ := fun z ↦
      (-1 : ℂ) ^ m * m.factorial *
        ∫ x : ℝ, (z - (x : ℂ)) ^ (-((m + 1 : ℕ) : ℤ)) ∂(TauCeti.Probability.semicircleReal 0 1)
    have hev : iteratedDeriv m semicircleStieltjes =ᶠ[nhds w] g :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz ↦
        iteratedDeriv_semicircleStieltjes_of_re_gt_two m hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd := (hasDerivAt_integral_sub_zpow_semicircleReal m hw).const_mul
      ((-1 : ℂ) ^ m * m.factorial)
    dsimp only [g]
    rw [hd.deriv, show m + 1 + 1 = m + 2 by rfl, pow_succ, Nat.factorial_succ]
    push_cast; ring

/-- Higher-order derivatives of `MaxCut.semicircleStieltjes` at `2 + d` (`0 < d`):
`iteratedDeriv m semicircleStieltjes (2 + d) = (-1)^m m! ∫ (2 + d - x)^(-(m+1)) dμ_sc(x)`. -/
theorem iteratedDeriv_semicircleStieltjes (m : ℕ) {d : ℝ} (hd : 0 < d) :
    iteratedDeriv m semicircleStieltjes (2 + d : ℂ) =
      (-1 : ℂ) ^ m * m.factorial *
        ∫ x : ℝ, ((2 + d : ℝ) - x) ^ (-((m + 1 : ℕ) : ℤ))
          ∂(TauCeti.Probability.semicircleReal 0 1) := by
  rw [iteratedDeriv_semicircleStieltjes_of_re_gt_two m (by simp [hd])]
  congr 1
  have hcast :
      (∫ x : ℝ, ((2 + d : ℂ) - (x : ℂ)) ^ (-((m + 1 : ℕ) : ℤ))
          ∂(TauCeti.Probability.semicircleReal 0 1)) =
        ∫ x : ℝ, ((((2 + d : ℝ) - x) ^ (-((m + 1 : ℕ) : ℤ)) : ℝ) : ℂ)
          ∂(TauCeti.Probability.semicircleReal 0 1) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by push_cast; rfl)
  rw [hcast, integral_complex_ofReal]

end SemicircleStieltjes

/-! ### 2. Semicircle Exterior Moments -/

section SemicircleInvMoments

/-- The `j`-th exterior inverse moment of the standard semicircle law at shift `2 + d`:
`a_j(d) = ∫ x, (2 + d - x)^(-j) dμ_sc(x)`. -/
def semicircleInvMoment (j : ℕ) (d : ℝ) : ℝ :=
  ∫ x : ℝ, ((2 + d) - x) ^ (-(j : ℤ)) ∂(TauCeti.Probability.semicircleReal 0 1)

/-- Definitional equation for `MaxCut.semicircleInvMoment`. -/
theorem semicircleInvMoment_def (j : ℕ) (d : ℝ) :
    semicircleInvMoment j d =
      ∫ x : ℝ, ((2 + d) - x) ^ (-(j : ℤ)) ∂(TauCeti.Probability.semicircleReal 0 1) :=
  rfl

/-- Expresses `iteratedDeriv m semicircleStieltjes (2 + d)` in terms of `semicircleInvMoment`. -/
theorem iteratedDeriv_semicircleStieltjes_eq_semicircleInvMoment (m : ℕ) {d : ℝ} (hd : 0 < d) :
    iteratedDeriv m semicircleStieltjes (2 + d : ℂ) =
      (-1 : ℂ) ^ m * m.factorial * (semicircleInvMoment (m + 1) d : ℂ) := by
  rw [iteratedDeriv_semicircleStieltjes m hd, semicircleInvMoment_def]

/-- Integrability of `(2 + d - x)^k` against the standard semicircle law for `0 < d`. -/
theorem integrable_sub_zpow_semicircleReal (k : ℤ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : ℝ ↦ ((2 + d) - x) ^ k) (TauCeti.Probability.semicircleReal 0 1) := by
  let M : ℝ := max (d ^ k) ((4 + d) ^ k)
  refine Integrable.mono' (integrable_const M) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx
  simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one] at hx
  have hpos : 0 < (2 + d) - x := by linarith [hx.2]
  have hle : (2 + d) - x ≤ 4 + d := by linarith [hx.1]
  have hge : d ≤ (2 + d) - x := by linarith [hx.2]
  rw [Real.norm_eq_abs, abs_of_pos (zpow_pos hpos k)]
  rcases le_or_gt 0 k with hk | hk
  · exact (zpow_le_zpow_left₀ hk hpos.le hle).trans (le_max_right _ _)
  · have hneg : 0 ≤ -k := by omega
    calc ((2 + d) - x) ^ k = (((2 + d) - x) ^ (-k))⁻¹ := by rw [zpow_neg, inv_inv]
      _ ≤ (d ^ (-k))⁻¹ := inv_anti₀ (zpow_pos hd (-k)) (zpow_le_zpow_left₀ hneg hd.le hge)
      _ = d ^ k := by rw [← zpow_neg, neg_neg]
      _ ≤ M := le_max_left _ _

/-- Positivity of `MaxCut.semicircleInvMoment j d` for all `j : ℕ` and `0 < d`. -/
theorem semicircleInvMoment_pos (j : ℕ) {d : ℝ} (hd : 0 < d) :
    0 < semicircleInvMoment j d := by
  rw [semicircleInvMoment_def]
  have hint := integrable_sub_zpow_semicircleReal (-(j : ℤ)) hd
  have hae : ∀ᵐ x : ℝ ∂(TauCeti.Probability.semicircleReal 0 1),
      (4 + d) ^ (-(j : ℤ)) ≤ ((2 + d) - x) ^ (-(j : ℤ)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx
    simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one] at hx
    have hpos : 0 < (2 + d) - x := by linarith [hx.2]
    have hle : (2 + d) - x ≤ 4 + d := by linarith [hx.1]
    rw [zpow_neg, zpow_neg]
    exact inv_anti₀ (zpow_pos hpos j) (zpow_le_zpow_left₀ (Nat.cast_nonneg j) hpos.le hle)
  have hle : ∫ _ : ℝ, (4 + d) ^ (-(j : ℤ)) ∂(TauCeti.Probability.semicircleReal 0 1) ≤
      ∫ x : ℝ, ((2 + d) - x) ^ (-(j : ℤ)) ∂(TauCeti.Probability.semicircleReal 0 1) :=
    integral_mono_ae (integrable_const _) hint hae
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
  exact (zpow_pos (by linarith) _).trans_le hle

private lemma integral_semicircleReal_zero_one_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂(TauCeti.Probability.semicircleReal 0 1) =
      ∫ x in (-2 : ℝ)..2, stdSemicircleDensity x * f x := by
  rw [semicircleReal_zero_one_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_stdSemicircleDensity.measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (stdSemicircleDensity_nonneg _)]
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-2 : ℝ) 2)]
  intro x hx
  have hx' : 4 - x ^ 2 ≤ 0 := by
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx <;> nlinarith
  rw [stdSemicircleDensity_def, Real.sqrt_eq_zero_of_nonpos hx', mul_zero, zero_mul]

private lemma intervalIntegral_sqrt_two_sub {d : ℝ} (hd : 0 < d) :
    ∫ x in (2 - d)..2, Real.sqrt (2 - x) = (2 / 3 : ℝ) * d ^ ((3 : ℝ) / 2) := by
  let F : ℝ → ℝ := fun x ↦ -(2 / 3 : ℝ) * (2 - x) ^ ((3 : ℝ) / 2)
  have hcont : ContinuousOn F (Icc (2 - d) 2) := by dsimp [F]; fun_prop
  have hderiv : ∀ x ∈ Ioo (2 - d) 2, HasDerivAt F (Real.sqrt (2 - x)) x := fun x hx ↦ by
    have hpos : 0 < 2 - x := by linarith [hx.2]
    have h1 := ((hasDerivAt_id x).const_sub 2).rpow_const (p := (3 : ℝ) / 2) (Or.inl hpos.ne')
    refine (h1.const_mul (-(2 / 3 : ℝ))).congr_deriv ?_
    rw [Real.sqrt_eq_rpow]
    norm_num
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (2 - x)) volume (2 - d) 2 :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (2 - x)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint
  simp only [F, sub_self, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0), mul_zero, zero_sub]
    at hftc
  rw [hftc]
  ring_nf

private lemma intervalIntegral_two_sub_rpow_half_sub {j : ℕ} (hj : 2 ≤ j) {d : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1) :
    ∫ x in (-2 : ℝ)..(2 - d), (2 - x) ^ ((1 : ℝ) / 2 - j) ≤
      2 * d ^ ((3 : ℝ) / 2 - j) := by
  have hj_real : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hdenom : 0 < (j : ℝ) - 3 / 2 := by linarith
  let F : ℝ → ℝ := fun x ↦ ((j : ℝ) - 3 / 2)⁻¹ * (2 - x) ^ ((3 : ℝ) / 2 - j)
  have hderiv : ∀ x ∈ uIcc (-2 : ℝ) (2 - d), HasDerivAt F ((2 - x) ^ ((1 : ℝ) / 2 - j)) x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hpos : 0 < 2 - x := by linarith [hx.2]
    have h1 := ((hasDerivAt_id' x).const_sub 2).rpow_const (p := (3 : ℝ) / 2 - j) (Or.inl hpos.ne')
    refine (h1.const_mul ((j : ℝ) - 3 / 2)⁻¹).congr_deriv ?_
    have hexp : (3 : ℝ) / 2 - j - 1 = 1 / 2 - j := by ring
    rw [hexp]
    calc ((j : ℝ) - 3 / 2)⁻¹ * (-1 * ((3 : ℝ) / 2 - j) * (2 - x) ^ ((1 : ℝ) / 2 - j))
        = (((j : ℝ) - 3 / 2)⁻¹ * ((j : ℝ) - 3 / 2)) * (2 - x) ^ ((1 : ℝ) / 2 - j) := by ring
      _ = (2 - x) ^ ((1 : ℝ) / 2 - j) := by rw [inv_mul_cancel₀ hdenom.ne', one_mul]
  have hint : IntervalIntegrable (fun x : ℝ ↦ (2 - x) ^ ((1 : ℝ) / 2 - j)) volume (-2) (2 - d) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_
    intro x hx
    exact Or.inl (by linarith [hx.2] : 2 - x ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have h4 : 0 ≤ ((j : ℝ) - 3 / 2)⁻¹ * (2 - (-2 : ℝ)) ^ ((3 : ℝ) / 2 - j) :=
    mul_nonneg (inv_nonneg.mpr hdenom.le) (Real.rpow_nonneg (by norm_num) _)
  have hinv : ((j : ℝ) - 3 / 2)⁻¹ ≤ 2 := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  rw [show 2 - (2 - d) = d by ring]
  calc ((j : ℝ) - 3 / 2)⁻¹ * d ^ ((3 : ℝ) / 2 - j) -
        ((j : ℝ) - 3 / 2)⁻¹ * (2 - (-2 : ℝ)) ^ ((3 : ℝ) / 2 - j)
      ≤ ((j : ℝ) - 3 / 2)⁻¹ * d ^ ((3 : ℝ) / 2 - j) := sub_le_self _ h4
    _ ≤ 2 * d ^ ((3 : ℝ) / 2 - j) :=
        mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hd.le _)

/-- Two-sided edge asymptotics for `MaxCut.semicircleInvMoment j d`: for every `j ≥ 2`, there
exist `0 < c ≤ C` such that `c * d^(3/2 - j) ≤ a_j(d) ≤ C * d^(3/2 - j)` for `d ∈ (0, 1]`. -/
theorem exists_semicircleInvMoment_asymp {j : ℕ} (hj : 2 ≤ j) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ d ∈ Set.Ioc (0 : ℝ) 1,
      c * d ^ ((3 : ℝ) / 2 - j) ≤ semicircleInvMoment j d ∧
        semicircleInvMoment j d ≤ C * d ^ ((3 : ℝ) / 2 - j) := by
  let c : ℝ := (3 * Real.pi)⁻¹ * (2 : ℝ) ^ (-(j : ℤ))
  let C : ℝ := 3 / Real.pi
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le_C : c ≤ C := by
    dsimp [c, C]
    have h2 : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 := by
      rw [zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    calc (3 * Real.pi)⁻¹ * (2 : ℝ) ^ (-(j : ℤ))
        ≤ (3 * Real.pi)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 / 3 : ℝ) * Real.pi⁻¹ := by ring
      _ ≤ 3 * Real.pi⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 3 / Real.pi := by ring
  refine ⟨c, C, hc_pos, hc_le_C, fun d hd_mem ↦ ?_⟩
  have hd : 0 < d := hd_mem.1
  have hd1 : d ≤ 1 := hd_mem.2
  rw [semicircleInvMoment_def, integral_semicircleReal_zero_one_eq_intervalIntegral]
  let f : ℝ → ℝ := fun x ↦ stdSemicircleDensity x * ((2 + d) - x) ^ (-(j : ℤ))
  have hf_cont : ContinuousOn f (Icc (-2 : ℝ) 2) := by
    refine continuous_stdSemicircleDensity.continuousOn.mul ?_
    refine ContinuousOn.zpow₀ (continuousOn_const.sub continuousOn_id) _ fun x hx ↦ Or.inl ?_
    change 2 + d - x ≠ 0
    linarith [hx.2]
  have hf_int : ∀ a b, a ∈ Icc (-2 : ℝ) 2 → b ∈ Icc (-2 : ℝ) 2 →
      IntervalIntegrable f volume a b := fun a b ha hb ↦ by
    refine ContinuousOn.intervalIntegrable (hf_cont.mono ?_)
    intro x hx
    rw [mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.1.trans h1, h2.trans hb.2⟩
    · exact ⟨hb.1.trans h1, h2.trans ha.2⟩
  have h2d_mem : 2 - d ∈ Icc (-2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hsplit : ∫ x in (-2 : ℝ)..2, f x =
      (∫ x in (-2 : ℝ)..(2 - d), f x) + ∫ x in (2 - d)..2, f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_int (-2) (2 - d) ⟨le_rfl, by norm_num⟩ h2d_mem)
      (hf_int (2 - d) 2 h2d_mem ⟨by norm_num, le_rfl⟩)).symm
  have hnonneg_left : 0 ≤ ∫ x in (-2 : ℝ)..(2 - d), f x := by
    refine intervalIntegral.integral_nonneg (by linarith) fun x hx ↦ ?_
    exact mul_nonneg (stdSemicircleDensity_nonneg x)
      (zpow_nonneg (by linarith [hx.2] : 0 ≤ (2 + d) - x) _)
  have hlow_right : c * d ^ ((3 : ℝ) / 2 - j) ≤ ∫ x in (2 - d)..2, f x := by
    have hmono :
        ∫ x in (2 - d)..2, (2 * Real.pi)⁻¹ * (2 : ℝ) ^ (-(j : ℤ)) * d ^ (-(j : ℤ)) *
            Real.sqrt (2 - x) ≤
          ∫ x in (2 - d)..2, f x := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_
        (hf_int (2 - d) 2 h2d_mem ⟨by norm_num, le_rfl⟩) fun x hx ↦ ?_
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
      · dsimp only [f]
        have hsqrt : Real.sqrt (2 - x) ≤ Real.sqrt (4 - x ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
        have hdens : (2 * Real.pi)⁻¹ * Real.sqrt (2 - x) ≤ stdSemicircleDensity x := by
          rw [stdSemicircleDensity_def]
          exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
        have hden : (2 : ℝ) ^ (-(j : ℤ)) * d ^ (-(j : ℤ)) ≤ ((2 + d) - x) ^ (-(j : ℤ)) := by
          have hpos : 0 < (2 + d) - x := by linarith [hx.2]
          have hle : (2 + d) - x ≤ 2 * d := by linarith [hx.1]
          rw [← mul_zpow, zpow_neg, zpow_neg]
          exact inv_anti₀ (zpow_pos hpos j) (zpow_le_zpow_left₀ (Nat.cast_nonneg j) hpos.le hle)
        calc (2 * Real.pi)⁻¹ * (2 : ℝ) ^ (-(j : ℤ)) * d ^ (-(j : ℤ)) * Real.sqrt (2 - x)
            = ((2 * Real.pi)⁻¹ * Real.sqrt (2 - x)) * ((2 : ℝ) ^ (-(j : ℤ)) * d ^ (-(j : ℤ))) := by
                ring
          _ ≤ stdSemicircleDensity x * ((2 + d) - x) ^ (-(j : ℤ)) :=
              mul_le_mul hdens hden (by positivity) (stdSemicircleDensity_nonneg x)
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sqrt_two_sub hd] at hmono
    have hrpow_eq : d ^ (-(j : ℤ)) * d ^ ((3 : ℝ) / 2) = d ^ ((3 : ℝ) / 2 - j) := by
      rw [← Real.rpow_intCast d (-(j : ℤ)), Int.cast_neg, Int.cast_natCast, ← Real.rpow_add hd,
        sub_eq_add_neg, add_comm]
    have heq : (2 * Real.pi)⁻¹ * (2 : ℝ) ^ (-(j : ℤ)) * d ^ (-(j : ℤ)) *
          ((2 / 3 : ℝ) * d ^ ((3 : ℝ) / 2)) =
        c * d ^ ((3 : ℝ) / 2 - j) := by
      dsimp [c]; rw [← hrpow_eq]; ring
    exact heq.symm.trans_le hmono
  have hup_left : ∫ x in (-2 : ℝ)..(2 - d), f x ≤ (2 / Real.pi) * d ^ ((3 : ℝ) / 2 - j) := by
    have hmono :
        ∫ x in (-2 : ℝ)..(2 - d), f x ≤
          ∫ x in (-2 : ℝ)..(2 - d), Real.pi⁻¹ * (2 - x) ^ ((1 : ℝ) / 2 - j) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hf_int (-2) (2 - d) ⟨le_rfl, by norm_num⟩ h2d_mem) ?_ fun x hx ↦ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by linarith)]
        refine continuousOn_const.mul
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) ?_)
        intro x hx'
        exact Or.inl (by linarith [hx'.2] : 2 - x ≠ 0)
      · dsimp only [f]
        have h2x_pos : 0 < 2 - x := by linarith [hx.2]
        have hdens : stdSemicircleDensity x ≤ Real.pi⁻¹ * Real.sqrt (2 - x) := by
          rw [stdSemicircleDensity_def]
          have hsqrt : Real.sqrt (4 - x ^ 2) ≤ 2 * Real.sqrt (2 - x) := by
            rw [show (2 : ℝ) * Real.sqrt (2 - x) = Real.sqrt (4 * (2 - x)) by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
                Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
          calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2)
              ≤ (2 * Real.pi)⁻¹ * (2 * Real.sqrt (2 - x)) :=
                mul_le_mul_of_nonneg_left hsqrt (by positivity)
            _ = Real.pi⁻¹ * Real.sqrt (2 - x) := by ring
        have hden : ((2 + d) - x) ^ (-(j : ℤ)) ≤ (2 - x) ^ (-(j : ℤ)) := by
          rw [zpow_neg, zpow_neg]
          exact inv_anti₀ (zpow_pos h2x_pos j)
            (zpow_le_zpow_left₀ (Nat.cast_nonneg j) h2x_pos.le (by linarith))
        have hnonneg_den : 0 ≤ ((2 + d) - x) ^ (-(j : ℤ)) :=
          zpow_nonneg (by linarith : 0 ≤ (2 + d) - x) _
        calc stdSemicircleDensity x * ((2 + d) - x) ^ (-(j : ℤ))
            ≤ (Real.pi⁻¹ * Real.sqrt (2 - x)) * (2 - x) ^ (-(j : ℤ)) :=
              mul_le_mul hdens hden hnonneg_den (by positivity)
          _ = Real.pi⁻¹ * (2 - x) ^ ((1 : ℝ) / 2 - j) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast (2 - x) (-(j : ℤ)), Int.cast_neg,
                Int.cast_natCast, mul_assoc, ← Real.rpow_add h2x_pos, ← sub_eq_add_neg]
    rw [intervalIntegral.integral_const_mul] at hmono
    refine hmono.trans ?_
    calc Real.pi⁻¹ * ∫ x in (-2 : ℝ)..(2 - d), (2 - x) ^ ((1 : ℝ) / 2 - j)
        ≤ Real.pi⁻¹ * (2 * d ^ ((3 : ℝ) / 2 - j)) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral_two_sub_rpow_half_sub hj hd hd1) (by positivity)
      _ = (2 / Real.pi) * d ^ ((3 : ℝ) / 2 - j) := by ring
  have hup_right : ∫ x in (2 - d)..2, f x ≤ Real.pi⁻¹ * d ^ ((3 : ℝ) / 2 - j) := by
    have hmono :
        ∫ x in (2 - d)..2, f x ≤
          ∫ _ in (2 - d)..2, Real.pi⁻¹ * Real.sqrt d * d ^ (-(j : ℤ)) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hf_int (2 - d) 2 h2d_mem ⟨by norm_num, le_rfl⟩) intervalIntegrable_const fun x hx ↦ ?_
      dsimp only [f]
      have hsqrt : Real.sqrt (4 - x ^ 2) ≤ 2 * Real.sqrt d := by
        rw [show 2 * Real.sqrt d = Real.sqrt (4 * d) by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
      have hdens : stdSemicircleDensity x ≤ Real.pi⁻¹ * Real.sqrt d := by
        rw [stdSemicircleDensity_def]
        calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2)
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.sqrt d) :=
              mul_le_mul_of_nonneg_left hsqrt (by positivity)
          _ = Real.pi⁻¹ * Real.sqrt d := by ring
      have hden : ((2 + d) - x) ^ (-(j : ℤ)) ≤ d ^ (-(j : ℤ)) := by
        rw [zpow_neg, zpow_neg]
        exact inv_anti₀ (zpow_pos hd j)
          (zpow_le_zpow_left₀ (Nat.cast_nonneg j) hd.le (by linarith [hx.2]))
      exact mul_le_mul hdens hden (zpow_nonneg (by linarith [hx.2]) _) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    refine hmono.trans_eq ?_
    rw [show 2 - (2 - d) = d by ring, Real.sqrt_eq_rpow, ← Real.rpow_intCast d (-(j : ℤ)),
      Int.cast_neg, Int.cast_natCast]
    calc d * (Real.pi⁻¹ * d ^ ((1 : ℝ) / 2) * d ^ (-(j : ℝ)))
        = Real.pi⁻¹ * ((d ^ (1 : ℝ) * d ^ ((1 : ℝ) / 2)) * d ^ (-(j : ℝ))) := by
            rw [Real.rpow_one]; ring
      _ = Real.pi⁻¹ * d ^ ((3 : ℝ) / 2 - j) := by
          rw [← Real.rpow_add hd, ← Real.rpow_add hd]; congr 2; ring
  rw [hsplit]
  refine ⟨by linarith, ?_⟩
  have hsum_up :
      (2 / Real.pi) * d ^ ((3 : ℝ) / 2 - j) + Real.pi⁻¹ * d ^ ((3 : ℝ) / 2 - j) =
        C * d ^ ((3 : ℝ) / 2 - j) := by dsimp [C]; ring
  linarith

/-- Edge scaling bound for the ratio `semicircleInvMoment 3 d / semicircleInvMoment 4 d ≤ C' * d`
for all `d ∈ (0, 1]`. -/
theorem exists_semicircleInvMoment_three_div_four_le :
    ∃ C' : ℝ, 0 < C' ∧ ∀ d ∈ Set.Ioc (0 : ℝ) 1,
      semicircleInvMoment 3 d / semicircleInvMoment 4 d ≤ C' * d := by
  obtain ⟨c3, C3, hc3, hC3, h3⟩ := exists_semicircleInvMoment_asymp (j := 3) (by norm_num)
  obtain ⟨c4, C4, hc4, hC4, h4⟩ := exists_semicircleInvMoment_asymp (j := 4) (by norm_num)
  refine ⟨C3 / c4, div_pos (hc3.trans_le hC3) hc4, fun d hd ↦ ?_⟩
  have h3_up := (h3 d hd).2
  have h4_lo := (h4 d hd).1
  have hC3_pos : 0 < C3 := hc3.trans_le hC3
  have hd_pos : 0 < d := hd.1
  have hrpow : d ^ ((3 : ℝ) / 2 - (3 : ℕ)) / d ^ ((3 : ℝ) / 2 - (4 : ℕ)) = d := by
    rw [← Real.rpow_sub hd_pos]
    norm_num
  calc semicircleInvMoment 3 d / semicircleInvMoment 4 d
      ≤ (C3 * d ^ ((3 : ℝ) / 2 - (3 : ℕ))) / (c4 * d ^ ((3 : ℝ) / 2 - (4 : ℕ))) :=
        div_le_div₀ (by positivity) h3_up (mul_pos hc4 (Real.rpow_pos_of_pos hd_pos _)) h4_lo
    _ = (C3 / c4) * (d ^ ((3 : ℝ) / 2 - (3 : ℕ)) / d ^ ((3 : ℝ) / 2 - (4 : ℕ))) := by ring
    _ = (C3 / c4) * d := by rw [hrpow]

/-- Edge upper bound `semicircleInvMoment 2 (3 * d / 4) ≤ C * d ^ (-1/2)` for `d ∈ (0, 1]`. -/
theorem exists_semicircleInvMoment_two_three_fourths_le :
    ∃ C : ℝ, 0 < C ∧ ∀ d ∈ Set.Ioc (0 : ℝ) 1,
      semicircleInvMoment 2 (3 * d / 4) ≤ C * d ^ (-(1 : ℝ) / 2) := by
  obtain ⟨c2, C2, hc2, hC2, h2⟩ := exists_semicircleInvMoment_asymp (j := 2) le_rfl
  refine ⟨C2 * (4 / 3 : ℝ) ^ ((1 : ℝ) / 2),
    mul_pos (hc2.trans_le hC2) (by positivity), fun d hd ↦ ?_⟩
  have hd_mem : 3 * d / 4 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hup := (h2 (3 * d / 4) hd_mem).2
  have hexp : (3 : ℝ) / 2 - ((2 : ℕ) : ℝ) = -(1 : ℝ) / 2 := by norm_num
  rw [hexp] at hup
  have hsplit : (3 * d / 4) ^ (-(1 : ℝ) / 2) =
      (4 / 3 : ℝ) ^ ((1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) := by
    rw [show (3 * d / 4 : ℝ) = (3 / 4 : ℝ) * d by ring,
      Real.mul_rpow (by positivity) hd.1.le,
      show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
  rw [hsplit] at hup
  exact hup.trans_eq (by ring)

end SemicircleInvMoments

/-! ### 3. Matrix Resolvent Contour & Cauchy Derivative Bounds -/

section MatrixResolventBounds

private lemma eigenvalues_abs_le_of_eigenvalues₀ {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {M : ℝ} (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ M) (k : Fin n) :
    |hH.eigenvalues k| ≤ M := by
  rw [Matrix.IsHermitian.eigenvalues]
  exact hspec _

private lemma matrix_inv_neg {n : ℕ} {𝕜 : Type*} [Field 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) :
    (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv A h]
  · have hneg : ¬ IsUnit (-A).det := by
      rw [Matrix.det_neg]
      intro hu
      exact h (IsUnit.mul_iff.mp hu).2
    rw [Matrix.nonsing_inv_apply_not_isUnit (-A) hneg,
      Matrix.nonsing_inv_apply_not_isUnit A h, neg_zero]

private lemma ringHom_map_matrix_inv {n : ℕ} {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (A : Matrix (Fin n) (Fin n) K) :
    (A⁻¹).map φ = (A.map φ)⁻¹ := by
  have hdet : φ A.det = (A.map φ).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hadj : A.adjugate.map φ = (A.map φ).adjugate := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hdet, ← hadj]

private lemma ringHom_map_matrix_pow {n : ℕ} {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) : ∀ m : ℕ, (A ^ m).map φ = (A.map φ) ^ m
  | 0 => by
    ext i j
    simp [Matrix.one_apply]
  | m + 1 => by
    rw [pow_succ, pow_succ, ← ringHom_map_matrix_pow φ A m]
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]

/-- Any scalar `w` with `2 + d / 2 ≤ w.re` lies outside the spectrum of a Hermitian matrix whose
eigenvalues all satisfy `|λ_k| ≤ 2 + d / 4` (`0 < d`). -/
theorem notMem_spectrum_of_eigenvalues₀_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4)
    {w : ℂ} (hw : 2 + d / 2 ≤ w.re) : w ∉ spectrum ℂ H := by
  rw [hH.spectrum_eq_image_range]
  rintro ⟨_, ⟨i, rfl⟩, rfl⟩
  have hi : |hH.eigenvalues i| ≤ 2 + d / 4 := hspec _
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at hw
  linarith [(abs_le.mp hi).2]

/-- On `closedBall (2 + d) (d / 4)`, `w • 1 - H` is invertible whenever all eigenvalues of `H`
lie in `[-(2 + d / 4), 2 + d / 4]`. -/
theorem isUnit_smul_one_sub_of_closedBall {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4)
    {w : ℂ} (hw : w ∈ Metric.closedBall (2 + d : ℂ) (d / 4)) :
    IsUnit (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H) := by
  have hw_re : 2 + d / 2 ≤ w.re := by linarith [re_ge_of_mem_closedBall_two_add hw]
  have hnot := notMem_spectrum_of_eigenvalues₀_le hH hd hspec hw_re
  simpa [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hnot

/-- Operator norm bound `‖(w • 1 - H)⁻¹‖ ≤ 2 / d` on `closedBall (2 + d) (d / 4)` when all
eigenvalues of `H` satisfy `|λ_k| ≤ 2 + d / 4`. -/
theorem l2_opNorm_inv_smul_one_sub_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4)
    {w : ℂ} (hw : w ∈ Metric.closedBall (2 + d : ℂ) (d / 4)) :
    ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹‖ ≤ 2 / d := by
  have hw_re : 2 + 3 * d / 4 ≤ w.re := re_ge_of_mem_closedBall_two_add hw
  have hnot : w ∉ spectrum ℂ H :=
    notMem_spectrum_of_eigenvalues₀_le hH hd hspec (by linarith)
  have hneg : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ = -(H - w • 1)⁻¹ := by
    rw [← neg_sub H (w • 1), matrix_inv_neg]
  rw [hneg, norm_neg, hH.l2_opNorm_inv_sub_smul_one hnot]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  have hj : |hH.eigenvalues j| ≤ 2 + d / 4 := hspec _
  have hre : d / 2 ≤ (w - (hH.eigenvalues j : ℂ)).re := by
    simp only [sub_re, ofReal_re]
    linarith [(abs_le.mp hj).2]
  have hnorm : d / 2 ≤ ‖(hH.eigenvalues j : ℂ) - w‖ := by
    rw [norm_sub_rev]
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [norm_inv, show (2 : ℝ) / d = (d / 2)⁻¹ by ring]
  exact inv_anti₀ (by positivity) hnorm

/-- Operator-norm Lipschitz bound `‖(w • 1 - H)⁻¹ - (v • 1 - H)⁻¹‖ ≤ 4 * d⁻¹ ^ 2 * ‖w - v‖`
on `closedBall (2 + d) (d / 4)`. -/
theorem l2_opNorm_inv_smul_one_sub_sub_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4)
    {w v : ℂ} (hw : w ∈ Metric.closedBall (2 + d : ℂ) (d / 4))
    (hv : v ∈ Metric.closedBall (2 + d : ℂ) (d / 4)) :
    ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ -
        (v • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹‖ ≤
      4 * d⁻¹ ^ 2 * ‖w - v‖ := by
  have huw := isUnit_smul_one_sub_of_closedBall hH hd hspec hw
  have huv := isUnit_smul_one_sub_of_closedBall hH hd hspec hv
  have hnw := l2_opNorm_inv_smul_one_sub_le hH hd hspec hw
  have hnv := l2_opNorm_inv_smul_one_sub_le hH hd hspec hv
  have hid : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ -
        (v • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ =
      (v - w) • ((w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ *
        (v • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹) := by
    rw [Matrix.inv_sub_inv (iff_of_true huw huv)]
    have hdiff : v • (1 : Matrix (Fin n) (Fin n) ℂ) - H - (w • 1 - H) = (v - w) • 1 := by
      rw [sub_smul]; abel
    rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hid, norm_smul, norm_sub_rev]
  calc ‖w - v‖ * ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ *
          (v • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹‖
      ≤ ‖w - v‖ * (‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹‖ *
          ‖(v • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹‖) := by gcongr; exact norm_mul_le _ _
    _ ≤ ‖w - v‖ * ((2 / d) * (2 / d)) := by gcongr
    _ = 4 * d⁻¹ ^ 2 * ‖w - v‖ := by ring

/-- Conjugate-transpose symmetry for Hermitian resolvents:
`(star w • 1 - H)⁻¹ = ((w • 1 - H)⁻¹)ᴴ`. -/
theorem inv_star_smul_one_sub_eq_conjTranspose {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (w : ℂ) :
    ((star w) • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ =
      ((w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹)ᴴ := by
  have h1 : (star w) • (1 : Matrix (Fin n) (Fin n) ℂ) - H = -(H - conj w • 1) := by
    rw [Complex.star_def, neg_sub]
  have h2 : w • (1 : Matrix (Fin n) (Fin n) ℂ) - H = -(H - w • 1) := (neg_sub _ _).symm
  rw [h1, h2, matrix_inv_neg, matrix_inv_neg, Matrix.conjTranspose_neg,
    hH.conjTranspose_inv_sub_smul_one]

/-- Diagonal conjugation symmetry for any complex Hermitian matrix `H`:
`((star w) • 1 - H)⁻¹ i i = star ((w • 1 - H)⁻¹ i i)`. -/
theorem inv_star_smul_one_sub_diag {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (w : ℂ) (i : Fin n) :
    ((star w) • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i =
      star ((w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i) := by
  rw [inv_star_smul_one_sub_eq_conjTranspose hH w, Matrix.conjTranspose_apply]

/-- Full entrywise conjugation symmetry for the complexification `W.map Complex.ofReal` of any
real matrix `W`. -/
theorem inv_star_smul_one_sub_ofReal_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (w : ℂ) (i j : Fin n) :
    ((star w) • (1 : Matrix (Fin n) (Fin n) ℂ) - W.map Complex.ofReal)⁻¹ i j =
      star ((w • (1 : Matrix (Fin n) (Fin n) ℂ) - W.map Complex.ofReal)⁻¹ i j) := by
  have hmap_sub : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - W.map Complex.ofReal).map (starRingEnd ℂ) =
      (star w) • (1 : Matrix (Fin n) (Fin n) ℂ) - W.map Complex.ofReal := by
    ext a b
    simp [Matrix.one_apply]
    split_ifs <;> simp
  have hinv_map : ((w • (1 : Matrix (Fin n) (Fin n) ℂ) - W.map Complex.ofReal)⁻¹).map
        (starRingEnd ℂ) =
      ((star w) • (1 : Matrix (Fin n) (Fin n) ℂ) - W.map Complex.ofReal)⁻¹ := by
    rw [← hmap_sub, ← ringHom_map_matrix_inv]
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hinv_map
  simpa [Complex.star_def] using hij.symm

private lemma inv_smul_one_sub_diag_eq_sum {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {w : ℂ} (hw : w ∉ spectrum ℂ H) (i : Fin n) :
    (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i =
      ∑ k : Fin n, (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
        (w - (hH.eigenvalues k : ℂ))⁻¹ := by
  have hneg : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ = -(H - w • 1)⁻¹ := by
    rw [← neg_sub H (w • 1), matrix_inv_neg]
  rw [hneg, Matrix.neg_apply, hH.inv_sub_smul_one_apply hw i i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k *
      star ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k) =
      (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hinv : -((hH.eigenvalues k : ℂ) - w)⁻¹ = (w - (hH.eigenvalues k : ℂ))⁻¹ := by
    rw [neg_inv, neg_sub]
  calc -((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k *
          ((hH.eigenvalues k : ℂ) - w)⁻¹ *
          star ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k))
      = ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k *
          star ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k)) *
          (-((hH.eigenvalues k : ℂ) - w)⁻¹) := by ring
    _ = (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
          (w - (hH.eigenvalues k : ℂ))⁻¹ := by rw [hmul, hinv]

private lemma inv_smul_one_sub_pow_diag_eq_sum {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {w : ℂ} (hw : w ∉ spectrum ℂ H) (i : Fin n) (m : ℕ) :
    ((w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ ^ (m + 1)) i i =
      ∑ k : Fin n, (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
        (w - (hH.eigenvalues k : ℂ)) ^ (-((m + 1 : ℕ) : ℤ)) := by
  have hneg : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ =
      Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (Matrix.diagonal fun k ↦ (w - (hH.eigenvalues k : ℂ))⁻¹) := by
    rw [← neg_sub H (w • 1), matrix_inv_neg, hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hw,
      ← map_neg]
    congr 1
    ext a b
    by_cases hab : a = b <;> simp [hab, neg_inv]
  rw [hneg, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal]
  have hmul : (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k *
      star ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k) =
      (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hpow : ((w - (hH.eigenvalues k : ℂ))⁻¹) ^ (m + 1) =
      (w - (hH.eigenvalues k : ℂ)) ^ (-((m + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  calc (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k *
          ((w - (hH.eigenvalues k : ℂ))⁻¹) ^ (m + 1) *
          (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) k i
      = ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k *
          star ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k)) *
          ((w - (hH.eigenvalues k : ℂ))⁻¹) ^ (m + 1) := by
        simp; ring
    _ = (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
          (w - (hH.eigenvalues k : ℂ)) ^ (-((m + 1 : ℕ) : ℤ)) := by rw [hmul, hpow]

private lemma iteratedDeriv_inv_sub_const :
    ∀ (m : ℕ) {a w : ℂ}, w ≠ a →
      iteratedDeriv m (fun z : ℂ ↦ (z - a)⁻¹) w =
        (-1 : ℂ) ^ m * m.factorial * (w - a) ^ (-((m + 1 : ℕ) : ℤ))
  | 0, a, w, _ => by simp
  | m + 1, a, w, hwa => by
    have hopen : IsOpen ({a}ᶜ : Set ℂ) := isOpen_compl_singleton
    let g : ℂ → ℂ := fun z ↦ (-1 : ℂ) ^ m * m.factorial * (z - a) ^ (-((m + 1 : ℕ) : ℤ))
    have hev : iteratedDeriv m (fun z : ℂ ↦ (z - a)⁻¹) =ᶠ[nhds w] g :=
      Filter.eventually_of_mem (hopen.mem_nhds hwa) fun z hz ↦
        iteratedDeriv_inv_sub_const m hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hne : w - a ≠ 0 := sub_ne_zero.mpr hwa
    have hd := ((hasDerivAt_zpow (-((m + 1 : ℕ) : ℤ)) (w - a) (Or.inl hne)).comp w
      ((hasDerivAt_id' w).sub_const a)).const_mul ((-1 : ℂ) ^ m * m.factorial)
    have hderiv_g : deriv g w =
        (-1 : ℂ) ^ m * m.factorial *
          (↑(-((m + 1 : ℕ) : ℤ)) * (w - a) ^ (-((m + 1 : ℕ) : ℤ) - 1) * 1) := hd.deriv
    rw [hderiv_g, show (-((m + 1 : ℕ) : ℤ)) - 1 = -((m + 1 + 1 : ℕ) : ℤ) by omega,
      pow_succ, Nat.factorial_succ]
    push_cast; ring

/-- Complex differentiability of `w ↦ (w • 1 - H)⁻¹ i i` on `closedBall (2 + d) (d / 4)` under the
spectral edge bound `∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4`. -/
theorem differentiableOn_inv_smul_one_sub_diag {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4)
    (i : Fin n) :
    DifferentiableOn ℂ (fun w : ℂ ↦ (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i)
      (Metric.closedBall (2 + d : ℂ) (d / 4)) := by
  let U : Set ℂ := {w : ℂ | 2 + d / 2 < w.re}
  let g : ℂ → ℂ := fun w ↦
    ∑ k : Fin n, (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
      (w - (hH.eigenvalues k : ℂ))⁻¹
  have hg_diff : DifferentiableOn ℂ g U := by
    intro w hw
    have hterm : ∀ k : Fin n, DifferentiableAt ℂ
        (fun z : ℂ ↦ (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
          (z - (hH.eigenvalues k : ℂ))⁻¹) w := fun k ↦ by
      have hk : |hH.eigenvalues k| ≤ 2 + d / 4 := hspec _
      have hne : w - (hH.eigenvalues k : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [sub_re, ofReal_re, zero_re] at hre
        linarith [show 2 + d / 2 < w.re from hw, (abs_le.mp hk).2]
      have hsub : DifferentiableAt ℂ (fun z : ℂ ↦ z - (hH.eigenvalues k : ℂ)) w :=
        differentiableAt_fun_id.sub_const _
      exact (hsub.inv hne).const_mul _
    exact (DifferentiableAt.fun_sum fun k _ ↦ hterm k).differentiableWithinAt
  have heq : Set.EqOn (fun w : ℂ ↦ (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i) g U := by
    intro w hw
    exact inv_smul_one_sub_diag_eq_sum hH
      (notMem_spectrum_of_eigenvalues₀_le hH hd hspec (le_of_lt hw)) i
  refine (hg_diff.congr heq).mono fun w hw ↦ ?_
  change 2 + d / 2 < w.re
  linarith [re_ge_of_mem_closedBall_two_add hw]

/-- Exact higher derivative formula for `w ↦ (w • 1 - H)⁻¹ i i` at `2 + d`:
`iteratedDeriv m (fun w ↦ (w • 1 - H)⁻¹ i i) (2 + d) =
(-1)^m m! (((2 + d) • 1 - H)⁻¹ ^ (m + 1)) i i`. -/
theorem iteratedDeriv_inv_smul_one_sub_diag {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d) (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4)
    (i : Fin n) (m : ℕ) :
    iteratedDeriv m (fun w : ℂ ↦ (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i) (2 + d : ℂ) =
      (-1 : ℂ) ^ m * m.factorial *
        (((2 + d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ ^ (m + 1)) i i := by
  let U : Set ℂ := {w : ℂ | 2 + d / 2 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc_mem : (2 + d : ℂ) ∈ U := by
    change 2 + d / 2 < (2 + d : ℂ).re
    simp only [add_re, Complex.re_ofNat, ofReal_re]
    linarith
  let g : ℂ → ℂ := fun w ↦
    ∑ k : Fin n, (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
      (w - (hH.eigenvalues k : ℂ))⁻¹
  have hev : (fun w : ℂ ↦ (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i) =ᶠ[nhds (2 + d : ℂ)] g :=
    Filter.eventually_of_mem (hU_open.mem_nhds hc_mem) fun w hw ↦
      inv_smul_one_sub_diag_eq_sum hH
        (notMem_spectrum_of_eigenvalues₀_le hH hd hspec (le_of_lt hw)) i
  rw [hev.iteratedDeriv_eq]
  have hsmooth : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ContDiffAt ℂ m (fun w : ℂ ↦
        (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
          (w - (hH.eigenvalues k : ℂ))⁻¹) (2 + d : ℂ) := fun k _ ↦ by
    have hk : |hH.eigenvalues k| ≤ 2 + d / 4 := hspec _
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ (w - (hH.eigenvalues k : ℂ))⁻¹) U :=
      fun w hw ↦ ((differentiableAt_fun_id.sub_const _).inv (by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [sub_re, ofReal_re, zero_re] at hre
        linarith [show 2 + d / 2 < w.re from hw, (abs_le.mp hk).2])).differentiableWithinAt
    exact contDiffAt_const.mul
      ((hdiff.contDiffOn (n := (m : ℕ∞)) hU_open).contDiffAt (hU_open.mem_nhds hc_mem))
  rw [show g = fun w ↦ ∑ k : Fin n,
      (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
        (w - (hH.eigenvalues k : ℂ))⁻¹ from rfl,
    iteratedDeriv_fun_sum hsmooth]
  have hnot_c : (2 + d : ℂ) ∉ spectrum ℂ H :=
    notMem_spectrum_of_eigenvalues₀_le hH hd hspec (by simp; linarith)
  rw [inv_smul_one_sub_pow_diag_eq_sum hH hnot_c i m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : (2 + d : ℂ) ≠ (hH.eigenvalues k : ℂ) := by
    have hk := eigenvalues_abs_le_of_eigenvalues₀ hH hspec k
    intro h0
    have hre := congrArg Complex.re h0
    simp only [add_re, Complex.re_ofNat, ofReal_re] at hre
    linarith [(abs_le.mp hk).2]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_sub_const m hne]
  ring

/-- Cauchy derivative estimate: a uniform bound `M` on `‖(w • 1 - H)⁻¹ i i - q(w)‖` along
`sphere (2 + d) (d / 4)` yields `‖(((2 + d) • 1 - H)⁻¹ ^ (m + 1)) i i - a_{m+1}(d)‖ ≤ (4 / d)^m * M`
for every `m : ℕ`. -/
theorem norm_inv_pow_diag_sub_semicircleInvMoment_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {d M : ℝ} (hd : 0 < d) (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4)
    (i : Fin n)
    (hcontour : ∀ w ∈ Metric.sphere (2 + d : ℂ) (d / 4),
      ‖(w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i - semicircleStieltjes w‖ ≤ M)
    (m : ℕ) :
    ‖(((2 + d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ ^ (m + 1)) i i -
        (semicircleInvMoment (m + 1) d : ℂ)‖ ≤
      (4 / d) ^ m * M := by
  let c : ℂ := (2 + d : ℂ)
  let R : ℝ := d / 4
  have hR : 0 < R := by dsimp [R]; positivity
  let fH : ℂ → ℂ := fun w ↦ (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i
  let f : ℂ → ℂ := fun w ↦ fH w - semicircleStieltjes w
  have hfH_diff : DifferentiableOn ℂ fH (Metric.closedBall c R) :=
    differentiableOn_inv_smul_one_sub_diag hH hd hspec i
  have hq_diff : DifferentiableOn ℂ semicircleStieltjes (Metric.closedBall c R) :=
    differentiableOn_semicircleStieltjes hd
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall c R) := hfH_diff.sub hq_diff
  have hcauchy := hf_diff.circleIntegral_one_div_sub_center_pow_smul hR m
  have hU_open : IsOpen (Metric.ball c R) := Metric.isOpen_ball
  have hc_mem : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hfH_cd : ContDiffAt ℂ m fH c :=
    ((hfH_diff.mono Metric.ball_subset_closedBall).contDiffOn hU_open).contDiffAt
      (hU_open.mem_nhds hc_mem)
  have hq_cd : ContDiffAt ℂ m semicircleStieltjes c :=
    ((hq_diff.mono Metric.ball_subset_closedBall).contDiffOn hU_open).contDiffAt
      (hU_open.mem_nhds hc_mem)
  have hderiv_sub : iteratedDeriv m f c =
      (-1 : ℂ) ^ m * m.factorial *
        ((((2 + d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ ^ (m + 1)) i i -
          (semicircleInvMoment (m + 1) d : ℂ)) := by
    change iteratedDeriv m (fH - semicircleStieltjes) c = _
    rw [iteratedDeriv_sub hfH_cd hq_cd,
      iteratedDeriv_inv_smul_one_sub_diag hH hd hspec i m,
      iteratedDeriv_semicircleStieltjes_eq_semicircleInvMoment m hd]
    ring
  have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have heq_int :
      (-1 : ℂ) ^ m *
          ((((2 + d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ ^ (m + 1)) i i -
            (semicircleInvMoment (m + 1) d : ℂ)) =
        (2 * ↑Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(c, R), (1 / (z - c) ^ (m + 1)) • f z := by
    rw [hcauchy, hderiv_sub, smul_eq_mul, smul_eq_mul]
    field_simp
  have hnorm_eq :
      ‖(((2 + d : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ ^ (m + 1)) i i -
          (semicircleInvMoment (m + 1) d : ℂ)‖ =
        ‖(2 * ↑Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(c, R), (1 / (z - c) ^ (m + 1)) • f z‖ := by
    rw [← heq_int, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hnorm_eq]
  have hbound : ∀ z ∈ Metric.sphere c R,
      ‖(1 / (z - c) ^ (m + 1)) • f z‖ ≤ R ^ (-(m + 1 : ℤ)) * M := by
    intro z hz
    have hzd : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hzd, one_div,
      ← zpow_natCast, ← zpow_neg, Int.natCast_add, Int.natCast_one]
    exact mul_le_mul_of_nonneg_left (hcontour z hz) (zpow_nonneg hR.le _)
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbound)
    |>.trans_eq ?_
  have hpow_eq : R * (R ^ (-(m + 1 : ℤ)) * M) = (R⁻¹) ^ m * M := by
    rw [zpow_neg, zpow_add₀ hR.ne', zpow_natCast, zpow_one, mul_inv]
    calc R * ((R ^ m)⁻¹ * R⁻¹ * M)
        = (R * R⁻¹) * ((R ^ m)⁻¹ * M) := by ring
      _ = (R⁻¹) ^ m * M := by rw [mul_inv_cancel₀ hR.ne', one_mul, inv_pow]
  rw [hpow_eq, show R⁻¹ = 4 / d by dsimp [R]; ring]

/-- Bridge lemma: entries of `(((r : ℝ) • 1 - W)⁻¹ ^ m)` coerced to `ℂ` match the entries of
`(((r : ℂ) • 1 - W.map Complex.ofReal)⁻¹ ^ m)` for any real matrix `W`. -/
theorem ofReal_inv_smul_one_sub_pow_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (m : ℕ) (i j : Fin n) :
    (((((r • (1 : Matrix (Fin n) (Fin n) ℝ) - W)⁻¹ ^ m) i j : ℝ) : ℂ)) =
      (((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - W.map Complex.ofReal)⁻¹ ^ m) i j := by
  let φ : ℝ →+* ℂ := Complex.ofRealHom
  have hmap : ((r • (1 : Matrix (Fin n) (Fin n) ℝ) - W)⁻¹ ^ m).map φ =
      ((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - W.map Complex.ofReal)⁻¹ ^ m := by
    rw [ringHom_map_matrix_pow φ _ m, ringHom_map_matrix_inv φ _]
    congr 2
    ext a b
    simp [φ, Matrix.one_apply]
    split_ifs <;> simp
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hmap

end MatrixResolventBounds

/-! ### 4. Layer-Cake Spectral Sum & Vertical Shift Estimates -/

section LayerCakeAndVerticalShift

private lemma integral_spectralMeasure_clamped_eq {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d)
    (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4) :
    let a : ℝ := -(2 + d / 4)
    let b : ℝ := 2 + d / 4
    let z₀ : ℝ := 2 + 3 * d / 4
    let f : ℝ → ℝ := fun x ↦ (z₀ - min (max x a) b) ^ (-(2 : ℤ))
    ∫ x : ℝ, f x ∂(H.spectralMeasure hH : Measure ℝ) =
        (n : ℝ)⁻¹ * ∑ k : Fin n, (z₀ - hH.eigenvalues k) ^ (-(2 : ℤ)) ∧
      ∫ x : ℝ, f x ∂(TauCeti.Probability.semicircleReal 0 1) =
        semicircleInvMoment 2 (3 * d / 4) := by
  intro a b z₀ f
  have h1 : ∀ x ∈ Icc a b, f x = (z₀ - x) ^ (-(2 : ℤ)) := fun x hx ↦ by
    dsimp only [f]
    rw [max_eq_left hx.1, min_eq_left hx.2]
  constructor
  · rw [Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact h1 _ (abs_le.mp (hspec _))
  · rw [semicircleInvMoment_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx
    simp only [zero_sub, zero_add, NNReal.coe_one, Real.sqrt_one, mul_one] at hx
    have hx_ab : x ∈ Icc a b :=
      ⟨by dsimp [a]; linarith [hx.1], by dsimp [b]; linarith [hx.2]⟩
    rw [h1 x hx_ab]
    congr 1

private lemma meas_lt_clamped_eq {d : ℝ} (hd : 0 < d) :
    let a : ℝ := -(2 + d / 4)
    let b : ℝ := 2 + d / 4
    let z₀ : ℝ := 2 + 3 * d / 4
    let f : ℝ → ℝ := fun x ↦ (z₀ - min (max x a) b) ^ (-(2 : ℤ))
    let cMin : ℝ := (z₀ - a) ^ (-(2 : ℤ))
    let cMax : ℝ := (z₀ - b) ^ (-(2 : ℤ))
    (∀ x, 0 ≤ f x) ∧ (∀ x, cMin ≤ f x) ∧ (∀ x, f x ≤ cMax) ∧
      (∀ t ∈ Ioo cMin cMax,
        {x : ℝ | t < f x} = (Iic (z₀ - t ^ (-(1 : ℝ) / 2)))ᶜ) := by
  intro a b z₀ f cMin cMax
  have hclamp : ∀ x, min (max x a) b ∈ Icc a b := fun x ↦ by
    have hab : a ≤ b := by dsimp [a, b]; linarith
    exact ⟨le_min (le_max_right x a) hab, min_le_right _ b⟩
  have hf_bounds : ∀ x, cMin ≤ f x ∧ f x ≤ cMax := fun x ↦ by
    have hmem := hclamp x
    have hpos : 0 < z₀ - min (max x a) b := by dsimp [z₀, b] at *; linarith [hmem.2]
    have hpos_b : 0 < z₀ - b := by dsimp [z₀, b]; linarith
    have hpos_a : 0 < z₀ - a := by dsimp [z₀, a]; linarith
    refine ⟨?_, ?_⟩
    · dsimp only [f, cMin]
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (zpow_pos hpos 2)
        (zpow_le_zpow_left₀ (by norm_num) hpos.le (by linarith [hmem.1]))
    · dsimp only [f, cMax]
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (zpow_pos hpos_b 2)
        (zpow_le_zpow_left₀ (by norm_num) hpos_b.le (by linarith [hmem.2]))
  refine ⟨fun x ↦ ?_, fun x ↦ (hf_bounds x).1, fun x ↦ (hf_bounds x).2, fun t ht ↦ ?_⟩
  · have hmb := (hclamp x).2
    have hpos : 0 < z₀ - min (max x a) b := by
      dsimp only [z₀, b] at hmb ⊢
      linarith
    exact (zpow_pos hpos _).le
  · have ht_pos : 0 < t := lt_trans (zpow_pos (by dsimp [z₀, a]; linarith) _) ht.1
    let u : ℝ := z₀ - t ^ (-(1 : ℝ) / 2)
    have hsqrt_u : (t ^ (-(1 : ℝ) / 2)) ^ (-(2 : ℤ)) = t := by
      rw [← Real.rpow_intCast _ (-(2 : ℤ)), ← Real.rpow_mul ht_pos.le]
      norm_num
    have hu_lt_b : u < b := by
      have hlt : d / 2 < t ^ (-(1 : ℝ) / 2) := by
        have hcmax_eq : cMax = (d / 2) ^ (-(2 : ℤ)) := by dsimp [cMax, z₀, b]; ring_nf
        by_contra hle
        push Not at hle
        have hge : cMax ≤ t := by
          rw [← hsqrt_u, hcmax_eq, zpow_neg, zpow_neg]
          exact inv_anti₀ (zpow_pos (Real.rpow_pos_of_pos ht_pos _) 2)
            (zpow_le_zpow_left₀ (by norm_num) (Real.rpow_pos_of_pos ht_pos _).le hle)
        linarith [ht.2]
      dsimp [u, z₀, b]; linarith
    have ha_lt_u : a < u := by
      have hlt : t ^ (-(1 : ℝ) / 2) < z₀ - a := by
        have hcmin_eq : cMin = (z₀ - a) ^ (-(2 : ℤ)) := rfl
        by_contra hle
        push Not at hle
        have hle_t : t ≤ cMin := by
          rw [← hsqrt_u, hcmin_eq, zpow_neg, zpow_neg]
          exact inv_anti₀ (zpow_pos (by dsimp [z₀, a]; linarith) 2)
            (zpow_le_zpow_left₀ (by norm_num) (by dsimp [z₀, a]; linarith) hle)
        linarith [ht.1]
      dsimp [u]; linarith
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, not_le]
    rcases le_or_gt x a with hxa | hxa
    · have hf_eq : f x = cMin := by
        dsimp only [f, cMin]
        rw [max_eq_right hxa, min_eq_left (by dsimp [a, b]; linarith)]
      rw [hf_eq]
      exact ⟨fun h ↦ absurd h (not_lt_of_ge ht.1.le),
        fun h ↦ absurd (ha_lt_u.trans h) (not_lt_of_ge hxa)⟩
    · rcases le_or_gt b x with hbx | hbx
      · have hf_eq : f x = cMax := by
          dsimp only [f, cMax]
          rw [max_eq_left (by dsimp [a, b]; linarith), min_eq_right hbx]
        rw [hf_eq]
        exact ⟨fun _ ↦ hu_lt_b.trans_le hbx, fun _ ↦ ht.2⟩
      · have hf_eq : f x = (z₀ - x) ^ (-(2 : ℤ)) := by
          dsimp only [f]
          rw [max_eq_left hxa.le, min_eq_left hbx.le]
        rw [hf_eq]
        have hzx : 0 < z₀ - x := by
          dsimp only [z₀, b] at hbx ⊢
          linarith
        have hr : 0 < t ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
        have hsq_iff : (z₀ - x) ^ (2 : ℤ) < (t ^ (-(1 : ℝ) / 2)) ^ (2 : ℤ) ↔
            z₀ - x < t ^ (-(1 : ℝ) / 2) := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
          constructor
          · intro h; nlinarith [sq_nonneg (z₀ - x - t ^ (-(1 : ℝ) / 2))]
          · intro h; exact pow_lt_pow_left₀ h hzx.le two_ne_zero
        conv_lhs =>
          rw [← hsqrt_u, zpow_neg, zpow_neg, inv_lt_inv₀ (zpow_pos hr 2) (zpow_pos hzx 2),
            hsq_iff]
        constructor <;> intro h <;> linarith

/-- Deterministic layer-cake spectral sum bound: for any `1 ≤ n` (`[NeZero n]`), `0 < d`, and
Hermitian `H` with eigenvalues in `[-(2 + d / 4), 2 + d / 4]`,
`n⁻¹ ∑ k, (2 + 3d/4 - λ_k)⁻² ≤ a_2(3d/4) + 4 d⁻² d_KS(L_H, μ_sc)`. -/
theorem inv_sub_eigenvalues_sq_sum_le_semicircleInvMoment {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d)
    (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, (2 + 3 * d / 4 - hH.eigenvalues k) ^ (-(2 : ℤ)) ≤
      semicircleInvMoment 2 (3 * d / 4) +
        4 * d⁻¹ ^ 2 * ProbabilityTheory.semicircleKolmogorovDist H hH := by
  let a : ℝ := -(2 + d / 4)
  let b : ℝ := 2 + d / 4
  let z₀ : ℝ := 2 + 3 * d / 4
  let f : ℝ → ℝ := fun x ↦ (z₀ - min (max x a) b) ^ (-(2 : ℤ))
  let cMin : ℝ := (z₀ - a) ^ (-(2 : ℤ))
  let cMax : ℝ := (z₀ - b) ^ (-(2 : ℤ))
  let μH : Measure ℝ := (H.spectralMeasure hH : Measure ℝ)
  let μsc : Measure ℝ := TauCeti.Probability.semicircleReal 0 1
  obtain ⟨hH_eq, hsc_eq⟩ := integral_spectralMeasure_clamped_eq hH hd hspec
  obtain ⟨hf_nn, hf_ge, hf_le, hf_lt⟩ := meas_lt_clamped_eq hd
  have hf_cont : Continuous f := by
    dsimp [f]
    refine Continuous.zpow₀
      (continuous_const.sub ((continuous_id.max continuous_const).min continuous_const)) _
      fun x ↦ Or.inl ?_
    have hle : min (max x a) b ≤ b := min_le_right _ _
    dsimp [z₀, b] at *
    linarith
  have hIntH : Integrable f μH :=
    Integrable.mono' (integrable_const cMax) hf_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf_nn x)]; exact hf_le x)
  have hIntsc : Integrable f μsc :=
    Integrable.mono' (integrable_const cMax) hf_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf_nn x)]; exact hf_le x)
  have hlayH := hIntH.integral_eq_integral_meas_lt (ae_of_all _ hf_nn)
  have hlaysc := hIntsc.integral_eq_integral_meas_lt (ae_of_all _ hf_nn)
  have hcMin_pos : 0 < cMin := zpow_pos (by dsimp [z₀, a]; linarith) _
  have hcMax_eq : cMax = 4 * d⁻¹ ^ 2 := by
    dsimp [cMax, z₀, b]
    rw [show 2 + 3 * d / 4 - (2 + d / 4) = d / 2 by ring, zpow_neg]
    norm_num
    ring
  have hcMin_lt_cMax : cMin < cMax := by
    have hz₀_b : 0 < z₀ - b := by dsimp [z₀, b]; linarith
    dsimp [cMin, cMax]
    rw [zpow_neg, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast]
    refine inv_strictAnti₀ (pow_pos hz₀_b 2) ?_
    exact pow_lt_pow_left₀ (by dsimp [z₀, a, b]; linarith) hz₀_b.le two_ne_zero
  let gH : ℝ → ℝ := fun t ↦ μH.real {x | t < f x}
  let gsc : ℝ → ℝ := fun t ↦ μsc.real {x | t < f x}
  have hg_antitone : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Antitone fun t : ℝ ↦ μ.real {x | t < f x} :=
    fun μ _ s t hst ↦ measureReal_mono fun x hx ↦ hst.trans_lt hx
  have hg_intOn : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      IntegrableOn (fun t : ℝ ↦ μ.real {x | t < f x}) (Ioi 0) volume := fun μ _ ↦ by
    rw [show Ioi (0 : ℝ) = Ioc 0 cMax ∪ Ioi cMax from
      (Ioc_union_Ioi_eq_Ioi (hcMin_pos.le.trans hcMin_lt_cMax.le)).symm]
    refine IntegrableOn.union ?_ ?_
    · refine IntegrableOn.mono_set (t := Ioc 0 cMax) ?_ le_rfl
      refine (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne)).mono'
        (hg_antitone μ).measurable.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    · have hzero : EqOn (fun t : ℝ ↦ μ.real {x | t < f x}) (fun _ ↦ 0) (Ioi cMax) :=
        fun t ht ↦ by
          dsimp only
          rw [show {x : ℝ | t < f x} = ∅ by
            ext x
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (hf_le x).trans (le_of_lt ht)]
          simp
      exact integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi
  have hsub_int : ∫ x, f x ∂μH - ∫ x, f x ∂μsc =
      ∫ t in Ioi (0 : ℝ), (gH t - gsc t) := by
    rw [hlayH, hlaysc, ← integral_sub (hg_intOn μH) (hg_intOn μsc)]
  have hae_diff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      gH t - gsc t ≤
        (Ioo cMin cMax).indicator (fun _ ↦ ProbabilityTheory.semicircleKolmogorovDist H hH) t := by
    have hne_cMin : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ cMin := by
      rw [ae_iff]
      simp [measure_singleton]
    have hne_cMax : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ cMax := by
      rw [ae_iff]
      simp [measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne_cMin, hne_cMax]
      with t ht htcMin htcMax
    dsimp only [gH, gsc]
    rcases lt_or_gt_of_ne htcMin with h1 | h1
    · have hset : {x : ℝ | t < f x} = univ := by
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ h1.trans_le (hf_ge x)⟩
      rw [hset, probReal_univ, probReal_univ, sub_self]
      exact Set.indicator_nonneg
        (fun _ _ ↦ ProbabilityTheory.semicircleKolmogorovDist_nonneg H hH) t
    · rcases lt_or_gt_of_ne htcMax with h2 | h2
      · have ht_mem : t ∈ Ioo cMin cMax := ⟨h1, h2⟩
        rw [hf_lt t ht_mem, indicator_of_mem ht_mem]
        let u : ℝ := z₀ - t ^ (-(1 : ℝ) / 2)
        have hcompl : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
            μ.real (Iic u)ᶜ = 1 - cdf μ u := fun μ _ ↦ by
          rw [measureReal_def, measure_compl measurableSet_Iic (measure_ne_top μ _),
            ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top μ _),
            ← measureReal_def, ← measureReal_def, probReal_univ, cdf_eq_real]
        rw [hcompl μH, hcompl μsc, show (1 - cdf μH u) - (1 - cdf μsc u) =
            cdf μsc u - cdf μH u by ring]
        calc cdf μsc u - cdf μH u
            ≤ |cdf μH u - cdf μsc u| := by rw [← neg_sub (cdf μH u)]; exact neg_le_abs _
          _ ≤ ProbabilityTheory.semicircleKolmogorovDist H hH :=
              ProbabilityTheory.abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist H hH u
      · have hset : {x : ℝ | t < f x} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (hf_le x).trans h2.le
        simp only [hset, measureReal_empty, sub_self]
        exact Set.indicator_nonneg
          (fun _ _ ↦ ProbabilityTheory.semicircleKolmogorovDist_nonneg H hH) t
  have hind_int : IntegrableOn
      ((Ioo cMin cMax).indicator (fun _ ↦ ProbabilityTheory.semicircleKolmogorovDist H hH))
      (Ioi (0 : ℝ)) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn
  have hmono := integral_mono_ae ((hg_intOn μH).sub (hg_intOn μsc)) hind_int hae_diff
  have hind_eval : ∫ t in Ioi (0 : ℝ),
      (Ioo cMin cMax).indicator (fun _ ↦ ProbabilityTheory.semicircleKolmogorovDist H hH) t ≤
      4 * d⁻¹ ^ 2 * ProbabilityTheory.semicircleKolmogorovDist H hH := by
    rw [setIntegral_indicator measurableSet_Ioo,
      show Ioi (0 : ℝ) ∩ Ioo cMin cMax = Ioo cMin cMax from
        inter_eq_right.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hcMin_pos.le)),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hcMin_lt_cMax.le]
    have hdiff_le : cMax - cMin ≤ 4 * d⁻¹ ^ 2 := by
      rw [← hcMax_eq]; exact sub_le_self _ hcMin_pos.le
    exact mul_le_mul_of_nonneg_right hdiff_le
      (ProbabilityTheory.semicircleKolmogorovDist_nonneg H hH)
  have hdiff_le : ∫ x, f x ∂μH - ∫ x, f x ∂μsc ≤
      4 * d⁻¹ ^ 2 * ProbabilityTheory.semicircleKolmogorovDist H hH := by
    rw [hsub_int]
    exact hmono.trans hind_eval
  dsimp only [μH, μsc] at hdiff_le
  rw [← hH_eq, ← hsc_eq]
  linarith

/-- Edge-asymptotic layer-cake spectral sum bound for `0 < d ≤ 1`:
`n⁻¹ ∑ k, (2 + 3d/4 - λ_k)⁻² ≤ C * d^(-1/2) + 4 d⁻² d_KS(L_H, μ_sc)`. -/
theorem exists_inv_sub_eigenvalues_sq_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
      {d : ℝ}, 0 < d → d ≤ 1 → (∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4) →
      (n : ℝ)⁻¹ * ∑ k : Fin n, (2 + 3 * d / 4 - hH.eigenvalues k) ^ (-(2 : ℤ)) ≤
        C * d ^ (-(1 : ℝ) / 2) +
          4 * d⁻¹ ^ 2 * ProbabilityTheory.semicircleKolmogorovDist H hH := by
  obtain ⟨C, hC, h2⟩ := exists_semicircleInvMoment_two_three_fourths_le
  refine ⟨C, hC, fun {n} _ {H} hH {d} hd hd1 hspec ↦ ?_⟩
  have h1 := inv_sub_eigenvalues_sq_sum_le_semicircleInvMoment hH hd hspec
  have h2d := h2 d ⟨hd, hd1⟩
  linarith

/-- Deterministic vertical-shift resolvent estimate: for `2 + 3 * d / 4 ≤ v.re, w.re` (`0 < d`),
the diagonal entry difference `‖(v • 1 - H)⁻¹ i i - (w • 1 - H)⁻¹ i i‖` is controlled by
`‖v - w‖` times the eigenvector weight sup times `n` times the layer-cake spectral sum bound. -/
theorem norm_inv_smul_one_sub_diag_sub_le {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) {d : ℝ} (hd : 0 < d)
    (hspec : ∀ k, |hH.eigenvalues₀ k| ≤ 2 + d / 4) {v w : ℂ}
    (hv : 2 + 3 * d / 4 ≤ v.re) (hw : 2 + 3 * d / 4 ≤ w.re) (i : Fin n) :
    ‖(v • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i -
        (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹ i i‖ ≤
      ‖v - w‖ * ((Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
          ‖⟪EuclideanSpace.single i (1 : ℂ), hH.eigenvectorBasis k⟫_ℂ‖ ^ 2) * n) *
        (semicircleInvMoment 2 (3 * d / 4) +
          4 * d⁻¹ ^ 2 * ProbabilityTheory.semicircleKolmogorovDist H hH) := by
  have hv_not : v ∉ spectrum ℂ H := notMem_spectrum_of_eigenvalues₀_le hH hd hspec (by linarith)
  have hw_not : w ∉ spectrum ℂ H := notMem_spectrum_of_eigenvalues₀_le hH hd hspec (by linarith)
  rw [inv_smul_one_sub_diag_eq_sum hH hv_not i, inv_smul_one_sub_diag_eq_sum hH hw_not i,
    ← Finset.sum_sub_distrib]
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
    ‖⟪EuclideanSpace.single i (1 : ℂ), hH.eigenvectorBasis k⟫_ℂ‖ ^ 2
  have hS_nonneg : 0 ≤ S := by
    let k0 : Fin n := ⟨0, NeZero.pos n⟩
    exact le_trans (sq_nonneg _)
      (Finset.le_sup' (fun k : Fin n ↦
        ‖⟪EuclideanSpace.single i (1 : ℂ), hH.eigenvectorBasis k⟫_ℂ‖ ^ 2) (Finset.mem_univ k0))
  have hwt_eq : ∀ k : Fin n,
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k =
        ⟪EuclideanSpace.single i (1 : ℂ), hH.eigenvectorBasis k⟫_ℂ := fun k ↦ by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hterm : ∀ k : Fin n,
      ‖(‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
            (v - (hH.eigenvalues k : ℂ))⁻¹ -
          (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
            (w - (hH.eigenvalues k : ℂ))⁻¹‖ ≤
        ‖v - w‖ * S * (2 + 3 * d / 4 - hH.eigenvalues k) ^ (-(2 : ℤ)) := fun k ↦ by
    have hk : |hH.eigenvalues k| ≤ 2 + d / 4 := hspec _
    have hgap_pos : 0 < 2 + 3 * d / 4 - hH.eigenvalues k := by linarith [(abs_le.mp hk).2]
    have hv_re : 2 + 3 * d / 4 - hH.eigenvalues k ≤ (v - (hH.eigenvalues k : ℂ)).re := by
      simp only [sub_re, ofReal_re]; linarith
    have hw_re : 2 + 3 * d / 4 - hH.eigenvalues k ≤ (w - (hH.eigenvalues k : ℂ)).re := by
      simp only [sub_re, ofReal_re]; linarith
    have hv_norm : 2 + 3 * d / 4 - hH.eigenvalues k ≤ ‖v - (hH.eigenvalues k : ℂ)‖ :=
      hv_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hw_norm : 2 + 3 * d / 4 - hH.eigenvalues k ≤ ‖w - (hH.eigenvalues k : ℂ)‖ :=
      hw_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hv_ne : v - (hH.eigenvalues k : ℂ) ≠ 0 := norm_pos_iff.mp (hgap_pos.trans_le hv_norm)
    have hw_ne : w - (hH.eigenvalues k : ℂ) ≠ 0 := norm_pos_iff.mp (hgap_pos.trans_le hw_norm)
    have hid :
        (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
            (v - (hH.eigenvalues k : ℂ))⁻¹ -
          (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
            (w - (hH.eigenvalues k : ℂ))⁻¹ =
          (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
            ((w - v) * ((v - (hH.eigenvalues k : ℂ))⁻¹ * (w - (hH.eigenvalues k : ℂ))⁻¹)) := by
      field_simp; ring
    rw [hid, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev, norm_inv, norm_inv]
    have hwt_le : ‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 ≤ S := by
      rw [hwt_eq k]
      exact Finset.le_sup' (fun j : Fin n ↦
        ‖⟪EuclideanSpace.single i (1 : ℂ), hH.eigenvectorBasis j⟫_ℂ‖ ^ 2) (Finset.mem_univ k)
    have hinv_le : ‖v - (hH.eigenvalues k : ℂ)‖⁻¹ * ‖w - (hH.eigenvalues k : ℂ)‖⁻¹ ≤
        (2 + 3 * d / 4 - hH.eigenvalues k) ^ (-(2 : ℤ)) := by
      rw [zpow_neg, show (2 + 3 * d / 4 - hH.eigenvalues k) ^ (2 : ℤ) =
          (2 + 3 * d / 4 - hH.eigenvalues k) * (2 + 3 * d / 4 - hH.eigenvalues k) by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; ring,
        mul_inv]
      exact mul_le_mul (inv_anti₀ hgap_pos hv_norm) (inv_anti₀ hgap_pos hw_norm)
        (by positivity) (by positivity)
    calc ‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 *
            (‖v - w‖ * (‖v - (hH.eigenvalues k : ℂ)‖⁻¹ * ‖w - (hH.eigenvalues k : ℂ)‖⁻¹))
        ≤ S * (‖v - w‖ * (2 + 3 * d / 4 - hH.eigenvalues k) ^ (-(2 : ℤ))) := by gcongr
      _ = ‖v - w‖ * S * (2 + 3 * d / 4 - hH.eigenvalues k) ^ (-(2 : ℤ)) := by ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc ‖∑ k : Fin n, ((‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
            (v - (hH.eigenvalues k : ℂ))⁻¹ -
          (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
            (w - (hH.eigenvalues k : ℂ))⁻¹)‖
      ≤ ∑ k : Fin n, ‖(‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
            (v - (hH.eigenvalues k : ℂ))⁻¹ -
          (‖(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) i k‖ ^ 2 : ℂ) *
            (w - (hH.eigenvalues k : ℂ))⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin n, ‖v - w‖ * S * (2 + 3 * d / 4 - hH.eigenvalues k) ^ (-(2 : ℤ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ‖v - w‖ * (S * n) *
          ((n : ℝ)⁻¹ * ∑ k : Fin n, (2 + 3 * d / 4 - hH.eigenvalues k) ^ (-(2 : ℤ))) := by
        rw [← Finset.mul_sum]; field_simp [hn_pos.ne']
    _ ≤ ‖v - w‖ * (S * n) * (semicircleInvMoment 2 (3 * d / 4) +
          4 * d⁻¹ ^ 2 * ProbabilityTheory.semicircleKolmogorovDist H hH) := by
        gcongr; exact inv_sub_eigenvalues_sq_sum_le_semicircleInvMoment hH hd hspec

end LayerCakeAndVerticalShift

end

end MaxCut
