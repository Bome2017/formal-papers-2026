module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Argasinski, Manjyot Singh Bedi,
   Mark Broom, "Nullclines, Subnullclines and the Asymptotic and Transient Attractors in
   Eco-Evolutionary Dynamics", arXiv:2606.07372 (v1), https://arxiv.org/abs/2606.07372v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07372.Defs
public import Papers.arxiv_2606_07372.GeometricStability
public import Papers.arxiv_2606_07372.HawkDoveEquilibria

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hawk-Dove Subnullclines, Ghost Attractors, and Seasonal Perturbations

Formalization of Section 3.2, Appendices 3–5, and Sections 4.1–4.2 of `arXiv:2606.07372v1` under
standard Lean axioms:

1. **Frequency subnullcline (Section 3.2, Appendix 3)**: Derivative of `hdFreqNullcline`,
   Appendix 3 quadratic equation (`hdFreqSubA`, `hdFreqSubB`, `hdFreqSubC`), minor cubic sign
   typo check (`appendix3_cube_sign_typo`), disproof of the paper's `+ √` root
   (`hdFreqSubnullclinePaper_neg`), and repaired positive branch `hdFreqSubnullclinePos`
   satisfying `IsRelativeIsocline`.
2. **Density subnullcline (Section 3.2, Appendix 4)**: Derivative of `hdDensNullcline`,
   Appendix 4 quadratic equation (`hdDensSubA`, `hdDensSubB`, `hdDensSubC`), positivity of
   `hdDensSubnullcline`, both the slope identity `hdDensSubnullcline_slope_eq` and
   `IsRelativeIsocline`.
3. **Subnullcline intersection (`\eqref{SubInter}`)**: Slope-equality equivalence
   `hdNullclineSlopes_eq_iff`, proportionality of the Appendix 3 and Appendix 4 quadratics at
   `hdSubInterFreq`, equality of `hdFreqSubnullclinePos` and `hdDensSubnullcline` there, and
   non-equality with `hdFreqSubnullclinePaper`.
4. **Velocities, ghost attractors, channel width, and seasonal forcing (Sections 4.1–4.2,
   Appendix 5)**: Exact velocity ratio and total velocity formula at the subnullcline
   intersection, saddle-node ghost-attractor threshold (`hdDiscriminant_lt_zero_iff_gt_crit`) and
   numerical witness (`Ψ = 0.126`), strict monotonicity of the density nullcline in `Ψ`, seasonal
   density-RHS nullcline bounds, and a joint interior non-vacuity witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_07372

/-! ### 1. Frequency Subnullcline and Appendix 3 -/

private lemma quadratic_root_plus_eq_zero {a b c : ℝ} (ha : a ≠ 0)
    (hdisc : 0 ≤ b ^ 2 - 4 * a * c) :
    let r := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    a * r ^ 2 + b * r + c = 0 := by
  intro r
  have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc
  dsimp only [r]
  have halg :
      a * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) ^ 2 +
        b * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) + c =
      (Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by
    field_simp [ha]
    ring
  rw [halg, hsq, sub_self, zero_div]

private lemma quadratic_root_minus_eq_zero {a b c : ℝ} (ha : a ≠ 0)
    (hdisc : 0 ≤ b ^ 2 - 4 * a * c) :
    let r := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    a * r ^ 2 + b * r + c = 0 := by
  intro r
  have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc
  dsimp only [r]
  have halg :
      a * ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) ^ 2 +
        b * ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) + c =
      (Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by
    field_simp [ha]
    ring
  rw [halg, hsq, sub_self, zero_div]

/-- The interior frequency nullcline `hdFreqNullcline F d K` is affine in `n` with derivative
`F / (d * K)` everywhere. -/
theorem hasDerivAt_hdFreqNullcline (F d K n : ℝ) :
    HasDerivAt (hdFreqNullcline F d K) (F / (d * K)) n := by
  have heq : hdFreqNullcline F d K = fun x ↦ (1 - F / d) + (F / (d * K)) * x := by
    funext x
    rw [hdFreqNullcline_apply]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [heq]
  have hx : HasDerivAt (fun x : ℝ ↦ (F / (d * K)) * x) (F / (d * K)) n := by
    simpa only [mul_one] using (hasDerivAt_id' n).const_mul (F / (d * K))
  simpa only [zero_add] using (hasDerivAt_const n (1 - F / d)).fun_add hx

/-- Appendix 3 minor sign typo check (`Subnullclines.tex`, line 1240): `(qd - qd^2)(1 - qd)`
expands to `qd - 2 qd^2 + qd^3`, whereas the unnumbered `dq_d/dt` display prints `- qd^3`. -/
theorem appendix3_cube_sign_typo {qd : ℝ} (hq : qd ≠ 0) :
    (qd - qd ^ 2) * (1 - qd) = qd - 2 * qd ^ 2 + qd ^ 3 ∧
      (qd - qd ^ 2) * (1 - qd) ≠ qd - 2 * qd ^ 2 - qd ^ 3 := by
  refine ⟨by ring, fun heq ↦ ?_⟩
  have hpow : (2 : ℝ) * qd ^ 3 = 0 := by linarith
  have hq3 : qd ^ 3 = 0 := (mul_eq_zero.mp hpow).resolve_left (by norm_num)
  exact pow_ne_zero 3 hq hq3

/-- Appendix 3 quadratic form of the frequency-subnullcline equation
`(F / (d * K)) * f(q_d, n) - g(q_d, n) = A_q n^2 + B_q n + C_q`. -/
theorem hdFreqSub_quadratic_eq {F d Φ Ψ K qd n : ℝ} (hd : d ≠ 0) (hK : K ≠ 0) :
    (F / (d * K)) * hdDensRHS F d Φ Ψ K qd n - hdFreqRHS F d K qd n =
      hdFreqSubA F d Φ K * n ^ 2 + hdFreqSubB F d Φ Ψ K qd * n + hdFreqSubC F d qd := by
  rw [hdDensRHS_apply, hdFreqRHS_apply, hdFreqSubA_apply, hdFreqSubB_apply, hdFreqSubC_apply]
  field_simp [hd, hK]
  ring

/-- The quadratic leading coefficient `hdFreqSubA` is strictly negative. -/
theorem hdFreqSubA_neg {F d Φ K : ℝ} (hd : 0 < d) (hdF : d ≤ F) (hK : 0 < K) (hΦ : 0 ≤ Φ) :
    hdFreqSubA F d Φ K < 0 := by
  have hF : 0 < F := lt_of_lt_of_le hd hdF
  rw [hdFreqSubA_apply, neg_mul, neg_div, neg_lt_zero]
  positivity

/-- The quadratic constant term `hdFreqSubC` is strictly positive on `q_d ∈ (0, 1)` when
`0 < d ≤ F`. -/
theorem hdFreqSubC_pos {F d qd : ℝ} (hd : 0 < d) (hdF : d ≤ F) (hqd : qd ∈ Set.Ioo 0 1) :
    0 < hdFreqSubC F d qd := by
  rw [hdFreqSubC_apply, show (qd - qd ^ 2) * F - (qd - 2 * qd ^ 2 + qd ^ 3) * d =
    qd * (1 - qd) * (F - (1 - qd) * d) by ring]
  have hq0 : 0 < qd := hqd.1
  have hq1 : 0 < 1 - qd := sub_pos.mpr hqd.2
  have hFd : 0 < F - (1 - qd) * d := by nlinarith
  positivity

/-- The frequency-subnullcline discriminant `B_q^2 - 4 A_q C_q` is strictly positive on
`q_d ∈ (0, 1)` when `0 < d ≤ F`, `0 < K`, `0 ≤ Φ`. -/
theorem hdFreqSubDisc_pos {F d Φ Ψ K qd : ℝ} (hd : 0 < d) (hdF : d ≤ F) (hK : 0 < K)
    (hΦ : 0 ≤ Φ) (hqd : qd ∈ Set.Ioo 0 1) :
    0 < hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd := by
  have ha : hdFreqSubA F d Φ K < 0 := hdFreqSubA_neg hd hdF hK hΦ
  have hc : 0 < hdFreqSubC F d qd := hdFreqSubC_pos hd hdF hqd
  have hprod : 0 < -4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd := by nlinarith
  have hsq : 0 ≤ hdFreqSubB F d Φ Ψ K qd ^ 2 := sq_nonneg _
  linarith

/-- The paper's `+ √` frequency subnullcline branch solves the Appendix 3 quadratic. -/
theorem hdFreqSubnullclinePaper_solves_quadratic {F d Φ Ψ K qd : ℝ}
    (ha : hdFreqSubA F d Φ K ≠ 0)
    (hdisc : 0 ≤ hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd) :
    hdFreqSubA F d Φ K * hdFreqSubnullclinePaper F d Φ Ψ K qd ^ 2 +
      hdFreqSubB F d Φ Ψ K qd * hdFreqSubnullclinePaper F d Φ Ψ K qd +
      hdFreqSubC F d qd = 0 := by
  rw [hdFreqSubnullclinePaper_apply]
  exact quadratic_root_plus_eq_zero ha hdisc

/-- The repaired `- √` frequency subnullcline branch solves the Appendix 3 quadratic. -/
theorem hdFreqSubnullclinePos_solves_quadratic {F d Φ Ψ K qd : ℝ}
    (ha : hdFreqSubA F d Φ K ≠ 0)
    (hdisc : 0 ≤ hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd) :
    hdFreqSubA F d Φ K * hdFreqSubnullclinePos F d Φ Ψ K qd ^ 2 +
      hdFreqSubB F d Φ Ψ K qd * hdFreqSubnullclinePos F d Φ Ψ K qd +
      hdFreqSubC F d qd = 0 := by
  rw [hdFreqSubnullclinePos_apply]
  exact quadratic_root_minus_eq_zero ha hdisc

/-- **Erratum 3 disproof**: the paper's `+ √` branch `hdFreqSubnullclinePaper` is strictly
negative everywhere in the interior `q_d ∈ (0, 1)` when `0 < d ≤ F`, `0 < K`, `0 ≤ Φ`. -/
theorem hdFreqSubnullclinePaper_neg {F d Φ Ψ K qd : ℝ} (hd : 0 < d) (hdF : d ≤ F)
    (hK : 0 < K) (hΦ : 0 ≤ Φ) (hqd : qd ∈ Set.Ioo 0 1) :
    hdFreqSubnullclinePaper F d Φ Ψ K qd < 0 := by
  have ha : hdFreqSubA F d Φ K < 0 := hdFreqSubA_neg hd hdF hK hΦ
  have hc : 0 < hdFreqSubC F d qd := hdFreqSubC_pos hd hdF hqd
  have hlt : hdFreqSubB F d Φ Ψ K qd ^ 2 <
      hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd := by
    nlinarith
  have habs : |hdFreqSubB F d Φ Ψ K qd| <
      Real.sqrt (hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hnum : 0 < -hdFreqSubB F d Φ Ψ K qd +
      Real.sqrt (hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd) := by
    linarith [neg_le_abs (hdFreqSubB F d Φ Ψ K qd), abs_nonneg (hdFreqSubB F d Φ Ψ K qd),
      le_abs_self (hdFreqSubB F d Φ Ψ K qd)]
  rw [hdFreqSubnullclinePaper_apply]
  exact div_neg_of_pos_of_neg hnum (by linarith)

/-- **Erratum 3 repair**: the `- √` branch `hdFreqSubnullclinePos` is strictly positive on
`q_d ∈ (0, 1)` when `0 < d ≤ F`, `0 < K`, `0 ≤ Φ`. -/
theorem hdFreqSubnullclinePos_pos {F d Φ Ψ K qd : ℝ} (hd : 0 < d) (hdF : d ≤ F)
    (hK : 0 < K) (hΦ : 0 ≤ Φ) (hqd : qd ∈ Set.Ioo 0 1) :
    0 < hdFreqSubnullclinePos F d Φ Ψ K qd := by
  have ha : hdFreqSubA F d Φ K < 0 := hdFreqSubA_neg hd hdF hK hΦ
  have hc : 0 < hdFreqSubC F d qd := hdFreqSubC_pos hd hdF hqd
  have hlt : hdFreqSubB F d Φ Ψ K qd ^ 2 <
      hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd := by
    nlinarith
  have habs : |hdFreqSubB F d Φ Ψ K qd| <
      Real.sqrt (hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hnum : -hdFreqSubB F d Φ Ψ K qd -
      Real.sqrt (hdFreqSubB F d Φ Ψ K qd ^ 2 -
        4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd) < 0 := by
    linarith [neg_le_abs (hdFreqSubB F d Φ Ψ K qd)]
  rw [hdFreqSubnullclinePos_apply]
  exact div_pos_of_neg_of_neg hnum (by linarith)

/-- The repaired positive branch `(hdFreqSubnullclinePos ..., qd)` satisfies `IsRelativeIsocline`
relative to `hdFreqNullcline F d K` whenever `hdDensRHS ≠ 0`. -/
theorem hdFreqSubnullclinePos_isRelativeIsocline {F d Φ Ψ K qd : ℝ}
    (hd : d ≠ 0) (hK : K ≠ 0) (ha : hdFreqSubA F d Φ K ≠ 0)
    (hdisc : 0 ≤ hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd)
    (hf : hdDensRHS F d Φ Ψ K qd (hdFreqSubnullclinePos F d Φ Ψ K qd) ≠ 0) :
    IsRelativeIsocline (fun p ↦ hdDensRHS F d Φ Ψ K p.2 p.1)
      (fun p ↦ hdFreqRHS F d K p.2 p.1) (hdFreqNullcline F d K)
      (hdFreqSubnullclinePos F d Φ Ψ K qd, qd) := by
  rw [isRelativeIsocline_iff]
  refine ⟨(hasDerivAt_hdFreqNullcline F d K _).differentiableAt, hf, ?_⟩
  dsimp only
  have hquad := hdFreqSubnullclinePos_solves_quadratic ha hdisc
  rw [← hdFreqSub_quadratic_eq hd hK] at hquad
  have hslope : hdFreqRHS F d K qd (hdFreqSubnullclinePos F d Φ Ψ K qd) =
      (F / (d * K)) * hdDensRHS F d Φ Ψ K qd (hdFreqSubnullclinePos F d Φ Ψ K qd) := by
    linarith
  rw [hslope, mul_div_cancel_right₀ _ hf, (hasDerivAt_hdFreqNullcline F d K _).deriv]

/-! ### 2. Density Subnullcline and Appendix 4 -/

/-- Exact derivative of the positive density nullcline `hdDensNullcline F d Φ Ψ K` with respect to
`q_d`. -/
theorem hasDerivAt_hdDensNullcline (F d Φ Ψ K qd : ℝ) :
    HasDerivAt (hdDensNullcline F d Φ Ψ K) ((1 - qd) * d * K / ((1 / 2 : ℝ) * F + Φ)) qd := by
  have heq : hdDensNullcline F d Φ Ψ K = fun q ↦
      (1 - ((1 - q) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ)) * K := by
    funext q
    rw [hdDensNullcline_apply]
  rw [heq]
  have h1q : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) qd := by
    simpa only [zero_sub] using (hasDerivAt_const qd (1 : ℝ)).fun_sub (hasDerivAt_id' qd)
  have hsq : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ 2) (2 * (1 - qd) ^ 1 * (-1)) qd := by
    simpa only [Nat.cast_ofNat] using h1q.fun_pow 2
  have hnum : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ)
      (2 * (1 - qd) ^ 1 * (-1) * ((1 / 2 : ℝ) * d)) qd := by
    simpa only [add_zero] using (hsq.mul_const ((1 / 2 : ℝ) * d)).fun_add (hasDerivAt_const qd Ψ)
  have hdiv : HasDerivAt
      (fun q : ℝ ↦ 1 - ((1 - q) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ) / ((1 / 2 : ℝ) * F + Φ))
      (-(2 * (1 - qd) ^ 1 * (-1) * ((1 / 2 : ℝ) * d) / ((1 / 2 : ℝ) * F + Φ))) qd := by
    simpa only [zero_sub] using (hasDerivAt_const qd (1 : ℝ)).fun_sub (hnum.div_const _)
  refine (hdiv.mul_const K).congr_deriv ?_
  field_simp

/-- Appendix 4 quadratic form of the density-subnullcline equation
`(1 - q_d) d K g(q_d, n) - (0.5 F + Φ) f(q_d, n) = A_n n^2 + B_n n + C_n`. -/
theorem hdDensSub_quadratic_eq {F d Φ Ψ K qd n : ℝ} (hK : K ≠ 0) :
    (1 - qd) * d * K * hdFreqRHS F d K qd n - ((1 / 2 : ℝ) * F + Φ) * hdDensRHS F d Φ Ψ K qd n =
      hdDensSubA F Φ K * n ^ 2 + hdDensSubB F d Φ Ψ qd * n + hdDensSubC F d K qd := by
  rw [hdFreqRHS_apply, hdDensRHS_apply, hdDensSubA_apply, hdDensSubB_apply, hdDensSubC_apply]
  field_simp [hK]
  ring

/-- The density-subnullcline quadratic leading coefficient `hdDensSubA` is strictly positive. -/
theorem hdDensSubA_pos {F Φ K : ℝ} (hF : 0 < F) (hK : 0 < K) (hΦ : 0 ≤ Φ) :
    0 < hdDensSubA F Φ K := by
  have hFΦ : 0 < (1 / 2 : ℝ) * F + Φ := by linarith
  rw [hdDensSubA_apply]
  positivity

/-- The density-subnullcline constant term `hdDensSubC` is strictly negative on `q_d ∈ (0, 1)`
when `0 < d ≤ F` and `0 < K`. -/
theorem hdDensSubC_neg {F d K qd : ℝ} (hd : 0 < d) (hdF : d ≤ F) (hK : 0 < K)
    (hqd : qd ∈ Set.Ioo 0 1) :
    hdDensSubC F d K qd < 0 := by
  rw [hdDensSubC_apply]
  have hq0 : 0 < qd := hqd.1
  have hq1 : 0 < 1 - qd := sub_pos.mpr hqd.2
  have hneg : (1 - qd) * d - F < 0 := by nlinarith
  rw [show (1 / 2 : ℝ) * qd * (1 - qd) ^ 2 * d * K * ((1 - qd) * d - F) =
      -((1 / 2 : ℝ) * qd * (1 - qd) ^ 2 * d * K * (F - (1 - qd) * d)) by ring, neg_lt_zero]
  have hpos : 0 < F - (1 - qd) * d := by linarith
  positivity

/-- The density-subnullcline discriminant `B_n^2 - 4 A_n C_n` is strictly positive on
`q_d ∈ (0, 1)` when `0 < d ≤ F`, `0 < K`, `0 ≤ Φ`. -/
theorem hdDensSubDisc_pos {F d Φ Ψ K qd : ℝ} (hd : 0 < d) (hdF : d ≤ F) (hK : 0 < K)
    (hΦ : 0 ≤ Φ) (hqd : qd ∈ Set.Ioo 0 1) :
    0 < hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd := by
  have ha : 0 < hdDensSubA F Φ K := hdDensSubA_pos (lt_of_lt_of_le hd hdF) hK hΦ
  have hc : hdDensSubC F d K qd < 0 := hdDensSubC_neg hd hdF hK hqd
  have hprod : 0 < -4 * hdDensSubA F Φ K * hdDensSubC F d K qd := by nlinarith
  have hsq : 0 ≤ hdDensSubB F d Φ Ψ qd ^ 2 := sq_nonneg _
  linarith

/-- The density subnullcline `hdDensSubnullcline` solves the Appendix 4 quadratic. -/
theorem hdDensSubnullcline_solves_quadratic {F d Φ Ψ K qd : ℝ} (ha : hdDensSubA F Φ K ≠ 0)
    (hdisc : 0 ≤ hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd) :
    hdDensSubA F Φ K * hdDensSubnullcline F d Φ Ψ K qd ^ 2 +
      hdDensSubB F d Φ Ψ qd * hdDensSubnullcline F d Φ Ψ K qd +
      hdDensSubC F d K qd = 0 := by
  rw [hdDensSubnullcline_apply]
  exact quadratic_root_plus_eq_zero ha hdisc

/-- The density subnullcline `hdDensSubnullcline` is strictly positive on `q_d ∈ (0, 1)` when
`0 < d ≤ F`, `0 < K`, `0 ≤ Φ`. -/
theorem hdDensSubnullcline_pos {F d Φ Ψ K qd : ℝ} (hd : 0 < d) (hdF : d ≤ F) (hK : 0 < K)
    (hΦ : 0 ≤ Φ) (hqd : qd ∈ Set.Ioo 0 1) :
    0 < hdDensSubnullcline F d Φ Ψ K qd := by
  have ha : 0 < hdDensSubA F Φ K := hdDensSubA_pos (lt_of_lt_of_le hd hdF) hK hΦ
  have hc : hdDensSubC F d K qd < 0 := hdDensSubC_neg hd hdF hK hqd
  have hlt : hdDensSubB F d Φ Ψ qd ^ 2 <
      hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd := by
    nlinarith
  have habs : |hdDensSubB F d Φ Ψ qd| <
      Real.sqrt (hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hnum : 0 < -hdDensSubB F d Φ Ψ qd +
      Real.sqrt (hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd) := by
    linarith [le_abs_self (hdDensSubB F d Φ Ψ qd)]
  rw [hdDensSubnullcline_apply]
  exact div_pos hnum (by linarith)

/-- Along the density subnullcline `n = hdDensSubnullcline F d Φ Ψ K qd`, the flow slope
`g / f` matches the Appendix 4 reciprocal slope `((0.5 F + Φ) / ((1 - qd) d K))`. -/
theorem hdDensSubnullcline_slope_eq {F d Φ Ψ K qd : ℝ} (hd : d ≠ 0) (hK : K ≠ 0) (hq1 : qd ≠ 1)
    (hdisc : 0 ≤ hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd)
    (hf : hdDensRHS F d Φ Ψ K qd (hdDensSubnullcline F d Φ Ψ K qd) ≠ 0) :
    hdFreqRHS F d K qd (hdDensSubnullcline F d Φ Ψ K qd) /
        hdDensRHS F d Φ Ψ K qd (hdDensSubnullcline F d Φ Ψ K qd) =
      ((1 / 2 : ℝ) * F + Φ) / ((1 - qd) * d * K) := by
  have ha : hdDensSubA F Φ K ≠ 0 := by
    intro ha0
    apply hf
    have hn0 : hdDensSubnullcline F d Φ Ψ K qd = 0 := by
      rw [hdDensSubnullcline_apply, ha0]
      simp
    rw [hn0, hdDensRHS_apply, zero_mul]
  have hquad := hdDensSubnullcline_solves_quadratic ha hdisc
  rw [← hdDensSub_quadratic_eq hK] at hquad
  have h1q : 1 - qd ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hden : (1 - qd) * d * K ≠ 0 := mul_ne_zero (mul_ne_zero h1q hd) hK
  have hmul : (1 - qd) * d * K * hdFreqRHS F d K qd (hdDensSubnullcline F d Φ Ψ K qd) =
      ((1 / 2 : ℝ) * F + Φ) * hdDensRHS F d Φ Ψ K qd (hdDensSubnullcline F d Φ Ψ K qd) := by
    linarith
  exact (div_eq_div_iff hf hden).mpr (by linarith)

/-- `(qd, hdDensSubnullcline ... qd)` satisfies `IsRelativeIsocline` relative to
`hdDensNullcline F d Φ Ψ K` whenever `hdFreqRHS ≠ 0`. -/
theorem hdDensSubnullcline_isRelativeIsocline {F d Φ Ψ K qd : ℝ}
    (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0) (hK : K ≠ 0)
    (hdisc : 0 ≤ hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd)
    (hg : hdFreqRHS F d K qd (hdDensSubnullcline F d Φ Ψ K qd) ≠ 0) :
    IsRelativeIsocline (fun p ↦ hdFreqRHS F d K p.1 p.2)
      (fun p ↦ hdDensRHS F d Φ Ψ K p.1 p.2) (hdDensNullcline F d Φ Ψ K)
      (qd, hdDensSubnullcline F d Φ Ψ K qd) := by
  rw [isRelativeIsocline_iff]
  refine ⟨(hasDerivAt_hdDensNullcline F d Φ Ψ K qd).differentiableAt, hg, ?_⟩
  dsimp only
  have ha : hdDensSubA F Φ K ≠ 0 := by
    rw [hdDensSubA_apply]
    exact div_ne_zero (pow_ne_zero 2 hFΦ) hK
  have hquad := hdDensSubnullcline_solves_quadratic ha hdisc
  rw [← hdDensSub_quadratic_eq hK] at hquad
  have hmul : ((1 / 2 : ℝ) * F + Φ) * hdDensRHS F d Φ Ψ K qd (hdDensSubnullcline F d Φ Ψ K qd) =
      (1 - qd) * d * K * hdFreqRHS F d K qd (hdDensSubnullcline F d Φ Ψ K qd) := by
    linarith
  rw [(hasDerivAt_hdDensNullcline F d Φ Ψ K qd).deriv]
  exact (div_eq_div_iff hg hFΦ).mpr (by linarith)

/-! ### 3. Subnullcline Intersection (`\eqref{SubInter}`) -/

/-- For `0 < F` and `0 ≤ Φ < F / 2`, the subnullcline intersection frequency
`hdSubInterFreq F Φ = 0.5 - Φ / F` lies in the open unit interval `(0, 1)`. -/
theorem hdSubInterFreq_mem_Ioo {F Φ : ℝ} (hF : 0 < F) (hΦ0 : 0 ≤ Φ) (hΦ1 : Φ < F / 2) :
    hdSubInterFreq F Φ ∈ Set.Ioo 0 1 := by
  rw [hdSubInterFreq_apply]
  have hΦF0 : 0 ≤ Φ / F := div_nonneg hΦ0 hF.le
  have hΦF1 : Φ / F < 1 / 2 := (div_lt_iff₀ hF).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Nullcline slope equality `F / (d * K) = (0.5 F + Φ) / ((1 - q_d) d K)` holds iff
`q_d = hdSubInterFreq F Φ` (`\eqref{SubInter}`). -/
theorem hdNullclineSlopes_eq_iff {F d Φ K qd : ℝ} (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0)
    (hq1 : qd ≠ 1) :
    F / (d * K) = ((1 / 2 : ℝ) * F + Φ) / ((1 - qd) * d * K) ↔ qd = hdSubInterFreq F Φ := by
  have hdK : d * K ≠ 0 := mul_ne_zero hd hK
  have h1q : 1 - qd ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hden : (1 - qd) * d * K ≠ 0 := mul_ne_zero (mul_ne_zero h1q hd) hK
  rw [div_eq_div_iff hdK hden, hdSubInterFreq_apply]
  constructor
  · intro heq
    have hmul : F * (1 - qd) = (1 / 2 : ℝ) * F + Φ := by
      have hcancel : (F * (1 - qd)) * (d * K) = ((1 / 2 : ℝ) * F + Φ) * (d * K) := by
        linarith
      exact mul_right_cancel₀ hdK hcancel
    have h1q' : 1 - qd = ((1 / 2 : ℝ) * F + Φ) / F := (eq_div_iff hF).mpr (by linarith)
    have h1q'' : 1 - qd = 1 / 2 + Φ / F := by
      rw [h1q', add_div, mul_div_cancel_right₀ _ hF]
    linarith
  · intro heq
    rw [heq]
    field_simp [hF]
    ring

private lemma hdSub_coeffs_proportional_at_inter {F d Φ Ψ K : ℝ}
    (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0) :
    let qd := hdSubInterFreq F Φ
    let c := (1 - qd) * d * K
    hdDensSubA F Φ K = -c * hdFreqSubA F d Φ K ∧
      hdDensSubB F d Φ Ψ qd = -c * hdFreqSubB F d Φ Ψ K qd ∧
      hdDensSubC F d K qd = -c * hdFreqSubC F d qd := by
  intro qd c
  dsimp only [c, qd]
  rw [hdSubInterFreq_apply, hdDensSubA_apply, hdFreqSubA_apply, hdDensSubB_apply,
    hdFreqSubB_apply, hdDensSubC_apply, hdFreqSubC_apply]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hF, hd, hK]
    ring
  · field_simp [hF, hd, hK]
    ring
  · ring

/-- At `q_d = hdSubInterFreq F Φ`, the Appendix 4 density-subnullcline quadratic is
`-(1 - q_d) d K` times the Appendix 3 frequency-subnullcline quadratic. -/
theorem hdSub_quadratics_proportional_at_inter {F d Φ Ψ K n : ℝ}
    (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0) :
    let qd := hdSubInterFreq F Φ
    hdDensSubA F Φ K * n ^ 2 + hdDensSubB F d Φ Ψ qd * n + hdDensSubC F d K qd =
      -((1 - qd) * d * K) *
        (hdFreqSubA F d Φ K * n ^ 2 + hdFreqSubB F d Φ Ψ K qd * n + hdFreqSubC F d qd) := by
  intro qd
  obtain ⟨hA, hB, hC⟩ := hdSub_coeffs_proportional_at_inter (Ψ := Ψ) hF hd hK
  dsimp only [qd]
  rw [hA, hB, hC]
  ring

/-- At the subnullcline intersection frequency `hdSubInterFreq F Φ`, the repaired positive branch
`hdFreqSubnullclinePos` agrees identically with `hdDensSubnullcline`. -/
theorem hdFreqSubnullclinePos_eq_hdDensSubnullcline_at_inter {F d Φ Ψ K : ℝ}
    (hF : 0 < F) (hd : 0 < d) (hK : 0 < K) (hFΦ : 0 < (1 / 2 : ℝ) * F + Φ) :
    hdFreqSubnullclinePos F d Φ Ψ K (hdSubInterFreq F Φ) =
      hdDensSubnullcline F d Φ Ψ K (hdSubInterFreq F Φ) := by
  let qd := hdSubInterFreq F Φ
  let c := (1 - qd) * d * K
  have h1q : 0 < 1 - qd := by
    rw [show 1 - qd = ((1 / 2 : ℝ) * F + Φ) / F by
      dsimp only [qd]; rw [hdSubInterFreq_apply]; field_simp [hF.ne']; ring]
    exact div_pos hFΦ hF
  have hc : 0 < c := by positivity
  have ha : hdFreqSubA F d Φ K ≠ 0 := by
    rw [hdFreqSubA_apply]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hFΦ.ne') hF.ne')
      (mul_ne_zero hd.ne' (pow_ne_zero 2 hK.ne'))
  obtain ⟨hA, hB, hC⟩ := hdSub_coeffs_proportional_at_inter (Ψ := Ψ) hF.ne' hd.ne' hK.ne'
  change hdDensSubA F Φ K = -c * hdFreqSubA F d Φ K at hA
  change hdDensSubB F d Φ Ψ qd = -c * hdFreqSubB F d Φ Ψ K qd at hB
  change hdDensSubC F d K qd = -c * hdFreqSubC F d qd at hC
  have hdisc_eq :
      hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd =
        c ^ 2 * (hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd) := by
    rw [hA, hB, hC]
    ring
  have hsqrt :
      Real.sqrt (hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd) =
        c * Real.sqrt
          (hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd) := by
    rw [hdisc_eq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hdFreqSubnullclinePos_apply, hdDensSubnullcline_apply]
  change (-hdFreqSubB F d Φ Ψ K qd -
      Real.sqrt (hdFreqSubB F d Φ Ψ K qd ^ 2 - 4 * hdFreqSubA F d Φ K * hdFreqSubC F d qd)) /
      (2 * hdFreqSubA F d Φ K) =
    (-hdDensSubB F d Φ Ψ qd +
      Real.sqrt (hdDensSubB F d Φ Ψ qd ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K qd)) /
      (2 * hdDensSubA F Φ K)
  rw [hsqrt, hA, hB]
  field_simp [hc.ne', ha]
  ring

/-- The paper's `+ √` branch `hdFreqSubnullclinePaper` fails to match `hdDensSubnullcline` at
`hdSubInterFreq F Φ`. -/
theorem hdFreqSubnullclinePaper_ne_hdDensSubnullcline_at_inter {F d Φ Ψ K : ℝ}
    (hd : 0 < d) (hdF : d ≤ F) (hK : 0 < K) (hΦ0 : 0 ≤ Φ) (hΦ1 : Φ < F / 2) :
    hdFreqSubnullclinePaper F d Φ Ψ K (hdSubInterFreq F Φ) ≠
      hdDensSubnullcline F d Φ Ψ K (hdSubInterFreq F Φ) := by
  have hF : 0 < F := lt_of_lt_of_le hd hdF
  have hmem : hdSubInterFreq F Φ ∈ Set.Ioo 0 1 := hdSubInterFreq_mem_Ioo hF hΦ0 hΦ1
  have hneg : hdFreqSubnullclinePaper F d Φ Ψ K (hdSubInterFreq F Φ) < 0 :=
    hdFreqSubnullclinePaper_neg hd hdF hK hΦ0 hmem
  have hpos : 0 < hdDensSubnullcline F d Φ Ψ K (hdSubInterFreq F Φ) :=
    hdDensSubnullcline_pos hd hdF hK hΦ0 hmem
  linarith

/-! ### 4. Velocities, Ghost Attractors, Channel Width, and Seasonal Forcing -/

/-- Exact velocity ratio `V_q / V_n = |F / (d * K)|` at the subnullcline intersection
`(\breve{q}_d, \mathcal{S}^\varepsilon_n(\breve{q}_d))`. -/
theorem hdSubInter_velocity_ratio {F d Φ Ψ K : ℝ}
    (hF : F ≠ 0) (hd : d ≠ 0) (hK : K ≠ 0) (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0)
    (hdisc : 0 ≤ hdDensSubB F d Φ Ψ (hdSubInterFreq F Φ) ^ 2 -
      4 * hdDensSubA F Φ K * hdDensSubC F d K (hdSubInterFreq F Φ))
    (hf : hdDensRHS F d Φ Ψ K (hdSubInterFreq F Φ)
      (hdDensSubnullcline F d Φ Ψ K (hdSubInterFreq F Φ)) ≠ 0) :
    |hdFreqRHS F d K (hdSubInterFreq F Φ)
        (hdDensSubnullcline F d Φ Ψ K (hdSubInterFreq F Φ))| /
      |hdDensRHS F d Φ Ψ K (hdSubInterFreq F Φ)
        (hdDensSubnullcline F d Φ Ψ K (hdSubInterFreq F Φ))| =
      |F / (d * K)| := by
  set q := hdSubInterFreq F Φ
  have hq1 : q ≠ 1 := by
    intro h
    have h1q : 1 - q = ((1 / 2 : ℝ) * F + Φ) / F := by
      dsimp only [q]
      rw [hdSubInterFreq_apply]
      field_simp [hF]
      ring
    rw [h, sub_self] at h1q
    exact hFΦ ((div_eq_zero_iff.mp h1q.symm).resolve_right hF)
  have hslope := hdDensSubnullcline_slope_eq hd hK hq1 hdisc hf
  have heq : ((1 / 2 : ℝ) * F + Φ) / ((1 - q) * d * K) = F / (d * K) :=
    ((hdNullclineSlopes_eq_iff hF hd hK hq1).mpr rfl).symm
  rw [← abs_div, hslope, heq]

/-- Total phase-space speed `V = √(V_q^2 + V_n^2)` at the subnullcline intersection equals
`|f| * √((F / (d * K))^2 + 1)`. -/
theorem hdSubInter_totalVelocity_sq {F d Φ Ψ K : ℝ}
    (hd : 0 < d) (hdF : d ≤ F) (hK : 0 < K) (hΦ0 : 0 ≤ Φ) (hΦ1 : Φ < F / 2)
    (hf : hdDensRHS F d Φ Ψ K (hdSubInterFreq F Φ)
      (hdDensSubnullcline F d Φ Ψ K (hdSubInterFreq F Φ)) ≠ 0) :
    let q := hdSubInterFreq F Φ
    let n := hdDensSubnullcline F d Φ Ψ K q
    Real.sqrt (hdFreqRHS F d K q n ^ 2 + hdDensRHS F d Φ Ψ K q n ^ 2) =
      |hdDensRHS F d Φ Ψ K q n| * Real.sqrt ((F / (d * K)) ^ 2 + 1) := by
  intro q n
  have hF : 0 < F := lt_of_lt_of_le hd hdF
  have hFΦ : 0 < (1 / 2 : ℝ) * F + Φ := by linarith
  have hmem : q ∈ Set.Ioo 0 1 := hdSubInterFreq_mem_Ioo hF hΦ0 hΦ1
  have hdisc : 0 ≤ hdDensSubB F d Φ Ψ q ^ 2 - 4 * hdDensSubA F Φ K * hdDensSubC F d K q :=
    (hdDensSubDisc_pos hd hdF hK hΦ0 hmem).le
  have hslope := hdDensSubnullcline_slope_eq hd.ne' hK.ne' hmem.2.ne hdisc hf
  have heq : ((1 / 2 : ℝ) * F + Φ) / ((1 - q) * d * K) = F / (d * K) :=
    ((hdNullclineSlopes_eq_iff hF.ne' hd.ne' hK.ne' hmem.2.ne).mpr rfl).symm
  have hg : hdFreqRHS F d K q n = (F / (d * K)) * hdDensRHS F d Φ Ψ K q n := by
    rw [← heq, ← hslope]
    exact (div_mul_cancel₀ _ hf).symm
  rw [hg, show ((F / (d * K)) * hdDensRHS F d Φ Ψ K q n) ^ 2 + hdDensRHS F d Φ Ψ K q n ^ 2 =
      hdDensRHS F d Φ Ψ K q n ^ 2 * ((F / (d * K)) ^ 2 + 1) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Exact saddle-node ghost-attractor threshold: `hdDiscriminant F d Φ Ψ < 0` holds iff
`Ψ > d * (Φ + 0.5 F)^2 / (2 F^2)` (when `F > 0`, `d > 0`). -/
theorem hdDiscriminant_lt_zero_iff_gt_crit {F d Φ Ψ : ℝ} (hF : 0 < F) (hd : 0 < d) :
    hdDiscriminant F d Φ Ψ < 0 ↔ d * (Φ + (1 / 2 : ℝ) * F) ^ 2 / (2 * F ^ 2) < Ψ := by
  rw [hdDiscriminant_eq_expanded, sub_lt_zero]
  have hpos : 0 < 2 * F ^ 2 / d := by positivity
  rw [show 2 * F ^ 2 * Ψ / d = (2 * F ^ 2 / d) * Ψ by ring]
  constructor
  · intro h
    calc d * (Φ + (1 / 2 : ℝ) * F) ^ 2 / (2 * F ^ 2)
        = (Φ + (1 / 2 : ℝ) * F) ^ 2 / (2 * F ^ 2 / d) := by field_simp [hF.ne', hd.ne']
      _ < Ψ := (div_lt_iff₀' hpos).mpr h
  · intro h
    calc (Φ + (1 / 2 : ℝ) * F) ^ 2
        = (2 * F ^ 2 / d) * (d * (Φ + (1 / 2 : ℝ) * F) ^ 2 / (2 * F ^ 2)) := by
          field_simp [hF.ne', hd.ne']
      _ < (2 * F ^ 2 / d) * Ψ := mul_lt_mul_of_pos_left h hpos

/-- Ghost-attractor parameter check for Section 4.1 Figures 6–8
(`F = 1, d = 1, Φ = 0, Ψ = 0.126`): `hdDiscriminant < 0`, so no real interior rest points
exist. -/
theorem hdDiscriminant_ghost_attractor_example :
    hdDiscriminant 1 1 0 (126 / 1000) < 0 := by
  rw [hdDiscriminant_lt_zero_iff_gt_crit (by norm_num) (by norm_num)]
  norm_num

/-- Increasing the background mortality `Ψ` strictly decreases the positive density nullcline
`hdDensNullcline`, widening the nullcline channel (Appendix 5). -/
theorem hdDensNullcline_strictAnti_in_Psi {F d Φ K qd Ψ₁ Ψ₂ : ℝ}
    (hFΦ : 0 < (1 / 2 : ℝ) * F + Φ) (hK : 0 < K) (hΨ : Ψ₁ < Ψ₂) :
    hdDensNullcline F d Φ Ψ₂ K qd < hdDensNullcline F d Φ Ψ₁ K qd := by
  rw [hdDensNullcline_apply, hdDensNullcline_apply, ← sub_pos,
    show (1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ₁) / ((1 / 2 : ℝ) * F + Φ)) * K -
        (1 - ((1 - qd) ^ 2 * ((1 / 2 : ℝ) * d) + Ψ₂) / ((1 / 2 : ℝ) * F + Φ)) * K =
      (Ψ₂ - Ψ₁) * K / ((1 / 2 : ℝ) * F + Φ) by ring]
  have hdiff : 0 < Ψ₂ - Ψ₁ := sub_pos.mpr hΨ
  positivity

/-- Zero locus of the seasonally forced density right-hand side (`\eqref{prey}`) at time `t`. -/
theorem hdSeasonalDensRHS_eq_zero_iff {F d Φ Ψ K α θ t qd n : ℝ}
    (hFΦ : (1 / 2 : ℝ) * F + Φ ≠ 0) (hK : K ≠ 0) :
    hdSeasonalDensRHS F d Φ Ψ K α θ t qd n = 0 ↔
      n = 0 ∨ n = hdSeasonalDensNullcline F d Φ Ψ K α θ t qd := by
  have hrhs : hdSeasonalDensRHS F d Φ Ψ K α θ t qd n =
      hdDensRHS F d Φ (Ψ + hdSeasonalMortality α θ t) K qd n := by
    rw [hdSeasonalDensRHS_apply, hdDensRHS_apply]
    ring
  rw [hrhs, hdSeasonalDensNullcline_def]
  exact hdDensRHS_eq_zero_iff hFΦ hK

/-- Marginal channel bounds for the instantaneous seasonal density nullcline (`\eqref{prey}`):
for `α ≥ 0`, `hdSeasonalDensNullcline` oscillates between the `Ψ + 2 α` and `Ψ` density
nullclines. -/
theorem hdSeasonalDensNullcline_bounds {F d Φ Ψ K α θ : ℝ}
    (hα : 0 ≤ α) (hFΦ : 0 < (1 / 2 : ℝ) * F + Φ) (hK : 0 < K) (t qd : ℝ) :
    hdDensNullcline F d Φ (Ψ + 2 * α) K qd ≤ hdSeasonalDensNullcline F d Φ Ψ K α θ t qd ∧
      hdSeasonalDensNullcline F d Φ Ψ K α θ t qd ≤ hdDensNullcline F d Φ Ψ K qd := by
  have hs1 : -1 ≤ Real.sin (2 * Real.pi / θ * t) := Real.neg_one_le_sin _
  have hs2 : Real.sin (2 * Real.pi / θ * t) ≤ 1 := Real.sin_le_one _
  have hm0 : 0 ≤ hdSeasonalMortality α θ t := by
    rw [hdSeasonalMortality_apply]
    exact mul_nonneg hα (by linarith)
  have hm2 : hdSeasonalMortality α θ t ≤ 2 * α := by
    rw [hdSeasonalMortality_apply]
    nlinarith
  have hanti : ∀ {a b : ℝ}, a ≤ b → hdDensNullcline F d Φ b K qd ≤ hdDensNullcline F d Φ a K qd :=
    fun {a b} hab ↦ by
      rcases lt_or_eq_of_le hab with hlt | rfl
      · exact (hdDensNullcline_strictAnti_in_Psi hFΦ hK hlt).le
      · exact le_rfl
  rw [hdSeasonalDensNullcline_def]
  exact ⟨hanti (by linarith), hanti (by linarith)⟩

/-- Section 4.2 cyclic nullcline disconnection (`fig:FigureRes`, `fig:FigureLT`): for both
seasonal parameter sets `(F, d, Φ, Ψ, α) = (1, 1, 0, 0.065, 0.05)` and `(1, 1, 0, 0.095, 0.03)`,
the rest-point discriminant is strictly positive at minimum seasonal mortality `Ψ` (two
interior equilibria exist) and strictly negative at maximum seasonal mortality `Ψ + 2 α`
(the nullclines disconnect and rest points temporarily vanish). -/
theorem hdSeasonal_cyclic_disconnection_examples :
    (0 < hdDiscriminant 1 1 0 (65 / 1000) ∧
      hdDiscriminant 1 1 0 (65 / 1000 + 2 * (5 / 100)) < 0) ∧
    (0 < hdDiscriminant 1 1 0 (95 / 1000) ∧
      hdDiscriminant 1 1 0 (95 / 1000 + 2 * (3 / 100)) < 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [hdDiscriminant_apply] <;> norm_num

/-- Joint interior non-vacuity witness at `(F, d, Φ, Ψ, K) = (1, 1, 1 / 10, 4 / 25, 100)`,
simultaneously inhabiting positive discriminant, both rest points in `(0, 1) × (0, ∞)`,
interior intersection frequency `hdSubInterFreq`, positive repaired subnullcline, agreement with
`hdDensSubnullcline`, negative paper `+ √` root, and nonvanishing flow at `hdSubInterFreq`. -/
theorem hdModel_joint_nonvacuity_witness :
    let qI := hdSubInterFreq 1 (1 / 10)
    let nI := hdDensSubnullcline 1 1 (1 / 10) (4 / 25) 100 qI
    0 < hdDiscriminant 1 1 (1 / 10) (4 / 25) ∧
      0 < hdRestFreqMinus 1 1 (1 / 10) (4 / 25) ∧
      hdRestFreqMinus 1 1 (1 / 10) (4 / 25) < hdRestFreqPlus 1 1 (1 / 10) (4 / 25) ∧
      hdRestFreqPlus 1 1 (1 / 10) (4 / 25) < 1 ∧
      0 < hdRestDensMinus 1 1 (1 / 10) (4 / 25) 100 ∧
      0 < hdRestDensPlus 1 1 (1 / 10) (4 / 25) 100 ∧
      qI ∈ Set.Ioo 0 1 ∧
      0 < hdFreqSubnullclinePos 1 1 (1 / 10) (4 / 25) 100 qI ∧
      hdFreqSubnullclinePos 1 1 (1 / 10) (4 / 25) 100 qI = nI ∧
      hdFreqSubnullclinePaper 1 1 (1 / 10) (4 / 25) 100 qI < 0 ∧
      hdDensRHS 1 1 (1 / 10) (4 / 25) 100 qI nI ≠ 0 ∧
      hdFreqRHS 1 1 100 qI nI ≠ 0 := by
  intro qI nI
  have hdisc : hdDiscriminant 1 1 (1 / 10) (4 / 25) = (1 / 5 : ℝ) ^ 2 := by
    rw [hdDiscriminant_apply]
    norm_num
  have hsqrt : Real.sqrt (hdDiscriminant 1 1 (1 / 10) (4 / 25)) = 1 / 5 := by
    rw [hdisc, Real.sqrt_sq (by norm_num)]
  have hqm : hdRestFreqMinus 1 1 (1 / 10) (4 / 25) = 1 / 5 := by
    rw [hdRestFreqMinus_apply, hsqrt]
    norm_num
  have hqp : hdRestFreqPlus 1 1 (1 / 10) (4 / 25) = 3 / 5 := by
    rw [hdRestFreqPlus_apply, hsqrt]
    norm_num
  have hnm : hdRestDensMinus 1 1 (1 / 10) (4 / 25) 100 = 20 := by
    rw [hdRestDensMinus_apply, hqm, hdDensNullcline_apply]
    norm_num
  have hnp : hdRestDensPlus 1 1 (1 / 10) (4 / 25) 100 = 60 := by
    rw [hdRestDensPlus_apply, hqp, hdDensNullcline_apply]
    norm_num
  have hmem : qI ∈ Set.Ioo 0 1 :=
    hdSubInterFreq_mem_Ioo (by norm_num) (by norm_num) (by norm_num)
  have heq : hdFreqSubnullclinePos 1 1 (1 / 10) (4 / 25) 100 qI = nI :=
    hdFreqSubnullclinePos_eq_hdDensSubnullcline_at_inter
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnpos : 0 < nI :=
    hdDensSubnullcline_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmem
  have hf_ne : hdDensRHS 1 1 (1 / 10) (4 / 25) 100 qI nI ≠ 0 := by
    intro hf0
    have hq_quad : hdDensSubA 1 (1 / 10) 100 * nI ^ 2 +
        hdDensSubB 1 1 (1 / 10) (4 / 25) qI * nI + hdDensSubC 1 1 100 qI = 0 :=
      hdDensSubnullcline_solves_quadratic
        (hdDensSubA_pos (by norm_num) (by norm_num) (by norm_num)).ne'
        (hdDensSubDisc_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmem).le
    rw [← hdDensSub_quadratic_eq (by norm_num), hf0, mul_zero, sub_zero] at hq_quad
    have h1q : 1 - qI ≠ 0 := sub_ne_zero.mpr hmem.2.ne.symm
    have hg0 : hdFreqRHS 1 1 100 qI nI = 0 := by
      rcases mul_eq_zero.mp hq_quad with h0 | hg
      · exfalso
        have : (1 - qI) * 1 * 100 ≠ 0 := mul_ne_zero (mul_ne_zero h1q one_ne_zero) (by norm_num)
        exact this h0
      · exact hg
    have hn_null : nI = hdDensNullcline 1 1 (1 / 10) (4 / 25) 100 qI :=
      ((hdDensRHS_eq_zero_iff (by norm_num) (by norm_num)).mp hf0).resolve_left hnpos.ne'
    have hq_null : qI = hdFreqNullcline 1 1 100 nI :=
      (((hdFreqRHS_eq_zero_iff (by norm_num)).mp hg0).resolve_left
        hmem.1.ne').resolve_left hmem.2.ne
    have hinter :
        hdFreqNullcline 1 1 100 (hdDensNullcline 1 1 (1 / 10) (4 / 25) 100 qI) = qI := by
      rw [← hn_null, ← hq_null]
    rw [hdNullcline_inter_iff_quadratic (by norm_num) (by norm_num) (by norm_num)] at hinter
    dsimp only [qI] at hinter
    rw [hdSubInterFreq_apply] at hinter
    norm_num at hinter
  have hg_ne : hdFreqRHS 1 1 100 qI nI ≠ 0 := by
    intro hg0
    have hslope := hdDensSubnullcline_slope_eq (by norm_num) (by norm_num) hmem.2.ne
      (hdDensSubDisc_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmem).le hf_ne
    rw [hg0, zero_div] at hslope
    dsimp only [qI] at hslope
    rw [hdSubInterFreq_apply] at hslope
    norm_num at hslope
  refine ⟨by rw [hdisc]; norm_num, by rw [hqm]; norm_num, by rw [hqm, hqp]; norm_num,
    by rw [hqp]; norm_num, by rw [hnm]; norm_num, by rw [hnp]; norm_num, hmem,
    by rw [heq]; exact hnpos, heq,
    hdFreqSubnullclinePaper_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmem,
    hf_ne, hg_ne⟩

end Papers.arxiv_2606_07372
