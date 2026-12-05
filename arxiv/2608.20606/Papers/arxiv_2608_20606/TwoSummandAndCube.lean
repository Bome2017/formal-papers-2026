module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sharp Two-Summand Estimate, Partial Correlation, and Bernstein Cube Inequality

This module formalizes the foundational analytic and algebraic estimates from Eren Ercan,
"Ptolemaic negative type and the values q(6) and q(7)" (`arXiv:2608.20606`):

## Main declarations
- `hq`, `qstar`, `kappaQ`, `lambdaQ`, `etaQ`: defect constants and normalized convexity defect.
- `two_summand_ineq`, `two_summand_eq_of_eq`, `two_summand_eq_iff`: sharp two-summand power
  inequality and equality characterization for exponents `1 ≤ q ≤ 2`.
- `schoenbergEntry`, `schurEntry`, `partialCorr`, `heronPoly`, `schurEntry_pos_of_lt_two`:
  Schoenberg matrix entries, Schur complements, partial correlations, Heron polynomial, and strict
  positivity of diagonal Schur entries for `0 < q < 2` on distinct points of a metric space.
- `cubeAx`, `cubeAy`, `cubeP`, `cubeQ`, `cubeHx`, `cubeHy`, `cubeN`, `cubeDelta`: the
  six-variable Bernstein cube polynomials.
- `three_le_cubeHx`, `three_le_cubeHy`, `cubeN_nonneg`, `cubeDelta_nonneg`, `cube_corr_bounds`:
  exact positivity bounds on `[0, 1]^6`.
- `cube_equality_lt_one`, `cube_equality_one`: classification of the zero faces of `cubeDelta`.

## Source correspondence
- `hq`, `etaQ`, `two_summand_ineq`, `two_summand_eq_iff`:
  `lem:two-summand` and `\eqref{eq:eta-global}`.
- `schoenbergEntry`, `schurEntry`, `partialCorr`: `def:section-correlation`.
- `kappaQ`, `lambdaQ`: `\eqref{eq:kappa-lambda}`.
- `heronPoly`: `\eqref{eq:heron-polynomial}`.
- `cubeAx`–`cubeDelta`, `three_le_cubeHx`–`cube_corr_bounds`: `\eqref{eq:Ax}`–`\eqref{eq:Delta}`
  and `thm:cube`.
- `cube_equality_lt_one`, `cube_equality_one`: `cor:cube-equality`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Constants and defect function -/

/-- The sharp two-summand defect coefficient `h_q = 2^q - 2`. -/
noncomputable def hq (q : ℝ) : ℝ := 2 ^ q - 2

theorem hq_def (q : ℝ) : hq q = 2 ^ q - 2 := by rfl

/-- The six-point Ptolemaic negative-type threshold exponent `q_* = log_2(9/4)`. -/
noncomputable def qstar : ℝ := Real.logb 2 (9 / 4)

theorem qstar_def : qstar = Real.logb 2 (9 / 4) := by rfl

/-- The lower partial-correlation bound `κ_q = (2^{q+1} - 3) / 3`. -/
noncomputable def kappaQ (q : ℝ) : ℝ := (2 ^ (q + 1) - 3) / 3

theorem kappaQ_def (q : ℝ) : kappaQ q = (2 ^ (q + 1) - 3) / 3 := by rfl

/-- The upper partial-correlation bound `λ_q = h_q^2 / (4 - h_q^2)`. -/
noncomputable def lambdaQ (q : ℝ) : ℝ := hq q ^ 2 / (4 - hq q ^ 2)

theorem lambdaQ_def (q : ℝ) : lambdaQ q = hq q ^ 2 / (4 - hq q ^ 2) := by rfl

/-- The normalized convexity defect `η_q(t) = ((1 + t)^q - 1 - t^q) / t^{q/2}`. -/
noncomputable def etaQ (q t : ℝ) : ℝ := ((1 + t) ^ q - 1 - t ^ q) / t ^ (q / 2)

theorem etaQ_def (q t : ℝ) : etaQ q t = ((1 + t) ^ q - 1 - t ^ q) / t ^ (q / 2) := by rfl

@[simp]
theorem hq_one : hq 1 = 0 := by rw [hq_def]; norm_num

@[simp]
theorem hq_two : hq 2 = 2 := by rw [hq_def]; norm_num

@[simp]
theorem hq_qstar : hq qstar = 1 / 4 := by
  rw [hq_def, qstar_def, Real.rpow_logb (by positivity) (by norm_num) (by positivity)]
  norm_num

@[simp]
theorem hq_log2_three : hq (Real.logb 2 3) = 1 := by
  rw [hq_def, Real.rpow_logb (by positivity) (by norm_num) (by positivity)]
  norm_num

theorem kappaQ_eq_hq (q : ℝ) : kappaQ q = (1 + 2 * hq q) / 3 := by
  rw [kappaQ_def, hq_def, Real.rpow_add (by positivity), Real.rpow_one]
  ring

@[simp]
theorem kappaQ_one : kappaQ 1 = 1 / 3 := by rw [kappaQ_eq_hq, hq_one]; norm_num

@[simp]
theorem kappaQ_qstar : kappaQ qstar = 1 / 2 := by rw [kappaQ_eq_hq, hq_qstar]; norm_num

@[simp]
theorem kappaQ_log2_three : kappaQ (Real.logb 2 3) = 1 := by
  rw [kappaQ_eq_hq, hq_log2_three]; norm_num

@[simp]
theorem lambdaQ_one : lambdaQ 1 = 0 := by rw [lambdaQ_def, hq_one]; norm_num

@[simp]
theorem lambdaQ_qstar : lambdaQ qstar = 1 / 63 := by rw [lambdaQ_def, hq_qstar]; norm_num

@[simp]
theorem lambdaQ_log2_three : lambdaQ (Real.logb 2 3) = 1 / 3 := by
  rw [lambdaQ_def, hq_log2_three]; norm_num

theorem one_lt_qstar : 1 < qstar := by
  rw [qstar_def, ← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)

theorem qstar_lt_log2_three : qstar < Real.logb 2 3 := by
  rw [qstar_def]
  exact Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)

theorem log2_three_lt_two : Real.logb 2 3 < 2 := by
  have h : (2 : ℝ) = Real.logb 2 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  conv_rhs => rw [h]
  exact Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)

theorem hq_nonneg {q : ℝ} (hq1 : 1 ≤ q) : 0 ≤ hq q := by
  rw [hq_def]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq1
  norm_num at h; linarith

theorem hq_pos {q : ℝ} (hq1 : 1 < q) : 0 < hq q := by
  rw [hq_def]
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hq1
  norm_num at h; linarith

theorem hq_le_one {q : ℝ} (hq3 : q ≤ Real.logb 2 3) : hq q ≤ 1 := by
  rw [hq_def]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq3
  rw [Real.rpow_logb (by positivity) (by norm_num) (by positivity)] at h; linarith

theorem hq_lt_one {q : ℝ} (hq3 : q < Real.logb 2 3) : hq q < 1 := by
  rw [hq_def]
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hq3
  rw [Real.rpow_logb (by positivity) (by norm_num) (by positivity)] at h; linarith

theorem hq_le_two {q : ℝ} (hq2 : q ≤ 2) : hq q ≤ 2 := by
  rw [hq_def]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq2
  norm_num at h; linarith

theorem kappaQ_nonneg {q : ℝ} (hq1 : 1 ≤ q) : 0 ≤ kappaQ q := by
  rw [kappaQ_eq_hq]; linarith [hq_nonneg hq1]

theorem kappaQ_pos {q : ℝ} (hq1 : 1 ≤ q) : 0 < kappaQ q := by
  rw [kappaQ_eq_hq]; linarith [hq_nonneg hq1]

theorem kappaQ_le_one {q : ℝ} (hq3 : q ≤ Real.logb 2 3) : kappaQ q ≤ 1 := by
  rw [kappaQ_eq_hq]; linarith [hq_le_one hq3]

theorem lambdaQ_nonneg {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) : 0 ≤ lambdaQ q := by
  rw [lambdaQ_def]
  have h0 : 0 ≤ hq q := hq_nonneg hq1
  have h1 : hq q ≤ 1 := hq_le_one hq3
  exact div_nonneg (sq_nonneg _) (by nlinarith)

theorem lambdaQ_le_kappaQ {q : ℝ} (hq1 : 1 ≤ q) (hq3 : q ≤ Real.logb 2 3) :
    lambdaQ q ≤ kappaQ q := by
  rw [lambdaQ_def, kappaQ_eq_hq]
  have h0 : 0 ≤ hq q := hq_nonneg hq1
  have h1 : hq q ≤ 1 := hq_le_one hq3
  have hden : 0 < 4 - hq q ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hden (by norm_num)]
  nlinarith [sq_nonneg (hq q)]

@[simp]
theorem etaQ_at_one (q : ℝ) : etaQ q 1 = hq q := by
  rw [etaQ_def, hq_def]; norm_num; ring

theorem etaQ_one (t : ℝ) : etaQ 1 t = 0 := by rw [etaQ_def]; simp

theorem etaQ_two {t : ℝ} (ht : 0 < t) : etaQ 2 t = 2 := by
  rw [etaQ_def, show t ^ (2 / 2 : ℝ) = t by norm_num, Real.rpow_two, Real.rpow_two]
  have ht0 : t ≠ 0 := ht.ne'
  field_simp; ring

theorem etaQ_inv (q : ℝ) {t : ℝ} (ht : 0 < t) : etaQ q t⁻¹ = etaQ q t := by
  rw [etaQ_def, etaQ_def]
  have h1t : 1 + t⁻¹ = (1 + t) * t⁻¹ := by field_simp; ring
  have hp1 : (1 + t⁻¹) ^ q = (1 + t) ^ q * t ^ (-q) := by
    rw [h1t, Real.mul_rpow (by positivity) (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le]
  have hp2 : (t⁻¹) ^ q = t ^ (-q) := by rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  have hp3 : (t⁻¹) ^ (q / 2) = t ^ (-(q / 2)) := by
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  have hpow : t ^ q = t ^ (q / 2) * t ^ (q / 2) := by
    rw [← Real.rpow_add ht, show q / 2 + q / 2 = q by ring]
  have hnz : t ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [hp1, hp2, hp3, Real.rpow_neg ht.le, Real.rpow_neg ht.le, hpow]
  field_simp; ring

private lemma one_add_rpow_ge {q t : ℝ} (hq1 : 1 ≤ q) (ht : 0 ≤ t) :
    1 + t ^ q ≤ (1 + t) ^ q := by
  have h1 : 1 ≤ (1 + t) ^ (q - 1) :=
    Real.one_le_rpow (by linarith) (sub_nonneg.mpr hq1)
  have h2 : t ^ (q - 1) ≤ (1 + t) ^ (q - 1) :=
    Real.rpow_le_rpow ht (by linarith) (sub_nonneg.mpr hq1)
  have hmul : (1 + t) ^ q = (1 + t) * (1 + t) ^ (q - 1) := by
    rw [← Real.rpow_one_add' (by linarith) (by linarith), show 1 + (q - 1) = q by ring]
  have htq : t ^ q = t * t ^ (q - 1) := by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rcases eq_or_lt_of_le hq1 with rfl | hqgt
      · norm_num
      · simp [Real.zero_rpow (by linarith : q ≠ 0)]
    · rw [← Real.rpow_one_add' htpos.le (by linarith), show 1 + (q - 1) = q by ring]
  nlinarith

private lemma one_add_rpow_gt {q t : ℝ} (hq1 : 1 < q) (ht : 0 < t) :
    1 + t ^ q < (1 + t) ^ q := by
  have h1 : 1 < (1 + t) ^ (q - 1) := Real.one_lt_rpow (by linarith) (sub_pos.mpr hq1)
  have h2 : t ^ (q - 1) < (1 + t) ^ (q - 1) :=
    Real.rpow_lt_rpow ht.le (by linarith) (sub_pos.mpr hq1)
  have hmul : (1 + t) ^ q = (1 + t) * (1 + t) ^ (q - 1) := by
    rw [← Real.rpow_one_add' (by linarith) (by linarith), show 1 + (q - 1) = q by ring]
  have htq : t ^ q = t * t ^ (q - 1) := by
    rw [← Real.rpow_one_add' ht.le (by linarith), show 1 + (q - 1) = q by ring]
  nlinarith

theorem etaQ_nonneg {q t : ℝ} (hq1 : 1 ≤ q) (ht : 0 < t) : 0 ≤ etaQ q t := by
  rw [etaQ_def]
  refine div_nonneg ?_ (Real.rpow_pos_of_pos ht _).le
  linarith [one_add_rpow_ge hq1 ht.le]

theorem etaQ_pos {q t : ℝ} (hq1 : 1 < q) (ht : 0 < t) : 0 < etaQ q t := by
  rw [etaQ_def]
  refine div_pos ?_ (Real.rpow_pos_of_pos ht _)
  linarith [one_add_rpow_gt hq1 ht]

private lemma etaQ_exp_two_mul (q x : ℝ) :
    etaQ q (Real.exp (2 * x)) = 2 ^ q * Real.cosh x ^ q - 2 * Real.cosh (q * x) := by
  rw [etaQ_def]
  have h2c : 2 * Real.cosh x = Real.exp (-x) * (1 + Real.exp (2 * x)) := by
    rw [Real.cosh_eq]
    have hex : Real.exp (-x) * Real.exp (2 * x) = Real.exp x := by
      rw [← Real.exp_add, show -x + 2 * x = x by ring]
    linarith [mul_add (Real.exp (-x)) 1 (Real.exp (2 * x))]
  have hcpos : 0 < Real.cosh x := Real.cosh_pos x
  have h2c_pow : 2 ^ q * Real.cosh x ^ q =
      Real.exp (-(q * x)) * (1 + Real.exp (2 * x)) ^ q := by
    have hrhs : 2 ^ q * Real.cosh x ^ q = (2 * Real.cosh x) ^ q := by
      rw [← Real.mul_rpow (by positivity) hcpos.le]
    rw [hrhs, h2c, Real.mul_rpow (Real.exp_pos _).le (by positivity),
      ← Real.exp_mul, show -x * q = -(q * x) by ring]
  have h2cq : 2 * Real.cosh (q * x) =
      Real.exp (-(q * x)) * (1 + Real.exp (2 * q * x)) := by
    rw [Real.cosh_eq]
    have hex : Real.exp (-(q * x)) * Real.exp (2 * q * x) = Real.exp (q * x) := by
      rw [← Real.exp_add, show -(q * x) + 2 * q * x = q * x by ring]
    linarith [mul_add (Real.exp (-(q * x))) 1 (Real.exp (2 * q * x))]
  have hp1 : Real.exp (2 * x) ^ q = Real.exp (2 * q * x) := by
    rw [← Real.exp_mul, show 2 * x * q = 2 * q * x by ring]
  have hp2 : Real.exp (2 * x) ^ (q / 2) = Real.exp (q * x) := by
    rw [← Real.exp_mul, show 2 * x * (q / 2) = q * x by ring]
  rw [h2c_pow, h2cq, hp1, hp2, div_eq_mul_inv, ← Real.exp_neg]
  ring

private lemma sinh_div_gt_two_cosh_rpow {x q : ℝ} (hx : 0 < x) (hq1 : 1 < q) (hq2 : q < 2) :
    (2 * Real.cosh x) ^ (q - 1) < Real.sinh (q * x) / Real.sinh x := by
  let F : ℝ → ℝ := fun r ↦
    Real.log (Real.sinh (r * x) / Real.sinh x) - (r - 1) * Real.log (2 * Real.cosh x)
  let F' : ℝ → ℝ := fun r ↦
    x * Real.cosh (r * x) / Real.sinh (r * x) - Real.log (2 * Real.cosh x)
  have hshx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hchx : 0 < Real.cosh x := Real.cosh_pos x
  have hF_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' r) r := by
    intro r hr
    have hshr : 0 < Real.sinh (r * x) := Real.sinh_pos_iff.mpr (mul_pos hr hx)
    have hm : HasDerivAt (fun t : ℝ ↦ t * x) x r := by
      simpa using (hasDerivAt_id r).mul_const x
    have h1 : HasDerivAt (fun t ↦ Real.sinh (t * x) / Real.sinh x)
        (Real.cosh (r * x) * x / Real.sinh x) r := hm.sinh.div_const (Real.sinh x)
    have h2 : HasDerivAt (fun t ↦ Real.log (Real.sinh (t * x) / Real.sinh x))
        (x * Real.cosh (r * x) / Real.sinh (r * x)) r := by
      refine (h1.log (div_pos hshr hshx).ne').congr_deriv ?_
      have hne : Real.sinh x ≠ 0 := hshx.ne'; field_simp
    have h3 : HasDerivAt (fun t ↦ (t - 1) * Real.log (2 * Real.cosh x))
        (Real.log (2 * Real.cosh x)) r := by
      simpa using ((hasDerivAt_id r).sub_const 1).mul_const (Real.log (2 * Real.cosh x))
    exact h2.sub h3
  have hF'_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F' (- x ^ 2 / Real.sinh (r * x) ^ 2) r := by
    intro r hr
    have hshr : 0 < Real.sinh (r * x) := Real.sinh_pos_iff.mpr (mul_pos hr hx)
    have hm : HasDerivAt (fun t : ℝ ↦ t * x) x r := by
      simpa using (hasDerivAt_id r).mul_const x
    have hdiv := (hm.cosh.const_mul x).div hm.sinh hshr.ne'
    have hsq : Real.sinh (r * x) ^ 2 - Real.cosh (r * x) ^ 2 = -1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (r * x)]
    refine ((hdiv.sub_const (Real.log (2 * Real.cosh x))).congr_deriv ?_)
    have hcalc : x * (Real.sinh (r * x) * x) * Real.sinh (r * x) -
        x * Real.cosh (r * x) * (Real.cosh (r * x) * x) =
        x ^ 2 * (Real.sinh (r * x) ^ 2 - Real.cosh (r * x) ^ 2) := by ring
    simp only [hcalc, hsq]
    ring
  have hF'_anti : StrictAntiOn F' (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun r hr ↦ (hF'_deriv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    rw [interior_Ioi] at hr
    rw [(hF'_deriv r hr).deriv]
    have hshr : 0 < Real.sinh (r * x) := Real.sinh_pos_iff.mpr (mul_pos hr hx)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hx)) (sq_pos_of_pos hshr)
  have hF1 : F 1 = 0 := by simp [F, div_self hshx.ne']
  have hF2 : F 2 = 0 := by
    have h2 : Real.sinh (2 * x) / Real.sinh x = 2 * Real.cosh x := by
      rw [Real.sinh_two_mul]; field_simp [hshx.ne']
    simp [F, h2]; ring
  obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope F F' hq1
    (fun r hr ↦ (hF_deriv r (lt_of_lt_of_le zero_lt_one hr.1)).continuousAt.continuousWithinAt)
    (fun r hr ↦ hF_deriv r (lt_trans zero_lt_one hr.1))
  obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope F F' hq2
    (fun r hr ↦ (hF_deriv r (lt_trans zero_lt_one
      (lt_of_lt_of_le hq1 hr.1))).continuousAt.continuousWithinAt)
    (fun r hr ↦ hF_deriv r (lt_trans zero_lt_one (lt_trans hq1 hr.1)))
  have hc_lt : F' c₂ < F' c₁ :=
    hF'_anti (lt_trans zero_lt_one hc₁.1) (lt_trans zero_lt_one (lt_trans hq1 hc₂.1))
      (lt_trans hc₁.2 hc₂.1)
  rw [hslope1, hslope2, hF1, hF2, sub_zero, zero_sub] at hc_lt
  have hFq_pos : 0 < F q := by
    have hsum : 0 < F q / (q - 1) + F q / (2 - q) := by
      rw [← sub_neg_eq_add, ← neg_div]; linarith
    have hmul : F q / (q - 1) + F q / (2 - q) = F q * (1 / (q - 1) + 1 / (2 - q)) := by ring
    rw [hmul] at hsum
    exact (mul_pos_iff_of_pos_right (by positivity : 0 < 1 / (q - 1) + 1 / (2 - q))).mp hsum
  have hlog : (q - 1) * Real.log (2 * Real.cosh x) <
      Real.log (Real.sinh (q * x) / Real.sinh x) := by linarith [show F q = _ from rfl]
  have hexp := Real.exp_lt_exp.mpr hlog
  have hshr : 0 < Real.sinh (q * x) := Real.sinh_pos_iff.mpr (mul_pos (by linarith) hx)
  rw [Real.exp_log (div_pos hshr hshx),
    show Real.exp ((q - 1) * Real.log (2 * Real.cosh x)) = (2 * Real.cosh x) ^ (q - 1) by
      rw [mul_comm, Real.rpow_def_of_pos (by positivity)]] at hexp
  exact hexp

private lemma etaQ_lt_hq_of_one_lt {q t : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (ht1 : 1 < t) :
    etaQ q t < hq q := by
  let g : ℝ → ℝ := fun x ↦ 2 ^ q * Real.cosh x ^ q - 2 * Real.cosh (q * x)
  let g' : ℝ → ℝ := fun x ↦
    q * (2 ^ q * Real.cosh x ^ (q - 1) * Real.sinh x - 2 * Real.sinh (q * x))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hc : HasDerivAt (fun y ↦ Real.cosh y ^ q)
        (Real.sinh x * q * Real.cosh x ^ (q - 1)) x :=
      (Real.hasDerivAt_cosh x).rpow_const (Or.inl (Real.cosh_pos x).ne')
    have hm : HasDerivAt (fun y ↦ q * y) q x := by
      simpa using (hasDerivAt_id x).const_mul q
    have hc2 : HasDerivAt (fun y ↦ 2 * Real.cosh (q * y)) (2 * (Real.sinh (q * x) * q)) x :=
      hm.cosh.const_mul 2
    refine ((hc.const_mul (2 ^ q)).sub hc2).congr_deriv ?_
    simp only [g']; ring
  have hg_anti : StrictAntiOn g (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hg_deriv x).deriv]
    have hcmp := sinh_div_gt_two_cosh_rpow hx hq1 hq2
    have hshx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    have h2q : (2 : ℝ) ^ q * Real.cosh x ^ (q - 1) = 2 * (2 * Real.cosh x) ^ (q - 1) := by
      have hp : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
        conv_lhs => rw [show q = 1 + (q - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      rw [Real.mul_rpow (by positivity) (Real.cosh_pos x).le, hp]; ring
    have hmul : (2 * Real.cosh x) ^ (q - 1) * Real.sinh x < Real.sinh (q * x) :=
      (lt_div_iff₀ hshx).mp hcmp
    have hneg : (2 : ℝ) ^ q * Real.cosh x ^ (q - 1) * Real.sinh x - 2 * Real.sinh (q * x) < 0 := by
      calc (2 : ℝ) ^ q * Real.cosh x ^ (q - 1) * Real.sinh x - 2 * Real.sinh (q * x)
          = 2 * ((2 * Real.cosh x) ^ (q - 1) * Real.sinh x - Real.sinh (q * x)) := by
            rw [h2q]; ring
        _ < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by linarith) hneg
  let x : ℝ := Real.log t / 2
  have hxpos : 0 < x := div_pos (Real.log_pos ht1) (by norm_num)
  have htx : Real.exp (2 * x) = t := by
    simp only [x]; rw [mul_div_cancel₀ _ (by norm_num), Real.exp_log (lt_trans zero_lt_one ht1)]
  have hgx : g x < g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) (le_of_lt hxpos) hxpos
  have hg0 : g 0 = hq q := by simp [g, hq_def]
  rw [← htx, etaQ_exp_two_mul]
  linarith

theorem etaQ_lt_hq {q t : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (ht : 0 < t) (ht1 : t ≠ 1) :
    etaQ q t < hq q := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · rw [← etaQ_inv q ht]
    exact etaQ_lt_hq_of_one_lt hq1 hq2 (one_lt_inv_iff₀.mpr ⟨ht, hlt⟩)
  · exact absurd rfl ht1
  · exact etaQ_lt_hq_of_one_lt hq1 hq2 hgt

theorem etaQ_le_hq {q t : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (ht : 0 < t) : etaQ q t ≤ hq q := by
  rcases eq_or_lt_of_le hq1 with rfl | hq1'
  · rw [etaQ_one, hq_one]
  · rcases eq_or_lt_of_le hq2 with rfl | hq2'
    · rw [etaQ_two ht, hq_two]
    · by_cases ht1 : t = 1
      · subst ht1; simp
      · exact (etaQ_lt_hq hq1' hq2' ht ht1).le

theorem etaQ_eq_hq_iff {q t : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (ht : 0 < t) :
    etaQ q t = hq q ↔ t = 1 := by
  constructor
  · intro heq; by_contra hne; exact (etaQ_lt_hq hq1 hq2 ht hne).ne heq
  · rintro rfl; simp

private lemma two_summand_scale {s t q : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (s + t) ^ q - s ^ q - t ^ q = (s * t) ^ (q / 2) * etaQ q (s / t) := by
  rw [etaQ_def]
  have htmul : t ^ q * (1 + s / t) ^ q = (s + t) ^ q := by
    rw [← Real.mul_rpow ht.le (by positivity),
      show t * (1 + s / t) = s + t by field_simp [ht.ne']; ring]
  have hsq : t ^ q * (s / t) ^ q = s ^ q := by
    rw [← Real.mul_rpow ht.le (div_pos hs ht).le, mul_div_cancel₀ _ ht.ne']
  have hprod : t ^ q * (s / t) ^ (q / 2) = (s * t) ^ (q / 2) := by
    rw [Real.div_rpow hs.le ht.le, Real.mul_rpow hs.le ht.le]
    have hsq2 : t ^ (q / 2) * t ^ (q / 2) = t ^ q := by
      rw [← Real.rpow_add ht, show q / 2 + q / 2 = q by ring]
    rw [← hsq2]
    field_simp [(Real.rpow_pos_of_pos ht _).ne']
  have hden : (s / t) ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos (div_pos hs ht) _).ne'
  rw [← hprod, mul_assoc, mul_div_cancel₀ _ hden, mul_sub, mul_sub, mul_one, htmul, hsq]
  ring

/-- Sharp two-summand power inequality for `1 ≤ q ≤ 2`. -/
theorem two_summand_ineq {s t q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (s + t) ^ q ≤ s ^ q + t ^ q + hq q * (s * t) ^ (q / 2) := by
  have hq0 : q ≠ 0 := by linarith
  have hq20 : q / 2 ≠ 0 := by linarith
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simp [Real.zero_rpow hq0, Real.zero_rpow hq20]
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp [Real.zero_rpow hq0, Real.zero_rpow hq20]
  have hle := mul_le_mul_of_nonneg_left (etaQ_le_hq hq1 hq2 (div_pos hs' ht'))
    (Real.rpow_nonneg (mul_pos hs' ht').le (q / 2))
  rw [← two_summand_scale hs' ht'] at hle
  linarith

/-- Sharpness of `two_summand_ineq`: equality holds when `s = t ≥ 0`. -/
theorem two_summand_eq_of_eq {s : ℝ} (hs : 0 ≤ s) (q : ℝ) :
    (s + s) ^ q = s ^ q + s ^ q + hq q * (s * s) ^ (q / 2) := by
  rcases eq_or_lt_of_le hs with rfl | hs'
  · by_cases hq0 : q = 0
    · subst hq0; rw [hq_def]; norm_num
    · have hq20 : q / 2 ≠ 0 := div_ne_zero hq0 (by norm_num)
      simp [Real.zero_rpow hq0, Real.zero_rpow hq20]
  · rw [hq_def, show s + s = 2 * s by ring, Real.mul_rpow (by positivity) hs'.le]
    have hss : (s * s) ^ (q / 2) = s ^ q := by
      rw [Real.mul_rpow hs'.le hs'.le, ← Real.rpow_add hs', show q / 2 + q / 2 = q by ring]
    rw [hss]; ring

/-- Strict equality characterization in `two_summand_ineq` for `1 < q < 2` and `s, t > 0`. -/
theorem two_summand_eq_iff {s t q : ℝ} (hs : 0 < s) (ht : 0 < t) (hq1 : 1 < q) (hq2 : q < 2) :
    (s + t) ^ q = s ^ q + t ^ q + hq q * (s * t) ^ (q / 2) ↔ s = t := by
  constructor
  · intro heq
    have hsc := two_summand_scale hs ht (q := q)
    have hmul : (s * t) ^ (q / 2) * etaQ q (s / t) = (s * t) ^ (q / 2) * hq q := by linarith
    have hst : (s * t) ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hs ht) _).ne'
    have heta : etaQ q (s / t) = hq q := mul_left_cancel₀ hst hmul
    exact (div_eq_one_iff_eq ht.ne').mp ((etaQ_eq_hq_iff hq1 hq2 (div_pos hs ht)).mp heta)
  · rintro rfl; exact two_summand_eq_of_eq hs.le q

/-! ### Partial correlation and Heron polynomial -/

/-- Entry `G_{xy}` of the Schoenberg matrix of `d^{q/2}` based at `P`. -/
noncomputable def schoenbergEntry {X : Type*} (d : X → X → ℝ) (q : ℝ) (P x y : X) : ℝ :=
  (d P x ^ q + d P y ^ q - d x y ^ q) / 2

theorem schoenbergEntry_def {X : Type*} (d : X → X → ℝ) (q : ℝ) (P x y : X) :
    schoenbergEntry d q P x y = (d P x ^ q + d P y ^ q - d x y ^ q) / 2 := by rfl

/-- Entry `S_{xy}` of the Schur complement conditioning on `O` in the Schoenberg matrix
based at `P`. -/
noncomputable def schurEntry {X : Type*} (d : X → X → ℝ) (q : ℝ) (P O x y : X) : ℝ :=
  schoenbergEntry d q P x y -
    schoenbergEntry d q P x O * schoenbergEntry d q P O y / schoenbergEntry d q P O O

theorem schurEntry_def {X : Type*} (d : X → X → ℝ) (q : ℝ) (P O x y : X) :
    schurEntry d q P O x y =
      schoenbergEntry d q P x y -
        schoenbergEntry d q P x O * schoenbergEntry d q P O y / schoenbergEntry d q P O O := by
  rfl

/-- The partial correlation `χ_q(A, B | P; O)` of `A` and `B` based at `P` and conditioned
on `O`. -/
noncomputable def partialCorr {X : Type*} (d : X → X → ℝ) (q : ℝ) (A B P O : X) : ℝ :=
  schurEntry d q P O A B / Real.sqrt (schurEntry d q P O A A * schurEntry d q P O B B)

theorem partialCorr_def {X : Type*} (d : X → X → ℝ) (q : ℝ) (A B P O : X) :
    partialCorr d q A B P O =
      schurEntry d q P O A B /
        Real.sqrt (schurEntry d q P O A A * schurEntry d q P O B B) := by rfl

/-- The Heron polynomial `2XY + 2YZ + 2ZX - X^2 - Y^2 - Z^2`. -/
def heronPoly (X Y Z : ℝ) : ℝ :=
  2 * X * Y + 2 * Y * Z + 2 * Z * X - X ^ 2 - Y ^ 2 - Z ^ 2

theorem heronPoly_def (X Y Z : ℝ) :
    heronPoly X Y Z = 2 * X * Y + 2 * Y * Z + 2 * Z * X - X ^ 2 - Y ^ 2 - Z ^ 2 := by rfl

theorem heronPoly_sq (u v w : ℝ) :
    heronPoly (u ^ 2) (v ^ 2) (w ^ 2) =
      (u + v + w) * (u + v - w) * (u + w - v) * (v + w - u) := by
  rw [heronPoly_def]; ring

theorem schoenbergEntry_symm {X : Type*} [PseudoMetricSpace X] (q : ℝ) (P x y : X) :
    schoenbergEntry dist q P x y = schoenbergEntry dist q P y x := by
  rw [schoenbergEntry_def, schoenbergEntry_def, dist_comm x y]; ring

theorem schoenbergEntry_diag {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq0 : q ≠ 0)
    (P x : X) : schoenbergEntry dist q P x x = dist P x ^ q := by
  rw [schoenbergEntry_def, dist_self, Real.zero_rpow hq0]; ring

theorem schurEntry_symm {X : Type*} [PseudoMetricSpace X] (q : ℝ) (P O x y : X) :
    schurEntry dist q P O x y = schurEntry dist q P O y x := by
  rw [schurEntry_def, schurEntry_def, schoenbergEntry_symm q P x y,
    schoenbergEntry_symm q P x O, schoenbergEntry_symm q P O y]; ring

theorem partialCorr_symm {X : Type*} [PseudoMetricSpace X] (q : ℝ) (A B P O : X) :
    partialCorr dist q A B P O = partialCorr dist q B A P O := by
  rw [partialCorr_def, partialCorr_def, schurEntry_symm q P O A B, mul_comm]

theorem schurEntry_diag_eq_heron {X : Type*} [PseudoMetricSpace X] {q : ℝ} (hq0 : q ≠ 0)
    {P x O : X} (hPO : 0 < dist P O) :
    schurEntry dist q P O x x =
      heronPoly (dist P x ^ q) (dist P O ^ q) (dist x O ^ q) / (4 * dist P O ^ q) := by
  rw [schurEntry_def, schoenbergEntry_diag hq0, schoenbergEntry_diag hq0,
    schoenbergEntry_def, schoenbergEntry_symm q P O x, schoenbergEntry_def,
    dist_comm x O, heronPoly_def]
  have hne : dist P O ^ q ≠ 0 := (Real.rpow_pos_of_pos hPO q).ne'
  field_simp; ring

private lemma rpow_add_lt_of_lt_one {r a b : ℝ} (hr1 : r < 1)
    (ha : 0 < a) (hb : 0 < b) : (a + b) ^ r < a ^ r + b ^ r := by
  have hrneg : r - 1 < 0 := sub_neg.mpr hr1
  have h1 : (a + b) ^ (r - 1) < a ^ (r - 1) :=
    Real.rpow_lt_rpow_of_neg ha (by linarith) hrneg
  have h2 : (a + b) ^ (r - 1) < b ^ (r - 1) :=
    Real.rpow_lt_rpow_of_neg hb (by linarith) hrneg
  have hab : (a + b) ^ r = a * (a + b) ^ (r - 1) + b * (a + b) ^ (r - 1) := by
    have h := Real.rpow_add (by positivity : 0 < a + b) 1 (r - 1)
    rw [show (1 : ℝ) + (r - 1) = r by ring, Real.rpow_one] at h
    rw [h]; ring
  have ha' : a ^ r = a * a ^ (r - 1) := by
    have h := Real.rpow_add ha 1 (r - 1)
    rw [show (1 : ℝ) + (r - 1) = r by ring, Real.rpow_one] at h; exact h
  have hb' : b ^ r = b * b ^ (r - 1) := by
    have h := Real.rpow_add hb 1 (r - 1)
    rw [show (1 : ℝ) + (r - 1) = r by ring, Real.rpow_one] at h; exact h
  nlinarith

/-- Strict positivity of diagonal Schur entries for `0 < q < 2` when all pairwise distances
between `P, x, O` are positive. -/
theorem schurEntry_pos_of_dist_pos {X : Type*} [PseudoMetricSpace X] {P x O : X}
    (hPx : 0 < dist P x) (hPO : 0 < dist P O) (hxO : 0 < dist x O)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) : 0 < schurEntry dist q P O x x := by
  rw [schurEntry_diag_eq_heron hq0.ne' hPO]
  let u : ℝ := dist P x ^ (q / 2)
  let v : ℝ := dist P O ^ (q / 2)
  let w : ℝ := dist x O ^ (q / 2)
  have hu2 : u ^ 2 = dist P x ^ q := by
    simp only [u, ← Real.rpow_two, ← Real.rpow_mul hPx.le, show q / 2 * 2 = q by ring]
  have hv2 : v ^ 2 = dist P O ^ q := by
    simp only [v, ← Real.rpow_two, ← Real.rpow_mul hPO.le, show q / 2 * 2 = q by ring]
  have hw2 : w ^ 2 = dist x O ^ q := by
    simp only [w, ← Real.rpow_two, ← Real.rpow_mul hxO.le, show q / 2 * 2 = q by ring]
  rw [← hu2, ← hv2, ← hw2, heronPoly_sq]
  have hr0 : 0 < q / 2 := by linarith
  have hr1 : q / 2 < 1 := by linarith
  have huv_w : w < u + v := by
    have htri : dist x O ≤ dist P x + dist P O := by
      simpa [dist_comm P x] using dist_triangle x P O
    calc w ≤ (dist P x + dist P O) ^ (q / 2) := Real.rpow_le_rpow hxO.le htri hr0.le
      _ < u + v := rpow_add_lt_of_lt_one hr1 hPx hPO
  have huw_v : v < u + w := by
    calc v ≤ (dist P x + dist x O) ^ (q / 2) :=
          Real.rpow_le_rpow hPO.le (dist_triangle P x O) hr0.le
      _ < u + w := rpow_add_lt_of_lt_one hr1 hPx hxO
  have hvw_u : u < v + w := by
    have htri : dist P x ≤ dist P O + dist x O := by
      simpa [dist_comm O x] using dist_triangle P O x
    calc u ≤ (dist P O + dist x O) ^ (q / 2) := Real.rpow_le_rpow hPx.le htri hr0.le
      _ < v + w := rpow_add_lt_of_lt_one hr1 hPO hxO
  have hu : 0 < u := Real.rpow_pos_of_pos hPx _
  have hv : 0 < v := Real.rpow_pos_of_pos hPO _
  have hw : 0 < w := Real.rpow_pos_of_pos hxO _
  exact div_pos
    (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
    (by positivity)

/-- Strict positivity of diagonal Schur entries for `0 < q < 2` on distinct points `P, x, O`
of a metric space. -/
theorem schurEntry_pos_of_lt_two {X : Type*} [MetricSpace X] {P x O : X}
    (hPx : P ≠ x) (hPO : P ≠ O) (hxO : x ≠ O) {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    0 < schurEntry dist q P O x x :=
  schurEntry_pos_of_dist_pos (dist_pos.mpr hPx) (dist_pos.mpr hPO) (dist_pos.mpr hxO) hq0 hq2

/-! ### Exact Bernstein cube theorem and equality faces -/

/-- Auxiliary factor `A_x = 1 + x^2 + hex` in the Bernstein cube polynomials. -/
def cubeAx (x h e : ℝ) : ℝ := 1 + x ^ 2 + h * e * x

theorem cubeAx_def (x h e : ℝ) : cubeAx x h e = 1 + x ^ 2 + h * e * x := by rfl

/-- Auxiliary factor `A_y = 1 + y^2 + hfy` in the Bernstein cube polynomials. -/
def cubeAy (y h f : ℝ) : ℝ := 1 + y ^ 2 + h * f * y

theorem cubeAy_def (y h f : ℝ) : cubeAy y h f = 1 + y ^ 2 + h * f * y := by rfl

/-- Auxiliary factor `P = 2x + he + y(xhf - hd)` in the Bernstein cube polynomials. -/
def cubeP (x y h e f d : ℝ) : ℝ := 2 * x + h * e + y * (x * h * f - h * d)

theorem cubeP_def (x y h e f d : ℝ) :
    cubeP x y h e f d = 2 * x + h * e + y * (x * h * f - h * d) := by rfl

/-- Auxiliary factor `Q = 2y + hf + x(yhe - hd)` in the Bernstein cube polynomials. -/
def cubeQ (x y h e f d : ℝ) : ℝ := 2 * y + h * f + x * (y * h * e - h * d)

theorem cubeQ_def (x y h e f d : ℝ) :
    cubeQ x y h e f d = 2 * y + h * f + x * (y * h * e - h * d) := by rfl

/-- Bernstein cube polynomial `H_x = 4 A_x A_y - P^2`. -/
def cubeHx (x y h e f d : ℝ) : ℝ := 4 * cubeAx x h e * cubeAy y h f - cubeP x y h e f d ^ 2

theorem cubeHx_def (x y h e f d : ℝ) :
    cubeHx x y h e f d = 4 * cubeAx x h e * cubeAy y h f - cubeP x y h e f d ^ 2 := by rfl

/-- Bernstein cube polynomial `H_y = 4 A_x A_y - Q^2`. -/
def cubeHy (x y h e f d : ℝ) : ℝ := 4 * cubeAx x h e * cubeAy y h f - cubeQ x y h e f d ^ 2

theorem cubeHy_def (x y h e f d : ℝ) :
    cubeHy x y h e f d = 4 * cubeAx x h e * cubeAy y h f - cubeQ x y h e f d ^ 2 := by rfl

/-- Bernstein cube numerator polynomial `N = P Q + 2 h d A_x A_y`. -/
def cubeN (x y h e f d : ℝ) : ℝ :=
  cubeP x y h e f d * cubeQ x y h e f d + 2 * h * d * cubeAx x h e * cubeAy y h f

theorem cubeN_def (x y h e f d : ℝ) :
    cubeN x y h e f d =
      cubeP x y h e f d * cubeQ x y h e f d + 2 * h * d * cubeAx x h e * cubeAy y h f := by rfl

/-- Bernstein cube slack `Δ = ((1 + 2h)/3)^2 H_x H_y - N^2`. -/
noncomputable def cubeDelta (x y h e f d : ℝ) : ℝ :=
  ((1 + 2 * h) / 3) ^ 2 * cubeHx x y h e f d * cubeHy x y h e f d - cubeN x y h e f d ^ 2

theorem cubeDelta_def (x y h e f d : ℝ) :
    cubeDelta x y h e f d =
      ((1 + 2 * h) / 3) ^ 2 * cubeHx x y h e f d * cubeHy x y h e f d -
        cubeN x y h e f d ^ 2 := by rfl

private def axUV (x u : ℝ) : ℝ := 1 + x ^ 2 + u * x
private def ayUV (y v : ℝ) : ℝ := 1 + y ^ 2 + v * y
private def pUV (x y u v w : ℝ) : ℝ := 2 * x + u + y * (x * v - w)
private def qUV (x y u v w : ℝ) : ℝ := 2 * y + v + x * (y * u - w)
private def hxUV (x y u v w : ℝ) : ℝ := 4 * axUV x u * ayUV y v - pUV x y u v w ^ 2
private def hyUV (x y u v w : ℝ) : ℝ := 4 * axUV x u * ayUV y v - qUV x y u v w ^ 2
private def nUV (x y u v w : ℝ) : ℝ :=
  pUV x y u v w * qUV x y u v w + 2 * w * axUV x u * ayUV y v

private noncomputable def ratioUV (x y u v w : ℝ) : ℝ :=
  nUV x y u v w / Real.sqrt (hxUV x y u v w * hyUV x y u v w)

private lemma unit_mul_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by nlinarith

private lemma cube_eq_uv (x y h e f d : ℝ) :
    cubeHx x y h e f d = hxUV x y (h * e) (h * f) (h * d) ∧
    cubeHy x y h e f d = hyUV x y (h * e) (h * f) (h * d) ∧
    cubeN x y h e f d = nUV x y (h * e) (h * f) (h * d) := by
  simp only [cubeAx_def, cubeAy_def, cubeP_def, cubeQ_def, cubeHx_def, cubeHy_def, cubeN_def,
    axUV, ayUV, pUV, qUV, hxUV, hyUV, nUV]
  exact ⟨by ring, by ring, by ring⟩

private lemma hxUV_symm (x y u v w : ℝ) : hxUV x y u v w = hyUV y x v u w := by
  simp only [hxUV, hyUV, axUV, ayUV, pUV, qUV]; ring

private lemma nUV_symm (x y u v w : ℝ) : nUV x y u v w = nUV y x v u w := by
  simp only [nUV, axUV, ayUV, pUV, qUV]; ring

private lemma ratioUV_symm (x y u v w : ℝ) : ratioUV x y u v w = ratioUV y x v u w := by
  rw [ratioUV, ratioUV, nUV_symm x y u v w, hxUV_symm x y u v w,
    show hyUV x y u v w = hxUV y x v u w from (hxUV_symm y x v u w).symm, mul_comm]

private lemma three_le_hxUV {x y u v w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    3 ≤ hxUV x y u v w := by
  have hid : hxUV x y u v w - 3 =
      (1 - u ^ 2) + y ^ 2 * (4 - w ^ 2) + x ^ 2 * y ^ 2 * (4 - v ^ 2) +
        2 * u * v * x * y + 2 * u * w * y + 4 * u * x * y ^ 2 +
        2 * v * w * x * y ^ 2 + 4 * v * y + 4 * w * x * y := by
    simp only [hxUV, axUV, ayUV, pUV]; ring
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  have h4w : 0 ≤ 4 - w ^ 2 := by nlinarith
  have h4v : 0 ≤ 4 - v ^ 2 := by nlinarith
  linarith [show 0 ≤ hxUV x y u v w - 3 by rw [hid]; positivity]

private lemma three_le_hyUV {x y u v w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    3 ≤ hyUV x y u v w := by
  rw [show hyUV x y u v w = hxUV y x v u w from (hxUV_symm y x v u w).symm]
  exact three_le_hxUV hy0 hx0 hv0 hv1 hu0 hu1 hw0 hw1

private lemma nUV_nonneg {x y u v w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w) : 0 ≤ nUV x y u v w := by
  have hid : nUV x y u v w =
      4 * x * y + 2 * x * v + 2 * x ^ 2 * y * u + 2 * u * y + u * v + u ^ 2 * x * y +
        2 * x * y ^ 2 * v + x * y * v ^ 2 + x ^ 2 * y ^ 2 * u * v + x * y * w ^ 2 +
        2 * w + 2 * w * x ^ 2 * y ^ 2 + 2 * u * v * w * x * y + u * x * w + v * y * w +
        x ^ 2 * y * v * w + x * y ^ 2 * u * w := by
    simp only [nUV, axUV, ayUV, pUV, qUV]; ring
  rw [hid]; positivity

private lemma hasDerivAt_quad {f : ℝ → ℝ} (a b c : ℝ) {d' t : ℝ}
    (hf : ∀ s, f s = a + b * s + c * s ^ 2) (hd : b + 2 * c * t = d') :
    HasDerivAt f d' t := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ a) 0 t := hasDerivAt_const t a
  have h1 : HasDerivAt (fun s ↦ b * s) (b * 1) t := (hasDerivAt_id t).const_mul b
  have h2 : HasDerivAt (fun s ↦ c * s ^ 2) (c * (↑2 * t ^ (2 - 1) * 1)) t :=
    ((hasDerivAt_id t).pow 2).const_mul c
  refine (((h0.add h1).add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ hf s)).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, mul_one, zero_add]
  linarith

private lemma hasDerivAt_div_sqrt {N Hx Hy : ℝ → ℝ} {t N' Hx' Hy' : ℝ}
    (hN : HasDerivAt N N' t) (hHx : HasDerivAt Hx Hx' t) (hHy : HasDerivAt Hy Hy' t)
    (hHxpos : 0 < Hx t) (hHypos : 0 < Hy t) :
    HasDerivAt (fun s ↦ N s / Real.sqrt (Hx s * Hy s))
      ((2 * Hx t * Hy t * N' - N t * (Hx' * Hy t + Hx t * Hy')) /
        (2 * (Hx t * Hy t) * Real.sqrt (Hx t * Hy t))) t := by
  have hprod : HasDerivAt (fun s ↦ Hx s * Hy s) (Hx' * Hy t + Hx t * Hy') t := hHx.mul hHy
  have hpos : 0 < Hx t * Hy t := mul_pos hHxpos hHypos
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (Hx s * Hy s))
      ((Hx' * Hy t + Hx t * Hy') / (2 * Real.sqrt (Hx t * Hy t))) t :=
    hprod.sqrt hpos.ne'
  have hdiv : HasDerivAt (fun s ↦ N s / Real.sqrt (Hx s * Hy s))
      ((N' * Real.sqrt (Hx t * Hy t) -
        N t * ((Hx' * Hy t + Hx t * Hy') / (2 * Real.sqrt (Hx t * Hy t)))) /
        Real.sqrt (Hx t * Hy t) ^ 2) t :=
    hN.div hsqrt (Real.sqrt_pos.mpr hpos).ne'
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (Hx t * Hy t) ^ 2 = Hx t * Hy t := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (Hx t * Hy t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp; rw [hsq]; ring

private def sdTail (x y u v w : ℝ) : ℝ :=
  x ^ 2 * y ^ 2 * ((4 - u ^ 2 - v ^ 2) ^ 2 + 2 * u ^ 2 * v ^ 2) +
    2 * u * v * (x ^ 3 * y ^ 3 + x * y) * (8 - u ^ 2 - v ^ 2) +
    2 * u * x * (x ^ 2 * y ^ 4 + 1) * (4 - u ^ 2) +
    2 * u * v ^ 2 * x * y ^ 2 * (x ^ 2 + 1) +
    2 * v * y * (x ^ 4 * y ^ 2 + 1) * (4 - v ^ 2) +
    2 * u ^ 2 * v * x ^ 2 * y * (y ^ 2 + 1) +
    w * (v * x * (4 - u ^ 2) + v * x ^ 3 * y ^ 4 * (4 - u ^ 2) + u * y * (4 - v ^ 2) +
      u * x ^ 4 * y ^ 3 * (4 - v ^ 2) + u * x ^ 2 * y * (8 - u ^ 2) +
      u * x ^ 2 * y ^ 3 * (8 - u ^ 2) + v * x * y ^ 2 * (8 - v ^ 2) +
      v * x ^ 3 * y ^ 2 * (8 - v ^ 2) + 4 * x * y * (x ^ 2 * y ^ 2 + 1) * (8 - u ^ 2 - v ^ 2) +
      2 * u ^ 2 * v * x * y ^ 2 + 2 * u ^ 2 * v * x ^ 3 * y ^ 2 +
      2 * u * v ^ 2 * x ^ 2 * y + 2 * u * v ^ 2 * x ^ 2 * y ^ 3 + 16 * u * v * x ^ 2 * y ^ 2) +
    w ^ 2 * (6 * u * x ^ 3 * y ^ 2 + 6 * u * x * y ^ 2 + 6 * v * x ^ 2 * y ^ 3 +
      6 * v * x ^ 2 * y + x ^ 2 * y ^ 2 * (24 - w ^ 2)) +
    w ^ 3 * (u * x ^ 2 * y ^ 3 + u * x ^ 2 * y + v * x ^ 3 * y ^ 2 + v * x * y ^ 2)

private def sdPoly (x y u v w : ℝ) : ℝ :=
  (x ^ 4 * y ^ 4 + 1) * (4 - u ^ 2) * (4 - v ^ 2) + sdTail x y u v w

private lemma sdPoly_ge_nine {x y u v w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    9 ≤ sdPoly x y u v w := by
  have h4u : 0 ≤ 4 - u ^ 2 := by nlinarith
  have h4v : 0 ≤ 4 - v ^ 2 := by nlinarith
  have h8u : 0 ≤ 8 - u ^ 2 := by nlinarith
  have h8v : 0 ≤ 8 - v ^ 2 := by nlinarith
  have h8uv : 0 ≤ 8 - u ^ 2 - v ^ 2 := by nlinarith
  have h24w : 0 ≤ 24 - w ^ 2 := by nlinarith
  have hlead : 9 ≤ (x ^ 4 * y ^ 4 + 1) * (4 - u ^ 2) * (4 - v ^ 2) := by
    have h1 : 9 ≤ (4 - u ^ 2) * (4 - v ^ 2) := by
      have : 3 ≤ 4 - u ^ 2 := by nlinarith
      have : 3 ≤ 4 - v ^ 2 := by nlinarith
      nlinarith
    calc (9 : ℝ) ≤ 1 * ((4 - u ^ 2) * (4 - v ^ 2)) := by linarith
      _ ≤ (x ^ 4 * y ^ 4 + 1) * ((4 - u ^ 2) * (4 - v ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ x ^ 4 * y ^ 4 by positivity])
            (by positivity)
      _ = (x ^ 4 * y ^ 4 + 1) * (4 - u ^ 2) * (4 - v ^ 2) := by ring
  have htail : 0 ≤ sdTail x y u v w := by rw [sdTail]; positivity
  rw [sdPoly]; linarith

private lemma strictMonoOn_ratioUV_w {x y u v : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    StrictMonoOn (fun w ↦ ratioUV x y u v w) (Set.Icc 0 1) := by
  have hderiv : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ ratioUV x y u v t)
        (4 * axUV x u * ayUV y v * sdPoly x y u v w /
          (2 * (hxUV x y u v w * hyUV x y u v w) *
            Real.sqrt (hxUV x y u v w * hyUV x y u v w))) w := by
    intro w hw
    let p0 : ℝ := 2 * x + u + y * x * v
    let q0 : ℝ := 2 * y + v + x * y * u
    let A : ℝ := axUV x u * ayUV y v
    have hhx : HasDerivAt (fun t ↦ hxUV x y u v t) (2 * y * pUV x y u v w) w :=
      hasDerivAt_quad (4 * A - p0 ^ 2) (2 * y * p0) (-y ^ 2)
        (fun s ↦ by simp only [hxUV, axUV, ayUV, pUV, p0, A]; ring)
        (by simp only [pUV, p0]; ring)
    have hhy : HasDerivAt (fun t ↦ hyUV x y u v t) (2 * x * qUV x y u v w) w :=
      hasDerivAt_quad (4 * A - q0 ^ 2) (2 * x * q0) (-x ^ 2)
        (fun s ↦ by simp only [hyUV, axUV, ayUV, qUV, q0, A]; ring)
        (by simp only [qUV, q0]; ring)
    have hn : HasDerivAt (fun t ↦ nUV x y u v t)
        (-y * qUV x y u v w - x * pUV x y u v w + 2 * axUV x u * ayUV y v) w :=
      hasDerivAt_quad (p0 * q0) (2 * A - y * q0 - x * p0) (x * y)
        (fun s ↦ by simp only [nUV, axUV, ayUV, pUV, qUV, p0, q0, A]; ring)
        (by simp only [axUV, ayUV, pUV, qUV, p0, q0, A]; ring)
    have hHxpos : 0 < hxUV x y u v w := by
      linarith [three_le_hxUV hx0 hy0 hu0 hu1 hv0 hv1 hw.1 hw.2]
    have hHypos : 0 < hyUV x y u v w := by
      linarith [three_le_hyUV hx0 hy0 hu0 hu1 hv0 hv1 hw.1 hw.2]
    refine (hasDerivAt_div_sqrt hn hhx hhy hHxpos hHypos).congr_deriv ?_
    have hnum : 2 * hxUV x y u v w * hyUV x y u v w *
        (-y * qUV x y u v w - x * pUV x y u v w + 2 * axUV x u * ayUV y v) -
        nUV x y u v w * (2 * y * pUV x y u v w * hyUV x y u v w +
          hxUV x y u v w * (2 * x * qUV x y u v w)) =
        4 * axUV x u * ayUV y v * sdPoly x y u v w := by
      simp only [hxUV, hyUV, nUV, axUV, ayUV, pUV, qUV, sdPoly, sdTail]; ring
    rw [hnum]
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun w hw ↦ (hderiv w hw).continuousAt.continuousWithinAt) fun w hw ↦ ?_
  rw [interior_Icc] at hw
  rw [(hderiv w ⟨hw.1.le, hw.2.le⟩).deriv]
  have hax : 0 < axUV x u := by rw [axUV]; positivity
  have hay : 0 < ayUV y v := by rw [ayUV]; positivity
  have hsd : 0 < sdPoly x y u v w := by
    linarith [sdPoly_ge_nine hx0 hy0 hu0 hu1 hv0 hv1 hw.1.le hw.2.le]
  have hHx : 0 < hxUV x y u v w := by
    linarith [three_le_hxUV hx0 hy0 hu0 hu1 hv0 hv1 hw.1.le hw.2.le]
  have hHy : 0 < hyUV x y u v w := by
    linarith [three_le_hyUV hx0 hy0 hu0 hu1 hv0 hv1 hw.1.le hw.2.le]
  positivity

private def se0Poly (x u v w : ℝ) : ℝ :=
  2 * (v * (4 - v ^ 2) + w * x ^ 3 * (4 - w ^ 2) + v ^ 2 * w * x + v * w ^ 2 * x ^ 2) +
    u * (v * x * (x ^ 2 * (4 - w ^ 2) + (8 - v ^ 2)) +
      w * ((4 - v ^ 2) + x ^ 2 * (8 - w ^ 2)) + 2 * v ^ 2 * w * x ^ 2 + 2 * v * w ^ 2 * x) +
    6 * u ^ 2 * x * (v * x + w) + u ^ 3 * x * (v + w * x)

private def se1Tail (x u v w : ℝ) : ℝ :=
  x ^ 2 * ((4 - v ^ 2 - w ^ 2) ^ 2 + 2 * v ^ 2 * w ^ 2) +
    2 * v * w * (x ^ 3 + x) * (8 - v ^ 2 - w ^ 2) +
    4 * u * x * ((x ^ 2 + 1) * (8 - v ^ 2 - w ^ 2) + 4 * v * w * x) +
    u ^ 2 * x ^ 2 * (24 - u ^ 2)

private def se1Poly (x u v w : ℝ) : ℝ :=
  (x ^ 4 + 1) * (4 - v ^ 2) * (4 - w ^ 2) + se1Tail x u v w

private def se2Poly (x u v w : ℝ) : ℝ :=
  2 * (v * x ^ 4 * (4 - v ^ 2) + w * x * (4 - w ^ 2) + v ^ 2 * w * x ^ 3 + v * w ^ 2 * x ^ 2) +
    u * (v * x * (4 - w ^ 2 + x ^ 2 * (8 - v ^ 2)) +
      w * (x ^ 4 * (4 - v ^ 2) + x ^ 2 * (8 - w ^ 2)) +
      2 * v ^ 2 * w * x ^ 2 + 2 * v * w ^ 2 * x ^ 3) +
    6 * u ^ 2 * x ^ 2 * (v + w * x) + u ^ 3 * x ^ 2 * (v * x + w)

private def sePoly (x y u v w : ℝ) : ℝ :=
  se0Poly x u v w + y * se1Poly x u v w + y ^ 2 * se2Poly x u v w

private lemma sePoly_ge {x y u v w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    9 * y ≤ sePoly x y u v w := by
  have h4v : 0 ≤ 4 - v ^ 2 := by nlinarith
  have h4w : 0 ≤ 4 - w ^ 2 := by nlinarith
  have h8v : 0 ≤ 8 - v ^ 2 := by nlinarith
  have h8w : 0 ≤ 8 - w ^ 2 := by nlinarith
  have h8vw : 0 ≤ 8 - v ^ 2 - w ^ 2 := by nlinarith
  have h24u : 0 ≤ 24 - u ^ 2 := by nlinarith
  have h0 : 0 ≤ se0Poly x u v w := by rw [se0Poly]; positivity
  have h2 : 0 ≤ se2Poly x u v w := by rw [se2Poly]; positivity
  have hlead : 9 ≤ (x ^ 4 + 1) * (4 - v ^ 2) * (4 - w ^ 2) := by
    have : 9 ≤ (4 - v ^ 2) * (4 - w ^ 2) := by
      have : 3 ≤ 4 - v ^ 2 := by nlinarith
      have : 3 ≤ 4 - w ^ 2 := by nlinarith
      nlinarith
    calc (9 : ℝ) ≤ 1 * ((4 - v ^ 2) * (4 - w ^ 2)) := by linarith
      _ ≤ (x ^ 4 + 1) * ((4 - v ^ 2) * (4 - w ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ x ^ 4 by positivity]) (by positivity)
      _ = (x ^ 4 + 1) * (4 - v ^ 2) * (4 - w ^ 2) := by ring
  have h1 : 9 ≤ se1Poly x u v w := by
    have htail : 0 ≤ se1Tail x u v w := by rw [se1Tail]; positivity
    rw [se1Poly]; linarith
  rw [sePoly]; nlinarith [sq_nonneg y]

private lemma hasDerivAt_ratioUV_u {x y u v w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    HasDerivAt (fun t ↦ ratioUV x y t v w)
      (4 * ayUV y v * (1 + x ^ 2 * y ^ 2 + w * x * y) * sePoly x y u v w /
        (2 * (hxUV x y u v w * hyUV x y u v w) *
          Real.sqrt (hxUV x y u v w * hyUV x y u v w))) u := by
  let c0 : ℝ := 1 + x ^ 2
  let B : ℝ := ayUV y v
  let p0 : ℝ := 2 * x + y * (x * v - w)
  let q0 : ℝ := 2 * y + v - x * w
  have hhx : HasDerivAt (fun t ↦ hxUV x y t v w) (4 * x * ayUV y v - 2 * pUV x y u v w) u :=
    hasDerivAt_quad (4 * c0 * B - p0 ^ 2) (4 * x * B - 2 * p0) (-1)
      (fun s ↦ by simp only [hxUV, axUV, ayUV, pUV, c0, B, p0]; ring)
      (by simp only [ayUV, pUV, B, p0]; ring)
  have hhy : HasDerivAt (fun t ↦ hyUV x y t v w)
      (4 * x * ayUV y v - 2 * (x * y) * qUV x y u v w) u :=
    hasDerivAt_quad (4 * c0 * B - q0 ^ 2) (4 * x * B - 2 * x * y * q0) (-(x * y) ^ 2)
      (fun s ↦ by simp only [hyUV, axUV, ayUV, qUV, c0, B, q0]; ring)
      (by simp only [ayUV, qUV, B, q0]; ring)
  have hn : HasDerivAt (fun t ↦ nUV x y t v w)
      (qUV x y u v w + x * y * pUV x y u v w + 2 * w * x * ayUV y v) u :=
    hasDerivAt_quad (p0 * q0 + 2 * w * c0 * B) (q0 + x * y * p0 + 2 * w * x * B) (x * y)
      (fun s ↦ by simp only [nUV, axUV, ayUV, pUV, qUV, c0, B, p0, q0]; ring)
      (by simp only [ayUV, pUV, qUV, B, p0, q0]; ring)
  have hHxpos : 0 < hxUV x y u v w := by
    linarith [three_le_hxUV hx0 hy0 hu0 hu1 hv0 hv1 hw0 hw1]
  have hHypos : 0 < hyUV x y u v w := by
    linarith [three_le_hyUV hx0 hy0 hu0 hu1 hv0 hv1 hw0 hw1]
  refine (hasDerivAt_div_sqrt hn hhx hhy hHxpos hHypos).congr_deriv ?_
  have hnum : 2 * hxUV x y u v w * hyUV x y u v w *
      (qUV x y u v w + x * y * pUV x y u v w + 2 * w * x * ayUV y v) -
      nUV x y u v w * ((4 * x * ayUV y v - 2 * pUV x y u v w) * hyUV x y u v w +
        hxUV x y u v w * (4 * x * ayUV y v - 2 * (x * y) * qUV x y u v w)) =
      4 * ayUV y v * (1 + x ^ 2 * y ^ 2 + w * x * y) * sePoly x y u v w := by
    simp only [hxUV, hyUV, nUV, axUV, ayUV, pUV, qUV, sePoly, se0Poly, se1Poly, se1Tail, se2Poly]
    ring
  rw [hnum]

private lemma monotoneOn_ratioUV_u {x y v w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    MonotoneOn (fun u ↦ ratioUV x y u v w) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun u hu ↦
      (hasDerivAt_ratioUV_u hx0 hy0 hu.1 hu.2 hv0 hv1 hw0 hw1).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hasDerivAt_ratioUV_u hx0 hy0 (interior_subset hu).1 (interior_subset hu).2
      hv0 hv1 hw0 hw1).differentiableAt.differentiableWithinAt)
    fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_ratioUV_u hx0 hy0 hu.1.le hu.2.le hv0 hv1 hw0 hw1).deriv]
  have hay : 0 < ayUV y v := by rw [ayUV]; positivity
  have hse : 0 ≤ sePoly x y u v w := by
    linarith [sePoly_ge hx0 hy0 hu.1.le hu.2.le hv0 hv1 hw0 hw1]
  have hHx : 0 < hxUV x y u v w := by
    linarith [three_le_hxUV hx0 hy0 hu.1.le hu.2.le hv0 hv1 hw0 hw1]
  have hHy : 0 < hyUV x y u v w := by
    linarith [three_le_hyUV hx0 hy0 hu.1.le hu.2.le hv0 hv1 hw0 hw1]
  positivity

private lemma strictMonoOn_ratioUV_u {x y v w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 < y)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    StrictMonoOn (fun u ↦ ratioUV x y u v w) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun u hu ↦
      (hasDerivAt_ratioUV_u hx0 hy0.le hu.1 hu.2 hv0 hv1 hw0 hw1).continuousAt.continuousWithinAt)
    fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_ratioUV_u hx0 hy0.le hu.1.le hu.2.le hv0 hv1 hw0 hw1).deriv]
  have hay : 0 < ayUV y v := by rw [ayUV]; positivity
  have hse : 0 < sePoly x y u v w := by
    linarith [sePoly_ge hx0 hy0.le hu.1.le hu.2.le hv0 hv1 hw0 hw1]
  have hHx : 0 < hxUV x y u v w := by
    linarith [three_le_hxUV hx0 hy0.le hu.1.le hu.2.le hv0 hv1 hw0 hw1]
  have hHy : 0 < hyUV x y u v w := by
    linarith [three_le_hyUV hx0 hy0.le hu.1.le hu.2.le hv0 hv1 hw0 hw1]
  positivity

private lemma monotoneOn_ratioUV_v {x y u w : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    MonotoneOn (fun v ↦ ratioUV x y u v w) (Set.Icc 0 1) := by
  intro v₁ hv₁ v₂ hv₂ hle
  dsimp only
  rw [ratioUV_symm x y u v₁ w, ratioUV_symm x y u v₂ w]
  exact monotoneOn_ratioUV_u hy0 hx0 hu0 hu1 hw0 hw1 hv₁ hv₂ hle

private lemma strictMonoOn_ratioUV_v {x y u w : ℝ} (hx0 : 0 < x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    StrictMonoOn (fun v ↦ ratioUV x y u v w) (Set.Icc 0 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  dsimp only
  rw [ratioUV_symm x y u v₁ w, ratioUV_symm x y u v₂ w]
  exact strictMonoOn_ratioUV_u hy0 hx0 hu0 hu1 hw0 hw1 hv₁ hv₂ hlt

private def bernCoeff0 (i j : Fin 5) : ℕ :=
  match i, j with
  | 0, 0 => 1  | 0, 1 => 4  | 0, 2 => 7  | 0, 3 => 6  | 0, 4 => 2
  | 1, 0 => 4  | 1, 1 => 16 | 1, 2 => 28 | 1, 3 => 24 | 1, 4 => 8
  | 2, 0 => 7  | 2, 1 => 28 | 2, 2 => 42 | 2, 3 => 28 | 2, 4 => 8
  | 3, 0 => 6  | 3, 1 => 24 | 3, 2 => 28 | 3, 3 => 8  | 3, 4 => 0
  | 4, 0 => 2  | 4, 1 => 8  | 4, 2 => 8  | 4, 3 => 0  | 4, 4 => 0

private def bernCoeff1 (i j : Fin 5) : ℕ :=
  match i, j with
  | 0, 0 => 7  | 0, 1 => 29  | 0, 2 => 52  | 0, 3 => 45  | 0, 4 => 15
  | 1, 0 => 29 | 1, 1 => 113 | 1, 2 => 186 | 1, 3 => 150 | 1, 4 => 48
  | 2, 0 => 52 | 2, 1 => 186 | 2, 2 => 261 | 2, 3 => 168 | 2, 4 => 48
  | 3, 0 => 45 | 3, 1 => 150 | 3, 2 => 168 | 3, 3 => 48  | 3, 4 => 0
  | 4, 0 => 15 | 4, 1 => 48  | 4, 2 => 48  | 4, 3 => 0   | 4, 4 => 0

private def bernCoeff2 (i j : Fin 5) : ℕ :=
  match i, j with
  | 0, 0 => 13 | 0, 1 => 54  | 0, 2 => 97  | 0, 3 => 84  | 0, 4 => 28
  | 1, 0 => 54 | 1, 1 => 211 | 1, 2 => 348 | 1, 3 => 281 | 1, 4 => 90
  | 2, 0 => 97 | 2, 1 => 348 | 2, 2 => 489 | 2, 3 => 315 | 2, 4 => 90
  | 3, 0 => 84 | 3, 1 => 281 | 3, 2 => 315 | 3, 3 => 90  | 3, 4 => 0
  | 4, 0 => 28 | 4, 1 => 90  | 4, 2 => 90  | 4, 3 => 0   | 4, 4 => 0

private def bernCoeff3 (i j : Fin 5) : ℕ :=
  match i, j with
  | 0, 0 => 6  | 0, 1 => 27  | 0, 2 => 51  | 0, 3 => 45  | 0, 4 => 15
  | 1, 0 => 27 | 1, 1 => 114 | 1, 2 => 198 | 1, 3 => 165 | 1, 4 => 54
  | 2, 0 => 51 | 2, 1 => 198 | 2, 2 => 288 | 2, 3 => 189 | 2, 4 => 54
  | 3, 0 => 45 | 3, 1 => 165 | 3, 2 => 189 | 3, 3 => 54  | 3, 4 => 0
  | 4, 0 => 15 | 4, 1 => 54  | 4, 2 => 54  | 4, 3 => 0   | 4, 4 => 0

private def bernPoly (c : Fin 5 → Fin 5 → ℕ) (x y : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    (c i j : ℝ) * x ^ (i : ℕ) * (1 - x) ^ (4 - (i : ℕ)) *
      y ^ (j : ℕ) * (1 - y) ^ (4 - (j : ℕ))

private lemma cubeDelta_one_one_one_eq (x y h : ℝ) :
    9 * cubeDelta x y h 1 1 1 =
      4 * (1 - h) * (h + 2) ^ 2 *
        ((1 - h) ^ 3 * bernPoly bernCoeff0 x y +
          h * (1 - h) ^ 2 * bernPoly bernCoeff1 x y +
          h ^ 2 * (1 - h) * bernPoly bernCoeff2 x y +
          h ^ 3 * bernPoly bernCoeff3 x y) := by
  simp only [cubeDelta_def, cubeHx_def, cubeHy_def, cubeN_def, cubeAx_def, cubeAy_def,
    cubeP_def, cubeQ_def, bernPoly, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [bernCoeff0, bernCoeff1, bernCoeff2, bernCoeff3]
  ring

private lemma bernPoly_nonneg (c : Fin 5 → Fin 5 → ℕ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ bernPoly c x y := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hy' : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  positivity

private lemma eq_one_of_bernPoly_eq_zero {c : Fin 5 → Fin 5 → ℕ}
    (hc00 : 0 < c 0 0) (hc04 : 0 < c 0 4) (hc40 : 0 < c 4 0)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hzero : bernPoly c x y = 0) : x = 1 ∧ y = 1 := by
  have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hy' : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have hterm_nonneg : ∀ i j : Fin 5,
      0 ≤ (c i j : ℝ) * x ^ (i : ℕ) * (1 - x) ^ (4 - (i : ℕ)) *
        y ^ (j : ℕ) * (1 - y) ^ (4 - (j : ℕ)) := fun i j ↦ by positivity
  have hrow_zero : ∀ i ∈ Finset.univ,
      (∑ j : Fin 5, (c i j : ℝ) * x ^ (i : ℕ) * (1 - x) ^ (4 - (i : ℕ)) *
        y ^ (j : ℕ) * (1 - y) ^ (4 - (j : ℕ))) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j).mp hzero
  have hterm_zero : ∀ i j : Fin 5,
      (c i j : ℝ) * x ^ (i : ℕ) * (1 - x) ^ (4 - (i : ℕ)) *
        y ^ (j : ℕ) * (1 - y) ^ (4 - (j : ℕ)) = 0 := fun i j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nonneg i j').mp
      (hrow_zero i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have h00 := hterm_zero 0 0
  have h04 := hterm_zero 0 4
  have h40 := hterm_zero 4 0
  simp only [Fin.val_zero] at h00 h04 h40
  norm_num at h00 h04 h40
  rcases h00 with (hc | h1x) | h1y
  · exact absurd hc hc00.ne'
  · have hxeq : x = 1 := by linarith
    subst hxeq
    rcases h40 with (hc | hx0') | h1y
    · exact absurd hc hc40.ne'
    · norm_num at hx0'
    · exact ⟨rfl, by linarith⟩
  · have hyeq : y = 1 := by linarith
    subst hyeq
    rcases h04 with (hc | h1x) | hy0'
    · exact absurd hc hc04.ne'
    · exact ⟨by linarith, rfl⟩
    · norm_num at hy0'

private lemma cubeDelta_one_one_one_nonneg {x y h : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : 0 ≤ cubeDelta x y h 1 1 1 := by
  have hid := cubeDelta_one_one_one_eq x y h
  have hb0 := bernPoly_nonneg bernCoeff0 hx0 hx1 hy0 hy1
  have hb1 := bernPoly_nonneg bernCoeff1 hx0 hx1 hy0 hy1
  have hb2 := bernPoly_nonneg bernCoeff2 hx0 hx1 hy0 hy1
  have hb3 := bernPoly_nonneg bernCoeff3 hx0 hx1 hy0 hy1
  have h1h : 0 ≤ 1 - h := sub_nonneg.mpr hh1
  have hrhs : 0 ≤ 4 * (1 - h) * (h + 2) ^ 2 *
      ((1 - h) ^ 3 * bernPoly bernCoeff0 x y +
        h * (1 - h) ^ 2 * bernPoly bernCoeff1 x y +
        h ^ 2 * (1 - h) * bernPoly bernCoeff2 x y +
        h ^ 3 * bernPoly bernCoeff3 x y) := by positivity
  linarith

/-- Lower bound `3 ≤ H_x` on the unit cube `[0, 1]^6`. -/
theorem three_le_cubeHx {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (hy0 : 0 ≤ y) (_hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    3 ≤ cubeHx x y h e f d := by
  rcases cube_eq_uv x y h e f d with ⟨hhx, _, _⟩
  rw [hhx]
  exact three_le_hxUV hx0 hy0 (mul_nonneg hh0 he0) (unit_mul_le_one hh0 hh1 he0 he1)
    (mul_nonneg hh0 hf0) (unit_mul_le_one hh0 hh1 hf0 hf1)
    (mul_nonneg hh0 hd0) (unit_mul_le_one hh0 hh1 hd0 hd1)

/-- Lower bound `3 ≤ H_y` on the unit cube `[0, 1]^6`. -/
theorem three_le_cubeHy {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (hy0 : 0 ≤ y) (_hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    3 ≤ cubeHy x y h e f d := by
  rcases cube_eq_uv x y h e f d with ⟨_, hhy, _⟩
  rw [hhy]
  exact three_le_hyUV hx0 hy0 (mul_nonneg hh0 he0) (unit_mul_le_one hh0 hh1 he0 he1)
    (mul_nonneg hh0 hf0) (unit_mul_le_one hh0 hh1 hf0 hf1)
    (mul_nonneg hh0 hd0) (unit_mul_le_one hh0 hh1 hd0 hd1)

/-- Nonnegativity `0 ≤ N` on the unit cube `[0, 1]^6`. -/
theorem cubeN_nonneg {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hh0 : 0 ≤ h) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (hd0 : 0 ≤ d) :
    0 ≤ cubeN x y h e f d := by
  rcases cube_eq_uv x y h e f d with ⟨_, _, hn⟩
  rw [hn]
  exact nUV_nonneg hx0 hy0 (mul_nonneg hh0 he0) (mul_nonneg hh0 hf0) (mul_nonneg hh0 hd0)

private lemma ratio_le_one_one_one {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) ≤
      cubeN x y h 1 1 1 / Real.sqrt (cubeHx x y h 1 1 1 * cubeHy x y h 1 1 1) := by
  rcases cube_eq_uv x y h e f d with ⟨hhx, hhy, hn⟩
  rcases cube_eq_uv x y h 1 1 1 with ⟨hhx1, hhy1, hn1⟩
  have hu0 : 0 ≤ h * e := mul_nonneg hh0 he0
  have hu1 : h * e ≤ 1 := unit_mul_le_one hh0 hh1 he0 he1
  have hv0 : 0 ≤ h * f := mul_nonneg hh0 hf0
  have hv1 : h * f ≤ 1 := unit_mul_le_one hh0 hh1 hf0 hf1
  have hw0 : 0 ≤ h * d := mul_nonneg hh0 hd0
  have hw1 : h * d ≤ 1 := unit_mul_le_one hh0 hh1 hd0 hd1
  have h1 := (strictMonoOn_ratioUV_w hx0 hy0 hu0 hu1 hv0 hv1).monotoneOn
    ⟨hw0, hw1⟩ ⟨hh0, hh1⟩ (mul_le_of_le_one_right hh0 hd1)
  have h2 := monotoneOn_ratioUV_u hx0 hy0 hv0 hv1 hh0 hh1 ⟨hu0, hu1⟩ ⟨hh0, hh1⟩
    (mul_le_of_le_one_right hh0 he1)
  have h3 := monotoneOn_ratioUV_v hx0 hy0 hh0 hh1 hh0 hh1 ⟨hv0, hv1⟩ ⟨hh0, hh1⟩
    (mul_le_of_le_one_right hh0 hf1)
  simp only [ratioUV] at h1 h2 h3
  rw [hhx, hhy, hn, hhx1, hhy1, hn1, mul_one]
  linarith

private lemma cube_prod_pos {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 < cubeHx x y h e f d * cubeHy x y h e f d := by
  have hHx : 0 < cubeHx x y h e f d := by
    linarith [three_le_cubeHx hx0 hx1 hy0 hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1]
  have hHy : 0 < cubeHy x y h e f d := by
    linarith [three_le_cubeHy hx0 hx1 hy0 hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1]
  exact mul_pos hHx hHy

private lemma cube_ratio_le_of_delta_nonneg {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hdelta : 0 ≤ cubeDelta x y h e f d) :
    cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) ≤ (1 + 2 * h) / 3 := by
  have hprod := cube_prod_pos hx0 hx1 hy0 hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1
  rw [cubeDelta_def] at hdelta
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hprod)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hprod.le]
  linarith

private lemma cube_ratio_eq_of_delta_zero {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hzero : cubeDelta x y h e f d = 0) :
    cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) = (1 + 2 * h) / 3 := by
  have hprod := cube_prod_pos hx0 hx1 hy0 hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1
  have hN : 0 ≤ cubeN x y h e f d := cubeN_nonneg hx0 hy0 hh0 he0 hf0 hd0
  rw [cubeDelta_def] at hzero
  have hsq : cubeN x y h e f d ^ 2 =
      (((1 + 2 * h) / 3) * Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hprod.le]; linarith
  have hEq : cubeN x y h e f d =
      ((1 + 2 * h) / 3) * Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) := by
    have h1 := le_of_sq_le_sq hsq.le (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    have h2 := le_of_sq_le_sq hsq.symm.le hN
    linarith
  exact (div_eq_iff (Real.sqrt_pos.mpr hprod).ne').mpr hEq

/-- Nonnegativity `0 ≤ Δ` on the unit cube `[0, 1]^6`. -/
theorem cubeDelta_nonneg {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ cubeDelta x y h e f d := by
  have hratio := ratio_le_one_one_one hx0 hy0 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1
  have hratio1 := cube_ratio_le_of_delta_nonneg hx0 hx1 hy0 hy1 hh0 hh1 zero_le_one le_rfl
    zero_le_one le_rfl zero_le_one le_rfl (cubeDelta_one_one_one_nonneg hx0 hx1 hy0 hy1 hh0 hh1)
  have hle : cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) ≤
      (1 + 2 * h) / 3 := le_trans hratio hratio1
  have hprod := cube_prod_pos hx0 hx1 hy0 hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1
  have hN : 0 ≤ cubeN x y h e f d := cubeN_nonneg hx0 hy0 hh0 he0 hf0 hd0
  have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr hprod)).mp hle
  have hsq : cubeN x y h e f d ^ 2 ≤
      (((1 + 2 * h) / 3) * Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d)) ^ 2 :=
    pow_le_pow_left₀ hN hmul 2
  rw [mul_pow, Real.sq_sqrt hprod.le] at hsq
  rw [cubeDelta_def]; linarith

/-- Bernstein cube correlation bounds on `[0, 1]^6`. -/
theorem cube_corr_bounds {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    -(1 + 2 * h) / 3 ≤
      -cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) ∧
      -cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) ≤ 0 := by
  have hdiv := cube_ratio_le_of_delta_nonneg hx0 hx1 hy0 hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1
    (cubeDelta_nonneg hx0 hx1 hy0 hy1 hh0 hh1 he0 he1 hf0 hf1 hd0 hd1)
  have hN : 0 ≤ cubeN x y h e f d := cubeN_nonneg hx0 hy0 hh0 he0 hf0 hd0
  have hnonneg : 0 ≤ cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) :=
    div_nonneg hN (Real.sqrt_nonneg _)
  constructor
  · rw [neg_div, neg_div]; linarith
  · rw [neg_div]; linarith

private lemma efd_eq_one_of_cubeDelta_zero {x y h e f d : ℝ}
    (hx0 : 0 < x) (hy0 : 0 < y)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hratio0 : cubeN x y h e f d / Real.sqrt (cubeHx x y h e f d * cubeHy x y h e f d) =
      (1 + 2 * h) / 3)
    (hratio1 : cubeN x y h 1 1 1 / Real.sqrt (cubeHx x y h 1 1 1 * cubeHy x y h 1 1 1) =
      (1 + 2 * h) / 3) :
    e = 1 ∧ f = 1 ∧ d = 1 := by
  rcases cube_eq_uv x y h e f d with ⟨hhx', hhy', hn'⟩
  rcases cube_eq_uv x y h 1 1 1 with ⟨hhx1', hhy1', hn1'⟩
  simp only [mul_one] at hhx1' hhy1' hn1'
  have hreq : ratioUV x y (h * e) (h * f) (h * d) = ratioUV x y h h h := by
    simp only [ratioUV]
    rw [← hhx', ← hhy', ← hn', ← hhx1', ← hhy1', ← hn1', hratio0, hratio1]
  have hu0 : 0 ≤ h * e := mul_nonneg hh0.le he0
  have hu1 : h * e ≤ 1 := unit_mul_le_one hh0.le hh1 he0 he1
  have hv0 : 0 ≤ h * f := mul_nonneg hh0.le hf0
  have hv1 : h * f ≤ 1 := unit_mul_le_one hh0.le hh1 hf0 hf1
  have hw0 : 0 ≤ h * d := mul_nonneg hh0.le hd0
  have hw1 : h * d ≤ 1 := unit_mul_le_one hh0.le hh1 hd0 hd1
  have hstep1 := (strictMonoOn_ratioUV_w hx0.le hy0.le hu0 hu1 hv0 hv1).monotoneOn
    ⟨hw0, hw1⟩ ⟨hh0.le, hh1⟩ (mul_le_of_le_one_right hh0.le hd1)
  have hstep2 := monotoneOn_ratioUV_u hx0.le hy0.le hv0 hv1 hh0.le hh1
    ⟨hu0, hu1⟩ ⟨hh0.le, hh1⟩ (mul_le_of_le_one_right hh0.le he1)
  have hstep3 := monotoneOn_ratioUV_v hx0.le hy0.le hh0.le hh1 hh0.le hh1
    ⟨hv0, hv1⟩ ⟨hh0.le, hh1⟩ (mul_le_of_le_one_right hh0.le hf1)
  have hweq : ratioUV x y (h * e) (h * f) (h * d) = ratioUV x y (h * e) (h * f) h :=
    le_antisymm hstep1 (by linarith)
  have hueq : ratioUV x y (h * e) (h * f) h = ratioUV x y h (h * f) h :=
    le_antisymm hstep2 (by linarith)
  have hveq : ratioUV x y h (h * f) h = ratioUV x y h h h :=
    le_antisymm hstep3 (by linarith)
  have hd_eq : d = 1 := by
    by_contra hdne
    exact ((strictMonoOn_ratioUV_w hx0.le hy0.le hu0 hu1 hv0 hv1) ⟨hw0, hw1⟩ ⟨hh0.le, hh1⟩
      (mul_lt_of_lt_one_right hh0 (lt_of_le_of_ne hd1 hdne))).ne hweq
  have he_eq : e = 1 := by
    by_contra hene
    exact ((strictMonoOn_ratioUV_u hx0.le hy0 hv0 hv1 hh0.le hh1) ⟨hu0, hu1⟩ ⟨hh0.le, hh1⟩
      (mul_lt_of_lt_one_right hh0 (lt_of_le_of_ne he1 hene))).ne hueq
  have hf_eq : f = 1 := by
    by_contra hfne
    exact ((strictMonoOn_ratioUV_v hx0 hy0.le hh0.le hh1 hh0.le hh1) ⟨hv0, hv1⟩ ⟨hh0.le, hh1⟩
      (mul_lt_of_lt_one_right hh0 (lt_of_le_of_ne hf1 hfne))).ne hveq
  exact ⟨he_eq, hf_eq, hd_eq⟩

/-- Zero-face classification for `0 < h < 1`: `cubeDelta = 0` on `[0, 1]^6` forces
`x = y = e = f = d = 1`. -/
theorem cube_equality_lt_one {x y h e f d : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hh0 : 0 < h) (hh1 : h < 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hzero : cubeDelta x y h e f d = 0) :
    x = 1 ∧ y = 1 ∧ e = 1 ∧ f = 1 ∧ d = 1 := by
  have hratio0 := cube_ratio_eq_of_delta_zero hx0 hx1 hy0 hy1 hh0.le hh1.le he0 he1 hf0 hf1
    hd0 hd1 hzero
  have hratio1_le := cube_ratio_le_of_delta_nonneg hx0 hx1 hy0 hy1 hh0.le hh1.le zero_le_one
    le_rfl zero_le_one le_rfl zero_le_one le_rfl
    (cubeDelta_one_one_one_nonneg hx0 hx1 hy0 hy1 hh0.le hh1.le)
  have hratio1_eq : cubeN x y h 1 1 1 / Real.sqrt (cubeHx x y h 1 1 1 * cubeHy x y h 1 1 1) =
      (1 + 2 * h) / 3 :=
    le_antisymm hratio1_le
      (by linarith [ratio_le_one_one_one hx0 hy0 hh0.le hh1.le he0 he1 hf0 hf1 hd0 hd1])
  have hdelta1_zero : cubeDelta x y h 1 1 1 = 0 := by
    have hHx1 : 0 < cubeHx x y h 1 1 1 := by
      linarith [three_le_cubeHx hx0 hx1 hy0 hy1 hh0.le hh1.le zero_le_one le_rfl zero_le_one
        le_rfl zero_le_one le_rfl]
    have hHy1 : 0 < cubeHy x y h 1 1 1 := by
      linarith [three_le_cubeHy hx0 hx1 hy0 hy1 hh0.le hh1.le zero_le_one le_rfl zero_le_one
        le_rfl zero_le_one le_rfl]
    have hprod1 : 0 < cubeHx x y h 1 1 1 * cubeHy x y h 1 1 1 := mul_pos hHx1 hHy1
    have hmul1 : cubeN x y h 1 1 1 =
        ((1 + 2 * h) / 3) * Real.sqrt (cubeHx x y h 1 1 1 * cubeHy x y h 1 1 1) :=
      (div_eq_iff (Real.sqrt_pos.mpr hprod1).ne').mp hratio1_eq
    have hsq1 : cubeN x y h 1 1 1 ^ 2 =
        (((1 + 2 * h) / 3) * Real.sqrt (cubeHx x y h 1 1 1 * cubeHy x y h 1 1 1)) ^ 2 := by
      rw [hmul1]
    rw [mul_pow, Real.sq_sqrt hprod1.le] at hsq1
    rw [cubeDelta_def]; linarith
  have hbern := cubeDelta_one_one_one_eq x y h
  rw [hdelta1_zero, mul_zero] at hbern
  have hpref : 0 < 4 * (1 - h) * (h + 2) ^ 2 := by positivity
  have hsum0 : (1 - h) ^ 3 * bernPoly bernCoeff0 x y +
      h * (1 - h) ^ 2 * bernPoly bernCoeff1 x y +
      h ^ 2 * (1 - h) * bernPoly bernCoeff2 x y +
      h ^ 3 * bernPoly bernCoeff3 x y = 0 :=
    (mul_eq_zero.mp hbern.symm).resolve_left hpref.ne'
  have hb0 := bernPoly_nonneg bernCoeff0 hx0 hx1 hy0 hy1
  have hb1 := bernPoly_nonneg bernCoeff1 hx0 hx1 hy0 hy1
  have hb2 := bernPoly_nonneg bernCoeff2 hx0 hx1 hy0 hy1
  have hb3 := bernPoly_nonneg bernCoeff3 hx0 hx1 hy0 hy1
  have h1h : 0 < 1 - h := sub_pos.mpr hh1
  have hb3_zero : bernPoly bernCoeff3 x y = 0 := by
    have h3 : h ^ 3 * bernPoly bernCoeff3 x y ≤ 0 := by
      have : 0 ≤ (1 - h) ^ 3 * bernPoly bernCoeff0 x y := by positivity
      have : 0 ≤ h * (1 - h) ^ 2 * bernPoly bernCoeff1 x y := by positivity
      have : 0 ≤ h ^ 2 * (1 - h) * bernPoly bernCoeff2 x y := by positivity
      linarith
    exact (mul_eq_zero.mp (le_antisymm h3 (by positivity))).resolve_left (pow_pos hh0 3).ne'
  obtain ⟨rfl, rfl⟩ := eq_one_of_bernPoly_eq_zero (by decide) (by decide) (by decide)
    hx0 hx1 hy0 hy1 hb3_zero
  obtain ⟨he_eq, hf_eq, hd_eq⟩ := efd_eq_one_of_cubeDelta_zero zero_lt_one zero_lt_one
    hh0 hh1.le he0 he1 hf0 hf1 hd0 hd1 hratio0 hratio1_eq
  exact ⟨rfl, rfl, he_eq, hf_eq, hd_eq⟩

private lemma cubeDelta_zero_left_h_one (y e f d : ℝ) :
    cubeDelta 0 y 1 e f d = 4 * (1 + y ^ 2 + f * y) * (4 - d ^ 2 - d * e * f - e ^ 2 - f ^ 2) := by
  simp only [cubeDelta_def, cubeHx_def, cubeHy_def, cubeN_def, cubeAx_def, cubeAy_def,
    cubeP_def, cubeQ_def]; ring

private lemma cubeDelta_zero_right_h_one (x e f d : ℝ) :
    cubeDelta x 0 1 e f d = 4 * (1 + x ^ 2 + e * x) * (4 - d ^ 2 - d * e * f - e ^ 2 - f ^ 2) := by
  simp only [cubeDelta_def, cubeHx_def, cubeHy_def, cubeN_def, cubeAx_def, cubeAy_def,
    cubeP_def, cubeQ_def]; ring

private lemma eq_one_of_four_sub_sum_eq_zero {e f d : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hz : 4 - d ^ 2 - d * e * f - e ^ 2 - f ^ 2 = 0) : e = 1 ∧ f = 1 ∧ d = 1 := by
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have he2 : e ^ 2 ≤ 1 := by nlinarith
  have hf2 : f ^ 2 ≤ 1 := by nlinarith
  have hdef : d * e * f ≤ 1 :=
    unit_mul_le_one (mul_nonneg hd0 he0) (unit_mul_le_one hd0 hd1 he0 he1) hf0 hf1
  have he_sq : e ^ 2 = 1 := by linarith
  have hf_sq : f ^ 2 = 1 := by linarith
  have hd_sq : d ^ 2 = 1 := by linarith
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Zero-face classification for `h = 1`: `cubeDelta = 0` on `[0, 1]^6` forces
`e = f = d = 1`. -/
theorem cube_equality_one {x y e f d : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hzero : cubeDelta x y 1 e f d = 0) : e = 1 ∧ f = 1 ∧ d = 1 := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [cubeDelta_zero_left_h_one] at hzero
    exact eq_one_of_four_sub_sum_eq_zero he0 he1 hf0 hf1 hd0 hd1
      ((mul_eq_zero.mp hzero).resolve_left (by positivity))
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · rw [cubeDelta_zero_right_h_one] at hzero
    exact eq_one_of_four_sub_sum_eq_zero he0 he1 hf0 hf1 hd0 hd1
      ((mul_eq_zero.mp hzero).resolve_left (by positivity))
  have hratio0 := cube_ratio_eq_of_delta_zero hx0 hx1 hy0 hy1 zero_le_one le_rfl he0 he1
    hf0 hf1 hd0 hd1 hzero
  have hdelta1 : cubeDelta x y 1 1 1 1 = 0 := by
    have h := cubeDelta_one_one_one_eq x y 1
    norm_num at h
    exact h
  have hratio1 := cube_ratio_eq_of_delta_zero hx0 hx1 hy0 hy1 zero_le_one le_rfl zero_le_one le_rfl
    zero_le_one le_rfl zero_le_one le_rfl hdelta1
  exact efd_eq_one_of_cubeDelta_zero hxpos hypos zero_lt_one le_rfl he0 he1 hf0 hf1 hd0 hd1
    hratio0 hratio1

end Papers.arxiv_2608_20606
