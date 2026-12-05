module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "Distribution-Dependent Improvements of McDiarmid's
   Inequality via Rényi Divergence", arXiv:2610.17736 (v1), https://arxiv.org/abs/2610.17736.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17736.BernoulliRates

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strict Rate Improvement for Bernoulli Sums (Section 5, Proposition 3 and Remark 3)

Formalization of Proposition 3 (`prop:strict`, `eq:strict-improvement`, lines 701–859) and
Remark 3 (lines 864–867) of *Distribution-Dependent Improvements of McDiarmid's Inequality via
Rényi Divergence* (`arXiv:2610.17736v1`):

## Main declarations

* `hasDerivAt_bernoulliCoordCorrection_at_one`: first-order expansion of
  $E_\alpha(\lambda) / n$ at $\alpha = 1$ (`eq:correction-expansion`, lines 845–850).
* `ratio_one_sub_eq_bernoulliKappa_one`, `ratio_lt_bernoulliKappa_one_of_ne`,
  `mul_one_sub_lt_bernoulliKappa_one`: Ordentlich–Weinberger attainment and strict uniqueness
  of the maximizer $q = 1 - p$ for $\kappa_1(p)$ when $0 < p < 1 / 2$ (line 836).
* `hasDerivAt_binaryRenyiDiv_one_sub_at_one`, `hasDerivAt_bernoulliKappa_at_one`: first-order
  expansions of $D_\alpha(1 - p \Vert p)$ and $\kappa_\alpha(p)$ at $\alpha = 1$
  (`eq:kappa-expansion`, lines 838–844).
* `bernoulliKLRate_lt_bernoulliRenyiRate`: **Proposition 3** (`prop:strict`,
  `eq:strict-improvement`, lines 701–707): for $0 < p < 1 / 2$ and $0 < u < 1 - 2p$,
  $I_{\mathrm{R}}(u) > I_D(u)$.
* `bernoulliKLRate_lt_bernoulliRenyiRateGtOne`: **Remark 3** ($\alpha > 1$ strict improvement,
  lines 864–866): for $0 < p < 1 / 2$ and $1 - 2p < u < 1 - p$, the supercritical Rényi rate
  strictly exceeds $I_D(u)$.
* `bernoulliRenyiRate_one_sub_two_mul`, `bernoulliRenyiRateGtOne_one_sub_two_mul`: **Remark 3**
  coincidence at $u = 1 - 2p$ with $I_D(1 - 2p) = d(1 - p \Vert p)$ (lines 866–867).

## Source correspondence

* `main.tex` (`arXiv:2610.17736v1`):
  - `prop:strict`, `eq:strict-improvement` (lines 701–859):
    `bernoulliKLRate_lt_bernoulliRenyiRate`.
  - `eq:kappa-expansion` (lines 838–844): `hasDerivAt_binaryRenyiDiv_one_sub_at_one`,
    `hasDerivAt_bernoulliKappa_at_one`.
  - `eq:correction-expansion` (lines 845–850): `hasDerivAt_bernoulliCoordCorrection_at_one`.
  - Remark 3 (lines 864–867): `bernoulliKLRate_lt_bernoulliRenyiRateGtOne`,
    `bernoulliRenyiRate_one_sub_two_mul`, `bernoulliRenyiRateGtOne_one_sub_two_mul`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_17736

/-! ### 1. Third-order Taylor remainder for Bernoulli CGF and tilt correction expansion -/

section TaylorAndCorrection

private lemma abs_sub_quad_le_of_abs_deriv3_le {g g1 g2 g3 : ℝ → ℝ} {M : ℝ}
    (hd0 : ∀ x, HasDerivAt g (g1 x) x) (hd1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hd2 : ∀ x, HasDerivAt g2 (g3 x) x) (hcont3 : Continuous g3) (hbdd : ∀ x, |g3 x| ≤ M)
    (t : ℝ) :
    |g t - g 0 - g1 0 * t - g2 0 / 2 * t ^ 2| ≤ M / 2 * |t| ^ 3 := by
  let Φ : ℝ → ℝ := fun x ↦ g x + (t - x) * g1 x + (t - x) ^ 2 / 2 * g2 x
  have hΦ_deriv (x : ℝ) : HasDerivAt Φ ((t - x) ^ 2 / 2 * g3 x) x := by
    have hsub : HasDerivAt (fun y ↦ t - y) (-1) x :=
      ((hasDerivAt_const x t).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun y ↦ (t - y) * g1 y) (-g1 x + (t - x) * g2 x) x :=
      (hsub.mul (hd1 x)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun y ↦ (t - y) ^ 2 / 2) (-(t - x)) x :=
      ((hsub.pow 2).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ (t - y) ^ 2 / 2 * g2 y)
        (-(t - x) * g2 x + (t - x) ^ 2 / 2 * g3 x) x :=
      (hsq.mul (hd2 x)).congr_deriv (by ring)
    exact (((hd0 x).add h1).add h2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x ↦ (t - x) ^ 2 / 2 * g3 x) volume 0 t :=
    ((((continuous_const.sub continuous_id).pow 2).div_const 2).mul hcont3).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hΦ_deriv x) hint
  have hdiff : Φ t - Φ 0 = g t - g 0 - g1 0 * t - g2 0 / 2 * t ^ 2 := by
    dsimp [Φ]; ring
  have hnorm_pt : ∀ x ∈ uIoc 0 t, ‖(t - x) ^ 2 / 2 * g3 x‖ ≤ t ^ 2 / 2 * M := by
    intro x hx
    have hx_Icc : x ∈ uIcc 0 t := uIoc_subset_uIcc hx
    have htx : |t - x| ≤ |t| := by
      rcases le_total 0 t with ht | ht
      · rw [uIcc_of_le ht] at hx_Icc
        rw [abs_of_nonneg (by linarith [hx_Icc.2]), abs_of_nonneg ht]; linarith [hx_Icc.1]
      · rw [uIcc_of_ge ht] at hx_Icc
        rw [abs_of_nonpos (by linarith [hx_Icc.1]), abs_of_nonpos ht]; linarith [hx_Icc.2]
    have hsq_le : (t - x) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs, ← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) htx 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two)]
    exact mul_le_mul (div_le_div_of_nonneg_right hsq_le zero_le_two) (hbdd x) (abs_nonneg _)
      (div_nonneg (sq_nonneg t) zero_le_two)
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_pt
  rw [hftc, hdiff, Real.norm_eq_abs, sub_zero] at hbound
  exact hbound.trans_eq (by rw [show t ^ 2 = |t| ^ 2 from (sq_abs t).symm]; ring)

private lemma continuous_bernoulliTiltedParam {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Continuous (bernoulliTiltedParam p) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_bernoulliTiltedParam hp s).continuousAt

private lemma hasDerivAt_bernoulliTiltedVar {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun x ↦ bernoulliTiltedParam p x * (1 - bernoulliTiltedParam p x))
      (bernoulliTiltedParam p s * (1 - bernoulliTiltedParam p s) *
        (1 - 2 * bernoulliTiltedParam p s)) s := by
  have hq := hasDerivAt_bernoulliTiltedParam hp s
  have h1q : HasDerivAt (fun x ↦ 1 - bernoulliTiltedParam p x)
      (-(bernoulliTiltedParam p s * (1 - bernoulliTiltedParam p s))) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub hq).congr_deriv (by ring)
  exact (hq.mul h1q).congr_deriv (by ring)

private lemma abs_bernoulliTiltedDeriv3_le_quarter {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    |bernoulliTiltedParam p s * (1 - bernoulliTiltedParam p s) *
      (1 - 2 * bernoulliTiltedParam p s)| ≤ 1 / 4 := by
  set q : ℝ := bernoulliTiltedParam p s
  have hq : q ∈ Icc (0 : ℝ) 1 := bernoulliTiltedParam_mem_Icc hp s
  have hq1 : 0 ≤ q * (1 - q) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hq_qtr : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 - 2 * q)]
  have h12q : |1 - 2 * q| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rw [abs_mul, abs_of_nonneg hq1]
  exact (mul_le_mul hq_qtr h12q (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private lemma abs_bernoulliCenteredCgf_sub_quad_le {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    |bernoulliCenteredCgf q s - q * (1 - q) / 2 * s ^ 2| ≤ 1 / 8 * |s| ^ 3 := by
  have hc := continuous_bernoulliTiltedParam hq
  have hcont3 : Continuous (fun x ↦
      bernoulliTiltedParam q x * (1 - bernoulliTiltedParam q x) *
        (1 - 2 * bernoulliTiltedParam q x)) :=
    (hc.mul (continuous_const.sub hc)).mul (continuous_const.sub (continuous_const.mul hc))
  have ht := abs_sub_quad_le_of_abs_deriv3_le (M := 1 / 4)
    (hasDerivAt_bernoulliCenteredCgf hq)
    (fun x ↦ ((hasDerivAt_bernoulliTiltedParam hq x).sub_const q).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
    (hasDerivAt_bernoulliTiltedVar hq) hcont3 (abs_bernoulliTiltedDeriv3_le_quarter hq) s
  simpa [bernoulliCenteredCgf_zero, bernoulliTiltedParam_zero, div_div] using
    ht.trans_eq (by ring)

/-- Uniform quadratic remainder bound on `bernoulliCoordCorrection` around `α = 1`
(`eq:correction-expansion`, lines 845–850). -/
theorem abs_bernoulliCoordCorrection_sub_linear_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (α l : ℝ) :
    |bernoulliCoordCorrection α p l -
        (1 - α) * (l ^ 2 / 2) * (bernoulliTiltedParam p l * (1 - bernoulliTiltedParam p l))| ≤
      |l| ^ 3 / 8 * |α - 1| ^ 2 := by
  by_cases hα₁ : α = 1
  · subst hα₁; simp
  · set t : ℝ := α - 1
    have ht0 : t ≠ 0 := sub_ne_zero.mpr hα₁
    let g : ℝ → ℝ := fun x ↦ bernoulliCenteredCgf p ((1 + x) * l)
    let g1 : ℝ → ℝ := fun x ↦ l * (bernoulliTiltedParam p ((1 + x) * l) - p)
    let g2 : ℝ → ℝ := fun x ↦
      l ^ 2 * (bernoulliTiltedParam p ((1 + x) * l) *
        (1 - bernoulliTiltedParam p ((1 + x) * l)))
    let g3 : ℝ → ℝ := fun x ↦
      l ^ 3 * (bernoulliTiltedParam p ((1 + x) * l) *
        (1 - bernoulliTiltedParam p ((1 + x) * l)) *
        (1 - 2 * bernoulliTiltedParam p ((1 + x) * l)))
    have haff (x : ℝ) : HasDerivAt (fun y ↦ (1 + y) * l) l x :=
      (((hasDerivAt_id x).const_add 1).mul_const l).congr_deriv (by ring)
    have hd0 (x : ℝ) : HasDerivAt g (g1 x) x :=
      ((hasDerivAt_bernoulliCenteredCgf hp ((1 + x) * l)).comp x (haff x)).congr_deriv
        (by dsimp [g1]; ring)
    have hd1 (x : ℝ) : HasDerivAt g1 (g2 x) x :=
      (((((hasDerivAt_bernoulliTiltedParam hp ((1 + x) * l)).comp x (haff x)).sub_const p
        ).const_mul l)).congr_deriv (by dsimp [g2]; ring)
    have hd2 (x : ℝ) : HasDerivAt g2 (g3 x) x :=
      (((hasDerivAt_bernoulliTiltedVar hp ((1 + x) * l)).comp x (haff x)).const_mul (l ^ 2)
        ).congr_deriv (by dsimp [g3]; ring)
    have hc : Continuous (fun x ↦ bernoulliTiltedParam p ((1 + x) * l)) :=
      (continuous_bernoulliTiltedParam hp).comp ((continuous_const.add continuous_id).mul
        continuous_const)
    have hcont3 : Continuous g3 :=
      continuous_const.mul ((hc.mul (continuous_const.sub hc)).mul
        (continuous_const.sub (continuous_const.mul hc)))
    have hbdd (x : ℝ) : |g3 x| ≤ |l| ^ 3 / 4 := by
      dsimp [g3]
      rw [abs_mul, abs_pow]
      exact (mul_le_mul_of_nonneg_left (abs_bernoulliTiltedDeriv3_le_quarter hp _)
        (pow_nonneg (abs_nonneg l) 3)).trans_eq (by ring)
    have hrem := abs_sub_quad_le_of_abs_deriv3_le hd0 hd1 hd2 hcont3 hbdd t
    have hrew : bernoulliCoordCorrection α p l -
        (1 - α) * (l ^ 2 / 2) * (bernoulliTiltedParam p l * (1 - bernoulliTiltedParam p l)) =
        -(g t - g 0 - g1 0 * t - g2 0 / 2 * t ^ 2) / t := by
      have h1α : 1 - α = -t := by dsimp [t]; ring
      have hαl : α * l = (1 + t) * l := by dsimp [t]; ring
      rw [bernoulliCoordCorrection_of_ne_one hα₁, h1α, hαl]
      dsimp [g, g1, g2]
      simp only [add_zero, one_mul]
      field_simp [ht0]; ring
    rw [hrew, abs_div, abs_neg]
    exact (div_le_iff₀ (abs_pos.mpr ht0)).mpr (hrem.trans_eq (by dsimp [t]; ring))

/-- **First-order expansion of `bernoulliCoordCorrection` at `α = 1`
(`eq:correction-expansion`, lines 845–850)**. -/
theorem hasDerivAt_bernoulliCoordCorrection_at_one {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (l : ℝ) :
    HasDerivAt (fun α ↦ bernoulliCoordCorrection α p l)
      (-(l ^ 2 / 2) * (bernoulliTiltedParam p l * (1 - bernoulliTiltedParam p l))) 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  let C : ℝ := |l| ^ 3 / 8 + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun {t} ht0 hdist ↦ ?_⟩
  have ht_ne : t ≠ 0 := ht0
  rw [Real.dist_eq, sub_zero] at hdist
  rw [Real.dist_eq]
  have ht_abs : 0 < |t| := abs_pos.mpr ht_ne
  have hrem := abs_bernoulliCoordCorrection_sub_linear_le hp (1 + t) l
  have hslope : t⁻¹ • (bernoulliCoordCorrection (1 + t) p l - bernoulliCoordCorrection 1 p l) -
      (-(l ^ 2 / 2) * (bernoulliTiltedParam p l * (1 - bernoulliTiltedParam p l))) =
      (bernoulliCoordCorrection (1 + t) p l -
        (1 - (1 + t)) * (l ^ 2 / 2) *
          (bernoulliTiltedParam p l * (1 - bernoulliTiltedParam p l))) / t := by
    rw [bernoulliCoordCorrection_one, sub_zero, smul_eq_mul]
    field_simp [ht_ne]; ring
  rw [hslope, abs_div]
  have hle : |bernoulliCoordCorrection (1 + t) p l -
        (1 - (1 + t)) * (l ^ 2 / 2) *
          (bernoulliTiltedParam p l * (1 - bernoulliTiltedParam p l))| / |t| ≤
      (|l| ^ 3 / 8) * |t| := by
    rw [div_le_iff₀ ht_abs]
    rw [add_sub_cancel_left] at hrem
    exact hrem.trans_eq (by ring)
  have hlt_C : (|l| ^ 3 / 8) * |t| < C * |t| := by
    dsimp [C]; nlinarith [ht_abs]
  have hC_lt : C * |t| < ε := by
    have hm := mul_lt_mul_of_pos_left hdist hC_pos
    rwa [mul_div_cancel₀ ε hC_pos.ne'] at hm
  exact hle.trans_lt (hlt_C.trans hC_lt)

end TaylorAndCorrection

/-! ### 2. Exact CGF formula for `binaryRenyiDiv` and Ordentlich–Weinberger uniqueness -/

section OrdentlichWeinbergerAndRenyiExpansion

/-- Exact CGF representation of `binaryRenyiDiv α q p` for interior parameters `q, p ∈ (0, 1)`
and `0 < α`, `α ≠ 1`. -/
theorem binaryRenyiDiv_eq_one_add_cgf {α q p : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    binaryRenyiDiv α q p = binaryRenyiDiv 1 q p +
      bernoulliCenteredCgf q ((α - 1) * Real.log (q * (1 - p) / (p * (1 - q)))) / (α - 1) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  set x : ℝ := α - 1
  have hx : x ≠ 0 := sub_ne_zero.mpr hα₁
  set L : ℝ := Real.log (q * (1 - p) / (p * (1 - q)))
  have hden_pos : 0 < 1 - q + q * Real.exp (x * L) :=
    add_pos_of_pos_of_nonneg h1q (mul_nonneg hq.1.le (Real.exp_nonneg _))
  have hexp_xL : Real.exp (x * L) = (q / p) ^ x * ((1 - q) / (1 - p)) ^ (-x) := by
    have hL_eq : L = Real.log (q / p) - Real.log ((1 - q) / (1 - p)) := by
      dsimp [L]
      rw [show q * (1 - p) / (p * (1 - q)) = (q / p) / ((1 - q) / (1 - p)) by
        field_simp [hp.1.ne', h1q.ne', h1p.ne'],
        Real.log_div (div_pos hq.1 hp.1).ne' (div_pos h1q h1p).ne']
    rw [hL_eq, mul_sub, sub_eq_add_neg, Real.exp_add,
      show x * Real.log (q / p) = Real.log (q / p) * x by ring,
      ← Real.rpow_def_of_pos (div_pos hq.1 hp.1),
      show -(x * Real.log ((1 - q) / (1 - p))) = Real.log ((1 - q) / (1 - p)) * (-x) by ring,
      ← Real.rpow_def_of_pos (div_pos h1q h1p)]
  have hH_eq : q ^ α * p ^ (1 - α) + (1 - q) ^ α * (1 - p) ^ (1 - α) =
      ((1 - q) / (1 - p)) ^ x * (1 - q + q * Real.exp (x * L)) := by
    have h1 : q ^ α * p ^ (1 - α) = q * (q / p) ^ x := by
      rw [Real.div_rpow hq.1.le hp.1.le, div_eq_mul_inv, ← Real.rpow_neg hp.1.le, ← mul_assoc,
        ← Real.rpow_one_add' hq.1.le (by dsimp [x]; linarith),
        show 1 + x = α by dsimp [x]; ring, show -x = 1 - α by dsimp [x]; ring]
    have h2 : (1 - q) ^ α * (1 - p) ^ (1 - α) = (1 - q) * ((1 - q) / (1 - p)) ^ x := by
      rw [Real.div_rpow h1q.le h1p.le, div_eq_mul_inv, ← Real.rpow_neg h1p.le, ← mul_assoc,
        ← Real.rpow_one_add' h1q.le (by dsimp [x]; linarith),
        show 1 + x = α by dsimp [x]; ring, show -x = 1 - α by dsimp [x]; ring]
    have hcanc : ((1 - q) / (1 - p)) ^ x * ((1 - q) / (1 - p)) ^ (-x) = 1 := by
      rw [← Real.rpow_add (div_pos h1q h1p), add_neg_cancel, Real.rpow_zero]
    rw [h1, h2, hexp_xL]
    calc q * (q / p) ^ x + (1 - q) * ((1 - q) / (1 - p)) ^ x
        = q * (q / p) ^ x * (((1 - q) / (1 - p)) ^ x * ((1 - q) / (1 - p)) ^ (-x)) +
            (1 - q) * ((1 - q) / (1 - p)) ^ x := by rw [hcanc, mul_one]
      _ = ((1 - q) / (1 - p)) ^ x *
            (1 - q + q * ((q / p) ^ x * ((1 - q) / (1 - p)) ^ (-x))) := by ring
  have hlog_H : Real.log (q ^ α * p ^ (1 - α) + (1 - q) ^ α * (1 - p) ^ (1 - α)) =
      x * binaryRenyiDiv 1 q p + bernoulliCenteredCgf q (x * L) := by
    have hL_eq : L = Real.log (q / p) - Real.log ((1 - q) / (1 - p)) := by
      dsimp [L]
      rw [show q * (1 - p) / (p * (1 - q)) = (q / p) / ((1 - q) / (1 - p)) by
        field_simp [hp.1.ne', h1q.ne', h1p.ne'],
        Real.log_div (div_pos hq.1 hp.1).ne' (div_pos h1q h1p).ne']
    rw [hH_eq, Real.log_mul (Real.rpow_pos_of_pos (div_pos h1q h1p) x).ne' hden_pos.ne',
      Real.log_rpow (div_pos h1q h1p), binaryRenyiDiv_one_eq_log ⟨hq.1.le, hq.2.le⟩ hp,
      bernoulliCenteredCgf_apply, hL_eq]
    ring
  rw [binaryRenyiDiv_eq_log hα hα₁ ⟨hq.1.le, hq.2.le⟩ hp, show α - 1 = x from rfl, hlog_H]
  field_simp [hx]

private lemma abs_binaryRenyiDiv_sub_linear_le {α q p : ℝ} (hα : 0 < α)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    |binaryRenyiDiv α q p - binaryRenyiDiv 1 q p -
        (α - 1) * (q * (1 - q) / 2 * Real.log (q * (1 - p) / (p * (1 - q))) ^ 2)| ≤
      1 / 8 * |Real.log (q * (1 - p) / (p * (1 - q)))| ^ 3 * |α - 1| ^ 2 := by
  by_cases hα₁ : α = 1
  · subst hα₁; simp
  · set x : ℝ := α - 1
    have hx : x ≠ 0 := sub_ne_zero.mpr hα₁
    set L : ℝ := Real.log (q * (1 - p) / (p * (1 - q)))
    have hcgf := abs_bernoulliCenteredCgf_sub_quad_le ⟨hq.1.le, hq.2.le⟩ (x * L)
    have hrew : binaryRenyiDiv α q p - binaryRenyiDiv 1 q p -
        x * (q * (1 - q) / 2 * L ^ 2) =
        (bernoulliCenteredCgf q (x * L) - q * (1 - q) / 2 * (x * L) ^ 2) / x := by
      rw [binaryRenyiDiv_eq_one_add_cgf hα hα₁ hq hp]
      dsimp [x, L]; field_simp [hx]; ring
    rw [hrew, abs_div]
    refine (div_le_iff₀ (abs_pos.mpr hx)).mpr ?_
    refine hcgf.trans_eq ?_
    rw [abs_mul, mul_pow]; ring

/-- **Derivative of $D_\alpha(1 - p \Vert p)$ at $\alpha = 1$** (`main.tex`, lines 838–840):
$\left.\frac{d}{d\alpha} d_\alpha(1 - p \Vert p)\right|_{\alpha = 1} = 2 p (1 - p) L^2$. -/
theorem hasDerivAt_binaryRenyiDiv_one_sub_at_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun α ↦ binaryRenyiDiv α (1 - p) p)
      (2 * p * (1 - p) * bernoulliLogOdds p ^ 2) 1 := by
  have h1p : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  have hlog_eq : Real.log ((1 - p) * (1 - p) / (p * (1 - (1 - p)))) = 2 * bernoulliLogOdds p := by
    rw [sub_sub_cancel, show (1 - p) * (1 - p) / (p * p) = ((1 - p) / p) ^ 2 by ring,
      Real.log_pow, bernoulliLogOdds_apply]; push_cast; rfl
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  let C : ℝ := 1 / 8 * |2 * bernoulliLogOdds p| ^ 3 + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨min (1 / 2) (ε / C), lt_min (by norm_num) (div_pos hε hC_pos), fun {t} ht0 hdist ↦ ?_⟩
  have ht_ne : t ≠ 0 := ht0
  rw [Real.dist_eq, sub_zero] at hdist
  rw [Real.dist_eq]
  have ht_half : |t| < 1 / 2 := hdist.trans_le (min_le_left _ _)
  have ht_eps : |t| < ε / C := hdist.trans_le (min_le_right _ _)
  have hα_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_half).1]
  have ht_abs : 0 < |t| := abs_pos.mpr ht_ne
  have hrem := abs_binaryRenyiDiv_sub_linear_le hα_pos h1p hp
  rw [hlog_eq, sub_sub_cancel, add_sub_cancel_left] at hrem
  have hslope : t⁻¹ • (binaryRenyiDiv (1 + t) (1 - p) p - binaryRenyiDiv 1 (1 - p) p) -
      2 * p * (1 - p) * bernoulliLogOdds p ^ 2 =
      (binaryRenyiDiv (1 + t) (1 - p) p - binaryRenyiDiv 1 (1 - p) p -
        t * ((1 - p) * p / 2 * (2 * bernoulliLogOdds p) ^ 2)) / t := by
    rw [smul_eq_mul]; field_simp [ht_ne]
  rw [hslope, abs_div]
  have hle : |binaryRenyiDiv (1 + t) (1 - p) p - binaryRenyiDiv 1 (1 - p) p -
        t * ((1 - p) * p / 2 * (2 * bernoulliLogOdds p) ^ 2)| / |t| ≤
      (1 / 8 * |2 * bernoulliLogOdds p| ^ 3) * |t| := by
    rw [div_le_iff₀ ht_abs]
    exact hrem.trans_eq (by ring)
  have hlt_C : (1 / 8 * |2 * bernoulliLogOdds p| ^ 3) * |t| < C * |t| := by
    dsimp [C]; nlinarith [ht_abs]
  have hC_lt : C * |t| < ε := by
    have hm := mul_lt_mul_of_pos_left ht_eps hC_pos
    rwa [mul_div_cancel₀ ε hC_pos.ne'] at hm
  exact hle.trans_lt (hlt_C.trans hC_lt)

/-- **Ordentlich–Weinberger attainment at `q = 1 - p`** (line 836): for `0 < p < 1 / 2`,
`((1 - p) - p) ^ 2 / (2 * binaryRenyiDiv 1 (1 - p) p) = bernoulliKappa 1 p`. -/
theorem ratio_one_sub_eq_bernoulliKappa_one {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    ((1 - p) - p) ^ 2 / (2 * binaryRenyiDiv 1 (1 - p) p) = bernoulliKappa 1 p := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hL : 0 < Real.log ((1 - p) / p) := by
    rw [← bernoulliLogOdds_apply]; exact bernoulliLogOdds_pos ⟨hp0, hp2⟩
  have h12 : 1 - 2 * p ≠ 0 := by linarith
  rw [binaryRenyiDiv_one_one_sub hp, bernoulliKappa_one_eq hp,
    logMeanWeight_of_mem_Ioo_of_ne hp hp2.ne]
  have hnum : ((1 - p) - p) ^ 2 = (1 - 2 * p) * (1 - 2 * p) := by ring
  have hden : 2 * ((1 - 2 * p) * Real.log ((1 - p) / p)) =
      (1 - 2 * p) * (2 * Real.log ((1 - p) / p)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ h12, div_div, mul_comm (Real.log ((1 - p) / p)) 2]

/-- **Strict variance gap `p * (1 - p) < bernoulliKappa 1 p`** for `0 < p < 1 / 2`. -/
theorem mul_one_sub_lt_bernoulliKappa_one {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    p * (1 - p) < bernoulliKappa 1 p := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  set L : ℝ := bernoulliLogOdds p
  have hL_pos : 0 < L := bernoulliLogOdds_pos ⟨hp0, hp2⟩
  have hmono := strictMonoOn_kearnsSaulRatio hp0 hp2
  have hle_L : p * (1 - p) / 2 ≤ kearnsSaulRatio p L := by
    refine le_of_tendsto (tendsto_kearnsSaulRatio_nhdsGT_zero hp) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds hL_pos] with s hs_lt hs_pos
    exact (hmono ⟨hs_pos, by linarith⟩ ⟨hL_pos, by linarith⟩ hs_lt).le
  have hlt_2L : kearnsSaulRatio p L < kearnsSaulConst p := by
    have hlt := hmono ⟨hL_pos, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    rwa [kearnsSaulRatio_peak hp0 hp2, ← kearnsSaulConst_of_ne hp2.ne] at hlt
  rw [bernoulliKappa_one_eq_two_mul_kearnsSaulConst hp]
  linarith

/-- **Ordentlich–Weinberger strict uniqueness (`ratio_lt_bernoulliKappa_one_of_ne`, line 836)**:
for `0 < p < 1 / 2`, `q ∈ [0, 1]`, `q ≠ p`, and `q ≠ 1 - p`,
`(q - p) ^ 2 / (2 * binaryRenyiDiv 1 q p) < bernoulliKappa 1 p`. -/
theorem ratio_lt_bernoulliKappa_one_of_ne {p q : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2)
    (hq : q ∈ Icc (0 : ℝ) 1) (hq_p : q ≠ p) (hq_sym : q ≠ 1 - p) :
    (q - p) ^ 2 / (2 * binaryRenyiDiv 1 q p) < bernoulliKappa 1 p := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  set c : ℝ := kearnsSaulConst p
  have hc_pos : 0 < c := kearnsSaulConst_pos hp
  set s : ℝ := (q - p) / (2 * c)
  have hs_ne0 : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hq_p) (mul_pos two_pos hc_pos).ne'
  have hs_ne2L : s ≠ 2 * bernoulliLogOdds p := by
    intro heq
    have hc_eq : 2 * c = (1 - 2 * p) / (2 * bernoulliLogOdds p) := by
      dsimp [c]; rw [kearnsSaulConst_of_ne hp2.ne]; ring
    have hL_ne : bernoulliLogOdds p ≠ 0 := (bernoulliLogOdds_pos ⟨hp0, hp2⟩).ne'
    have hqp : q - p = 2 * bernoulliLogOdds p * (2 * c) :=
      (div_eq_iff (mul_pos two_pos hc_pos).ne').mp heq
    rw [hc_eq] at hqp
    have hqp' : q - p = 1 - 2 * p := by field_simp [hL_ne] at hqp ⊢; linarith
    exact hq_sym (by linarith)
  have hcgf_lt : bernoulliCenteredCgf p s < c * s ^ 2 := by
    rcases lt_or_gt_of_ne hs_ne0 with hs_neg | hs_pos
    · set t : ℝ := -s
      have ht_pos : 0 < t := neg_pos.mpr hs_neg
      let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
      have hmgf := bernoulli_neg_mgf_lt_pos (p := pI) hp0 hp2 ht_pos
      rw [mgf_sub_bernoulliMeasure, mgf_sub_bernoulliMeasure, Real.exp_lt_exp] at hmgf
      have hks := bernoulliCenteredCgf_le_kearnsSaul hp t
      have hst : (-t : ℝ) = s := neg_neg s
      rw [hst] at hmgf
      exact hmgf.trans_le (by dsimp [c, t] at hks ⊢; linarith [show (-s) ^ 2 = s ^ 2 by ring])
    · rcases lt_or_gt_of_ne hs_ne2L with hlt | hgt
      · have hm := strictMonoOn_kearnsSaulRatio hp0 hp2 ⟨hs_pos, hlt.le⟩
          ⟨mul_pos two_pos (bernoulliLogOdds_pos ⟨hp0, hp2⟩), le_rfl⟩ hlt
        rw [kearnsSaulRatio_peak hp0 hp2, ← kearnsSaulConst_of_ne hp2.ne,
          kearnsSaulRatio_apply, div_lt_iff₀ (sq_pos_of_pos hs_pos)] at hm
        exact hm
      · have hm := strictAntiOn_kearnsSaulRatio hp0 hp2 (Set.mem_Ici.mpr le_rfl)
          (Set.mem_Ici.mpr hgt.le) hgt
        rw [kearnsSaulRatio_peak hp0 hp2, ← kearnsSaulConst_of_ne hp2.ne,
          kearnsSaulRatio_apply, div_lt_iff₀ (sq_pos_of_pos hs_pos)] at hm
        exact hm
  have hd_pos : 0 < binaryRenyiDiv 1 q p := binaryRenyiDiv_pos_of_ne one_pos hq hp hq_p
  have hleg := mul_sub_bernoulliCenteredCgf_le_binaryRenyiDiv_one hq hp s
  have hquad_eq : s * (q - p) - c * s ^ 2 = (q - p) ^ 2 / (4 * c) := by
    dsimp [s]; field_simp [hc_pos.ne']; ring
  have hd_gt : (q - p) ^ 2 / (4 * c) < binaryRenyiDiv 1 q p := by linarith
  rw [bernoulliKappa_one_eq_two_mul_kearnsSaulConst hp, div_lt_iff₀ (mul_pos two_pos hd_pos)]
  have hmul := (div_lt_iff₀ (by positivity : 0 < 4 * c)).mp hd_gt
  dsimp [c] at hmul; linarith

end OrdentlichWeinbergerAndRenyiExpansion

/-! ### 3. First-order Danskin expansion of `bernoulliKappa α p` at `α = 1` -/

section KappaExpansion

private lemma continuousOn_binaryRenyiDiv_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun q ↦ binaryRenyiDiv 1 q p) (Icc 0 1) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hform : EqOn (fun q : ℝ ↦ q * Real.log q - q * Real.log p +
      (1 - q) * Real.log (1 - q) - (1 - q) * Real.log (1 - p))
      (fun q ↦ binaryRenyiDiv 1 q p) (Icc 0 1) := by
    intro q hq
    dsimp only
    rw [binaryRenyiDiv_one_eq_log hq hp]
    have h1 : q * Real.log (q / p) = q * Real.log q - q * Real.log p := by
      rcases hq.1.eq_or_lt with rfl | hq0
      · simp
      · rw [Real.log_div hq0.ne' hp.1.ne']; ring
    have h2 : (1 - q) * Real.log ((1 - q) / (1 - p)) =
        (1 - q) * Real.log (1 - q) - (1 - q) * Real.log (1 - p) := by
      rcases hq.2.eq_or_lt with rfl | hq1
      · simp
      · rw [Real.log_div (sub_pos.mpr hq1).ne' h1p.ne']; ring
    linarith
  have hc : Continuous (fun q : ℝ ↦ q * Real.log q - q * Real.log p +
      (1 - q) * Real.log (1 - q) - (1 - q) * Real.log (1 - p)) :=
    (((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).sub
      ((continuous_const.sub continuous_id).mul continuous_const))
  exact hc.continuousOn.congr hform.symm

private lemma continuousOn_binaryRenyiDiv_of_ne_one {α p : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun q ↦ binaryRenyiDiv α q p) (Icc 0 1) := by
  have hc_inner : ContinuousOn (fun q : ℝ ↦
      q ^ α * p ^ (1 - α) + (1 - q) ^ α * (1 - p) ^ (1 - α)) (Icc 0 1) :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).mul continuous_const).add
      (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα.le).mul
        continuous_const)).continuousOn
  have hc_log : ContinuousOn (fun q : ℝ ↦
      Real.log (q ^ α * p ^ (1 - α) + (1 - q) ^ α * (1 - p) ^ (1 - α)) / (α - 1)) (Icc 0 1) :=
    (hc_inner.log fun q hq ↦ (binaryHellingerSum_pos_aux α hq hp).ne').div_const (α - 1)
  exact hc_log.congr fun q hq ↦ binaryRenyiDiv_eq_log hα hα₁ hq hp
where
  binaryHellingerSum_pos_aux (α : ℝ) {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
      (hp : p ∈ Ioo (0 : ℝ) 1) :
      0 < q ^ α * p ^ (1 - α) + (1 - q) ^ α * (1 - p) ^ (1 - α) := by
    rcases hq.1.eq_or_lt with rfl | hq0
    · have h2 : 0 < (1 - (0 : ℝ)) ^ α * (1 - p) ^ (1 - α) := by
        simp [Real.rpow_pos_of_pos (sub_pos.mpr hp.2)]
      linarith [mul_nonneg (Real.rpow_nonneg le_rfl α) (Real.rpow_nonneg hp.1.le (1 - α))]
    · linarith [mul_pos (Real.rpow_pos_of_pos hq0 α) (Real.rpow_pos_of_pos hp.1 (1 - α)),
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hq.2) α)
          (Real.rpow_nonneg (sub_pos.mpr hp.2).le (1 - α))]

private lemma tendsto_binaryRenyiDiv_nhds_one {q p : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun α ↦ binaryRenyiDiv α q p) (𝓝 1) (𝓝 (binaryRenyiDiv 1 q p)) := by
  rcases hq.1.eq_or_lt with rfl | hq0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [lt_mem_nhds one_pos] with α hα
    rw [binaryRenyiDiv_zero_left hα hp, binaryRenyiDiv_zero_left one_pos hp]
  rcases hq.2.eq_or_lt with rfl | hq1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [lt_mem_nhds one_pos] with α hα
    rw [binaryRenyiDiv_one_left hα hp, binaryRenyiDiv_one_left one_pos hp]
  · refine Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ?_
    set L : ℝ := Real.log (q * (1 - p) / (p * (1 - q)))
    let C : ℝ := |q * (1 - q) / 2 * L ^ 2| + 1 / 8 * |L| ^ 3 + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨min (1 / 2) (min 1 (ε / C)),
      lt_min (by norm_num) (lt_min one_pos (div_pos hε hC_pos)), fun {α} hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hd_half : |α - 1| < 1 / 2 := hdist.trans_le (min_le_left _ _)
    have hd_one : |α - 1| ≤ 1 := (hdist.trans_le (min_le_right _ _)).le.trans (min_le_left _ _)
    have hd_eps : |α - 1| < ε / C :=
      hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hα_pos : 0 < α := by linarith [(abs_lt.mp hd_half).1]
    have hrem := abs_binaryRenyiDiv_sub_linear_le hα_pos ⟨hq0, hq1⟩ hp
    have htri : |binaryRenyiDiv α q p - binaryRenyiDiv 1 q p| ≤
        |(α - 1) * (q * (1 - q) / 2 * L ^ 2)| + 1 / 8 * |L| ^ 3 * |α - 1| ^ 2 := by
      have habs := abs_add_le
        (binaryRenyiDiv α q p - binaryRenyiDiv 1 q p - (α - 1) * (q * (1 - q) / 2 * L ^ 2))
        ((α - 1) * (q * (1 - q) / 2 * L ^ 2))
      rw [sub_add_cancel, add_comm] at habs
      exact habs.trans (add_le_add le_rfl (by simpa [L] using hrem))
    have hsq : |α - 1| ^ 2 ≤ |α - 1| := by nlinarith [abs_nonneg (α - 1)]
    have hle_C : |binaryRenyiDiv α q p - binaryRenyiDiv 1 q p| ≤ C * |α - 1| := by
      rw [abs_mul] at htri
      refine htri.trans ?_
      dsimp [C]
      nlinarith [abs_nonneg (α - 1), pow_nonneg (abs_nonneg L) 3]
    have hC_lt : C * |α - 1| < ε := by
      have hm := mul_lt_mul_of_pos_left hd_eps hC_pos
      rwa [mul_div_cancel₀ ε hC_pos.ne'] at hm
    exact hle_C.trans_lt hC_lt

/-- Region 2 (near `q = p`): there exist `α₂ ∈ (0, 1)`, `η₀ > 0`, and `M₂ < bernoulliKappa 1 p`
such that for all `α ≥ α₂` and all `q ∈ [0, 1]` with `0 < |q - p| ≤ η₀`,
`(q - p) ^ 2 / (2 * binaryRenyiDiv α q p) ≤ M₂`. -/
private lemma exists_near_diag_bound {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    ∃ α₂ ∈ Ioo (0 : ℝ) 1, ∃ η₀ > (0 : ℝ), ∃ M₂ < bernoulliKappa 1 p,
      ∀ {α q : ℝ}, α₂ ≤ α → q ∈ Icc (0 : ℝ) 1 → q ≠ p → |q - p| ≤ η₀ →
        (q - p) ^ 2 / (2 * binaryRenyiDiv α q p) ≤ M₂ := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  set v : ℝ := p * (1 - p)
  have hv_pos : 0 < v := mul_pos hp0 (by linarith)
  set K₁ : ℝ := bernoulliKappa 1 p
  have hv_lt : v < K₁ := mul_one_sub_lt_bernoulliKappa_one hp0 hp2
  set M₁ : ℝ := (2 * v + K₁) / 3
  have hv_lt_M₁ : v < M₁ := by dsimp [M₁]; linarith
  have hM₁_lt : M₁ < K₁ := by dsimp [M₁]; linarith
  have hM₁_pos : 0 < M₁ := hv_pos.trans hv_lt_M₁
  set α₂ : ℝ := (2 * M₁) / (M₁ + K₁)
  have hα₂_mem : α₂ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (mul_pos two_pos hM₁_pos) (by linarith),
    (div_lt_one (by linarith)).mpr (by linarith)⟩
  set M₂ : ℝ := M₁ / α₂
  have hM₂_eq : M₂ = (M₁ + K₁) / 2 := by
    dsimp [M₂, α₂]; field_simp [(by linarith : M₁ + K₁ ≠ 0), hM₁_pos.ne']
  have hM₂_lt : M₂ < K₁ := by rw [hM₂_eq]; linarith
  -- Choose η₀ small enough so the cubic variational test at α₂ gives (q - p)^2 / (2 d_α₂) ≤ M₂
  set gap : ℝ := 1 / (2 * v) - 1 / (2 * M₁)
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt (mul_pos two_pos hv_pos) (by linarith)
  set η₀ : ℝ := min (v ^ 2 * gap) (v ^ 3 * gap)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  refine ⟨α₂, hα₂_mem, η₀, hη₀_pos, M₂, hM₂_lt, fun {α q} hα q_mem hqp hdist ↦ ?_⟩
  have hmono := binaryRenyiDiv_mono hα₂_mem.1 hα q_mem hp
  have hd_pos := binaryRenyiDiv_pos_of_ne hα₂_mem.1 q_mem hp hqp
  suffices hα₂_bound : (q - p) ^ 2 / (2 * binaryRenyiDiv α₂ q p) ≤ M₂ by
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos two_pos hd_pos)
      (mul_le_mul_of_nonneg_left hmono zero_le_two)).trans hα₂_bound
  -- Apply `renyiDiv_div_ge_variational_test` at `α₂` with `bernoulliCenteredCoord p`
  let qI : unitInterval := ⟨q, q_mem⟩
  let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
  set l : ℝ := (q - p) / v
  have hvar := renyiDiv_div_ge_variational_test
    (absolutelyContinuous_bernoulliMeasure_of_mem_Ioo (bernoulliMeasure true false qI) (p := pI) hp)
    hα₂_mem (measurable_bernoulliCenteredCoord p) (bernoulliCenteredCoord_mem_Icc p) l
  rw [← binaryRenyiDiv_eq_toReal_renyiDiv α₂ qI pI] at hvar
  -- Express both logs via `bernoulliCenteredCgf`
  have hlog_p : Real.log (∫ x, Real.exp (α₂ * l * bernoulliCenteredCoord p x)
      ∂bernoulliMeasure true false pI) = bernoulliCenteredCgf p (α₂ * l) := by
    have hcgf := cgf_bernoulliCenteredCoord pI (α₂ * l)
    change Real.log (∫ x, Real.exp ((α₂ * l) * bernoulliCenteredCoord (pI : ℝ) x)
      ∂bernoulliMeasure true false pI) = bernoulliCenteredCgf (pI : ℝ) (α₂ * l) at hcgf
    simpa only [mul_assoc] using hcgf
  have hlog_q : Real.log (∫ x, Real.exp ((α₂ - 1) * l * bernoulliCenteredCoord p x)
      ∂bernoulliMeasure true false qI) =
      (α₂ - 1) * l * (q - p) + bernoulliCenteredCgf q ((α₂ - 1) * l) := by
    have hshift (x : Bool) : (α₂ - 1) * l * bernoulliCenteredCoord p x =
        (α₂ - 1) * l * (q - p) + (α₂ - 1) * l * bernoulliCenteredCoord q x := by
      simp [bernoulliCenteredCoord_apply]; ring
    simp_rw [hshift, Real.exp_add, integral_const_mul]
    have hcgf_q := cgf_bernoulliCenteredCoord qI ((α₂ - 1) * l)
    have hmgf_pos : 0 < ∫ x, Real.exp ((α₂ - 1) * l * bernoulliCenteredCoord q x)
        ∂bernoulliMeasure true false qI := by
      change 0 < mgf (bernoulliCenteredCoord (qI : ℝ))
        (bernoulliMeasure true false qI) ((α₂ - 1) * l)
      rw [mgf_bernoulliCenteredCoord]; exact Real.exp_pos _
    rw [Real.log_mul (Real.exp_pos _).ne' hmgf_pos.ne', Real.log_exp]
    exact congrArg ((α₂ - 1) * l * (q - p) + ·) hcgf_q
  rw [hlog_q, hlog_p] at hvar
  have h1α₂_neg : α₂ - 1 < 0 := sub_neg.mpr hα₂_mem.2
  have h1α₂_pos : 0 < 1 - α₂ := sub_pos.mpr hα₂_mem.2
  -- Bound both CGFs via `abs_bernoulliCenteredCgf_sub_quad_le`
  have hcgf_q_le : bernoulliCenteredCgf q ((α₂ - 1) * l) ≤
      q * (1 - q) / 2 * ((α₂ - 1) * l) ^ 2 + 1 / 8 * |(α₂ - 1) * l| ^ 3 := by
    linarith [(abs_le.mp (abs_bernoulliCenteredCgf_sub_quad_le q_mem ((α₂ - 1) * l))).2]
  have hcgf_p_le : bernoulliCenteredCgf p (α₂ * l) ≤
      v / 2 * (α₂ * l) ^ 2 + 1 / 8 * |α₂ * l| ^ 3 := by
    linarith [(abs_le.mp (abs_bernoulliCenteredCgf_sub_quad_le ⟨hp.1.le, hp.2.le⟩ (α₂ * l))).2]
  have hterm1 : l * (q - p) - (1 - α₂) / 2 * (q * (1 - q)) * l ^ 2 -
      (1 - α₂) ^ 2 / 8 * |l| ^ 3 ≤
      1 / (α₂ - 1) * ((α₂ - 1) * l * (q - p) + bernoulliCenteredCgf q ((α₂ - 1) * l)) := by
    have hdiv := mul_le_mul_of_nonpos_left
      (add_le_add (le_refl ((α₂ - 1) * l * (q - p))) hcgf_q_le)
      (one_div_nonpos.mpr h1α₂_neg.le)
    refine le_trans (le_of_eq ?_) hdiv
    rw [abs_mul, abs_of_neg h1α₂_neg]
    have hfac : (α₂ - 1) * l * (q - p) +
        (q * (1 - q) / 2 * ((α₂ - 1) * l) ^ 2 + 1 / 8 * (-(α₂ - 1) * |l|) ^ 3) =
        (α₂ - 1) * (l * (q - p) - (1 - α₂) / 2 * (q * (1 - q)) * l ^ 2 -
          (1 - α₂) ^ 2 / 8 * |l| ^ 3) := by ring
    rw [hfac, ← mul_assoc (1 / (α₂ - 1)), one_div_mul_cancel h1α₂_neg.ne, one_mul]
  have hterm2 : -(α₂ / 2 * v * l ^ 2 + α₂ ^ 2 / 8 * |l| ^ 3) ≤
      -(1 / α₂ * bernoulliCenteredCgf p (α₂ * l)) := by
    refine neg_le_neg ?_
    rw [one_div_mul_eq_div, div_le_iff₀ hα₂_mem.1]
    refine hcgf_p_le.trans_eq ?_
    rw [abs_mul, abs_of_pos hα₂_mem.1, mul_pow]; ring
  -- Bound |q * (1 - q) - v| ≤ |q - p| and combine
  have hqv_diff : q * (1 - q) - v ≤ |q - p| := by
    have hid : q * (1 - q) - v = (q - p) * (1 - p - q) := by dsimp [v]; ring
    have h1pq : |1 - p - q| ≤ 1 := abs_le.mpr
      ⟨by linarith [hp.2, q_mem.2], by linarith [hp.1, q_mem.1]⟩
    calc q * (1 - q) - v ≤ |q * (1 - q) - v| := le_abs_self _
      _ = |q - p| * |1 - p - q| := by rw [hid, abs_mul]
      _ ≤ |q - p| * 1 := mul_le_mul_of_nonneg_left h1pq (abs_nonneg _)
      _ = |q - p| := mul_one _
  have hsum_coeff : (1 - α₂) ^ 2 + α₂ ^ 2 ≤ 1 := by
    nlinarith [hα₂_mem.1, hα₂_mem.2]
  have hl_abs : |l| = |q - p| / v := by dsimp [l]; rw [abs_div, abs_of_pos hv_pos]
  have hd_lower : (q - p) ^ 2 / (2 * M₁) ≤ binaryRenyiDiv α₂ q p / α₂ := by
    have hcomb : l * (q - p) - v / 2 * l ^ 2 - (1 - α₂) / 2 * |q - p| * l ^ 2 - 1 / 8 * |l| ^ 3 ≤
        binaryRenyiDiv α₂ q p / α₂ := by
      have hsub_le : (1 - α₂) / 2 * (q * (1 - q)) * l ^ 2 + α₂ / 2 * v * l ^ 2 ≤
          v / 2 * l ^ 2 + (1 - α₂) / 2 * |q - p| * l ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqv_diff (div_nonneg h1α₂_pos.le zero_le_two)) (sq_nonneg l)
        linarith
      have hcub_le : ((1 - α₂) ^ 2 + α₂ ^ 2) / 8 * |l| ^ 3 ≤ 1 / 8 * |l| ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg l) 3)
      linarith [hvar, hterm1, hterm2, hsub_le, hcub_le]
    refine le_trans ?_ hcomb
    have hl_eval : l * (q - p) - v / 2 * l ^ 2 = (q - p) ^ 2 / (2 * v) := by
      dsimp [l]; field_simp [hv_pos.ne']; ring
    have herr1 : (1 - α₂) / 2 * |q - p| * l ^ 2 ≤ gap / 2 * (q - p) ^ 2 := by
      have h1 : (1 - α₂) / 2 ≤ 1 / 2 := by linarith [hα₂_mem.1]
      have h2 : |q - p| ≤ v ^ 2 * gap := hdist.trans (min_le_left _ _)
      have hl_sq : l ^ 2 = (q - p) ^ 2 / v ^ 2 := by dsimp [l]; rw [div_pow]
      rw [hl_sq]
      calc (1 - α₂) / 2 * |q - p| * ((q - p) ^ 2 / v ^ 2)
          ≤ 1 / 2 * (v ^ 2 * gap) * ((q - p) ^ 2 / v ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (sq_nonneg _) (sq_nonneg _))
            exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = gap / 2 * (q - p) ^ 2 := by field_simp [hv_pos.ne']
    have herr2 : 1 / 8 * |l| ^ 3 ≤ gap / 2 * (q - p) ^ 2 := by
      have h2 : |q - p| ≤ v ^ 3 * gap := hdist.trans (min_le_right _ _)
      have hl_cub : |l| ^ 3 = |q - p| * ((q - p) ^ 2 / v ^ 3) := by
        rw [hl_abs, div_pow, pow_succ', sq_abs]; ring
      rw [hl_cub]
      calc 1 / 8 * (|q - p| * ((q - p) ^ 2 / v ^ 3))
          ≤ 1 / 2 * ((v ^ 3 * gap) * ((q - p) ^ 2 / v ^ 3)) := by
            have hnn : 0 ≤ (q - p) ^ 2 / v ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg hv_pos.le 3)
            have hm1 : |q - p| * ((q - p) ^ 2 / v ^ 3) ≤
                (v ^ 3 * gap) * ((q - p) ^ 2 / v ^ 3) := mul_le_mul_of_nonneg_right h2 hnn
            linarith [mul_nonneg (abs_nonneg (q - p)) hnn]
        _ = gap / 2 * (q - p) ^ 2 := by field_simp [hv_pos.ne']
    have hgoal_eq : (q - p) ^ 2 / (2 * v) - gap / 2 * (q - p) ^ 2 - gap / 2 * (q - p) ^ 2 =
        (q - p) ^ 2 / (2 * M₁) := by dsimp [gap]; ring
    linarith [hl_eval, herr1, herr2, hgoal_eq]
  rw [div_le_iff₀ (mul_pos two_pos hd_pos)]
  have hm := (div_le_div_iff₀ (mul_pos two_pos hM₁_pos) hα₂_mem.1).mp hd_lower
  dsimp [M₂]
  have hrew : M₁ / α₂ * (2 * binaryRenyiDiv α₂ q p) =
      2 * M₁ * binaryRenyiDiv α₂ q p / α₂ := by ring
  rw [hrew, le_div_iff₀ hα₂_mem.1]
  linarith

/-- Region 3 (compact complement away from `p` and `1 - p`): there exist `α₃ ∈ (0, 1)` and
`M₃ < bernoulliKappa 1 p` such that for all `α ≥ α₃` and all `q ∈ [0, 1]` with
`η₀ ≤ |q - p|` and `η ≤ |q - (1 - p)|`, `(q - p) ^ 2 / (2 * binaryRenyiDiv α q p) ≤ M₃`. -/
private lemma exists_away_bound {p η₀ η : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2)
    (hη₀ : 0 < η₀) (hη : 0 < η) :
    ∃ α₃ ∈ Ioo (0 : ℝ) 1, ∃ M₃ < bernoulliKappa 1 p,
      ∀ {α q : ℝ}, α₃ ≤ α → q ∈ Icc (0 : ℝ) 1 → η₀ ≤ |q - p| → η ≤ |q - (1 - p)| →
        (q - p) ^ 2 / (2 * binaryRenyiDiv α q p) ≤ M₃ := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  let K : Set ℝ := {q ∈ Icc (0 : ℝ) 1 | η₀ ≤ |q - p| ∧ η ≤ |q - (1 - p)|}
  have hK_eq : K = Icc 0 1 ∩ ({q | η₀ ≤ |q - p|} ∩ {q | η ≤ |q - (1 - p)|}) := rfl
  have hK_closed : IsClosed ({q : ℝ | η₀ ≤ |q - p|} ∩ {q : ℝ | η ≤ |q - (1 - p)|}) :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hK_comp : IsCompact K := by
    rw [hK_eq]; exact isCompact_Icc.inter_right hK_closed
  by_cases hK_ne : K.Nonempty
  · let F₁ : ℝ → ℝ := fun q ↦ (q - p) ^ 2 / (2 * binaryRenyiDiv 1 q p)
    have hF₁_cont : ContinuousOn F₁ K := by
      refine ((continuous_id.sub continuous_const).pow 2).continuousOn.div
        (continuousOn_const.mul ((continuousOn_binaryRenyiDiv_one hp).mono fun _ hq ↦ hq.1)) ?_
      intro q hq
      have hqp : q ≠ p := fun heq ↦ by subst heq; simp [K] at hq; linarith [hq.1]
      exact (mul_pos two_pos (binaryRenyiDiv_pos_of_ne one_pos hq.1 hp hqp)).ne'
    obtain ⟨q_max, hq_max_K, hq_max⟩ := hK_comp.exists_isMaxOn hK_ne hF₁_cont
    have hq_max_lt : F₁ q_max < bernoulliKappa 1 p := by
      refine ratio_lt_bernoulliKappa_one_of_ne hp0 hp2 hq_max_K.1 ?_ ?_
      · intro heq; subst heq; simp [K] at hq_max_K; linarith [hq_max_K]
      · intro heq; subst heq; simp [K] at hq_max_K; linarith [hq_max_K.2]
    set M₃ : ℝ := (F₁ q_max + bernoulliKappa 1 p) / 2
    have hM₃_gt : F₁ q_max < M₃ := by dsimp [M₃]; linarith
    have hM₃_lt : M₃ < bernoulliKappa 1 p := by dsimp [M₃]; linarith
    -- Pointwise convergence as α → 1⁻ gives an open subcover of K
    have hpt : ∀ q₀ : ℝ, ∃ α ∈ Ioo (0 : ℝ) 1, ∃ U : Set ℝ, IsOpen U ∧
        (q₀ ∈ K → q₀ ∈ U ∧ ∀ q ∈ K ∩ U, (q - p) ^ 2 / (2 * binaryRenyiDiv α q p) ≤ M₃) := by
      intro q₀
      by_cases hq₀ : q₀ ∈ K
      · have hq₀_p : q₀ ≠ p := fun heq ↦ by subst heq; simp [K] at hq₀; linarith [hq₀.1]
        have hd_pos : 0 < binaryRenyiDiv 1 q₀ p := binaryRenyiDiv_pos_of_ne one_pos hq₀.1 hp hq₀_p
        have htend : Tendsto (fun α ↦ (q₀ - p) ^ 2 / (2 * binaryRenyiDiv α q₀ p))
            (𝓝 1) (𝓝 (F₁ q₀)) :=
          tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_binaryRenyiDiv_nhds_one hq₀.1 hp))
            (mul_pos two_pos hd_pos).ne'
        have hev := (tendsto_order.mp htend).2 M₃ ((hq_max hq₀).trans_lt hM₃_gt)
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
        let α₀ : ℝ := max (1 / 2) (1 - δ / 2)
        have hα₀_mem : α₀ ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
        have hdist : dist α₀ 1 < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hα₀_mem.2)]
          have hge : 1 - δ / 2 ≤ α₀ := le_max_right _ _
          linarith
        have hval_lt : (q₀ - p) ^ 2 / (2 * binaryRenyiDiv α₀ q₀ p) < M₃ := hball hdist
        let G : ℝ → ℝ := fun q ↦ (q - p) ^ 2 / (2 * binaryRenyiDiv α₀ q p)
        have hG_cont : ContinuousOn G K := by
          refine ((continuous_id.sub continuous_const).pow 2).continuousOn.div
            (continuousOn_const.mul
              ((continuousOn_binaryRenyiDiv_of_ne_one hα₀_mem.1 hα₀_mem.2.ne hp).mono
                fun _ hq ↦ hq.1)) ?_
          intro q hq
          have hqp : q ≠ p := fun heq ↦ by subst heq; simp [K] at hq; linarith [hq.1]
          exact (mul_pos two_pos (binaryRenyiDiv_pos_of_ne hα₀_mem.1 hq.1 hp hqp)).ne'
        obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hG_cont (Iio M₃) isOpen_Iio
        have hq₀_U : q₀ ∈ U := by
          have hmem : q₀ ∈ G ⁻¹' Iio M₃ ∩ K := ⟨hval_lt, hq₀⟩
          rw [hU_eq] at hmem; exact hmem.1
        refine ⟨α₀, hα₀_mem, U, hU_open, fun _ ↦ ⟨hq₀_U, fun q hq ↦ ?_⟩⟩
        have hmem : q ∈ U ∩ K := ⟨hq.2, hq.1⟩
        rw [← hU_eq] at hmem
        exact hmem.1.le
      · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Set.univ, isOpen_univ, fun h ↦ absurd h hq₀⟩
    choose αf hαf Uf hUf_open hUf_prop using hpt
    obtain ⟨t, ht_sub, hcov⟩ :=
      hK_comp.elim_nhds_subcover Uf fun q hq ↦ (hUf_open q).mem_nhds (hUf_prop q hq).1
    let α₃ : ℝ := Finset.sup' (insert q_max t) (Finset.insert_nonempty _ _) αf
    have hα₃_mem : α₃ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (hαf q_max).1 (Finset.le_sup' αf (Finset.mem_insert_self q_max t)),
        (Finset.sup'_lt_iff _).mpr fun q _ ↦ (hαf q).2⟩
    refine ⟨α₃, hα₃_mem, M₃, hM₃_lt, fun {α q} hα hqIcc h1 h2 ↦ ?_⟩
    have hqK : q ∈ K := ⟨hqIcc, h1, h2⟩
    obtain ⟨q₀, hq₀_t, hq_U⟩ := Set.mem_iUnion₂.mp (hcov hqK)
    have hq₀_K : q₀ ∈ K := ht_sub q₀ hq₀_t
    have hα_ge : αf q₀ ≤ α := (Finset.le_sup' αf (Finset.mem_insert_of_mem hq₀_t)).trans hα
    have hqp : q ≠ p := fun heq ↦ by subst heq; simp at h1; linarith
    have hd_pos := binaryRenyiDiv_pos_of_ne (hαf q₀).1 hqIcc hp hqp
    have hmono := binaryRenyiDiv_mono (hαf q₀).1 hα_ge hqIcc hp
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos two_pos hd_pos)
      (mul_le_mul_of_nonneg_left hmono zero_le_two)).trans ((hUf_prop q₀ hq₀_K).2 q ⟨hqK, hq_U⟩)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 0, bernoulliKappa_one_pos hp,
      fun {_ q} _ hq h1 h2 ↦ ?_⟩
    exfalso; exact hK_ne ⟨q, hq, h1, h2⟩

private lemma ratio_diff_alg {q p D₁ Dα A R α : ℝ} (hD₁ : D₁ ≠ 0) (hDα : Dα ≠ 0)
    (hR : R = Dα - D₁ - (α - 1) * A) :
    (q - p) ^ 2 / (2 * Dα) - (q - p) ^ 2 / (2 * D₁) +
        (α - 1) * ((q - p) ^ 2 * A / (2 * D₁ ^ 2)) =
      (q - p) ^ 2 * (-R * D₁ + (α - 1) * A * (Dα - D₁)) / (2 * D₁ ^ 2 * Dα) := by
  subst hR; field_simp; ring

private lemma near_opt_ratio_remainder (p q α D₁ Dα A R m_D A_max B_max C_err K₁ ε : ℝ)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hqIoo : q ∈ Ioo (0 : ℝ) 1)
    (hm_D_pos : 0 < m_D) (hD₁_ge : m_D ≤ D₁) (hDα_ge : m_D / 2 ≤ Dα)
    (hA_nn : 0 ≤ A_max) (hB_nn : 0 ≤ B_max) (hAf_nn : 0 ≤ A) (hAf_le : A ≤ A_max)
    (hR_eq : R = Dα - D₁ - (α - 1) * A) (hR_le : |R| ≤ B_max * |α - 1| ^ 2)
    (hdiff_D : |Dα - D₁| ≤ (A_max + B_max) * |α - 1|)
    (hC_err : C_err = (B_max * m_D + (A_max + B_max) ^ 2) / m_D ^ 3 + 1)
    (ht_pos : 0 < |α - 1|) (hd_eps : |α - 1| < ε / (2 * C_err))
    (hΦ_close : |(q - p) ^ 2 * A / (2 * D₁ ^ 2) - p * (1 - p)| ≤ ε / 2)
    (hF1_le : (q - p) ^ 2 / (2 * D₁) ≤ K₁) :
    (q - p) ^ 2 / (2 * Dα) ≤ K₁ - (α - 1) * (p * (1 - p)) + ε * |α - 1| := by
  have hD₁_pos : 0 < D₁ := hm_D_pos.trans_le hD₁_ge
  have hDα_pos : 0 < Dα := (half_pos hm_D_pos).trans_le hDα_ge
  have hC_err_pos : 0 < C_err := by rw [hC_err]; positivity
  have halg : (q - p) ^ 2 / (2 * Dα) - (q - p) ^ 2 / (2 * D₁) +
      (α - 1) * ((q - p) ^ 2 * A / (2 * D₁ ^ 2)) =
      (q - p) ^ 2 * (-R * D₁ + (α - 1) * A * (Dα - D₁)) / (2 * D₁ ^ 2 * Dα) :=
    ratio_diff_alg hD₁_pos.ne' hDα_pos.ne' hR_eq
  have hqp_sq_le : (q - p) ^ 2 ≤ 1 := by
    have hab : |q - p| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hqIoo.1, hp.2], by linarith [hqIoo.2, hp.1]⟩
    simpa using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hnum_le : |(q - p) ^ 2 * (-R * D₁ + (α - 1) * A * (Dα - D₁))| ≤
      (B_max * D₁ + A_max * (A_max + B_max)) * |α - 1| ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_right hqp_sq_le (abs_nonneg _)).trans ?_
    rw [one_mul]
    have ht1 : |-R * D₁ + (α - 1) * A * (Dα - D₁)| ≤
        |R| * D₁ + |α - 1| * A * |Dα - D₁| := by
      refine (abs_add_le (-R * D₁) ((α - 1) * A * (Dα - D₁))).trans ?_
      rw [abs_mul, abs_neg, abs_of_nonneg hD₁_pos.le, abs_mul, abs_mul, abs_of_nonneg hAf_nn]
    refine ht1.trans ?_
    have hterm_a : |R| * D₁ ≤ B_max * D₁ * |α - 1| ^ 2 := by nlinarith [hR_le, hD₁_pos]
    have hterm_b : |α - 1| * A * |Dα - D₁| ≤ A_max * (A_max + B_max) * |α - 1| ^ 2 := by
      have hm1 : A * |Dα - D₁| ≤ A_max * ((A_max + B_max) * |α - 1|) :=
        mul_le_mul hAf_le hdiff_D (abs_nonneg _) (hAf_nn.trans hAf_le)
      have hm2 := mul_le_mul_of_nonneg_left hm1 ht_pos.le
      linarith [show |α - 1| * (A_max * ((A_max + B_max) * |α - 1|)) =
        A_max * (A_max + B_max) * |α - 1| ^ 2 by ring]
    linarith
  have hrem_F : |(q - p) ^ 2 / (2 * Dα) - (q - p) ^ 2 / (2 * D₁) +
      (α - 1) * ((q - p) ^ 2 * A / (2 * D₁ ^ 2))| ≤ C_err * |α - 1| ^ 2 := by
    rw [halg, abs_div, abs_of_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hD₁_pos)) hDα_pos)]
    have hden_ge : m_D ^ 2 * D₁ ≤ 2 * D₁ ^ 2 * Dα := by
      have h1 : m_D * D₁ ≤ D₁ ^ 2 := by nlinarith [hD₁_ge, hD₁_pos]
      have h2 : m_D ≤ 2 * Dα := by linarith [hDα_ge]
      nlinarith [mul_le_mul h1 h2 hm_D_pos.le (sq_nonneg D₁)]
    refine (div_le_div_of_nonneg_left (abs_nonneg _)
      (mul_pos (sq_pos_of_pos hm_D_pos) hD₁_pos) hden_ge).trans ?_
    refine (div_le_div_of_nonneg_right hnum_le
      (mul_pos (sq_pos_of_pos hm_D_pos) hD₁_pos).le).trans ?_
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hm_D_pos) hD₁_pos), hC_err]
    have hAB_le : A_max * (A_max + B_max) ≤ (A_max + B_max) ^ 2 := by nlinarith
    have hsimp : ((B_max * m_D + (A_max + B_max) ^ 2) / m_D ^ 3 + 1) * |α - 1| ^ 2 *
        (m_D ^ 2 * D₁) =
        (B_max * D₁ + (A_max + B_max) ^ 2 * (D₁ / m_D) + m_D ^ 2 * D₁) * |α - 1| ^ 2 := by
      field_simp [hm_D_pos.ne']
    rw [hsimp]
    have hrat1 : 1 ≤ D₁ / m_D := (one_le_div hm_D_pos).mpr hD₁_ge
    nlinarith [mul_le_mul_of_nonneg_left hrat1 (sq_nonneg (A_max + B_max)),
      mul_pos (sq_pos_of_pos hm_D_pos) hD₁_pos, sq_nonneg |α - 1|]
  have herr_lt : C_err * |α - 1| ^ 2 < ε / 2 * |α - 1| := by
    have hm := (lt_div_iff₀ (mul_pos two_pos hC_err_pos)).mp hd_eps
    nlinarith [ht_pos]
  have hΦ_err :
      |(α - 1) * ((q - p) ^ 2 * A / (2 * D₁ ^ 2) - p * (1 - p))| ≤ ε / 2 * |α - 1| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hΦ_close (abs_nonneg _)
  linarith [(abs_le.mp hrem_F).2, (abs_le.mp hΦ_err).1, (abs_le.mp hΦ_err).2, hF1_le]

private noncomputable def nearOptLf (p q : ℝ) : ℝ :=
  Real.log (q * (1 - p) / (p * (1 - q)))

private noncomputable def nearOptAf (p q : ℝ) : ℝ :=
  q * (1 - q) / 2 * nearOptLf p q ^ 2

private noncomputable def nearOptPhi (p q : ℝ) : ℝ :=
  (q - p) ^ 2 * nearOptAf p q / (2 * binaryRenyiDiv 1 q p ^ 2)

private lemma continuousAt_nearOptPhi {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    ContinuousAt (nearOptPhi p) (1 - p) ∧ nearOptPhi p (1 - p) = p * (1 - p) := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have h1p : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  have hLf_1p : nearOptLf p (1 - p) = 2 * bernoulliLogOdds p := by
    dsimp [nearOptLf]
    rw [sub_sub_cancel, show (1 - p) * (1 - p) / (p * p) = ((1 - p) / p) ^ 2 by ring,
      Real.log_pow, bernoulliLogOdds_apply]; push_cast; rfl
  have hΦ_1p : nearOptPhi p (1 - p) = p * (1 - p) := by
    dsimp [nearOptPhi, nearOptAf]
    rw [hLf_1p, binaryRenyiDiv_one_one_sub hp, bernoulliLogOdds_apply]
    have hL_ne : Real.log ((1 - p) / p) ≠ 0 := by
      rw [← bernoulliLogOdds_apply]; exact (bernoulliLogOdds_pos ⟨hp0, hp2⟩).ne'
    have h12_ne : 1 - 2 * p ≠ 0 := by linarith
    have hnum_eq : ((1 - p) - p) ^ 2 * ((1 - p) * (1 - (1 - p)) / 2 *
        (2 * Real.log ((1 - p) / p)) ^ 2) =
        p * (1 - p) * (2 * ((1 - 2 * p) * Real.log ((1 - p) / p)) ^ 2) := by ring
    rw [hnum_eq, mul_div_cancel_right₀ _
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 (mul_ne_zero h12_ne hL_ne)))]
  have hLf_contAt : ContinuousAt (nearOptLf p) (1 - p) := by
    refine ContinuousAt.log ?_ ?_
    · exact ((continuousAt_id.mul continuousAt_const).div
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
        (by rw [sub_sub_cancel]; exact (mul_pos hp0 hp0).ne'))
    · rw [sub_sub_cancel]; exact (div_pos (mul_pos h1p.1 h1p.1) (mul_pos hp0 hp0)).ne'
  have hAf_contAt : ContinuousAt (nearOptAf p) (1 - p) :=
    ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).div_const 2).mul
      (hLf_contAt.pow 2)
  have hd1_contAt : ContinuousAt (fun q ↦ binaryRenyiDiv 1 q p) (1 - p) :=
    (continuousOn_binaryRenyiDiv_one hp).continuousAt (Icc_mem_nhds h1p.1 h1p.2)
  have hd1_pos_1p : 0 < binaryRenyiDiv 1 (1 - p) p :=
    binaryRenyiDiv_pos_of_ne one_pos ⟨h1p.1.le, h1p.2.le⟩ hp (by linarith)
  have hΦ_contAt : ContinuousAt (nearOptPhi p) (1 - p) :=
    (((continuousAt_id.sub continuousAt_const).pow 2).mul hAf_contAt).div
      (continuousAt_const.mul (hd1_contAt.pow 2))
      (mul_pos two_pos (sq_pos_of_pos hd1_pos_1p)).ne'
  exact ⟨hΦ_contAt, hΦ_1p⟩

/-- Region 1 (near `q = 1 - p`): for every `ε > 0`, there exist `η > 0` and `δ₁ > 0` such that
for all `q` with `|q - (1 - p)| ≤ η` and all `α` with `|α - 1| < δ₁`,
`(q - p) ^ 2 / (2 * binaryRenyiDiv α q p) ≤ bernoulliKappa 1 p - (α - 1) * (p * (1 - p)) +
  ε * |α - 1|`. -/
private lemma exists_near_opt_bound {p ε : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
      (∀ q, |q - (1 - p)| ≤ η → q ∈ Ioo (0 : ℝ) 1 ∧ q ≠ p) ∧
      ∀ {α q : ℝ}, |α - 1| < δ₁ → |q - (1 - p)| ≤ η →
        (q - p) ^ 2 / (2 * binaryRenyiDiv α q p) ≤
          bernoulliKappa 1 p - (α - 1) * (p * (1 - p)) + ε * |α - 1| := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  set η_max : ℝ := min (p / 2) ((1 - 2 * p) / 2)
  have hη_max_pos : 0 < η_max := lt_min (half_pos hp0) (half_pos (by linarith))
  obtain ⟨hΦ_contAt, hΦ_1p⟩ := continuousAt_nearOptPhi hp0 hp2
  obtain ⟨η₁, hη₁_pos, hΦ_close⟩ :=
    Metric.continuousAt_iff.mp hΦ_contAt (ε / 2) (half_pos hε)
  set η : ℝ := min η_max (η₁ / 2)
  have hη_pos : 0 < η := lt_min hη_max_pos (half_pos hη₁_pos)
  have hmem_Icc_sub {q : ℝ} (hq : |q - (1 - p)| ≤ η) :
      1 / 2 ≤ q ∧ q ≤ 1 - p / 2 ∧ (1 - 2 * p) / 2 ≤ q - p := by
    have hle_max : |q - (1 - p)| ≤ η_max := hq.trans (min_le_left _ _)
    have h1 : |q - (1 - p)| ≤ p / 2 := hle_max.trans (min_le_left _ _)
    have h2 : |q - (1 - p)| ≤ (1 - 2 * p) / 2 := hle_max.trans (min_le_right _ _)
    have hab1 := abs_le.mp h1
    have hab2 := abs_le.mp h2
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsafe : ∀ q, |q - (1 - p)| ≤ η → q ∈ Ioo (0 : ℝ) 1 ∧ q ≠ p := fun q hq ↦ by
    obtain ⟨hq_lo, hq_hi, hqp_lo⟩ := hmem_Icc_sub hq
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  -- Explicit uniform bounds on `[1/2, 1 - p/2]`:
  set m_D : ℝ := (1 - 2 * p) ^ 2 / 2
  have hm_D_pos : 0 < m_D := div_pos (sq_pos_of_pos (by linarith)) two_pos
  set M_L : ℝ := Real.log (2 / p ^ 2)
  have hM_L_pos : 0 < M_L := Real.log_pos ((one_lt_div (sq_pos_of_pos hp0)).mpr
    (by nlinarith [hp2]))
  -- Bound |nearOptLf p q| ≤ M_L and d_1(q ‖ p) ≥ m_D on |q - (1 - p)| ≤ η
  have hLf_bdd {q : ℝ} (hq : |q - (1 - p)| ≤ η) :
      0 ≤ nearOptLf p q ∧ nearOptLf p q ≤ M_L := by
    obtain ⟨hq_lo, hq_hi, _⟩ := hmem_Icc_sub hq
    have h1q_lo : p / 2 ≤ 1 - q := by linarith
    have h1q_pos : 0 < 1 - q := by linarith
    have hrat_ge1 : 1 ≤ q * (1 - p) / (p * (1 - q)) := by
      rw [one_le_div (mul_pos hp0 h1q_pos)]; nlinarith
    have hrat_le : q * (1 - p) / (p * (1 - q)) ≤ 2 / p ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hp0 h1q_pos) (sq_pos_of_pos hp0)]
      have hnum : q * (1 - p) ≤ 1 := by nlinarith [hp0, hq_hi]
      have hden : p ^ 2 / 2 ≤ p * (1 - q) := by nlinarith [hp0, h1q_lo]
      nlinarith [sq_pos_of_pos hp0]
    exact ⟨Real.log_nonneg hrat_ge1,
      Real.log_le_log (lt_of_lt_of_le one_pos hrat_ge1) hrat_le⟩
  have hd1_ge {q : ℝ} (hq : |q - (1 - p)| ≤ η) : m_D ≤ binaryRenyiDiv 1 q p := by
    obtain ⟨hq_lo, hq_hi, hqp_lo⟩ := hmem_Icc_sub hq
    let qI : unitInterval := ⟨q, ⟨by linarith, by linarith⟩⟩
    let pI : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
    have hpin := ofReal_two_mul_sq_sub_le_binaryKL qI pI
    have hfin := binaryKL_ne_top_of_pos_of_lt_one qI (q := pI) hp.1 hp.2
    have hreal := ENNReal.toReal_mono hfin hpin
    rw [ENNReal.toReal_ofReal (by positivity), ← binaryRenyiDiv_one_eq_toReal_binaryKL] at hreal
    have hsq : ((1 - 2 * p) / 2) ^ 2 ≤ (q - p) ^ 2 := pow_le_pow_left₀ (by linarith) hqp_lo 2
    dsimp [m_D]; linarith
  -- Choose δ₁ so that D_α ≥ m_D / 2 and the quadratic error is ≤ (ε / 2) * |α - 1|
  let B_max : ℝ := 1 / 8 * M_L ^ 3
  let A_max : ℝ := 1 / 8 * M_L ^ 2
  let C_err : ℝ := (B_max * m_D + (A_max + B_max) ^ 2) / m_D ^ 3 + 1
  have hC_err_pos : 0 < C_err := by dsimp [C_err, B_max, A_max]; positivity
  set δ₁ : ℝ := min (1 / 2) (min (m_D / (2 * (A_max + B_max + 1))) (ε / (2 * C_err)))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num)
    (lt_min (div_pos hm_D_pos (by dsimp [A_max, B_max]; positivity))
      (div_pos hε (mul_pos two_pos hC_err_pos)))
  refine ⟨η, hη_pos, δ₁, hδ₁_pos, hsafe, fun {α q} hα hq ↦ ?_⟩
  by_cases hα₁ : α = 1
  · subst hα₁
    obtain ⟨hqIoo, hqp⟩ := hsafe q hq
    simpa using ratio_le_bernoulliKappa one_pos hp ⟨hqIoo.1.le, hqIoo.2.le⟩ hqp
  · obtain ⟨hqIoo, hqp⟩ := hsafe q hq
    have hd_half : |α - 1| < 1 / 2 := hα.trans_le (min_le_left _ _)
    have hd_mD : |α - 1| < m_D / (2 * (A_max + B_max + 1)) :=
      (hα.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hd_eps : |α - 1| < ε / (2 * C_err) :=
      (hα.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hα_pos : 0 < α := by linarith [(abs_lt.mp hd_half).1]
    have ht_pos : 0 < |α - 1| := abs_pos.mpr (sub_ne_zero.mpr hα₁)
    have ht_le1 : |α - 1| ≤ 1 := by linarith
    set D₁ : ℝ := binaryRenyiDiv 1 q p
    set Dα : ℝ := binaryRenyiDiv α q p
    have hD₁_ge : m_D ≤ D₁ := hd1_ge hq
    obtain ⟨hLf0, hLf_le⟩ := hLf_bdd hq
    have hAf_nn : 0 ≤ nearOptAf p q := by
      dsimp [nearOptAf]
      exact mul_nonneg (div_nonneg (mul_nonneg hqIoo.1.le (sub_pos.mpr hqIoo.2).le) zero_le_two)
        (sq_nonneg _)
    have hAf_le : nearOptAf p q ≤ A_max := by
      dsimp [nearOptAf, A_max]
      have hq_qtr : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 - 2 * q)]
      have hL2 : nearOptLf p q ^ 2 ≤ M_L ^ 2 := pow_le_pow_left₀ hLf0 hLf_le 2
      nlinarith [sq_nonneg (nearOptLf p q)]
    have hrem := abs_binaryRenyiDiv_sub_linear_le hα_pos hqIoo hp
    change |Dα - D₁ - (α - 1) * nearOptAf p q| ≤
      1 / 8 * |nearOptLf p q| ^ 3 * |α - 1| ^ 2 at hrem
    have hB_le : 1 / 8 * |nearOptLf p q| ^ 3 ≤ B_max := by
      dsimp [B_max]
      rw [abs_of_nonneg hLf0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLf0 hLf_le 3) (by norm_num)
    set R : ℝ := Dα - D₁ - (α - 1) * nearOptAf p q
    have hR_le : |R| ≤ B_max * |α - 1| ^ 2 :=
      hrem.trans (mul_le_mul_of_nonneg_right hB_le (sq_nonneg _))
    have hdiff_D : |Dα - D₁| ≤ (A_max + B_max) * |α - 1| := by
      have htri : |Dα - D₁| ≤ |(α - 1) * nearOptAf p q| + |R| := by
        have hab := abs_add_le ((α - 1) * nearOptAf p q) R
        have heq : (α - 1) * nearOptAf p q + R = Dα - D₁ := by dsimp [R]; ring
        rwa [heq] at hab
      rw [abs_mul, abs_of_nonneg hAf_nn] at htri
      have hsq : |α - 1| ^ 2 ≤ |α - 1| := by nlinarith
      refine htri.trans ?_
      have hB_nn : 0 ≤ B_max := by dsimp [B_max]; positivity
      nlinarith [mul_le_mul_of_nonneg_left hAf_le ht_pos.le,
        mul_le_mul_of_nonneg_left hsq hB_nn]
    have hDα_ge : m_D / 2 ≤ Dα := by
      have h1 : |Dα - D₁| < m_D / 2 := by
        have hm := (lt_div_iff₀ (by dsimp [A_max, B_max]; positivity)).mp hd_mD
        have hlt2 : (A_max + B_max) * |α - 1| < |α - 1| * (2 * (A_max + B_max + 1)) / 2 := by
          nlinarith [ht_pos]
        exact hdiff_D.trans_lt (hlt2.trans (by linarith))
      linarith [(abs_lt.mp h1).1, hD₁_ge]
    have hΦ_close_pt :
        |(q - p) ^ 2 * nearOptAf p q / (2 * D₁ ^ 2) - p * (1 - p)| ≤ ε / 2 := by
      have hd_q : dist q (1 - p) < η₁ := by
        rw [Real.dist_eq]
        exact (hq.trans (min_le_right _ _)).trans_lt (half_lt_self hη₁_pos)
      have hclose := (hΦ_close hd_q).le
      have hPhi_eq : nearOptPhi p q = (q - p) ^ 2 * nearOptAf p q / (2 * D₁ ^ 2) := rfl
      rwa [Real.dist_eq, hPhi_eq, hΦ_1p] at hclose
    have hF1_le : (q - p) ^ 2 / (2 * D₁) ≤ bernoulliKappa 1 p :=
      ratio_le_bernoulliKappa one_pos hp ⟨hqIoo.1.le, hqIoo.2.le⟩ hqp
    exact near_opt_ratio_remainder p q α D₁ Dα (nearOptAf p q) R m_D A_max B_max C_err
      (bernoulliKappa 1 p) ε hp hqIoo hm_D_pos hD₁_ge hDα_ge
      (by dsimp [A_max]; positivity) (by dsimp [B_max]; positivity) hAf_nn hAf_le
      rfl hR_le hdiff_D rfl ht_pos hd_eps hΦ_close_pt hF1_le

/-- **First-order Danskin expansion of `bernoulliKappa` at `α = 1`
(`eq:kappa-expansion`, lines 841–844)**: for `0 < p < 1 / 2`,
$\left.\frac{d}{d\alpha} \kappa_\alpha(p)\right|_{\alpha = 1} = -p(1 - p)$. -/
theorem hasDerivAt_bernoulliKappa_at_one {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    HasDerivAt (fun α ↦ bernoulliKappa α p) (-p * (1 - p)) 1 := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have h1p : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1p_ne : 1 - p ≠ p := by linarith
  -- Lower comparison function `g_lo α := ((1 - p) - p)^2 / (2 * binaryRenyiDiv α (1 - p) p)`
  let g_lo : ℝ → ℝ := fun α ↦ ((1 - p) - p) ^ 2 / (2 * binaryRenyiDiv α (1 - p) p)
  have hg_lo_1 : g_lo 1 = bernoulliKappa 1 p := ratio_one_sub_eq_bernoulliKappa_one hp0 hp2
  have hd1_pos : 0 < binaryRenyiDiv 1 (1 - p) p :=
    binaryRenyiDiv_pos_of_ne one_pos h1p hp h1p_ne
  have hg_lo_deriv : HasDerivAt g_lo (-p * (1 - p)) 1 := by
    have hden_d : HasDerivAt (fun α ↦ 2 * binaryRenyiDiv α (1 - p) p)
        (4 * p * (1 - p) * bernoulliLogOdds p ^ 2) 1 :=
      ((hasDerivAt_binaryRenyiDiv_one_sub_at_one hp).const_mul 2).congr_deriv (by ring)
    refine ((hasDerivAt_const (1 : ℝ) (((1 - p) - p) ^ 2)).div hden_d
      (mul_pos two_pos hd1_pos).ne').congr_deriv ?_
    rw [binaryRenyiDiv_one_one_sub hp, ← bernoulliLogOdds_apply]
    have hL_ne : bernoulliLogOdds p ≠ 0 := (bernoulliLogOdds_pos ⟨hp0, hp2⟩).ne'
    have h12_ne : 1 - 2 * p ≠ 0 := by linarith
    field_simp [hL_ne, h12_ne]; ring
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  -- Lower bound from `hg_lo_deriv` at `ε / 2`
  have hg_lo_slope := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope_zero.mp hg_lo_deriv) (ε / 2) (half_pos hε)
  obtain ⟨δ_lo, hδ_lo, hlo_close⟩ := hg_lo_slope
  -- Upper bound from the 3 regions at `ε / 2`
  obtain ⟨α₂, hα₂_mem, η₀, hη₀_pos, M₂, hM₂_lt, hreg2⟩ := exists_near_diag_bound hp0 hp2
  obtain ⟨η, hη_pos, δ₁, hδ₁_pos, _, hreg1⟩ := exists_near_opt_bound hp0 hp2 (half_pos hε)
  obtain ⟨α₃, hα₃_mem, M₃, hM₃_lt, hreg3⟩ := exists_away_bound hp0 hp2 hη₀_pos hη_pos
  set gap_M : ℝ := bernoulliKappa 1 p - max M₂ M₃
  have hgap_M_pos : 0 < gap_M := by
    dsimp [gap_M]; rw [sub_pos]; exact max_lt hM₂_lt hM₃_lt
  set δ_gap : ℝ := gap_M / (p * (1 - p) + 1)
  have hδ_gap_pos : 0 < δ_gap := div_pos hgap_M_pos (by nlinarith [hp0, hp2])
  set δ_α : ℝ := min (1 - α₂) (1 - α₃)
  have hδ_α_pos : 0 < δ_α := lt_min (sub_pos.mpr hα₂_mem.2) (sub_pos.mpr hα₃_mem.2)
  set δ : ℝ := min (1 / 2) (min δ_lo (min δ₁ (min δ_α δ_gap)))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (lt_min hδ_lo (lt_min hδ₁_pos (lt_min hδ_α_pos hδ_gap_pos)))
  refine ⟨δ, hδ_pos, fun {t} ht0 hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist
  rw [Real.dist_eq]
  have ht_half : |t| < 1 / 2 := hdist.trans_le (min_le_left _ _)
  have ht_lo : |t| < δ_lo := (hdist.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have ht_1 : |t| < δ₁ :=
    ((hdist.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have ht_α : |t| < δ_α :=
    (((hdist.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
      (min_le_right _ _)).trans_le (min_le_left _ _)
  have ht_gap : |t| < δ_gap :=
    (((hdist.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
      (min_le_right _ _)).trans_le (min_le_right _ _)
  have hα_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_half).1]
  have hα_ge2 : α₂ ≤ 1 + t := by
    have h1 : |t| < 1 - α₂ := ht_α.trans_le (min_le_left _ _)
    linarith [(abs_lt.mp h1).1]
  have hα_ge3 : α₃ ≤ 1 + t := by
    have h1 : |t| < 1 - α₃ := ht_α.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp h1).1]
  have ht_ne : t ≠ 0 := ht0
  have ht_abs : 0 < |t| := abs_pos.mpr ht_ne
  -- Lower bound on `bernoulliKappa (1 + t) p`
  have hlo_pt := hlo_close ht0 (by rwa [Real.dist_eq, sub_zero])
  rw [Real.dist_eq, hg_lo_1, smul_eq_mul] at hlo_pt
  have hg_le_kap : g_lo (1 + t) ≤ bernoulliKappa (1 + t) p :=
    ratio_le_bernoulliKappa hα_pos hp h1p h1p_ne
  have hkap_lo :
      bernoulliKappa 1 p - t * (p * (1 - p)) - ε / 2 * |t| ≤ bernoulliKappa (1 + t) p := by
    have hab := (abs_lt.mp hlo_pt).1
    have hab2 := (abs_lt.mp hlo_pt).2
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · rw [abs_of_neg ht_neg]
      have hm := mul_lt_mul_of_neg_left hab2 ht_neg
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul] at hm
      linarith
    · rw [abs_of_pos ht_pos]
      have hm := mul_lt_mul_of_pos_left hab ht_pos
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul] at hm
      linarith
  -- Upper bound on `bernoulliKappa (1 + t) p` across all 3 regions
  have hM_bound : max M₂ M₃ ≤ bernoulliKappa 1 p - t * (p * (1 - p)) + ε / 2 * |t| := by
    have hm := (lt_div_iff₀ (by nlinarith [hp0, hp2] : 0 < p * (1 - p) + 1)).mp ht_gap
    have ht_lin : -|t| * (p * (1 - p)) ≤ t * (p * (1 - p)) :=
      mul_le_mul_of_nonneg_right (neg_abs_le t) (mul_pos hp0 (by linarith)).le
    have ht_lin2 : t * (p * (1 - p)) ≤ |t| * (p * (1 - p)) :=
      mul_le_mul_of_nonneg_right (le_abs_self t) (mul_pos hp0 (by linarith)).le
    dsimp [gap_M] at hm
    nlinarith [ht_abs, hε]
  have hkap_hi :
      bernoulliKappa (1 + t) p ≤ bernoulliKappa 1 p - t * (p * (1 - p)) + ε / 2 * |t| := by
    have htarget_nn : 0 ≤ bernoulliKappa 1 p - t * (p * (1 - p)) + ε / 2 * |t| := by
      have h1 : t * (p * (1 - p)) ≤ |t| * (p * (1 - p)) :=
        mul_le_mul_of_nonneg_right (le_abs_self t) (mul_pos hp0 (by linarith)).le
      have h2 : |t| * (p * (1 - p)) ≤ 1 / 2 * bernoulliKappa 1 p :=
        mul_le_mul ht_half.le (mul_one_sub_lt_bernoulliKappa_one hp0 hp2).le
          (mul_pos hp0 (by linarith)).le (by norm_num)
      linarith [bernoulliKappa_one_pos hp, mul_nonneg (half_pos hε).le ht_abs.le]
    refine bernoulliKappa_le_of_forall htarget_nn fun q hq hqp ↦ ?_
    by_cases h1 : |q - (1 - p)| ≤ η
    · simpa [add_sub_cancel_left] using
        hreg1 (α := 1 + t) (by simpa [add_sub_cancel_left] using ht_1) h1
    · push Not at h1
      by_cases h2 : |q - p| ≤ η₀
      · exact (hreg2 hα_ge2 hq hqp h2).trans ((le_max_left M₂ M₃).trans hM_bound)
      · push Not at h2
        exact (hreg3 hα_ge3 hq h2.le h1.le).trans ((le_max_right M₂ M₃).trans hM_bound)
  -- Combine lower and upper bounds into slope error `< ε`
  have hdiff_le :
      |bernoulliKappa (1 + t) p - bernoulliKappa 1 p - (-p * (1 - p)) * t| ≤ ε / 2 * |t| :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hslope_eq :
      t⁻¹ • (bernoulliKappa (1 + t) p - bernoulliKappa 1 p) - (-p * (1 - p)) =
        (bernoulliKappa (1 + t) p - bernoulliKappa 1 p - (-p * (1 - p)) * t) / t := by
    rw [smul_eq_mul]; field_simp [ht_ne]
  rw [hslope_eq, abs_div]
  have hdiv_le :
      |bernoulliKappa (1 + t) p - bernoulliKappa 1 p - (-p * (1 - p)) * t| / |t| ≤ ε / 2 :=
    (div_le_iff₀ ht_abs).mpr hdiff_le
  exact hdiv_le.trans_lt (half_lt_self hε)

end KappaExpansion

/-! ### 4. Proposition 3 (`prop:strict`) and Remark 3 (`α > 1` and `u = 1 - 2 * p`) -/

section StrictImprovement

private noncomputable def bernoulliFixedLambdaObj (p u α : ℝ) : ℝ :=
  let l₀ := u / bernoulliKappa 1 p
  l₀ * u - bernoulliKappa α p * l₀ ^ 2 / 2 + bernoulliCoordCorrection α p l₀

private lemma bernoulliFixedLambdaObj_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    bernoulliFixedLambdaObj p u 1 = bernoulliKLRate p u := by
  dsimp [bernoulliFixedLambdaObj]
  rw [bernoulliCoordCorrection_one, add_zero]
  exact bernoulliKLRate_eq_at_opt hp u

private lemma hasDerivAt_bernoulliFixedLambdaObj_at_one {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2)
    (u : ℝ) :
    let l₀ := u / bernoulliKappa 1 p
    HasDerivAt (bernoulliFixedLambdaObj p u)
      (-(l₀ ^ 2 / 2) * (bernoulliTiltedParam p l₀ * (1 - bernoulliTiltedParam p l₀) -
        p * (1 - p))) 1 := by
  set l₀ : ℝ := u / bernoulliKappa 1 p
  have hkap := hasDerivAt_bernoulliKappa_at_one hp0 hp2
  have hquad : HasDerivAt (fun α ↦ l₀ * u - bernoulliKappa α p * l₀ ^ 2 / 2)
      (p * (1 - p) * (l₀ ^ 2 / 2)) 1 :=
    ((hasDerivAt_const (1 : ℝ) (l₀ * u)).sub
      ((hkap.mul_const (l₀ ^ 2)).div_const 2)).congr_deriv (by ring)
  have hcorr := hasDerivAt_bernoulliCoordCorrection_at_one ⟨hp0.le, by linarith⟩ l₀
  exact (hquad.add hcorr).congr_deriv (by ring)

/-- Subcritical Rényi rate dominates `bernoulliKLRate` for `0 < p < 1 / 2` and `0 < u ≤ 1 - p`. -/
theorem bernoulliKLRate_le_bernoulliRenyiRate {p u : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2)
    (hu0 : 0 < u) (hu1 : u ≤ 1 - p) :
    bernoulliKLRate p u ≤ bernoulliRenyiRate p u := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  set l₀ : ℝ := u / bernoulliKappa 1 p
  have hl₀_pos : 0 < l₀ := div_pos hu0 (bernoulliKappa_one_pos hp)
  by_contra! hlt
  set ε : ℝ := bernoulliKLRate p u - bernoulliRenyiRate p u
  have hε : 0 < ε := sub_pos.mpr hlt
  have hcont := (hasDerivAt_bernoulliFixedLambdaObj_at_one hp0 hp2 u).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let α : ℝ := max (1 / 2) (1 - δ / 2)
  have hα_mem : α ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hdist : dist α 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hα_mem.2)]
    have hge : 1 - δ / 2 ≤ α := le_max_right _ _
    linarith
  have hobj_close := hclose hdist
  rw [Real.dist_eq, bernoulliFixedLambdaObj_one hp u] at hobj_close
  have hle := le_bernoulliRenyiRate (u := u) hp (by linarith) (by linarith) hα_mem hl₀_pos
  change bernoulliFixedLambdaObj p u α ≤ bernoulliRenyiRate p u at hle
  linarith [(abs_lt.mp hobj_close).1]

/-- **Proposition 3 (`prop:strict`, `eq:strict-improvement`, lines 701–707)**:
if `0 < p < 1 / 2` and `0 < u < 1 - 2 * p`, then
`bernoulliKLRate p u < bernoulliRenyiRate p u` ($I_{\mathrm{R}}(u) > I_D(u)$). -/
theorem bernoulliKLRate_lt_bernoulliRenyiRate {p u : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1 - 2 * p) :
    bernoulliKLRate p u < bernoulliRenyiRate p u := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  set L : ℝ := bernoulliLogOdds p
  have hL_pos : 0 < L := bernoulliLogOdds_pos ⟨hp0, hp2⟩
  set l₀ : ℝ := u / bernoulliKappa 1 p
  have hl₀_pos : 0 < l₀ := div_pos hu0 (bernoulliKappa_one_pos hp)
  have hl₀_eq : l₀ = 2 * L * u / (1 - 2 * p) := by
    dsimp [l₀, L]
    rw [bernoulliKappa_one_eq hp, logMeanWeight_of_mem_Ioo_of_ne hp hp2.ne,
      ← bernoulliLogOdds_apply]
    have h12 : 1 - 2 * p ≠ 0 := by linarith
    field_simp [hL_pos.ne', h12]
  have hl₀_lt : l₀ < 2 * L := by
    rw [hl₀_eq, div_lt_iff₀ (by linarith : 0 < 1 - 2 * p)]
    nlinarith
  have hq_gt_p : p < bernoulliTiltedParam p l₀ := by
    simpa [bernoulliTiltedParam_zero] using strictMono_bernoulliTiltedParam hp hl₀_pos
  have hq_lt_1p : bernoulliTiltedParam p l₀ < 1 - p := by
    simpa [L, bernoulliTiltedParam_two_mul_bernoulliLogOdds hp] using
      strictMono_bernoulliTiltedParam hp hl₀_lt
  set q₀ : ℝ := bernoulliTiltedParam p l₀
  have hvar_diff_pos : 0 < q₀ * (1 - q₀) - p * (1 - p) := by
    have hfac : q₀ * (1 - q₀) - p * (1 - p) = (q₀ - p) * (1 - p - q₀) := by ring
    rw [hfac]
    exact mul_pos (by linarith) (by linarith)
  set d' : ℝ := -(l₀ ^ 2 / 2) * (q₀ * (1 - q₀) - p * (1 - p))
  have hd'_neg : d' < 0 := by
    dsimp [d']
    have hl2 : 0 < l₀ ^ 2 / 2 := div_pos (sq_pos_of_pos hl₀_pos) two_pos
    nlinarith
  have hderiv : HasDerivAt (bernoulliFixedLambdaObj p u) d' 1 :=
    hasDerivAt_bernoulliFixedLambdaObj_at_one hp0 hp2 u
  obtain ⟨δ, hδ, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv) (-d' / 2) (by linarith)
  let t : ℝ := -min (1 / 2) (δ / 2)
  have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (by norm_num) (half_pos hδ))
  have ht_abs_lt_δ : |t| < δ := by
    rw [abs_of_neg ht_neg, neg_neg]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have ht_abs_le_half : |t| ≤ 1 / 2 := by
    rw [abs_of_neg ht_neg, neg_neg]
    exact min_le_left _ _
  let α : ℝ := 1 + t
  have hα_mem : α ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, by dsimp [α]; linarith⟩
    have hab := (abs_le.mp ht_abs_le_half).1
    dsimp [α]; linarith
  have hclose := hslope ht_neg.ne (by rwa [Real.dist_eq, sub_zero])
  rw [Real.dist_eq, smul_eq_mul, bernoulliFixedLambdaObj_one hp u] at hclose
  have hsl_neg : t⁻¹ * (bernoulliFixedLambdaObj p u α - bernoulliKLRate p u) < d' / 2 := by
    linarith [(abs_lt.mp hclose).2]
  have hobj_gt : bernoulliKLRate p u < bernoulliFixedLambdaObj p u α := by
    have hm := mul_lt_mul_of_neg_left hsl_neg ht_neg
    rw [← mul_assoc, mul_inv_cancel₀ ht_neg.ne, one_mul] at hm
    have hprod_pos : 0 < t * (d' / 2) := mul_pos_of_neg_of_neg ht_neg (by linarith)
    linarith
  have hle_sup : bernoulliFixedLambdaObj p u α ≤ bernoulliRenyiRate p u :=
    le_bernoulliRenyiRate (u := u) hp (by linarith) (by linarith) hα_mem hl₀_pos
  exact hobj_gt.trans_le hle_sup

/-- Strict exponential tail-bound improvement for `0 < n`, `0 < p < 1 / 2`, and
`0 < u < 1 - 2 * p`. -/
theorem exp_neg_mul_bernoulliRenyiRate_lt_klRate {n : ℕ} (hn : 0 < n) {p u : ℝ}
    (hp0 : 0 < p) (hp2 : p < 1 / 2) (hu0 : 0 < u) (hu1 : u < 1 - 2 * p) :
    Real.exp (-(n : ℝ) * bernoulliRenyiRate p u) <
      Real.exp (-(n : ℝ) * bernoulliKLRate p u) := by
  refine Real.exp_lt_exp.mpr ?_
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  nlinarith [bernoulliKLRate_lt_bernoulliRenyiRate hp0 hp2 hu0 hu1]

/-- **Remark 3 (`α > 1` strict improvement, lines 864–866)**:
if `0 < p < 1 / 2` and `1 - 2 * p < u ≤ 1 - p` (in particular for `1 - 2 * p < u < 1 - p`), then
`bernoulliKLRate p u < bernoulliRenyiRateGtOne p u`. -/
theorem bernoulliKLRate_lt_bernoulliRenyiRateGtOne {p u : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2)
    (hu_lo : 1 - 2 * p < u) (hu_hi : u ≤ 1 - p) :
    bernoulliKLRate p u < bernoulliRenyiRateGtOne p u := by
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  have hu0 : 0 < u := by linarith
  set L : ℝ := bernoulliLogOdds p
  have hL_pos : 0 < L := bernoulliLogOdds_pos ⟨hp0, hp2⟩
  set l₀ : ℝ := u / bernoulliKappa 1 p
  have hl₀_pos : 0 < l₀ := div_pos hu0 (bernoulliKappa_one_pos hp)
  have hl₀_eq : l₀ = 2 * L * u / (1 - 2 * p) := by
    dsimp [l₀, L]
    rw [bernoulliKappa_one_eq hp, logMeanWeight_of_mem_Ioo_of_ne hp hp2.ne,
      ← bernoulliLogOdds_apply]
    have h12 : 1 - 2 * p ≠ 0 := by linarith
    field_simp [hL_pos.ne', h12]
  have hl₀_gt : 2 * L < l₀ := by
    rw [hl₀_eq, lt_div_iff₀ (by linarith : 0 < 1 - 2 * p)]
    nlinarith
  have hq_gt_1p : 1 - p < bernoulliTiltedParam p l₀ := by
    simpa [L, bernoulliTiltedParam_two_mul_bernoulliLogOdds hp] using
      strictMono_bernoulliTiltedParam hp hl₀_gt
  set q₀ : ℝ := bernoulliTiltedParam p l₀
  have hvar_diff_neg : q₀ * (1 - q₀) - p * (1 - p) < 0 := by
    have hfac : q₀ * (1 - q₀) - p * (1 - p) = (q₀ - p) * (1 - p - q₀) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  set d' : ℝ := -(l₀ ^ 2 / 2) * (q₀ * (1 - q₀) - p * (1 - p))
  have hd'_pos : 0 < d' := by
    dsimp [d']
    have hl2 : 0 < l₀ ^ 2 / 2 := div_pos (sq_pos_of_pos hl₀_pos) two_pos
    nlinarith
  have hderiv : HasDerivAt (bernoulliFixedLambdaObj p u) d' 1 :=
    hasDerivAt_bernoulliFixedLambdaObj_at_one hp0 hp2 u
  obtain ⟨δ, hδ, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv) (d' / 2) (half_pos hd'_pos)
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have ht_lt_δ : |t| < δ := by
    rw [abs_of_pos ht_pos]; exact half_lt_self hδ
  let α : ℝ := 1 + t
  have hα_gt1 : 1 < α := by dsimp [α]; linarith
  have hclose := hslope ht_pos.ne' (by rwa [Real.dist_eq, sub_zero])
  rw [Real.dist_eq, smul_eq_mul, bernoulliFixedLambdaObj_one hp u] at hclose
  have hsl_pos : d' / 2 < t⁻¹ * (bernoulliFixedLambdaObj p u α - bernoulliKLRate p u) := by
    linarith [(abs_lt.mp hclose).1]
  have hobj_gt : bernoulliKLRate p u < bernoulliFixedLambdaObj p u α := by
    have hm := mul_lt_mul_of_pos_left hsl_pos ht_pos
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hm
    have hprod_pos : 0 < t * (d' / 2) := mul_pos ht_pos (half_pos hd'_pos)
    linarith
  have hle_sup : bernoulliFixedLambdaObj p u α ≤ bernoulliRenyiRateGtOne p u :=
    le_bernoulliRenyiRateGtOne (u := u) hp (by linarith) (by linarith) hα_gt1 hl₀_pos
  exact hobj_gt.trans_le hle_sup

/-- **Remark 3 (`u = 1 - 2 * p` coincidence for `0 < α < 1`, lines 866–867)**:
for `0 < p < 1 / 2`, `bernoulliRenyiRate p (1 - 2 * p) = bernoulliKLRate p (1 - 2 * p)`. -/
theorem bernoulliRenyiRate_one_sub_two_mul {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    bernoulliRenyiRate p (1 - 2 * p) = bernoulliKLRate p (1 - 2 * p) :=
  le_antisymm (bernoulliRenyiRate_one_sub_two_mul_le hp0 hp2)
    (bernoulliKLRate_le_bernoulliRenyiRate hp0 hp2 (by linarith) (by linarith))

/-- **Remark 3 (`u = 1 - 2 * p` coincidence for `1 < α`, lines 866–867)**:
for `0 < p < 1 / 2`, `bernoulliRenyiRateGtOne p (1 - 2 * p) = bernoulliKLRate p (1 - 2 * p)`. -/
theorem bernoulliRenyiRateGtOne_one_sub_two_mul {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    bernoulliRenyiRateGtOne p (1 - 2 * p) = bernoulliKLRate p (1 - 2 * p) :=
  le_antisymm (bernoulliRenyiRateGtOne_one_sub_two_mul_le hp0 hp2)
    (bernoulliKLRate_le_bernoulliRenyiRateGtOne ⟨hp0, by linarith⟩ (by linarith) (by linarith))

/-- **Remark 3 (`u = 1 - 2 * p` Chernoff coincidence for `0 < α < 1`, lines 866–867)**:
for `0 < p < 1 / 2`, `bernoulliRenyiRate p (1 - 2 * p)` equals
`(binaryKL ⟨1 - p, _⟩ ⟨p, _⟩).toReal`. -/
theorem bernoulliRenyiRate_one_sub_two_mul_eq_binaryKL {p : ℝ} (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    bernoulliRenyiRate p (1 - 2 * p) =
      (binaryKL ⟨1 - p, ⟨by linarith, by linarith⟩⟩ ⟨p, ⟨hp0.le, by linarith⟩⟩).toReal := by
  rw [bernoulliRenyiRate_one_sub_two_mul hp0 hp2, bernoulliKLRate_one_sub_two_mul hp0 hp2]

/-- **Remark 3 (`u = 1 - 2 * p` Chernoff coincidence for `1 < α`, lines 866–867)**:
for `0 < p < 1 / 2`, `bernoulliRenyiRateGtOne p (1 - 2 * p)` equals
`(binaryKL ⟨1 - p, _⟩ ⟨p, _⟩).toReal`. -/
theorem bernoulliRenyiRateGtOne_one_sub_two_mul_eq_binaryKL {p : ℝ} (hp0 : 0 < p)
    (hp2 : p < 1 / 2) :
    bernoulliRenyiRateGtOne p (1 - 2 * p) =
      (binaryKL ⟨1 - p, ⟨by linarith, by linarith⟩⟩ ⟨p, ⟨hp0.le, by linarith⟩⟩).toReal := by
  rw [bernoulliRenyiRateGtOne_one_sub_two_mul hp0 hp2, bernoulliKLRate_one_sub_two_mul hp0 hp2]

end StrictImprovement

end Papers.arxiv_2610_17736
