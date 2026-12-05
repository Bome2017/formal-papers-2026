module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Lu, Dengdong Fan, Shixun Zhang,
   Yonghong Tian, "PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest
   Descent", arXiv:2605.10335 (v2), https://arxiv.org/abs/2605.10335v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LpStrongConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Signed Power Transform, $\ell_p$ Geometry, and PowerStep Dynamics

Formalization of the signed power transform $\Phi_\beta(\mathbf{x}) = \mathrm{sign}(\mathbf{x})
\odot |\mathbf{x}|^\beta$, dual exponent $p = (1 + \beta)/\beta$ conjugate to $q = 1 + \beta$,
finite-dimensional $\ell_p$ comparisons and convexity bounds via `Convex.lpNorm`, $\ell_p$-norm
steepest descent, PowerStep dynamics, and dual-geometry perturbation bounds from
`arXiv:2605.10335v2`.

## Source correspondence (`arXiv:2605.10335v2`)

* Section 2.1: `lpSteepestDir`, `lpNorm_lpSteepestDir_eq_one`,
  `inner_lpSteepestDir_eq`, `inner_lpSteepestDir_le_of_lpNorm_le_one`.
* Section 2.2–2.3: `scalarSignedPower`, `continuous_scalarSignedPower`,
  `abs_scalarSignedPower_div`, `signedPower`, `continuous_signedPower`, `precondDiag`,
  `signedPower_apply_eq_precondDiag_mul`, `powerStepStep`, `powerStepRollout`,
  `powerStepRollout_momentum_unroll`, `powerStepRollout_constGrad_momentum`,
  `not_commute_signedPower_heavyBall`.
* Section 3 (`theory_main.tex`) and Appendix (`proofs.tex`,
  Lemma 1 `\label{lemma:holder}`): `dualExp`,
  `inner_signedPower_self`, `lpNorm_dual_signedPower`, `abs_scalarSignedPower_sub_le`,
  `lpNorm_dual_signedPower_sub_le`, `youngConst`, `two_rpow_mul_abs_le_half_rpow_add_youngConst`.
* Appendix (`proofs.tex`,
  and Lemmas 2–4 algebraic steps): `norm_le_lpNorm_one_add_beta`,
  `lpNorm_one_add_beta_le_dim_rpow_mul_norm`, `lpNorm_dual_le_norm`, `lpNorm_top_le_iff`,
  `norm_le_dim_rpow_mul_lpNorm_dual`, `lpNorm_one_add_beta_rpow_le_dim_rpow_mul_norm_rpow`,
  `norm_sq_le_rpow_mul_lpNorm_rpow`, `lpNorm_add_rpow_le`, `lpNorm_sum_rpow_le_weighted`,
  `sum_mul_pow_le_div_sq`.
-/

public section

open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2605_10335

/-! ### Section 1: Scalar Signed Power Transform -/

/-- The scalar signed power transform $\phi_\beta(x) = \mathrm{sign}(x) |x|^\beta$. -/
noncomputable def scalarSignedPower (β x : ℝ) : ℝ :=
  Real.sign x * |x| ^ β

theorem scalarSignedPower_def (β x : ℝ) :
    scalarSignedPower β x = Real.sign x * |x| ^ β := by rfl

@[simp, grind =]
theorem scalarSignedPower_zero (β : ℝ) : scalarSignedPower β 0 = 0 := by simp [scalarSignedPower]

theorem scalarSignedPower_of_pos {β x : ℝ} (hx : 0 < x) : scalarSignedPower β x = x ^ β := by
  rw [scalarSignedPower, Real.sign_of_pos hx, abs_of_pos hx, one_mul]

theorem scalarSignedPower_of_neg {β x : ℝ} (hx : x < 0) :
    scalarSignedPower β x = -((-x) ^ β) := by
  rw [scalarSignedPower, Real.sign_of_neg hx, abs_of_neg hx, neg_one_mul]

theorem scalarSignedPower_of_nonneg {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    scalarSignedPower β x = x ^ β := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hβ.ne']
  · exact scalarSignedPower_of_pos hx_pos

@[simp, grind =]
theorem scalarSignedPower_neg (β x : ℝ) :
    scalarSignedPower β (-x) = -scalarSignedPower β x := by
  rw [scalarSignedPower, Real.sign_neg, abs_neg, neg_mul, ← scalarSignedPower]

private theorem sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

private theorem sign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

private theorem abs_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

theorem abs_scalarSignedPower {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    |scalarSignedPower β x| = |x| ^ β := by
  by_cases hx : x = 0
  · subst hx; simp [Real.zero_rpow hβ.ne']
  · rw [scalarSignedPower, abs_mul, abs_sign_of_ne_zero hx, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) β)]

theorem abs_scalarSignedPower_div {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    |scalarSignedPower β x| / |scalarSignedPower β y| = (|x| / |y|) ^ β := by
  rw [abs_scalarSignedPower hβ, abs_scalarSignedPower hβ,
    Real.div_rpow (abs_nonneg x) (abs_nonneg y)]

theorem mul_scalarSignedPower {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    x * scalarSignedPower β x = |x| ^ (1 + β) := by
  by_cases hx : x = 0
  · subst hx; simp [Real.zero_rpow (show (1 + β : ℝ) ≠ 0 by linarith)]
  · calc
      x * scalarSignedPower β x
          = (Real.sign x * |x|) * (Real.sign x * |x| ^ β) := by rw [sign_mul_abs, scalarSignedPower]
      _ = Real.sign x ^ 2 * (|x| ^ (1 : ℝ) * |x| ^ β) := by rw [Real.rpow_one]; ring
      _ = |x| ^ (1 + β) := by
            rw [sign_sq_of_ne_zero hx, one_mul, ← Real.rpow_add (abs_pos.mpr hx)]

theorem scalarSignedPower_sq {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    scalarSignedPower β x ^ 2 = |x| ^ (2 * β) := by
  rw [← sq_abs, abs_scalarSignedPower hβ, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg x),
    mul_comm]

@[simp, grind =]
theorem scalarSignedPower_beta_zero (x : ℝ) : scalarSignedPower 0 x = Real.sign x := by
  rw [scalarSignedPower, Real.rpow_zero, mul_one]

@[simp, grind =]
theorem scalarSignedPower_beta_one (x : ℝ) : scalarSignedPower 1 x = x := by
  rw [scalarSignedPower, Real.rpow_one, sign_mul_abs]

theorem scalarSignedPower_eq_abs_rpow_sub_one_mul_of_ne_zero {β x : ℝ} (hx : x ≠ 0) :
    scalarSignedPower β x = |x| ^ (β - 1) * x := by
  have h : |x| ^ β = |x| ^ (β - 1) * |x| := by
    conv_lhs => rw [← sub_add_cancel β 1, Real.rpow_add (abs_pos.mpr hx), Real.rpow_one]
  rw [scalarSignedPower, h]
  calc
    Real.sign x * (|x| ^ (β - 1) * |x|) = |x| ^ (β - 1) * (Real.sign x * |x|) := by ring
    _ = |x| ^ (β - 1) * x := by rw [sign_mul_abs]

theorem scalarSignedPower_eq_abs_rpow_sub_one_mul {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    scalarSignedPower β x = |x| ^ (β - 1) * x := by
  by_cases hx : x = 0
  · subst hx; rw [scalarSignedPower_of_nonneg hβ le_rfl, Real.zero_rpow hβ.ne', mul_zero]
  · exact scalarSignedPower_eq_abs_rpow_sub_one_mul_of_ne_zero hx

/-- Continuity of the scalar signed power transform for $\beta > 0$. -/
theorem continuous_scalarSignedPower {β : ℝ} (hβ : 0 < β) :
    Continuous (scalarSignedPower β) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hEq : scalarSignedPower β =ᶠ[nhds x] fun y ↦ -((-y) ^ β) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using scalarSignedPower_of_neg hy
    exact (((Real.continuous_rpow_const hβ.le).comp continuous_neg).neg.continuousAt).congr hEq.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε ^ (1 / β), Real.rpow_pos_of_pos hε (1 / β), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, scalarSignedPower_zero, sub_zero, abs_scalarSignedPower hβ]
    rw [Real.dist_eq, sub_zero] at hy
    calc
      |y| ^ β < (ε ^ (1 / β)) ^ β := Real.rpow_lt_rpow (abs_nonneg y) hy hβ
      _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  · have hEq : scalarSignedPower β =ᶠ[nhds x] fun y ↦ y ^ β := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using scalarSignedPower_of_pos hy
    exact ((Real.continuous_rpow_const hβ.le).continuousAt).congr hEq.symm

private theorem self_le_rpow_of_le_one {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : s ≤ s ^ β := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp [Real.zero_rpow hβ0.ne']
  · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs_pos hs1 hβ1

private theorem rpow_sub_le_sub_rpow {β u v : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu : 0 ≤ u) (huv : u ≤ v) : v ^ β - u ^ β ≤ (v - u) ^ β := by
  rcases eq_or_lt_of_le (le_trans hu huv) with rfl | hv_pos
  · have hu0 : u = 0 := le_antisymm huv hu
    subst hu0; simp [Real.zero_rpow hβ0.ne']
  · have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    have hsum : (1 : ℝ) ≤ ((v - u) / v) ^ β + (u / v) ^ β := by
      calc
        (1 : ℝ) = (v - u) / v + u / v := by rw [← add_div, sub_add_cancel, div_self hv_pos.ne']
        _ ≤ ((v - u) / v) ^ β + (u / v) ^ β := add_le_add
            (self_le_rpow_of_le_one hβ0 hβ1 (div_nonneg hvu hv_pos.le)
              ((div_le_one hv_pos).mpr (sub_le_self v hu)))
            (self_le_rpow_of_le_one hβ0 hβ1 (div_nonneg hu hv_pos.le)
              ((div_le_one hv_pos).mpr huv))
    rw [Real.div_rpow hvu hv_pos.le, Real.div_rpow hu hv_pos.le, ← add_div] at hsum
    linarith [(le_div_iff₀ (Real.rpow_pos_of_pos hv_pos β)).mp hsum]

private theorem abs_rpow_sub_rpow_le {β u v : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : |u ^ β - v ^ β| ≤ |u - v| ^ β := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hu huv hβ0.le)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    exact rpow_sub_le_sub_rpow hβ0 hβ1 hu huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv hvu hβ0.le)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact rpow_sub_le_sub_rpow hβ0 hβ1 hv hvu

private theorem rpow_add_rpow_le_two_rpow_mul {β u v : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : u ^ β + v ^ β ≤ (2 : ℝ) ^ (1 - β) * (u + v) ^ β := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with hzero | huv_pos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0 hv0; simp [Real.zero_rpow hβ0.ne']
  · have hbound (x : ℝ) (hx : 0 ≤ x) : x ^ β ≤ β * x + (1 - β) := by
      simpa using Real.geom_mean_le_arith_mean2_weighted hβ0.le (sub_nonneg.mpr hβ1)
        hx zero_le_one (add_sub_cancel β 1)
    have h1 := hbound (2 * u / (u + v)) (div_nonneg (mul_nonneg zero_le_two hu) huv_pos.le)
    have h2 := hbound (2 * v / (u + v)) (div_nonneg (mul_nonneg zero_le_two hv) huv_pos.le)
    have hsum : (2 * u / (u + v)) ^ β + (2 * v / (u + v)) ^ β ≤ 2 := by
      have : β * (2 * u / (u + v)) + (1 - β) + (β * (2 * v / (u + v)) + (1 - β)) = 2 := by
        field_simp [huv_pos.ne']; ring
      linarith
    rw [Real.div_rpow (mul_nonneg zero_le_two hu) huv_pos.le,
      Real.div_rpow (mul_nonneg zero_le_two hv) huv_pos.le,
      Real.mul_rpow zero_le_two hu, Real.mul_rpow zero_le_two hv, ← add_div, ← mul_add] at hsum
    have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos huv_pos β)).mp hsum
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos two_pos β)
    calc
      (2 : ℝ) ^ β * (u ^ β + v ^ β) ≤ 2 * (u + v) ^ β := hmul
      _ = (2 : ℝ) ^ β * ((2 : ℝ) ^ (1 - β) * (u + v) ^ β) := by
        rw [← mul_assoc, ← Real.rpow_add two_pos, add_sub_cancel, Real.rpow_one]

/-- Scalar Hölder continuity of the signed power transform:
$|\phi_\beta(a) - \phi_\beta(b)| \le 2^{1-\beta} |a - b|^\beta$ for $\beta \in (0, 1]$. -/
theorem abs_scalarSignedPower_sub_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (a b : ℝ) :
    |scalarSignedPower β a - scalarSignedPower β b| ≤ (2 : ℝ) ^ (1 - β) * |a - b| ^ β := by
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - β) := by
    simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (sub_nonneg.mpr hβ1)
  have hnn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      |scalarSignedPower β x - scalarSignedPower β y| ≤ (2 : ℝ) ^ (1 - β) * |x - y| ^ β := by
    rw [scalarSignedPower_of_nonneg hβ0 hx, scalarSignedPower_of_nonneg hβ0 hy]
    exact (abs_rpow_sub_rpow_le hβ0 hβ1 hx hy).trans <| by
      simpa [one_mul] using mul_le_mul_of_nonneg_right h2ge1 (Real.rpow_nonneg (abs_nonneg _) β)
  have hopp {x y : ℝ} (hx : 0 ≤ x) (hy : y < 0) :
      |scalarSignedPower β x - scalarSignedPower β y| ≤ (2 : ℝ) ^ (1 - β) * |x - y| ^ β := by
    have hny : 0 ≤ -y := by linarith
    rw [scalarSignedPower_of_nonneg hβ0 hx, scalarSignedPower_of_neg hy, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (Real.rpow_nonneg hx β) (Real.rpow_nonneg hny β)),
      show |x - y| = x + (-y) by rw [sub_eq_add_neg, abs_of_nonneg (add_nonneg hx hny)]]
    exact rpow_add_rpow_le_two_rpow_mul hβ0 hβ1 hx hny
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · exact hnn ha hb
  · exact hopp ha hb
  · rw [abs_sub_comm, abs_sub_comm a b]; exact hopp hb ha
  · have h := hnn (x := -a) (y := -b) (by linarith) (by linarith)
    rw [scalarSignedPower_neg, scalarSignedPower_neg,
      show -scalarSignedPower β a - -scalarSignedPower β b =
        -(scalarSignedPower β a - scalarSignedPower β b) by ring, abs_neg,
      show -a - -b = -(a - b) by ring, abs_neg] at h
    exact h

/-! ### Section 2: Dual Exponent and Explicit Young's Inequality -/

/-- The dual exponent $p = (1 + \beta) / \beta$ conjugate to $q = 1 + \beta$. -/
noncomputable def dualExp (β : ℝ) : ℝ :=
  (1 + β) / β

theorem dualExp_def (β : ℝ) : dualExp β = (1 + β) / β := by rfl

theorem dualExp_pos {β : ℝ} (hβ : 0 < β) : 0 < dualExp β := div_pos (by linarith) hβ

theorem two_le_dualExp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : 2 ≤ dualExp β := by
  rw [dualExp, le_div_iff₀ hβ0]; linarith

theorem one_lt_dualExp {β : ℝ} (hβ : 0 < β) : 1 < dualExp β := by
  rw [dualExp, one_lt_div hβ]; linarith

theorem mul_dualExp {β : ℝ} (hβ : β ≠ 0) : β * dualExp β = 1 + β := by
  rw [dualExp]; field_simp [hβ]

theorem holderConjugate_one_add_dualExp {β : ℝ} (hβ : 0 < β) :
    (1 + β).HolderConjugate (dualExp β) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  have h1 : (1 + β : ℝ) ≠ 0 := by linarith
  rw [dualExp]
  field_simp [hβ.ne', h1]

theorem ennreal_holderConjugate_one_add_dualExp {β : ℝ} (hβ : 0 < β) :
    ENNReal.HolderConjugate (ENNReal.ofReal (1 + β)) (ENNReal.ofReal (dualExp β)) :=
  (holderConjugate_one_add_dualExp hβ).ennrealOfReal

/-- Explicit Young constant $K_\beta = \frac{\beta}{2} \left(\frac{2^{2-\beta}}{1+\beta}\right)
^{(1+\beta)/\beta}$. -/
noncomputable def youngConst (β : ℝ) : ℝ :=
  (β / 2) * ((2 : ℝ) ^ (2 - β) / (1 + β)) ^ ((1 + β) / β)

theorem youngConst_def (β : ℝ) :
    youngConst β = (β / 2) * ((2 : ℝ) ^ (2 - β) / (1 + β)) ^ ((1 + β) / β) := by rfl

theorem youngConst_pos {β : ℝ} (hβ : 0 < β) : 0 < youngConst β := by
  rw [youngConst_def]
  exact mul_pos (div_pos hβ two_pos)
    (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos two_pos _) (by linarith)) _)

/-- Explicit scalar Young's inequality:
$2^{1-\beta} |a| |n|^\beta \le \frac{1}{2} |a|^{1+\beta} + K_\beta |n|^{1+\beta}$. -/
theorem two_rpow_mul_abs_le_half_rpow_add_youngConst {β : ℝ} (hβ0 : 0 < β) (a n : ℝ) :
    (2 : ℝ) ^ (1 - β) * |a| * |n| ^ β ≤
      (1 / 2) * |a| ^ (1 + β) + youngConst β * |n| ^ (1 + β) := by
  let q : ℝ := 1 + β; let p : ℝ := dualExp β
  have hq : 0 < q := by dsimp [q]; linarith
  let c : ℝ := (q / 2) ^ (1 / q)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hq two_pos) (1 / q)
  let u : ℝ := c * |a|; let v : ℝ := ((2 : ℝ) ^ (1 - β) / c) * |n| ^ β
  have huv : u * v = (2 : ℝ) ^ (1 - β) * |a| * |n| ^ β := by
    dsimp [u, v]; field_simp [hc_pos.ne']
  have hu : |u| ^ q / q = (1 / 2) * |a| ^ q := by
    rw [abs_of_nonneg (mul_nonneg hc_pos.le (abs_nonneg a)),
      Real.mul_rpow hc_pos.le (abs_nonneg a),
      show c ^ q = q / 2 by
        dsimp [c]; rw [← Real.rpow_mul (div_pos hq two_pos).le, one_div_mul_cancel hq.ne',
          Real.rpow_one]]
    field_simp [hq.ne']
  have hv : |v| ^ p / p = youngConst β * |n| ^ q := by
    have hcn : 0 ≤ (2 : ℝ) ^ (1 - β) / c := div_nonneg (Real.rpow_nonneg zero_le_two _) hc_pos.le
    rw [abs_of_nonneg (mul_nonneg hcn (Real.rpow_nonneg (abs_nonneg n) β)),
      Real.mul_rpow hcn (Real.rpow_nonneg (abs_nonneg n) β),
      ← Real.rpow_mul (abs_nonneg n), mul_dualExp hβ0.ne', mul_div_right_comm]
    congr 1
    have hcp : c ^ p = (q / 2) ^ (1 / β) := by
      dsimp [c, p, dualExp]; rw [← Real.rpow_mul (div_pos hq two_pos).le]
      congr 1; dsimp [q]; field_simp [hβ0.ne', hq.ne']
    have h2exp : (1 - β) * p + 1 / β + 1 = (2 - β) * p := by
      dsimp [p, dualExp]; field_simp [hβ0.ne']; ring
    have hqexp : 1 / β + 1 = p := by dsimp [p, dualExp]; field_simp [hβ0.ne']
    rw [Real.div_rpow (Real.rpow_nonneg zero_le_two _) hc_pos.le, ← Real.rpow_mul zero_le_two,
      hcp, Real.div_rpow hq.le zero_le_two, youngConst_def,
      Real.div_rpow (Real.rpow_nonneg zero_le_two _) hq.le, ← Real.rpow_mul zero_le_two]
    change (2 : ℝ) ^ ((1 - β) * p) / (q ^ (1 / β) / (2 : ℝ) ^ (1 / β)) / p =
      β / 2 * ((2 : ℝ) ^ ((2 - β) * p) / q ^ p)
    have h2s : (2 : ℝ) ^ ((2 - β) * p) = (2 : ℝ) ^ ((1 - β) * p) * (2 : ℝ) ^ (1 / β) * 2 := by
      rw [← h2exp, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
    have hqs : q ^ p = q ^ (1 / β) * q := by rw [← hqexp, Real.rpow_add hq, Real.rpow_one]
    rw [h2s, hqs, show p = q / β from rfl]
    have hqn : q ^ (1 / β) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have h2n : (2 : ℝ) ^ (1 / β) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [hβ0.ne', hq.ne', hqn, h2n]
  have hyoung := Real.young_inequality u v (holderConjugate_one_add_dualExp hβ0)
  rw [huv, hu, hv] at hyoung; exact hyoung

/-! ### Section 3: Finite-Dimensional $\ell_p$ Comparisons and Convexity Helpers -/

theorem norm_le_lpNorm_one_add_beta {d : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ Convex.lpNorm (ENNReal.ofReal (1 + β)) x := by
  rw [← Convex.lpNorm_two_eq x]
  exact Convex.lpNorm_le_of_le
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
    (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by linarith)) x

theorem lpNorm_one_add_beta_le_dim_rpow_mul_norm {d : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm (ENNReal.ofReal (1 + β)) x ≤ (d : ℝ) ^ ((1 - β) / (2 * (1 + β))) * ‖x‖ := by
  have hpos : 0 < 1 + β := by linarith
  have hexp : 1 / (1 + β) - 1 / (2 : ℝ) = (1 - β) / (2 * (1 + β)) := by field_simp [hpos.ne']; ring
  have hcmp := Convex.lpNorm_le_card_rpow_mul (by linarith : (1 : ℝ) ≤ 1 + β)
    (by linarith : 1 + β ≤ 2) x
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, Convex.lpNorm_two_eq, hexp] at hcmp
  exact hcmp

theorem lpNorm_dual_le_norm {d : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) : Convex.lpNorm (ENNReal.ofReal ((1 + β) / β)) x ≤ ‖x‖ := by
  rw [← Convex.lpNorm_two_eq x]
  exact Convex.lpNorm_le_of_le (by norm_num)
    (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact ENNReal.ofReal_le_ofReal (two_le_dualExp hβ0 hβ1)) x

theorem lpNorm_top_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 ≤ c) :
    Convex.lpNorm ⊤ x ≤ c ↔ ∀ i : Fin d, |x i| ≤ c := by
  refine ⟨fun h i ↦ (Convex.abs_apply_le_lpNorm ENNReal.zero_lt_top x i).trans h, fun h ↦ ?_⟩
  rw [Convex.lpNorm_top_eq]
  rcases isEmpty_or_nonempty (Fin d) with _ | _
  · simp [hc]
  · exact ciSup_le h

theorem norm_le_dim_rpow_mul_lpNorm_dual {d : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ (d : ℝ) ^ (1 / 2 - 1 / dualExp β) * Convex.lpNorm (ENNReal.ofReal (dualExp β)) x := by
  have hcmp := Convex.lpNorm_le_card_rpow_mul (by norm_num : (1 : ℝ) ≤ 2)
    (two_le_dualExp hβ0 hβ1) x
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, Convex.lpNorm_two_eq] at hcmp; exact hcmp

theorem lpNorm_one_add_beta_rpow_le_dim_rpow_mul_norm_rpow {d : ℕ} {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm (ENNReal.ofReal (1 + β)) x ^ (1 + β) ≤
      (d : ℝ) ^ (1 - (1 + β) / 2) * ‖x‖ ^ (1 + β) := by
  have h1β : 0 < 1 + β := by linarith
  have hexp : (1 - β) / (2 * (1 + β)) * (1 + β) = 1 - (1 + β) / 2 := by field_simp [h1β.ne']; ring
  calc
    Convex.lpNorm (ENNReal.ofReal (1 + β)) x ^ (1 + β)
        ≤ ((d : ℝ) ^ ((1 - β) / (2 * (1 + β))) * ‖x‖) ^ (1 + β) :=
      Real.rpow_le_rpow (Convex.lpNorm_nonneg _ x)
        (lpNorm_one_add_beta_le_dim_rpow_mul_norm hβ0 hβ1 x) h1β.le
    _ = ((d : ℝ) ^ ((1 - β) / (2 * (1 + β)))) ^ (1 + β) * ‖x‖ ^ (1 + β) :=
      Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) (norm_nonneg x)
    _ = (d : ℝ) ^ (1 - (1 + β) / 2) * ‖x‖ ^ (1 + β) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg d), hexp]

theorem norm_sq_le_rpow_mul_lpNorm_rpow {d : ℕ} {β G : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : Convex.lpNorm (ENNReal.ofReal (1 + β)) x ≤ G) :
    ‖x‖ ^ 2 ≤ G ^ (1 - β) * Convex.lpNorm (ENNReal.ofReal (1 + β)) x ^ (1 + β) := by
  have h1β : 0 < 1 + β := by linarith
  have hq_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 + β) := ENNReal.ofReal_pos.mpr h1β
  rw [EuclideanSpace.norm_sq_eq, Convex.lpNorm_ofReal_rpow_eq_sum h1β, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases hxi : x i = 0
  · simp [hxi, Real.zero_rpow h1β.ne']
  · have habs : 0 < |x i| := abs_pos.mpr hxi
    calc
      |x i| ^ 2 = |x i| ^ (1 - β) * |x i| ^ (1 + β) := by
        rw [← Real.rpow_add habs, show (1 - β) + (1 + β) = (2 : ℝ) by ring, Real.rpow_two]
      _ ≤ G ^ (1 - β) * |x i| ^ (1 + β) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow habs.le ((Convex.abs_apply_le_lpNorm hq_pos x i).trans hx)
            (sub_nonneg.mpr hβ1)) (Real.rpow_nonneg habs.le _)

private theorem lpNorm_sum_le {ι : Type*} {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm q (∑ k ∈ s, f k) ≤ ∑ k ∈ s, Convex.lpNorm q (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Convex.lpNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Convex.lpNorm_add_le hq _ _).trans (add_le_add le_rfl ih)

theorem lpNorm_sum_rpow_le_weighted {ι : Type*} {d : ℕ} {β : ℝ} (hβ0 : 0 < β) (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (x : ι → EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (∑ k ∈ s, w k • x k) ^ (1 + β) ≤
      (∑ k ∈ s, w k) ^ β *
        ∑ k ∈ s, w k * Convex.lpNorm (ENNReal.ofReal (1 + β)) (x k) ^ (1 + β) := by
  let q : ℝ≥0∞ := ENNReal.ofReal (1 + β)
  have h1β : 0 < 1 + β := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set W : ℝ := ∑ k ∈ s, w k
  rcases eq_or_lt_of_le (Finset.sum_nonneg hw : 0 ≤ W) with hW0 | hW_pos
  · have hwk : ∀ k ∈ s, w k = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
    have hs0 : (∑ k ∈ s, w k • x k) = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [hwk k hk]
    have hr0 : (∑ k ∈ s, w k * Convex.lpNorm q (x k) ^ (1 + β)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hwk k hk]
    rw [hs0, Convex.lpNorm_zero, Real.zero_rpow h1β.ne', hr0, mul_zero]
  · have hW_ne : W ≠ 0 := hW_pos.ne'
    have htri : Convex.lpNorm q (∑ k ∈ s, w k • x k) ≤
        W * ∑ k ∈ s, (w k / W) * Convex.lpNorm q (x k) := by
      calc
        Convex.lpNorm q (∑ k ∈ s, w k • x k)
            ≤ ∑ k ∈ s, Convex.lpNorm q (w k • x k) := lpNorm_sum_le hq1 s _
        _ = ∑ k ∈ s, w k * Convex.lpNorm q (x k) := Finset.sum_congr rfl fun k hk ↦ by
            rw [Convex.lpNorm_smul hq1, abs_of_nonneg (hw k hk)]
        _ = W * ∑ k ∈ s, (w k / W) * Convex.lpNorm q (x k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by field_simp [hW_ne]
    have hconv := (convexOn_rpow (by linarith : (1 : ℝ) ≤ 1 + β)).map_sum_le
      (t := s) (w := fun k ↦ w k / W) (p := fun k ↦ Convex.lpNorm q (x k))
      (fun k hk ↦ div_nonneg (hw k hk) hW_pos.le)
      (by rw [← Finset.sum_div, div_self hW_ne])
      (fun k _ ↦ Convex.lpNorm_nonneg q (x k))
    have hconv' : (∑ k ∈ s, (w k / W) * Convex.lpNorm q (x k)) ^ (1 + β) ≤
        (1 / W) * ∑ k ∈ s, w k * Convex.lpNorm q (x k) ^ (1 + β) := by
      refine hconv.trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsn : 0 ≤ ∑ k ∈ s, (w k / W) * Convex.lpNorm q (x k) := Finset.sum_nonneg fun k hk ↦
      mul_nonneg (div_nonneg (hw k hk) hW_pos.le) (Convex.lpNorm_nonneg q (x k))
    calc
      Convex.lpNorm q (∑ k ∈ s, w k • x k) ^ (1 + β)
          ≤ (W * ∑ k ∈ s, (w k / W) * Convex.lpNorm q (x k)) ^ (1 + β) :=
        Real.rpow_le_rpow (Convex.lpNorm_nonneg q _) htri h1β.le
      _ = W ^ (1 + β) * (∑ k ∈ s, (w k / W) * Convex.lpNorm q (x k)) ^ (1 + β) :=
        Real.mul_rpow hW_pos.le hsn
      _ ≤ W ^ (1 + β) * ((1 / W) * ∑ k ∈ s, w k * Convex.lpNorm q (x k) ^ (1 + β)) :=
        mul_le_mul_of_nonneg_left hconv' (Real.rpow_nonneg hW_pos.le _)
      _ = W ^ β * ∑ k ∈ s, w k * Convex.lpNorm q (x k) ^ (1 + β) := by
        rw [← mul_assoc, Real.rpow_add hW_pos, Real.rpow_one,
          show W * W ^ β * (1 / W) = W ^ β by field_simp [hW_ne]]

theorem lpNorm_add_rpow_le {d : ℕ} {β : ℝ} (hβ0 : 0 < β) (x y : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (x + y) ^ (1 + β) ≤
      (2 : ℝ) ^ β * (Convex.lpNorm (ENNReal.ofReal (1 + β)) x ^ (1 + β) +
        Convex.lpNorm (ENNReal.ofReal (1 + β)) y ^ (1 + β)) := by
  have h := lpNorm_sum_rpow_le_weighted hβ0 (Finset.univ : Finset (Fin 2))
    (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) ![x, y]
  simpa [Fin.sum_univ_two, one_add_one_eq_two] using h

theorem sum_mul_pow_le_div_sq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (t : ℕ) :
    ∑ k ∈ Finset.range t, (k : ℝ) * γ ^ k ≤ γ / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hid : (1 - γ) ^ 2 * ∑ k ∈ Finset.range t, (k : ℝ) * γ ^ k =
      γ - γ ^ t * ((t : ℝ) * (1 - γ) + γ) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, pow_succ]; ring
  have hrem : 0 ≤ γ ^ t * ((t : ℝ) * (1 - γ) + γ) :=
    mul_nonneg (pow_nonneg hγ0 t) (add_nonneg (mul_nonneg (Nat.cast_nonneg t) h1γ.le) hγ0)
  rw [le_div_iff₀ (sq_pos_of_pos h1γ)]; linarith

/-! ### Section 4: Vector Signed Power Transform and Diagonal Preconditioner -/

/-- The coordinate-wise signed power transform
$\Phi_\beta(\mathbf{x}) = \mathrm{sign}(\mathbf{x}) \odot |\mathbf{x}|^\beta$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def signedPower {d : ℕ} (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ scalarSignedPower β (x i))

theorem signedPower_def {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    signedPower β x = WithLp.toLp 2 (fun i : Fin d ↦ scalarSignedPower β (x i)) := by rfl

@[simp, grind =]
theorem signedPower_apply {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    signedPower β x i = scalarSignedPower β (x i) := by rfl

@[simp, grind =]
theorem signedPower_zero {d : ℕ} (β : ℝ) :
    signedPower β (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp

@[simp, grind =]
theorem signedPower_neg {d : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    signedPower β (-x) = -signedPower β x := by ext i; simp

theorem signedPower_beta_zero_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    signedPower 0 x i = Real.sign (x i) := by simp

@[simp, grind =]
theorem signedPower_beta_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    signedPower 1 x = x := by ext i; simp

/-- Continuity of the coordinate-wise signed power transform for $\beta > 0$. -/
theorem continuous_signedPower {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    Continuous (signedPower (d := d) β) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦
      (continuous_scalarSignedPower hβ).comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i))

/-- The $i$-th diagonal entry $D_{t,i} = |m_{t,i}|^{\beta - 1}$ of the PowerStep preconditioner
$\mathbf{D}_t = \mathrm{diag}(|\mathbf{m}_t|^{\beta - 1})$. -/
noncomputable def precondDiag {d : ℕ} (β : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ := |m i| ^ (β - 1)

theorem precondDiag_def {d : ℕ} (β : ℝ) (m : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    precondDiag β m i = |m i| ^ (β - 1) := by rfl

theorem signedPower_apply_eq_precondDiag_mul_of_ne_zero {d : ℕ} (β : ℝ)
    {m : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hmi : m i ≠ 0) :
    signedPower β m i = precondDiag β m i * m i := by
  rw [signedPower_apply, precondDiag_def, scalarSignedPower_eq_abs_rpow_sub_one_mul_of_ne_zero hmi]

theorem signedPower_apply_eq_precondDiag_mul {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    signedPower β m i = precondDiag β m i * m i := by
  rw [signedPower_apply, precondDiag_def, scalarSignedPower_eq_abs_rpow_sub_one_mul hβ]

/-! ### Section 5: Dual Geometry and Perturbation Bounds for $\Phi_\beta$ -/

/-- Induced norm inner product identity:
$\langle \mathbf{m}, \Phi_\beta(\mathbf{m}) \rangle = \|\mathbf{m}\|_{1+\beta}^{1+\beta}$
for any $\mathbf{m} \in \mathbb{R}^d$ and $\beta > 0$. -/
theorem inner_signedPower_self {d : ℕ} {β : ℝ} (hβ : 0 < β) (m : EuclideanSpace ℝ (Fin d)) :
    ⟪m, signedPower β m⟫_ℝ = Convex.lpNorm (ENNReal.ofReal (1 + β)) m ^ (1 + β) := by
  rw [PiLp.inner_apply, Convex.lpNorm_ofReal_rpow_eq_sum (by linarith)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, signedPower_apply, mul_comm, mul_scalarSignedPower hβ]

/-- Dual-norm identity for the signed power transform:
$\|\Phi_\beta(\mathbf{m})\|_p = \|\mathbf{m}\|_q^\beta$ where $q = 1 + \beta$ and
$p = (1 + \beta) / \beta$. -/
theorem lpNorm_dual_signedPower {d : ℕ} {β : ℝ} (hβ : 0 < β) (m : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm (ENNReal.ofReal (dualExp β)) (signedPower β m) =
      Convex.lpNorm (ENNReal.ofReal (1 + β)) m ^ β := by
  have hp : 0 < dualExp β := dualExp_pos hβ
  have h1β : 0 < 1 + β := by linarith
  have hexp : (1 + β) * (1 / dualExp β) = β := by rw [dualExp]; field_simp [hβ.ne', h1β.ne']
  rw [Convex.lpNorm_ofReal_eq_sum hp]
  calc
    (∑ i : Fin d, |signedPower β m i| ^ dualExp β) ^ (1 / dualExp β)
        = (∑ i : Fin d, |m i| ^ (1 + β)) ^ (1 / dualExp β) := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [signedPower_apply, abs_scalarSignedPower hβ, ← Real.rpow_mul (abs_nonneg _),
            mul_dualExp hβ.ne']
    _ = (Convex.lpNorm (ENNReal.ofReal (1 + β)) m ^ (1 + β)) ^ (1 / dualExp β) := by
          rw [Convex.lpNorm_ofReal_rpow_eq_sum h1β]
    _ = Convex.lpNorm (ENNReal.ofReal (1 + β)) m ^ β := by
          rw [← Real.rpow_mul (Convex.lpNorm_nonneg _ m), hexp]

/-- Dimension-free dual-norm Hölder perturbation bound for the signed power transform:
$\|\Phi_\beta(\mathbf{x}) - \Phi_\beta(\mathbf{y})\|_p \le 2^{1-\beta}
\|\mathbf{x} - \mathbf{y}\|_q^\beta$ for $\beta \in (0, 1]$, $q = 1 + \beta$, and
$p = (1 + \beta) / \beta$. -/
theorem lpNorm_dual_signedPower_sub_le {d : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm (ENNReal.ofReal (dualExp β)) (signedPower β x - signedPower β y) ≤
      (2 : ℝ) ^ (1 - β) * Convex.lpNorm (ENNReal.ofReal (1 + β)) (x - y) ^ β := by
  have hp : 0 < dualExp β := dualExp_pos hβ0
  have h1β : 0 < 1 + β := by linarith
  have hsum : (∑ i : Fin d, |(signedPower β x - signedPower β y) i| ^ dualExp β) ≤
      ((2 : ℝ) ^ (1 - β)) ^ dualExp β * ∑ i : Fin d, |(x - y) i| ^ (1 + β) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      |(signedPower β x - signedPower β y) i| ^ dualExp β
          ≤ ((2 : ℝ) ^ (1 - β) * |(x - y) i| ^ β) ^ dualExp β :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_scalarSignedPower_sub_le hβ0 hβ1 (x i) (y i)) hp.le
      _ = ((2 : ℝ) ^ (1 - β)) ^ dualExp β * |(x - y) i| ^ (1 + β) := by
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (abs_nonneg _) β),
          ← Real.rpow_mul (abs_nonneg _), mul_dualExp hβ0.ne']
  have hS : 0 ≤ ∑ i : Fin d, |(x - y) i| ^ (1 + β) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) (1 + β)
  have hexp : (1 + β) * (1 / dualExp β) = β := by rw [dualExp]; field_simp [hβ0.ne', h1β.ne']
  rw [Convex.lpNorm_ofReal_eq_sum hp]
  calc
    (∑ i : Fin d, |(signedPower β x - signedPower β y) i| ^ dualExp β) ^ (1 / dualExp β)
        ≤ (((2 : ℝ) ^ (1 - β)) ^ dualExp β * ∑ i : Fin d, |(x - y) i| ^ (1 + β)) ^
            (1 / dualExp β) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum (by positivity)
    _ = (2 : ℝ) ^ (1 - β) * Convex.lpNorm (ENNReal.ofReal (1 + β)) (x - y) ^ β := by
      rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg zero_le_two _) _) hS,
        ← Real.rpow_mul (Real.rpow_nonneg zero_le_two _), mul_one_div_cancel hp.ne',
        Real.rpow_one, ← Convex.lpNorm_ofReal_rpow_eq_sum h1β,
        ← Real.rpow_mul (Convex.lpNorm_nonneg _ _), hexp]

/-! ### Section 6: Steepest Descent on $\ell_p$-Norm Geometry -/

/-- The $\ell_p$-norm steepest descent direction
$\mathbf{v}^* = -\|\mathbf{g}\|_{1+\beta}^{-\beta} \Phi_\beta(\mathbf{g})$, where
$\beta = 1 / (p - 1)$. -/
noncomputable def lpSteepestDir {d : ℕ} (β : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(Convex.lpNorm (ENNReal.ofReal (1 + β)) g ^ (-β)) • signedPower β g

theorem lpSteepestDir_def {d : ℕ} (β : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    lpSteepestDir β g = -(Convex.lpNorm (ENNReal.ofReal (1 + β)) g ^ (-β)) • signedPower β g := by
  rfl

/-- For $p > 1$ and $\mathbf{g} \ne \mathbf{0}$, the $\ell_p$-norm steepest descent direction
with $\beta = 1/(p-1)$ has unit $\ell_p$ norm. -/
theorem lpNorm_lpSteepestDir_eq_one {d : ℕ} {p : ℝ} (hp : 1 < p)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    Convex.lpNorm (ENNReal.ofReal p) (lpSteepestDir (1 / (p - 1)) g) = 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  let β : ℝ := 1 / (p - 1)
  have hβ : 0 < β := one_div_pos.mpr hp1
  have hp_eq : p = dualExp β := by dsimp [β, dualExp]; field_simp [hp1.ne']; ring
  have hg_pos : 0 < Convex.lpNorm (ENNReal.ofReal (1 + β)) g := (Convex.lpNorm_pos_iff _ g).mpr hg
  change Convex.lpNorm (ENNReal.ofReal p) (lpSteepestDir β g) = 1
  rw [lpSteepestDir, Convex.lpNorm_smul hp_ge1, abs_neg,
    abs_of_nonneg (Real.rpow_nonneg hg_pos.le (-β)), hp_eq, lpNorm_dual_signedPower hβ,
    ← Real.rpow_add hg_pos, neg_add_cancel, Real.rpow_zero]

/-- For $p > 1$ and $\beta = 1/(p-1)$, the inner product of $\mathbf{g}$ with its
$\ell_p$-steepest descent direction equals $-\|\mathbf{g}\|_{1+\beta}$. -/
theorem inner_lpSteepestDir_eq {d : ℕ} {p : ℝ} (hp : 1 < p) (g : EuclideanSpace ℝ (Fin d)) :
    ⟪g, lpSteepestDir (1 / (p - 1)) g⟫_ℝ = -Convex.lpNorm (ENNReal.ofReal (1 + 1 / (p - 1))) g := by
  let β : ℝ := 1 / (p - 1)
  have hβ : 0 < β := one_div_pos.mpr (sub_pos.mpr hp)
  change ⟪g, lpSteepestDir β g⟫_ℝ = -Convex.lpNorm (ENNReal.ofReal (1 + β)) g
  by_cases hg : g = 0
  · subst hg; simp [lpSteepestDir]
  · have hg_pos : 0 < Convex.lpNorm (ENNReal.ofReal (1 + β)) g := (Convex.lpNorm_pos_iff _ g).mpr hg
    rw [lpSteepestDir, neg_smul, inner_neg_right, inner_smul_right, inner_signedPower_self hβ,
      ← Real.rpow_add hg_pos, show -β + (1 + β) = 1 by ring, Real.rpow_one]

/-- Optimality of the $\ell_p$-norm steepest descent direction: for any $\mathbf{v}$ with
$\|\mathbf{v}\|_p \le 1$,
$\langle \mathbf{g}, \mathbf{v}^* \rangle \le \langle \mathbf{g}, \mathbf{v} \rangle$. -/
theorem inner_lpSteepestDir_le_of_lpNorm_le_one {d : ℕ} {p : ℝ} (hp : 1 < p)
    (g v : EuclideanSpace ℝ (Fin d)) (hv : Convex.lpNorm (ENNReal.ofReal p) v ≤ 1) :
    ⟪g, lpSteepestDir (1 / (p - 1)) g⟫_ℝ ≤ ⟪g, v⟫_ℝ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let β : ℝ := 1 / (p - 1)
  have hp_eq : p = dualExp β := by dsimp [β, dualExp]; field_simp [hp1.ne']; ring
  have : ENNReal.HolderConjugate (ENNReal.ofReal (1 + β)) (ENNReal.ofReal p) := by
    rw [hp_eq]; exact ennreal_holderConjugate_one_add_dualExp (one_div_pos.mpr hp1)
  have hdual :=
    Convex.abs_inner_le_lpNorm_mul (p := ENNReal.ofReal (1 + β)) (q := ENNReal.ofReal p) g v
  have hle : -⟪g, v⟫_ℝ ≤ Convex.lpNorm (ENNReal.ofReal (1 + β)) g := calc
    -⟪g, v⟫_ℝ ≤ |⟪g, v⟫_ℝ| := neg_le_abs _
    _ ≤ Convex.lpNorm (ENNReal.ofReal (1 + β)) g * Convex.lpNorm (ENNReal.ofReal p) v := hdual
    _ ≤ Convex.lpNorm (ENNReal.ofReal (1 + β)) g * 1 :=
      mul_le_mul_of_nonneg_left hv (Convex.lpNorm_nonneg _ g)
    _ = Convex.lpNorm (ENNReal.ofReal (1 + β)) g := mul_one _
  rw [inner_lpSteepestDir_eq hp]; linarith

/-! ### Section 7: PowerStep Algorithm Dynamics and Momentum Unrolling -/

/-- Single iteration of PowerStep on $(\boldsymbol{\theta}_{t-1}, \mathbf{m}_{t-1}) \in
\mathbb{R}^d \times \mathbb{R}^d$: $\mathbf{m}_t = \gamma \mathbf{m}_{t-1} + \mathbf{g}_t$,
$\mathbf{u}_t = \Phi_\beta(\mathbf{m}_t)$, and
$\boldsymbol{\theta}_t = \boldsymbol{\theta}_{t-1} - \eta_t (\mathbf{u}_t + \lambda
\boldsymbol{\theta}_{t-1})$. -/
noncomputable def powerStepStep {d : ℕ} (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let m' := γ • state.2 + grad
  (state.1 - η • (signedPower β m' + lam • state.1), m')

theorem powerStepStep_def {d : ℕ} (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    powerStepStep γ β lam η state grad =
      (state.1 - η • (signedPower β (γ • state.2 + grad) + lam • state.1),
        γ • state.2 + grad) := by rfl

@[simp, grind =]
theorem powerStepStep_fst {d : ℕ} (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    (powerStepStep γ β lam η state grad).1 =
      state.1 - η • (signedPower β (γ • state.2 + grad) + lam • state.1) := by rfl

@[simp, grind =]
theorem powerStepStep_snd {d : ℕ} (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    (powerStepStep γ β lam η state grad).2 = γ • state.2 + grad := by rfl

theorem powerStepStep_fst_zero_decay {d : ℕ} (γ β η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) :
    (powerStepStep γ β 0 η state grad).1 =
      state.1 - η • signedPower β (γ • state.2 + grad) := by simp [powerStepStep]

/-- Trajectory rollout of PowerStep from initial parameters $\boldsymbol{\theta}_0$ and zero
initial momentum $\mathbf{m}_0 = \mathbf{0}$, using learning rate schedule `eta` and gradient
sequence `grad` (indexed by 1-based step $t \ge 1$). -/
noncomputable def powerStepRollout {d : ℕ} (γ β lam : ℝ) (eta : ℕ → ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (theta0, 0)
  | t + 1 => powerStepStep γ β lam (eta (t + 1)) (powerStepRollout γ β lam eta grad theta0 t)
      (grad (t + 1))

@[simp, grind =]
theorem powerStepRollout_zero {d : ℕ} (γ β lam : ℝ) (eta : ℕ → ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d)) :
    powerStepRollout γ β lam eta grad theta0 0 = (theta0, 0) := by rfl

@[simp, grind =]
theorem powerStepRollout_succ {d : ℕ} (γ β lam : ℝ) (eta : ℕ → ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    powerStepRollout γ β lam eta grad theta0 (t + 1) =
      powerStepStep γ β lam (eta (t + 1)) (powerStepRollout γ β lam eta grad theta0 t)
        (grad (t + 1)) := by rfl

/-- Heavy-ball momentum unrolling identity:
$\mathbf{m}_t = \sum_{k=0}^{t-1} \gamma^k \mathbf{g}_{t-k}$. -/
theorem powerStepRollout_momentum_unroll {d : ℕ} (γ β lam : ℝ) (eta : ℕ → ℝ)
    (grad : ℕ → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (powerStepRollout γ β lam eta grad theta0 t).2 =
      ∑ k ∈ Finset.range t, (γ ^ k) • grad (t - k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [powerStepRollout_succ, powerStepStep_snd, ih, Finset.smul_sum,
      Finset.sum_range_succ', pow_zero, one_smul, Nat.sub_zero]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← pow_succ', Nat.succ_sub_succ]

/-- For a constant gradient $\mathbf{g}$, the heavy-ball momentum buffer satisfies
$\mathbf{m}_t = \frac{1 - \gamma^t}{1 - \gamma} \mathbf{g}$. -/
theorem powerStepRollout_constGrad_momentum {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1) (β lam : ℝ)
    (eta : ℕ → ℝ) (g theta0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (powerStepRollout γ β lam eta (fun _ ↦ g) theta0 t).2 = ((1 - γ ^ t) / (1 - γ)) • g := by
  rw [powerStepRollout_momentum_unroll, ← Finset.sum_smul, geom_sum_eq hγ]
  congr 1
  have h1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have h2 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  field_simp [h1, h2]; ring

/-- Non-commutativity of the signed power transform with heavy-ball momentum accumulation for
$0 < \beta < 1$ and $\gamma > 0$. -/
theorem not_commute_signedPower_heavyBall {β γ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : 0 < γ) :
    ∃ m g : EuclideanSpace ℝ (Fin 1),
      signedPower β (γ • m + g) ≠ γ • signedPower β m + signedPower β g := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  refine ⟨e, e, fun h ↦ ?_⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  have hlt : (γ + 1) ^ β < γ + 1 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < γ + 1) hβ1
  have hlhs : signedPower β (γ • e + e) 0 = (γ + 1) ^ β := by
    rw [signedPower_apply]; change scalarSignedPower β (γ * 1 + 1) = (γ + 1) ^ β
    rw [mul_one, scalarSignedPower_of_pos (by linarith)]
  have hrhs : (γ • signedPower β e + signedPower β e) 0 = γ + 1 := by
    change γ * scalarSignedPower β 1 + scalarSignedPower β 1 = γ + 1
    rw [scalarSignedPower_of_pos zero_lt_one, Real.one_rpow]; ring
  rw [hlhs, hrhs] at h0; exact hlt.ne h0

end Papers.arxiv_2605_10335
