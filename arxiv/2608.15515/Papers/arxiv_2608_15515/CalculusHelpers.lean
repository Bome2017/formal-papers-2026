module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Calculus, Power-Splitting, Boolean Bridge, and Recurrence Helpers

This module establishes the real-analytic inequalities, power-splitting ratio estimates,
Boolean heat-bridge scalar identities and differential equations, and discrete series and
band-recurrence closure bounds used in the weak-type bound for convolution on the Boolean
hypercube (`arXiv:2608.15515`), formalized in Lean with standard Lean axioms.

## Main declarations

- `half_mul_log_sub_add_one_ge`: quadratic lower bound on the Kullback-Leibler score function
  $\frac{1}{2}(Y \log Y - Y + 1)$ over $[\kappa^{-1}, \kappa]$.
- `weighted_am_gm_defect_nonneg`: nonnegativity of the weighted arithmetic-geometric mean
  defect $(1 - \delta) + \delta Y - Y^{\delta}$ for $\delta \in [0, 1)$ and $Y > 0$.
- `powerSplitRatio`, `powerSplitRatio_nonneg`, `powerSplitRatio_le`: piecewise power-splitting
  rate ratio and its uniform bound in terms of $\frac{\kappa \log \kappa}{\kappa - 1}\delta$.
- `conditionedPowerRatio_sq_le`: pointwise squared bound for the conditioned power coupling
  perturbation coefficients.
- `bridgeGamma`, `bridgeCoeffA`, `bridgeCoeffB`, `bridge_rational_identity`,
  `bridge_b_control_scalar`, `bridge_mean_ode`: scalar coefficients, algebraic identities,
  variance control, and backward differential equation for the Boolean heat bridge.
- `sum_rpow_neg_half_le`, `sum_inv_succ_le`, `tsum_inv_succ_sq_le`,
  `bandRecurrence_closure`: finite harmonic/power sums and contracting geometric recurrence
  closure over logarithmic bands.

## Source correspondence

- `half_mul_log_sub_add_one_ge` corresponds to the score convexity bound in Section 4.3.
- `weighted_am_gm_defect_nonneg` corresponds to the drift defect bound in Section 4.2.
- `powerSplitRatio`, `powerSplitRatio_le`, and `conditionedPowerRatio_sq_le` correspond to
  the power-splitting definition and perturbation estimates in Section 4 and Section 5.2.
- `bridgeGamma`, `bridgeCoeffA`, `bridgeCoeffB`, `bridge_rational_identity`,
  `bridge_b_control_scalar`, and `bridge_mean_ode` correspond to the Boolean bridge identities
  and harmonicity calculations in Section 4.1 and Section 5.1.
- `sum_rpow_neg_half_le`, `sum_inv_succ_le`, `tsum_inv_succ_sq_le`, and
  `bandRecurrence_closure` correspond to the active-discrepancy sum estimates and band
  recurrence closure in Section 3.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15515

/-! ### Elementary Logarithm Bounds -/

/-- For $\kappa > 1$, the ratio $\frac{\kappa \log \kappa}{\kappa - 1}$ is at least $1$. -/
theorem one_le_kappa_mul_log_div {κ : ℝ} (hκ : 1 < κ) :
    1 ≤ κ * Real.log κ / (κ - 1) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκ_sub : 0 < κ - 1 := sub_pos.mpr hκ
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hκ_pos)
  rw [Real.log_inv] at hlog
  have h1 : (κ - 1) / κ ≤ Real.log κ := by
    have : (κ - 1) / κ = -(κ⁻¹ - 1) := by field_simp; ring
    linarith
  rw [le_div_iff₀ hκ_sub]
  calc
    1 * (κ - 1) = κ * ((κ - 1) / κ) := by field_simp
    _ ≤ κ * Real.log κ := mul_le_mul_of_nonneg_left h1 hκ_pos.le

/-- For $\kappa > 1$, the ratio $\frac{\kappa \log \kappa}{\kappa - 1}$ is at most $\kappa$. -/
theorem kappa_mul_log_div_le_kappa {κ : ℝ} (hκ : 1 < κ) :
    κ * Real.log κ / (κ - 1) ≤ κ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκ_sub : 0 < κ - 1 := sub_pos.mpr hκ
  have hlog : Real.log κ ≤ κ - 1 := Real.log_le_sub_one_of_pos hκ_pos
  rw [div_le_iff₀ hκ_sub]
  exact mul_le_mul_of_nonneg_left hlog hκ_pos.le

/-! ### KL-Score Convexity Inequality -/

private lemma kl_score_deriv_nonneg_on_ge_one {κ y : ℝ} (hκ : 1 < κ) (hy1 : 1 ≤ y)
    (hyκ : y ≤ κ) :
    0 ≤ (1 / 2 : ℝ) * Real.log y - 2 * (Real.log κ / (4 * (κ - 1))) * (y - 1) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκ_sub : 0 < κ - 1 := sub_pos.mpr hκ
  set a : ℝ := (κ - y) / (κ - 1)
  set b : ℝ := (y - 1) / (κ - 1)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hyκ) hκ_sub.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hy1) hκ_sub.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have hcomb : a * 1 + b * κ = y := by
    dsimp [a, b]
    field_simp
    ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hκ_pos) ha hb hab
  simp only [smul_eq_mul, hcomb, Real.log_one, mul_zero, zero_add] at hconc
  have hineq : (Real.log κ / (κ - 1)) * (y - 1) ≤ Real.log y := by
    have : b * Real.log κ = (Real.log κ / (κ - 1)) * (y - 1) := by
      dsimp [b]
      ring
    linarith
  have h2c : 2 * (Real.log κ / (4 * (κ - 1))) = (1 / 2 : ℝ) * (Real.log κ / (κ - 1)) := by
    field_simp
    ring
  rw [h2c]
  linarith

private lemma kl_score_deriv_nonpos_on_le_one {κ y : ℝ} (hκ : 1 < κ) (hyκ : κ⁻¹ ≤ y)
    (hy1 : y ≤ 1) :
    (1 / 2 : ℝ) * Real.log y - 2 * (Real.log κ / (4 * (κ - 1))) * (y - 1) ≤ 0 := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκ_sub : 0 < κ - 1 := sub_pos.mpr hκ
  have hy_pos : 0 < y := lt_of_lt_of_le (inv_pos.mpr hκ_pos) hyκ
  have hκy_pos : 0 < κ - y := by linarith
  set a : ℝ := (κ - 1) / (κ - y)
  set b : ℝ := (1 - y) / (κ - y)
  have ha : 0 ≤ a := div_nonneg hκ_sub.le hκy_pos.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hy1) hκy_pos.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have hcomb : a * y + b * κ = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr hy_pos) (Set.mem_Ioi.mpr hκ_pos) ha hb hab
  simp only [smul_eq_mul, hcomb, Real.log_one] at hconc
  have hratio : 0 < (κ - y) / (κ - 1) := div_pos hκy_pos hκ_sub
  have hmul := mul_le_mul_of_nonneg_left hconc hratio.le
  rw [mul_zero] at hmul
  have hsimp : ((κ - y) / (κ - 1)) * (a * Real.log y + b * Real.log κ) =
      Real.log y - (Real.log κ / (κ - 1)) * (y - 1) := by
    dsimp [a, b]
    field_simp
    ring
  rw [hsimp] at hmul
  have h2c : 2 * (Real.log κ / (4 * (κ - 1))) = (1 / 2 : ℝ) * (Real.log κ / (κ - 1)) := by
    field_simp
    ring
  rw [h2c]
  linarith

private lemma hasDerivAt_kl_score_aux (c y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (z * Real.log z - z + 1) - c * (z - 1) ^ 2)
      ((1 / 2 : ℝ) * Real.log y - 2 * c * (y - 1)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z * Real.log z) (1 * Real.log y + y * y⁻¹) y :=
    (hasDerivAt_id y).mul (Real.hasDerivAt_log hy)
  have h1' : HasDerivAt (fun z : ℝ ↦ z * Real.log z) (Real.log y + 1) y :=
    h1.congr_deriv (by field_simp)
  have h2 : HasDerivAt (fun z : ℝ ↦ z * Real.log z - z + 1) (Real.log y) y :=
    ((h1'.sub (hasDerivAt_id y)).add_const (1 : ℝ)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (z * Real.log z - z + 1))
      ((1 / 2 : ℝ) * Real.log y) y := h2.const_mul (1 / 2 : ℝ)
  have h4 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2) (2 * (y - 1) ^ (2 - 1) * 1) y :=
    ((hasDerivAt_id y).sub_const (1 : ℝ)).pow 2
  have h5 : HasDerivAt (fun z : ℝ ↦ c * (z - 1) ^ 2) (2 * c * (y - 1)) y :=
    (h4.const_mul c).congr_deriv (by ring)
  exact h3.sub h5

/-- Quadratic lower bound on the Kullback-Leibler score function
$\frac{1}{2}(Y \log Y - Y + 1)$ for $Y \in [\kappa^{-1}, \kappa]$ and $\kappa > 1$. -/
theorem half_mul_log_sub_add_one_ge {κ Y : ℝ} (hκ : 1 < κ) (hY : Y ∈ Set.Icc κ⁻¹ κ) :
    (Real.log κ / (κ - 1)) * ((1 - Y) / 2) ^ 2 ≤
      (1 / 2 : ℝ) * (Y * Real.log Y - Y + 1) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκ_sub : 0 < κ - 1 := sub_pos.mpr hκ
  set c : ℝ := Real.log κ / (4 * (κ - 1))
  set φ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * (z * Real.log z - z + 1) - c * (z - 1) ^ 2
  have hφ1 : φ 1 = 0 := by
    dsimp [φ]
    simp
  have hφ_nonneg : 0 ≤ φ Y := by
    rcases le_total Y 1 with hY1 | h1Y
    · have hcont : ContinuousOn φ (Set.Icc κ⁻¹ 1) := by
        intro z hz
        have hz_pos : 0 < z := lt_of_lt_of_le (inv_pos.mpr hκ_pos) hz.1
        exact (hasDerivAt_kl_score_aux c z hz_pos.ne').continuousAt.continuousWithinAt
      have hderiv : ∀ z ∈ interior (Set.Icc κ⁻¹ 1),
          HasDerivWithinAt φ ((1 / 2 : ℝ) * Real.log z - 2 * c * (z - 1))
            (interior (Set.Icc κ⁻¹ 1)) z := by
        intro z hz
        rw [interior_Icc] at hz
        have hz_pos : 0 < z := lt_of_lt_of_le (inv_pos.mpr hκ_pos) hz.1.le
        exact (hasDerivAt_kl_score_aux c z hz_pos.ne').hasDerivWithinAt
      have hanti : AntitoneOn φ (Set.Icc κ⁻¹ 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc κ⁻¹ 1) hcont hderiv ?_
        intro z hz
        rw [interior_Icc] at hz
        exact kl_score_deriv_nonpos_on_le_one hκ hz.1.le hz.2.le
      have h1_mem : (1 : ℝ) ∈ Set.Icc κ⁻¹ 1 := ⟨(inv_lt_one_of_one_lt₀ hκ).le, le_rfl⟩
      have hY_mem : Y ∈ Set.Icc κ⁻¹ 1 := ⟨hY.1, hY1⟩
      simpa [hφ1] using hanti hY_mem h1_mem hY1
    · have hcont : ContinuousOn φ (Set.Icc 1 κ) := by
        intro z hz
        have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz.1
        exact (hasDerivAt_kl_score_aux c z hz_pos.ne').continuousAt.continuousWithinAt
      have hderiv : ∀ z ∈ interior (Set.Icc 1 κ),
          HasDerivWithinAt φ ((1 / 2 : ℝ) * Real.log z - 2 * c * (z - 1))
            (interior (Set.Icc 1 κ)) z := by
        intro z hz
        rw [interior_Icc] at hz
        have hz_pos : 0 < z := zero_lt_one.trans hz.1
        exact (hasDerivAt_kl_score_aux c z hz_pos.ne').hasDerivWithinAt
      have hmono : MonotoneOn φ (Set.Icc 1 κ) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 κ) hcont hderiv ?_
        intro z hz
        rw [interior_Icc] at hz
        exact kl_score_deriv_nonneg_on_ge_one hκ hz.1.le hz.2.le
      have h1_mem : (1 : ℝ) ∈ Set.Icc 1 κ := ⟨le_rfl, hκ.le⟩
      have hY_mem : Y ∈ Set.Icc 1 κ := ⟨h1Y, hY.2⟩
      simpa [hφ1] using hmono h1_mem hY_mem h1Y
  have h_eq : (Real.log κ / (κ - 1)) * ((1 - Y) / 2) ^ 2 = c * (Y - 1) ^ 2 := by
    dsimp [c]
    field_simp
    ring
  rw [h_eq]
  dsimp [φ] at hφ_nonneg
  linarith

/-! ### Weighted AM-GM Defect -/

/-- Nonnegativity of the weighted arithmetic-geometric mean defect
$(1 - \delta) + \delta Y - Y^{\delta}$ for $\delta \in [0, 1)$ and $Y > 0$. -/
theorem weighted_am_gm_defect_nonneg {δ Y : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hY : 0 < Y) :
    0 ≤ (1 - δ) + δ * Y - Y ^ δ := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr hδ1.le) hδ0 zero_le_one hY.le (sub_add_cancel 1 δ)
  rw [Real.one_rpow, one_mul, mul_one] at hgm
  linarith

/-! ### Power-Splitting Ratio and Bounds -/

/-- Piecewise power-splitting rate ratio $\delta(Y)$ for exponent $\delta \in [0, 1)$ and
reverse edge ratio $Y > 0$. -/
noncomputable def powerSplitRatio (δ Y : ℝ) : ℝ :=
  if Y < 1 then (1 - Y ^ δ) / (1 - Y)
  else if Y = 1 then δ
  else (Y - Y ^ (1 - δ)) / (Y - 1)

/-- Definitional unfolding lemma for `powerSplitRatio`. -/
theorem powerSplitRatio_def (δ Y : ℝ) :
    powerSplitRatio δ Y =
      if Y < 1 then (1 - Y ^ δ) / (1 - Y)
      else if Y = 1 then δ
      else (Y - Y ^ (1 - δ)) / (Y - 1) := rfl

/-- Evaluation of `powerSplitRatio` when $Y < 1$. -/
@[simp]
theorem powerSplitRatio_lt_one {δ Y : ℝ} (hY : Y < 1) :
    powerSplitRatio δ Y = (1 - Y ^ δ) / (1 - Y) := by
  simp [powerSplitRatio, hY]

/-- Evaluation of `powerSplitRatio` when $Y = 1$. -/
@[simp]
theorem powerSplitRatio_eq_one {δ Y : ℝ} (hY : Y = 1) :
    powerSplitRatio δ Y = δ := by
  subst hY
  simp [powerSplitRatio]

/-- Evaluation of `powerSplitRatio` when $Y > 1$. -/
@[simp]
theorem powerSplitRatio_gt_one {δ Y : ℝ} (hY : 1 < Y) :
    powerSplitRatio δ Y = (Y - Y ^ (1 - δ)) / (Y - 1) := by
  simp [powerSplitRatio, not_lt.mpr hY.le, hY.ne']

/-- Lower bound $\delta \le \mathrm{powerSplitRatio}(\delta, Y)$ for $\delta \in [0, 1)$ and
$Y > 0$. -/
theorem le_powerSplitRatio {δ Y : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hY : 0 < Y) :
    δ ≤ powerSplitRatio δ Y := by
  rcases lt_trichotomy Y 1 with hlt | rfl | hgt
  · rw [powerSplitRatio_lt_one hlt]
    have ham := weighted_am_gm_defect_nonneg hδ0 hδ1 hY
    have hnum : δ * (1 - Y) ≤ 1 - Y ^ δ := by linarith
    exact (le_div_iff₀ (sub_pos.mpr hlt)).mpr hnum
  · simp
  · rw [powerSplitRatio_gt_one hgt]
    have hY1 : 0 < Y - 1 := sub_pos.mpr hgt
    rw [le_div_iff₀ hY1]
    rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
    · simp
    · have ham := weighted_am_gm_defect_nonneg (sub_nonneg.mpr hδ1.le) (sub_lt_self 1 hδ_pos) hY
      linarith

/-- Nonnegativity of `powerSplitRatio` for $\delta \in [0, 1)$ and $Y > 0$. -/
theorem powerSplitRatio_nonneg {δ Y : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hY : 0 < Y) :
    0 ≤ powerSplitRatio δ Y :=
  hδ0.trans (le_powerSplitRatio hδ0 hδ1 hY)

/-- Uniform upper bound on `powerSplitRatio` over $Y \in [\kappa^{-1}, \kappa]$ for
$\kappa > 1$ and $\delta \in [0, 1)$. -/
theorem powerSplitRatio_le {κ Y δ : ℝ} (hκ : 1 < κ) (hY : Y ∈ Set.Icc κ⁻¹ κ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    powerSplitRatio δ Y ≤ (κ * Real.log κ / (κ - 1)) * δ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hκ_sub : 0 < κ - 1 := sub_pos.mpr hκ
  have hY_pos : 0 < Y := lt_of_lt_of_le (inv_pos.mpr hκ_pos) hY.1
  set Λ : ℝ := κ * Real.log κ / (κ - 1)
  have hΛ_ge_one : 1 ≤ Λ := one_le_kappa_mul_log_div hκ
  rcases lt_trichotomy Y 1 with hlt | rfl | hgt
  · rw [powerSplitRatio_lt_one hlt]
    have hexp : δ * Real.log Y + 1 ≤ Y ^ δ := by
      rw [Real.rpow_def_of_pos hY_pos, mul_comm (Real.log Y) δ]
      exact Real.add_one_le_exp (δ * Real.log Y)
    have hnum : 1 - Y ^ δ ≤ δ * (-Real.log Y) := by linarith
    have h1_inv : 0 < 1 - κ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hκ)
    set a : ℝ := (1 - Y) / (1 - κ⁻¹)
    set b : ℝ := (Y - κ⁻¹) / (1 - κ⁻¹)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hlt.le) h1_inv.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hY.1) h1_inv.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp
      ring
    have hcomb : a * κ⁻¹ + b * 1 = Y := by
      dsimp [a, b]
      field_simp
      ring
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (inv_pos.mpr hκ_pos)) (Set.mem_Ioi.mpr zero_lt_one) ha hb hab
    simp only [smul_eq_mul, hcomb, Real.log_one, mul_zero, add_zero, Real.log_inv] at hconc
    have hlog_bound : -Real.log Y ≤ Λ * (1 - Y) := by
      have ha_mul : a * Real.log κ = Λ * (1 - Y) := by
        dsimp [a, Λ]
        field_simp
      linarith
    have h1Y_pos : 0 < 1 - Y := sub_pos.mpr hlt
    rw [div_le_iff₀ h1Y_pos]
    calc
      1 - Y ^ δ ≤ δ * (-Real.log Y) := hnum
      _ ≤ δ * (Λ * (1 - Y)) := mul_le_mul_of_nonneg_left hlog_bound hδ0
      _ = Λ * δ * (1 - Y) := by ring
  · rw [powerSplitRatio_eq_one rfl]
    calc
      δ = 1 * δ := (one_mul δ).symm
      _ ≤ Λ * δ := mul_le_mul_of_nonneg_right hΛ_ge_one hδ0
  · rw [powerSplitRatio_gt_one hgt]
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    have hpow_split : Y ^ (1 - δ) = Y * (Y ^ (1 - δ)) ^ (-(δ / (1 - δ))) := by
      rw [← Real.rpow_mul hY_pos.le]
      have hexp_eq : (1 - δ) * (-(δ / (1 - δ))) = -δ := by
        have hne : 1 - δ ≠ 0 := h1δ_pos.ne'
        field_simp
      rw [hexp_eq, sub_eq_add_neg, Real.rpow_add hY_pos, Real.rpow_one]
    have hW_pos : 0 < Y ^ (1 - δ) := Real.rpow_pos_of_pos hY_pos (1 - δ)
    have hexp : -(δ / (1 - δ)) * Real.log (Y ^ (1 - δ)) + 1 ≤
        (Y ^ (1 - δ)) ^ (-(δ / (1 - δ))) := by
      rw [Real.rpow_def_of_pos hW_pos, mul_comm (Real.log (Y ^ (1 - δ))) (-(δ / (1 - δ)))]
      exact Real.add_one_le_exp _
    have hlogW : (δ / (1 - δ)) * Real.log (Y ^ (1 - δ)) = δ * Real.log Y := by
      rw [Real.log_rpow hY_pos (1 - δ)]
      have hne : 1 - δ ≠ 0 := h1δ_pos.ne'
      field_simp
    have hnum : Y - Y ^ (1 - δ) ≤ δ * (Y * Real.log Y) := by
      rw [hpow_split]
      have h1 : 1 - (Y ^ (1 - δ)) ^ (-(δ / (1 - δ))) ≤ δ * Real.log Y := by linarith
      calc
        Y - Y * (Y ^ (1 - δ)) ^ (-(δ / (1 - δ)))
            = Y * (1 - (Y ^ (1 - δ)) ^ (-(δ / (1 - δ)))) := by ring
        _ ≤ Y * (δ * Real.log Y) := mul_le_mul_of_nonneg_left h1 hY_pos.le
        _ = δ * (Y * Real.log Y) := by ring
    set a : ℝ := (κ - Y) / (κ - 1)
    set b : ℝ := (Y - 1) / (κ - 1)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hY.2) hκ_sub.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hgt.le) hκ_sub.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp
      ring
    have hcomb : a * 1 + b * κ = Y := by
      dsimp [a, b]
      field_simp
      ring
    have hconv := Real.convexOn_mul_log.2
      (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hκ_pos.le) ha hb hab
    simp only [smul_eq_mul, hcomb, Real.log_one, mul_zero, zero_add] at hconv
    have hlog_bound : Y * Real.log Y ≤ Λ * (Y - 1) := by
      have hb_mul : b * (κ * Real.log κ) = Λ * (Y - 1) := by
        dsimp [b, Λ]
        ring
      linarith
    have hY1_pos : 0 < Y - 1 := sub_pos.mpr hgt
    rw [div_le_iff₀ hY1_pos]
    calc
      Y - Y ^ (1 - δ) ≤ δ * (Y * Real.log Y) := hnum
      _ ≤ δ * (Λ * (Y - 1)) := mul_le_mul_of_nonneg_left hlog_bound hδ0
      _ = Λ * δ * (Y - 1) := by ring

/-! ### Conditioned Power Coefficient Bound -/

/-- Pointwise squared bound for the conditioned power coupling perturbation coefficients. -/
theorem conditionedPowerRatio_sq_le {κ Y δ lam : ℝ} (hκ : 1 < κ)
    (hY : Y ∈ Set.Icc κ⁻¹ κ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hlam : lam ∈ Set.Icc κ⁻¹ κ) :
    let r := lam / Y
    let S := (1 - Y) / 2
    (powerSplitRatio δ Y * (if S > 0 then 1 else r)) ^ 2 ≤
      κ * (κ * Real.log κ / (κ - 1)) ^ 2 * δ ^ 2 * lam := by
  intro r S
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hY_pos : 0 < Y := lt_of_lt_of_le (inv_pos.mpr hκ_pos) hY.1
  have hlam_pos : 0 < lam := lt_of_lt_of_le (inv_pos.mpr hκ_pos) hlam.1
  set Λ : ℝ := κ * Real.log κ / (κ - 1)
  have hΛ_ge_one : 1 ≤ Λ := one_le_kappa_mul_log_div hκ
  have hΛ_sq : 1 ≤ Λ ^ 2 := by nlinarith
  have hone_le_klam : 1 ≤ κ * lam := by
    have := mul_le_mul_of_nonneg_left hlam.1 hκ_pos.le
    rwa [mul_inv_cancel₀ hκ_pos.ne'] at this
  have hlam_sq : lam ^ 2 ≤ κ * lam := by
    calc
      lam ^ 2 = lam * lam := sq lam
      _ ≤ κ * lam := mul_le_mul_of_nonneg_right hlam.2 hlam_pos.le
  rcases lt_trichotomy Y 1 with hlt | rfl | hgt
  · have hS : S > 0 := by dsimp [S]; linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h), mul_one]
    have hpr_nonneg : 0 ≤ powerSplitRatio δ Y := powerSplitRatio_nonneg hδ0 hδ1 hY_pos
    have hpr_le : powerSplitRatio δ Y ≤ Λ * δ := powerSplitRatio_le hκ hY hδ0 hδ1
    have hsq : powerSplitRatio δ Y ^ 2 ≤ Λ ^ 2 * δ ^ 2 := by
      have : powerSplitRatio δ Y ^ 2 ≤ (Λ * δ) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg (zero_le_one.trans hΛ_ge_one) hδ0]) hpr_le
      linarith [show (Λ * δ) ^ 2 = Λ ^ 2 * δ ^ 2 by ring]
    calc
      powerSplitRatio δ Y ^ 2 ≤ (Λ ^ 2 * δ ^ 2) * 1 := by linarith
      _ ≤ (Λ ^ 2 * δ ^ 2) * (κ * lam) :=
        mul_le_mul_of_nonneg_left hone_le_klam (by positivity)
      _ = κ * Λ ^ 2 * δ ^ 2 * lam := by ring
  · have hS : ¬ S > 0 := by dsimp [S]; norm_num
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS), powerSplitRatio_eq_one rfl]
    have hr : r = lam := by dsimp [r]; exact div_one lam
    rw [hr]
    calc
      (δ * lam) ^ 2 = 1 * δ ^ 2 * lam ^ 2 := by ring
      _ ≤ Λ ^ 2 * δ ^ 2 * (κ * lam) := by
        refine mul_le_mul ?_ hlam_sq (sq_nonneg lam) (by positivity)
        exact mul_le_mul_of_nonneg_right hΛ_sq (sq_nonneg δ)
      _ = κ * Λ ^ 2 * δ ^ 2 * lam := by ring
  · have hS : ¬ S > 0 := by dsimp [S]; linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS), powerSplitRatio_gt_one hgt]
    have hexp : -δ * Real.log Y + 1 ≤ Y ^ (-δ) := by
      rw [Real.rpow_def_of_pos hY_pos, mul_comm (Real.log Y) (-δ)]
      exact Real.add_one_le_exp (-δ * Real.log Y)
    have hpow_neg_le_one : Y ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hgt.le (neg_nonpos.mpr hδ0)
    have hlog_le : Real.log Y ≤ Y - 1 := Real.log_le_sub_one_of_pos hY_pos
    have h1_sub_le : 1 - Y ^ (-δ) ≤ δ * (Y - 1) := by
      have h1 : 1 - Y ^ (-δ) ≤ δ * Real.log Y := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_le hδ0)
    have hY1_pos : 0 < Y - 1 := sub_pos.mpr hgt
    have hfrac_nonneg : 0 ≤ (1 - Y ^ (-δ)) / (Y - 1) :=
      div_nonneg (sub_nonneg.mpr hpow_neg_le_one) hY1_pos.le
    have hfrac_le : (1 - Y ^ (-δ)) / (Y - 1) ≤ δ := by
      rw [div_le_iff₀ hY1_pos]
      exact h1_sub_le
    have hprod_eq : ((Y - Y ^ (1 - δ)) / (Y - 1)) * r =
        lam * ((1 - Y ^ (-δ)) / (Y - 1)) := by
      have hpow_split : Y ^ (1 - δ) = Y * Y ^ (-δ) := by
        rw [sub_eq_add_neg, Real.rpow_add hY_pos, Real.rpow_one]
      dsimp [r]
      rw [hpow_split]
      field_simp
    rw [hprod_eq]
    have hprod_nonneg : 0 ≤ lam * ((1 - Y ^ (-δ)) / (Y - 1)) :=
      mul_nonneg hlam_pos.le hfrac_nonneg
    have hprod_le : lam * ((1 - Y ^ (-δ)) / (Y - 1)) ≤ lam * δ :=
      mul_le_mul_of_nonneg_left hfrac_le hlam_pos.le
    have hsq : (lam * ((1 - Y ^ (-δ)) / (Y - 1))) ^ 2 ≤ δ ^ 2 * lam ^ 2 := by
      have : (lam * ((1 - Y ^ (-δ)) / (Y - 1))) ^ 2 ≤ (lam * δ) ^ 2 :=
        sq_le_sq' (by linarith) hprod_le
      linarith [show (lam * δ) ^ 2 = δ ^ 2 * lam ^ 2 by ring]
    calc
      (lam * ((1 - Y ^ (-δ)) / (Y - 1))) ^ 2 ≤ 1 * δ ^ 2 * lam ^ 2 := by linarith
      _ ≤ Λ ^ 2 * δ ^ 2 * (κ * lam) := by
        refine mul_le_mul ?_ hlam_sq (sq_nonneg lam) (by positivity)
        exact mul_le_mul_of_nonneg_right hΛ_sq (sq_nonneg δ)
      _ = κ * Λ ^ 2 * δ ^ 2 * lam := by ring

/-! ### Boolean Bridge Scalar Identities and Derivatives -/

/-- Exponential decay factor $\gamma(T_{\mathrm{o}}, t) = e^{-(T_{\mathrm{o}} - t)}$ for the
Boolean heat bridge. -/
noncomputable def bridgeGamma (To t : ℝ) : ℝ := Real.exp (-(To - t))

/-- First Boolean bridge linear coefficient
$a(a_0, T_{\mathrm{o}}, t) = \frac{\gamma(1 - a_0^2)}{1 - a_0^2 \gamma^2}$. -/
noncomputable def bridgeCoeffA (a To t : ℝ) : ℝ :=
  bridgeGamma To t * (1 - a ^ 2) / (1 - a ^ 2 * bridgeGamma To t ^ 2)

/-- Second Boolean bridge linear coefficient
$b(a_0, T_{\mathrm{o}}, t) = \frac{a_0(1 - \gamma^2)}{1 - a_0^2 \gamma^2}$. -/
noncomputable def bridgeCoeffB (a To t : ℝ) : ℝ :=
  a * (1 - bridgeGamma To t ^ 2) / (1 - a ^ 2 * bridgeGamma To t ^ 2)

/-- Definitional unfolding lemma for `bridgeGamma`. -/
theorem bridgeGamma_def (To t : ℝ) :
    bridgeGamma To t = Real.exp (-(To - t)) := rfl

/-- Definitional unfolding lemma for `bridgeCoeffA`. -/
theorem bridgeCoeffA_def (a To t : ℝ) :
    bridgeCoeffA a To t =
      bridgeGamma To t * (1 - a ^ 2) / (1 - a ^ 2 * bridgeGamma To t ^ 2) := rfl

/-- Definitional unfolding lemma for `bridgeCoeffB`. -/
theorem bridgeCoeffB_def (a To t : ℝ) :
    bridgeCoeffB a To t =
      a * (1 - bridgeGamma To t ^ 2) / (1 - a ^ 2 * bridgeGamma To t ^ 2) := rfl

/-- Strict positivity of `bridgeGamma`. -/
theorem bridgeGamma_pos (To t : ℝ) : 0 < bridgeGamma To t :=
  Real.exp_pos (-(To - t))

/-- Upper bound `bridgeGamma To t ≤ 1` for $t \le T_{\mathrm{o}}$. -/
theorem bridgeGamma_le_one {To t : ℝ} (ht : t ≤ To) : bridgeGamma To t ≤ 1 := by
  rw [bridgeGamma_def, Real.exp_le_one_iff]
  linarith

/-- Terminal value `bridgeGamma To To = 1`. -/
@[simp]
theorem bridgeGamma_To (To : ℝ) : bridgeGamma To To = 1 := by
  simp [bridgeGamma_def]

private lemma one_sub_sq_mul_bridgeGamma_sq_pos {a To t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht : t ≤ To) :
    0 < 1 - a ^ 2 * bridgeGamma To t ^ 2 := by
  have hγ_pos : 0 < bridgeGamma To t := bridgeGamma_pos To t
  have hγ_le : bridgeGamma To t ≤ 1 := bridgeGamma_le_one ht
  have ha_sq : a ^ 2 < 1 := by nlinarith
  have hγ_sq : bridgeGamma To t ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- Nonnegativity of `bridgeCoeffA` for $0 < a < 1$ and $t \le T_{\mathrm{o}}$. -/
theorem bridgeCoeffA_nonneg {a To t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : t ≤ To) :
    0 ≤ bridgeCoeffA a To t := by
  rw [bridgeCoeffA_def]
  have hγ_pos : 0 < bridgeGamma To t := bridgeGamma_pos To t
  have ha_sq : 0 < 1 - a ^ 2 := by nlinarith
  have hden : 0 < 1 - a ^ 2 * bridgeGamma To t ^ 2 :=
    one_sub_sq_mul_bridgeGamma_sq_pos ha0 ha1 ht
  exact div_nonneg (mul_nonneg hγ_pos.le ha_sq.le) hden.le

/-- Nonnegativity of `bridgeCoeffB` for $0 < a < 1$ and $t \le T_{\mathrm{o}}$. -/
theorem bridgeCoeffB_nonneg {a To t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : t ≤ To) :
    0 ≤ bridgeCoeffB a To t := by
  rw [bridgeCoeffB_def]
  have hγ_pos : 0 < bridgeGamma To t := bridgeGamma_pos To t
  have hγ_le : bridgeGamma To t ≤ 1 := bridgeGamma_le_one ht
  have hγ_sq : 0 ≤ 1 - bridgeGamma To t ^ 2 := by nlinarith
  have hden : 0 < 1 - a ^ 2 * bridgeGamma To t ^ 2 :=
    one_sub_sq_mul_bridgeGamma_sq_pos ha0 ha1 ht
  exact div_nonneg (mul_nonneg ha0.le hγ_sq) hden.le

/-- Sub-convexity bound `bridgeCoeffA a To t + bridgeCoeffB a To t ≤ 1` for $0 < a < 1$ and
$t \le T_{\mathrm{o}}$. -/
theorem bridgeCoeffA_add_bridgeCoeffB_le_one {a To t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht : t ≤ To) :
    bridgeCoeffA a To t + bridgeCoeffB a To t ≤ 1 := by
  rw [bridgeCoeffA_def, bridgeCoeffB_def]
  set γ : ℝ := bridgeGamma To t
  have hγ_pos : 0 < γ := bridgeGamma_pos To t
  have hγ_le : γ ≤ 1 := bridgeGamma_le_one ht
  have hden : 0 < 1 - a ^ 2 * γ ^ 2 := one_sub_sq_mul_bridgeGamma_sq_pos ha0 ha1 ht
  rw [← add_div, div_le_one hden]
  have haγ : a * γ ≤ 1 := by nlinarith
  have hfact : (1 - a ^ 2 * γ ^ 2) - (γ * (1 - a ^ 2) + a * (1 - γ ^ 2)) =
      (1 - γ) * (1 - a) * (1 - a * γ) := by ring
  have hprod : 0 ≤ (1 - γ) * (1 - a) * (1 - a * γ) := by
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> linarith
  linarith

/-- Terminal value `bridgeCoeffA a To To = 1` for $0 < a < 1$. -/
theorem bridgeCoeffA_To {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (To : ℝ) :
    bridgeCoeffA a To To = 1 := by
  rw [bridgeCoeffA_def, bridgeGamma_To]
  have hden : 1 - a ^ 2 ≠ 0 := by nlinarith
  field_simp

/-- Terminal value `bridgeCoeffB a To To = 0`. -/
@[simp]
theorem bridgeCoeffB_To (a To : ℝ) : bridgeCoeffB a To To = 0 := by
  simp [bridgeCoeffB_def]

private lemma one_add_mul_bridgeGamma_mul_ne_zero {a To t ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht : t ≤ To) (hε : ε = 1 ∨ ε = -1) :
    1 + a * bridgeGamma To t * ε ≠ 0 := by
  have hγ_pos : 0 < bridgeGamma To t := bridgeGamma_pos To t
  have hγ_le : bridgeGamma To t ≤ 1 := bridgeGamma_le_one ht
  rcases hε with rfl | rfl <;> nlinarith

/-- Rational representation of the Boolean bridge conditional coordinate expectation for
sign variables $\varepsilon, y \in \{1, -1\}$. -/
theorem bridge_rational_identity {a To t ε y : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht : t ≤ To) (hε : ε = 1 ∨ ε = -1) (hy : y = 1 ∨ y = -1) :
    bridgeCoeffA a To t * y + bridgeCoeffB a To t * (ε * y) =
      y * (bridgeGamma To t + a * ε) / (1 + a * bridgeGamma To t * ε) := by
  rw [bridgeCoeffA_def, bridgeCoeffB_def]
  set γ : ℝ := bridgeGamma To t
  have hden1 : 1 - a ^ 2 * γ ^ 2 ≠ 0 :=
    (one_sub_sq_mul_bridgeGamma_sq_pos ha0 ha1 ht).ne'
  have hden2 : 1 + a * γ * ε ≠ 0 :=
    one_add_mul_bridgeGamma_mul_ne_zero ha0 ha1 ht hε
  have hcomb : γ * (1 - a ^ 2) / (1 - a ^ 2 * γ ^ 2) * y +
      a * (1 - γ ^ 2) / (1 - a ^ 2 * γ ^ 2) * (ε * y) =
      (γ * (1 - a ^ 2) * y + a * (1 - γ ^ 2) * (ε * y)) / (1 - a ^ 2 * γ ^ 2) := by
    ring
  rw [hcomb, div_eq_div_iff hden1 hden2]
  rcases hy with rfl | rfl <;> rcases hε with rfl | rfl <;> ring

/-- Coordinate mean interval membership and weighted bridge variance control for sign variables
$\varepsilon, y \in \{1, -1\}$. -/
theorem bridge_b_control_scalar {a To t ε y : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht : t ≤ To) (hε : ε = 1 ∨ ε = -1) (hy : y = 1 ∨ y = -1) :
    let lam := (1 - a * bridgeGamma To t * ε) / (1 + a * bridgeGamma To t * ε)
    let m := bridgeCoeffA a To t * y + bridgeCoeffB a To t * (ε * y)
    m ∈ Set.Icc (-1 : ℝ) 1 ∧
      lam * bridgeCoeffB a To t ^ 2 ≤ (a ^ 2 / (1 - a ^ 2)) * (1 - m ^ 2) := by
  intro lam m
  set γ : ℝ := bridgeGamma To t
  have hγ_pos : 0 < γ := bridgeGamma_pos To t
  have hγ_le : γ ≤ 1 := bridgeGamma_le_one ht
  have ha_sq_pos : 0 < 1 - a ^ 2 := by nlinarith
  have hden1 : 0 < 1 - a ^ 2 * γ ^ 2 := one_sub_sq_mul_bridgeGamma_sq_pos ha0 ha1 ht
  have hden2 : 1 + a * γ * ε ≠ 0 :=
    one_add_mul_bridgeGamma_mul_ne_zero ha0 ha1 ht hε
  have hm_eq : m = y * (γ + a * ε) / (1 + a * γ * ε) :=
    bridge_rational_identity ha0 ha1 ht hε hy
  have h1m2 : 1 - m ^ 2 = (1 - γ ^ 2) * (1 - a ^ 2) / (1 + a * γ * ε) ^ 2 := by
    rw [hm_eq, div_pow, one_sub_div (pow_ne_zero 2 hden2)]
    congr 1
    rcases hy with rfl | rfl <;> rcases hε with rfl | rfl <;> ring
  have hm_mem : m ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1m2_nonneg : 0 ≤ 1 - m ^ 2 := by
      rw [h1m2]
      have hγ_sq : 0 ≤ 1 - γ ^ 2 := by nlinarith
      exact div_nonneg (mul_nonneg hγ_sq ha_sq_pos.le) (sq_nonneg _)
    have hm_sq_le : m ^ 2 ≤ 1 ^ 2 := by linarith
    exact abs_le_of_sq_le_sq' hm_sq_le zero_le_one
  refine ⟨hm_mem, ?_⟩
  have hrhs : (a ^ 2 / (1 - a ^ 2)) * (1 - m ^ 2) =
      a ^ 2 * (1 - γ ^ 2) / (1 + a * γ * ε) ^ 2 := by
    rw [h1m2]
    have h1 : 1 - a ^ 2 ≠ 0 := ha_sq_pos.ne'
    have h2 : (1 + a * γ * ε) ^ 2 ≠ 0 := pow_ne_zero 2 hden2
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h2) h2]
    ring
  have hlhs : lam * bridgeCoeffB a To t ^ 2 =
      (a ^ 2 * (1 - γ ^ 2) / (1 + a * γ * ε) ^ 2) * ((1 - γ ^ 2) / (1 - a ^ 2 * γ ^ 2)) := by
    dsimp [lam]
    rw [bridgeCoeffB_def]
    change ((1 - a * γ * ε) / (1 + a * γ * ε)) *
        (a * (1 - γ ^ 2) / (1 - a ^ 2 * γ ^ 2)) ^ 2 =
      (a ^ 2 * (1 - γ ^ 2) / (1 + a * γ * ε) ^ 2) * ((1 - γ ^ 2) / (1 - a ^ 2 * γ ^ 2))
    have hd1 : (1 + a * γ * ε) * (1 - a ^ 2 * γ ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero hden2 (pow_ne_zero 2 hden1.ne')
    have hd2 : (1 + a * γ * ε) ^ 2 * (1 - a ^ 2 * γ ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hden2) hden1.ne'
    rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff hd1 hd2]
    rcases hε with rfl | rfl <;> ring
  rw [hrhs, hlhs]
  have hpref_nonneg : 0 ≤ a ^ 2 * (1 - γ ^ 2) / (1 + a * γ * ε) ^ 2 := by
    have hγ_sq : 0 ≤ 1 - γ ^ 2 := by nlinarith
    exact div_nonneg (mul_nonneg (sq_nonneg a) hγ_sq) (sq_nonneg _)
  have hratio_le : (1 - γ ^ 2) / (1 - a ^ 2 * γ ^ 2) ≤ 1 := by
    rw [div_le_one hden1]
    have ha_sq_le : a ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg γ]
  calc
    (a ^ 2 * (1 - γ ^ 2) / (1 + a * γ * ε) ^ 2) * ((1 - γ ^ 2) / (1 - a ^ 2 * γ ^ 2))
        ≤ (a ^ 2 * (1 - γ ^ 2) / (1 + a * γ * ε) ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio_le hpref_nonneg
    _ = a ^ 2 * (1 - γ ^ 2) / (1 + a * γ * ε) ^ 2 := mul_one _

/-- Derivative of `bridgeGamma To` with respect to $t$. -/
theorem hasDerivAt_bridgeGamma (To t : ℝ) :
    HasDerivAt (bridgeGamma To) (bridgeGamma To t) t := by
  have h := ((hasDerivAt_id t).sub_const To).exp
  convert h using 1
  · ext s
    simp [bridgeGamma_def]
  · simp [bridgeGamma_def]

/-- Derivative of `bridgeCoeffA a To` with respect to $t$ for $0 < a < 1$ and
$t \le T_{\mathrm{o}}$. -/
theorem hasDerivAt_bridgeCoeffA {a To t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : t ≤ To) :
    HasDerivAt (bridgeCoeffA a To)
      (bridgeGamma To t * (1 - a ^ 2) * (1 + a ^ 2 * bridgeGamma To t ^ 2) /
        (1 - a ^ 2 * bridgeGamma To t ^ 2) ^ 2) t := by
  have hγ : HasDerivAt (bridgeGamma To) (bridgeGamma To t) t := hasDerivAt_bridgeGamma To t
  have hnum : HasDerivAt (fun s : ℝ ↦ bridgeGamma To s * (1 - a ^ 2))
      (bridgeGamma To t * (1 - a ^ 2)) t := hγ.mul_const (1 - a ^ 2)
  have hγ2 : HasDerivAt (fun s : ℝ ↦ bridgeGamma To s ^ 2)
      (2 * bridgeGamma To t ^ (2 - 1) * bridgeGamma To t) t := hγ.pow 2
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - a ^ 2 * bridgeGamma To s ^ 2)
      (-2 * a ^ 2 * bridgeGamma To t ^ 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hγ2.const_mul (a ^ 2))).congr_deriv (by ring)
  have hden_ne : 1 - a ^ 2 * bridgeGamma To t ^ 2 ≠ 0 :=
    (one_sub_sq_mul_bridgeGamma_sq_pos ha0 ha1 ht).ne'
  exact (hnum.fun_div hden hden_ne).congr_deriv (by ring)

/-- Derivative of `bridgeCoeffB a To` with respect to $t$ for $0 < a < 1$ and
$t \le T_{\mathrm{o}}$. -/
theorem hasDerivAt_bridgeCoeffB {a To t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : t ≤ To) :
    HasDerivAt (bridgeCoeffB a To)
      (-2 * a * bridgeGamma To t ^ 2 * (1 - a ^ 2) /
        (1 - a ^ 2 * bridgeGamma To t ^ 2) ^ 2) t := by
  have hγ : HasDerivAt (bridgeGamma To) (bridgeGamma To t) t := hasDerivAt_bridgeGamma To t
  have hγ2 : HasDerivAt (fun s : ℝ ↦ bridgeGamma To s ^ 2)
      (2 * bridgeGamma To t ^ (2 - 1) * bridgeGamma To t) t := hγ.pow 2
  have hnum : HasDerivAt (fun s : ℝ ↦ a * (1 - bridgeGamma To s ^ 2))
      (-2 * a * bridgeGamma To t ^ 2) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub hγ2).const_mul a).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - a ^ 2 * bridgeGamma To s ^ 2)
      (-2 * a ^ 2 * bridgeGamma To t ^ 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hγ2.const_mul (a ^ 2))).congr_deriv (by ring)
  have hden_ne : 1 - a ^ 2 * bridgeGamma To t ^ 2 ≠ 0 :=
    (one_sub_sq_mul_bridgeGamma_sq_pos ha0 ha1 ht).ne'
  exact (hnum.fun_div hden hden_ne).congr_deriv (by ring)

/-- Backward differential equation satisfied by the Boolean bridge conditional mean
$m_t = a_t y + b_t x y \zeta$ for sign variables $x, y, \zeta \in \{1, -1\}$. -/
theorem bridge_mean_ode {a To t x y ζ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (ht : t ≤ To) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hζ : ζ = 1 ∨ ζ = -1) :
    HasDerivAt
      (fun s ↦ bridgeCoeffA a To s * y + bridgeCoeffB a To s * (x * y * ζ))
      (((1 - a * bridgeGamma To t * x * ζ) / (1 + a * bridgeGamma To t * x * ζ)) *
        (bridgeCoeffA a To t * y))
      t := by
  have hA := (hasDerivAt_bridgeCoeffA ha0 ha1 ht).mul_const y
  have hB := (hasDerivAt_bridgeCoeffB ha0 ha1 ht).mul_const (x * y * ζ)
  refine (hA.add hB).congr_deriv ?_
  rw [bridgeCoeffA_def]
  set γ : ℝ := bridgeGamma To t
  have hden1 : 1 - a ^ 2 * γ ^ 2 ≠ 0 :=
    (one_sub_sq_mul_bridgeGamma_sq_pos ha0 ha1 ht).ne'
  have hden2 : 1 + a * γ * x * ζ ≠ 0 := by
    have hγ_pos : 0 < γ := bridgeGamma_pos To t
    have hγ_le : γ ≤ 1 := bridgeGamma_le_one ht
    rcases hx with rfl | rfl <;> rcases hζ with rfl | rfl <;> nlinarith
  have hlhs : γ * (1 - a ^ 2) * (1 + a ^ 2 * γ ^ 2) / (1 - a ^ 2 * γ ^ 2) ^ 2 * y +
      -2 * a * γ ^ 2 * (1 - a ^ 2) / (1 - a ^ 2 * γ ^ 2) ^ 2 * (x * y * ζ) =
      (γ * (1 - a ^ 2) * (1 + a ^ 2 * γ ^ 2) * y -
        2 * a * γ ^ 2 * (1 - a ^ 2) * (x * y * ζ)) / (1 - a ^ 2 * γ ^ 2) ^ 2 := by
    ring
  have hrhs : (1 - a * γ * x * ζ) / (1 + a * γ * x * ζ) *
      (γ * (1 - a ^ 2) / (1 - a ^ 2 * γ ^ 2) * y) =
      ((1 - a * γ * x * ζ) * γ * (1 - a ^ 2) * y) /
        ((1 + a * γ * x * ζ) * (1 - a ^ 2 * γ ^ 2)) := by
    field_simp
  rw [hlhs, hrhs, div_eq_div_iff (pow_ne_zero 2 hden1) (mul_ne_zero hden2 hden1)]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hζ with rfl | rfl <;> ring

/-! ### Series and Band Recurrence Closure -/

/-- Upper bound $\sum_{r=0}^{m-1} (r + 1)^{-1/2} \le 2\sqrt{m}$. -/
theorem sum_rpow_neg_half_le (m : ℕ) :
    ∑ r ∈ Finset.range m, ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1_pos
    have hrpow : ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((m : ℝ) + 1) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg hm1_pos.le, one_div]
    have hstep : 2 * Real.sqrt m + 1 / Real.sqrt ((m : ℝ) + 1) ≤
        2 * Real.sqrt ((m : ℝ) + 1) := by
      rw [← sub_nonneg]
      have hprod : 2 * Real.sqrt m * Real.sqrt ((m : ℝ) + 1) ≤ 2 * (m : ℝ) + 1 := by
        have hsq : (2 * Real.sqrt m * Real.sqrt ((m : ℝ) + 1)) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 := by
          calc
            (2 * Real.sqrt m * Real.sqrt ((m : ℝ) + 1)) ^ 2
                = 4 * (Real.sqrt m ^ 2 * Real.sqrt ((m : ℝ) + 1) ^ 2) := by ring
            _ = 4 * ((m : ℝ) * ((m : ℝ) + 1)) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hm1_pos.le]
            _ ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
        exact le_of_sq_le_sq hsq (by positivity)
      have hcalc : 2 * Real.sqrt ((m : ℝ) + 1) - (2 * Real.sqrt m + 1 / Real.sqrt ((m : ℝ) + 1)) =
          (2 * (m : ℝ) + 1 - 2 * Real.sqrt m * Real.sqrt ((m : ℝ) + 1)) /
            Real.sqrt ((m : ℝ) + 1) := by
        field_simp
        rw [Real.sq_sqrt hm1_pos.le]
        ring
      rw [hcalc]
      exact div_nonneg (sub_nonneg.mpr hprod) hsqrt_pos.le
    push_cast
    linarith

/-- Harmonic partial sum bound $\sum_{r=0}^{m-1} (r + 1)^{-1} \le \log(e m)$ for $m \ge 1$. -/
theorem sum_inv_succ_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range m, ((r : ℝ) + 1)⁻¹ ≤ Real.log (Real.exp 1 * m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog_step : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log m := by
      have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h
      have hrhs : (m : ℝ) / ((m : ℝ) + 1) - 1 = -((m : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      linarith
    have hlog_m : Real.log (Real.exp 1 * m) = 1 + Real.log m := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hm_pos.ne', Real.log_exp]
    have hlog_m1 : Real.log (Real.exp 1 * ((m : ℝ) + 1)) = 1 + Real.log ((m : ℝ) + 1) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hm1_pos.ne', Real.log_exp]
    push_cast
    linarith

private lemma sum_inv_succ_sq_le_two_sub (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), ((r : ℝ) + 1)⁻¹ ^ 2 ≤ 2 - ((k : ℝ) + 1)⁻¹ := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : ((k : ℝ) + 2)⁻¹ ^ 2 ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
      have hdiff : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ =
          (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
        field_simp
        ring
      rw [hdiff, inv_pow]
      refine inv_anti₀ (mul_pos hk1 hk2) ?_
      nlinarith
    have h12 : ((↑(k + 1) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [h12]
    linarith

/-- Infinite series bound $\sum_{r=0}^{\infty} (r + 1)^{-2} \le 2$. -/
theorem tsum_inv_succ_sq_le : ∑' r : ℕ, ((r : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by
  refine Real.tsum_le_of_sum_range_le (fun r ↦ by positivity) fun n ↦ ?_
  cases n with
  | zero => norm_num
  | succ k =>
    have hk : 0 ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    linarith [sum_inv_succ_sq_le_two_sub k]

/-- Closure of a contracting exponential future-band recurrence for eventually-zero nonnegative
functions on $[L, \infty)$. -/
theorem bandRecurrence_closure {A : ℝ → ℝ} (hA_nonneg : ∀ r, 0 ≤ A r)
    (hA_supp : ∃ M : ℝ, ∀ r ≥ M, A r = 0) {L C K ρ : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hρ_lt : ρ * (Real.exp 1 - 1)⁻¹ < 1)
    (hrec : ∀ r ≥ L, A r ≤ C * K / Real.sqrt r +
      ρ * ∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) * A (r + (j : ℝ) + 1)) :
    ∀ r ≥ L, A r ≤ (C / (1 - ρ * (Real.exp 1 - 1)⁻¹)) * K / Real.sqrt r := by
  rcases hA_supp with ⟨M, hM⟩
  have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hexp_sub_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr hexp_gt
  set S : ℝ := (Real.exp 1 - 1)⁻¹
  set q : ℝ := ρ * S
  set D : ℝ := C / (1 - q)
  have hS_pos : 0 < S := inv_pos.mpr hexp_sub_pos
  have hq_nonneg : 0 ≤ q := mul_nonneg hρ hS_pos.le
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hρ_lt
  have hD_nonneg : 0 ≤ D := div_nonneg hC h1q_pos.le
  have hgeom_eq : (fun j : ℕ ↦ Real.exp (-((j : ℝ) + 1))) =
      fun j : ℕ ↦ (Real.exp 1)⁻¹ * ((Real.exp 1)⁻¹) ^ j := by
    ext j
    rw [neg_add, Real.exp_add, Real.exp_neg, ← mul_one (j : ℝ), Real.exp_nat_mul,
      Real.exp_neg, ← inv_pow, mul_comm]
  have hgeom_sum : Summable (fun j : ℕ ↦ Real.exp (-((j : ℝ) + 1))) := by
    rw [hgeom_eq]
    exact (summable_geometric_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
      (inv_lt_one_of_one_lt₀ hexp_gt)).mul_left _
  have hgeom_tsum : (∑' j : ℕ, Real.exp (-((j : ℝ) + 1))) = S := by
    rw [hgeom_eq, tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
      (inv_lt_one_of_one_lt₀ hexp_gt)]
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hsub_ne : Real.exp 1 - 1 ≠ 0 := hexp_sub_pos.ne'
    dsimp [S]
    field_simp
  have hind : ∀ k : ℕ, ∀ r : ℝ, L ≤ r → M - (k : ℝ) ≤ r → A r ≤ D * K / Real.sqrt r := by
    intro k
    induction k with
    | zero =>
      intro r _ hrM
      have hAr : A r = 0 := hM r (by simpa using hrM)
      rw [hAr]
      positivity
    | succ k ih =>
      intro r hrL hrM
      have hr_pos : 0 < r := lt_of_lt_of_le hL hrL
      have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have hterm_le : ∀ j : ℕ,
          Real.exp (-((j : ℝ) + 1)) * A (r + (j : ℝ) + 1) ≤
            Real.exp (-((j : ℝ) + 1)) * (D * K / Real.sqrt r) := by
        intro j
        set rj : ℝ := r + (j : ℝ) + 1
        have hrj_ge_r : r ≤ rj := by dsimp [rj]; linarith
        have hrj_L : L ≤ rj := hrL.trans hrj_ge_r
        have hrj_M : M - (k : ℝ) ≤ rj := by
          have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hk_cast] at hrM
          dsimp [rj]
          linarith
        have hArj : A rj ≤ D * K / Real.sqrt rj := ih rj hrj_L hrj_M
        have hsqrt_le : Real.sqrt r ≤ Real.sqrt rj := Real.sqrt_le_sqrt hrj_ge_r
        have hdiv_le : D * K / Real.sqrt rj ≤ D * K / Real.sqrt r :=
          div_le_div_of_nonneg_left (mul_nonneg hD_nonneg hK) hsqrt_pos hsqrt_le
        exact mul_le_mul_of_nonneg_left (hArj.trans hdiv_le) (Real.exp_pos _).le
      have hsum_A : Summable (fun j : ℕ ↦ Real.exp (-((j : ℝ) + 1)) * A (r + (j : ℝ) + 1)) :=
        Summable.of_nonneg_of_le
          (fun j ↦ mul_nonneg (Real.exp_pos _).le (hA_nonneg _))
          hterm_le
          (hgeom_sum.mul_right (D * K / Real.sqrt r))
      have htsum_le :
          (∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) * A (r + (j : ℝ) + 1)) ≤
            S * (D * K / Real.sqrt r) := by
        calc
          (∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) * A (r + (j : ℝ) + 1))
              ≤ ∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) * (D * K / Real.sqrt r) :=
            hsum_A.tsum_le_tsum hterm_le (hgeom_sum.mul_right _)
          _ = S * (D * K / Real.sqrt r) := by rw [tsum_mul_right, hgeom_tsum]
      have hcombine : C + q * D = D := by
        have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
        dsimp [D]
        field_simp
        ring
      calc
        A r ≤ C * K / Real.sqrt r +
            ρ * ∑' j : ℕ, Real.exp (-((j : ℝ) + 1)) * A (r + (j : ℝ) + 1) := hrec r hrL
        _ ≤ C * K / Real.sqrt r + ρ * (S * (D * K / Real.sqrt r)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left htsum_le hρ) _
        _ = (C + q * D) * K / Real.sqrt r := by
          dsimp [q]
          ring
        _ = D * K / Real.sqrt r := by rw [hcombine]
  intro r hrL
  obtain ⟨k, hk⟩ := exists_nat_ge (M - r)
  exact hind k r hrL (by linarith)

end Papers.arxiv_2608_15515
