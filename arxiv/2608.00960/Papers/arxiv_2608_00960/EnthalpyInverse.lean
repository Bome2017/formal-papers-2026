module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_00960.EnthalpyModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Enthalpy Derivatives, Monotonicity, Inverse Relations, and Porous Drag

Mushy-region enthalpy reductions, piecewise effective specific heat capacity
$\mathrm{d}h/\mathrm{d}T$, global strict monotonicity of $h_1$ and $h_2$, inverse relations
$\varphi(h)$ and $T(h)$, global order and topological equivalences for $T \mapsto h_2(T)$, and
the Carman–Kozeny drag coefficient under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00960.ThermophysicalParams.enthalpyImproved_mushy_eq`,
  `enthalpyImproved_mushy_eq_simplified`, `enthalpyDeriv`, `hasDerivAt_enthalpyImproved_of_mem`,
  `mushyDensity_mul_enthalpyDeriv_eq_Γ`, `strictMono_enthalpyImproved`, `strictMono_enthalpyOrig`
- `Papers.arxiv_2608_00960.ThermophysicalParams.liquidFractionOfEnthalpy`,
  `hasDerivAt_liquidFractionOfEnthalpy`, `tempOfEnthalpy`, `enthalpyOrderIso`,
  `enthalpyHomeomorph`
- `Papers.arxiv_2608_00960.carmanKozenyDrag`, `strictMonoOn_carmanKozenyDrag`

## Source correspondence

- `paper.tex`:
  - `subsec_matched_density_mushy_stefan`, `subsec_unmatched_density_mushy_stefan`, `eqn_hm`:
    mushy-region enthalpy formulas, volumetric heat capacity identity, and equal-density cases.
  - `subsec_improved_lf_h_T_relations`, `eqn_phi_h_improved`, `eqn_T_h_improved`,
    `eqn_dhdT_improved`, `eqn_divu_casewise`, `eqn_carman_kozeny`: inverse relations,
    derivatives $\mathrm{d}h/\mathrm{d}T$ and $\mathrm{d}\varphi/\mathrm{d}h$, and porous drag.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Set

namespace ThermophysicalParams

variable (p : ThermophysicalParams)

/-! ### Mushy-Region Enthalpy Reductions and Effective Heat Capacity Derivative -/

/-- Agreement of `mushyDensity` with `densityOfFraction ∘ liquidFractionImproved` on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
lemma mushyDensity_eq_densityOfFraction {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    p.mushyDensity T = p.densityOfFraction (p.liquidFractionImproved T) := by
  rw [mushyDensity_def, ρT_def, densityOfFraction_def,
    p.liquidFractionImproved_eq_ratio_of_Icc hlo hhi]
  have hΔ := p.ΔT_ne_zero; field_simp [hΔ]; ring

/-- Expanded mushy-region formula for $h_2(T)$ on $[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
theorem enthalpyImproved_mushy_eq {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    p.enthalpyImproved T = p.hsol + p.ρL * p.Cbar * (T - p.Tsol) / p.mushyDensity T +
      p.ρL * p.L * (T - p.Tsol) / (p.mushyDensity T * p.ΔT) := by
  have hρne := (p.mushyDensity_pos hlo hhi).ne'; have hΔ := p.ΔT_ne_zero
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [enthalpyImproved_Tliq, mushyDensity_Tliq, hliq_def, ← ΔT_def]
    have hρL_ne := p.hρL.ne'; field_simp [hρL_ne, hΔ]; ring
  · rw [p.enthalpyImproved_of_mem hlo hlt, mushyEnthalpyImproved_def,
      ← p.mushyDensity_eq_densityOfFraction hlo hlt.le, p.liquidFractionImproved_of_mem hlo hlt]
    field_simp [hρne, hΔ]; ring

/-- Simplified mushy-region formula $h_2(T) = h^{\mathrm{sol}} + \rho^{\mathrm{L}} A
(T - T^{\mathrm{sol}}) / \rho(T)$. -/
theorem enthalpyImproved_mushy_eq_simplified {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    p.enthalpyImproved T =
      p.hsol + p.ρL * p.effectiveHeatCap * (T - p.Tsol) / p.mushyDensity T := by
  rw [p.enthalpyImproved_mushy_eq hlo hhi, effectiveHeatCap_def]
  have hρne := (p.mushyDensity_pos hlo hhi).ne'; have hΔ := p.ΔT_ne_zero
  field_simp [hρne, hΔ]; ring

/-- Equal-density formula $h_2(T) = h^{\mathrm{sol}} + A(T - T^{\mathrm{sol}})$ on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
theorem enthalpyImproved_mushy_eq_of_eq_density (hρ : p.ρS = p.ρL) {T : ℝ}
    (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    p.enthalpyImproved T = p.hsol + p.effectiveHeatCap * (T - p.Tsol) := by
  rw [p.enthalpyImproved_mushy_eq_simplified hlo hhi,
    p.mushyDensity_eq_densityOfFraction hlo hhi, p.densityOfFraction_eq_of_eq_density hρ, ← hρ]
  have hρS_ne := p.hρS.ne'; field_simp [hρS_ne]

/-- Piecewise effective specific heat capacity $\mathrm{d}h/\mathrm{d}T$ of $h_2$. -/
noncomputable def enthalpyDeriv (T : ℝ) : ℝ :=
  if T < p.Tsol then p.CS
  else if T < p.Tliq then p.ρL * p.ρS * p.effectiveHeatCap / p.mushyDensity T ^ 2 else p.CL
/-- Unfolding identity for `ThermophysicalParams.enthalpyDeriv`. -/
lemma enthalpyDeriv_def (T : ℝ) : p.enthalpyDeriv T = if T < p.Tsol then p.CS
    else if T < p.Tliq then p.ρL * p.ρS * p.effectiveHeatCap / p.mushyDensity T ^ 2
    else p.CL := by rfl
/-- Solid-region evaluation of `enthalpyDeriv` for $T < T^{\mathrm{sol}}$. -/
lemma enthalpyDeriv_of_lt {T : ℝ} (hT : T < p.Tsol) : p.enthalpyDeriv T = p.CS := by
  rw [enthalpyDeriv_def, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
/-- Mushy-region evaluation of `enthalpyDeriv` on $[T^{\mathrm{sol}}, T^{\mathrm{liq}})$. -/
lemma enthalpyDeriv_of_mem {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T < p.Tliq) :
    p.enthalpyDeriv T = p.ρL * p.ρS * p.effectiveHeatCap / p.mushyDensity T ^ 2 := by
  rw [enthalpyDeriv_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlo),
    ite_eq_left_iff.mpr fun h ↦ absurd hhi h]
/-- Liquid-region evaluation of `enthalpyDeriv` for $T \ge T^{\mathrm{liq}}$. -/
lemma enthalpyDeriv_of_ge {T : ℝ} (hT : p.Tliq ≤ T) : p.enthalpyDeriv T = p.CL := by
  rw [enthalpyDeriv_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (p.hT_lt.le.trans hT)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hT)]

/-- Strict positivity of `enthalpyDeriv` for all $T \in \mathbb{R}$. -/
lemma enthalpyDeriv_pos (T : ℝ) : 0 < p.enthalpyDeriv T := by
  by_cases h1 : T < p.Tsol
  · rw [p.enthalpyDeriv_of_lt h1]; exact p.hCS
  · push Not at h1; by_cases h2 : T < p.Tliq
    · rw [p.enthalpyDeriv_of_mem h1 h2]
      exact div_pos (mul_pos (mul_pos p.hρL p.hρS) p.effectiveHeatCap_pos)
        (sq_pos_of_pos (p.mushyDensity_pos h1 h2.le))
    · push Not at h2; rw [p.enthalpyDeriv_of_ge h2]; exact p.hCL

/-- Derivative of $h_2$ in the solid region $T < T^{\mathrm{sol}}$. -/
theorem hasDerivAt_enthalpyImproved_of_lt {T : ℝ} (hT : T < p.Tsol) :
    HasDerivAt p.enthalpyImproved (p.enthalpyDeriv T) T := by
  rw [p.enthalpyDeriv_of_lt hT]
  refine HasDerivAt.congr_of_eventuallyEq
    ((((hasDerivAt_id T).sub_const p.Tr).const_mul p.CS).congr_deriv (mul_one p.CS)) ?_
  filter_upwards [gt_mem_nhds hT] with x hx; exact p.enthalpyImproved_of_lt hx

/-- Derivative of $h_2$ in the open mushy region $T \in (T^{\mathrm{sol}}, T^{\mathrm{liq}})$. -/
theorem hasDerivAt_enthalpyImproved_of_mem {T : ℝ} (hT : T ∈ Ioo p.Tsol p.Tliq) :
    HasDerivAt p.enthalpyImproved (p.enthalpyDeriv T) T := by
  rw [p.enthalpyDeriv_of_mem hT.1.le hT.2]
  have hEq : p.enthalpyImproved =ᶠ[nhds T] fun x ↦
      p.hsol + p.ρL * p.effectiveHeatCap * (x - p.Tsol) / p.mushyDensity x := by
    filter_upwards [Ioo_mem_nhds hT.1 hT.2] with x hx
    exact p.enthalpyImproved_mushy_eq_simplified hx.1.le hx.2.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hnum : HasDerivAt (fun x ↦ p.ρL * p.effectiveHeatCap * (x - p.Tsol))
      (p.ρL * p.effectiveHeatCap) T :=
    (((hasDerivAt_id T).sub_const p.Tsol).const_mul
      (p.ρL * p.effectiveHeatCap)).congr_deriv (mul_one _)
  convert (hnum.div (p.hasDerivAt_mushyDensity T)
    (p.mushyDensity_pos hT.1.le hT.2.le).ne').const_add p.hsol using 1
  rw [mushyDensity_def]; ring

/-- Derivative of $h_2$ in the liquid region $T > T^{\mathrm{liq}}$. -/
theorem hasDerivAt_enthalpyImproved_of_gt {T : ℝ} (hT : p.Tliq < T) :
    HasDerivAt p.enthalpyImproved (p.enthalpyDeriv T) T := by
  rw [p.enthalpyDeriv_of_ge hT.le]
  refine HasDerivAt.congr_of_eventuallyEq
    (((((hasDerivAt_id T).sub_const p.Tliq).const_mul p.CL).add_const p.hliq).congr_deriv
      (mul_one p.CL)) ?_
  filter_upwards [lt_mem_nhds hT] with x hx; exact p.enthalpyImproved_of_ge hx.le

/-- Identity $\rho(T)\,\frac{\mathrm{d}h}{\mathrm{d}T}(T) = \Gamma(T)$ on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}})$. -/
theorem mushyDensity_mul_enthalpyDeriv_eq_Γ {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T < p.Tliq) :
    p.mushyDensity T * p.enthalpyDeriv T = p.Γ T := by
  rw [p.enthalpyDeriv_of_mem hlo hhi, Γ_def]
  have hρne := (p.mushyDensity_pos hlo hhi.le).ne'; field_simp [hρne]

/-- Equal-density specialization $\frac{\mathrm{d}h}{\mathrm{d}T}(T) = A$ on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}})$. -/
theorem enthalpyDeriv_eq_effectiveHeatCap_of_eq_density (hρ : p.ρS = p.ρL) {T : ℝ}
    (hlo : p.Tsol ≤ T) (hhi : T < p.Tliq) : p.enthalpyDeriv T = p.effectiveHeatCap := by
  rw [p.enthalpyDeriv_of_mem hlo hhi, p.mushyDensity_eq_densityOfFraction hlo hhi.le,
    p.densityOfFraction_eq_of_eq_density hρ, ← hρ]
  have hρS_ne := p.hρS.ne'; field_simp [hρS_ne]

/-! ### Global Strict Monotonicity of Specific Enthalpy Functions -/

/-- Strict monotonicity of the improved specific enthalpy $h_2$ on $\mathbb{R}$. -/
theorem strictMono_enthalpyImproved : StrictMono p.enthalpyImproved := by
  refine strictMono_three_pieces p.hT_lt ?_ ?_ ?_
  · intro x hx y hy hxy; rw [p.enthalpyImproved_of_lt (lt_of_lt_of_le hxy hy)]
    rcases eq_or_lt_of_le hy with rfl | hylt
    · rw [enthalpyImproved_Tsol, hsol_def]; nlinarith [p.hCS]
    · rw [p.enthalpyImproved_of_lt hylt]; nlinarith [p.hCS]
  · intro x hx y hy hxy
    rw [p.enthalpyImproved_mushy_eq_simplified hx.1 hx.2,
      p.enthalpyImproved_mushy_eq_simplified hy.1 hy.2]
    have hρx := p.mushyDensity_pos hx.1 hx.2; have hρy := p.mushyDensity_pos hy.1 hy.2
    have hdiff : p.ρL * p.effectiveHeatCap * (y - p.Tsol) / p.mushyDensity y -
        p.ρL * p.effectiveHeatCap * (x - p.Tsol) / p.mushyDensity x =
        p.ρL * p.ρS * p.effectiveHeatCap * (y - x) / (p.mushyDensity x * p.mushyDensity y) := by
      have hxne := hρx.ne'; have hyne := hρy.ne'
      field_simp [hxne, hyne]; rw [mushyDensity_def, mushyDensity_def]; ring
    linarith [div_pos (mul_pos (mul_pos (mul_pos p.hρL p.hρS) p.effectiveHeatCap_pos)
      (sub_pos.mpr hxy)) (mul_pos hρx hρy)]
  · intro x hx y hy hxy
    rw [p.enthalpyImproved_of_ge hx, p.enthalpyImproved_of_ge hy]; nlinarith [p.hCL]

/-- Affine reduction of $h_1(T)$ on $[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
theorem enthalpyOrig_mushy_eq {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    p.enthalpyOrig T = p.hsol + p.Cbar * (T - p.Tsol) + p.L * (T - p.Tsol) / p.ΔT := by
  have hΔ := p.ΔT_ne_zero
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · rw [enthalpyOrig_Tliq, hliq_def, ← ΔT_def, mul_div_cancel_right₀ _ hΔ]; ring
  · rw [p.enthalpyOrig_of_mem hlo hlt, mushyEnthalpyOrig_def, densityOfFraction_def,
      p.liquidFractionOrig_of_mem hlo hlt]
    set D := T * (p.ρS - p.ρL) + p.ρL * p.Tliq - p.ρS * p.Tsol with hD_def
    have hD1 : D ≠ 0 := (p.liquidFractionOrig_denom_pos hlo hhi).ne'
    have hρ_eq : p.ρS * (T - p.Tsol) / D * p.ρL + (1 - p.ρS * (T - p.Tsol) / D) * p.ρS =
        p.ρS * p.ρL * p.ΔT / D := by field_simp [hD1]; rw [hD_def, ΔT_def]; ring
    have hρS_ne := p.hρS.ne'; have hρL_ne := p.hρL.ne'
    have hnum_ne := (mul_pos (mul_pos p.hρS p.hρL) p.ΔT_pos).ne'
    rw [hρ_eq, show p.ρS * (T - p.Tsol) / D * (p.ρL / (p.ρS * p.ρL * p.ΔT / D)) * p.L =
      p.L * (T - p.Tsol) / p.ΔT by field_simp [hD1, hρS_ne, hρL_ne, hΔ, hnum_ne]]; ring

/-- Strict monotonicity of the original specific enthalpy $h_1$ on $\mathbb{R}$. -/
theorem strictMono_enthalpyOrig : StrictMono p.enthalpyOrig := by
  refine strictMono_three_pieces p.hT_lt ?_ ?_ ?_
  · intro x hx y hy hxy; rw [p.enthalpyOrig_of_lt (lt_of_lt_of_le hxy hy)]
    rcases eq_or_lt_of_le hy with rfl | hylt
    · rw [enthalpyOrig_Tsol, hsol_def]; nlinarith [p.hCS]
    · rw [p.enthalpyOrig_of_lt hylt]; nlinarith [p.hCS]
  · intro x hx y hy hxy
    rw [p.enthalpyOrig_mushy_eq hx.1 hx.2, p.enthalpyOrig_mushy_eq hy.1 hy.2]
    have hlat : p.L * (x - p.Tsol) / p.ΔT ≤ p.L * (y - p.Tsol) / p.ΔT :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) p.hL) p.ΔT_pos.le
    nlinarith [p.hCbar]
  · intro x hx y hy hxy
    rw [p.enthalpyOrig_of_ge hx, p.enthalpyOrig_of_ge hy]; nlinarith [p.hCL]

/-! ### Inverse Liquid-Fraction and Temperature Relations -/

/-- Positivity of the denominator of $\varphi(h)$ on $[h^{\mathrm{sol}}, h^{\mathrm{liq}}]$. -/
lemma liquidFractionOfEnthalpy_denom_pos {h : ℝ} (hlo : p.hsol ≤ h) (hhi : h ≤ p.hliq) :
    0 < p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (h - p.hsol) := by
  rw [show p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (h - p.hsol) =
    p.ρL * (p.hliq - h) + p.ρS * (h - p.hsol) by ring]
  rcases eq_or_lt_of_le hlo with rfl | hlo'
  · linarith [mul_pos p.hρL (sub_pos.mpr p.hsol_lt_hliq)]
  · linarith [mul_nonneg p.hρL.le (sub_nonneg.mpr hhi), mul_pos p.hρS (sub_pos.mpr hlo')]

/-- Piecewise liquid fraction $\varphi(h)$ as a function of specific enthalpy. -/
noncomputable def liquidFractionOfEnthalpy (h : ℝ) : ℝ :=
  if h < p.hsol then 0
  else if h < p.hliq then
    p.ρS * (h - p.hsol) / (p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (h - p.hsol)) else 1
/-- Unfolding identity for `ThermophysicalParams.liquidFractionOfEnthalpy`. -/
lemma liquidFractionOfEnthalpy_def (h : ℝ) : p.liquidFractionOfEnthalpy h =
    if h < p.hsol then 0 else if h < p.hliq then
      p.ρS * (h - p.hsol) / (p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (h - p.hsol))
    else 1 := by rfl
/-- Solid-region evaluation of `liquidFractionOfEnthalpy` for $h < h^{\mathrm{sol}}$. -/
lemma liquidFractionOfEnthalpy_of_lt {h : ℝ} (hh : h < p.hsol) :
    p.liquidFractionOfEnthalpy h = 0 := by
  rw [liquidFractionOfEnthalpy_def, ite_eq_left_iff.mpr fun h' ↦ absurd hh h']
/-- Mushy evaluation of `liquidFractionOfEnthalpy` on $[h^{\mathrm{sol}}, h^{\mathrm{liq}})$. -/
lemma liquidFractionOfEnthalpy_of_mem {h : ℝ} (hlo : p.hsol ≤ h) (hhi : h < p.hliq) :
    p.liquidFractionOfEnthalpy h =
      p.ρS * (h - p.hsol) / (p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (h - p.hsol)) := by
  rw [liquidFractionOfEnthalpy_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr hlo),
    ite_eq_left_iff.mpr fun h' ↦ absurd hhi h']
/-- Liquid-region evaluation of `liquidFractionOfEnthalpy` for $h \ge h^{\mathrm{liq}}$. -/
lemma liquidFractionOfEnthalpy_of_ge {h : ℝ} (hh : p.hliq ≤ h) :
    p.liquidFractionOfEnthalpy h = 1 := by
  rw [liquidFractionOfEnthalpy_def,
    ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr (p.hsol_lt_hliq.le.trans hh)),
    ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr hh)]
/-- Solidus boundary value $\varphi(h^{\mathrm{sol}}) = 0$. -/
@[simp] lemma liquidFractionOfEnthalpy_hsol : p.liquidFractionOfEnthalpy p.hsol = 0 := by
  rw [p.liquidFractionOfEnthalpy_of_mem le_rfl p.hsol_lt_hliq]; simp
/-- Liquidus boundary value $\varphi(h^{\mathrm{liq}}) = 1$. -/
@[simp] lemma liquidFractionOfEnthalpy_hliq : p.liquidFractionOfEnthalpy p.hliq = 1 :=
  p.liquidFractionOfEnthalpy_of_ge le_rfl

/-- Composition identity $\varphi(h_2(T)) = \varphi_2(T)$ for all $T \in \mathbb{R}$. -/
@[simp] theorem liquidFractionOfEnthalpy_enthalpyImproved (T : ℝ) :
    p.liquidFractionOfEnthalpy (p.enthalpyImproved T) = p.liquidFractionImproved T := by
  by_cases h1 : T < p.Tsol
  · rw [p.liquidFractionOfEnthalpy_of_lt
        (p.enthalpyImproved_Tsol ▸ p.strictMono_enthalpyImproved h1),
      p.liquidFractionImproved_of_lt h1]
  · push Not at h1; by_cases h2 : T < p.Tliq
    · have hlo : p.hsol ≤ p.enthalpyImproved T :=
        p.enthalpyImproved_Tsol ▸ p.strictMono_enthalpyImproved.monotone h1
      have hhi : p.enthalpyImproved T < p.hliq :=
        p.enthalpyImproved_Tliq ▸ p.strictMono_enthalpyImproved h2
      rw [p.liquidFractionOfEnthalpy_of_mem hlo hhi, p.liquidFractionImproved_of_mem h1 h2,
        p.enthalpyImproved_mushy_eq_simplified h1 h2.le, p.hliq_sub_hsol]
      have hρne := (p.mushyDensity_pos h1 h2.le).ne'; have hΔ := p.ΔT_ne_zero
      have hden_simp : p.ρL * (p.effectiveHeatCap * p.ΔT) - (p.ρL - p.ρS) *
            (p.hsol + p.ρL * p.effectiveHeatCap * (T - p.Tsol) / p.mushyDensity T - p.hsol) =
          p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT / p.mushyDensity T := by
        rw [eq_div_iff hρne]; field_simp [hρne]; rw [mushyDensity_def, ρT_def]
        field_simp [hΔ]; ring
      rw [hden_simp, div_eq_div_iff (div_pos (mul_pos (mul_pos (mul_pos p.hρL p.hρS)
        p.effectiveHeatCap_pos) p.ΔT_pos) (p.mushyDensity_pos h1 h2.le)).ne' hΔ]
      field_simp [hρne]; ring
    · push Not at h2
      rw [p.liquidFractionOfEnthalpy_of_ge
          (p.enthalpyImproved_Tliq ▸ p.strictMono_enthalpyImproved.monotone h2),
        p.liquidFractionImproved_of_ge h2]

/-- Bounds $\varphi(h) \in [0, 1]$ for all $h \in \mathbb{R}$. -/
lemma liquidFractionOfEnthalpy_mem_Icc (h : ℝ) :
    p.liquidFractionOfEnthalpy h ∈ Icc (0 : ℝ) 1 := by
  by_cases h1 : h < p.hsol
  · rw [p.liquidFractionOfEnthalpy_of_lt h1]; exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1; by_cases h2 : h < p.hliq
    · rw [p.liquidFractionOfEnthalpy_of_mem h1 h2]
      have hden := p.liquidFractionOfEnthalpy_denom_pos h1 h2.le
      exact ⟨div_nonneg (mul_nonneg p.hρS.le (sub_nonneg.mpr h1)) hden.le,
        (div_le_one hden).mpr (by linarith [mul_nonneg p.hρL.le (sub_nonneg.mpr h2.le)])⟩
    · push Not at h2; rw [p.liquidFractionOfEnthalpy_of_ge h2]; exact ⟨zero_le_one, le_rfl⟩

/-- Continuity of $\varphi(h)$ on $\mathbb{R}$. -/
theorem continuous_liquidFractionOfEnthalpy : Continuous p.liquidFractionOfEnthalpy := by
  rw [funext p.liquidFractionOfEnthalpy_def]
  refine continuous_piecewise_three p.hsol_lt_hliq continuous_const.continuousOn
    (ContinuousOn.div (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      (continuous_const.sub
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      fun h hh ↦ (p.liquidFractionOfEnthalpy_denom_pos hh.1 hh.2).ne')
    continuous_const.continuousOn (by simp) ?_
  have hden := p.liquidFractionOfEnthalpy_denom_pos p.hsol_lt_hliq.le le_rfl
  rw [show p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (p.hliq - p.hsol) =
    p.ρS * (p.hliq - p.hsol) by ring, div_self (by linarith)]

/-- Derivative $\frac{\mathrm{d}\varphi}{\mathrm{d}h}(h) = \rho(\varphi(h))^2 /
(\rho^{\mathrm{L}} \rho^{\mathrm{S}} A\,\Delta T)$ on $(h^{\mathrm{sol}}, h^{\mathrm{liq}})$. -/
theorem hasDerivAt_liquidFractionOfEnthalpy {h : ℝ} (hh : h ∈ Ioo p.hsol p.hliq) :
    HasDerivAt p.liquidFractionOfEnthalpy
      (p.densityOfFraction (p.liquidFractionOfEnthalpy h) ^ 2 /
        (p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT)) h := by
  have hEq : p.liquidFractionOfEnthalpy =ᶠ[nhds h] fun x ↦
      p.ρS * (x - p.hsol) / (p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (x - p.hsol)) := by
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with x hx
    exact p.liquidFractionOfEnthalpy_of_mem hx.1.le hx.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hnum : HasDerivAt (fun x ↦ p.ρS * (x - p.hsol)) p.ρS h :=
    (((hasDerivAt_id h).sub_const p.hsol).const_mul p.ρS).congr_deriv (mul_one _)
  have hden : HasDerivAt (fun x ↦ p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (x - p.hsol))
      (-(p.ρL - p.ρS)) h :=
    ((hasDerivAt_const h (p.ρL * (p.hliq - p.hsol))).sub
      ((((hasDerivAt_id h).sub_const p.hsol).const_mul (p.ρL - p.ρS)).congr_deriv
        (mul_one _))).congr_deriv (zero_sub _)
  set D : ℝ := p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (h - p.hsol) with hD_def
  have hD_ne : D ≠ 0 := (p.liquidFractionOfEnthalpy_denom_pos hh.1.le hh.2.le).ne'
  convert hnum.div hden hD_ne using 1
  rw [densityOfFraction_def, p.liquidFractionOfEnthalpy_of_mem hh.1.le hh.2, ← hD_def]
  have hρ_id : p.ρS * (h - p.hsol) / D * p.ρL + (1 - p.ρS * (h - p.hsol) / D) * p.ρS =
      p.ρL * p.ρS * (p.hliq - p.hsol) / D := by field_simp [hD_ne]; rw [hD_def]; ring
  rw [hρ_id, show p.ρL * p.ρS * p.effectiveHeatCap * p.ΔT = p.ρL * p.ρS * (p.hliq - p.hsol) by
    rw [p.hliq_sub_hsol]; ring,
    show p.ρS * D - p.ρS * (h - p.hsol) * -(p.ρL - p.ρS) = p.ρL * p.ρS * (p.hliq - p.hsol) by
      rw [hD_def]; ring]
  have hρL_ne := p.hρL.ne'; have hρS_ne := p.hρS.ne'; have hΔh_ne := p.hliq_sub_hsol_ne_zero
  field_simp [hD_ne, hρL_ne, hρS_ne, hΔh_ne]

/-- Positivity of the denominator of $T(h)$ on $[h^{\mathrm{sol}}, h^{\mathrm{liq}}]$. -/
lemma tempOfEnthalpy_denom_pos {h : ℝ} (hlo : p.hsol ≤ h) (hhi : h ≤ p.hliq) :
    0 < p.ρL * p.effectiveHeatCap - p.ρT * (h - p.hsol) := by
  have hmul : (p.ρL * p.effectiveHeatCap - p.ρT * (h - p.hsol)) * p.ΔT =
      p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (h - p.hsol) := by
    rw [ρT_def, p.hliq_sub_hsol]; have hΔ := p.ΔT_ne_zero; field_simp [hΔ]
  nlinarith [p.liquidFractionOfEnthalpy_denom_pos hlo hhi, p.ΔT_pos]

/-- Piecewise temperature $T(h)$, the inverse of the improved specific enthalpy $h_2(T)$. -/
noncomputable def tempOfEnthalpy (h : ℝ) : ℝ :=
  if h < p.hsol then h / p.CS + p.Tr
  else if h < p.hliq then
    p.Tsol + p.ρS * (h - p.hsol) / (p.ρL * p.effectiveHeatCap - p.ρT * (h - p.hsol))
  else p.Tliq + (h - p.hliq) / p.CL
/-- Unfolding identity for `ThermophysicalParams.tempOfEnthalpy`. -/
lemma tempOfEnthalpy_def (h : ℝ) : p.tempOfEnthalpy h =
    if h < p.hsol then h / p.CS + p.Tr else if h < p.hliq then
      p.Tsol + p.ρS * (h - p.hsol) / (p.ρL * p.effectiveHeatCap - p.ρT * (h - p.hsol))
    else p.Tliq + (h - p.hliq) / p.CL := by rfl
/-- Solid-region evaluation of `tempOfEnthalpy` for $h < h^{\mathrm{sol}}$. -/
lemma tempOfEnthalpy_of_lt {h : ℝ} (hh : h < p.hsol) : p.tempOfEnthalpy h = h / p.CS + p.Tr := by
  rw [tempOfEnthalpy_def, ite_eq_left_iff.mpr fun h' ↦ absurd hh h']
/-- Mushy-region evaluation of `tempOfEnthalpy` on $[h^{\mathrm{sol}}, h^{\mathrm{liq}})$. -/
lemma tempOfEnthalpy_of_mem {h : ℝ} (hlo : p.hsol ≤ h) (hhi : h < p.hliq) :
    p.tempOfEnthalpy h =
      p.Tsol + p.ρS * (h - p.hsol) / (p.ρL * p.effectiveHeatCap - p.ρT * (h - p.hsol)) := by
  rw [tempOfEnthalpy_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr hlo),
    ite_eq_left_iff.mpr fun h' ↦ absurd hhi h']
/-- Liquid-region evaluation of `tempOfEnthalpy` for $h \ge h^{\mathrm{liq}}$. -/
lemma tempOfEnthalpy_of_ge {h : ℝ} (hh : p.hliq ≤ h) :
    p.tempOfEnthalpy h = p.Tliq + (h - p.hliq) / p.CL := by
  rw [tempOfEnthalpy_def,
    ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr (p.hsol_lt_hliq.le.trans hh)),
    ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr hh)]
/-- Solidus boundary value $T(h^{\mathrm{sol}}) = T^{\mathrm{sol}}$. -/
@[simp] lemma tempOfEnthalpy_hsol : p.tempOfEnthalpy p.hsol = p.Tsol := by
  rw [p.tempOfEnthalpy_of_mem le_rfl p.hsol_lt_hliq]; simp
/-- Liquidus boundary value $T(h^{\mathrm{liq}}) = T^{\mathrm{liq}}$. -/
@[simp] lemma tempOfEnthalpy_hliq : p.tempOfEnthalpy p.hliq = p.Tliq := by
  simp [p.tempOfEnthalpy_of_ge le_rfl]

/-- Left inverse identity $T(h_2(T)) = T$ for all $T \in \mathbb{R}$. -/
@[simp] theorem tempOfEnthalpy_enthalpyImproved (T : ℝ) :
    p.tempOfEnthalpy (p.enthalpyImproved T) = T := by
  by_cases h1 : T < p.Tsol
  · rw [p.tempOfEnthalpy_of_lt (p.enthalpyImproved_Tsol ▸ p.strictMono_enthalpyImproved h1),
      p.enthalpyImproved_of_lt h1]
    have hCS := p.hCS.ne'; field_simp [hCS]; ring
  · push Not at h1; by_cases h2 : T < p.Tliq
    · have hlo : p.hsol ≤ p.enthalpyImproved T :=
        p.enthalpyImproved_Tsol ▸ p.strictMono_enthalpyImproved.monotone h1
      have hhi : p.enthalpyImproved T < p.hliq :=
        p.enthalpyImproved_Tliq ▸ p.strictMono_enthalpyImproved h2
      rw [p.tempOfEnthalpy_of_mem hlo hhi, p.enthalpyImproved_mushy_eq_simplified h1 h2.le]
      have hρne := (p.mushyDensity_pos h1 h2.le).ne'
      have hden_eq : p.ρL * p.effectiveHeatCap - p.ρT *
            (p.hsol + p.ρL * p.effectiveHeatCap * (T - p.Tsol) / p.mushyDensity T - p.hsol) =
          p.ρL * p.effectiveHeatCap * p.ρS / p.mushyDensity T := by
        field_simp [hρne]; rw [mushyDensity_def]; ring
      have hρL_ne := p.hρL.ne'; have hA_ne := p.effectiveHeatCap_ne_zero; have hρS_ne := p.hρS.ne'
      rw [hden_eq]; field_simp [hρne, hρL_ne, hA_ne, hρS_ne]; ring
    · push Not at h2
      rw [p.tempOfEnthalpy_of_ge
          (p.enthalpyImproved_Tliq ▸ p.strictMono_enthalpyImproved.monotone h2),
        p.enthalpyImproved_of_ge h2]
      have hCL := p.hCL.ne'; field_simp [hCL]; ring

/-- Right inverse identity $h_2(T(h)) = h$ for all $h \in \mathbb{R}$. -/
@[simp] theorem enthalpyImproved_tempOfEnthalpy (h : ℝ) :
    p.enthalpyImproved (p.tempOfEnthalpy h) = h := by
  by_cases h1 : h < p.hsol
  · have hTlt : p.tempOfEnthalpy h < p.Tsol := by
      rw [p.tempOfEnthalpy_of_lt h1]; rw [hsol_def] at h1
      linarith [(div_lt_iff₀ p.hCS).mpr (by linarith : h < (p.Tsol - p.Tr) * p.CS)]
    rw [p.enthalpyImproved_of_lt hTlt, p.tempOfEnthalpy_of_lt h1]
    have hCS := p.hCS.ne'; field_simp [hCS]; ring
  · push Not at h1; by_cases h2 : h < p.hliq
    · set D : ℝ := p.ρL * p.effectiveHeatCap - p.ρT * (h - p.hsol) with hD_def
      have hD_pos : 0 < D := p.tempOfEnthalpy_denom_pos h1 h2.le
      have hTlo : p.Tsol ≤ p.tempOfEnthalpy h := by
        rw [p.tempOfEnthalpy_of_mem h1 h2]
        linarith [div_nonneg (mul_nonneg p.hρS.le (sub_nonneg.mpr h1)) hD_pos.le]
      have hThi : p.tempOfEnthalpy h ≤ p.Tliq := by
        rw [p.tempOfEnthalpy_of_mem h1 h2]
        have hle : p.ρS * (h - p.hsol) / D ≤ p.ΔT := by
          rw [div_le_iff₀ hD_pos]
          have h1' : D * p.ΔT = p.ρL * (p.hliq - p.hsol) - (p.ρL - p.ρS) * (h - p.hsol) := by
            rw [hD_def, ρT_def, p.hliq_sub_hsol]; have hΔ := p.ΔT_ne_zero; field_simp [hΔ]
          linarith [mul_nonneg p.hρL.le (sub_nonneg.mpr h2.le)]
        rw [ΔT_def] at hle; linarith
      rw [p.enthalpyImproved_mushy_eq_simplified hTlo hThi,
        p.tempOfEnthalpy_of_mem h1 h2, ← hD_def]
      have hD_ne := hD_pos.ne'; have hρS_ne := p.hρS.ne'
      have hρL_ne := p.hρL.ne'; have hA_ne := p.effectiveHeatCap_ne_zero
      have hρ_eq : p.mushyDensity (p.Tsol + p.ρS * (h - p.hsol) / D) =
          p.ρS * p.ρL * p.effectiveHeatCap / D := by
        rw [mushyDensity_def]; field_simp [hD_ne]; rw [hD_def]; ring
      rw [hρ_eq]; field_simp [hD_ne, hρS_ne, hρL_ne, hA_ne]; ring
    · push Not at h2
      have hTge : p.Tliq ≤ p.tempOfEnthalpy h := by
        rw [p.tempOfEnthalpy_of_ge h2]; linarith [div_nonneg (sub_nonneg.mpr h2) p.hCL.le]
      rw [p.enthalpyImproved_of_ge hTge, p.tempOfEnthalpy_of_ge h2]
      have hCL := p.hCL.ne'; field_simp [hCL]; ring

/-- Continuity of the inverse temperature–enthalpy map $T(h)$ on $\mathbb{R}$. -/
theorem continuous_tempOfEnthalpy : Continuous p.tempOfEnthalpy := by
  rw [funext p.tempOfEnthalpy_def]
  refine continuous_piecewise_three p.hsol_lt_hliq
    ((continuous_id.div_const p.CS).add continuous_const).continuousOn
    (continuous_const.continuousOn.add
      (ContinuousOn.div (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
        (continuous_const.sub
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
        fun h hh ↦ (p.tempOfEnthalpy_denom_pos hh.1 hh.2).ne'))
    (continuous_const.add ((continuous_id.sub continuous_const).div_const p.CL)).continuousOn
    (by rw [hsol_def]; have hCS := p.hCS.ne'; field_simp [hCS]; ring) ?_
  have hden_eq : p.ρL * p.effectiveHeatCap - p.ρT * (p.hliq - p.hsol) =
      p.ρS * p.effectiveHeatCap := by
    rw [ρT_def, p.hliq_sub_hsol]; have hΔ := p.ΔT_ne_zero; field_simp [hΔ]; ring
  have hρS_ne := p.hρS.ne'; have hA_ne := p.effectiveHeatCap_ne_zero
  rw [hden_eq, p.hliq_sub_hsol, ΔT_def]; field_simp [hρS_ne, hA_ne]; ring

/-- Strict monotonicity of the inverse temperature–enthalpy map $T(h)$ on $\mathbb{R}$. -/
theorem strictMono_tempOfEnthalpy : StrictMono p.tempOfEnthalpy := by
  intro h₁ h₂ hh; by_contra hle; push Not at hle
  have hmono := p.strictMono_enthalpyImproved.monotone hle
  rw [p.enthalpyImproved_tempOfEnthalpy, p.enthalpyImproved_tempOfEnthalpy] at hmono; linarith

/-- Global order isomorphism $T \mapsto h_2(T)$ with inverse $h \mapsto T(h)$. -/
noncomputable def enthalpyOrderIso : ℝ ≃o ℝ where
  toFun := p.enthalpyImproved
  invFun := p.tempOfEnthalpy
  left_inv := p.tempOfEnthalpy_enthalpyImproved
  right_inv := p.enthalpyImproved_tempOfEnthalpy
  map_rel_iff' := p.strictMono_enthalpyImproved.le_iff_le
/-- Forward evaluation of `ThermophysicalParams.enthalpyOrderIso`. -/
@[simp] lemma enthalpyOrderIso_apply (T : ℝ) : p.enthalpyOrderIso T = p.enthalpyImproved T :=
  by rfl
/-- Inverse evaluation of `ThermophysicalParams.enthalpyOrderIso`. -/
@[simp] lemma enthalpyOrderIso_symm_apply (h : ℝ) :
    p.enthalpyOrderIso.symm h = p.tempOfEnthalpy h := by rfl

/-- Global homeomorphism $T \mapsto h_2(T)$ with inverse $h \mapsto T(h)$. -/
noncomputable def enthalpyHomeomorph : ℝ ≃ₜ ℝ where
  toFun := p.enthalpyImproved
  invFun := p.tempOfEnthalpy
  left_inv := p.tempOfEnthalpy_enthalpyImproved
  right_inv := p.enthalpyImproved_tempOfEnthalpy
  continuous_toFun := p.continuous_enthalpyImproved
  continuous_invFun := p.continuous_tempOfEnthalpy
/-- Forward evaluation of `ThermophysicalParams.enthalpyHomeomorph`. -/
@[simp] lemma enthalpyHomeomorph_apply (T : ℝ) : p.enthalpyHomeomorph T = p.enthalpyImproved T :=
  by rfl
/-- Inverse evaluation of `ThermophysicalParams.enthalpyHomeomorph`. -/
@[simp] lemma enthalpyHomeomorph_symm_apply (h : ℝ) :
    p.enthalpyHomeomorph.symm h = p.tempOfEnthalpy h := by rfl

end ThermophysicalParams

/-! ### Carman–Kozeny Porous-Media Drag Coefficient -/

/-- Regularized Carman–Kozeny drag $B_d(\varphi^{\mathrm{S}}) = C_d (\varphi^{\mathrm{S}})^2 /
((1 - \varphi^{\mathrm{S}})^3 + \varepsilon)$. -/
noncomputable def carmanKozenyDrag (Cd ε φS : ℝ) : ℝ := Cd * φS ^ 2 / ((1 - φS) ^ 3 + ε)
/-- Unfolding identity for `carmanKozenyDrag`. -/
lemma carmanKozenyDrag_def (Cd ε φS : ℝ) :
    carmanKozenyDrag Cd ε φS = Cd * φS ^ 2 / ((1 - φS) ^ 3 + ε) := by rfl
/-- Vanishing drag in pure liquid ($\varphi^{\mathrm{S}} = 0$). -/
@[simp] lemma carmanKozenyDrag_zero (Cd ε : ℝ) : carmanKozenyDrag Cd ε 0 = 0 := by
  simp [carmanKozenyDrag_def]
/-- Regularized drag value in pure solid ($\varphi^{\mathrm{S}} = 1$). -/
@[simp] lemma carmanKozenyDrag_one (Cd ε : ℝ) : carmanKozenyDrag Cd ε 1 = Cd / ε := by
  simp [carmanKozenyDrag_def]
/-- Nonnegativity of `carmanKozenyDrag` for $C_d \ge 0$, $\varepsilon > 0$, and
$\varphi^{\mathrm{S}} \le 1$. -/
lemma carmanKozenyDrag_nonneg {Cd ε φS : ℝ} (hCd : 0 ≤ Cd) (hε : 0 < ε) (hφ1 : φS ≤ 1) :
    0 ≤ carmanKozenyDrag Cd ε φS := by
  rw [carmanKozenyDrag_def]; exact div_nonneg (mul_nonneg hCd (sq_nonneg φS))
    (by linarith [pow_nonneg (sub_nonneg.mpr hφ1) 3])

/-- Strict monotonicity of the Carman–Kozeny drag coefficient on $[0, 1]$. -/
theorem strictMonoOn_carmanKozenyDrag {Cd ε : ℝ} (hCd : 0 < Cd) (hε : 0 < ε) :
    StrictMonoOn (carmanKozenyDrag Cd ε) (Icc 0 1) := by
  intro x hx y hy hxy; rw [carmanKozenyDrag_def, carmanKozenyDrag_def]
  have hdx : 0 < (1 - x) ^ 3 + ε := by linarith [pow_nonneg (sub_nonneg.mpr hx.2) 3]
  have hdy : 0 < (1 - y) ^ 3 + ε := by linarith [pow_nonneg (sub_nonneg.mpr hy.2) 3]
  rw [div_lt_div_iff₀ hdx hdy]
  have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
  have hcube : (1 - y) ^ 3 < (1 - x) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hy.2) (by decide)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq hCd) hdy)
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCd.le (sq_nonneg y)))

end Papers.arxiv_2608_00960
