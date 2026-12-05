module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lukas Ecker and Thomas Voglhuber-Brunnmaier, "Adaptive
Average Current-Mode Control of a Buck Converter Supplying Plasma Arc Loads",
arXiv:2610.07930v1 (v1), https://arxiv.org/abs/2610.07930v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2610_07930/README.md. -/

public import Papers.arxiv_2610_07930.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Arc Characteristic, Averaged Buck Converter Model, and Closed-Loop Error Equivalence

Formalizes the physical properties of the Andrea static electric-arc discharge model, the averaged
buck-converter stage and output-node balance, the equivalence between the physical adaptive current
controller and the closed-loop error ODE on `EuclideanSpace ℝ (Fin 3)`, and inductor-energy decay
under converter voltage saturation (`arXiv:2610.07930v1`, Sections 2, 3.1, and 4).

## Main declarations

* `Dynamics.BuckArc.AndreaArcParams.alpha_pos`,
  `Dynamics.BuckArc.AndreaArcParams.alpha_strictMono`,
  `Dynamics.BuckArc.AndreaArcParams.beta_pos`, `Dynamics.BuckArc.AndreaArcParams.beta_mono`:
  positivity and monotonicity of the arc-length coefficients `\alpha(\ell_{\mathrm{arc}})` and
  `\beta(\ell_{\mathrm{arc}})`.
* `Dynamics.BuckArc.AndreaArcParams.staticArcVoltage_pos`,
  `Dynamics.BuckArc.AndreaArcParams.staticArcVoltage_strictAntiOn`,
  `Dynamics.BuckArc.AndreaArcParams.staticArcResistance_pos`,
  `Dynamics.BuckArc.AndreaArcParams.staticArcResistance_mul_self`: positivity, negative-slope
  strict anti-monotonicity on `(0, \infty)`, and Ohm's-law relation for the pure-arc branch.
* `Dynamics.BuckArc.AndreaArcParams.dischargeVoltage_denom_pos`,
  `Dynamics.BuckArc.AndreaArcParams.dischargeVoltage_pos`,
  `Dynamics.BuckArc.AndreaArcParams.dischargeVoltage_eq_parallel`,
  `Dynamics.BuckArc.AndreaArcParams.hasDerivAt_dischargeVoltage_zero`,
  `Dynamics.BuckArc.AndreaArcParams.tendsto_dischargeVoltage_div_nhdsNE_zero`,
  `Dynamics.BuckArc.AndreaArcParams.tendsto_dischargeVoltage_atTop`,
  `Dynamics.BuckArc.AndreaArcParams.tendsto_dischargeVoltage_div_staticArcVoltage_atTop`:
  well-definedness, parallel-resistance representation, zero-current resistive asymptotics, and
  high-current saturation to the pure-arc branch.
* `Dynamics.BuckArc.BuckConverterParams.averagedInputVoltage_mem_Icc`,
  `Dynamics.BuckArc.BuckConverterParams.averagedInputVoltage_mem_Icc_of_le_one`,
  `Dynamics.BuckArc.IsOutputNodeBalancedOn.staticArcVoltage_eq`: duty-cycle input-voltage bounds
  and output-node static-arc voltage recovery.
* `Dynamics.BuckArc.hasDerivWithinAt_openLoop_trackingError`,
  `Dynamics.BuckArc.isPhysicalAdaptiveSolOn_iff_isClosedLoopErrorSolOn`,
  `Dynamics.BuckArc.isPhysicalAdaptiveSolOn_of_isClosedLoopErrorSolOn`: open-loop current-error
  derivative and exact equivalence between the physical adaptive control/estimation trajectories and
  the closed-loop error ODE.
* `Dynamics.BuckArc.inductorEnergy_decay_of_voltage_limit`: monotonic decay of inductor current and
  stored magnetic energy when the converter output voltage hits its limit below the arc voltage.

## Source correspondence

* Staged source `cas-dc-sample.tex` (`arXiv:2610.07930v1`):
  - Section 2.1 (`\label{subsec:arc_circuit}`, `\eqref{eq:nonarcing_branch}`,
    `\eqref{eq:andrea_static}`, `\eqref{eq:alpha_length}`--`\eqref{eq:andrea_Rarc}`):
    `AndreaArcParams.alpha_pos`, `AndreaArcParams.alpha_strictMono`, `AndreaArcParams.beta_pos`,
    `AndreaArcParams.beta_mono`, `AndreaArcParams.staticArcVoltage_pos`,
    `AndreaArcParams.staticArcVoltage_strictAntiOn`, `AndreaArcParams.staticArcResistance_pos`,
    `AndreaArcParams.staticArcResistance_mul_self`, `AndreaArcParams.dischargeVoltage_denom_pos`,
    `AndreaArcParams.dischargeVoltage_pos`, `AndreaArcParams.dischargeVoltage_eq_parallel`,
    `AndreaArcParams.hasDerivAt_dischargeVoltage_zero`,
    `AndreaArcParams.tendsto_dischargeVoltage_div_nhdsNE_zero`,
    `AndreaArcParams.tendsto_dischargeVoltage_atTop`,
    `AndreaArcParams.tendsto_dischargeVoltage_div_staticArcVoltage_atTop`.
  - Sections 2.3--2.4 (`\label{subsec:averaged_model}`,
    `\eqref{eq:UD_avg}`, `\eqref{eq:IL_arc}`, `\eqref{eq:Iarc_Rarc}`, `\eqref{eq:Iref_bounds}`):
    `BuckConverterParams.averagedInputVoltage_mem_Icc`,
    `BuckConverterParams.averagedInputVoltage_mem_Icc_of_le_one`,
    `IsOutputNodeBalancedOn.staticArcVoltage_eq`.
  - Section 3.1 (`\label{subsec:adaptive_control_law}`, `\eqref{eq:current_error}`--
    `\eqref{eq:error_dynamics}`):
    `hasDerivWithinAt_openLoop_trackingError`,
    `isPhysicalAdaptiveSolOn_iff_isClosedLoopErrorSolOn`,
    `isPhysicalAdaptiveSolOn_of_isClosedLoopErrorSolOn`.
  - Section 4 (spontaneous arc extinction under voltage saturation):
    `inductorEnergy_decay_of_voltage_limit`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Dynamics.BuckArc

/-! ### Static Electric Arc Characteristic -/

private lemma arctan_mul_self_nonneg {b i : ℝ} (hb : 0 ≤ b) :
    0 ≤ Real.arctan (b * i) * i := by
  rcases le_total i 0 with hi | hi
  · exact mul_nonneg_of_nonpos_of_nonpos
      (Real.arctan_le_zero.2 (mul_nonpos_of_nonneg_of_nonpos hb hi)) hi
  · exact mul_nonneg (Real.arctan_nonneg.2 (mul_nonneg hb hi)) hi

private lemma arctan_mul_self_pos {b i : ℝ} (hb : 0 < b) (hi : i ≠ 0) :
    0 < Real.arctan (b * i) * i := by
  rcases lt_or_gt_of_ne hi with hi_neg | hi_pos
  · exact mul_pos_of_neg_of_neg (Real.arctan_lt_zero.2 (mul_neg_of_pos_of_neg hb hi_neg)) hi_neg
  · exact mul_pos (Real.arctan_pos.2 (mul_pos hb hi_pos)) hi_pos

/-- For positive slope `\gamma > 0`, positive intercept `\delta > 0`, and nonnegative arc length
`\ell_{\mathrm{arc}} \ge 0`, the arc-voltage coefficient `\alpha(\ell_{\mathrm{arc}})` is
strictly positive. -/
theorem AndreaArcParams.alpha_pos (a : AndreaArcParams) {lArc : ℝ}
    (hgamma : 0 < a.gamma) (hdelta : 0 < a.delta) (hl : 0 ≤ lArc) :
    0 < a.alpha lArc := by
  rw [AndreaArcParams.alpha_def]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hgamma.le hl) hdelta

/-- For positive slope `\gamma > 0`, the arc-voltage coefficient `\alpha` is strictly
increasing in the arc length `\ell_{\mathrm{arc}}`. -/
theorem AndreaArcParams.alpha_strictMono (a : AndreaArcParams) (hgamma : 0 < a.gamma) :
    StrictMono a.alpha := by
  intro l₁ l₂ hl
  simp only [AndreaArcParams.alpha_def]
  linarith [mul_lt_mul_of_pos_left hl hgamma]

/-- For positive intercept `\beta_0 > 0`, nonnegative slope `\eta \ge 0`, and nonnegative arc
length `\ell_{\mathrm{arc}} \ge 0`, the curvature coefficient `\beta(\ell_{\mathrm{arc}})` is
strictly positive. -/
theorem AndreaArcParams.beta_pos (a : AndreaArcParams) {lArc : ℝ}
    (hbeta0 : 0 < a.beta0) (heta : 0 ≤ a.eta) (hl : 0 ≤ lArc) :
    0 < a.beta lArc := by
  rw [AndreaArcParams.beta_def]
  exact add_pos_of_pos_of_nonneg hbeta0 (mul_nonneg heta hl)

/-- For nonnegative slope `\eta \ge 0`, the curvature coefficient `\beta` is monotone nondecreasing
in the arc length `\ell_{\mathrm{arc}}`. -/
theorem AndreaArcParams.beta_mono (a : AndreaArcParams) (heta : 0 ≤ a.eta) :
    Monotone a.beta := by
  intro l₁ l₂ hl
  simp only [AndreaArcParams.beta_def]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hl heta) a.beta0

/-- For positive coefficients `\alpha(\ell_{\mathrm{arc}}) > 0`, `\beta(\ell_{\mathrm{arc}}) > 0`,
and positive arc current `I_{\mathrm{arc}} > 0`, the pure-arc static voltage is strictly
positive. -/
theorem AndreaArcParams.staticArcVoltage_pos (a : AndreaArcParams) {iArc lArc : ℝ}
    (halpha : 0 < a.alpha lArc) (hbeta : 0 < a.beta lArc) (hi : 0 < iArc) :
    0 < a.staticArcVoltage iArc lArc := by
  rw [AndreaArcParams.staticArcVoltage_def]
  exact div_pos halpha (Real.arctan_pos.2 (mul_pos hbeta hi))

/-- For fixed arc length `\ell_{\mathrm{arc}}` with `\alpha(\ell_{\mathrm{arc}}) > 0` and
`\beta(\ell_{\mathrm{arc}}) > 0`, the pure-arc static voltage is strictly decreasing on positive
arc currents `(0, \infty)`. -/
theorem AndreaArcParams.staticArcVoltage_strictAntiOn (a : AndreaArcParams) {lArc : ℝ}
    (halpha : 0 < a.alpha lArc) (hbeta : 0 < a.beta lArc) :
    StrictAntiOn (fun iArc ↦ a.staticArcVoltage iArc lArc) (Ioi 0) := by
  intro i₁ hi₁ i₂ hi₂ hlt
  simp only [AndreaArcParams.staticArcVoltage_def]
  have h1 : 0 < Real.arctan (a.beta lArc * i₁) :=
    Real.arctan_pos.2 (mul_pos hbeta hi₁)
  have h12 : Real.arctan (a.beta lArc * i₁) < Real.arctan (a.beta lArc * i₂) :=
    Real.arctan_strictMono (mul_lt_mul_of_pos_left hlt hbeta)
  exact div_lt_div_of_pos_left halpha h1 h12

/-- For `\alpha(\ell_{\mathrm{arc}}) > 0`, `\beta(\ell_{\mathrm{arc}}) > 0`, and nonzero arc
current `I_{\mathrm{arc}} \neq 0`, the effective static arc resistance is strictly positive. -/
theorem AndreaArcParams.staticArcResistance_pos (a : AndreaArcParams) {iArc lArc : ℝ}
    (halpha : 0 < a.alpha lArc) (hbeta : 0 < a.beta lArc) (hi : iArc ≠ 0) :
    0 < a.staticArcResistance iArc lArc := by
  rw [AndreaArcParams.staticArcResistance_def]
  exact div_pos halpha (arctan_mul_self_pos hbeta hi)

/-- For nonzero arc current `I_{\mathrm{arc}} \neq 0`, multiplying the effective static arc
resistance by `I_{\mathrm{arc}}` recovers the pure-arc static voltage. -/
theorem AndreaArcParams.staticArcResistance_mul_self (a : AndreaArcParams) {iArc lArc : ℝ}
    (hi : iArc ≠ 0) :
    a.staticArcResistance iArc lArc * iArc = a.staticArcVoltage iArc lArc := by
  rw [AndreaArcParams.staticArcResistance_def, AndreaArcParams.staticArcVoltage_def]
  by_cases htan : Real.arctan (a.beta lArc * iArc) = 0
  · simp [htan]
  · field_simp

/-- For `\alpha(\ell_{\mathrm{arc}}) > 0`, `\beta(\ell_{\mathrm{arc}}) \ge 0`, and
`R_c \ge 0`, the denominator of `AndreaArcParams.dischargeVoltage` is strictly positive for every
current `I_{\mathrm{arc}} \in \mathbb{R}`. -/
theorem AndreaArcParams.dischargeVoltage_denom_pos (a : AndreaArcParams) (iArc : ℝ) {lArc : ℝ}
    (halpha : 0 < a.alpha lArc) (hbeta : 0 ≤ a.beta lArc) (hrc : 0 ≤ a.rc) :
    0 < Real.arctan (a.beta lArc * iArc) * iArc * a.rc + a.alpha lArc :=
  add_pos_of_nonneg_of_pos (mul_nonneg (arctan_mul_self_nonneg hbeta) hrc) halpha

/-- For `\alpha(\ell_{\mathrm{arc}}) > 0`, `\beta(\ell_{\mathrm{arc}}) \ge 0`, `R_c > 0`, and
`I_{\mathrm{arc}} > 0`, the combined static discharge voltage is strictly positive. -/
theorem AndreaArcParams.dischargeVoltage_pos (a : AndreaArcParams) {iArc lArc : ℝ}
    (halpha : 0 < a.alpha lArc) (hbeta : 0 ≤ a.beta lArc) (hrc : 0 < a.rc) (hi : 0 < iArc) :
    0 < a.dischargeVoltage iArc lArc := by
  rw [AndreaArcParams.dischargeVoltage_def]
  exact div_pos (mul_pos (mul_pos halpha hrc) hi)
    (a.dischargeVoltage_denom_pos iArc halpha hbeta hrc.le)

/-- For `\alpha(\ell_{\mathrm{arc}}) > 0`, `\beta(\ell_{\mathrm{arc}}) > 0`, `R_c > 0`, and
`I_{\mathrm{arc}} \neq 0`, the combined static discharge voltage equals the parallel combination of
the non-arcing branch resistance `R_c` and the static arc resistance
`R_{\mathrm{arc}}(I_{\mathrm{arc}}, \ell_{\mathrm{arc}})`. -/
theorem AndreaArcParams.dischargeVoltage_eq_parallel (a : AndreaArcParams) {iArc lArc : ℝ}
    (halpha : 0 < a.alpha lArc) (hbeta : 0 < a.beta lArc) (hrc : 0 < a.rc)
    (hi : iArc ≠ 0) :
    a.dischargeVoltage iArc lArc =
      (iArc * a.rc * a.staticArcResistance iArc lArc) /
        (a.rc + a.staticArcResistance iArc lArc) := by
  have hdenom1 : Real.arctan (a.beta lArc * iArc) * iArc * a.rc + a.alpha lArc ≠ 0 :=
    (a.dischargeVoltage_denom_pos iArc halpha hbeta.le hrc.le).ne'
  have hrarc : 0 < a.staticArcResistance iArc lArc :=
    a.staticArcResistance_pos halpha hbeta hi
  have hdenom2 : a.rc + a.staticArcResistance iArc lArc ≠ 0 := (add_pos hrc hrarc).ne'
  have htan_mul : Real.arctan (a.beta lArc * iArc) * iArc ≠ 0 :=
    (arctan_mul_self_pos hbeta hi).ne'
  rw [AndreaArcParams.dischargeVoltage_def, div_eq_div_iff hdenom1 hdenom2,
    AndreaArcParams.staticArcResistance_def]
  field_simp

/-- When `\alpha(\ell_{\mathrm{arc}}) > 0`, the combined static discharge voltage is
differentiable at `I_{\mathrm{arc}} = 0` with derivative equal to the non-arcing resistance `R_c`.
-/
theorem AndreaArcParams.hasDerivAt_dischargeVoltage_zero (a : AndreaArcParams) {lArc : ℝ}
    (halpha : 0 < a.alpha lArc) :
    HasDerivAt (fun iArc ↦ a.dischargeVoltage iArc lArc) a.rc 0 := by
  have hfun : (fun iArc ↦ a.dischargeVoltage iArc lArc) =
      fun iArc ↦ (a.alpha lArc * a.rc * iArc) /
        (Real.arctan (a.beta lArc * iArc) * iArc * a.rc + a.alpha lArc) := by
    ext iArc
    exact a.dischargeVoltage_def iArc lArc
  rw [hfun]
  have hf : HasDerivAt (fun iArc : ℝ ↦ a.alpha lArc * a.rc * iArc) (a.alpha lArc * a.rc) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (a.alpha lArc * a.rc)
  have harctan : HasDerivAt (fun iArc : ℝ ↦ Real.arctan (a.beta lArc * iArc))
      (1 / (1 + (a.beta lArc * 0) ^ 2) * a.beta lArc) 0 :=
    (Real.hasDerivAt_arctan (a.beta lArc * 0)).comp 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (a.beta lArc))
  have hmul : HasDerivAt (fun iArc : ℝ ↦ Real.arctan (a.beta lArc * iArc) * iArc) 0 0 := by
    simpa using harctan.fun_mul (hasDerivAt_id (0 : ℝ))
  have hg : HasDerivAt
      (fun iArc : ℝ ↦ Real.arctan (a.beta lArc * iArc) * iArc * a.rc + a.alpha lArc) 0 0 := by
    simpa using (hmul.mul_const a.rc).add_const (a.alpha lArc)
  have hdiv := hf.fun_div hg (by simpa using halpha.ne')
  convert hdiv using 1
  simp only [mul_zero, zero_mul, Real.arctan_zero, sub_zero, zero_add]
  field_simp [halpha.ne']

/-- When `\alpha(\ell_{\mathrm{arc}}) > 0`, the secant resistance
`U_{\mathrm{arc}}(I_{\mathrm{arc}}, \ell_{\mathrm{arc}}) / I_{\mathrm{arc}}` of the combined
discharge model approaches `R_c` as `I_{\mathrm{arc}} \to 0` (`I_{\mathrm{arc}} \neq 0`). -/
theorem AndreaArcParams.tendsto_dischargeVoltage_div_nhdsNE_zero (a : AndreaArcParams)
    {lArc : ℝ} (halpha : 0 < a.alpha lArc) :
    Tendsto (fun iArc ↦ a.dischargeVoltage iArc lArc / iArc) (𝓝[≠] 0) (𝓝 a.rc) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (a.hasDerivAt_dischargeVoltage_zero halpha)
  refine hslope.congr fun iArc ↦ ?_
  simp [slope_def_field]

/-- When `\alpha(\ell_{\mathrm{arc}}) > 0`, `\beta(\ell_{\mathrm{arc}}) > 0`, and `R_c > 0`, the
ratio of the combined discharge voltage to the pure-arc static voltage converges to `1` as
`I_{\mathrm{arc}} \to +\infty`. -/
theorem AndreaArcParams.tendsto_dischargeVoltage_div_staticArcVoltage_atTop
    (a : AndreaArcParams) {lArc : ℝ}
    (halpha : 0 < a.alpha lArc) (hbeta : 0 < a.beta lArc) (hrc : 0 < a.rc) :
    Tendsto (fun iArc ↦ a.dischargeVoltage iArc lArc / a.staticArcVoltage iArc lArc)
      atTop (𝓝 1) := by
  have harctan : Tendsto (fun iArc ↦ Real.arctan (a.beta lArc * iArc)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.const_mul_atTop hbeta)
  have hprod : Tendsto (fun iArc ↦ Real.arctan (a.beta lArc * iArc) * iArc * a.rc) atTop atTop :=
    (harctan.pos_mul_atTop (half_pos Real.pi_pos) tendsto_id).atTop_mul_const hrc
  have hinv : Tendsto
      (fun iArc ↦ (1 + a.alpha lArc / (Real.arctan (a.beta lArc * iArc) * iArc * a.rc))⁻¹)
      atTop (𝓝 (1 + 0)⁻¹) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hprod)).inv₀ (by norm_num)
  have hlim : Tendsto
      (fun iArc ↦ (1 + a.alpha lArc / (Real.arctan (a.beta lArc * iArc) * iArc * a.rc))⁻¹)
      atTop (𝓝 1) := by
    simpa using hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with iArc hi
  rw [AndreaArcParams.dischargeVoltage_def, AndreaArcParams.staticArcVoltage_def]
  have htan_pos : 0 < Real.arctan (a.beta lArc * iArc) :=
    Real.arctan_pos.2 (mul_pos hbeta hi)
  have hdenom_pos : 0 < Real.arctan (a.beta lArc * iArc) * iArc * a.rc + a.alpha lArc :=
    a.dischargeVoltage_denom_pos iArc halpha hbeta.le hrc.le
  field_simp [htan_pos.ne', hi.ne', hrc.ne', halpha.ne', hdenom_pos.ne']

/-- When `\alpha(\ell_{\mathrm{arc}}) > 0`, `\beta(\ell_{\mathrm{arc}}) > 0`, and `R_c > 0`, the
combined static discharge voltage converges to the high-current asymptote
`\alpha(\ell_{\mathrm{arc}}) / (\pi / 2)` as `I_{\mathrm{arc}} \to +\infty`. -/
theorem AndreaArcParams.tendsto_dischargeVoltage_atTop (a : AndreaArcParams) {lArc : ℝ}
    (halpha : 0 < a.alpha lArc) (hbeta : 0 < a.beta lArc) (hrc : 0 < a.rc) :
    Tendsto (fun iArc ↦ a.dischargeVoltage iArc lArc)
      atTop (𝓝 (a.alpha lArc / (Real.pi / 2))) := by
  have harctan : Tendsto (fun iArc ↦ Real.arctan (a.beta lArc * iArc)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.const_mul_atTop hbeta)
  have hstat : Tendsto (fun iArc ↦ a.staticArcVoltage iArc lArc)
      atTop (𝓝 (a.alpha lArc / (Real.pi / 2))) := by
    simp only [AndreaArcParams.staticArcVoltage_def]
    exact tendsto_const_nhds.div harctan (half_pos Real.pi_pos).ne'
  have hmul : Tendsto
      (fun iArc ↦
        (a.dischargeVoltage iArc lArc / a.staticArcVoltage iArc lArc) *
          a.staticArcVoltage iArc lArc)
      atTop (𝓝 (1 * (a.alpha lArc / (Real.pi / 2)))) :=
    (a.tendsto_dischargeVoltage_div_staticArcVoltage_atTop halpha hbeta hrc).mul hstat
  have hmul' : Tendsto
      (fun iArc ↦
        (a.dischargeVoltage iArc lArc / a.staticArcVoltage iArc lArc) *
          a.staticArcVoltage iArc lArc)
      atTop (𝓝 (a.alpha lArc / (Real.pi / 2))) := by
    simpa using hmul
  refine hmul'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with iArc hi
  have hstat_ne : a.staticArcVoltage iArc lArc ≠ 0 :=
    (a.staticArcVoltage_pos halpha hbeta hi).ne'
  field_simp [hstat_ne]

/-! ### Averaged Buck Converter Model and Error-Dynamics Equivalence -/

/-- For nonnegative DC-link voltage `U_S \ge 0` and duty cycle `d \in [0, d_{\max}]`, the averaged
converter input voltage `U_D(d) = U_S d` lies in `[0, U_S d_{\max}]`. -/
theorem BuckConverterParams.averagedInputVoltage_mem_Icc (p : BuckConverterParams)
    {d dMax : ℝ} (huS : 0 ≤ p.uS) (hd : d ∈ Icc 0 dMax) :
    p.averagedInputVoltage d ∈ Icc 0 (p.uS * dMax) := by
  rw [BuckConverterParams.averagedInputVoltage_def]
  exact ⟨mul_nonneg huS hd.1, mul_le_mul_of_nonneg_left hd.2 huS⟩

/-- When additionally `d_{\max} \le 1`, the averaged converter input voltage `U_D(d)` lies in
`[0, U_S]`. -/
theorem BuckConverterParams.averagedInputVoltage_mem_Icc_of_le_one (p : BuckConverterParams)
    {d dMax : ℝ} (huS : 0 ≤ p.uS) (hd : d ∈ Icc 0 dMax) (hdMax : dMax ≤ 1) :
    p.averagedInputVoltage d ∈ Icc 0 p.uS := by
  have hmem := p.averagedInputVoltage_mem_Icc huS hd
  exact ⟨hmem.1, hmem.2.trans (by simpa using mul_le_mul_of_nonneg_left hdMax huS)⟩

/-- From the averaged inductor relation `U_D = L \dot{I}_L + R_L I_L + U_{\mathrm{arc}}` with
`L \neq 0`, differentiating `e_I = I_{L,\mathrm{ref}} - I_L` yields the open-loop error
derivative `\dot{I}_{L,\mathrm{ref}} - (U_D - R_L I_L - U_{\mathrm{arc}}) / L`. -/
theorem hasDerivWithinAt_openLoop_trackingError {p : BuckConverterParams}
    {iref irefDot iL : ℝ → ℝ} {s : Set ℝ} {t iLDot uD uArc : ℝ}
    (hiref : HasDerivWithinAt iref (irefDot t) s t)
    (hiL : HasDerivWithinAt iL iLDot s t)
    (hl : p.l ≠ 0)
    (huD : uD = p.l * iLDot + p.rL * iL t + uArc) :
    HasDerivWithinAt (fun r ↦ iref r - iL r) (irefDot t - (uD - p.rL * iL t - uArc) / p.l) s t := by
  have hiLDot : iLDot = (uD - p.rL * iL t - uArc) / p.l := by
    rw [eq_comm]
    refine div_eq_of_eq_mul hl ?_
    linarith
  simpa [hiLDot] using hiref.fun_sub hiL

private lemma hasDerivWithinAt_euclideanSpace_iff {e : ℝ → EuclideanSpace ℝ (Fin 3)}
    {e' : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt e e' s t ↔ ∀ j : Fin 3, HasDerivWithinAt (fun r ↦ e r j) (e' j) s t := by
  constructor
  · intro he j
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t he
  · intro hj
    have hpi : HasDerivWithinAt (fun r ↦ ⇑(EuclideanSpace.equiv (Fin 3) ℝ) (e r))
        ((EuclideanSpace.equiv (Fin 3) ℝ) e') s t :=
      hasDerivWithinAt_pi.2 hj
    have hcomp : HasDerivWithinAt
        (fun r ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm ((EuclideanSpace.equiv (Fin 3) ℝ) (e r)))
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm ((EuclideanSpace.equiv (Fin 3) ℝ) e')) s t :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t hpi
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hcomp

private lemma closedLoop_coord0_eq (p : BuckConverterParams) (k : AdaptiveCurrentGains)
    (iref irefDot uArc iL rLHat lHat : ℝ → ℝ) (t : ℝ) (hl : p.l ≠ 0) :
    let uD := adaptiveControlVoltage k (iref t) (irefDot t) (iL t) (lHat t) (rLHat t) (uArc t)
    irefDot t - (uD - p.rL * iL t - uArc t) / p.l =
      errorVectorField p k iref irefDot t (physicalErrorTrajectory p iref iL rLHat lHat t) 0 := by
  intro uD
  dsimp only [uD]
  rw [adaptiveControlVoltage_def, errorVectorField_apply_zero,
    physicalErrorTrajectory_apply_zero, physicalErrorTrajectory_apply_one,
    physicalErrorTrajectory_apply_two]
  field_simp
  ring

/-- On any time set `s \subseteq \mathbb{R}`, assuming `L \neq 0` and differentiability of
`I_{L,\mathrm{ref}}` within `s` with derivative `\dot{I}_{L,\mathrm{ref}}`, the physical
inductor and adaptation equations under the adaptive control law are equivalent to the
closed-loop error ODE on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isPhysicalAdaptiveSolOn_iff_isClosedLoopErrorSolOn
    {p : BuckConverterParams} {k : AdaptiveCurrentGains}
    {iref irefDot uArc iL rLHat lHat : ℝ → ℝ} {s : Set ℝ}
    (hl : p.l ≠ 0)
    (hiref : ∀ t ∈ s, HasDerivWithinAt iref (irefDot t) s t) :
    IsPhysicalAdaptiveSolOn p k iref irefDot uArc iL rLHat lHat s ↔
      IsClosedLoopErrorSolOn p k iref irefDot
        (physicalErrorTrajectory p iref iL rLHat lHat) s := by
  rw [isPhysicalAdaptiveSolOn_iff, isClosedLoopErrorSolOn_iff]
  constructor
  · intro hphys t ht
    obtain ⟨hiL, hrL, hlHat⟩ := hphys t ht
    rw [hasDerivWithinAt_euclideanSpace_iff]
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, physicalErrorTrajectory_apply_zero]
      rw [← closedLoop_coord0_eq p k iref irefDot uArc iL rLHat lHat t hl]
      exact (hiref t ht).sub hiL
    · simp only [Fin.mk_one, Fin.isValue, physicalErrorTrajectory_apply_one,
        errorVectorField_apply_one, physicalErrorTrajectory_apply_zero]
      have hr : HasDerivWithinAt (fun r ↦ p.rL - rLHat r)
          (0 - k.gammaR * iL t * (iref t - iL t)) s t :=
        (hasDerivWithinAt_const t s p.rL).sub hrL
      convert hr using 1
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, physicalErrorTrajectory_apply_two,
        errorVectorField_apply_two, physicalErrorTrajectory_apply_zero]
      have hl' : HasDerivWithinAt (fun r ↦ p.l - lHat r)
          (0 - k.gammaL * irefDot t * (iref t - iL t)) s t :=
        (hasDerivWithinAt_const t s p.l).sub hlHat
      convert hl' using 1
      ring
  · intro herr t ht
    have hcoords := hasDerivWithinAt_euclideanSpace_iff.mp (herr t ht)
    have h0 := hcoords 0
    have h1 := hcoords 1
    have h2 := hcoords 2
    simp only [physicalErrorTrajectory_apply_zero, physicalErrorTrajectory_apply_one,
      physicalErrorTrajectory_apply_two] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · have hiL_fun : iL = fun r ↦ iref r - (iref r - iL r) := by
        ext r
        ring
      have hiL_deriv : HasDerivWithinAt (fun r ↦ iref r - (iref r - iL r))
          (irefDot t - errorVectorField p k iref irefDot t
            (physicalErrorTrajectory p iref iL rLHat lHat t) 0) s t :=
        (hiref t ht).sub h0
      rw [← hiL_fun] at hiL_deriv
      convert hiL_deriv using 1
      rw [← closedLoop_coord0_eq p k iref irefDot uArc iL rLHat lHat t hl]
      ring
    · have hr_fun : rLHat = fun r ↦ p.rL - (p.rL - rLHat r) := by
        ext r
        ring
      have hr_deriv : HasDerivWithinAt (fun r ↦ p.rL - (p.rL - rLHat r))
          (0 - errorVectorField p k iref irefDot t
            (physicalErrorTrajectory p iref iL rLHat lHat t) 1) s t :=
        (hasDerivWithinAt_const t s p.rL).sub h1
      rw [← hr_fun] at hr_deriv
      convert hr_deriv using 1
      rw [errorVectorField_apply_one, physicalErrorTrajectory_apply_zero]
      ring
    · have hl_fun : lHat = fun r ↦ p.l - (p.l - lHat r) := by
        ext r
        ring
      have hl_deriv : HasDerivWithinAt (fun r ↦ p.l - (p.l - lHat r))
          (0 - errorVectorField p k iref irefDot t
            (physicalErrorTrajectory p iref iL rLHat lHat t) 2) s t :=
        (hasDerivWithinAt_const t s p.l).sub h2
      rw [← hl_fun] at hl_deriv
      convert hl_deriv using 1
      rw [errorVectorField_apply_two, physicalErrorTrajectory_apply_zero]
      ring

/-- Any solution `e : \mathbb{R} \to \mathbb{R}^3` of the closed-loop error ODE reconstructs
physical trajectories `I_L`, `\hat{R}_L`, and `\hat{L}` solving the adaptive current-control and
parameter-adaptation system for any arc-voltage signal `U_{\mathrm{arc}}`, with matching error
trajectory `e`. -/
theorem isPhysicalAdaptiveSolOn_of_isClosedLoopErrorSolOn
    {p : BuckConverterParams} {k : AdaptiveCurrentGains}
    {iref irefDot : ℝ → ℝ} (uArc : ℝ → ℝ) {e : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ}
    (hl : p.l ≠ 0)
    (hiref : ∀ t ∈ s, HasDerivWithinAt iref (irefDot t) s t)
    (he : IsClosedLoopErrorSolOn p k iref irefDot e s) :
    let iL := fun t ↦ iref t - e t 0
    let rLHat := fun t ↦ p.rL - e t 1
    let lHat := fun t ↦ p.l - e t 2
    IsPhysicalAdaptiveSolOn p k iref irefDot uArc iL rLHat lHat s ∧
      physicalErrorTrajectory p iref iL rLHat lHat = e := by
  intro iL rLHat lHat
  have htraj : physicalErrorTrajectory p iref iL rLHat lHat = e := by
    ext t j
    fin_cases j
    · simp [iL]
    · simp [rLHat]
    · simp [lHat]
  refine ⟨?_, htraj⟩
  rw [← htraj] at he
  exact (isPhysicalAdaptiveSolOn_iff_isClosedLoopErrorSolOn hl hiref).2 he

/-- At any time `t \in s` with balanced output node, positive arc coefficients
`\alpha(\ell_{\mathrm{arc}}(t)) > 0`, `\beta(\ell_{\mathrm{arc}}(t)) > 0`, and nonzero arc
current `I_{\mathrm{arc}}(t) \neq 0`, the arc voltage equals the pure-arc static voltage. -/
theorem IsOutputNodeBalancedOn.staticArcVoltage_eq
    {p : BuckConverterParams} {a : AndreaArcParams}
    {lArc iL uArc uArcDot iArc : ℝ → ℝ} {s : Set ℝ}
    (hbal : IsOutputNodeBalancedOn p a lArc iL uArc uArcDot iArc s)
    {t : ℝ} (ht : t ∈ s)
    (halpha : 0 < a.alpha (lArc t)) (hbeta : 0 < a.beta (lArc t)) (hi : iArc t ≠ 0) :
    uArc t = a.staticArcVoltage (iArc t) (lArc t) := by
  rw [isOutputNodeBalancedOn_iff] at hbal
  obtain ⟨_, _, hohm⟩ := hbal t ht
  have hrarc_ne : a.staticArcResistance (iArc t) (lArc t) ≠ 0 :=
    (a.staticArcResistance_pos halpha hbeta hi).ne'
  have hu : uArc t = a.staticArcResistance (iArc t) (lArc t) * iArc t := by
    calc
      uArc t = (uArc t / a.staticArcResistance (iArc t) (lArc t)) *
          a.staticArcResistance (iArc t) (lArc t) := (div_mul_cancel₀ _ hrarc_ne).symm
      _ = iArc t * a.staticArcResistance (iArc t) (lArc t) := by rw [← hohm]
      _ = a.staticArcResistance (iArc t) (lArc t) * iArc t := mul_comm _ _
  rw [hu, a.staticArcResistance_mul_self hi]

/-! ### Spontaneous Arc Extinction Under Voltage Saturation -/

/-- When the converter output voltage satisfies `U_D \le U_{\mathrm{lim}} \le U_{\mathrm{arc}}`
while `L > 0`, `R_L \ge 0`, and `I_L \ge 0`, the inductor current derivative is nonpositive and
the stored magnetic energy `\frac{1}{2} L I_L^2` decays at rate at most
`(U_{\mathrm{lim}} - U_{\mathrm{arc}}) I_L \le 0`. -/
theorem inductorEnergy_decay_of_voltage_limit
    {p : BuckConverterParams} {iL : ℝ → ℝ} {s : Set ℝ} {t uD uLim uArc : ℝ}
    (hl : 0 < p.l) (hrL : 0 ≤ p.rL)
    (hiL : HasDerivWithinAt iL ((uD - p.rL * iL t - uArc) / p.l) s t)
    (hiL_nonneg : 0 ≤ iL t) (huD : uD ≤ uLim) (huLim : uLim ≤ uArc) :
    (uD - p.rL * iL t - uArc) / p.l ≤ 0 ∧
      HasDerivWithinAt (fun r ↦ p.inductorEnergy (iL r))
        (iL t * (uD - p.rL * iL t - uArc)) s t ∧
      iL t * (uD - p.rL * iL t - uArc) ≤ (uLim - uArc) * iL t ∧
      (uLim - uArc) * iL t ≤ 0 := by
  have hr_nonneg : 0 ≤ p.rL * iL t := mul_nonneg hrL hiL_nonneg
  have hvolt_le : uD - p.rL * iL t - uArc ≤ uLim - uArc := by linarith
  have hvolt_nonpos : uD - p.rL * iL t - uArc ≤ 0 := by linarith
  have hcur_decay : (uD - p.rL * iL t - uArc) / p.l ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hvolt_nonpos hl.le
  have henergy_fun : (fun r ↦ p.inductorEnergy (iL r)) = fun r ↦ (1 / 2 : ℝ) * p.l * iL r ^ 2 := by
    ext r
    exact p.inductorEnergy_def (iL r)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * p.l * x ^ 2)
      ((1 / 2 : ℝ) * p.l * (2 * iL t ^ (2 - 1))) (iL t) :=
    (hasDerivAt_pow 2 (iL t)).const_mul ((1 / 2 : ℝ) * p.l)
  have henergy_deriv : HasDerivWithinAt (fun r ↦ p.inductorEnergy (iL r))
      (iL t * (uD - p.rL * iL t - uArc)) s t := by
    rw [henergy_fun]
    have hcomp : HasDerivWithinAt (fun r ↦ (1 / 2 : ℝ) * p.l * iL r ^ 2)
        ((1 / 2 : ℝ) * p.l * (2 * iL t ^ (2 - 1)) * ((uD - p.rL * iL t - uArc) / p.l)) s t :=
      hpow.comp_hasDerivWithinAt t hiL
    convert hcomp using 1
    norm_num
    field_simp [hl.ne']
  have henergy_bound : iL t * (uD - p.rL * iL t - uArc) ≤ (uLim - uArc) * iL t := by
    rw [mul_comm (uLim - uArc) (iL t)]
    exact mul_le_mul_of_nonneg_left hvolt_le hiL_nonneg
  have hlim_nonpos : (uLim - uArc) * iL t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 huLim) hiL_nonneg
  exact ⟨hcur_decay, henergy_deriv, henergy_bound, hlim_nonpos⟩

end Dynamics.BuckArc
