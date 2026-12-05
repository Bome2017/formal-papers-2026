module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, "Guidance Breaks the Fitted
   Operator: A Terminal-Fitted Repair for Classifier-Free Guidance", arXiv:2607.07665 (v1),
   https://arxiv.org/abs/2607.07665v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2607_07665.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Field

/-!
# The Guided Clock Barrier, Two-Tier Guidance Tax, and One-Jump Oversaturation

Complete formalization of the frozen-step clock barrier on the pure discriminative terminal
layer, the resulting two-tier step-budget tax, the reflecting nonexpansive step-size window,
the model-free one-jump oversaturation limit, and the terminal cutoff for limited-interval
guidance in Shiheng Zhang, *Guidance Breaks the Fitted Operator: A Terminal-Fitted Repair for
Classifier-Free Guidance* (`arXiv:2607.07665v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_07665.thresholds_strict_chain`, `pureCfgFactor_pos_iff`,
  `pureCfgFactor_neg_iff`, `abs_pureCfgFactor_mul_exp_le_one_iff`,
  `cfgBlowupExponent`, `cfg_terminal_blowup_eq`, `tendsto_cfg_terminal_blowup_atTop`,
  `residualAmplification_pure_layer_eq`, `abs_pureCfgFactor_le_one_of_le_one`,
  `abs_pureCfgFactor_le_one_iff`: three-tier log-step barrier ($h_\flat < h_\sharp < h_\infty$),
  sign reflection, per-step and trajectory residual amplification, power-law blow-up as
  $\sigma_{\min} \to 0^+$, and absolute stability.
* `Papers.arxiv_2607_07665.isEquivalent_hFlat_atTop`, `isEquivalent_hSharp_atTop`,
  `isEquivalent_hInfty_atTop`: $c / w$ asymptotic decay ($c = 1, 2, 2$) as $w \to \infty$.
* `Papers.arxiv_2607_07665.guidance_tax_nonreflecting_iff`,
  `guidance_tax_nonexpansive_iff`, `isEquivalent_guidance_tax_nonreflecting`,
  `isEquivalent_guidance_tax_nonexpansive`, `guidance_tax_working_scale_bound`: two-tier
  step-count lower bounds, large-weight asymptotics, and the working-scale benchmark ($N > 74$).
* `Papers.arxiv_2607_07665.reflecting_nonexpansive_window`, `cfgFrozenStep_zero_target`,
  `tendsto_cfgFrozenStep_one_jump`, `tendsto_pureCfgFactor_atTop`,
  `interval_terminal_cutoff_iff`: reflecting window $(h_\flat, h_\sharp]$, model-free one-jump
  limit to the extrapolated denoiser $D_w$, and terminal cutoff for guidance intervals.

## Source correspondence

* `guided_sections_2_3.tex:267-321` (`thm:gbarrier`, `eq:thresholds`, `eq:blowup`):
  `hFlat_pos`, `hSharp_pos`, `hInfty_pos`, `hFlat_lt_hSharp`, `hSharp_lt_hInfty`,
  `thresholds_strict_chain`, `pureCfgFactor_pos_iff`, `pureCfgFactor_eq_zero_iff`,
  `pureCfgFactor_neg_iff`, `pureCfgFactor_nonneg_iff`, `pureCfgFactor_pos_iff_weight`,
  `pureCfgFactor_neg_iff_weight`, `pureCfgFactor_reflects_coord`, `cfgFrozenStep_pure_layer`,
  `pure_layer_residual_ratio`, `abs_pureCfgFactor_mul_exp_le_one_iff`,
  `one_lt_abs_pureCfgFactor_mul_exp_iff`, `one_lt_abs_pureCfgFactor_mul_exp_iff_weight`,
  `abs_pureCfgFactor_mul_exp_of_gt_hSharp`, `residualFactor_le_on_terminal_subwindow`,
  `cfgBlowupExponent`, `cfgBlowupExponent_pos`, `cfg_terminal_blowup_eq`,
  `tendsto_cfg_terminal_blowup_atTop`, `residualAmplification_pure_layer_eq`,
  `abs_pureCfgFactor_le_one_of_le_one`, `abs_pureCfgFactor_le_one_iff`,
  `tendsto_mul_hFlat_atTop`, `isEquivalent_hFlat_atTop`, `tendsto_mul_hSharp_atTop`,
  `isEquivalent_hSharp_atTop`, `tendsto_mul_hInfty_atTop`, `isEquivalent_hInfty_atTop`.
* `guided_sections_2_3.tex:328-342` (`cor:tax`, `eq:tax`):
  `guidance_tax_nonreflecting_iff`, `guidance_tax_strict_nonreflecting_iff`,
  `guidance_tax_nonreflecting_gt_linear`, `isEquivalent_guidance_tax_nonreflecting`,
  `guidance_tax_nonexpansive_iff`, `guidance_tax_nonexpansive_gt_linear`,
  `isEquivalent_guidance_tax_nonexpansive`, `guidance_tax_working_scale_bound`,
  `guidance_tax_working_scale_steps`.
* `guided_sections_2_3.tex:344-352` (`rem:window`): `reflecting_nonexpansive_window`.
* `guided_sections_2_3.tex:354-370` (`rem:onejump`, `eq:onejump`):
  `cfgFrozenStep_zero_sub`, `cfgFrozenStep_zero_target`,
  `cfgFrozenStep_zero_target_sub_guidance`, `tendsto_cfgFrozenStep_one_jump`,
  `tendsto_pureCfgFactor_atTop`.
* `guided_sections_2_3.tex:564-577` (`rem:interval`):
  `interval_terminal_cutoff_iff`, `pureCfgFactor_log_ratio_neg_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07665

private theorem one_add_one_div {w : ℝ} (hw : w ≠ 0) : 1 + 1 / w = (1 + w) / w := by
  field_simp [hw]
  ring

private theorem one_add_two_div {w : ℝ} (hw : w ≠ 0) : 1 + 2 / w = (2 + w) / w := by
  field_simp [hw]
  ring

private theorem pureCfgFactor_mul_exp (w h : ℝ) :
    pureCfgFactor w h * Real.exp h = (1 + w) - w * Real.exp h := by
  rw [pureCfgFactor_eq_sub, sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    mul_one]

private theorem mul_exp_pos_iff (a h : ℝ) : 0 < a ↔ 0 < a * Real.exp h :=
  (mul_pos_iff_of_pos_right (Real.exp_pos h)).symm

private theorem mul_exp_neg_iff (a h : ℝ) : a < 0 ↔ a * Real.exp h < 0 := by
  have hexp : 0 < Real.exp h := Real.exp_pos h
  refine ⟨fun ha ↦ mul_neg_of_neg_of_pos ha hexp, fun hm ↦ ?_⟩
  have hinv := mul_neg_of_neg_of_pos hm (inv_pos.mpr hexp)
  rwa [mul_inv_cancel_right₀ hexp.ne'] at hinv

/-! ### Barrier threshold positivity and strict ordering -/

/-- The sign-reflection log-step threshold $h_\flat(w) = \log(1 + 1/w)$ is strictly positive for
every positive guidance weight $w > 0$. -/
theorem hFlat_pos {w : ℝ} (hw : 0 < w) : 0 < hFlat w := by
  rw [hFlat_eq]
  exact Real.log_pos (by linarith [one_div_pos.mpr hw])

/-- The residual-amplification log-step threshold $h_\sharp(w) = \log(1 + 2/w)$ is strictly
positive for every positive guidance weight $w > 0$. -/
theorem hSharp_pos {w : ℝ} (hw : 0 < w) : 0 < hSharp w := by
  rw [hSharp_eq]
  have h2w : 0 < 2 / w := div_pos zero_lt_two hw
  exact Real.log_pos (by linarith)

/-- The absolute-stability log-step threshold $h_\infty(w) = \log((1 + w)/(w - 1))$ is strictly
positive for every guidance weight $w > 1$. -/
theorem hInfty_pos {w : ℝ} (hw : 1 < w) : 0 < hInfty w := by
  rw [hInfty_eq]
  have hw1 : 0 < w - 1 := sub_pos.mpr hw
  exact Real.log_pos ((one_lt_div hw1).mpr (by linarith))

/-- For every $w > 0$, the sign-reflection threshold strictly precedes the
residual-amplification threshold: $h_\flat(w) < h_\sharp(w)$. -/
theorem hFlat_lt_hSharp {w : ℝ} (hw : 0 < w) : hFlat w < hSharp w := by
  rw [hFlat_eq, hSharp_eq]
  exact Real.log_lt_log (by positivity) (by linarith [div_lt_div_of_pos_right one_lt_two hw])

/-- For every $w > 1$, the residual-amplification threshold strictly precedes the
absolute-stability threshold: $h_\sharp(w) < h_\infty(w)$. -/
theorem hSharp_lt_hInfty {w : ℝ} (hw : 1 < w) : hSharp w < hInfty w := by
  rw [hSharp_eq, hInfty_eq]
  have hw0 : 0 < w := by linarith
  have hw1 : 0 < w - 1 := sub_pos.mpr hw
  have hdiff : (1 + w) / (w - 1) - (1 + 2 / w) = 2 / (w * (w - 1)) := by
    field_simp [hw0.ne', hw1.ne']
    ring
  have hpos : 0 < 2 / (w * (w - 1)) := by positivity
  exact Real.log_lt_log (by positivity) (by linarith)

/-- Complete strict ordering $h_\flat(w) < h_\sharp(w) < h_\infty(w)$ of the three pure-layer
log-step barrier thresholds for $w > 1$. -/
theorem thresholds_strict_chain {w : ℝ} (hw : 1 < w) :
    hFlat w < hSharp w ∧ hSharp w < hInfty w :=
  ⟨hFlat_lt_hSharp (by linarith), hSharp_lt_hInfty hw⟩

/-! ### Sign preservation and coordinate reflection across the class manifold -/

/-- On the pure discriminative layer with $w > 0$, the frozen-step contraction factor $G_w(h)$
is strictly positive if and only if $h < h_\flat(w)$. -/
theorem pureCfgFactor_pos_iff {w : ℝ} (hw : 0 < w) (h : ℝ) :
    0 < pureCfgFactor w h ↔ h < hFlat w := by
  rw [mul_exp_pos_iff _ h, pureCfgFactor_mul_exp, sub_pos, hFlat_eq,
    Real.lt_log_iff_exp_lt (by positivity), one_add_one_div hw.ne', lt_div_iff₀ hw, mul_comm]

/-- On the pure discriminative layer with $w > 0$, $G_w(h) = 0$ if and only if
$h = h_\flat(w)$. -/
theorem pureCfgFactor_eq_zero_iff {w : ℝ} (hw : 0 < w) (h : ℝ) :
    pureCfgFactor w h = 0 ↔ h = hFlat w := by
  have hexp : Real.exp h ≠ 0 := (Real.exp_pos h).ne'
  rw [← mul_eq_zero_iff_right hexp, pureCfgFactor_mul_exp, sub_eq_zero, eq_comm, hFlat_eq]
  constructor
  · intro heq
    have hexp_eq : Real.exp h = 1 + 1 / w := by
      rw [one_add_one_div hw.ne', eq_div_iff hw.ne', mul_comm, heq]
    rw [← hexp_eq, Real.log_exp]
  · intro hh
    rw [hh, Real.exp_log (by positivity), one_add_one_div hw.ne', mul_div_cancel₀ _ hw.ne']

/-- On the pure discriminative layer with $w > 0$, the frozen-step contraction factor $G_w(h)$
is strictly negative if and only if $h_\flat(w) < h$. -/
theorem pureCfgFactor_neg_iff {w : ℝ} (hw : 0 < w) (h : ℝ) :
    pureCfgFactor w h < 0 ↔ hFlat w < h := by
  rw [mul_exp_neg_iff _ h, pureCfgFactor_mul_exp, sub_neg, hFlat_eq,
    Real.log_lt_iff_lt_exp (by positivity), one_add_one_div hw.ne', div_lt_iff₀ hw, mul_comm]

/-- On the pure discriminative layer with $w > 0$, the frozen-step contraction factor $G_w(h)$
is nonnegative if and only if $h \le h_\flat(w)$. -/
theorem pureCfgFactor_nonneg_iff {w : ℝ} (hw : 0 < w) (h : ℝ) :
    0 ≤ pureCfgFactor w h ↔ h ≤ hFlat w := by
  rw [← not_lt, pureCfgFactor_neg_iff hw, not_lt]

/-- At fixed positive log-step $h > 0$, sign preservation $G_w(h) > 0$ holds if and only if
$w < 1 / (\mathrm{e}^h - 1)$. -/
theorem pureCfgFactor_pos_iff_weight {w h : ℝ} (hh : 0 < h) :
    0 < pureCfgFactor w h ↔ w < 1 / (Real.exp h - 1) := by
  have hexp1 : 0 < Real.exp h - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hh)
  rw [mul_exp_pos_iff _ h, pureCfgFactor_mul_exp, lt_div_iff₀ hexp1]
  constructor <;> intro H <;> linarith

/-- At fixed positive log-step $h > 0$, sign reflection $G_w(h) < 0$ occurs if and only if
$1 / (\mathrm{e}^h - 1) < w$. -/
theorem pureCfgFactor_neg_iff_weight {w h : ℝ} (hh : 0 < h) :
    pureCfgFactor w h < 0 ↔ 1 / (Real.exp h - 1) < w := by
  have hexp1 : 0 < Real.exp h - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hh)
  rw [mul_exp_neg_iff _ h, pureCfgFactor_mul_exp, div_lt_iff₀ hexp1]
  constructor <;> intro H <;> linarith

/-- Above the sign-reflection threshold $h > h_\flat(w)$, a single pure-layer frozen step sends
every nonzero coordinate $\xi \ne 0$ strictly to the opposite side of the class manifold
$\xi = 0$. -/
theorem pureCfgFactor_reflects_coord {w h ξ : ℝ} (hw : 0 < w) (hh : hFlat w < h) (hξ : ξ ≠ 0) :
    (pureCfgFactor w h * ξ) * ξ < 0 := by
  have hneg : pureCfgFactor w h < 0 := (pureCfgFactor_neg_iff hw h).mpr hh
  have heq : (pureCfgFactor w h * ξ) * ξ = pureCfgFactor w h * ξ ^ 2 := by ring
  rw [heq]
  exact mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hξ)

/-! ### Per-step residual amplification, terminal subwindow bound, and blow-up -/

/-- On the pure discriminative layer ($D_{\mathrm c} = 0$, $D_{\mathrm u} = \xi_n$) with step
$\sigma_{n+1} = \mathrm{e}^{-h}\sigma_n$ and $\sigma_n \ne 0$, the frozen DDIM+CFG update
multiplies the coordinate $\xi_n$ by $G_w(h)$. -/
theorem cfgFrozenStep_pure_layer {σn : ℝ} (hσn : σn ≠ 0) (w h ξn : ℝ) :
    cfgFrozenStep w σn (Real.exp (-h) * σn) ξn 0 ξn = pureCfgFactor w h * ξn := by
  rw [cfgFrozenStep_eq_denoiser hσn, mul_div_cancel_right₀ _ hσn, pureCfgFactor_eq_sub]
  simp only [zero_add, sub_zero, smul_eq_mul]
  ring

/-- Along a pure discriminative step $\sigma_{n+1} = \mathrm{e}^{-h}\sigma_n$ and
$\xi_{n+1} = G_w(h)\xi_n$ with $w > 0$, $\sigma_n > 0$, and $\xi_n \ne 0$, the per-step guided
residual ratio equals $|G_w(h)|\mathrm{e}^h$. -/
theorem pure_layer_residual_ratio {w σn ξn : ℝ} (hw : 0 < w) (hσn : 0 < σn) (h : ℝ)
    (hξn : ξn ≠ 0) :
    |(1 + w) * ((pureCfgFactor w h * ξn) / (Real.exp (-h) * σn))| /
        |(1 + w) * (ξn / σn)| =
      |pureCfgFactor w h| * Real.exp h := by
  have hw1 : 1 + w ≠ 0 := by linarith
  have hexp : 0 < Real.exp h := Real.exp_pos h
  have hbase : (1 + w) * (ξn / σn) ≠ 0 := mul_ne_zero hw1 (div_ne_zero hξn hσn.ne')
  have hfactor :
      (1 + w) * ((pureCfgFactor w h * ξn) / (Real.exp (-h) * σn)) =
        (pureCfgFactor w h * Real.exp h) * ((1 + w) * (ξn / σn)) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (pureCfgFactor w h * ξn), Real.exp_neg, inv_inv]
    ring
  rw [hfactor, abs_mul, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hbase), abs_mul,
    abs_of_pos hexp]

/-- For $w > 0$ and nonnegative log-step $h \ge 0$, the per-step residual amplification
$|G_w(h)|\mathrm{e}^h$ is at most $1$ if and only if $h \le h_\sharp(w)$. -/
theorem abs_pureCfgFactor_mul_exp_le_one_iff {w h : ℝ} (hw : 0 < w) (hh : 0 ≤ h) :
    |pureCfgFactor w h| * Real.exp h ≤ 1 ↔ h ≤ hSharp w := by
  have hexp : 0 < Real.exp h := Real.exp_pos h
  have hprod : |pureCfgFactor w h| * Real.exp h = |(1 + w) - w * Real.exp h| := by
    calc
      |pureCfgFactor w h| * Real.exp h = |pureCfgFactor w h| * |Real.exp h| := by
        rw [abs_of_pos hexp]
      _ = |pureCfgFactor w h * Real.exp h| := (abs_mul _ _).symm
      _ = |(1 + w) - w * Real.exp h| := by rw [pureCfgFactor_mul_exp]
  rw [hprod, abs_le, hSharp_eq, Real.le_log_iff_exp_le (by positivity), one_add_two_div hw.ne',
    le_div_iff₀ hw, mul_comm (Real.exp h) w]
  have hupper : (1 + w) - w * Real.exp h ≤ 1 := by nlinarith [Real.one_le_exp hh]
  exact ⟨fun H ↦ by linarith [H.1], fun H ↦ ⟨by linarith, hupper⟩⟩

/-- For $w > 0$ and $h \ge 0$, raw per-step residual amplification $|G_w(h)|\mathrm{e}^h > 1$
occurs if and only if $h_\sharp(w) < h$. -/
theorem one_lt_abs_pureCfgFactor_mul_exp_iff {w h : ℝ} (hw : 0 < w) (hh : 0 ≤ h) :
    1 < |pureCfgFactor w h| * Real.exp h ↔ hSharp w < h := by
  rw [← not_le, abs_pureCfgFactor_mul_exp_le_one_iff hw hh, not_le]

/-- At fixed positive log-step $h > 0$ and guidance weight $w > 0$, raw per-step residual
amplification $|G_w(h)|\mathrm{e}^h > 1$ begins if and only if $2 / (\mathrm{e}^h - 1) < w$. -/
theorem one_lt_abs_pureCfgFactor_mul_exp_iff_weight {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    1 < |pureCfgFactor w h| * Real.exp h ↔ 2 / (Real.exp h - 1) < w := by
  have hexp1 : 0 < Real.exp h - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hh)
  rw [one_lt_abs_pureCfgFactor_mul_exp_iff hw hh.le, hSharp_eq,
    Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hexp1, one_add_two_div hw.ne',
    div_lt_iff₀ hw]
  constructor <;> intro H <;> linarith

/-- Above the amplification threshold $h > h_\sharp(w)$ ($w > 0$), the per-step residual
amplification factor equals $w\mathrm{e}^h - (1 + w)$ and strictly exceeds $1$. -/
theorem abs_pureCfgFactor_mul_exp_of_gt_hSharp {w h : ℝ} (hw : 0 < w) (hh : hSharp w < h) :
    |pureCfgFactor w h| * Real.exp h = w * Real.exp h - (1 + w) ∧
      1 < w * Real.exp h - (1 + w) := by
  have hh0 : 0 ≤ h := (lt_trans (hSharp_pos hw) hh).le
  have hneg : pureCfgFactor w h < 0 :=
    (pureCfgFactor_neg_iff hw h).mpr (lt_trans (hFlat_lt_hSharp hw) hh)
  have heq : |pureCfgFactor w h| * Real.exp h = w * Real.exp h - (1 + w) := by
    rw [abs_of_neg hneg, neg_mul, pureCfgFactor_mul_exp]
    ring
  exact ⟨heq, heq ▸ (one_lt_abs_pureCfgFactor_mul_exp_iff hw hh0).mpr hh⟩

/-- On any terminal noise subwindow $\sigma \in [0, \varepsilon\sqrt{b}]$ with marginal variance
$b > 0$, the marginal residual factor $B(\sigma) = \sigma^2 / (b + \sigma^2)$ is bounded above
by $\varepsilon^2 / (1 + \varepsilon^2)$. -/
theorem residualFactor_le_on_terminal_subwindow {b σ : ℝ} (hb : 0 < b) (ε : ℝ)
    (hσ : σ ∈ Set.Icc 0 (ε * Real.sqrt b)) :
    residualFactor b σ ≤ ε ^ 2 / (1 + ε ^ 2) := by
  rw [residualFactor_eq]
  have hsq : σ ^ 2 ≤ (ε * Real.sqrt b) ^ 2 := pow_le_pow_left₀ hσ.1 hσ.2 2
  rw [mul_pow, Real.sq_sqrt hb.le] at hsq
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Terminal power-law residual blow-up exponent
$\rho(w, h) = \log(w\mathrm{e}^h - (1 + w)) / h$ of the frozen DDIM+CFG step. -/
noncomputable def cfgBlowupExponent (w h : ℝ) : ℝ :=
  Real.log (w * Real.exp h - (1 + w)) / h

/-- Unfolding identity for `cfgBlowupExponent`. -/
theorem cfgBlowupExponent_eq (w h : ℝ) :
    cfgBlowupExponent w h = Real.log (w * Real.exp h - (1 + w)) / h := by
  rfl

/-- For $w > 0$ and $h > h_\sharp(w)$, the terminal blow-up exponent $\rho(w, h)$ is strictly
positive. -/
theorem cfgBlowupExponent_pos {w h : ℝ} (hw : 0 < w) (hh : hSharp w < h) :
    0 < cfgBlowupExponent w h := by
  rw [cfgBlowupExponent_eq]
  exact div_pos (Real.log_pos (abs_pureCfgFactor_mul_exp_of_gt_hSharp hw hh).2)
    (lt_trans (hSharp_pos hw) hh)

/-- Over a terminal subwindow of $\lambda$-length
$\Lambda_\varepsilon = \log(\varepsilon\sqrt{b} / \sigma_{\min})$ with $w > 0$,
$h > h_\sharp(w)$, $b > 0$, $\varepsilon > 0$, and $\sigma_{\min} > 0$, compounding the
per-step amplification factor over $\Lambda_\varepsilon / h$ steps yields the power law
$(\varepsilon\sqrt{b} / \sigma_{\min})^{\rho(w, h)}$. -/
theorem cfg_terminal_blowup_eq {w h b ε σmin : ℝ} (hw : 0 < w) (hh : hSharp w < h) (hb : 0 < b)
    (hε : 0 < ε) (hσmin : 0 < σmin) :
    (w * Real.exp h - (1 + w)) ^ (Real.log (ε * Real.sqrt b / σmin) / h) =
      (ε * Real.sqrt b / σmin) ^ cfgBlowupExponent w h := by
  have ha : 0 < w * Real.exp h - (1 + w) := by
    linarith [(abs_pureCfgFactor_mul_exp_of_gt_hSharp hw hh).2]
  have hx : 0 < ε * Real.sqrt b / σmin :=
    div_pos (mul_pos hε (Real.sqrt_pos.mpr hb)) hσmin
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hx, cfgBlowupExponent_eq]
  congr 1
  ring

/-- For fixed $w > 0$, $h > h_\sharp(w)$, $b > 0$, and $\varepsilon > 0$, the terminal
amplification factor $(\varepsilon\sqrt{b} / \sigma_{\min})^{\rho(w, h)}$ diverges to $+\infty$
as $\sigma_{\min} \to 0^+$. -/
theorem tendsto_cfg_terminal_blowup_atTop {w h b ε : ℝ} (hw : 0 < w) (hh : hSharp w < h)
    (hb : 0 < b) (hε : 0 < ε) :
    Filter.Tendsto (fun σmin ↦ (ε * Real.sqrt b / σmin) ^ cfgBlowupExponent w h)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hc : 0 < ε * Real.sqrt b := mul_pos hε (Real.sqrt_pos.mpr hb)
  have hinv : Filter.Tendsto (fun σmin : ℝ ↦ ε * Real.sqrt b / σmin)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  exact (tendsto_rpow_atTop (cfgBlowupExponent_pos hw hh)).comp hinv

/-- Along a $K$-step pure discriminative trajectory on a uniform $\lambda$-mesh
$\sigma_n = \sigma_0 \mathrm{e}^{-n h}$ ($\sigma_0 > 0$, $w > 0$, $h > h_\sharp(w)$,
$\xi_0 \ne 0$) with $x_n = G_w(h)^n \xi_0$, $D_{\mathrm c} = 0$, and $D_{\mathrm u} = x_n$,
the trajectory residual-amplification certificate equals $(w\mathrm{e}^h - (1 + w))^K$. -/
theorem residualAmplification_pure_layer_eq {K : ℕ} {w h σ0 ξ0 : ℝ} (hw : 0 < w)
    (hh : hSharp w < h) (hσ0 : 0 < σ0) (hξ0 : ξ0 ≠ 0) :
    residualAmplification w
        (fun n : Fin (K + 1) ↦ σ0 * Real.exp (-(n : ℝ) * h))
        (fun n : Fin (K + 1) ↦ (pureCfgFactor w h) ^ (n : ℕ) * ξ0)
        (fun _ : Fin (K + 1) ↦ (0 : ℝ))
        (fun n : Fin (K + 1) ↦ (pureCfgFactor w h) ^ (n : ℕ) * ξ0) =
      (w * Real.exp h - (1 + w)) ^ K := by
  set σ : Fin (K + 1) → ℝ := fun n ↦ σ0 * Real.exp (-(n : ℝ) * h)
  set x : Fin (K + 1) → ℝ := fun n ↦ (pureCfgFactor w h) ^ (n : ℕ) * ξ0
  set q : ℝ := w * Real.exp h - (1 + w)
  obtain ⟨hq_eq, hq_gt⟩ := abs_pureCfgFactor_mul_exp_of_gt_hSharp hw hh
  have hw1 : 0 < 1 + w := by linarith
  have hbase_pos : 0 < (1 + w) * (σ0⁻¹ * |ξ0|) :=
    mul_pos hw1 (mul_pos (inv_pos.mpr hσ0) (abs_pos.mpr hξ0))
  have hvel_norm : ∀ n : Fin (K + 1),
      ‖guidedVelocity w (σ n) (x n) 0 (x n)‖ =
        q ^ (n : ℕ) * ((1 + w) * (σ0⁻¹ * |ξ0|)) := by
    intro n
    rw [guidedVelocity_eq, normalizedResidual_self, smul_zero, sub_zero, normalizedResidual_eq,
      sub_zero, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
    have hexpn : (σ n)⁻¹ = σ0⁻¹ * Real.exp h ^ (n : ℕ) := by
      simp only [σ, mul_inv_rev, ← Real.exp_neg, neg_mul, neg_neg, Real.exp_nat_mul]
      ring
    rw [hexpn]
    simp only [x]
    have hrewrite :
        (1 + w) * (σ0⁻¹ * Real.exp h ^ (n : ℕ) * (pureCfgFactor w h ^ (n : ℕ) * ξ0)) =
          (pureCfgFactor w h ^ (n : ℕ) * Real.exp h ^ (n : ℕ)) *
            ((1 + w) * (σ0⁻¹ * ξ0)) := by ring
    rw [hrewrite, abs_mul, abs_mul, abs_pow, abs_of_pos (pow_pos (Real.exp_pos h) _),
      ← mul_pow, hq_eq, abs_mul, abs_of_pos hw1, abs_mul, abs_of_pos (inv_pos.mpr hσ0)]
  have hratio : ∀ n : Fin (K + 1),
      ‖guidedVelocity w (σ n) (x n) 0 (x n)‖ /
          ‖guidedVelocity w (σ 0) (x 0) 0 (x 0)‖ = q ^ (n : ℕ) := by
    intro n
    rw [hvel_norm n, hvel_norm 0, Fin.val_zero, pow_zero, one_mul,
      mul_div_cancel_right₀ _ hbase_pos.ne']
  apply le_antisymm
  · rw [residualAmplification_le_iff]
    exact fun n ↦ (hratio n).le.trans (pow_le_pow_right₀ hq_gt.le (Nat.le_of_lt_succ n.isLt))
  · have hlast := le_residualAmplification w σ x (fun _ ↦ (0 : ℝ)) x (Fin.last K)
    rwa [hratio (Fin.last K), Fin.val_last] at hlast

/-! ### Absolute stability and large-weight threshold asymptotics -/

/-- When $0 < w \le 1$, the pure-layer frozen-step factor satisfies $|G_w(h)| \le 1$ for every
nonnegative log-step $h \ge 0$. -/
theorem abs_pureCfgFactor_le_one_of_le_one {w h : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hh : 0 ≤ h) :
    |pureCfgFactor w h| ≤ 1 := by
  rw [pureCfgFactor_eq_sub, abs_le]
  have hexp_pos : 0 < Real.exp (-h) := Real.exp_pos (-h)
  have hexp_le : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor <;> nlinarith

/-- When $w > 1$ and $h \ge 0$, the pure-layer frozen-step factor satisfies $|G_w(h)| \le 1$ if
and only if $h \le h_\infty(w)$. -/
theorem abs_pureCfgFactor_le_one_iff {w h : ℝ} (hw : 1 < w) (hh : 0 ≤ h) :
    |pureCfgFactor w h| ≤ 1 ↔ h ≤ hInfty w := by
  rw [pureCfgFactor_eq_sub, abs_le, hInfty_eq]
  have hw1 : 0 < w - 1 := sub_pos.mpr hw
  have hw_pos : 0 < 1 + w := by linarith
  have hexp_le : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hupper : (1 + w) * Real.exp (-h) - w ≤ 1 := by nlinarith
  rw [Real.le_log_iff_exp_le (div_pos hw_pos hw1), le_div_iff₀ hw1]
  constructor
  · intro H
    have hge : w - 1 ≤ (1 + w) * Real.exp (-h) := by linarith [H.1]
    have hmul := mul_le_mul_of_nonneg_right hge (Real.exp_pos h).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
      mul_comm (w - 1) (Real.exp h)] at hmul
    exact hmul
  · intro H
    refine ⟨?_, hupper⟩
    have hmul := mul_le_mul_of_nonneg_right H (Real.exp_pos (-h)).le
    have hexp_cancel : Real.exp h * (w - 1) * Real.exp (-h) = w - 1 := by
      calc
        Real.exp h * (w - 1) * Real.exp (-h) =
            (w - 1) * (Real.exp h * Real.exp (-h)) := by ring
        _ = (w - 1) * 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = w - 1 := mul_one _
    linarith

private theorem tendsto_mul_log_one_add_div_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun w : ℝ ↦ w * Real.log (1 + c / w)) Filter.atTop (nhds c) := by
  have hslope := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero_right
  have hdiv : Filter.Tendsto (fun w : ℝ ↦ c / w) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [div_eq_mul_inv, mul_zero] using
        Filter.Tendsto.const_mul c tendsto_inv_atTop_zero
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
      exact Set.mem_Ioi.mpr (div_pos hc hw)
  have hcomp := (hslope.comp hdiv).const_mul c
  rw [inv_one, mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
  simp only [Function.comp_apply, Real.log_one, sub_zero, smul_eq_mul]
  have hcw : c * (c / w)⁻¹ = w := by field_simp [hc.ne', hw.ne']
  rw [← mul_assoc, hcw]

/-- As $w \to \infty$, $w \, h_\flat(w) \to 1$. -/
theorem tendsto_mul_hFlat_atTop :
    Filter.Tendsto (fun w ↦ w * hFlat w) Filter.atTop (nhds 1) := by
  simpa only [hFlat_eq] using tendsto_mul_log_one_add_div_atTop zero_lt_one

/-- Large-weight asymptotic decay $h_\flat(w) \sim 1 / w$ as $w \to \infty$. -/
theorem isEquivalent_hFlat_atTop :
    Asymptotics.IsEquivalent Filter.atTop hFlat (fun w ↦ 1 / w) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine tendsto_mul_hFlat_atTop.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    simp only [Pi.div_apply]
    field_simp [hw.ne']
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    exact one_div_ne_zero hw.ne'

/-- As $w \to \infty$, $w \, h_\sharp(w) \to 2$. -/
theorem tendsto_mul_hSharp_atTop :
    Filter.Tendsto (fun w ↦ w * hSharp w) Filter.atTop (nhds 2) := by
  simpa only [hSharp_eq] using tendsto_mul_log_one_add_div_atTop zero_lt_two

/-- Large-weight asymptotic decay $h_\sharp(w) \sim 2 / w$ as $w \to \infty$. -/
theorem isEquivalent_hSharp_atTop :
    Asymptotics.IsEquivalent Filter.atTop hSharp (fun w ↦ 2 / w) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Filter.Tendsto (fun w ↦ (w * hSharp w) / 2) Filter.atTop (nhds 1) := by
      have h0 := tendsto_mul_hSharp_atTop.div_const (2 : ℝ)
      rwa [div_self two_ne_zero] at h0
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    simp only [Pi.div_apply]
    field_simp [hw.ne']
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    exact div_ne_zero two_ne_zero hw.ne'

/-- As $w \to \infty$, $w \, h_\infty(w) \to 2$. -/
theorem tendsto_mul_hInfty_atTop :
    Filter.Tendsto (fun w ↦ w * hInfty w) Filter.atTop (nhds 2) := by
  have hshift : Filter.Tendsto (fun w : ℝ ↦ w - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id
  have hcore : Filter.Tendsto (fun w : ℝ ↦ (w - 1) * Real.log (1 + 2 / (w - 1)))
      Filter.atTop (nhds 2) :=
    (tendsto_mul_log_one_add_div_atTop zero_lt_two).comp hshift
  have hratio : Filter.Tendsto (fun w : ℝ ↦ 1 + (w - 1)⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hshift).const_add (1 : ℝ)
  have hprod : Filter.Tendsto
      (fun w : ℝ ↦ (1 + (w - 1)⁻¹) * ((w - 1) * Real.log (1 + 2 / (w - 1))))
      Filter.atTop (nhds 2) := by
    simpa using hratio.mul hcore
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with w hw
  have hw1 : w - 1 ≠ 0 := (sub_pos.mpr hw).ne'
  rw [hInfty_eq]
  have harg : (1 + w) / (w - 1) = 1 + 2 / (w - 1) := by
    field_simp [hw1]
    ring
  rw [harg]
  have hmul : (1 + (w - 1)⁻¹) * (w - 1) = w := by
    field_simp [hw1]
    ring
  rw [← mul_assoc, hmul]

/-- Large-weight asymptotic decay $h_\infty(w) \sim 2 / w$ as $w \to \infty$. -/
theorem isEquivalent_hInfty_atTop :
    Asymptotics.IsEquivalent Filter.atTop hInfty (fun w ↦ 2 / w) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Filter.Tendsto (fun w ↦ (w * hInfty w) / 2) Filter.atTop (nhds 1) := by
      have h0 := tendsto_mul_hInfty_atTop.div_const (2 : ℝ)
      rwa [div_self two_ne_zero] at h0
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    simp only [Pi.div_apply]
    field_simp [hw.ne']
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    exact div_ne_zero two_ne_zero hw.ne'

/-! ### Two-tier guidance step-budget tax and working-scale benchmark -/

/-- On a uniform $\lambda$-mesh of $N > 0$ steps over a window of $\lambda$-length $\Lambda$
with guidance weight $w > 0$, avoiding coordinate sign reflection ($G_w(\Lambda / N) \ge 0$)
is equivalent to $N \ge \Lambda / \log(1 + 1 / w)$. -/
theorem guidance_tax_nonreflecting_iff {w : ℝ} {N : ℕ} (hw : 0 < w) (hN : 0 < N) (Λ : ℝ) :
    0 ≤ pureCfgFactor w (Λ / N) ↔ Λ / Real.log (1 + 1 / w) ≤ N := by
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : 0 < Real.log (1 + 1 / w) := hFlat_eq w ▸ hFlat_pos hw
  rw [pureCfgFactor_nonneg_iff hw, hFlat_eq, div_le_iff₀ hNR, div_le_iff₀ hlog, mul_comm]

/-- Strict sign preservation $G_w(\Lambda / N) > 0$ on a uniform $\lambda$-mesh of $N > 0$ steps
with $w > 0$ is equivalent to $\Lambda / \log(1 + 1 / w) < N$. -/
theorem guidance_tax_strict_nonreflecting_iff {w : ℝ} {N : ℕ} (hw : 0 < w) (hN : 0 < N)
    (Λ : ℝ) :
    0 < pureCfgFactor w (Λ / N) ↔ Λ / Real.log (1 + 1 / w) < N := by
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : 0 < Real.log (1 + 1 / w) := hFlat_eq w ▸ hFlat_pos hw
  rw [pureCfgFactor_pos_iff hw, hFlat_eq, div_lt_iff₀ hNR, div_lt_iff₀ hlog, mul_comm]

/-- For every $w > 0$ and $\Lambda > 0$, the exact reflection-free step threshold
$\Lambda / \log(1 + 1 / w)$ strictly exceeds its linear asymptotic proxy $w \Lambda$. -/
theorem guidance_tax_nonreflecting_gt_linear {w Λ : ℝ} (hw : 0 < w) (hΛ : 0 < Λ) :
    w * Λ < Λ / Real.log (1 + 1 / w) := by
  have hlog_pos : 0 < Real.log (1 + 1 / w) := hFlat_eq w ▸ hFlat_pos hw
  have hne : 1 + 1 / w ≠ 1 := by linarith [one_div_pos.mpr hw]
  have hlog_lt : Real.log (1 + 1 / w) < 1 / w := by
    linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / w) hne]
  rw [lt_div_iff₀ hlog_pos]
  have hwlog : w * Real.log (1 + 1 / w) < 1 := by
    calc
      w * Real.log (1 + 1 / w) < w * (1 / w) := mul_lt_mul_of_pos_left hlog_lt hw
      _ = 1 := mul_one_div_cancel hw.ne'
  nlinarith

/-- For fixed $\Lambda > 0$, the reflection-free step threshold satisfies
$\Lambda / \log(1 + 1 / w) \sim w \Lambda$ as $w \to \infty$. -/
theorem isEquivalent_guidance_tax_nonreflecting {Λ : ℝ} (hΛ : 0 < Λ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun w ↦ Λ / Real.log (1 + 1 / w)) (fun w ↦ w * Λ) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hinv : Filter.Tendsto (fun w ↦ (w * hFlat w)⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_mul_hFlat_atTop.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    have hlog : Real.log (1 + 1 / w) ≠ 0 := hFlat_eq w ▸ (hFlat_pos hw).ne'
    simp only [Pi.div_apply, hFlat_eq]
    field_simp [hΛ.ne', hw.ne', hlog]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    exact mul_ne_zero hw.ne' hΛ.ne'

/-- On a uniform $\lambda$-mesh of $N > 0$ steps over a window of positive $\lambda$-length
$\Lambda > 0$ with $w > 0$, keeping the pure-layer residual nonexpansive
($|G_w(\Lambda / N)|\mathrm{e}^{\Lambda / N} \le 1$) is equivalent to
$N \ge \Lambda / \log(1 + 2 / w)$. -/
theorem guidance_tax_nonexpansive_iff {w Λ : ℝ} {N : ℕ} (hw : 0 < w) (hΛ : 0 < Λ)
    (hN : 0 < N) :
    |pureCfgFactor w (Λ / N)| * Real.exp (Λ / N) ≤ 1 ↔ Λ / Real.log (1 + 2 / w) ≤ N := by
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : 0 < Real.log (1 + 2 / w) := hSharp_eq w ▸ hSharp_pos hw
  rw [abs_pureCfgFactor_mul_exp_le_one_iff hw (div_nonneg hΛ.le hNR.le), hSharp_eq,
    div_le_iff₀ hNR, div_le_iff₀ hlog, mul_comm]

/-- For every $w > 0$ and $\Lambda > 0$, the exact nonexpansive step threshold
$\Lambda / \log(1 + 2 / w)$ strictly exceeds its linear asymptotic proxy $(w / 2) \Lambda$. -/
theorem guidance_tax_nonexpansive_gt_linear {w Λ : ℝ} (hw : 0 < w) (hΛ : 0 < Λ) :
    (w / 2) * Λ < Λ / Real.log (1 + 2 / w) := by
  have hlog_pos : 0 < Real.log (1 + 2 / w) := hSharp_eq w ▸ hSharp_pos hw
  have hne : 1 + 2 / w ≠ 1 := by linarith [div_pos zero_lt_two hw]
  have hlog_lt : Real.log (1 + 2 / w) < 2 / w := by
    linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 2 / w) hne]
  rw [lt_div_iff₀ hlog_pos]
  have hwlog : (w / 2) * Real.log (1 + 2 / w) < 1 := by
    calc
      (w / 2) * Real.log (1 + 2 / w) < (w / 2) * (2 / w) :=
        mul_lt_mul_of_pos_left hlog_lt (half_pos hw)
      _ = 1 := by field_simp [hw.ne']
  nlinarith

/-- For fixed $\Lambda > 0$, the nonexpansive step threshold satisfies
$\Lambda / \log(1 + 2 / w) \sim (w / 2) \Lambda$ as $w \to \infty$. -/
theorem isEquivalent_guidance_tax_nonexpansive {Λ : ℝ} (hΛ : 0 < Λ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun w ↦ Λ / Real.log (1 + 2 / w)) (fun w ↦ (w / 2) * Λ) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Filter.Tendsto (fun w ↦ 2 / (w * hSharp w)) Filter.atTop (nhds 1) := by
      have h0 := (tendsto_const_nhds (x := (2 : ℝ))).div tendsto_mul_hSharp_atTop two_ne_zero
      rwa [div_self two_ne_zero] at h0
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    have hlog : Real.log (1 + 2 / w) ≠ 0 := hSharp_eq w ▸ (hSharp_pos hw).ne'
    simp only [Pi.div_apply, hSharp_eq]
    field_simp [hΛ.ne', hw.ne', hlog]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with w hw
    exact mul_ne_zero (half_pos hw).ne' hΛ.ne'

/-- At working guidance scale $g = 1 + w = 15/2$ ($w = 13/2$) across noise horizon
$[\sigma_{\min}, \sigma_{\max}] = [0.002, 80]$, the reflection-free uniform $\lambda$-mesh
threshold strictly exceeds $74$. -/
theorem guidance_tax_working_scale_bound :
    74 < Real.log (80 / (2 / 1000 : ℝ)) / Real.log (1 + 1 / (13 / 2 : ℝ)) := by
  have h1 : (80 : ℝ) / (2 / 1000 : ℝ) = 40000 := by norm_num
  have h2 : (1 : ℝ) + 1 / (13 / 2 : ℝ) = 15 / 13 := by norm_num
  rw [h1, h2]
  have hlog_pos : 0 < Real.log (15 / 13 : ℝ) := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog_pos]
  have hpow : (74 : ℝ) * Real.log (15 / 13 : ℝ) = Real.log ((15 / 13 : ℝ) ^ (74 : ℕ)) := by
    rw [Real.log_pow]
    norm_num
  rw [hpow]
  exact Real.log_lt_log (by positivity) (by norm_num)

/-- Any positive integer step count $N$ achieving reflection-free frozen CFG at working scale
$w = 13/2$ across $[0.002, 80]$ satisfies $N \ge 75$. -/
theorem guidance_tax_working_scale_steps {N : ℕ} (hN : 0 < N)
    (h : 0 ≤ pureCfgFactor (13 / 2) (Real.log (80 / (2 / 1000 : ℝ)) / N)) :
    75 ≤ N := by
  have hw : (0 : ℝ) < 13 / 2 := by norm_num
  have hle := (guidance_tax_nonreflecting_iff hw hN _).mp h
  exact Nat.succ_le_of_lt (Nat.cast_lt.mp (lt_of_lt_of_le guidance_tax_working_scale_bound hle))

/-! ### Reflecting nonexpansive window -/

/-- For every $w > 0$ and log-step $h \in (h_\flat(w), h_\sharp(w)]$, the pure-layer frozen
CFG step reflects the coordinate ($G_w(h) < 0$) while keeping the normalized residual
nonexpansive ($|G_w(h)|\mathrm{e}^h \le 1$). -/
theorem reflecting_nonexpansive_window {w h : ℝ} (hw : 0 < w)
    (hh : h ∈ Set.Ioc (hFlat w) (hSharp w)) :
    pureCfgFactor w h < 0 ∧ |pureCfgFactor w h| * Real.exp h ≤ 1 := by
  have hh0 : 0 ≤ h := (lt_trans (hFlat_pos hw) hh.1).le
  exact ⟨(pureCfgFactor_neg_iff hw h).mpr hh.1,
    (abs_pureCfgFactor_mul_exp_le_one_iff hw hh0).mpr hh.2⟩

/-! ### Model-free one-jump limit and oversaturation -/

section OneJumpVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- At target noise $\sigma_{n+1} = 0$, the frozen DDIM+CFG update equals
$x_n - \sigma_n \eta_w(x_n, \sigma_n)$. -/
theorem cfgFrozenStep_zero_sub (w σn : ℝ) (xn Dc Du : E) :
    cfgFrozenStep w σn 0 xn Dc Du = xn - σn • guidedVelocity w σn xn Dc Du := by
  rw [cfgFrozenStep_eq, zero_sub, neg_smul, sub_eq_add_neg]

/-- Model-free one-jump identity: for $\sigma_n \ne 0$, a single frozen DDIM+CFG step to noise
level $\sigma_{n+1} = 0$ lands exactly on the extrapolated denoiser
$D_w = (1 + w)D_{\mathrm c} - w D_{\mathrm u}$. -/
theorem cfgFrozenStep_zero_target {σn : ℝ} (hσ : σn ≠ 0) (w : ℝ) (xn Dc Du : E) :
    cfgFrozenStep w σn 0 xn Dc Du = guidedDenoiser w Dc Du := by
  rw [cfgFrozenStep_eq_ddimStep_guidedDenoiser hσ, zero_div, ddimStep_eq, zero_smul, add_zero]

/-- Displacement form of the model-free one-jump endpoint for $\sigma_n \ne 0$: one-step frozen
DDIM+CFG lands at $D_{\mathrm c} - w(D_{\mathrm u} - D_{\mathrm c})$. -/
theorem cfgFrozenStep_zero_target_sub_guidance {σn : ℝ} (hσ : σn ≠ 0) (w : ℝ) (xn Dc Du : E) :
    cfgFrozenStep w σn 0 xn Dc Du = Dc - w • (Du - Dc) := by
  rw [cfgFrozenStep_zero_target hσ, guidedDenoiser_eq_sub_guidance]

end OneJumpVectorSpace

section OneJumpTopology

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Model-free one-jump limit: for $\sigma_n \ne 0$, as the noise ratio $r \to 0$, a single
frozen DDIM+CFG step from $\sigma_n$ to $r \sigma_n$ converges to the extrapolated denoiser
$D_w = (1 + w)D_{\mathrm c} - w D_{\mathrm u}$. -/
theorem tendsto_cfgFrozenStep_one_jump {σn : ℝ} (hσ : σn ≠ 0) (w : ℝ) (xn Dc Du : E) :
    Filter.Tendsto (fun r : ℝ ↦ cfgFrozenStep w σn (r * σn) xn Dc Du)
      (nhds 0) (nhds (guidedDenoiser w Dc Du)) := by
  have hfun : (fun r : ℝ ↦ cfgFrozenStep w σn (r * σn) xn Dc Du) =
      fun r : ℝ ↦ guidedDenoiser w Dc Du + r • (xn - guidedDenoiser w Dc Du) := by
    ext r
    rw [cfgFrozenStep_eq_ddimStep_guidedDenoiser hσ, mul_div_cancel_right₀ r hσ, ddimStep_eq]
  rw [hfun]
  have hsmul : Filter.Tendsto (fun r : ℝ ↦ r • (xn - guidedDenoiser w Dc Du))
      (nhds 0) (nhds 0) := by
    simpa only [zero_smul] using
      (continuous_id'.tendsto (0 : ℝ)).smul_const (xn - guidedDenoiser w Dc Du)
  simpa only [add_zero] using hsmul.const_add (guidedDenoiser w Dc Du)

end OneJumpTopology

/-- As the log-step $h \to +\infty$ ($r = \mathrm{e}^{-h} \to 0$), the pure discriminative
contraction factor $G_w(h)$ converges to the pure-reflection endpoint $-w$. -/
theorem tendsto_pureCfgFactor_atTop (w : ℝ) :
    Filter.Tendsto (pureCfgFactor w) Filter.atTop (nhds (-w)) := by
  have hfun : pureCfgFactor w = fun h : ℝ ↦ (1 + w) * Real.exp (-h) - w :=
    funext (pureCfgFactor_eq_sub w)
  rw [hfun]
  have hexp : Filter.Tendsto (fun h : ℝ ↦ Real.exp (-h)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  simpa only [mul_zero, zero_sub] using (hexp.const_mul (1 + w)).sub_const w

/-! ### Terminal cutoff of the guidance interval -/

/-- For $w > 0$ and noise levels $\sigma_n, \sigma_{n+1} > 0$ with local log-step
$h_n = \log(\sigma_n / \sigma_{n+1})$, pure-layer sign reflection $G_w(h_n) < 0$ is equivalent
to $h_\flat(w) < h_n$, which in $\sigma$-coordinates is equivalent to
$\sigma_{n+1} < \frac{w}{1 + w}\sigma_n$. -/
theorem interval_terminal_cutoff_iff {w σn1 σn : ℝ} (hw : 0 < w) (hσn1 : 0 < σn1)
    (hσn : 0 < σn) :
    (pureCfgFactor w (Real.log (σn / σn1)) < 0 ↔ hFlat w < Real.log (σn / σn1)) ∧
      (hFlat w < Real.log (σn / σn1) ↔ σn1 < (w / (1 + w)) * σn) := by
  refine ⟨pureCfgFactor_neg_iff hw _, ?_⟩
  rw [hFlat_eq, Real.log_lt_log_iff (by positivity) (div_pos hσn hσn1), one_add_one_div hw.ne',
    div_lt_div_iff₀ hw hσn1, div_mul_eq_mul_div, lt_div_iff₀ (by linarith : 0 < 1 + w)]
  constructor <;> intro H <;> linarith

/-- Direct $\sigma$-coordinate characterization of pure-layer sign reflection: for $w > 0$ and
$\sigma_n, \sigma_{n+1} > 0$, $G_w(\log(\sigma_n / \sigma_{n+1})) < 0$ if and only if
$\sigma_{n+1} < \frac{w}{1 + w}\sigma_n$. -/
theorem pureCfgFactor_log_ratio_neg_iff {w σn1 σn : ℝ} (hw : 0 < w) (hσn1 : 0 < σn1)
    (hσn : 0 < σn) :
    pureCfgFactor w (Real.log (σn / σn1)) < 0 ↔ σn1 < (w / (1 + w)) * σn := by
  have h := interval_terminal_cutoff_iff hw hσn1 hσn
  exact h.1.trans h.2

end Papers.arxiv_2607_07665
