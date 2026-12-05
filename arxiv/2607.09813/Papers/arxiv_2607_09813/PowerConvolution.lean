module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "Bridge
   distances for networks", arXiv:2607.09813, https://arxiv.org/abs/2607.09813. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Operations

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ContinuousInv
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Power-Mean Convolution Limits and Two-Edge Series–Parallel Case Transitions

This module formalizes the two-edge series and parallel network formulas (`(\ref{eq-ps})`), the
power-mean convolution limit `(\ref{convolution})` as $t \to \pm\infty$, and the exact parameter
specializations for Cases **E** ($r = s = 1$), **H** ($r = 1/2, s = 1$), **L** ($r = s \to \infty$),
**W** ($r = 1, s \to \infty$), **F** ($s = 1, r \to 0^+$), and **B** ($r = s \to 0^+$) on two-edge
parallel and series networks.

## Main declarations

* `Papers.arxiv_2607_09813.powerConvolution`: the two-term power-mean convolution
  $(\mu_1^t + \mu_2^t)^{1/t}$ on $\mathbb{R}_{\ge 0}\infty$.
* `Papers.arxiv_2607_09813.tendsto_powerConvolution_atTop`,
  `Papers.arxiv_2607_09813.tendsto_powerConvolution_atBot`:
  rigorous proofs of `(\ref{convolution})` for $\mu_1, \mu_2 \in (0, \infty)$ (plus exact values
  and limit extensions to $0$ and $\infty$).
* `Papers.arxiv_2607_09813.parallelRes`, `Papers.arxiv_2607_09813.seriesRes`,
  `Papers.arxiv_2607_09813.parallelRes_caseE`, `Papers.arxiv_2607_09813.seriesRes_caseE`,
  `Papers.arxiv_2607_09813.parallelRes_caseH`, `Papers.arxiv_2607_09813.seriesRes_caseH`:
  effective resistance and conductance formulas for two-edge parallel and series two-pole networks
  in proper cases $(r, s > 0)$ and specializations to Cases E and H.
* `Papers.arxiv_2607_09813.tendsto_parallelRes_caseL`,
  `Papers.arxiv_2607_09813.seriesRes_caseL`,
  `Papers.arxiv_2607_09813.tendsto_parallelRes_caseW`,
  `Papers.arxiv_2607_09813.tendsto_seriesRes_caseW`,
  `Papers.arxiv_2607_09813.parallelRes_caseF`,
  `Papers.arxiv_2607_09813.tendsto_seriesRes_caseF`,
  `Papers.arxiv_2607_09813.tendsto_parallelRes_caseB`,
  `Papers.arxiv_2607_09813.seriesRes_caseB`:
  two-edge limit transitions for Cases L, W, F, and B.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2607.09813`):
  * §2 (, , `(\ref{eq-ps})`): `parallelRes`, `seriesRes`,
    `parallelRes_rpow_neg`, `seriesRes_rpow_div`.
  * §2 (`(\ref{convolution})`): `powerConvolution`, `tendsto_powerConvolution_atTop`,
    `tendsto_powerConvolution_atBot`.
  * §2 (Cases E, H, L, W, F): `parallelRes_caseE`, `seriesRes_caseE`, `parallelRes_caseH`,
    `seriesRes_caseH`, `tendsto_parallelRes_caseL`, `seriesRes_caseL`,
    `tendsto_parallelRes_caseW`, `tendsto_seriesRes_caseW`, `parallelRes_caseF`,
    `tendsto_seriesRes_caseF`.
  * §3.2 (lines 601–613, Case B on series/parallel): `tendsto_parallelRes_caseB`, `seriesRes_caseB`.

## Formalization Notes

None for the two-edge formulas and limit transitions (see `README.md#formalization-notes` for
§3.1 equality criteria and §3.2 zero-length / cyclic-flow caveats).
-/

@[expose] public section

namespace Papers.arxiv_2607_09813

open Filter Topology
open scoped ENNReal

section PowerConvolution

/-- The two-term power convolution $(\mu_1^t + \mu_2^t)^{1/t}$ on $\mathbb{R}_{\ge 0}\infty$ for
nonzero real exponent $t \ne 0$. -/
noncomputable def powerConvolution (μ₁ μ₂ : ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  (μ₁ ^ t + μ₂ ^ t) ^ t⁻¹

theorem powerConvolution_def (μ₁ μ₂ : ℝ≥0∞) (t : ℝ) :
    powerConvolution μ₁ μ₂ t = (μ₁ ^ t + μ₂ ^ t) ^ t⁻¹ := rfl

/-- Symmetry of the two-term power convolution in its two edge lengths. -/
theorem powerConvolution_comm (μ₁ μ₂ : ℝ≥0∞) (t : ℝ) :
    powerConvolution μ₁ μ₂ t = powerConvolution μ₂ μ₁ t := by
  simp only [powerConvolution_def, add_comm]

/-- Factor out $\mu_1$ from `powerConvolution μ₁ μ₂ t` when $t > 0$ and $0 < \mu_1 < \infty$. -/
theorem powerConvolution_eq_mul_of_pos {μ₁ μ₂ : ℝ≥0∞} {t : ℝ} (ht : 0 < t)
    (h1 : 0 < μ₁) (h1top : μ₁ < ⊤) :
    powerConvolution μ₁ μ₂ t = μ₁ * (1 + (μ₂ / μ₁) ^ t) ^ t⁻¹ := by
  have hnetop : μ₁ ≠ ⊤ := h1top.ne
  rw [powerConvolution_def]
  have hsum : μ₁ ^ t + μ₂ ^ t = μ₁ ^ t * (1 + (μ₂ / μ₁) ^ t) := by
    rw [mul_add, mul_one, ENNReal.div_rpow_of_nonneg _ _ ht.le,
      ENNReal.mul_div_cancel (ENNReal.rpow_pos h1 hnetop).ne'
        (ENNReal.rpow_ne_top_of_nonneg ht.le hnetop)]
  rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr ht.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ ht.ne', ENNReal.rpow_one]

private lemma tendsto_one_add_rpow_inv_rpow {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun t : ℝ ↦ (1 + c ^ t) ^ t⁻¹) atTop (nhds 1) := by
  have hlog_eq : ∀ᶠ t : ℝ in atTop,
      Real.exp (t⁻¹ * Real.log (1 + c ^ t)) = (1 + c ^ t) ^ t⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with t _
    have hpos : 0 < 1 + c ^ t := by positivity
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  refine Tendsto.congr' hlog_eq ?_
  have hexp : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (1 + c ^ t)) atTop (nhds 0) := by
    have hbound : ∀ᶠ t : ℝ in atTop,
        0 ≤ t⁻¹ * Real.log (1 + c ^ t) ∧ t⁻¹ * Real.log (1 + c ^ t) ≤ t⁻¹ * Real.log 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hct0 : 0 ≤ c ^ t := Real.rpow_nonneg hc0 t
      have hct1 : c ^ t ≤ 1 := Real.rpow_le_one hc0 hc1 ht.le
      refine ⟨mul_nonneg (inv_nonneg.mpr ht.le) (Real.log_nonneg (by linarith)), ?_⟩
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
        (inv_nonneg.mpr ht.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_atTop_zero.mul_const (Real.log 2))
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  simpa only [Function.comp_def, Real.exp_zero] using
    (Real.continuous_exp.continuousAt.tendsto (x := 0)).comp hexp

/-- **Convolution limit ($t \to +\infty$)**: for finite positive
$x, y \in (0, \infty)$, $(x^t + y^t)^{1/t} \to \max(x, y)$ as $t \to +\infty$. -/
theorem tendsto_powerConvolution_atTop {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ (x ^ t + y ^ t) ^ t⁻¹) atTop (nhds (max x y)) := by
  wlog hxy : y ≤ x generalizing x y
  · have hswap := this hy hx (le_of_not_ge hxy)
    simpa only [add_comm, max_comm] using hswap
  rw [max_eq_left hxy]
  have heq : ∀ᶠ t : ℝ in atTop, x * (1 + (y / x) ^ t) ^ t⁻¹ = (x ^ t + y ^ t) ^ t⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsum : x ^ t + y ^ t = x ^ t * (1 + (y / x) ^ t) := by
      rw [mul_add, mul_one, Real.div_rpow hy.le hx.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx t).ne']
    rw [hsum, Real.mul_rpow (Real.rpow_pos_of_pos hx t).le (by positivity),
      ← Real.rpow_mul hx.le, mul_inv_cancel₀ ht.ne', Real.rpow_one]
  refine Tendsto.congr' heq ?_
  have h1 := tendsto_one_add_rpow_inv_rpow (div_nonneg hy.le hx.le) ((div_le_one hx).2 hxy)
  simpa using tendsto_const_nhds.mul h1

/-- **Convolution limit ($t \to -\infty$)**: for finite positive
$x, y \in (0, \infty)$, $(x^t + y^t)^{1/t} \to \min(x, y)$ as $t \to -\infty$. -/
theorem tendsto_powerConvolution_atBot {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ (x ^ t + y ^ t) ^ t⁻¹) atBot (nhds (min x y)) := by
  have hxinv : 0 < x⁻¹ := inv_pos.2 hx
  have hyinv : 0 < y⁻¹ := inv_pos.2 hy
  have htop := (tendsto_powerConvolution_atTop hxinv hyinv).comp tendsto_neg_atBot_atTop
  have hinv := htop.inv₀ (by positivity)
  have hmin : (max x⁻¹ y⁻¹)⁻¹ = min x y := by
    rcases le_total x y with h | h
    · rw [max_eq_left (inv_anti₀ hx h), inv_inv, min_eq_left h]
    · rw [max_eq_right (inv_anti₀ hy h), inv_inv, min_eq_right h]
  rw [hmin] at hinv
  refine Tendsto.congr' ?_ hinv
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t _
  change ((x⁻¹ ^ (-t) + y⁻¹ ^ (-t)) ^ (-t)⁻¹)⁻¹ = (x ^ t + y ^ t) ^ t⁻¹
  have hx_eq : x⁻¹ ^ (-t) = x ^ t := by rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg]
  have hy_eq : y⁻¹ ^ (-t) = y ^ t := by rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg]
  have hsum : 0 ≤ x ^ t + y ^ t := by positivity
  rw [hx_eq, hy_eq, ← Real.rpow_neg hsum, inv_neg, neg_neg]

/-- Extended-real power convolution limit as $t \to +\infty$ for arbitrary $\mu_1, \mu_2 \in
\mathbb{R}_{\ge 0}\infty$. -/
theorem tendsto_powerConvolution_ENNReal_atTop (μ₁ μ₂ : ℝ≥0∞) :
    Tendsto (powerConvolution μ₁ μ₂) atTop (nhds (max μ₁ μ₂)) := by
  wlog hle : μ₂ ≤ μ₁ generalizing μ₁ μ₂
  · have hswap := this μ₂ μ₁ (le_of_not_ge hle)
    rw [max_comm] at hswap
    convert hswap using 1
    funext t
    exact powerConvolution_comm μ₁ μ₂ t
  rw [max_eq_left hle]
  rcases eq_or_ne μ₁ 0 with rfl | h10
  · obtain rfl : μ₂ = 0 := le_bot_iff.mp hle
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [powerConvolution_def, ENNReal.zero_rpow_of_pos ht, add_zero,
      ENNReal.zero_rpow_of_pos (inv_pos.2 ht)]
  rcases eq_or_ne μ₁ ⊤ with rfl | h1top
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [powerConvolution_def, ENNReal.top_rpow_of_pos ht, top_add,
      ENNReal.top_rpow_of_pos (inv_pos.2 ht)]
  rcases eq_or_ne μ₂ 0 with rfl | h20
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [powerConvolution_def, ENNReal.zero_rpow_of_pos ht, add_zero, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ ht.ne', ENNReal.rpow_one]
  have h1pos : 0 < μ₁.toReal := ENNReal.toReal_pos h10 h1top
  have h2top : μ₂ ≠ ⊤ := (hle.trans_lt (lt_top_iff_ne_top.2 h1top)).ne
  have h2pos : 0 < μ₂.toReal := ENNReal.toReal_pos h20 h2top
  have hreal : Tendsto (fun t : ℝ ↦ (μ₁.toReal ^ t + μ₂.toReal ^ t) ^ t⁻¹) atTop
      (nhds (max μ₁.toReal μ₂.toReal)) := tendsto_powerConvolution_atTop h1pos h2pos
  have hto : Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((μ₁.toReal ^ t + μ₂.toReal ^ t) ^ t⁻¹)) atTop
      (nhds (ENNReal.ofReal (max μ₁.toReal μ₂.toReal))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hreal
  have hmax : ENNReal.ofReal (max μ₁.toReal μ₂.toReal) = μ₁ := by
    rw [max_eq_left (ENNReal.toReal_mono h1top hle), ENNReal.ofReal_toReal h1top]
  rw [hmax] at hto
  refine hto.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
  rw [powerConvolution_def]
  have heq1 : μ₁ = ENNReal.ofReal μ₁.toReal := (ENNReal.ofReal_toReal h1top).symm
  have heq2 : μ₂ = ENNReal.ofReal μ₂.toReal := (ENNReal.ofReal_toReal h2top).symm
  conv_rhs => rw [heq1, heq2]
  rw [ENNReal.ofReal_rpow_of_pos h1pos, ENNReal.ofReal_rpow_of_pos h2pos,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity)]

/-- Extended-real power convolution limit as $t \to -\infty$ for arbitrary $\mu_1, \mu_2 \in
\mathbb{R}_{\ge 0}\infty$. -/
theorem tendsto_powerConvolution_ENNReal_atBot (μ₁ μ₂ : ℝ≥0∞) :
    Tendsto (powerConvolution μ₁ μ₂) atBot (nhds (min μ₁ μ₂)) := by
  have htop := (tendsto_powerConvolution_ENNReal_atTop μ₁⁻¹ μ₂⁻¹).comp tendsto_neg_atBot_atTop
  have hinv : Tendsto (fun t : ℝ ↦ (powerConvolution μ₁⁻¹ μ₂⁻¹ (-t))⁻¹) atBot
      (nhds (max μ₁⁻¹ μ₂⁻¹)⁻¹) :=
    tendsto_inv_iff.2 htop
  have hmin : (max μ₁⁻¹ μ₂⁻¹)⁻¹ = min μ₁ μ₂ := by
    rcases le_total μ₁ μ₂ with h | h
    · rw [max_eq_left (ENNReal.inv_le_inv.mpr h), inv_inv, min_eq_left h]
    · rw [max_eq_right (ENNReal.inv_le_inv.mpr h), inv_inv, min_eq_right h]
  rw [hmin] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t _
  have h1 : μ₁⁻¹ ^ (-t) = μ₁ ^ t := by rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg]
  have h2 : μ₂⁻¹ ^ (-t) = μ₂ ^ t := by rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg]
  rw [powerConvolution_def, h1, h2, ← ENNReal.inv_rpow, inv_neg, ENNReal.rpow_neg,
    ← ENNReal.inv_rpow, inv_inv, powerConvolution_def]

end PowerConvolution

section TwoEdgeSeriesParallel

/-- Two-edge parallel effective resistance:
$\mu_{a,b} = (\mu_1^{-s} + \mu_2^{-s})^{-1/s} = (\lambda_1^s + \lambda_2^s)^{-1/s}$. -/
noncomputable def parallelRes (μ₁ μ₂ : ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  powerConvolution μ₁ μ₂ (-s)

/-- Two-edge series effective resistance:
$\mu_{a,b} = (\mu_1^{s/r} + \mu_2^{s/r})^{r/s}$. -/
noncomputable def seriesRes (μ₁ μ₂ : ℝ≥0∞) (r s : ℝ) : ℝ≥0∞ :=
  powerConvolution μ₁ μ₂ (s / r)

theorem parallelRes_def (μ₁ μ₂ : ℝ≥0∞) (s : ℝ) :
    parallelRes μ₁ μ₂ s = powerConvolution μ₁ μ₂ (-s) := rfl

theorem seriesRes_def (μ₁ μ₂ : ℝ≥0∞) (r s : ℝ) :
    seriesRes μ₁ μ₂ r s = powerConvolution μ₁ μ₂ (s / r) := rfl

/-- Parallel resistance formula: $\mu_{a,b}^{-s} = \mu_1^{-s} + \mu_2^{-s}$ for $s > 0$. -/
theorem parallelRes_rpow_neg (μ₁ μ₂ : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    (parallelRes μ₁ μ₂ s) ^ (-s) = μ₁ ^ (-s) + μ₂ ^ (-s) := by
  rw [parallelRes_def, powerConvolution_def, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (neg_ne_zero.2 hs.ne'), ENNReal.rpow_one]

/-- Parallel conductance formula: $\lambda_{a,b}^s = \lambda_1^s + \lambda_2^s$ for $s > 0$,
where $\lambda = \mu^{-1}$. -/
theorem parallelRes_inv_rpow (μ₁ μ₂ : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    ((parallelRes μ₁ μ₂ s)⁻¹) ^ s = (μ₁⁻¹) ^ s + (μ₂⁻¹) ^ s := by
  have h := parallelRes_rpow_neg μ₁ μ₂ hs
  simpa only [ENNReal.inv_rpow, ← ENNReal.rpow_neg] using h

/-- Series resistance formula: $\mu_{a,b}^{s/r} = \mu_1^{s/r} + \mu_2^{s/r}$ for $r, s > 0$. -/
theorem seriesRes_rpow_div (μ₁ μ₂ : ℝ≥0∞) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (seriesRes μ₁ μ₂ r s) ^ (s / r) = μ₁ ^ (s / r) + μ₂ ^ (s / r) := by
  rw [seriesRes_def, powerConvolution_def, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (div_pos hs hr).ne', ENNReal.rpow_one]

/-- **Case E ($r = s = 1$, parallel)**: $\lambda_{a,b} = \lambda_1 + \lambda_2$. -/
theorem parallelRes_caseE (μ₁ μ₂ : ℝ≥0∞) :
    (parallelRes μ₁ μ₂ 1)⁻¹ = μ₁⁻¹ + μ₂⁻¹ := by
  simpa using parallelRes_inv_rpow μ₁ μ₂ zero_lt_one

/-- **Case E ($r = s = 1$, series)**: $\mu_{a,b} = \mu_1 + \mu_2$. -/
theorem seriesRes_caseE (μ₁ μ₂ : ℝ≥0∞) :
    seriesRes μ₁ μ₂ 1 1 = μ₁ + μ₂ := by
  simpa using seriesRes_rpow_div μ₁ μ₂ zero_lt_one zero_lt_one

/-- **Case H ($r = 1/2, s = 1$, parallel)**: $\lambda_{a,b} = \lambda_1 + \lambda_2$. -/
theorem parallelRes_caseH (μ₁ μ₂ : ℝ≥0∞) :
    (parallelRes μ₁ μ₂ 1)⁻¹ = μ₁⁻¹ + μ₂⁻¹ :=
  parallelRes_caseE μ₁ μ₂

/-- **Case H ($r = 1/2, s = 1$, series)**: $\mu_{a,b} = (\mu_1^2 + \mu_2^2)^{1/2}$. -/
theorem seriesRes_caseH (μ₁ μ₂ : ℝ≥0∞) :
    seriesRes μ₁ μ₂ (1 / 2 : ℝ) 1 = (μ₁ ^ (2 : ℝ) + μ₂ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [seriesRes_def, powerConvolution_def]
  norm_num

/-- **Case L ($r = s \to \infty$, parallel)**: $\mu_{a,b}(s, s) \to \min(\mu_1, \mu_2)$. -/
theorem tendsto_parallelRes_caseL (μ₁ μ₂ : ℝ≥0∞) :
    Tendsto (fun s : ℝ ↦ parallelRes μ₁ μ₂ s) atTop (nhds (min μ₁ μ₂)) :=
  (tendsto_powerConvolution_ENNReal_atBot μ₁ μ₂).comp tendsto_neg_atTop_atBot

/-- **Case L ($r = s \to \infty$, series)**: $\mu_{a,b}(s, s) = \mu_1 + \mu_2$ for all $s > 0$. -/
theorem seriesRes_caseL (μ₁ μ₂ : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    seriesRes μ₁ μ₂ s s = μ₁ + μ₂ := by
  rw [seriesRes_def, div_self hs.ne', powerConvolution_def, inv_one, ENNReal.rpow_one,
    ENNReal.rpow_one, ENNReal.rpow_one]

/-- **Case W ($r = 1, s \to \infty$, parallel)**: $\lambda_{a,b}(1, s) \to
\max(\lambda_1, \lambda_2)$ (and $\mu_{a,b}(1, s) \to \min(\mu_1, \mu_2)$). -/
theorem tendsto_parallelRes_caseW (μ₁ μ₂ : ℝ≥0∞) :
    Tendsto (fun s : ℝ ↦ (parallelRes μ₁ μ₂ s)⁻¹) atTop (nhds (max μ₁⁻¹ μ₂⁻¹)) := by
  have h := tendsto_inv_iff.2 (tendsto_parallelRes_caseL μ₁ μ₂)
  have hmax : (min μ₁ μ₂)⁻¹ = max μ₁⁻¹ μ₂⁻¹ := by
    rcases le_total μ₁ μ₂ with h12 | h21
    · rw [min_eq_left h12, max_eq_left (ENNReal.inv_le_inv.mpr h12)]
    · rw [min_eq_right h21, max_eq_right (ENNReal.inv_le_inv.mpr h21)]
  simpa only [hmax] using h

/-- **Case W ($r = 1, s \to \infty$, series)**: $\lambda_{a,b}(1, s) \to \min(\lambda_1, \lambda_2)$
(and $\mu_{a,b}(1, s) \to \max(\mu_1, \mu_2)$). -/
theorem tendsto_seriesRes_caseW (μ₁ μ₂ : ℝ≥0∞) :
    Tendsto (fun s : ℝ ↦ (seriesRes μ₁ μ₂ 1 s)⁻¹) atTop (nhds (min μ₁⁻¹ μ₂⁻¹)) := by
  have h1 : Tendsto (fun s : ℝ ↦ seriesRes μ₁ μ₂ 1 s) atTop (nhds (max μ₁ μ₂)) := by
    simpa only [seriesRes_def, div_one] using tendsto_powerConvolution_ENNReal_atTop μ₁ μ₂
  have h := tendsto_inv_iff.2 h1
  have hmin : (max μ₁ μ₂)⁻¹ = min μ₁⁻¹ μ₂⁻¹ := by
    rcases le_total μ₁ μ₂ with h12 | h21
    · rw [max_eq_right h12, min_eq_right (ENNReal.inv_le_inv.mpr h12)]
    · rw [max_eq_left h21, min_eq_left (ENNReal.inv_le_inv.mpr h21)]
  simpa only [hmin] using h

/-- **Case F ($s = 1, r \to 0^+$, parallel)**: $\lambda_{a,b}(r, 1) = \lambda_1 + \lambda_2$ for all
$r$. -/
theorem parallelRes_caseF (μ₁ μ₂ : ℝ≥0∞) :
    (parallelRes μ₁ μ₂ 1)⁻¹ = μ₁⁻¹ + μ₂⁻¹ :=
  parallelRes_caseE μ₁ μ₂

/-- **Case F ($s = 1, r \to 0^+$, series)**: $\lambda_{a,b}(r, 1) \to \min(\lambda_1, \lambda_2)$ as
$r \to 0^+$. -/
theorem tendsto_seriesRes_caseF (μ₁ μ₂ : ℝ≥0∞) :
    Tendsto (fun r : ℝ ↦ (seriesRes μ₁ μ₂ r 1)⁻¹) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (min μ₁⁻¹ μ₂⁻¹)) := by
  have hrecip : Tendsto (fun r : ℝ ↦ (1 : ℝ) / r) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have h1 : Tendsto (fun r : ℝ ↦ seriesRes μ₁ μ₂ r 1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (max μ₁ μ₂)) :=
    (tendsto_powerConvolution_ENNReal_atTop μ₁ μ₂).comp hrecip
  have h := tendsto_inv_iff.2 h1
  have hmin : (max μ₁ μ₂)⁻¹ = min μ₁⁻¹ μ₂⁻¹ := by
    rcases le_total μ₁ μ₂ with h12 | h21
    · rw [max_eq_right h12, min_eq_right (ENNReal.inv_le_inv.mpr h12)]
    · rw [max_eq_left h21, min_eq_left (ENNReal.inv_le_inv.mpr h21)]
  simpa only [Function.comp_def, hmin] using h

/-- **Case B ($r = s \to 0^+$, parallel)**: for two actual parallel edges (finite lengths
$\mu_1, \mu_2 < \infty$), $\mu_{a,b}(s, s) \to 0$ as $s \to 0^+$. -/
theorem tendsto_parallelRes_caseB {μ₁ μ₂ : ℝ≥0∞} (h1top : μ₁ < ⊤) (h2top : μ₂ < ⊤) :
    Tendsto (fun s : ℝ ↦ parallelRes μ₁ μ₂ s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rcases eq_or_ne μ₁ 0 with rfl | h10
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [parallelRes_def, powerConvolution_def, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs'),
      top_add, ENNReal.top_rpow_of_neg (inv_lt_zero.mpr (neg_lt_zero.mpr hs'))]
  rcases eq_or_ne μ₂ 0 with rfl | h20
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [parallelRes_def, powerConvolution_def, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs'),
      add_top, ENNReal.top_rpow_of_neg (inv_lt_zero.mpr (neg_lt_zero.mpr hs'))]
  have h1pos : 0 < μ₁.toReal := ENNReal.toReal_pos h10 h1top.ne
  have h2pos : 0 < μ₂.toReal := ENNReal.toReal_pos h20 h2top.ne
  have hreal : Tendsto (fun s : ℝ ↦ (μ₁.toReal ^ (-s) + μ₂.toReal ^ (-s)) ^ (-s)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlog_eq : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
        Real.exp ((-s)⁻¹ * Real.log (μ₁.toReal ^ (-s) + μ₂.toReal ^ (-s))) =
          (μ₁.toReal ^ (-s) + μ₂.toReal ^ (-s)) ^ (-s)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [Real.rpow_def_of_pos (by positivity : 0 < μ₁.toReal ^ (-s) + μ₂.toReal ^ (-s)),
        mul_comm]
    refine Tendsto.congr' hlog_eq ?_
    refine Real.tendsto_exp_atBot.comp ?_
    have hsum : Tendsto (fun s : ℝ ↦ μ₁.toReal ^ (-s) + μ₂.toReal ^ (-s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 1)) := by
      have h1s : Tendsto (fun s : ℝ ↦ μ₁.toReal ^ (-s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hc : ContinuousAt (fun s : ℝ ↦ μ₁.toReal ^ (-s)) 0 :=
          ((continuous_const.rpow continuous_id (fun _ ↦ Or.inl h1pos.ne')).comp
            continuous_neg).continuousAt
        have hc0 : Tendsto (fun s : ℝ ↦ μ₁.toReal ^ (-s)) (nhds 0) (nhds 1) := by
          simpa using hc.tendsto
        exact hc0.mono_left nhdsWithin_le_nhds
      have h2s : Tendsto (fun s : ℝ ↦ μ₂.toReal ^ (-s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hc : ContinuousAt (fun s : ℝ ↦ μ₂.toReal ^ (-s)) 0 :=
          ((continuous_const.rpow continuous_id (fun _ ↦ Or.inl h2pos.ne')).comp
            continuous_neg).continuousAt
        have hc0 : Tendsto (fun s : ℝ ↦ μ₂.toReal ^ (-s)) (nhds 0) (nhds 1) := by
          simpa using hc.tendsto
        exact hc0.mono_left nhdsWithin_le_nhds
      exact h1s.add h2s
    have hsum2 : Tendsto (fun s : ℝ ↦ μ₁.toReal ^ (-s) + μ₂.toReal ^ (-s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      simpa only [one_add_one_eq_two] using hsum
    have hlog : Tendsto (fun s : ℝ ↦ Real.log (μ₁.toReal ^ (-s) + μ₂.toReal ^ (-s)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp hsum2
    have hinv : Tendsto (fun s : ℝ ↦ (-s)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
      have hneg := Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
      simpa only [Function.comp_def, inv_neg] using hneg
    exact hinv.atBot_mul_pos (Real.log_pos (by norm_num)) hlog
  have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  rw [ENNReal.ofReal_zero] at hof
  refine hof.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  change ENNReal.ofReal ((μ₁.toReal ^ (-s) + μ₂.toReal ^ (-s)) ^ (-s)⁻¹) = parallelRes μ₁ μ₂ s
  rw [parallelRes_def, powerConvolution_def]
  have heq1 : μ₁ = ENNReal.ofReal μ₁.toReal := (ENNReal.ofReal_toReal h1top.ne).symm
  have heq2 : μ₂ = ENNReal.ofReal μ₂.toReal := (ENNReal.ofReal_toReal h2top.ne).symm
  conv_rhs => rw [heq1, heq2]
  rw [ENNReal.ofReal_rpow_of_pos h1pos, ENNReal.ofReal_rpow_of_pos h2pos,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity)]

/-- **Case B ($r = s \to 0^+$, series)**: $\mu_{a,b}(s, s) = \mu_1 + \mu_2$ for all $s > 0$. -/
theorem seriesRes_caseB (μ₁ μ₂ : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    seriesRes μ₁ μ₂ s s = μ₁ + μ₂ :=
  seriesRes_caseL μ₁ μ₂ hs

end TwoEdgeSeriesParallel

end Papers.arxiv_2607_09813
