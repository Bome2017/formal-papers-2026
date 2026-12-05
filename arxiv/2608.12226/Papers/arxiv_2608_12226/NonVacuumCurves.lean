module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, William Kyle Barker, "The
   traveling wave solutions of the 1D hyperbolic Keller-Segel equations", arXiv:2608.12226,
   https://arxiv.org/abs/2608.12226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2608_12226.Defs
import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Vacuum Far-Field Traveling Waves: Algebraic Branches and Integral Curves

Algebraic flux branches, damped and anti-damped integral curve existence and uniqueness through
$(0, 0)$, and global separable ODE inversion for Section 5.3.1–5.3.4 of Liu and Barker
(`arXiv:2608.12226`). All results are proved under standard Lean axioms.

## Main declarations

- `sigmaBranchPos`, `sigmaBranchNeg`, `sigmaBranchNeg_eq_sigmaBranchPos`: explicit smooth
  algebraic branches $\sigma_c(T)$ solving $-c\sigma + \sigma(1-\sigma)T = -c\sigma_\infty$
  for $c > 0$ (`010-tw-nv`, `303-tw-nv`) and $c < 0$ (`203-tw-nv`, `403-tw-nv`), together with
  their exact derivatives (`102-tw-nv`, `204-tw-nv`, `304-tw-nv`, `404-tw-nv`), strict
  monotonicity, saturation symmetry, and limits at $\pm\infty$.
- `dampedLowerSlope`, `existsUnique_damped_integralCurve`: existence, quadratic cone bounds,
  and uniqueness of the nonnegative integral curve $Y_0(R)$ through $(0, 0)$ for the damped
  singular ODE $Y' = 2(R - \varphi(\sqrt{Y}))$ (`101-tw-nv`, `305-tw-nv`).
- `existsUnique_antidamped_integralCurve`: existence, quadratic cone bounds, and uniqueness of
  the nonnegative integral curve $Y_0(R)$ through $(0, 0)$ for the anti-damped singular ODE
  $Y' = 2(R + \varphi(\sqrt{Y}))$ (`205-tw-nv`, `405-tw-nv`).
- `exists_global_profile_of_integralCurve`: global separable inversion converting any integral
  curve $Y_0$ with linear-cone square-root bounds into a global traveling-wave trajectory
  $(R(\xi), T(\xi))$ on $\mathbb{R}$ with sharp two-sided exponential asymptotics.

## Source correspondence

- `main.tex` (`arXiv:2608.12226`), Section 5.3.1 (`010-tw-nv`, `101-tw-nv`–`106-tw-nv`),
  Section 5.3.2 (`203-tw-nv`–`205-tw-nv`), Section 5.3.3 (`303-tw-nv`–`305-tw-nv`), and
  Section 5.3.4 (`403-tw-nv`–`405-tw-nv`).

## Formalization Notes

None for the definitions and theorems in this module.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter MeasureTheory Set Topology
open scoped Interval NNReal

/-! ### Part 1: Algebraic flux branches `sigmaBranchPos` and `sigmaBranchNeg` -/

/-- Positive-speed algebraic flux branch $\sigma_c(T)$ solving
$-c\sigma + \sigma(1-\sigma)T = -c\sigma_\infty$ for $c > 0$ (`010-tw-nv`, `303-tw-nv`). -/
noncomputable def sigmaBranchPos (c σ_inf T : ℝ) : ℝ :=
  2 * c * σ_inf / ((c - T) + Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf))

/-- Definitional expansion of `sigmaBranchPos`. -/
theorem sigmaBranchPos_def (c σ_inf T : ℝ) :
    sigmaBranchPos c σ_inf T =
      2 * c * σ_inf / ((c - T) + Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)) := rfl

/-- Negative-speed algebraic flux branch $\sigma_c(T)$ solving
$-c\sigma + \sigma(1-\sigma)T = -c\sigma_\infty$ for $c < 0$ (`203-tw-nv`, `403-tw-nv`). -/
noncomputable def sigmaBranchNeg (c σ_inf T : ℝ) : ℝ :=
  -2 * c * σ_inf / ((T - c) + Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf))

/-- Definitional expansion of `sigmaBranchNeg`. -/
theorem sigmaBranchNeg_def (c σ_inf T : ℝ) :
    sigmaBranchNeg c σ_inf T =
      -2 * c * σ_inf / ((T - c) + Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)) := rfl

/-- Reflection relation linking the negative-speed and positive-speed algebraic branches. -/
theorem sigmaBranchNeg_eq_sigmaBranchPos (c σ_inf T : ℝ) :
    sigmaBranchNeg c σ_inf T = sigmaBranchPos (-c) σ_inf (-T) := by
  simp only [sigmaBranchNeg, sigmaBranchPos]
  have h1 : (-c - -T) ^ 2 + 4 * -c * -T * σ_inf = (c - T) ^ 2 + 4 * c * T * σ_inf := by ring
  rw [h1]; congr 1 <;> ring

private lemma sigmaBranchNeg_eq_comp (c σ_inf : ℝ) :
    sigmaBranchNeg c σ_inf = sigmaBranchPos (-c) σ_inf ∘ Neg.neg :=
  funext fun t ↦ sigmaBranchNeg_eq_sigmaBranchPos c σ_inf t

private lemma sigmaBranch_disc_eq (c σ_inf T : ℝ) :
    (c - T) ^ 2 + 4 * c * T * σ_inf =
      ((T - c) + 2 * c * σ_inf) ^ 2 + 4 * c ^ 2 * σ_inf * (1 - σ_inf) := by ring

/-- Positivity of the algebraic-branch discriminant for $c \ne 0$ and $\sigma_\infty \in (0, 1)$. -/
theorem sigmaBranch_disc_pos {c σ_inf : ℝ} (hc : c ≠ 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    0 < (c - T) ^ 2 + 4 * c * T * σ_inf := by
  rw [sigmaBranch_disc_eq]
  have h1 : 0 < 4 * c ^ 2 * σ_inf * (1 - σ_inf) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hc)) hσ.1) (sub_pos.mpr hσ.2)
  linarith [sq_nonneg ((T - c) + 2 * c * σ_inf)]

private lemma abs_lt_sqrt_sigmaBranch_disc {c σ_inf : ℝ} (hc : c ≠ 0)
    (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    |(T - c) + 2 * c * σ_inf| < Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf) := by
  have h1 : 0 < 4 * c ^ 2 * σ_inf * (1 - σ_inf) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hc)) hσ.1) (sub_pos.mpr hσ.2)
  have hΔ := sigmaBranch_disc_pos hc hσ T
  have hlt : |(T - c) + 2 * c * σ_inf| ^ 2 < (c - T) ^ 2 + 4 * c * T * σ_inf := by
    rw [sq_abs, sigmaBranch_disc_eq]; linarith
  nlinarith [Real.sq_sqrt hΔ.le, Real.sqrt_pos.mpr hΔ, abs_nonneg ((T - c) + 2 * c * σ_inf)]

/-- Positivity of the denominator $(c - T) + \sqrt{(c - T)^2 + 4cT\sigma_\infty}$ for $c > 0$. -/
theorem sigmaBranchPos_denom_pos {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    0 < (c - T) + Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf) := by
  have hΔ := sigmaBranch_disc_pos hc.ne' hσ T
  have hsq_pos : 0 < Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf) := Real.sqrt_pos.mpr hΔ
  by_cases hT : T ≤ c
  · linarith
  · have h4 : 0 < 4 * c * T * σ_inf :=
      mul_pos (mul_pos (mul_pos (by norm_num) hc) (hc.trans (not_le.mp hT))) hσ.1
    nlinarith [Real.sq_sqrt hΔ.le]

/-- Equivalent quadratic-root formula for `sigmaBranchPos` when $T \ne 0$
(`010-tw-nv`, `303-tw-nv`). -/
theorem sigmaBranchPos_eq_quad {c σ_inf T : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hT : T ≠ 0) :
    sigmaBranchPos c σ_inf T =
      ((T - c) + Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)) / (2 * T) := by
  rw [sigmaBranchPos, div_eq_div_iff (sigmaBranchPos_denom_pos hc hσ T).ne'
    (mul_ne_zero two_ne_zero hT)]
  nlinarith [Real.sq_sqrt (sigmaBranch_disc_pos hc.ne' hσ T).le]

/-- Value of `sigmaBranchPos` at $T = 0$: $\sigma_c(0) = \sigma_\infty$. -/
theorem sigmaBranchPos_zero {c σ_inf : ℝ} (hc : 0 < c) :
    sigmaBranchPos c σ_inf 0 = σ_inf := by
  simp only [sigmaBranchPos, sub_zero, mul_zero, zero_mul, add_zero, Real.sqrt_sq hc.le]
  have h2c : c + c ≠ 0 := by linarith
  field_simp [h2c]; ring

/-- Constant-flux quadratic identity satisfied by `sigmaBranchPos` for all $T \in \mathbb{R}$. -/
theorem sigmaBranchPos_flux_eq {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    -c * sigmaBranchPos c σ_inf T + logisticFlux (sigmaBranchPos c σ_inf T) * T = -c * σ_inf := by
  have hΔ := sigmaBranch_disc_pos hc.ne' hσ T
  have hD := (sigmaBranchPos_denom_pos hc hσ T).ne'
  simp only [sigmaBranchPos, logisticFlux_apply]
  set s := Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)
  have hs2 : s ^ 2 = (c - T) ^ 2 + 4 * c * T * σ_inf := Real.sq_sqrt hΔ.le
  have hD' : c - T + s ≠ 0 := hD
  field_simp [hD']; ring_nf; rw [hs2]; ring

/-- Range containment $\sigma_c(T) \in (0, 1)$ for `sigmaBranchPos`. -/
theorem sigmaBranchPos_mem_Ioo {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    sigmaBranchPos c σ_inf T ∈ Ioo (0 : ℝ) 1 := by
  have hD := sigmaBranchPos_denom_pos hc hσ T
  refine ⟨div_pos (mul_pos (mul_pos zero_lt_two hc) hσ.1) hD, ?_⟩
  rw [sigmaBranchPos, div_lt_one hD]
  linarith [(abs_lt.mp (abs_lt_sqrt_sigmaBranch_disc hc.ne' hσ T)).2]

/-- For $c > 0$ and $T > 0$, $\sigma_\infty < \sigma_c(T)$ (`011-tw-nv`). -/
theorem sigmaBranchPos_gt_of_pos {c σ_inf T : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hT : 0 < T) : σ_inf < sigmaBranchPos c σ_inf T := by
  have hmem := sigmaBranchPos_mem_Ioo hc hσ T
  have hflux := sigmaBranchPos_flux_eq hc hσ T
  nlinarith [mul_pos (logisticFlux_pos hmem.1 hmem.2) hT]

/-- For $c > 0$ and $T < 0$, $\sigma_c(T) < \sigma_\infty$. -/
theorem sigmaBranchPos_lt_of_neg {c σ_inf T : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hT : T < 0) : sigmaBranchPos c σ_inf T < σ_inf := by
  have hmem := sigmaBranchPos_mem_Ioo hc hσ T
  have hflux := sigmaBranchPos_flux_eq hc hσ T
  nlinarith [mul_neg_of_pos_of_neg (logisticFlux_pos hmem.1 hmem.2) hT]

/-- Saturation symmetry $1 - \sigma_c(1 - \sigma_\infty, -T) = \sigma_c(\sigma_\infty, T)$. -/
theorem sigmaBranchPos_symm {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    1 - sigmaBranchPos c (1 - σ_inf) (-T) = sigmaBranchPos c σ_inf T := by
  have hσ' : 1 - σ_inf ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hσ.2, by linarith [hσ.1]⟩
  have hΔeq : (c - -T) ^ 2 + 4 * c * -T * (1 - σ_inf) = (c - T) ^ 2 + 4 * c * T * σ_inf := by ring
  have hΔ := sigmaBranch_disc_pos hc.ne' hσ T
  have hD1 := (sigmaBranchPos_denom_pos hc hσ T).ne'
  have hD2 : (c - -T) + Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf) ≠ 0 := by
    rw [← hΔeq]; exact (sigmaBranchPos_denom_pos hc hσ' (-T)).ne'
  simp only [sigmaBranchPos, hΔeq]
  set s := Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)
  have hs2 : s ^ 2 = (c - T) ^ 2 + 4 * c * T * σ_inf := Real.sq_sqrt hΔ.le
  have h1 : c - T + s ≠ 0 := hD1
  have h2 : c - -T + s ≠ 0 := hD2
  field_simp [h1, h2]
  ring_nf; rw [hs2]; ring

/-- Exact derivative formula for `sigmaBranchPos` (`102-tw-nv`, `304-tw-nv`). -/
theorem hasDerivAt_sigmaBranchPos {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (T : ℝ) :
    HasDerivAt (sigmaBranchPos c σ_inf)
      ((sigmaBranchPos c σ_inf T) ^ 2 *
        (Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf) - ((T - c) + 2 * c * σ_inf)) /
        (2 * c * σ_inf * Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf))) T := by
  let Δ : ℝ → ℝ := fun t ↦ (c - t) ^ 2 + 4 * c * t * σ_inf
  have hΔ_pos : 0 < Δ T := sigmaBranch_disc_pos hc.ne' hσ T
  have hD_pos : 0 < (c - T) + Real.sqrt (Δ T) := sigmaBranchPos_denom_pos hc hσ T
  have hsub : HasDerivAt (fun t : ℝ ↦ c - t) (-1) T :=
    ((hasDerivAt_const T c).sub (hasDerivAt_id T)).congr_deriv (by ring)
  have hΔ_deriv : HasDerivAt Δ (2 * ((T - c) + 2 * c * σ_inf)) T := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (c - t) ^ 2) (2 * (c - T) * (-1)) T :=
      (hsub.pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 4 * c * t * σ_inf) (4 * c * σ_inf) T :=
      (((hasDerivAt_id T).const_mul (4 * c)).mul_const σ_inf).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hsq_ne : Real.sqrt (Δ T) ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
  have hsqrt_deriv : HasDerivAt (fun t ↦ Real.sqrt (Δ t))
      (((T - c) + 2 * c * σ_inf) / Real.sqrt (Δ T)) T := by
    refine ((Real.hasDerivAt_sqrt hΔ_pos.ne').comp T hΔ_deriv).congr_deriv ?_
    field_simp [hsq_ne]
  have hdiv := (hasDerivAt_const T (2 * c * σ_inf)).div (hsub.add hsqrt_deriv) hD_pos.ne'
  refine hdiv.congr_deriv ?_
  simp only [sigmaBranchPos, Pi.add_apply, Δ]
  set s := Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)
  have hs_ne : s ≠ 0 := hsq_ne
  have hcσ_ne : 2 * c * σ_inf ≠ 0 := (mul_pos (mul_pos zero_lt_two hc) hσ.1).ne'
  have hD_ne : c - T + s ≠ 0 := hD_pos.ne'
  field_simp [hs_ne, hcσ_ne, hD_ne]; ring

/-- Strict positivity of the derivative of `sigmaBranchPos`. -/
theorem deriv_sigmaBranchPos_pos {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    0 < deriv (sigmaBranchPos c σ_inf) T := by
  rw [(hasDerivAt_sigmaBranchPos hc hσ T).deriv]
  have hΔ := sigmaBranch_disc_pos hc.ne' hσ T
  have hmem := sigmaBranchPos_mem_Ioo hc hσ T
  have hnum : 0 < Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf) - ((T - c) + 2 * c * σ_inf) := by
    linarith [(abs_lt.mp (abs_lt_sqrt_sigmaBranch_disc hc.ne' hσ T)).2]
  exact div_pos (mul_pos (sq_pos_of_pos hmem.1) hnum)
    (mul_pos (mul_pos (mul_pos zero_lt_two hc) hσ.1) (Real.sqrt_pos.mpr hΔ))

/-- Strict monotonicity of `sigmaBranchPos` in $T$. -/
theorem strictMono_sigmaBranchPos {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    StrictMono (sigmaBranchPos c σ_inf) :=
  strictMono_of_deriv_pos (deriv_sigmaBranchPos_pos hc hσ)

/-- Global continuity of `sigmaBranchPos` in $T$. -/
theorem continuous_sigmaBranchPos {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    Continuous (sigmaBranchPos c σ_inf) :=
  continuous_iff_continuousAt.mpr fun T ↦ (hasDerivAt_sigmaBranchPos hc hσ T).continuousAt

/-- Derivative of `sigmaBranchPos` at $T = 0$: $\sigma_c'(0) = g(\sigma_\infty) / c$. -/
theorem deriv_sigmaBranchPos_zero {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    deriv (sigmaBranchPos c σ_inf) 0 = logisticFlux σ_inf / c := by
  rw [(hasDerivAt_sigmaBranchPos hc hσ 0).deriv, sigmaBranchPos_zero hc]
  simp only [sub_zero, mul_zero, zero_mul, add_zero, zero_sub, Real.sqrt_sq hc.le,
    logisticFlux_apply]
  field_simp [hc.ne', hσ.1.ne']; ring

/-- Limit $\lim_{T \to -\infty} \sigma_c(T) = 0$ for $c > 0$. -/
theorem tendsto_sigmaBranchPos_atBot {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    Tendsto (sigmaBranchPos c σ_inf) atBot (𝓝 0) := by
  have hsub : Tendsto (fun T : ℝ ↦ c - T) atBot atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ (eventually_lt_atBot (c - b)).mono fun T hT ↦ by linarith
  have hdom : Tendsto (fun T : ℝ ↦ 2 * c * σ_inf / (c - T)) atBot (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsub)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun T ↦ (sigmaBranchPos_mem_Ioo hc hσ T).1.le) ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with T hT
  exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hc.le) hσ.1.le)
    (by linarith) (le_add_of_nonneg_right (Real.sqrt_nonneg _))

/-- Limit $\lim_{T \to +\infty} \sigma_c(T) = 1$ for $c > 0$. -/
theorem tendsto_sigmaBranchPos_atTop {c σ_inf : ℝ} (hc : 0 < c) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    Tendsto (sigmaBranchPos c σ_inf) atTop (𝓝 1) := by
  have hσ' : 1 - σ_inf ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hσ.2, by linarith [hσ.1]⟩
  have hlim : Tendsto (fun T ↦ 1 - sigmaBranchPos c (1 - σ_inf) (-T)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_sigmaBranchPos_atBot hc hσ').comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at hlim
  exact hlim.congr fun T ↦ sigmaBranchPos_symm hc hσ T

/-- Equivalent quadratic-root formula for `sigmaBranchNeg` when $T \ne 0$
(`203-tw-nv`, `403-tw-nv`). -/
theorem sigmaBranchNeg_eq_quad {c σ_inf T : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hT : T ≠ 0) :
    sigmaBranchNeg c σ_inf T =
      ((T - c) - Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)) / (2 * T) := by
  rw [sigmaBranchNeg_eq_sigmaBranchPos,
    sigmaBranchPos_eq_quad (neg_pos.mpr hc) hσ (neg_ne_zero.mpr hT)]
  have hΔ : (-c - -T) ^ 2 + 4 * -c * -T * σ_inf = (c - T) ^ 2 + 4 * c * T * σ_inf := by ring
  rw [hΔ]; field_simp [hT]; ring

/-- Value of `sigmaBranchNeg` at $T = 0$: $\sigma_c(0) = \sigma_\infty$. -/
theorem sigmaBranchNeg_zero {c σ_inf : ℝ} (hc : c < 0) : sigmaBranchNeg c σ_inf 0 = σ_inf := by
  rw [sigmaBranchNeg_eq_sigmaBranchPos, neg_zero]; exact sigmaBranchPos_zero (neg_pos.mpr hc)

/-- Constant-flux quadratic identity satisfied by `sigmaBranchNeg` for all $T \in \mathbb{R}$. -/
theorem sigmaBranchNeg_flux_eq {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    -c * sigmaBranchNeg c σ_inf T + logisticFlux (sigmaBranchNeg c σ_inf T) * T = -c * σ_inf := by
  rw [sigmaBranchNeg_eq_sigmaBranchPos]
  linarith [sigmaBranchPos_flux_eq (neg_pos.mpr hc) hσ (-T)]

/-- Range containment $\sigma_c(T) \in (0, 1)$ for `sigmaBranchNeg`. -/
theorem sigmaBranchNeg_mem_Ioo {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    sigmaBranchNeg c σ_inf T ∈ Ioo (0 : ℝ) 1 := by
  rw [sigmaBranchNeg_eq_sigmaBranchPos]; exact sigmaBranchPos_mem_Ioo (neg_pos.mpr hc) hσ (-T)

/-- For $c < 0$ and $T < 0$, $\sigma_\infty < \sigma_c(T)$. -/
theorem sigmaBranchNeg_gt_of_neg {c σ_inf T : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hT : T < 0) : σ_inf < sigmaBranchNeg c σ_inf T := by
  rw [sigmaBranchNeg_eq_sigmaBranchPos]
  exact sigmaBranchPos_gt_of_pos (neg_pos.mpr hc) hσ (neg_pos.mpr hT)

/-- For $c < 0$ and $T > 0$, $\sigma_c(T) < \sigma_\infty$. -/
theorem sigmaBranchNeg_lt_of_pos {c σ_inf T : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (hT : 0 < T) : sigmaBranchNeg c σ_inf T < σ_inf := by
  rw [sigmaBranchNeg_eq_sigmaBranchPos]
  exact sigmaBranchPos_lt_of_neg (neg_pos.mpr hc) hσ (neg_neg_of_pos hT)

/-- Saturation symmetry $1 - \sigma_c(1 - \sigma_\infty, -T) = \sigma_c(\sigma_\infty, T)$
for `sigmaBranchNeg`. -/
theorem sigmaBranchNeg_symm {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    1 - sigmaBranchNeg c (1 - σ_inf) (-T) = sigmaBranchNeg c σ_inf T := by
  simpa only [sigmaBranchNeg_eq_sigmaBranchPos, neg_neg] using
    sigmaBranchPos_symm (neg_pos.mpr hc) hσ (-T)

/-- Exact derivative formula for `sigmaBranchNeg` (`204-tw-nv`, `404-tw-nv`). -/
theorem hasDerivAt_sigmaBranchNeg {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1)
    (T : ℝ) :
    HasDerivAt (sigmaBranchNeg c σ_inf)
      ((sigmaBranchNeg c σ_inf T) ^ 2 *
        (Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf) + ((T - c) + 2 * c * σ_inf)) /
        (2 * c * σ_inf * Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf))) T := by
  rw [sigmaBranchNeg_eq_comp]
  refine ((hasDerivAt_sigmaBranchPos (neg_pos.mpr hc) hσ (-T)).comp T
    (hasDerivAt_neg T)).congr_deriv ?_
  have hΔ : (-c - -T) ^ 2 + 4 * -c * -T * σ_inf = (c - T) ^ 2 + 4 * c * T * σ_inf := by ring
  rw [hΔ]
  set s := Real.sqrt ((c - T) ^ 2 + 4 * c * T * σ_inf)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (sigmaBranch_disc_pos hc.ne hσ T)).ne'
  simp only [Function.comp_apply]
  field_simp [hs_ne, hc.ne, hσ.1.ne']; ring

/-- Strict negativity of the derivative of `sigmaBranchNeg`. -/
theorem deriv_sigmaBranchNeg_neg {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) (T : ℝ) :
    deriv (sigmaBranchNeg c σ_inf) T < 0 := by
  have hcomp := (hasDerivAt_sigmaBranchPos (neg_pos.mpr hc) hσ (-T)).comp T (hasDerivAt_neg T)
  rw [sigmaBranchNeg_eq_comp, hcomp.deriv]
  have hpos := deriv_sigmaBranchPos_pos (neg_pos.mpr hc) hσ (-T)
  rw [(hasDerivAt_sigmaBranchPos (neg_pos.mpr hc) hσ (-T)).deriv] at hpos
  linarith

/-- Derivative of `sigmaBranchNeg` at $T = 0$: $\sigma_c'(0) = g(\sigma_\infty) / c$. -/
theorem deriv_sigmaBranchNeg_zero {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    deriv (sigmaBranchNeg c σ_inf) 0 = logisticFlux σ_inf / c := by
  have hcomp := (hasDerivAt_sigmaBranchPos (neg_pos.mpr hc) hσ (-0)).comp 0 (hasDerivAt_neg 0)
  rw [sigmaBranchNeg_eq_comp, hcomp.deriv]
  have h0 := deriv_sigmaBranchPos_zero (neg_pos.mpr hc) hσ
  rw [(hasDerivAt_sigmaBranchPos (neg_pos.mpr hc) hσ 0).deriv] at h0
  rw [neg_zero, mul_neg_one, h0, div_neg, neg_neg]

/-- Strict antitonicity of `sigmaBranchNeg` in $T$. -/
theorem strictAnti_sigmaBranchNeg {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    StrictAnti (sigmaBranchNeg c σ_inf) := fun _ _ hab ↦ by
  simp only [sigmaBranchNeg_eq_sigmaBranchPos]
  exact strictMono_sigmaBranchPos (neg_pos.mpr hc) hσ (neg_lt_neg hab)

/-- Global continuity of `sigmaBranchNeg` in $T$. -/
theorem continuous_sigmaBranchNeg {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    Continuous (sigmaBranchNeg c σ_inf) := by
  rw [sigmaBranchNeg_eq_comp]
  exact (continuous_sigmaBranchPos (neg_pos.mpr hc) hσ).comp continuous_neg

/-- Limit $\lim_{T \to +\infty} \sigma_c(T) = 0$ for $c < 0$. -/
theorem tendsto_sigmaBranchNeg_atTop {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    Tendsto (sigmaBranchNeg c σ_inf) atTop (𝓝 0) := by
  rw [sigmaBranchNeg_eq_comp]
  exact (tendsto_sigmaBranchPos_atBot (neg_pos.mpr hc) hσ).comp tendsto_neg_atTop_atBot

/-- Limit $\lim_{T \to -\infty} \sigma_c(T) = 1$ for $c < 0$. -/
theorem tendsto_sigmaBranchNeg_atBot {c σ_inf : ℝ} (hc : c < 0) (hσ : σ_inf ∈ Ioo (0 : ℝ) 1) :
    Tendsto (sigmaBranchNeg c σ_inf) atBot (𝓝 1) := by
  rw [sigmaBranchNeg_eq_comp]
  exact (tendsto_sigmaBranchPos_atTop (neg_pos.mpr hc) hσ).comp tendsto_neg_atBot_atTop

/-! ### Shared calculus and ODE helpers -/

private lemma hasDerivAt_sq (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

private lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hcont : ContinuousOn f s)
    (hd : ∀ t ∈ interior s, HasDerivAt f (f' t) t)
    (hge : ∀ t ∈ interior s, 0 ≤ f' t) : MonotoneOn f s :=
  monotoneOn_of_deriv_nonneg hs hcont
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t ht).deriv]; exact hge t ht)

private lemma antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hcont : ContinuousOn f s)
    (hd : ∀ t ∈ interior s, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ interior s, f' t ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_deriv_nonpos hs hcont
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t ht).deriv]; exact hle t ht)

private lemma locallyLipschitzOn_sqrt_Ioi : LocallyLipschitzOn (Ioi (0 : ℝ)) Real.sqrt := by
  intro y₀ hy₀
  have hy₀' : 0 < y₀ := hy₀
  have hhalf : 0 < y₀ / 2 := half_pos hy₀'
  have hsq : 0 < Real.sqrt (y₀ / 2) := Real.sqrt_pos.mpr hhalf
  let K : ℝ≥0 := ⟨1 / (2 * Real.sqrt (y₀ / 2)), by positivity⟩
  refine ⟨K, Ioi (y₀ / 2), nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (half_lt_self hy₀')),
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  have hsum : 2 * Real.sqrt (y₀ / 2) ≤ Real.sqrt a + Real.sqrt b := by
    linarith [Real.sqrt_le_sqrt (le_of_lt ha), Real.sqrt_le_sqrt (le_of_lt hb)]
  have hdiff : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    nlinarith [Real.sq_sqrt (hhalf.le.trans (le_of_lt ha)),
      Real.sq_sqrt (hhalf.le.trans (le_of_lt hb))]
  have habs : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_pos (by linarith : 0 < Real.sqrt a + Real.sqrt b), ← abs_mul, hdiff]
  rw [Real.dist_eq, Real.dist_eq, show (K : ℝ) = 1 / (2 * Real.sqrt (y₀ / 2)) from rfl,
    one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq habs

private lemma locallyLipschitzOn_odeVec {g : ℝ → ℝ} (hg : LocallyLipschitzOn (Ioi 0) g) :
    LocallyLipschitzOn {p : ℝ × ℝ | 0 < p.2}
      (fun p ↦ ((1 : ℝ), 2 * (p.1 + g (Real.sqrt p.2)))) := by
  have hg_sqrt : LocallyLipschitzOn (Ioi (0 : ℝ)) (fun y ↦ g (Real.sqrt y)) := by
    intro y₀ hy₀
    have hsq₀ : 0 < Real.sqrt y₀ := Real.sqrt_pos.mpr hy₀
    obtain ⟨Kg, tg, htg, hglip⟩ := hg hsq₀
    rw [isOpen_Ioi.nhdsWithin_eq hsq₀] at htg
    obtain ⟨Ks, ts, hts, hslip⟩ := locallyLipschitzOn_sqrt_Ioi hy₀
    rw [isOpen_Ioi.nhdsWithin_eq hy₀] at hts
    have hpre := Real.continuous_sqrt.continuousAt.preimage_mem_nhds htg
    refine ⟨Kg * Ks, ts ∩ Real.sqrt ⁻¹' tg, nhdsWithin_le_nhds (Filter.inter_mem hts hpre),
      (hglip.mono (image_preimage_subset _ _)).comp (hslip.mono inter_subset_left)
        fun _ hx ↦ mem_image_of_mem Real.sqrt hx.2⟩
  intro p₀ hp₀
  obtain ⟨K, s, hs, hlip⟩ := hg_sqrt hp₀
  rw [isOpen_Ioi.nhdsWithin_eq hp₀] at hs
  refine ⟨2 + 2 * K, univ ×ˢ s, nhdsWithin_le_nhds (prod_mem_nhds univ_mem hs),
    LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
  have hlip' : |g (Real.sqrt p.2) - g (Real.sqrt q.2)| ≤ (K : ℝ) * |p.2 - q.2| := by
    simpa only [Real.dist_eq] using hlip.dist_le_mul p.2 hp.2 q.2 hq.2
  have h1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have htri : |2 * (p.1 + g (Real.sqrt p.2)) - 2 * (q.1 + g (Real.sqrt q.2))| ≤
      2 * |p.1 - q.1| + 2 * |g (Real.sqrt p.2) - g (Real.sqrt q.2)| := by
    calc |2 * (p.1 + g (Real.sqrt p.2)) - 2 * (q.1 + g (Real.sqrt q.2))|
        = |2 * (p.1 - q.1) + 2 * (g (Real.sqrt p.2) - g (Real.sqrt q.2))| := by ring_nf
      _ ≤ |2 * (p.1 - q.1)| + |2 * (g (Real.sqrt p.2) - g (Real.sqrt q.2))| := abs_add_le _ _
      _ = 2 * |p.1 - q.1| + 2 * |g (Real.sqrt p.2) - g (Real.sqrt q.2)| := by
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
  push_cast; nlinarith [NNReal.coe_nonneg K]

private lemma fst_eq_id_of_isForwardODESolIco {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {ε T : ℝ}
    {p : ℝ → ℝ × ℝ} (hp : ODE.IsForwardODESolIco (fun z ↦ ((1 : ℝ), f z)) Ω (0, ε) T p) :
    ∀ t ∈ Ico 0 T, (p t).1 = t := by
  let h : ℝ → ℝ := fun t ↦ (p t).1 - t
  have hcont : ContinuousOn h (Ico 0 T) :=
    (continuous_fst.comp_continuousOn hp.continuousOn).sub continuousOn_id
  have hd : ∀ t ∈ interior (Ico 0 T), HasDerivAt h 0 t := fun t ht ↦ by
    rw [interior_Ico] at ht
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p t)).comp_hasDerivAt t
      (hp.hasDerivAt ht)
    exact (h1.sub (hasDerivAt_id t)).congr_deriv (sub_self 1)
  have hmono := monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 T) hcont hd (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivAt_nonpos (convex_Ico 0 T) hcont hd (fun _ _ ↦ le_rfl)
  intro t ht
  have h0 : h 0 = 0 := by simp [h, hp.apply_zero]
  linarith [hmono ⟨le_rfl, hp.pos⟩ ht ht.1, hanti ⟨le_rfl, hp.pos⟩ ht ht.1, h0]

private lemma fst_eq_id_of_isGlobalForwardODESol {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {ε : ℝ}
    {p : ℝ → ℝ × ℝ} (hp : ODE.IsGlobalForwardODESol (fun z ↦ ((1 : ℝ), f z)) Ω (0, ε) p) :
    ∀ t ≥ 0, (p t).1 = t := fun t ht ↦
  fst_eq_id_of_isForwardODESolIco (hp.restrict_Ico (by linarith : 0 < t + 1)) t ⟨ht, by linarith⟩

private lemma snd_hasDerivAt_of_isForwardODESolIco {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {ε T : ℝ}
    {p : ℝ → ℝ × ℝ} (hp : ODE.IsForwardODESolIco (fun z ↦ ((1 : ℝ), f z)) Ω (0, ε) T p)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt (fun s ↦ (p s).2) (f (t, (p t).2)) t := by
  have h1 : HasDerivAt (fun s ↦ (p s).2) (f (p t)) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p t)).comp_hasDerivAt t (hp.hasDerivAt ht)
  have hp_eq : p t = (t, (p t).2) :=
    Prod.ext (fst_eq_id_of_isForwardODESolIco hp t (Ioo_subset_Ico_self ht)) rfl
  rwa [hp_eq] at h1

private lemma snd_hasDerivAt_of_isGlobalForwardODESol {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {ε : ℝ}
    {p : ℝ → ℝ × ℝ} (hp : ODE.IsGlobalForwardODESol (fun z ↦ ((1 : ℝ), f z)) Ω (0, ε) p)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s ↦ (p s).2) (f (t, (p t).2)) t :=
  snd_hasDerivAt_of_isForwardODESolIco (hp.restrict_Ico (by linarith : 0 < t + 1)) ⟨ht, by linarith⟩

private lemma eq_zero_of_eq_at_of_isGlobalForwardODESol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {Ω : Set E} {x₀ y₀ : E} {x y : ℝ → E}
    (hv : LocallyLipschitzOn Ω v)
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) (hy : ODE.IsGlobalForwardODESol v Ω y₀ y)
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (heq : x r₁ = y r₁) : x₀ = y₀ := by
  have hv_neg : LocallyLipschitzOn Ω (fun z ↦ -v z) := fun z hz ↦ by
    obtain ⟨K, s, hs, hlip⟩ := hv hz
    exact ⟨K, s, hs, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      simpa only [dist_neg_neg] using hlip.dist_le_mul a ha b hb⟩
  have hmaps : MapsTo (fun s : ℝ ↦ r₁ - s) (Icc 0 r₁) (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs.2
  have hrev : ∀ t ∈ Icc 0 r₁, HasDerivWithinAt (fun s : ℝ ↦ r₁ - s) (-1) (Icc 0 r₁) t :=
    fun t _ ↦
      (((hasDerivAt_const t r₁).sub (hasDerivAt_id t)).congr_deriv (by ring)).hasDerivWithinAt
  have hqx : ODE.IsLocalForwardODESol (fun z ↦ -v z) Ω (x r₁) r₁ (fun t ↦ x (r₁ - t)) :=
    ⟨hr₁, by simp, fun _ ht ↦ hx.mem_domain (hmaps ht), fun t ht ↦ by
      simpa only [neg_one_smul, Function.comp_def] using
        (hx.hasDerivWithinAt (hmaps ht)).scomp t (hrev t ht) hmaps⟩
  have hqy : ODE.IsLocalForwardODESol (fun z ↦ -v z) Ω (x r₁) r₁ (fun t ↦ y (r₁ - t)) :=
    ⟨hr₁, by simp [heq], fun _ ht ↦ hy.mem_domain (hmaps ht), fun t ht ↦ by
      simpa only [neg_one_smul, Function.comp_def] using
        (hy.hasDerivWithinAt (hmaps ht)).scomp t (hrev t ht) hmaps⟩
  have hsame := ODE.eqOn_Icc_of_locallyLipschitzOn hv_neg hqx hqy ⟨hr₁, le_rfl⟩
  simpa only [sub_self, hx.apply_zero, hy.apply_zero] using hsame

private lemma strictMono_snd_of_isGlobalForwardODESol {f : ℝ × ℝ → ℝ}
    {ε₁ ε₂ : ℝ} {p₁ p₂ : ℝ → ℝ × ℝ}
    (hv : LocallyLipschitzOn {p : ℝ × ℝ | 0 < p.2} (fun z ↦ ((1 : ℝ), f z)))
    (hp₁ : ODE.IsGlobalForwardODESol (fun z ↦ ((1 : ℝ), f z)) {p | 0 < p.2} (0, ε₁) p₁)
    (hp₂ : ODE.IsGlobalForwardODESol (fun z ↦ ((1 : ℝ), f z)) {p | 0 < p.2} (0, ε₂) p₂)
    (hε : ε₁ < ε₂) : ∀ r ≥ 0, (p₁ r).2 < (p₂ r).2 := by
  intro r hr
  by_contra hle
  let d : ℝ → ℝ := fun t ↦ (p₂ t).2 - (p₁ t).2
  have hd_cont : ContinuousOn d (Icc 0 r) :=
    (continuous_snd.comp_continuousOn (hp₂.continuousOn.mono Icc_subset_Ici_self)).sub
      (continuous_snd.comp_continuousOn (hp₁.continuousOn.mono Icc_subset_Ici_self))
  obtain ⟨r₁, hr₁, hr₁0⟩ := intermediate_value_Icc' hr hd_cont
    ⟨sub_nonpos.mpr (not_lt.mp hle), by simp [d, hp₁.apply_zero, hp₂.apply_zero, hε.le]⟩
  have hfst := (fst_eq_id_of_isGlobalForwardODESol hp₁ r₁ hr₁.1).trans
    (fst_eq_id_of_isGlobalForwardODESol hp₂ r₁ hr₁.1).symm
  have h0eq := eq_zero_of_eq_at_of_isGlobalForwardODESol hv hp₁ hp₂ hr₁.1
    (Prod.ext hfst (by linarith [hr₁0]))
  linarith [congrArg Prod.snd h0eq]

private lemma exists_lt_of_hasDerivAt_pos {d : ℝ → ℝ} {D r₁ : ℝ}
    (hr₁ : 0 < r₁) (hd : HasDerivAt d D r₁) (hD : 0 < D) :
    ∃ s ∈ Ioo 0 r₁, d s < d r₁ := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono r₁ (fun _ hs ↦ ne_of_lt hs : Iio r₁ ⊆ {r₁}ᶜ))
  have hev : ∀ᶠ s in 𝓝[<] r₁, s ∈ Ioo 0 r₁ ∧ 0 < slope d r₁ s :=
    Filter.inter_mem (Ioo_mem_nhdsLT hr₁) (hslope.eventually (Ioi_mem_nhds hD))
  obtain ⟨s, hsI, hspos⟩ := hev.exists
  rw [slope_def_field] at hspos
  have hsub : s - r₁ < 0 := sub_neg.mpr hsI.2
  have := mul_neg_of_pos_of_neg hspos hsub
  rw [div_mul_cancel₀ _ hsub.ne] at this
  exact ⟨s, hsI, by linarith⟩

/-- Dominated-convergence passage from approximate solutions $y_n'(r) = 2(r + g(\sqrt{y_n(r)}))$
with $y_n(0) = \varepsilon_n \to 0$ to the limit integral equation and FTC derivatives of $y_0$. -/
private lemma hasDeriv_of_approx_sqrtODE {g : ℝ → ℝ} {y : ℕ → ℝ → ℝ} {y₀ : ℝ → ℝ} {ε : ℕ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_bound : ∀ u ≥ 0, |g u| ≤ 1)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hy0 : ∀ n, y n 0 = ε n) (hy_cont : ∀ n, ContinuousOn (y n) (Ici 0))
    (hy_deriv : ∀ n, ∀ r > 0, HasDerivAt (y n) (2 * (r + g (Real.sqrt (y n r)))) r)
    (hy₀_cont : ContinuousOn y₀ (Ici 0))
    (hy_lim : ∀ r ≥ 0, Tendsto (fun n ↦ y n r) atTop (𝓝 (y₀ r))) :
    (∀ r > 0, HasDerivAt y₀ (2 * (r + g (Real.sqrt (y₀ r)))) r) ∧
    HasDerivWithinAt y₀ (2 * g (Real.sqrt (y₀ 0))) (Ici 0) 0 := by
  let F : ℝ → ℝ := fun s ↦ 2 * (s + g (Real.sqrt (y₀ s)))
  have hF_cont : ContinuousOn F (Ici 0) :=
    continuousOn_const.mul (continuousOn_id.add
      (hg_cont.comp (Real.continuous_sqrt.comp_continuousOn hy₀_cont) fun _ _ ↦ Real.sqrt_nonneg _))
  have hy₀_int : ∀ r ≥ 0, y₀ r = ∫ s in (0 : ℝ)..r, F s := by
    intro r hr
    have hcf : ∀ n : ℕ, ContinuousOn (fun s ↦ 2 * (s + g (Real.sqrt (y n s)))) [[(0 : ℝ), r]] :=
      fun n ↦ by
        rw [uIcc_of_le hr]
        exact continuousOn_const.mul (continuousOn_id.add
          (hg_cont.comp (Real.continuous_sqrt.comp_continuousOn
            ((hy_cont n).mono Icc_subset_Ici_self)) fun _ _ ↦ Real.sqrt_nonneg _))
    have hy_int : ∀ n : ℕ, y n r - ε n =
        ∫ s in (0 : ℝ)..r, 2 * (s + g (Real.sqrt (y n s))) := fun n ↦ by
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
        ((hy_cont n).mono Icc_subset_Ici_self) (fun s hs ↦ hy_deriv n s hs.1)
        (hcf n).intervalIntegrable
      rw [hy0] at heq; exact heq.symm
    have hlhs : Tendsto (fun n ↦ y n r - ε n) atTop (𝓝 (y₀ r)) := by
      simpa using (hy_lim r hr).sub hε_lim
    have hrhs : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..r, 2 * (s + g (Real.sqrt (y n s))))
        atTop (𝓝 (∫ s in (0 : ℝ)..r, F s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ 2 * (r + 1)) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun n ↦
          ((hcf n).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · refine Eventually.of_forall fun n ↦ ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le hr] at hs
        have hgb := abs_le.mp (hg_bound (Real.sqrt (y n s)) (Real.sqrt_nonneg _))
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2, hgb.1, hgb.2]
      · refine ae_of_all _ fun s hs ↦ ?_
        rw [uIoc_of_le hr] at hs
        have hsq := (Real.continuous_sqrt.tendsto _).comp (hy_lim s hs.1.le)
        have hg_lim := (hg_cont _ (Real.sqrt_nonneg _)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq
            (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _))
        exact tendsto_const_nhds.mul (tendsto_const_nhds.add hg_lim)
    exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hy_int n).symm)
  have hInt : ∀ r ≥ 0, IntervalIntegrable F volume 0 r := fun r hr ↦
    (hF_cont.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)).intervalIntegrable
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi
      (hF_cont.mono Ioi_subset_Ici_self) r hr
    exact (intervalIntegral.integral_hasDerivAt_right (hInt r hr.le) hmeas
      (hF_cont.continuousAt (Ici_mem_nhds hr))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ici_mem_nhds hr) fun s hs ↦ hy₀_int s hs)
  · have hmeas := (hF_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
      (μ := volume) measurableSet_Ioi 0
    have hd := intervalIntegral.integral_hasDerivWithinAt_right (a := (0 : ℝ)) (b := (0 : ℝ))
      (s := Ici 0) (t := Ioi 0) (hInt 0 le_rfl) hmeas
      ((hF_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)
    simpa only [F, zero_add] using hd.congr (fun s hs ↦ hy₀_int s hs) (hy₀_int 0 le_rfl)

/-! ### Part 2: Damped integral curve existence and uniqueness (`101-tw-nv`, `305-tw-nv`) -/

/-- Lower cone slope $\lambda_* = \frac{-(B+1) + \sqrt{(B+1)^2 + 4}}{2} \in (0, 1)$ for the
damped integral curve ODE $Y' = 2(R - \varphi(\sqrt{Y}))$. -/
noncomputable def dampedLowerSlope (B : ℝ) : ℝ :=
  (-(B + 1) + Real.sqrt ((B + 1) ^ 2 + 4)) / 2

/-- Definitional expansion of `dampedLowerSlope`. -/
theorem dampedLowerSlope_def (B : ℝ) :
    dampedLowerSlope B = (-(B + 1) + Real.sqrt ((B + 1) ^ 2 + 4)) / 2 := rfl

/-- Positivity of `dampedLowerSlope B` for $B > 0$. -/
theorem dampedLowerSlope_pos {B : ℝ} (hB : 0 < B) : 0 < dampedLowerSlope B := by
  rw [dampedLowerSlope]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (B + 1) ^ 2 + 4),
    Real.sqrt_nonneg ((B + 1) ^ 2 + 4)]

/-- Quadratic identity $\lambda_*^2 + (B + 1)\lambda_* = 1$ for `dampedLowerSlope B`. -/
theorem dampedLowerSlope_sq_add (B : ℝ) :
    dampedLowerSlope B ^ 2 + (B + 1) * dampedLowerSlope B = 1 := by
  rw [dampedLowerSlope]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (B + 1) ^ 2 + 4)]

/-- Upper bound `dampedLowerSlope B < 1` for $B > 0$. -/
theorem dampedLowerSlope_lt_one {B : ℝ} (hB : 0 < B) : dampedLowerSlope B < 1 := by
  nlinarith [dampedLowerSlope_pos hB, dampedLowerSlope_sq_add B]

private lemma locallyLipschitzOn_odeVec_sub {φ : ℝ → ℝ} (hφ : LocallyLipschitzOn (Ioi 0) φ) :
    LocallyLipschitzOn {p : ℝ × ℝ | 0 < p.2}
      (fun p ↦ ((1 : ℝ), 2 * (p.1 - φ (Real.sqrt p.2)))) := by
  have hneg : LocallyLipschitzOn (Ioi (0 : ℝ)) (fun u ↦ -φ u) := fun u hu ↦ by
    obtain ⟨K, s, hs, hlip⟩ := hφ hu
    exact ⟨K, s, hs, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      simpa only [dist_neg_neg] using hlip.dist_le_mul a ha b hb⟩
  simpa only [sub_eq_add_neg] using locallyLipschitzOn_odeVec hneg

private lemma exists_global_damped_approx {φ : ℝ → ℝ} {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hφ_lip : LocallyLipschitzOn (Ioi 0) φ)
    (hφ_bound : ∀ u ≥ 0, 0 ≤ φ u ∧ φ u ≤ B * u ∧ φ u ≤ 1) :
    ∃ p : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (fun z ↦ ((1 : ℝ), 2 * (z.1 - φ (Real.sqrt z.2))))
        {z : ℝ × ℝ | 0 < z.2} (0, ε) p := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_lt continuous_const continuous_snd)
      (locallyLipschitzOn_odeVec_sub hφ_lip) (show (0, ε) ∈ {z : ℝ × ℝ | 0 < z.2} from hε) with
    ⟨p, hp, _⟩ | ⟨T_max, hT_pos, p, _, hp, _, hexit⟩
  · exact ⟨p, hp⟩
  · exfalso
    let y : ℝ → ℝ := fun t ↦ (p t).2
    have hfst := fst_eq_id_of_isForwardODESolIco hp
    have hy0 : y 0 = ε := by simp [y, hp.apply_zero]
    have hy_pos : ∀ t ∈ Ico 0 T_max, 0 < y t := fun t ht ↦ hp.mem_domain ht
    have hy_cont : ContinuousOn y (Ico 0 T_max) := continuous_snd.comp_continuousOn hp.continuousOn
    have hy_deriv : ∀ t ∈ Ioo 0 T_max, HasDerivAt y (2 * (t - φ (Real.sqrt (y t)))) t :=
      fun _ ht ↦ snd_hasDerivAt_of_isForwardODESolIco hp ht
    have hy_upper : ∀ t ∈ Ico 0 T_max, y t ≤ T_max ^ 2 + ε := by
      have hanti : AntitoneOn (fun t ↦ y t - t ^ 2) (Ico 0 T_max) :=
        antitoneOn_of_hasDerivAt_nonpos (convex_Ico 0 T_max)
          (hy_cont.sub (continuous_pow 2).continuousOn)
          (fun t ht ↦ by rw [interior_Ico] at ht; exact (hy_deriv t ht).sub (hasDerivAt_sq t))
          (fun t ht ↦ by
            rw [interior_Ico] at ht
            linarith [(hφ_bound (Real.sqrt (y t)) (Real.sqrt_nonneg _)).1])
      intro t ht; have hle := hanti ⟨le_rfl, hT_pos⟩ ht ht.1
      dsimp only at hle; rw [hy0] at hle; nlinarith [ht.1, ht.2]
    let r₁ : ℝ := Real.sqrt ε / (2 * B)
    have hr₁_pos : 0 < r₁ := div_pos (Real.sqrt_pos.mpr hε) (by linarith)
    let η : ℝ := min (ε / 4) ((r₁ / (2 * B)) ^ 2)
    have hη_pos : 0 < η := lt_min (by linarith) (sq_pos_of_pos (div_pos hr₁_pos (by linarith)))
    have hsqrt_mono : MonotoneOn (fun t ↦ Real.sqrt (y t) + B * t) (Ico 0 T_max) :=
      monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 T_max)
        ((Real.continuous_sqrt.comp_continuousOn hy_cont).add
          (continuous_const.mul continuous_id).continuousOn)
        (fun t ht ↦ by
          rw [interior_Ico] at ht
          exact ((Real.hasDerivAt_sqrt (hy_pos t (Ioo_subset_Ico_self ht)).ne').comp t
            (hy_deriv t ht)).add ((hasDerivAt_id t).const_mul B))
        (fun t ht ↦ by
          rw [interior_Ico] at ht
          have hu := Real.sqrt_pos.mpr (hy_pos t (Ioo_subset_Ico_self ht))
          have hφB := (hφ_bound (Real.sqrt (y t)) hu.le).2.1
          have hfrac : 1 / (2 * Real.sqrt (y t)) * (2 * (t - φ (Real.sqrt (y t)))) + B * 1 =
              (t + (B * Real.sqrt (y t) - φ (Real.sqrt (y t)))) / Real.sqrt (y t) := by
            field_simp [hu.ne']; ring
          rw [hfrac]; exact div_nonneg (by linarith [ht.1]) hu.le)
    have hy_low_A : ∀ t ∈ Ico 0 T_max, t ≤ r₁ → η ≤ y t := fun t ht htr ↦ by
      have hge := hsqrt_mono ⟨le_rfl, hT_pos⟩ ht ht.1
      simp only [hy0, mul_zero, add_zero] at hge
      have hBr : B * t ≤ Real.sqrt ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_left htr hB.le
        have h2 : B * r₁ = Real.sqrt ε / 2 := by dsimp [r₁]; field_simp [hB.ne']
        linarith
      have hu : Real.sqrt ε / 2 ≤ Real.sqrt (y t) := by linarith
      have hsq1 := pow_le_pow_left₀ (by positivity) hu 2
      rw [div_pow, Real.sq_sqrt hε.le, Real.sq_sqrt (hy_pos t ht).le] at hsq1
      exact (min_le_left _ _).trans (by norm_num at hsq1; exact hsq1)
    have hy_lower : ∀ t ∈ Ico 0 T_max, η ≤ y t := fun t₂ ht₂ ↦ by
      by_cases hle : t₂ ≤ r₁
      · exact hy_low_A t₂ ht₂ hle
      · have hgt : r₁ < t₂ := not_le.mp hle
        by_contra hlt
        have hlt' : y t₂ < η := not_le.mp hlt
        have hsub : Icc r₁ t₂ ⊆ Ico 0 T_max :=
          fun _ hs ↦ ⟨hr₁_pos.le.trans hs.1, lt_of_le_of_lt hs.2 ht₂.2⟩
        let S : Set ℝ := Icc r₁ t₂ ∩ y ⁻¹' Ici η
        have hS_ne : S.Nonempty :=
          ⟨r₁, ⟨le_rfl, hgt.le⟩, hy_low_A r₁ ⟨hr₁_pos.le, hgt.trans ht₂.2⟩ le_rfl⟩
        have hS_bdd : BddAbove S := ⟨t₂, fun _ hs ↦ hs.1.2⟩
        have hS_cl : IsClosed S :=
          (hy_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        let t₁ : ℝ := sSup S
        have ht₁_mem : t₁ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
        have ht₁_y : η ≤ y t₁ := ht₁_mem.2
        have ht₁_lt : t₁ < t₂ := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
          have : η ≤ y t₂ := heq ▸ ht₁_y; linarith
        have hmono : MonotoneOn y (Icc t₁ t₂) :=
          monotoneOn_of_hasDerivAt_nonneg (convex_Icc t₁ t₂)
            (hy_cont.mono ((Icc_subset_Icc_left ht₁_mem.1.1).trans hsub))
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              exact hy_deriv s ⟨hr₁_pos.trans (ht₁_mem.1.1.trans_lt hs.1), lt_trans hs.2 ht₂.2⟩)
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              have hys_lt : y s < η := by
                by_contra hge
                exact not_le_of_gt hs.1 (le_csSup hS_bdd
                  ⟨⟨ht₁_mem.1.1.trans (le_of_lt hs.1), le_of_lt hs.2⟩, not_lt.mp hge⟩)
              have hys_sq : Real.sqrt (y s) ≤ r₁ / (2 * B) :=
                (Real.sqrt_le_sqrt (hys_lt.le.trans (min_le_right _ _))).trans_eq
                  (Real.sqrt_sq (by positivity))
              have h1 := (hφ_bound (Real.sqrt (y s)) (Real.sqrt_nonneg _)).2.1
              have h2 := mul_le_mul_of_nonneg_left hys_sq hB.le
              have h3 : B * (r₁ / (2 * B)) = r₁ / 2 := by field_simp [hB.ne']
              linarith [ht₁_mem.1.1, hs.1])
        linarith [hmono ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le]
    obtain ⟨t₀, ht₀, hout⟩ := hexit (Icc 0 T_max ×ˢ Icc η (T_max ^ 2 + ε))
      (isCompact_Icc.prod isCompact_Icc) (fun _ hz ↦ hη_pos.trans_le hz.2.1)
    exact hout t₀ ⟨le_rfl, ht₀.2⟩
      ⟨by rw [hfst t₀ ht₀]; exact ⟨ht₀.1, ht₀.2.le⟩, hy_lower t₀ ht₀, hy_upper t₀ ht₀⟩

/-- **Existence and uniqueness of the damped integral curve through $(0, 0)$** (`101-tw-nv`,
`305-tw-nv`): given $B > 0$ and $\varphi$ monotone, continuous on $[0, \infty)$, locally Lipschitz
on $(0, \infty)$, with $\varphi(0) = 0$ and $0 \le \varphi(u) \le \min(Bu, 1)$, there is a unique
nonnegative continuous solution $y_0$ on $[0, \infty)$ of $y'(r) = 2(r - \varphi(\sqrt{y(r)}))$
with $y_0(0) = 0$; it satisfies $\lambda_*^2 r^2 \le y_0(r) \le r^2$ and right derivative
$y'_{0,+}(0) = 0$. -/
theorem existsUnique_damped_integralCurve {φ : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hφ0 : φ 0 = 0) (hφ_mono : MonotoneOn φ (Ici 0)) (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_lip : LocallyLipschitzOn (Ioi 0) φ)
    (hφ_bound : ∀ u ≥ 0, 0 ≤ φ u ∧ φ u ≤ B * u ∧ φ u ≤ 1) :
    ∃ y₀ : ℝ → ℝ,
      y₀ 0 = 0 ∧
      ContinuousOn y₀ (Ici 0) ∧
      (∀ r ≥ 0, dampedLowerSlope B ^ 2 * r ^ 2 ≤ y₀ r ∧ y₀ r ≤ r ^ 2) ∧
      (∀ r > 0, HasDerivAt y₀ (2 * (r - φ (Real.sqrt (y₀ r)))) r) ∧
      HasDerivWithinAt y₀ 0 (Ici 0) 0 ∧
      ∀ y : ℝ → ℝ, y 0 = 0 → ContinuousOn y (Ici 0) → (∀ r ≥ 0, 0 ≤ y r) →
        (∀ r > 0, HasDerivAt y (2 * (r - φ (Real.sqrt (y r)))) r) → EqOn y y₀ (Ici 0) := by
  have hv := locallyLipschitzOn_odeVec_sub hφ_lip
  choose p hp using fun ε : {ε : ℝ // 0 < ε} ↦ exists_global_damped_approx hB ε.2 hφ_lip hφ_bound
  let ya : ∀ ε : {ε : ℝ // 0 < ε}, ℝ → ℝ := fun ε r ↦ (p ε r).2
  have hya0 : ∀ ε, ya ε 0 = ε.1 := fun ε ↦ by simp [ya, (hp ε).apply_zero]
  have hya_cont : ∀ ε, ContinuousOn (ya ε) (Ici 0) :=
    fun ε ↦ continuous_snd.comp_continuousOn (hp ε).continuousOn
  have hya_deriv : ∀ ε, ∀ r > 0, HasDerivAt (ya ε) (2 * (r - φ (Real.sqrt (ya ε r)))) r :=
    fun ε _ hr ↦ snd_hasDerivAt_of_isGlobalForwardODESol (hp ε) hr
  have hya_upper : ∀ ε, ∀ r ≥ 0, ya ε r ≤ r ^ 2 + ε.1 := fun ε ↦ by
    have hanti : AntitoneOn (fun r ↦ ya ε r - r ^ 2) (Ici 0) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Ici 0)
        ((hya_cont ε).sub (continuous_pow 2).continuousOn)
        (fun r hr ↦ by rw [interior_Ici] at hr; exact (hya_deriv ε r hr).sub (hasDerivAt_sq r))
        (fun r hr ↦ by
          rw [interior_Ici] at hr
          linarith [(hφ_bound (Real.sqrt (ya ε r)) (Real.sqrt_nonneg _)).1])
    intro r hr; have hle := hanti self_mem_Ici hr hr
    dsimp only at hle; rw [hya0] at hle; linarith
  let lam : ℝ := dampedLowerSlope B
  have hlam_pos := dampedLowerSlope_pos hB
  have hlam_sq := dampedLowerSlope_sq_add B
  have hya_lower : ∀ ε, ∀ r ≥ 0, lam ^ 2 * r ^ 2 < ya ε r := fun ε r₂ hr₂ ↦ by
    by_contra hle
    let d : ℝ → ℝ := fun r ↦ ya ε r - lam ^ 2 * r ^ 2
    have hd_cont : ContinuousOn d (Icc 0 r₂) :=
      ((hya_cont ε).mono Icc_subset_Ici_self).sub
        (continuous_const.mul (continuous_pow 2)).continuousOn
    let S : Set ℝ := Icc 0 r₂ ∩ d ⁻¹' Iic 0
    have hS_ne : S.Nonempty := ⟨r₂, ⟨hr₂, le_rfl⟩, sub_nonpos.mpr (not_lt.mp hle)⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let r₁ : ℝ := sInf S
    have hr₁_mem : r₁ ∈ S :=
      (hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem hS_ne hS_bdd
    have hr₁_d : d r₁ ≤ 0 := hr₁_mem.2
    have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_mem.1.1 fun heq ↦ by
      have : ya ε 0 - lam ^ 2 * 0 ^ 2 ≤ 0 := heq ▸ hr₁_d
      rw [hya0] at this; linarith [ε.2]
    have hd_pos_lt : ∀ s ∈ Ico 0 r₁, 0 < d s := fun s hs ↦ by
      by_contra hns
      exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hr₁_mem.1.2⟩, not_lt.mp hns⟩)
    have hdr₁ : d r₁ = 0 := by
      have hlim : Tendsto d (𝓝[<] r₁) (𝓝 (d r₁)) :=
        (hd_cont r₁ hr₁_mem.1).mono_left (nhdsWithin_le_of_mem (mem_of_superset
          (Ioo_mem_nhdsLT hr₁_pos) fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans hr₁_mem.1.2⟩))
      exact le_antisymm hr₁_d (ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₁_pos)
        fun s hs ↦ (hd_pos_lt s ⟨hs.1.le, hs.2⟩).le))
    have hsqr₁ : Real.sqrt (ya ε r₁) = lam * r₁ := by
      rw [sub_eq_zero.mp hdr₁, ← mul_pow, Real.sqrt_sq (mul_pos hlam_pos hr₁_pos).le]
    have hd_deriv : HasDerivAt d (2 * (r₁ - φ (lam * r₁)) - 2 * lam ^ 2 * r₁) r₁ := by
      have h1 := hya_deriv ε r₁ hr₁_pos; rw [hsqr₁] at h1
      exact h1.sub (((hasDerivAt_sq r₁).const_mul (lam ^ 2)).congr_deriv (by ring))
    have hD_pos : 0 < 2 * (r₁ - φ (lam * r₁)) - 2 * lam ^ 2 * r₁ := by
      have hφB := (hφ_bound (lam * r₁) (mul_pos hlam_pos hr₁_pos).le).2.1
      nlinarith [mul_pos hlam_pos hr₁_pos]
    obtain ⟨s, hs, hds⟩ := exists_lt_of_hasDerivAt_pos hr₁_pos hd_deriv hD_pos
    rw [hdr₁] at hds; linarith [hd_pos_lt s ⟨hs.1.le, hs.2⟩]
  have hya_mono_contr : ∀ ε₁ ε₂ : {ε : ℝ // 0 < ε}, ε₁.1 < ε₂.1 →
      ∀ r ≥ 0, 0 < ya ε₂ r - ya ε₁ r ∧ ya ε₂ r - ya ε₁ r ≤ ε₂.1 - ε₁.1 := fun ε₁ ε₂ hε ↦ by
    have hlt := strictMono_snd_of_isGlobalForwardODESol hv (hp ε₁) (hp ε₂) hε
    have hanti : AntitoneOn (fun r ↦ ya ε₂ r - ya ε₁ r) (Ici 0) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Ici 0) ((hya_cont ε₂).sub (hya_cont ε₁))
        (fun r hr ↦ by rw [interior_Ici] at hr; exact (hya_deriv ε₂ r hr).sub (hya_deriv ε₁ r hr))
        (fun r hr ↦ by
          rw [interior_Ici] at hr
          have hle := Real.sqrt_le_sqrt (hlt r hr.le).le
          linarith [hφ_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hle])
    intro r hr
    exact ⟨sub_pos.mpr (hlt r hr), by simpa only [hya0] using hanti self_mem_Ici hr hr⟩
  let y₀ : ℝ → ℝ := fun r ↦ sInf {z : ℝ | ∃ ε : {ε : ℝ // 0 < ε}, ya ε r = z}
  have hy₀_bdd : ∀ r ≥ 0, BddBelow {z : ℝ | ∃ ε : {ε : ℝ // 0 < ε}, ya ε r = z} :=
    fun r hr ↦ ⟨lam ^ 2 * r ^ 2, by rintro _ ⟨ε, rfl⟩; exact (hya_lower ε r hr).le⟩
  have hy₀_ne : ∀ r, {z : ℝ | ∃ ε : {ε : ℝ // 0 < ε}, ya ε r = z}.Nonempty :=
    fun r ↦ ⟨ya ⟨1, zero_lt_one⟩ r, ⟨1, zero_lt_one⟩, rfl⟩
  have hy₀_approx : ∀ r ≥ 0, ∀ ε : {ε : ℝ // 0 < ε},
      0 ≤ ya ε r - y₀ r ∧ ya ε r - y₀ r ≤ ε.1 := fun r hr ε ↦ by
    refine ⟨sub_nonneg.mpr (csInf_le (hy₀_bdd r hr) ⟨ε, rfl⟩), ?_⟩
    have hle : ya ε r - ε.1 ≤ y₀ r := le_csInf (hy₀_ne r) fun _ hmem ↦ by
      rcases hmem with ⟨ε', rfl⟩
      rcases lt_trichotomy ε'.1 ε.1 with hlt | heq | hgt
      · linarith [(hya_mono_contr ε' ε hlt r hr).2, ε'.2]
      · rw [Subtype.ext heq]; linarith [ε.2]
      · linarith [(hya_mono_contr ε ε' hgt r hr).1, ε.2]
    linarith
  have hy₀_bounds : ∀ r ≥ 0, lam ^ 2 * r ^ 2 ≤ y₀ r ∧ y₀ r ≤ r ^ 2 := fun r hr ↦
    ⟨le_csInf (hy₀_ne r) (by rintro _ ⟨ε, rfl⟩; exact (hya_lower ε r hr).le),
     le_of_forall_pos_le_add fun δ hδ ↦ by
       linarith [(hy₀_approx r hr ⟨δ, hδ⟩).1, hya_upper ⟨δ, hδ⟩ r hr]⟩
  have hy₀0 : y₀ 0 = 0 := by
    have ⟨h1, h2⟩ := hy₀_bounds 0 le_rfl; simp only [sq, mul_zero] at h1 h2; linarith
  let eps : ℕ → {ε : ℝ // 0 < ε} := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have heps_lim : Tendsto (fun n : ℕ ↦ (eps n).1) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hy₀_cont : ContinuousOn y₀ (Ici 0) := by
    have hunif : TendstoUniformlyOn (fun n r ↦ ya (eps n) r) y₀ atTop (Ici 0) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [heps_lim.eventually (Iio_mem_nhds hδ)] with n hn r hr
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (hy₀_approx r hr (eps n)).1]
      exact (hy₀_approx r hr (eps n)).2.trans_lt hn
    exact hunif.continuousOn (Eventually.of_forall fun n ↦ hya_cont (eps n)).frequently
  have hy_lim : ∀ r ≥ 0, Tendsto (fun n ↦ ya (eps n) r) atTop (𝓝 (y₀ r)) := fun r hr ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add heps_lim)
      (fun n ↦ by linarith [(hy₀_approx r hr (eps n)).1])
      (fun n ↦ by linarith [(hy₀_approx r hr (eps n)).2])
  obtain ⟨hy₀_deriv, hy₀_deriv0⟩ := hasDeriv_of_approx_sqrtODE (g := fun u ↦ -φ u)
    hφ_cont.neg (fun u hu ↦ by
      rw [abs_neg, abs_of_nonneg (hφ_bound u hu).1]; exact (hφ_bound u hu).2.2)
    heps_lim (fun n ↦ hya0 (eps n)) (fun n ↦ hya_cont (eps n))
    (fun n r hr ↦ by simpa only [sub_eq_add_neg] using hya_deriv (eps n) r hr) hy₀_cont hy_lim
  refine ⟨y₀, hy₀0, hy₀_cont, hy₀_bounds,
    fun r hr ↦ by simpa only [sub_eq_add_neg] using hy₀_deriv r hr,
    by simpa only [hy₀0, Real.sqrt_zero, hφ0, neg_zero, mul_zero] using hy₀_deriv0, ?_⟩
  intro y hy0 hy_cont _ hy_deriv r hr
  have hg_anti : AntitoneOn (fun s ↦ (y s - y₀ s) ^ 2) (Ici 0) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ici 0) ((hy_cont.sub hy₀_cont).pow 2)
      (f' := fun s ↦ -4 * (y s - y₀ s) * (φ (Real.sqrt (y s)) - φ (Real.sqrt (y₀ s))))
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        have h1 := ((hy_deriv s hs).sub (by simpa only [sub_eq_add_neg] using hy₀_deriv s hs)).pow 2
        exact h1.congr_deriv (by simp only [Pi.sub_apply]; ring))
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        rcases le_total (y s) (y₀ s) with hle | hle <;>
          have := hφ_mono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hle) <;>
          nlinarith)
  have hle0 := hg_anti self_mem_Ici hr hr
  simp only [hy0, hy₀0, sub_self, zero_pow two_ne_zero] at hle0
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))

/-! ### Part 3: Anti-damped integral curve existence and uniqueness (`205-tw-nv`, `405-tw-nv`) -/

private lemma exists_global_antidamped_approx {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hφ_lip : LocallyLipschitzOn (Ioi 0) φ)
    (hφ_bound : ∀ u ≥ 0, 0 ≤ φ u ∧ φ u ≤ 1) :
    ∃ p : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (fun z ↦ ((1 : ℝ), 2 * (z.1 + φ (Real.sqrt z.2))))
        {z : ℝ × ℝ | 0 < z.2} (0, ε) p := by
  let Ω : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.2}
  rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_lt continuous_const continuous_snd)
      (locallyLipschitzOn_odeVec hφ_lip) (show (0, ε) ∈ Ω from hε) with
    ⟨p, hp, _⟩ | ⟨T_max, hT_pos, p, _, hp, _, hexit⟩
  · exact ⟨p, hp⟩
  · exfalso
    let y : ℝ → ℝ := fun t ↦ (p t).2
    have hfst := fst_eq_id_of_isForwardODESolIco hp
    have hy0 : y 0 = ε := by simp [y, hp.apply_zero]
    have hy_cont : ContinuousOn y (Ico 0 T_max) := continuous_snd.comp_continuousOn hp.continuousOn
    have hy_deriv : ∀ t ∈ Ioo 0 T_max, HasDerivAt y (2 * (t + φ (Real.sqrt (y t)))) t :=
      fun _ ht ↦ snd_hasDerivAt_of_isForwardODESolIco hp ht
    have hy_lower : ∀ t ∈ Ico 0 T_max, ε ≤ y t := by
      have hmono : MonotoneOn y (Ico 0 T_max) :=
        monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 T_max) hy_cont
          (fun t ht ↦ by rw [interior_Ico] at ht; exact hy_deriv t ht)
          (fun t ht ↦ by
            rw [interior_Ico] at ht
            linarith [ht.1, (hφ_bound (Real.sqrt (y t)) (Real.sqrt_nonneg _)).1])
      intro t ht; simpa only [hy0] using hmono ⟨le_rfl, hT_pos⟩ ht ht.1
    have hy_upper : ∀ t ∈ Ico 0 T_max, y t ≤ ε + T_max ^ 2 + 2 * T_max := by
      have hanti : AntitoneOn (fun t ↦ y t - (t ^ 2 + 2 * t)) (Ico 0 T_max) :=
        antitoneOn_of_hasDerivAt_nonpos (convex_Ico 0 T_max)
          (hy_cont.sub ((continuous_pow 2).add (continuous_const.mul continuous_id)).continuousOn)
          (fun t ht ↦ by
            rw [interior_Ico] at ht
            exact (hy_deriv t ht).sub ((hasDerivAt_sq t).add ((hasDerivAt_id t).const_mul 2)))
          (fun t ht ↦ by
            rw [interior_Ico] at ht
            linarith [(hφ_bound (Real.sqrt (y t)) (Real.sqrt_nonneg _)).2])
      intro t ht
      have hle := hanti ⟨le_rfl, hT_pos⟩ ht ht.1
      dsimp only at hle; rw [hy0] at hle; nlinarith [ht.1, ht.2]
    obtain ⟨t₀, ht₀, hout⟩ := hexit (Icc 0 T_max ×ˢ Icc ε (ε + T_max ^ 2 + 2 * T_max))
      (isCompact_Icc.prod isCompact_Icc) (fun _ hz ↦ hε.trans_le hz.2.1)
    exact hout t₀ ⟨le_rfl, ht₀.2⟩
      ⟨by rw [hfst t₀ ht₀]; exact ⟨ht₀.1, ht₀.2.le⟩, hy_lower t₀ ht₀, hy_upper t₀ ht₀⟩

/-- **Existence and uniqueness of the anti-damped integral curve through $(0, 0)$** (`205-tw-nv`,
`405-tw-nv`): given $B > 0$, $\varphi(u) = u\psi(u)$ on $[0, \infty)$ with $0 \le \psi(u) \le B$,
$\varphi(u) \le 1$, and $\psi$ locally Lipschitz on $[0, \infty)$, there is a unique nonnegative
continuous solution $y_0$ on $[0, \infty)$ of $y'(r) = 2(r + \varphi(\sqrt{y(r)}))$ with
$y_0(0) = 0$; it satisfies $r^2 \le y_0(r) \le (1 + B)^2 r^2$ and $y'_{0,+}(0) = 0$. -/
theorem existsUnique_antidamped_integralCurve {φ ψ : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hφ_eq : ∀ u ≥ 0, φ u = u * ψ u)
    (hψ_bound : ∀ u ≥ 0, 0 ≤ ψ u ∧ ψ u ≤ B) (hφ_le_one : ∀ u ≥ 0, φ u ≤ 1)
    (hψ_lip : LocallyLipschitzOn (Ici 0) ψ) :
    ∃ y₀ : ℝ → ℝ,
      y₀ 0 = 0 ∧
      ContinuousOn y₀ (Ici 0) ∧
      (∀ r ≥ 0, r ^ 2 ≤ y₀ r ∧ y₀ r ≤ (1 + B) ^ 2 * r ^ 2) ∧
      (∀ r > 0, HasDerivAt y₀ (2 * (r + φ (Real.sqrt (y₀ r)))) r) ∧
      HasDerivWithinAt y₀ 0 (Ici 0) 0 ∧
      ∀ y : ℝ → ℝ, y 0 = 0 → ContinuousOn y (Ici 0) → (∀ r ≥ 0, 0 ≤ y r) →
        (∀ r > 0, HasDerivAt y (2 * (r + φ (Real.sqrt (y r)))) r) → EqOn y y₀ (Ici 0) := by
  have h1B : 0 < 1 + B := by linarith
  have hφ_nonneg : ∀ u ≥ 0, 0 ≤ φ u := fun u hu ↦ by
    rw [hφ_eq u hu]; exact mul_nonneg hu (hψ_bound u hu).1
  have hφ_bound : ∀ u ≥ 0, 0 ≤ φ u ∧ φ u ≤ 1 := fun u hu ↦ ⟨hφ_nonneg u hu, hφ_le_one u hu⟩
  have hψ_cont : ContinuousOn ψ (Ici 0) := fun u hu ↦ by
    obtain ⟨_, s, hs, hlip⟩ := hψ_lip hu
    exact (hlip.continuousOn.continuousWithinAt
      (mem_of_mem_nhdsWithin hu hs)).mono_of_mem_nhdsWithin hs
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (continuousOn_id.mul hψ_cont).congr fun u hu ↦ hφ_eq u hu
  have hφ_lip : LocallyLipschitzOn (Ioi (0 : ℝ)) φ := by
    intro u₀ hu₀
    have hu₀' : 0 < u₀ := hu₀
    obtain ⟨K, t, ht, hlip⟩ := (hψ_lip.mono Ioi_subset_Ici_self) hu₀
    rw [isOpen_Ioi.nhdsWithin_eq hu₀] at ht
    let s : Set ℝ := t ∩ Ioo (u₀ / 2) (2 * u₀)
    have hs_mem : s ∈ 𝓝[Ioi (0 : ℝ)] u₀ :=
      nhdsWithin_le_nhds (Filter.inter_mem ht (Ioo_mem_nhds (half_lt_self hu₀') (by linarith)))
    let L : ℝ≥0 := ⟨B + 2 * u₀ * (K : ℝ), by positivity [hB.le, hu₀'.le, NNReal.coe_nonneg K]⟩
    refine ⟨L, s, hs_mem, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    have ha1 : u₀ / 2 < a := ha.2.1; have hb1 : u₀ / 2 < b := hb.2.1
    have hb2 : b < 2 * u₀ := hb.2.2
    have ha0 : 0 ≤ a := by linarith
    have hb0 : 0 ≤ b := by linarith
    rw [Real.dist_eq, Real.dist_eq, hφ_eq a ha0, hφ_eq b hb0]
    have hψa : |ψ a| ≤ B := by rw [abs_of_nonneg (hψ_bound a ha0).1]; exact (hψ_bound a ha0).2
    have hψdiff : |ψ a - ψ b| ≤ (K : ℝ) * |a - b| := by
      simpa only [Real.dist_eq] using hlip.dist_le_mul a ha.1 b hb.1
    have htri : |a * ψ a - b * ψ b| ≤ |a - b| * |ψ a| + |b| * |ψ a - ψ b| := by
      calc |a * ψ a - b * ψ b| = |(a - b) * ψ a + b * (ψ a - ψ b)| := by ring_nf
        _ ≤ |(a - b) * ψ a| + |b * (ψ a - ψ b)| := abs_add_le _ _
        _ = |a - b| * |ψ a| + |b| * |ψ a - ψ b| := by rw [abs_mul, abs_mul]
    have hb_abs : |b| ≤ 2 * u₀ := by rw [abs_of_nonneg hb0]; exact hb2.le
    rw [show (L : ℝ) = B + 2 * u₀ * (K : ℝ) from rfl]
    nlinarith [abs_nonneg (a - b), abs_nonneg (ψ a - ψ b), abs_nonneg b, NNReal.coe_nonneg K]
  let Ω : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.2}
  let v : ℝ × ℝ → ℝ × ℝ := fun z ↦ (1, 2 * (z.1 + φ (Real.sqrt z.2)))
  have hv : LocallyLipschitzOn Ω v := locallyLipschitzOn_odeVec hφ_lip
  choose p hp using fun ε : {ε : ℝ // 0 < ε} ↦
    exists_global_antidamped_approx ε.2 hφ_lip hφ_bound
  let ya : ∀ ε : {ε : ℝ // 0 < ε}, ℝ → ℝ := fun ε r ↦ (p ε r).2
  have hya0 : ∀ ε, ya ε 0 = ε.1 := fun ε ↦ by simp [ya, (hp ε).apply_zero]
  have hya_cont : ∀ ε, ContinuousOn (ya ε) (Ici 0) :=
    fun ε ↦ continuous_snd.comp_continuousOn (hp ε).continuousOn
  have hya_deriv : ∀ ε, ∀ r > 0, HasDerivAt (ya ε) (2 * (r + φ (Real.sqrt (ya ε r)))) r :=
    fun ε _ hr ↦ snd_hasDerivAt_of_isGlobalForwardODESol (hp ε) hr
  have hya_lip_inc : ∀ ε, ∀ R ≥ 0, ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ R →
      0 ≤ ya ε r₂ - ya ε r₁ ∧ ya ε r₂ - ya ε r₁ ≤ 2 * (R + 1) * (r₂ - r₁) := by
    intro ε R _ r₁ r₂ hr₁ hr₁₂ hr₂R
    have hsub : Icc r₁ r₂ ⊆ Ici 0 := fun _ hs ↦ hr₁.trans hs.1
    have hmono : MonotoneOn (ya ε) (Icc r₁ r₂) :=
      monotoneOn_of_hasDerivAt_nonneg (convex_Icc r₁ r₂) ((hya_cont ε).mono hsub)
        (fun s hs ↦ by rw [interior_Icc] at hs; exact hya_deriv ε s (hr₁.trans_lt hs.1))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          linarith [hr₁.trans_lt hs.1, hφ_nonneg (Real.sqrt (ya ε s)) (Real.sqrt_nonneg _)])
    have hanti : AntitoneOn (fun s ↦ ya ε s - 2 * (R + 1) * s) (Icc r₁ r₂) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Icc r₁ r₂)
        (((hya_cont ε).mono hsub).sub (continuous_const.mul continuous_id).continuousOn)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hya_deriv ε s (hr₁.trans_lt hs.1)).sub ((hasDerivAt_id s).const_mul (2 * (R + 1))))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hsr : s ≤ R := (le_of_lt hs.2).trans hr₂R
          linarith [hφ_le_one (Real.sqrt (ya ε s)) (Real.sqrt_nonneg _)])
    exact ⟨by linarith [hmono ⟨le_rfl, hr₁₂⟩ ⟨hr₁₂, le_rfl⟩ hr₁₂],
      by linarith [hanti ⟨le_rfl, hr₁₂⟩ ⟨hr₁₂, le_rfl⟩ hr₁₂]⟩
  have hya_mono_eps : ∀ ε₁ ε₂ : {ε : ℝ // 0 < ε}, ε₁.1 < ε₂.1 → ∀ r ≥ 0, ya ε₁ r < ya ε₂ r :=
    fun ε₁ ε₂ hε ↦ strictMono_snd_of_isGlobalForwardODESol hv (hp ε₁) (hp ε₂) hε
  let y₀ : ℝ → ℝ := fun r ↦ sInf {z : ℝ | ∃ ε : {ε : ℝ // 0 < ε}, ya ε r = z}
  have hy₀_bdd : ∀ r ≥ 0, BddBelow {z : ℝ | ∃ ε : {ε : ℝ // 0 < ε}, ya ε r = z} :=
    fun r hr ↦ ⟨0, by rintro _ ⟨ε, rfl⟩; exact ((hp ε).mem_domain hr).le⟩
  have hy₀_ne : ∀ r, {z : ℝ | ∃ ε : {ε : ℝ // 0 < ε}, ya ε r = z}.Nonempty :=
    fun r ↦ ⟨ya ⟨1, zero_lt_one⟩ r, ⟨1, zero_lt_one⟩, rfl⟩
  let eps : ℕ → {ε : ℝ // 0 < ε} := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have heps_lim : Tendsto (fun n : ℕ ↦ (eps n).1) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hy₀_tendsto : ∀ r ≥ 0, Tendsto (fun n ↦ ya (eps n) r) atTop (𝓝 (y₀ r)) := fun r hr ↦ by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨z, ⟨ε, rfl⟩, hzlt⟩ := exists_lt_of_csInf_lt (hy₀_ne r) (lt_add_of_pos_right (y₀ r) hδ)
    obtain ⟨N, hN⟩ := (heps_lim.eventually (Iio_mem_nhds ε.2)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle1 : y₀ r ≤ ya (eps n) r := csInf_le (hy₀_bdd r hr) ⟨eps n, rfl⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith [hya_mono_eps (eps n) ε (hN n hn) r hr]
  have hy₀0 : y₀ 0 = 0 :=
    tendsto_nhds_unique (hy₀_tendsto 0 le_rfl) (by simpa only [hya0] using heps_lim)
  have hy₀_cont : ContinuousOn y₀ (Ici 0) := by
    intro r₀ hr₀
    have hr₀' : 0 ≤ r₀ := hr₀
    rw [Metric.continuousWithinAt_iff]; intro δ hδ
    let R : ℝ := r₀ + 1; have hR : 0 ≤ R := by dsimp [R]; linarith
    let L : ℝ := 2 * (R + 1); have hL : 0 < L := by dsimp [L, R]; linarith
    have hinc_le : ∀ a b, 0 ≤ a → a ≤ b → b ≤ R → 0 ≤ y₀ b - y₀ a ∧ y₀ b - y₀ a ≤ L * (b - a) :=
      fun a b ha hab hbR ↦
        ⟨sub_nonneg.mpr (le_of_tendsto_of_tendsto (hy₀_tendsto a ha) (hy₀_tendsto b (ha.trans hab))
          (Eventually.of_forall fun n ↦ by
            linarith [(hya_lip_inc (eps n) R hR a b ha hab hbR).1])),
         le_of_tendsto ((hy₀_tendsto b (ha.trans hab)).sub (hy₀_tendsto a ha))
          (Eventually.of_forall fun n ↦ (hya_lip_inc (eps n) R hR a b ha hab hbR).2)⟩
    refine ⟨min 1 (δ / (2 * L)), lt_min zero_lt_one (div_pos hδ (by linarith)), fun r hr hdist ↦ ?_⟩
    have hr' : 0 ≤ r := hr; rw [Real.dist_eq] at hdist ⊢
    have hrR : r ≤ R := by linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).2]
    have hinc : |y₀ r - y₀ r₀| ≤ L * |r - r₀| := by
      rcases le_total r₀ r with hle | hle
      · obtain ⟨h1, h2⟩ := hinc_le r₀ r hr₀' hle hrR
        rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hle)]; exact h2
      · obtain ⟨h1, h2⟩ := hinc_le r r₀ hr' hle (by dsimp [R]; linarith)
        rw [abs_sub_comm, abs_sub_comm r r₀, abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h2
    have hmul := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hL
    have hsimp : L * (δ / (2 * L)) = δ / 2 := by field_simp [hL.ne']
    linarith
  obtain ⟨hy₀_deriv, hy₀_deriv0⟩ := hasDeriv_of_approx_sqrtODE hφ_cont
    (fun u hu ↦ by rw [abs_of_nonneg (hφ_nonneg u hu)]; exact hφ_le_one u hu)
    heps_lim (fun n ↦ hya0 (eps n)) (fun n ↦ hya_cont (eps n)) (fun n ↦ hya_deriv (eps n))
    hy₀_cont hy₀_tendsto
  have hsol_cone : ∀ y : ℝ → ℝ, y 0 = 0 → ContinuousOn y (Ici 0) →
      (∀ r > 0, HasDerivAt y (2 * (r + φ (Real.sqrt (y r)))) r) →
      (∀ r ≥ 0, r ≤ Real.sqrt (y r) ∧ Real.sqrt (y r) ≤ (1 + B) * r) ∧
      (∀ r > 0, HasDerivAt (fun s ↦ Real.sqrt (y s))
        (r / Real.sqrt (y r) + ψ (Real.sqrt (y r))) r) := by
    intro y hy0 hy_cont hy_deriv
    have hlow_y : ∀ r ≥ 0, r ^ 2 ≤ y r := by
      have hmono : MonotoneOn (fun r ↦ y r - r ^ 2) (Ici 0) :=
        monotoneOn_of_hasDerivAt_nonneg (convex_Ici 0) (hy_cont.sub (continuous_pow 2).continuousOn)
          (fun r hr ↦ by rw [interior_Ici] at hr; exact (hy_deriv r hr).sub (hasDerivAt_sq r))
          (fun r hr ↦ by
            rw [interior_Ici] at hr; linarith [hφ_nonneg (Real.sqrt (y r)) (Real.sqrt_nonneg _)])
      intro r hr; have h1 := hmono self_mem_Ici hr hr; dsimp only at h1; rw [hy0] at h1; linarith
    have hlow_u : ∀ r ≥ 0, r ≤ Real.sqrt (y r) := fun r hr ↦ by
      simpa only [Real.sqrt_sq hr] using Real.sqrt_le_sqrt (hlow_y r hr)
    have hu_deriv : ∀ r > 0, HasDerivAt (fun s ↦ Real.sqrt (y s))
        (r / Real.sqrt (y r) + ψ (Real.sqrt (y r))) r := fun r hr ↦ by
      have hypos : 0 < y r := lt_of_lt_of_le (sq_pos_of_pos hr) (hlow_y r hr.le)
      have hupos : 0 < Real.sqrt (y r) := Real.sqrt_pos.mpr hypos
      refine ((Real.hasDerivAt_sqrt hypos.ne').comp r (hy_deriv r hr)).congr_deriv ?_
      rw [hφ_eq (Real.sqrt (y r)) hupos.le]; field_simp [hupos.ne']
    have hup_u : ∀ r ≥ 0, Real.sqrt (y r) ≤ (1 + B) * r := by
      have hanti : AntitoneOn (fun r ↦ Real.sqrt (y r) - (1 + B) * r) (Ici 0) :=
        antitoneOn_of_hasDerivAt_nonpos (convex_Ici 0)
          ((Real.continuous_sqrt.comp_continuousOn hy_cont).sub
            (continuous_const.mul continuous_id).continuousOn)
          (fun r hr ↦ by
            rw [interior_Ici] at hr
            exact (hu_deriv r hr).sub ((hasDerivAt_id r).const_mul (1 + B)))
          (fun r hr ↦ by
            rw [interior_Ici] at hr
            have hu_ge := hlow_u r hr.le
            have hdiv : r / Real.sqrt (y r) ≤ 1 := (div_le_one (hr.trans_le hu_ge)).mpr hu_ge
            linarith [(hψ_bound (Real.sqrt (y r)) (Real.sqrt_nonneg _)).2])
      intro r hr; have h1 := hanti self_mem_Ici hr hr
      dsimp only at h1; rw [hy0, Real.sqrt_zero] at h1; linarith
    exact ⟨fun r hr ↦ ⟨hlow_u r hr, hup_u r hr⟩, hu_deriv⟩
  obtain ⟨hy₀_u_cone, hy₀_u_deriv⟩ := hsol_cone y₀ hy₀0 hy₀_cont hy₀_deriv
  have hy₀_nonneg : ∀ r ≥ 0, 0 ≤ y₀ r := fun r hr ↦
    le_csInf (hy₀_ne r) (by rintro _ ⟨ε, rfl⟩; exact ((hp ε).mem_domain hr).le)
  have hy₀_sq_bounds : ∀ r ≥ 0, r ^ 2 ≤ y₀ r ∧ y₀ r ≤ (1 + B) ^ 2 * r ^ 2 := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := hy₀_u_cone r hr
    have hsq1 := pow_le_pow_left₀ hr h1 2
    have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (hy₀_nonneg r hr)] at hsq1 hsq2
    exact ⟨hsq1, by linarith [mul_pow (1 + B) r 2]⟩
  refine ⟨y₀, hy₀0, hy₀_cont, hy₀_sq_bounds, hy₀_deriv,
    by simpa only [hy₀0, Real.sqrt_zero, hφ_eq 0 le_rfl, zero_mul, mul_zero] using hy₀_deriv0, ?_⟩
  intro y hy0 hy_cont hy_nonneg hy_deriv R hR
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [hy0, hy₀0]
  · obtain ⟨hy_u_cone, hy_u_deriv⟩ := hsol_cone y hy0 hy_cont hy_deriv
    let u₁ : ℝ → ℝ := fun r ↦ Real.sqrt (y r)
    let u₂ : ℝ → ℝ := fun r ↦ Real.sqrt (y₀ r)
    have hsub_K : Icc (0 : ℝ) ((1 + B) * R) ⊆ Ici 0 := fun _ hx ↦ hx.1
    obtain ⟨L, hL⟩ := (hψ_lip.mono hsub_K).exists_lipschitzOnWith_of_compact isCompact_Icc
    let k : ℝ := 1 / (1 + B) ^ 2
    have hk_pos : 0 < k := div_pos zero_lt_one (sq_pos_of_pos h1B)
    let h : ℝ → ℝ := fun r ↦ r ^ (2 * k) * Real.exp (-2 * (L : ℝ) * r) * (u₁ r - u₂ r) ^ 2
    have hh_cont : ContinuousOn h (Ioc 0 R) := by
      have h1 : ContinuousOn (fun r : ℝ ↦ r ^ (2 * k)) (Ioc 0 R) :=
        fun r hr ↦ (Real.continuousAt_rpow_const r (2 * k) (Or.inl hr.1.ne')).continuousWithinAt
      have h2 : ContinuousOn (fun r : ℝ ↦ Real.exp (-2 * (L : ℝ) * r)) (Ioc 0 R) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      exact (h1.mul h2).mul ((((Real.continuous_sqrt.comp_continuousOn hy_cont).sub
        (Real.continuous_sqrt.comp_continuousOn hy₀_cont)).pow 2).mono fun _ hr ↦ hr.1.le)
    have hh_anti : AntitoneOn h (Ioc 0 R) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Ioc 0 R) hh_cont
        (f' := fun r ↦
          (2 * k * r ^ (2 * k - 1) * Real.exp (-2 * (L : ℝ) * r) +
            r ^ (2 * k) * (-2 * (L : ℝ) * Real.exp (-2 * (L : ℝ) * r))) * (u₁ r - u₂ r) ^ 2 +
          r ^ (2 * k) * Real.exp (-2 * (L : ℝ) * r) *
            (2 * (u₁ r - u₂ r) * ((r / u₁ r + ψ (u₁ r)) - (r / u₂ r + ψ (u₂ r)))))
        (fun r hr ↦ by
          rw [interior_Ioc] at hr
          have hrpow := Real.hasDerivAt_rpow_const (x := r) (p := 2 * k) (Or.inl hr.1.ne')
          have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * (L : ℝ) * s))
              (-2 * (L : ℝ) * Real.exp (-2 * (L : ℝ) * r)) r := by
            simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-2 * (L : ℝ))).exp
          have hsq : HasDerivAt (fun s ↦ (u₁ s - u₂ s) ^ 2)
              (2 * (u₁ r - u₂ r) * ((r / u₁ r + ψ (u₁ r)) - (r / u₂ r + ψ (u₂ r)))) r :=
            (((hy_u_deriv r hr.1).sub (hy₀_u_deriv r hr.1)).pow 2).congr_deriv
              (by simp only [Pi.sub_apply]; ring)
          exact ((hrpow.mul hexp).mul hsq).congr_deriv (by simp only [Pi.mul_apply]))
        (fun r hr ↦ by
          rw [interior_Ioc] at hr
          have hu1 := hy_u_cone r hr.1.le; have hu2 := hy₀_u_cone r hr.1.le
          have hu1_pos : 0 < u₁ r := hr.1.trans_le hu1.1
          have hu2_pos : 0 < u₂ r := hr.1.trans_le hu2.1
          have hψ_lip' : |ψ (u₁ r) - ψ (u₂ r)| ≤ (L : ℝ) * |u₁ r - u₂ r| := by
            simpa only [Real.dist_eq] using hL.dist_le_mul (u₁ r)
              ⟨hu1_pos.le, hu1.2.trans (mul_le_mul_of_nonneg_left hr.2.le h1B.le)⟩ (u₂ r)
              ⟨hu2_pos.le, hu2.2.trans (mul_le_mul_of_nonneg_left hr.2.le h1B.le)⟩
          have hk_bound : k / r ≤ r / (u₁ r * u₂ r) := by
            rw [div_le_div_iff₀ hr.1 (mul_pos hu1_pos hu2_pos)]
            have hprod : u₁ r * u₂ r ≤ (1 + B) ^ 2 * r ^ 2 := by nlinarith [hu1.2, hu2.2]
            have hkeq : k * ((1 + B) ^ 2 * r ^ 2) = r ^ 2 := by dsimp [k]; field_simp [h1B.ne']
            nlinarith [mul_le_mul_of_nonneg_left hprod hk_pos.le]
          have hdiff_id : (r / u₁ r + ψ (u₁ r)) - (r / u₂ r + ψ (u₂ r)) =
              -(r / (u₁ r * u₂ r)) * (u₁ r - u₂ r) + (ψ (u₁ r) - ψ (u₂ r)) := by
            field_simp [hu1_pos.ne', hu2_pos.ne']; ring
          have hcross : 2 * (u₁ r - u₂ r) * (ψ (u₁ r) - ψ (u₂ r)) ≤
              2 * (L : ℝ) * (u₁ r - u₂ r) ^ 2 := by
            have h1 := (le_abs_self ((u₁ r - u₂ r) * (ψ (u₁ r) - ψ (u₂ r)))).trans_eq (abs_mul _ _)
            have h2 : |u₁ r - u₂ r| * |ψ (u₁ r) - ψ (u₂ r)| ≤ (L : ℝ) * (u₁ r - u₂ r) ^ 2 :=
              (mul_le_mul_of_nonneg_left hψ_lip' (abs_nonneg _)).trans_eq
                (by rw [← sq_abs (u₁ r - u₂ r)]; ring)
            linarith
          have hsq_le : 2 * (u₁ r - u₂ r) *
              ((r / u₁ r + ψ (u₁ r)) - (r / u₂ r + ψ (u₂ r))) ≤
              (2 * (L : ℝ) - 2 * k / r) * (u₁ r - u₂ r) ^ 2 := by
            rw [hdiff_id, mul_div_assoc]
            nlinarith [mul_le_mul_of_nonneg_right hk_bound (sq_nonneg (u₁ r - u₂ r))]
          have hrpow_id := Real.rpow_sub_one hr.1.ne' (2 * k)
          have hw_pos : 0 < r ^ (2 * k) * Real.exp (-2 * (L : ℝ) * r) :=
            mul_pos (Real.rpow_pos_of_pos hr.1 _) (Real.exp_pos _)
          have hrew : (2 * k * r ^ (2 * k - 1) * Real.exp (-2 * (L : ℝ) * r) +
                r ^ (2 * k) * (-2 * (L : ℝ) * Real.exp (-2 * (L : ℝ) * r))) *
                (u₁ r - u₂ r) ^ 2 =
              (r ^ (2 * k) * Real.exp (-2 * (L : ℝ) * r)) *
                ((2 * k / r - 2 * (L : ℝ)) * (u₁ r - u₂ r) ^ 2) := by rw [hrpow_id]; ring
          rw [hrew]; nlinarith [mul_le_mul_of_nonneg_left hsq_le hw_pos.le])
    have hhR_le : h R ≤ 0 := by
      let seq : ℕ → ℝ := fun n ↦ min 1 R / ((n : ℝ) + 1)
      have hseq_pos : ∀ n, 0 < seq n := fun n ↦ div_pos (lt_min zero_lt_one hR_pos) (by positivity)
      have hseq_le1 : ∀ n, seq n ≤ 1 := fun n ↦ (div_le_one (by positivity)).mpr
        ((min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have hseq_leR : ∀ n, seq n ≤ R := fun n ↦ div_le_of_le_mul₀ (by positivity) hR_pos.le
        (by have := min_le_right (1 : ℝ) R; nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hbound_n : ∀ n, h R ≤ ((1 + B) * seq n) ^ 2 := fun n ↦ by
        have hrp_le : (seq n) ^ (2 * k) ≤ 1 :=
          Real.rpow_le_one (hseq_pos n).le (hseq_le1 n) (by positivity)
        have hexp_le : Real.exp (-2 * (L : ℝ) * seq n) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hseq_pos n, NNReal.coe_nonneg L])
        have hw_le1 : (seq n) ^ (2 * k) * Real.exp (-2 * (L : ℝ) * seq n) ≤ 1 :=
          (mul_le_mul hrp_le hexp_le (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
        have hdiff_sq : (u₁ (seq n) - u₂ (seq n)) ^ 2 ≤ ((1 + B) * seq n) ^ 2 := by
          have h1 := hy_u_cone (seq n) (hseq_pos n).le
          have h2 := hy₀_u_cone (seq n) (hseq_pos n).le
          nlinarith [hseq_pos n, h1.1, h1.2, h2.1, h2.2]
        exact (hh_anti ⟨hseq_pos n, hseq_leR n⟩ ⟨hR_pos, le_rfl⟩ (hseq_leR n)).trans
          ((mul_le_mul hw_le1 hdiff_sq (sq_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hseq_lim : Tendsto seq atTop (𝓝 0) := by
        simpa only [seq, mul_one_div, mul_zero] using
          (tendsto_const_nhds (x := min 1 R)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto (by simpa using (tendsto_const_nhds.mul hseq_lim).pow 2)
        (Eventually.of_forall hbound_n)
    have hwR_pos : 0 < R ^ (2 * k) * Real.exp (-2 * (L : ℝ) * R) :=
      mul_pos (Real.rpow_pos_of_pos hR_pos _) (Real.exp_pos _)
    have hhR0 : h R = 0 := le_antisymm hhR_le (mul_nonneg hwR_pos.le (sq_nonneg _))
    have hu_eq : u₁ R = u₂ R :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hhR0).resolve_left hwR_pos.ne'))
    have hsq_eq := congrArg (· ^ 2) hu_eq
    rwa [Real.sq_sqrt (hy_nonneg R hR), Real.sq_sqrt (hy₀_nonneg R hR)] at hsq_eq

/-! ### Part 4: Global separable ODE inversion -/

/-- **Global separable ODE inversion**: given an integral curve $y_0$ on $(0, \infty)$ solving
$y_0'(r) = 2(r + g(\sqrt{y_0(r)}))$ with linear-cone square-root bounds
$m r \le \sqrt{y_0(r)} \le M r$ ($0 < m \le M$) and an initial radius $r_0 > 0$, there exists a
global trajectory $(r(\xi), u(\xi))$ on $\mathbb{R}$ solving $r' = u$, $u' = r + g(u)$ with
$(r(0), u(0)) = (r_0, \sqrt{y_0(r_0)})$, explicit two-sided exponential bounds, and limits
$(r, u) \to (0, 0)$ as $\xi \to -\infty$ and $(r, u) \to (+\infty, +\infty)$ as $\xi \to +\infty$.
-/
theorem exists_global_profile_of_integralCurve {y₀ g : ℝ → ℝ} {m M r₀ : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hr₀ : 0 < r₀)
    (hbound : ∀ r > 0, m * r ≤ Real.sqrt (y₀ r) ∧ Real.sqrt (y₀ r) ≤ M * r)
    (hy₀ : ∀ r > 0, HasDerivAt y₀ (2 * (r + g (Real.sqrt (y₀ r)))) r) :
    ∃ r u : ℝ → ℝ,
      r 0 = r₀ ∧ u 0 = Real.sqrt (y₀ r₀) ∧
      (∀ ξ, 0 < r ξ ∧ 0 < u ξ ∧ u ξ = Real.sqrt (y₀ (r ξ)) ∧ u ξ ^ 2 = y₀ (r ξ)) ∧
      (∀ ξ, HasDerivAt r (u ξ) ξ ∧ HasDerivAt u (r ξ + g (u ξ)) ξ) ∧
      (∀ ξ, m * r ξ ≤ u ξ ∧ u ξ ≤ M * r ξ) ∧
      (∀ ξ ≥ 0, r₀ * Real.exp (m * ξ) ≤ r ξ ∧ r ξ ≤ r₀ * Real.exp (M * ξ) ∧
        m * r₀ * Real.exp (m * ξ) ≤ u ξ ∧ u ξ ≤ M * r₀ * Real.exp (M * ξ)) ∧
      (∀ ξ ≤ 0, r₀ * Real.exp (M * ξ) ≤ r ξ ∧ r ξ ≤ r₀ * Real.exp (m * ξ) ∧
        m * r₀ * Real.exp (M * ξ) ≤ u ξ ∧ u ξ ≤ M * r₀ * Real.exp (m * ξ)) ∧
      Tendsto r atBot (𝓝 0) ∧ Tendsto u atBot (𝓝 0) ∧
      Tendsto r atTop atTop ∧ Tendsto u atTop atTop := by
  have hM : 0 < M := hm.trans_le hmM
  let u₀ : ℝ → ℝ := fun s ↦ Real.sqrt (y₀ s)
  have hu₀_pos : ∀ s > 0, 0 < u₀ s := fun s hs ↦ (mul_pos hm hs).trans_le (hbound s hs).1
  have hy₀_pos : ∀ s > 0, 0 < y₀ s := fun s hs ↦ by
    by_contra hle; linarith [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle), hu₀_pos s hs]
  have hinv_cont : ContinuousOn (fun s ↦ (u₀ s)⁻¹) (Ioi 0) :=
    (Real.continuous_sqrt.comp_continuousOn
      fun s hs ↦ (hy₀ s hs).continuousAt.continuousWithinAt).inv₀ fun s hs ↦ (hu₀_pos s hs).ne'
  let F : ℝ → ℝ := fun s ↦ ∫ t in r₀..s, (u₀ t)⁻¹
  have hF_r₀ : F r₀ = 0 := intervalIntegral.integral_same
  have hF_deriv : ∀ s > 0, HasDerivAt F (u₀ s)⁻¹ s := fun s hs ↦ by
    have huIcc : [[r₀, s]] ⊆ Ioi (0 : ℝ) := fun _ ht ↦ (lt_min hr₀ hs).trans_le ht.1
    exact intervalIntegral.integral_hasDerivAt_right
      (hinv_cont.mono huIcc).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hinv_cont s hs)
      (hinv_cont.continuousAt (isOpen_Ioi.mem_nhds hs))
  have hF_cont : ContinuousOn F (Ioi 0) :=
    fun s hs ↦ (hF_deriv s hs).continuousAt.continuousWithinAt
  have hF_strictMono : StrictMonoOn F (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hF_cont fun s hs ↦ by
      rw [interior_Ioi] at hs; rw [(hF_deriv s hs).deriv]; exact inv_pos.mpr (hu₀_pos s hs)
  have hlog_deriv : ∀ (c : ℝ), ∀ s > 0,
      HasDerivAt (fun t ↦ (1 / c) * Real.log (t / r₀)) (1 / (c * s)) s := fun c s hs ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / r₀) (1 / r₀) s := by
      simpa using (hasDerivAt_id s).div_const r₀
    refine (((Real.hasDerivAt_log (div_pos hs hr₀).ne').comp s h1).const_mul (1 / c)).congr_deriv ?_
    field_simp [hs.ne', hr₀.ne']
  have hlog_cont : ∀ c : ℝ, ContinuousOn (fun t ↦ (1 / c) * Real.log (t / r₀)) (Ioi 0) :=
    fun c s hs ↦ (hlog_deriv c s hs).continuousAt.continuousWithinAt
  have hFM_mono : MonotoneOn (fun s ↦ F s - (1 / M) * Real.log (s / r₀)) (Ioi 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi 0) (hF_cont.sub (hlog_cont M))
      (fun s hs ↦ by rw [interior_Ioi] at hs; exact (hF_deriv s hs).sub (hlog_deriv M s hs))
      (fun s hs ↦ by
        rw [interior_Ioi] at hs
        have h1 : 1 / (M * s) ≤ (u₀ s)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (hu₀_pos s hs) (hbound s hs).2
        linarith)
  have hFm_mono : MonotoneOn (fun s ↦ (1 / m) * Real.log (s / r₀) - F s) (Ioi 0) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioi 0) ((hlog_cont m).sub hF_cont)
      (fun s hs ↦ by rw [interior_Ioi] at hs; exact (hlog_deriv m s hs).sub (hF_deriv s hs))
      (fun s hs ↦ by
        rw [interior_Ioi] at hs
        have h1 : (u₀ s)⁻¹ ≤ 1 / (m * s) := by
          rw [one_div]; exact inv_anti₀ (mul_pos hm hs) (hbound s hs).1
        linarith)
  have hF_log_ge : ∀ s ≥ r₀,
      (1 / M) * Real.log (s / r₀) ≤ F s ∧ F s ≤ (1 / m) * Real.log (s / r₀) := fun s hs ↦ by
    have h1 := hFM_mono hr₀ (hr₀.trans_le hs) hs; have h2 := hFm_mono hr₀ (hr₀.trans_le hs) hs
    simp only [hF_r₀, div_self hr₀.ne', Real.log_one, mul_zero, sub_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hF_log_le : ∀ s > 0, s ≤ r₀ →
      (1 / m) * Real.log (s / r₀) ≤ F s ∧ F s ≤ (1 / M) * Real.log (s / r₀) := fun s hs hsr ↦ by
    have h1 := hFM_mono hs hr₀ hsr; have h2 := hFm_mono hs hr₀ hsr
    simp only [hF_r₀, div_self hr₀.ne', Real.log_one, mul_zero, sub_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hF_atTop : Tendsto F atTop atTop :=
    tendsto_atTop_mono' atTop
      (Filter.eventually_of_mem (Ici_mem_atTop r₀) fun s hs ↦ (hF_log_ge s hs).1)
      (Tendsto.const_mul_atTop (div_pos zero_lt_one hM)
        (Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const hr₀ tendsto_id)))
  have hF_atZero : Tendsto F (𝓝[>] 0) atBot := by
    have hdiv : Tendsto (fun s : ℝ ↦ s / r₀) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [zero_div] using
          ((continuous_id.div_const r₀).tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s hs ↦ div_pos hs hr₀)
    have hlog' : Tendsto (fun s : ℝ ↦ Real.log (s / r₀)) (𝓝[>] 0) atBot :=
      (Real.tendsto_log_nhdsNE_zero.mono_left
        (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).comp hdiv
    refine tendsto_atBot_mono' (𝓝[>] 0) ?_ (Tendsto.const_mul_atBot (div_pos zero_lt_one hM) hlog')
    filter_upwards [Ioc_mem_nhdsGT hr₀] with s hs; exact (hF_log_le s hs.1 hs.2).2
  have hF_surj : ∀ ξ : ℝ, ∃ s > 0, F s = ξ := fun ξ ↦ by
    have hev0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi (0 : ℝ) ∧ F s ≤ ξ :=
      Filter.inter_mem self_mem_nhdsWithin (hF_atZero.eventually (eventually_le_atBot ξ))
    obtain ⟨a, ha_pos, ha_le⟩ := hev0.exists
    have hev1 : ∀ᶠ s in atTop, s ∈ Ici a ∧ ξ ≤ F s :=
      Filter.inter_mem (Ici_mem_atTop a) (hF_atTop.eventually (eventually_ge_atTop ξ))
    obtain ⟨b, hb_ge, hFb_ge⟩ := hev1.exists
    have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hs ↦ ha_pos.trans_le hs.1
    obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc hb_ge (hF_cont.mono hsub) ⟨ha_le, hFb_ge⟩
    exact ⟨s, hsub hs, hFs⟩
  choose r hr_pos hFr using hF_surj
  let u : ℝ → ℝ := fun ξ ↦ Real.sqrt (y₀ (r ξ))
  have hr0 : r 0 = r₀ := hF_strictMono.injOn (hr_pos 0) hr₀ ((hFr 0).trans hF_r₀.symm)
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun ξ ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    let s₁ := max (r ξ / 2) (r ξ - ε); let s₂ := r ξ + ε
    have hs₁_pos : 0 < s₁ := (half_pos (hr_pos ξ)).trans_le (le_max_left _ _)
    have hs₁_lt : s₁ < r ξ := max_lt (half_lt_self (hr_pos ξ)) (by linarith)
    have hs₂_gt : r ξ < s₂ := by dsimp [s₂]; linarith
    have hF1 : F s₁ < ξ := (hF_strictMono hs₁_pos (hr_pos ξ) hs₁_lt).trans_eq (hFr ξ)
    have hF2 : ξ < F s₂ := (hFr ξ).symm.trans_lt
      (hF_strictMono (hr_pos ξ) ((hr_pos ξ).trans hs₂_gt) hs₂_gt)
    refine ⟨min (ξ - F s₁) (F s₂ - ξ), lt_min (sub_pos.mpr hF1) (sub_pos.mpr hF2), fun η hη ↦ ?_⟩
    rw [Real.dist_eq] at hη ⊢
    have h1 : F s₁ < F (r η) := by
      rw [hFr η]; linarith [(abs_lt.mp (hη.trans_le (min_le_left _ _))).1]
    have h2 : F (r η) < F s₂ := by
      rw [hFr η]; linarith [(abs_lt.mp (hη.trans_le (min_le_right _ _))).2]
    have hr1 := (hF_strictMono.lt_iff_lt hs₁_pos (hr_pos η)).mp h1
    have hr2 := (hF_strictMono.lt_iff_lt (hr_pos η) ((hr_pos ξ).trans hs₂_gt)).mp h2
    rw [abs_lt]; exact ⟨by linarith [le_max_right (r ξ / 2) (r ξ - ε)], by linarith⟩
  have hru_deriv : ∀ ξ, HasDerivAt r (u ξ) ξ ∧ HasDerivAt u (r ξ + g (u ξ)) ξ := fun ξ ↦ by
    have hu_pos : 0 < u ξ := hu₀_pos (r ξ) (hr_pos ξ)
    have hr_d : HasDerivAt r (u ξ) ξ := by
      simpa only [inv_inv] using (hF_deriv (r ξ) (hr_pos ξ)).of_local_left_inverse
        hr_cont.continuousAt (inv_ne_zero hu_pos.ne') (Eventually.of_forall hFr)
    have hu_d : HasDerivAt u (r ξ + g (u ξ)) ξ := by
      refine (((Real.hasDerivAt_sqrt (hy₀_pos (r ξ) (hr_pos ξ)).ne').comp (r ξ)
        (hy₀ (r ξ) (hr_pos ξ))).comp ξ hr_d).congr_deriv ?_
      change 1 / (2 * u ξ) * (2 * (r ξ + g (u ξ))) * u ξ = r ξ + g (u ξ)
      field_simp [hu_pos.ne']
    exact ⟨hr_d, hu_d⟩
  have hcone : ∀ ξ, m * r ξ ≤ u ξ ∧ u ξ ≤ M * r ξ := fun ξ ↦ hbound (r ξ) (hr_pos ξ)
  have hexp_of_log : ∀ {a b ξ : ℝ},
      a * ξ ≤ Real.log (r ξ / r₀) → Real.log (r ξ / r₀) ≤ b * ξ →
      r₀ * Real.exp (a * ξ) ≤ r ξ ∧ r ξ ≤ r₀ * Real.exp (b * ξ) ∧
      m * r₀ * Real.exp (a * ξ) ≤ u ξ ∧ u ξ ≤ M * r₀ * Real.exp (b * ξ) := by
    intro a b ξ h1 h2
    have hdiv1 : Real.exp (a * ξ) ≤ r ξ / r₀ := by
      simpa only [Real.exp_log (div_pos (hr_pos ξ) hr₀)] using Real.exp_le_exp.mpr h1
    have hdiv2 : r ξ / r₀ ≤ Real.exp (b * ξ) := by
      simpa only [Real.exp_log (div_pos (hr_pos ξ) hr₀)] using Real.exp_le_exp.mpr h2
    have hr1 : r₀ * Real.exp (a * ξ) ≤ r ξ := by linarith [(le_div_iff₀ hr₀).mp hdiv1]
    have hr2 : r ξ ≤ r₀ * Real.exp (b * ξ) := by linarith [(div_le_iff₀ hr₀).mp hdiv2]
    obtain ⟨hc1, hc2⟩ := hcone ξ
    exact ⟨hr1, hr2, by nlinarith, by nlinarith⟩
  have hexp_pos : ∀ ξ ≥ 0,
      r₀ * Real.exp (m * ξ) ≤ r ξ ∧ r ξ ≤ r₀ * Real.exp (M * ξ) ∧
      m * r₀ * Real.exp (m * ξ) ≤ u ξ ∧ u ξ ≤ M * r₀ * Real.exp (M * ξ) := fun ξ hξ ↦ by
    have hr_ge : r₀ ≤ r ξ := by
      by_contra hlt
      have : F (r ξ) < F r₀ := hF_strictMono (hr_pos ξ) hr₀ (not_le.mp hlt)
      rw [hFr ξ, hF_r₀] at this; linarith
    obtain ⟨h1, h2⟩ := hF_log_ge (r ξ) hr_ge; rw [hFr ξ] at h1 h2
    refine hexp_of_log ?_ ?_
    · have := mul_le_mul_of_nonneg_left h2 hm.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul] at this
    · have := mul_le_mul_of_nonneg_left h1 hM.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at this
  have hexp_neg : ∀ ξ ≤ 0,
      r₀ * Real.exp (M * ξ) ≤ r ξ ∧ r ξ ≤ r₀ * Real.exp (m * ξ) ∧
      m * r₀ * Real.exp (M * ξ) ≤ u ξ ∧ u ξ ≤ M * r₀ * Real.exp (m * ξ) := fun ξ hξ ↦ by
    have hr_le : r ξ ≤ r₀ := by
      by_contra hgt
      have : F r₀ < F (r ξ) := hF_strictMono hr₀ (hr_pos ξ) (not_le.mp hgt)
      rw [hFr ξ, hF_r₀] at this; linarith
    obtain ⟨h1, h2⟩ := hF_log_le (r ξ) (hr_pos ξ) hr_le; rw [hFr ξ] at h1 h2
    refine hexp_of_log ?_ ?_
    · have := mul_le_mul_of_nonneg_left h2 hM.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at this
    · have := mul_le_mul_of_nonneg_left h1 hm.le
      rwa [one_div, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul] at this
  have hexp_bot := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hm tendsto_id)
  have hexp_top := Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hm tendsto_id)
  exact ⟨r, u, hr0, by simp [u, hr0],
    fun ξ ↦ ⟨hr_pos ξ, hu₀_pos (r ξ) (hr_pos ξ), rfl, Real.sq_sqrt (hy₀_pos (r ξ) (hr_pos ξ)).le⟩,
    hru_deriv, hcone, hexp_pos, hexp_neg,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hexp_bot)
      (Eventually.of_forall fun ξ ↦ (hr_pos ξ).le)
      (Filter.eventually_of_mem (Iic_mem_atBot 0) fun ξ hξ ↦ (hexp_neg ξ hξ).2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hexp_bot)
      (Eventually.of_forall fun ξ ↦ (hu₀_pos (r ξ) (hr_pos ξ)).le)
      (Filter.eventually_of_mem (Iic_mem_atBot 0) fun ξ hξ ↦ (hexp_neg ξ hξ).2.2.2),
    tendsto_atTop_mono' atTop
      (Filter.eventually_of_mem (Ici_mem_atTop 0) fun ξ hξ ↦ (hexp_pos ξ hξ).1)
      (Tendsto.const_mul_atTop hr₀ hexp_top),
    tendsto_atTop_mono' atTop
      (Filter.eventually_of_mem (Ici_mem_atTop 0) fun ξ hξ ↦ (hexp_pos ξ hξ).2.2.1)
      (Tendsto.const_mul_atTop (mul_pos hm hr₀) hexp_top)⟩

end Papers.arxiv_2608_12226
