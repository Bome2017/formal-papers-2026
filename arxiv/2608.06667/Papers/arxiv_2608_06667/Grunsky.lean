module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari M. Srivastava, Pradip Das, Firdoshi
   Parveen, "Sharp Bounds for Higher-Order Schippers Functionals Associated with Lune and Bean
   Domains", arXiv:2608.06667, https://arxiv.org/abs/2608.06667. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06667.BeanBounds
public import Papers.arxiv_2608_06667.Defs
public import Papers.arxiv_2608_06667.LuneBounds

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.ParameterSeries

/-!
# Initial Grunsky Coefficients and Sharp Bounds for Lune and Bean Function Classes

This module formalizes under standard Lean axioms Section 4 of H. M. Srivastava, P. Das, and
F. Parveen (`arXiv:2608.06667`), developing the analytic bivariate Grunsky difference quotient,
local and global holomorphic Grunsky logarithms, genuine bivariate Maclaurin coefficients at
`(0, 0)`, initial Grunsky-to-Schippers identities, and both the paper's triangle-inequality upper
bounds and the exact sharp bounds for $|g_{1, 1}|$ and $|g_{1, 2}|$ over $\mathcal{S}_{\leftmoon}^*$
(`IsLuneStarlike`), $\mathcal{C}_{\leftmoon}$ (`IsLuneConvex`), and $\mathcal{BT}_{\mathfrak{B}}$
(`IsBeanBoundedTurning`):

1. **Analytic Grunsky kernel, logarithms, and bivariate generating series**: `grunskyDiffQuot`,
   `grunskyLocalLog`, `grunskyCoeff` (with general symmetry `grunskyCoeff_symm`), and the global
   holomorphic branch `grunskyGlobalLog` on `Metric.ball 0 1` squared for schlicht functions,
   including both the full `(p, q ≥ 0)` series (`hasSum_grunskyGlobalLog`) and the pure mixed
   `(p, q ≥ 1)` series (`hasSum_grunskyGlobalLog_mixed`).
2. **Initial Grunsky identities**: $g_{1, 1} = a_3 - a_2^2 = \frac{1}{6} \sigma_3(f)(0)$ and
   $g_{2, 1} = g_{1, 2} = a_4 - 2 a_2 a_3 + a_2^3 = \frac{1}{24} \sigma_4(f)(0) + a_2 g_{1, 1}$.
3. **Sharp $|g_{1, 1}|$ bounds, valid triangle-inequality $|g_{1, 2}|$ bounds, and exact sharp
   $|g_{1, 2}|$ maxima**: sharp $|g_{1, 1}|$ maxima $1 / 2$, $1 / 6$, $1 / 6$; triangle-inequality
   $|g_{1, 2}|$ bounds $\frac{2}{3}\sqrt{\frac{2}{7}} + \frac{1}{2}$, $1 / 6$, $1 / 6$; and exact
   sharp $|g_{1, 2}|$ maxima $1 / 3$, $1 / 12$, $1 / 8$ across $\mathcal{S}_{\leftmoon}^*$,
   $\mathcal{C}_{\leftmoon}$, and $\mathcal{BT}_{\mathfrak{B}}$, with `IsGreatest` and `sSup`
   characterizations.

## Main declarations

In namespace `Papers.arxiv_2608_06667`:
- `grunskyDiffQuot`, `grunskyLocalLog`, `grunskyCoeff`, `grunskyGlobalLog`, `grunskyCoeff_symm`
- `exp_grunskyGlobalLog`, `grunskyGlobalLog_symm`, `hasSum_grunskyGlobalLog`,
  `hasSum_grunskyGlobalLog_mixed`, `grunskyLocalLog_div_one_sub_half_zero`
- `grunskyCoeff_one_one`, `grunskyCoeff_one_one_eq_schippersDeriv`, `grunskyCoeff_one_two`,
  `grunskyCoeff_one_two_eq_schippersDeriv`, `grunskyCoeff_two_one`
- `IsLuneStarlike.norm_grunskyCoeff_one_one_le`, `IsLuneStarlike.norm_grunskyCoeff_one_two_le`,
  `IsLuneStarlike.norm_grunskyCoeff_one_two_le_sharp`, `luneStarlikeGrunskyExtremal`,
  `not_exists_isLuneStarlike_norm_grunskyCoeff_one_two_eq_paper_bound`
- `IsLuneConvex.norm_grunskyCoeff_one_one_le`, `IsLuneConvex.norm_grunskyCoeff_one_two_le`,
  `IsLuneConvex.norm_grunskyCoeff_one_two_le_sharp`,
  `not_exists_isLuneConvex_norm_grunskyCoeff_one_two_eq_one_sixth`
- `IsBeanBoundedTurning.norm_grunskyCoeff_one_one_le`,
  `IsBeanBoundedTurning.norm_grunskyCoeff_one_two_le`,
  `IsBeanBoundedTurning.norm_grunskyCoeff_one_two_le_sharp`,
  `not_exists_isBeanBoundedTurning_norm_grunskyCoeff_one_two_eq_one_sixth`
- `initial_grunsky_table_one_sharp_bounds`

## Source correspondence

In `FD_PD.tex` (`arXiv:2608.06667`, Section 4, lines 1058–1113):
- Equation `(4.1)` (lines 1060–1065): `grunskyDiffQuot`, `grunskyLocalLog`, `grunskyCoeff`,
  `grunskyGlobalLog`, `exp_grunskyGlobalLog`, `grunskyGlobalLog_symm`, `hasSum_grunskyGlobalLog`,
  `hasSum_grunskyGlobalLog_mixed`, `grunskyLocalLog_div_one_sub_half_zero`.
- Equations `\label{g11}`–`\label{g12}` (lines 1068–1072): `grunskyCoeff_one_one`,
  `grunskyCoeff_one_one_eq_schippersDeriv`, `grunskyCoeff_one_two`,
  `grunskyCoeff_one_two_eq_schippersDeriv`, `grunskyCoeff_two_one`.
- Subsection 4.1 (lines 1075–1090): `IsLuneStarlike.norm_grunskyCoeff_one_one_le`,
  `IsLuneStarlike.norm_grunskyCoeff_one_two_le`,
  `IsLuneStarlike.norm_grunskyCoeff_one_two_le_sharp`, `luneStarlikeGrunskyExtremal`,
  `IsLuneConvex.norm_grunskyCoeff_one_one_le`, `IsLuneConvex.norm_grunskyCoeff_one_two_le`,
  `IsLuneConvex.norm_grunskyCoeff_one_two_le_sharp`, and sharpness/refutation theorems.
- Subsection 4.2 & Table 1 (lines 1091–1113): `IsBeanBoundedTurning.norm_grunskyCoeff_one_one_le`,
  `IsBeanBoundedTurning.norm_grunskyCoeff_one_two_le`,
  `IsBeanBoundedTurning.norm_grunskyCoeff_one_two_le_sharp`, all `isGreatest_*` and `sSup_*`
  theorems, and `initial_grunsky_table_one_sharp_bounds`.

## Formalization Notes

1. Equation `(4.1)` (`FD_PD.tex`, lines 1061–1065) omits the $p = 0$ and $q = 0$ logarithmic
   coefficient axis series $\log(f(z)/z) + \log(f(\zeta)/\zeta)$, witnessed by $f(z) = z / (1 - z)$
   at $(1 / 2, 0)$ (`grunskyLocalLog_div_one_sub_half_zero`). Both the full `(p, q ≥ 0)` series and
   the axis-subtracted `(p, q ≥ 1)` series are formalized (`hasSum_grunskyGlobalLog`,
   `hasSum_grunskyGlobalLog_mixed`).
2. Subsections 4.1–4.2 and Table 1 (`FD_PD.tex`, lines 1079–1113) claim sharpness for the
   triangle-inequality upper bounds $\frac{2}{3}\sqrt{\frac{2}{7}} + \frac{1}{2}$, $1 / 6$, and
   $1 / 6$ on $|g_{1, 2}|$; the exact sharp maxima are $1 / 3$, $1 / 12$, and $1 / 8$. See
   `README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2608_06667

/-! ### 1. Grunsky difference quotient, holomorphic logarithms, and bivariate series -/

section GrunskyKernelAndSeries

/-- Holomorphic Grunsky difference quotient `(f z - f ζ) / (z - ζ)` extended across `z = ζ` by
`deriv f z` via `dslope f ζ z`. -/
noncomputable def grunskyDiffQuot (f : ℂ → ℂ) (z ζ : ℂ) : ℂ := dslope f ζ z

/-- Function-level definitional formula for `grunskyDiffQuot`. -/
theorem grunskyDiffQuot_def (f : ℂ → ℂ) : grunskyDiffQuot f = fun z ζ ↦ dslope f ζ z := by rfl

/-- Pointwise evaluation formula for `grunskyDiffQuot`. -/
@[simp, grind =]
theorem grunskyDiffQuot_apply (f : ℂ → ℂ) (z ζ : ℂ) : grunskyDiffQuot f z ζ = dslope f ζ z := by
  rfl

/-- Off-diagonal formula for `grunskyDiffQuot`: when `z ≠ ζ`, equals `(f z - f ζ) / (z - ζ)`. -/
theorem grunskyDiffQuot_of_ne (f : ℂ → ℂ) {z ζ : ℂ} (h : z ≠ ζ) :
    grunskyDiffQuot f z ζ = (f z - f ζ) / (z - ζ) := by
  rw [grunskyDiffQuot_apply, dslope_of_ne f h, slope_def_field]

/-- Diagonal evaluation of `grunskyDiffQuot`: at `z = ζ`, equals `deriv f z`. -/
theorem grunskyDiffQuot_self (f : ℂ → ℂ) (z : ℂ) : grunskyDiffQuot f z z = deriv f z := by
  rw [grunskyDiffQuot_apply, dslope_same]

/-- Symmetry of the Grunsky difference quotient in `(z, ζ)`. -/
theorem grunskyDiffQuot_symm (f : ℂ → ℂ) (z ζ : ℂ) :
    grunskyDiffQuot f z ζ = grunskyDiffQuot f ζ z := by
  by_cases h : z = ζ
  · subst h; rfl
  · rw [grunskyDiffQuot_of_ne f h, grunskyDiffQuot_of_ne f (Ne.symm h)]
    have hsub : z - ζ ≠ 0 := sub_ne_zero.mpr h
    have hsub' : ζ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp [hsub, hsub']; ring

/-- Normalization of `grunskyDiffQuot` at `(0, 0)` for normalized analytic `f`. -/
theorem grunskyDiffQuot_zero_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyDiffQuot f 0 0 = 1 := by
  rw [grunskyDiffQuot_self, hf.deriv_zero]

/-- Nonvanishing of `grunskyDiffQuot f z ζ` on `Metric.ball 0 1` squared for schlicht `f`. -/
theorem grunskyDiffQuot_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    grunskyDiffQuot f z ζ ≠ 0 := by
  by_cases h : z = ζ
  · subst h; rw [grunskyDiffQuot_self]
    exact TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz
  · rw [grunskyDiffQuot_of_ne f h]
    exact div_ne_zero (sub_ne_zero.mpr fun heq ↦ h (hf.injOn hz hζ heq)) (sub_ne_zero.mpr h)

/-- Holomorphy of `z ↦ grunskyDiffQuot f z ζ` on `Metric.ball (0 : ℂ) r`. -/
theorem differentiableOn_grunskyDiffQuot_left_of_differentiableOn {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) r) :
    DifferentiableOn ℂ (fun z ↦ grunskyDiffQuot f z ζ) (Metric.ball 0 r) :=
  (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hζ)).mpr hf

/-- Holomorphy of `ζ ↦ grunskyDiffQuot f z ζ` on `Metric.ball (0 : ℂ) r`. -/
theorem differentiableOn_grunskyDiffQuot_right_of_differentiableOn {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    DifferentiableOn ℂ (fun ζ ↦ grunskyDiffQuot f z ζ) (Metric.ball 0 r) := by
  rw [show (fun ζ ↦ grunskyDiffQuot f z ζ) = fun ζ ↦ grunskyDiffQuot f ζ z from
    funext fun ζ ↦ grunskyDiffQuot_symm f z ζ]
  exact differentiableOn_grunskyDiffQuot_left_of_differentiableOn hf hz

/-- Holomorphy of `z ↦ grunskyDiffQuot f z ζ` on `Metric.ball (0 : ℂ) 1` for schlicht `f`. -/
theorem differentiableOn_grunskyDiffQuot_left {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z ↦ grunskyDiffQuot f z ζ) (Metric.ball 0 1) :=
  differentiableOn_grunskyDiffQuot_left_of_differentiableOn hf.differentiableOn hζ

/-- Holomorphy of `ζ ↦ grunskyDiffQuot f z ζ` on `Metric.ball (0 : ℂ) 1` for schlicht `f`. -/
theorem differentiableOn_grunskyDiffQuot_right {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun ζ ↦ grunskyDiffQuot f z ζ) (Metric.ball 0 1) :=
  differentiableOn_grunskyDiffQuot_right_of_differentiableOn hf.differentiableOn hz

/-- Principal local Grunsky logarithm `Complex.log (dslope f ζ z)`. -/
noncomputable def grunskyLocalLog (f : ℂ → ℂ) (z ζ : ℂ) : ℂ := Complex.log (dslope f ζ z)

/-- Function-level definitional formula for `grunskyLocalLog`. -/
theorem grunskyLocalLog_def (f : ℂ → ℂ) :
    grunskyLocalLog f = fun z ζ ↦ Complex.log (dslope f ζ z) := by rfl

/-- Pointwise evaluation formula for `grunskyLocalLog`. -/
@[simp, grind =]
theorem grunskyLocalLog_apply (f : ℂ → ℂ) (z ζ : ℂ) :
    grunskyLocalLog f z ζ = Complex.log (dslope f ζ z) := by rfl

/-- Symmetry of `grunskyLocalLog` in `(z, ζ)`. -/
theorem grunskyLocalLog_symm (f : ℂ → ℂ) (z ζ : ℂ) :
    grunskyLocalLog f z ζ = grunskyLocalLog f ζ z := by
  rw [grunskyLocalLog_apply, grunskyLocalLog_apply, ← grunskyDiffQuot_apply,
    ← grunskyDiffQuot_apply, grunskyDiffQuot_symm]

/-- Vanishing of `grunskyLocalLog f` at `(0, 0)` for normalized analytic `f`. -/
theorem grunskyLocalLog_zero_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyLocalLog f 0 0 = 0 := by
  rw [grunskyLocalLog_apply, dslope_same, hf.deriv_zero, Complex.log_one]

/-- Genuine bivariate Maclaurin coefficient $g_{p, q}(f)$ of `grunskyLocalLog f` at `(0, 0)`. -/
noncomputable def grunskyCoeff (f : ℂ → ℂ) (p q : ℕ) : ℂ :=
  Complex.taylorCoeffZero (fun z ↦ Complex.taylorCoeffZero (grunskyLocalLog f z) q) p

/-- Definitional formula for `grunskyCoeff`. -/
theorem grunskyCoeff_def (f : ℂ → ℂ) (p q : ℕ) :
    grunskyCoeff f p q =
      Complex.taylorCoeffZero (fun z ↦ Complex.taylorCoeffZero (grunskyLocalLog f z) q) p := by rfl

/-- Vanishing of `grunskyCoeff f 0 0` for normalized analytic `f`. -/
theorem grunskyCoeff_zero_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyCoeff f 0 0 = 0 := by
  rw [grunskyCoeff_def, Complex.taylorCoeffZero_zero, Complex.taylorCoeffZero_zero,
    grunskyLocalLog_zero_zero hf]

/-- Global holomorphic Grunsky logarithm on `Metric.ball 0 1` squared via the two-leg radial path
`(0, 0) → (0, ζ) → (z, ζ)`. -/
noncomputable def grunskyGlobalLog (f : ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  diskIntegralZero (fun u ↦ deriv (dslope f 0) u / dslope f 0 u) ζ +
    diskIntegralZero (fun u ↦ deriv (dslope f ζ) u / dslope f ζ u) z

/-- Function-level definitional formula for `grunskyGlobalLog`. -/
theorem grunskyGlobalLog_def (f : ℂ → ℂ) :
    grunskyGlobalLog f = fun z ζ ↦
      diskIntegralZero (fun u ↦ deriv (dslope f 0) u / dslope f 0 u) ζ +
        diskIntegralZero (fun u ↦ deriv (dslope f ζ) u / dslope f ζ u) z := by rfl

/-- Pointwise evaluation formula for `grunskyGlobalLog`. -/
@[simp, grind =]
theorem grunskyGlobalLog_apply (f : ℂ → ℂ) (z ζ : ℂ) :
    grunskyGlobalLog f z ζ =
      diskIntegralZero (fun u ↦ deriv (dslope f 0) u / dslope f 0 u) ζ +
        diskIntegralZero (fun u ↦ deriv (dslope f ζ) u / dslope f ζ u) z := by rfl

/-- Vanishing of `grunskyGlobalLog f` at `(0, 0)`. -/
theorem grunskyGlobalLog_zero_zero (f : ℂ → ℂ) : grunskyGlobalLog f 0 0 = 0 := by
  simp [grunskyGlobalLog]

/-- Agreement of the two axis slices `grunskyGlobalLog f 0 ζ` and `grunskyGlobalLog f ζ 0`. -/
theorem grunskyGlobalLog_zero_left_eq_zero_right (f : ℂ → ℂ) (ζ : ℂ) :
    grunskyGlobalLog f 0 ζ = grunskyGlobalLog f ζ 0 := by
  simp [grunskyGlobalLog]

private lemma segment_mem_ball {r : ℝ} {z ζ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r)
    (hζ : ζ ∈ Metric.ball (0 : ℂ) r) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ζ + (s : ℂ) * (z - ζ) ∈ Metric.ball (0 : ℂ) r := by
  have hconv : (1 - s) • ζ + s • z ∈ Metric.ball (0 : ℂ) r :=
    (convex_ball (0 : ℂ) r) hζ hz (by linarith [hs.2]) hs.1 (by ring)
  have heq : (1 - s) • ζ + s • z = ζ + (s : ℂ) * (z - ζ) := by
    rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
  rwa [← heq]

private lemma dslope_eq_segment_integral {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) r) (hζ : ζ ∈ Metric.ball (0 : ℂ) r) :
    dslope f ζ z = ∫ s in (0 : ℝ)..1, deriv f (ζ + (s : ℂ) * (z - ζ)) := by
  by_cases h : z = ζ
  · subst h; simp [dslope_same]
  · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ f (ζ + (t : ℂ) * (z - ζ)))
          ((z - ζ) * deriv f (ζ + (s : ℂ) * (z - ζ))) s := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have hmem := segment_mem_ball hz hζ hs
      have hlin : HasDerivAt (fun t : ℝ ↦ ζ + (t : ℂ) * (z - ζ)) (z - ζ) s := by
        simpa using ((hasDerivAt_id' s).ofReal_comp.mul_const (z - ζ)).const_add ζ
      exact (((hf.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt.scomp s hlin).congr_deriv
        (by rw [smul_eq_mul]))
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ (z - ζ) * deriv f (ζ + (s : ℂ) * (z - ζ))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul ((hf.deriv isOpen_ball).continuousOn.comp
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        fun s hs ↦ segment_mem_ball hz hζ hs)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero,
      add_sub_cancel] at hftc
    rw [dslope_of_ne f h, slope_def_field, ← hftc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)]

private lemma continuousOn_dslope_prod {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    ContinuousOn (fun p : ℂ × ℂ ↦ dslope f p.2 p.1)
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) := by
  let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r
  let F : (ℂ × ℂ) → ℝ → ℂ := fun p s ↦ deriv f (p.2 + (s : ℂ) * (p.1 - p.2))
  have hF_cont : ContinuousOn F.uncurry (U ×ˢ Set.uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hmap : Continuous (fun q : (ℂ × ℂ) × ℝ ↦ q.1.2 + (q.2 : ℂ) * (q.1.1 - q.1.2)) :=
      (continuous_snd.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul
        ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))
    exact (hf.deriv isOpen_ball).continuousOn.comp hmap.continuousOn
      fun q hq ↦ segment_mem_ball hq.1.1 hq.1.2 hq.2
  exact (contDiffOn_zero.mp ((contDiffOn_zero.mpr hF_cont).parametric_intervalIntegral
    (isOpen_ball.prod isOpen_ball))).congr fun p hp ↦ dslope_eq_segment_integral hf hp.1 hp.2

private lemma analyticOnNhd_of_continuousOn_and_separate {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hc : ContinuousOn G (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r))
    (hd₁ : ∀ p ∈ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r,
      DifferentiableAt ℂ (fun x ↦ G (x, p.2)) p.1)
    (hd₂ : ∀ p ∈ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r,
      DifferentiableAt ℂ (fun y ↦ G (p.1, y)) p.2) :
    AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) := by
  let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r
  let e : (Fin 2 → ℂ) →L[ℂ] ℂ × ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).prod
      (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2))
  let e_inv : ℂ × ℂ →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ]
  have hs : IsOpen (e ⁻¹' U) := e.continuous.isOpen_preimage U (isOpen_ball.prod isOpen_ball)
  have hc' : ContinuousOn (G ∘ e) (e ⁻¹' U) :=
    hc.comp e.continuous.continuousOn (mapsTo_preimage _ _)
  have han_pi : AnalyticOnNhd ℂ (G ∘ e) (e ⁻¹' U) := by
    refine hc'.analyticOnNhd_of_differentiableAt_update hs fun y hy i ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have heq : (fun x ↦ (G ∘ e) (Function.update y 0 x)) = fun x ↦ G (x, y 1) := by
        ext x; simp [e]
      rw [heq]; exact hd₁ (e y) hy
    · have heq : (fun x ↦ (G ∘ e) (Function.update y 1 x)) = fun x ↦ G (y 0, x) := by
        ext x; simp [e]
      rw [heq]; exact hd₂ (e y) hy
  intro p hp
  have hcomp : ((G ∘ e) ∘ e_inv) = G := by ext ⟨a, b⟩; simp [e, e_inv]
  have hp' : e_inv p ∈ e ⁻¹' U := by
    change (e (e_inv p)) ∈ U
    have hid : e (e_inv p) = p := by simp [e, e_inv]
    rwa [hid]
  exact hcomp ▸ (han_pi (e_inv p) hp').comp (e_inv.analyticAt p)

private lemma analyticOnNhd_dslope_prod {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ dslope f p.2 p.1)
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) :=
  analyticOnNhd_of_continuousOn_and_separate (continuousOn_dslope_prod hf)
    (fun _ hp ↦ (differentiableOn_grunskyDiffQuot_left_of_differentiableOn hf hp.2).differentiableAt
      (isOpen_ball.mem_nhds hp.1))
    (fun _ hp ↦
      (differentiableOn_grunskyDiffQuot_right_of_differentiableOn hf hp.1).differentiableAt
        (isOpen_ball.mem_nhds hp.2))

private lemma analyticOnNhd_deriv_dslope_prod {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ deriv (dslope f p.2) p.1)
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) := by
  let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r
  let D : ℂ × ℂ → ℂ := fun p ↦ dslope f p.2 p.1
  have hD : AnalyticOnNhd ℂ D U := analyticOnNhd_dslope_prod hf
  have heq : ∀ p ∈ U, deriv (dslope f p.2) p.1 = (fderiv ℂ D p) (1, 0) := fun p hp ↦ by
    have hfd := ((hD p hp).differentiableAt.hasFDerivAt).comp p.1
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) p.1 p.2)
    exact hfd.hasDerivAt.deriv
  intro p hp
  have han : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (fderiv ℂ D q) (1, 0)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).analyticAt _).comp (hD p hp).fderiv
  exact han.congr (Filter.eventually_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds hp)
    fun q hq ↦ (heq q hq).symm)

private lemma analyticOnNhd_grunskyGlobalLog_ball {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r, dslope f ζ z ≠ 0) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ grunskyGlobalLog f p.1 p.2)
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) := by
  let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr
  let Q : ℂ × ℂ → ℂ := fun p ↦ deriv (dslope f p.2) p.1 / dslope f p.2 p.1
  have hQ : AnalyticOnNhd ℂ Q U := fun p hp ↦
    (analyticOnNhd_deriv_dslope_prod hf p hp).div (analyticOnNhd_dslope_prod hf p hp)
      (hne p.1 hp.1 p.2 hp.2)
  have hg0_diff : DifferentiableOn ℂ (fun u ↦ Q (u, 0)) (Metric.ball 0 r) := fun u hu ↦
    ((hQ (u, 0) ⟨hu, h0⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
      |>.differentiableWithinAt
  have hleg1_an : AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ ↦ diskIntegralZero (fun u ↦ Q (u, 0)) p.2) U := fun p hp ↦
    ((differentiableOn_diskIntegralZero hg0_diff).analyticAt
      (isOpen_ball.mem_nhds hp.2)).comp analyticAt_snd
  let φ : ℝ → ℂ := fun t ↦ ((max (0 : ℝ) (min 1 t) : ℝ) : ℂ)
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφ_mem : ∀ t : ℝ, φ t ∈ Metric.closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [mem_closedBall_zero_iff]; dsimp only [φ]
    rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (min_le_left 1 t)
  have hg_int : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Set.Ioc 0 1)) := by
    rw [← IntegrableOn]; exact integrableOn_const (by simp)
  have hleg2_an : AnalyticOnNhd ℂ
      (fun p : ℂ × ℂ ↦ diskIntegralZero (fun u ↦ Q (u, p.2)) p.1) U := by
    intro p hp
    let F : (ℂ × ℂ) × ℂ → ℂ := fun b ↦ b.1.1 * Q (b.2 * b.1.1, b.1.2)
    have hF_an : ∀ y ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ F (p, y) := fun y hy ↦ by
      have hyz : y * p.1 ∈ Metric.ball (0 : ℂ) r := by
        have hp1 : ‖p.1‖ < r := mem_ball_zero_iff.mp hp.1
        rw [mem_ball_zero_iff, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg p.1) (mem_closedBall_zero_iff.mp hy)).trans_lt hp1
      have hmap : AnalyticAt ℂ (fun b : (ℂ × ℂ) × ℂ ↦ (b.2 * b.1.1, b.1.2)) (p, y) :=
        (analyticAt_snd.mul (analyticAt_fst.comp analyticAt_fst)).prod
          (analyticAt_snd.comp analyticAt_fst)
      exact (analyticAt_fst.comp analyticAt_fst).mul
        ((hQ (y * p.1, p.2) ⟨hyz, hp.2⟩).comp_of_eq hmap rfl)
    refine (TauCeti.analyticAt_integral_smul (isCompact_closedBall (0 : ℂ) 1) hφ_cont
      hφ_mem hF_an hg_int).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [diskIntegralZero_def, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hφt : φ t = (t : ℂ) := by
      dsimp only [φ]; rw [min_eq_right ht.2, max_eq_right ht.1.le]
    simp [F, hφt]
  exact fun p hp ↦ (hleg1_an p hp).add (hleg2_an p hp)

private lemma hasDerivAt_grunskyGlobalLog_left_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r, dslope f ζ z ≠ 0)
    {z ζ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) (hζ : ζ ∈ Metric.ball (0 : ℂ) r) :
    HasDerivAt (fun w ↦ grunskyGlobalLog f w ζ)
      (deriv (dslope f ζ) z / dslope f ζ z) z := by
  have hd_q : DifferentiableOn ℂ (dslope f ζ) (Metric.ball 0 r) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hζ)).mpr hf
  have hd_div : DifferentiableOn ℂ (fun u ↦ deriv (dslope f ζ) u / dslope f ζ u)
      (Metric.ball 0 r) :=
    (hd_q.deriv isOpen_ball).div hd_q fun u hu ↦ hne u hu ζ hζ
  simpa [grunskyGlobalLog] using
    (hasDerivAt_diskIntegralZero hd_div hz).const_add
      (diskIntegralZero (fun u ↦ deriv (dslope f 0) u / dslope f 0 u) ζ)

private lemma exp_grunskyGlobalLog_ball {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hf'0 : deriv f 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r, dslope f ζ z ≠ 0)
    {z ζ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) (hζ : ζ ∈ Metric.ball (0 : ℂ) r) :
    Complex.exp (grunskyGlobalLog f z ζ) = dslope f ζ z := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr
  have hconst : ∀ w ∈ Metric.ball (0 : ℂ) r, ∀ v ∈ Metric.ball (0 : ℂ) r,
      dslope f v w * Complex.exp (-grunskyGlobalLog f w v) =
        dslope f v 0 * Complex.exp (-grunskyGlobalLog f 0 v) := fun w hw v hv ↦ by
    let k : ℂ → ℂ := fun u ↦ dslope f v u * Complex.exp (-grunskyGlobalLog f u v)
    have hq : DifferentiableOn ℂ (dslope f v) (Metric.ball 0 r) :=
      (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hv)).mpr hf
    have hk_d : ∀ u ∈ Metric.ball (0 : ℂ) r, HasDerivAt k 0 u := fun u hu ↦ by
      have hd1 := (hq.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
      have hd2 := (hasDerivAt_grunskyGlobalLog_left_ball hf hne hu hv).neg.cexp
      refine (hd1.mul hd2).congr_deriv ?_
      have hnev := hne u hu v hv; field_simp [hnev]; ring
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun u hu ↦ (hk_d u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hk_d u hu).deriv) hw h0
  have haxis : Complex.exp (grunskyGlobalLog f ζ 0) = dslope f 0 ζ := by
    have hc := hconst ζ hζ 0 h0
    simp only [dslope_same, hf'0, grunskyGlobalLog_zero_zero, neg_zero, Complex.exp_zero,
      mul_one] at hc
    rw [← one_mul (Complex.exp (grunskyGlobalLog f ζ 0)), ← hc, mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, mul_one]
  have hc := hconst z hz ζ hζ
  have hsym0 : dslope f ζ 0 = dslope f 0 ζ := grunskyDiffQuot_symm f 0 ζ
  rw [grunskyGlobalLog_zero_left_eq_zero_right, Complex.exp_neg (grunskyGlobalLog f ζ 0), haxis,
    hsym0, mul_inv_cancel₀ (hne ζ hζ 0 h0)] at hc
  rw [← one_mul (Complex.exp (grunskyGlobalLog f z ζ)), ← hc, mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, mul_one]

private lemma grunskyGlobalLog_symm_ball {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hf'0 : deriv f 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r, dslope f ζ z ≠ 0)
    {z ζ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) (hζ : ζ ∈ Metric.ball (0 : ℂ) r) :
    grunskyGlobalLog f z ζ = grunskyGlobalLog f ζ z := by
  have han := analyticOnNhd_grunskyGlobalLog_ball hr hf hne
  let Δ : ℂ → ℂ := fun w ↦ grunskyGlobalLog f w ζ - grunskyGlobalLog f ζ w
  have hΔ_diff : DifferentiableOn ℂ Δ (Metric.ball 0 r) := fun w hw ↦ by
    have h1 := ((han (w, ζ) ⟨hw, hζ⟩).comp_of_eq (analyticAt_id.prod analyticAt_const)
      rfl).differentiableAt
    have h2 := ((han (ζ, w) ⟨hζ, hw⟩).comp_of_eq (analyticAt_const.prod analyticAt_id)
      rfl).differentiableAt
    exact (h1.sub h2).differentiableWithinAt
  have hexp_Δ : ∀ w ∈ Metric.ball (0 : ℂ) r, Complex.exp (Δ w) = 1 := fun w hw ↦ by
    dsimp only [Δ]
    rw [Complex.exp_sub, exp_grunskyGlobalLog_ball hr hf hf'0 hne hw hζ,
      exp_grunskyGlobalLog_ball hr hf hf'0 hne hζ hw, ← grunskyDiffQuot_apply,
      ← grunskyDiffQuot_apply, grunskyDiffQuot_symm f w ζ, grunskyDiffQuot_apply,
      div_self (hne ζ hζ w hw)]
  have hΔ_deriv : ∀ w ∈ Metric.ball (0 : ℂ) r, deriv Δ w = 0 := fun w hw ↦ by
    have hd : HasDerivAt (fun u ↦ Complex.exp (Δ u))
        (Complex.exp (Δ w) * deriv Δ w) w :=
      ((hΔ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).cexp
    have hzero : HasDerivAt (fun u ↦ Complex.exp (Δ u)) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦ hexp_Δ u hu)
    have heq := hd.unique hzero
    rwa [hexp_Δ w hw, one_mul] at heq
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr
  have h0_eq : Δ 0 = 0 := sub_eq_zero.mpr (grunskyGlobalLog_zero_left_eq_zero_right f ζ)
  exact sub_eq_zero.mp ((isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected hΔ_diff hΔ_deriv hz h0).trans h0_eq)

private lemma exists_ball_dslope_mem_slitPlane {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r,
        dslope f ζ z ∈ Complex.slitPlane) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r,
        grunskyGlobalLog f z ζ = grunskyLocalLog f z ζ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf'_cont : ContinuousAt (deriv f) 0 :=
    ((hf.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds h0)).continuousAt
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ‖deriv f w - 1‖ < 1 / 2 := by
    have hlim : Tendsto (fun w ↦ ‖deriv f w - 1‖) (𝓝 0) (𝓝 0) := by
      simpa [hf.deriv_zero] using ((hf'_cont.sub (continuousAt_const (y := (1 : ℂ)))).norm).tendsto
    exact hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let r : ℝ := min r₀ (1 / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (by norm_num)
  have hr_le : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hf_r : DifferentiableOn ℂ f (Metric.ball 0 r) :=
    hf.differentiableOn.mono (Metric.ball_subset_ball hr_le)
  have hnorm_sub : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r,
      ‖dslope f ζ z - 1‖ ≤ 1 / 2 := fun z hz ζ hζ ↦ by
    rw [dslope_eq_segment_integral hf_r hz hζ]
    have h1 : (1 : ℂ) = ∫ _ in (0 : ℝ)..1, (1 : ℂ) := by simp
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ deriv f (ζ + (s : ℂ) * (z - ζ))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      exact (hf_r.deriv isOpen_ball).continuousOn.comp
        (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        fun s hs ↦ segment_mem_ball hz hζ hs
    rw [h1, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / 2)
      (f := fun s : ℝ ↦ deriv f (ζ + (s : ℂ) * (z - ζ)) - 1) (a := 0) (b := 1) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have hmem := segment_mem_ball hz hζ (Set.Ioc_subset_Icc_self hs)
        exact (hr₀_ball ((Metric.mem_ball.mp hmem).trans_le (min_le_left _ _))).le
    simpa using hle
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r,
      dslope f ζ z ∈ Complex.slitPlane := fun z hz ζ hζ ↦ by
    have hb := hnorm_sub z hz ζ hζ
    have hre : -(dslope f ζ z - 1).re ≤ ‖dslope f ζ z - 1‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.one_re] at hre
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r, dslope f ζ z ≠ 0 :=
    fun z hz ζ hζ ↦ Complex.slitPlane_ne_zero (hslit z hz ζ hζ)
  refine ⟨r, hr_pos, hr_le, hslit, fun z hz ζ hζ ↦ ?_⟩
  have hr0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr_pos
  have hleg : ∀ w ∈ Metric.ball (0 : ℂ) r, ∀ v ∈ Metric.ball (0 : ℂ) r,
      diskIntegralZero (fun u ↦ deriv (dslope f v) u / dslope f v u) w =
        Complex.log (dslope f v w) - Complex.log (dslope f v 0) := fun w hw v hv ↦ by
    have hq : DifferentiableOn ℂ (dslope f v) (Metric.ball 0 r) :=
      (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hv)).mpr hf_r
    have hdiv : DifferentiableOn ℂ (fun u ↦ deriv (dslope f v) u / dslope f v u)
        (Metric.ball 0 r) :=
      (hq.deriv isOpen_ball).div hq fun u hu ↦ hne u hu v hv
    let δ : ℂ → ℂ := fun u ↦
      diskIntegralZero (fun x ↦ deriv (dslope f v) x / dslope f v x) u -
        (Complex.log (dslope f v u) - Complex.log (dslope f v 0))
    have hδ : ∀ u ∈ Metric.ball (0 : ℂ) r, HasDerivAt δ 0 u := fun u hu ↦ by
      have hd1 := hasDerivAt_diskIntegralZero hdiv hu
      have hd2 : HasDerivAt (fun x ↦ Complex.log (dslope f v x))
          (deriv (dslope f v) u / dslope f v u) u :=
        ((Complex.hasDerivAt_log (hslit u hu v hv)).comp u
          ((hq.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt)).congr_deriv (by ring)
      exact (hd1.sub (hd2.sub_const (Complex.log (dslope f v 0)))).congr_deriv (by ring)
    have hδ0 : δ 0 = 0 := by simp [δ]
    exact sub_eq_zero.mp ((isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) r).isPreconnected
      (fun u hu ↦ (hδ u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hδ u hu).deriv) hw hr0_mem).trans hδ0)
  have hsym0 : dslope f 0 ζ = dslope f ζ 0 := grunskyDiffQuot_symm f ζ 0
  rw [grunskyGlobalLog_apply, grunskyLocalLog_apply, hleg ζ hζ 0 hr0_mem, hleg z hz ζ hζ,
    dslope_same, hf.deriv_zero, Complex.log_one, sub_zero, hsym0]; ring

private lemma taylorCoeffZero_eq_cauchyPowerSeries_apply_one {g : ℂ → ℂ} {r R : ℝ}
    (hR0 : 0 < R) (hRr : R < r) (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (n : ℕ) :
    Complex.taylorCoeffZero g n = cauchyPowerSeries g 0 R n (fun _ ↦ 1) := by
  lift R to NNReal using hR0.le
  have hR_pos : (0 : NNReal) < R := mod_cast hR0
  have hgR : DifferentiableOn ℂ g (Metric.closedBall 0 (R : ℝ)) :=
    hg.mono (Metric.closedBall_subset_ball hRr)
  have hfac := (hgR.hasFPowerSeriesOnBall hR_pos).factorial_smul (1 : ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at hfac
  rw [Complex.taylorCoeffZero_def, ← hfac,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma taylorCoeffZero_swap_of_analyticOnNhd {G : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r)) (p q : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ Complex.taylorCoeffZero (fun ζ ↦ G (z, ζ)) q) p =
      Complex.taylorCoeffZero (fun ζ ↦ Complex.taylorCoeffZero (fun z ↦ G (z, ζ)) p) q := by
  let R : ℝ := r / 2
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hRr : R < r := by dsimp [R]; linarith
  have hsub_sph : Metric.sphere (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) r :=
    Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hRr)
  let b : ℂ → ℂ := fun z ↦ Complex.taylorCoeffZero (fun ζ ↦ G (z, ζ)) q
  let c : ℂ → ℂ := fun ζ ↦ Complex.taylorCoeffZero (fun z ↦ G (z, ζ)) p
  have hb_eq : ∀ z ∈ Metric.ball (0 : ℂ) r,
      b z = cauchyPowerSeries (fun ζ ↦ G (z, ζ)) 0 R q (fun _ ↦ 1) := fun z hz ↦
    taylorCoeffZero_eq_cauchyPowerSeries_apply_one hR0 hRr
      (fun ζ hζ ↦ ((hG (z, ζ) ⟨hz, hζ⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.differentiableWithinAt) q
  have hc_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) r,
      c ζ = cauchyPowerSeries (fun z ↦ G (z, ζ)) 0 R p (fun _ ↦ 1) := fun ζ hζ ↦
    taylorCoeffZero_eq_cauchyPowerSeries_apply_one hR0 hRr
      (fun z hz ↦ ((hG (z, ζ) ⟨hz, hζ⟩).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.differentiableWithinAt) p
  have hb_an : AnalyticOnNhd ℂ b (Metric.ball 0 r) := by
    have han_cps := TauCeti.analyticOnNhd_cauchyPowerSeries_apply_one hR0
      (hG.mono (prod_mono subset_rfl hsub_sph)) q
    exact fun z hz ↦ (han_cps z hz).congr
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hb_eq w hw).symm)
  have hc_an : AnalyticOnNhd ℂ c (Metric.ball 0 r) := by
    have hG_swap : AnalyticOnNhd ℂ (fun x : ℂ × ℂ ↦ G (x.2, x.1))
        (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) :=
      fun x hx ↦ (hG (x.2, x.1) ⟨hx.2, hx.1⟩).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
    have han_cps := TauCeti.analyticOnNhd_cauchyPowerSeries_apply_one hR0
      (hG_swap.mono (prod_mono subset_rfl hsub_sph)) p
    exact fun ζ hζ ↦ (han_cps ζ hζ).congr
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun w hw ↦ (hc_eq w hw).symm)
  rw [taylorCoeffZero_eq_cauchyPowerSeries_apply_one hR0 hRr hb_an.differentiableOn p,
    taylorCoeffZero_eq_cauchyPowerSeries_apply_one hR0 hRr hc_an.differentiableOn q,
    cauchyPowerSeries_apply, cauchyPowerSeries_apply]
  simp only [one_div]
  have hb_sph : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      (z - 0)⁻¹ ^ p • (z - 0)⁻¹ • b z =
        (z - 0)⁻¹ ^ p • (z - 0)⁻¹ • cauchyPowerSeries (fun ζ ↦ G (z, ζ)) 0 R q (fun _ ↦ 1) :=
    fun z hz ↦ by rw [hb_eq z (hsub_sph hz)]
  have hc_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
      (ζ - 0)⁻¹ ^ q • (ζ - 0)⁻¹ • c ζ =
        (ζ - 0)⁻¹ ^ q • (ζ - 0)⁻¹ • cauchyPowerSeries (fun z ↦ G (z, ζ)) 0 R p (fun _ ↦ 1) :=
    fun ζ hζ ↦ by rw [hc_eq ζ (hsub_sph hζ)]
  rw [circleIntegral.integral_congr hR0.le hb_sph, circleIntegral.integral_congr hR0.le hc_sph]
  simp only [cauchyPowerSeries_apply, circleIntegral, sub_zero, smul_eq_mul, one_div]
  congr 1
  simp only [← intervalIntegral.integral_const_mul]
  let H : ℝ → ℝ → ℂ := fun θ φ ↦
    deriv (circleMap 0 R) θ *
      ((circleMap 0 R θ)⁻¹ ^ p * ((circleMap 0 R θ)⁻¹ *
        ((2 * Real.pi * Complex.I)⁻¹ * (deriv (circleMap 0 R) φ *
          ((circleMap 0 R φ)⁻¹ ^ q * ((circleMap 0 R φ)⁻¹ *
            G (circleMap 0 R θ, circleMap 0 R φ)))))))
  have hcirc_ne : ∀ t : ℝ, circleMap 0 R t ≠ 0 :=
    fun t ↦ ne_of_mem_sphere (circleMap_mem_sphere 0 hR0.le t) hR0.ne'
  have hd_circ_cont : Continuous (deriv (circleMap 0 R)) := by
    rw [funext (deriv_circleMap 0 R)]; fun_prop
  have hG_circ_cont : Continuous (fun x : ℝ × ℝ ↦ G (circleMap 0 R x.1, circleMap 0 R x.2)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((hG _ ⟨hsub_sph (circleMap_mem_sphere 0 hR0.le x.1),
        hsub_sph (circleMap_mem_sphere 0 hR0.le x.2)⟩).continuousAt).comp
        (((continuous_circleMap 0 R).comp continuous_fst).prodMk
          ((continuous_circleMap 0 R).comp continuous_snd)).continuousAt
  have hH_cont : Continuous H.uncurry := by
    dsimp only [Function.uncurry_def, H]
    refine (hd_circ_cont.comp continuous_fst).mul ?_
    refine ((((continuous_circleMap 0 R).comp continuous_fst).inv₀
      (fun x ↦ hcirc_ne x.1)).pow p).mul ?_
    refine (((continuous_circleMap 0 R).comp continuous_fst).inv₀
      (fun x ↦ hcirc_ne x.1)).mul ?_
    refine continuous_const.mul ((hd_circ_cont.comp continuous_snd).mul ?_)
    refine ((((continuous_circleMap 0 R).comp continuous_snd).inv₀
      (fun x ↦ hcirc_ne x.2)).pow q).mul ?_
    exact (((continuous_circleMap 0 R).comp continuous_snd).inv₀
      (fun x ↦ hcirc_ne x.2)).mul hG_circ_cont
  have hH_int : IntegrableOn H.uncurry
      (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) := by
    rw [uIoc_of_le Real.two_pi_pos.le]
    exact (hH_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  calc (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, H θ φ)
    _ = ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, H θ φ :=
        MeasureTheory.intervalIntegral_intervalIntegral_swap hH_int
    _ = _ := by
        refine intervalIntegral.integral_congr fun φ _ ↦
          intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp only [H]; ring

/-- Symmetry of the Grunsky coefficients $g_{p, q}(f) = g_{q, p}(f)$ for every normalized analytic
function `f` and all `p, q : ℕ`. -/
theorem grunskyCoeff_symm {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) (p q : ℕ) :
    grunskyCoeff f p q = grunskyCoeff f q p := by
  obtain ⟨r, hr_pos, hr_le, hslit, hglob_eq⟩ := exists_ball_dslope_mem_slitPlane hf
  have hf_r : DifferentiableOn ℂ f (Metric.ball 0 r) :=
    hf.differentiableOn.mono (Metric.ball_subset_ball hr_le)
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ζ ∈ Metric.ball (0 : ℂ) r, dslope f ζ z ≠ 0 :=
    fun z hz ζ hζ ↦ Complex.slitPlane_ne_zero (hslit z hz ζ hζ)
  have han : AnalyticOnNhd ℂ (fun x : ℂ × ℂ ↦ grunskyLocalLog f x.1 x.2)
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) :=
    (analyticOnNhd_grunskyGlobalLog_ball hr_pos hf_r hne).congr
      (isOpen_ball.prod isOpen_ball) fun x hx ↦ hglob_eq x.1 hx.1 x.2 hx.2
  rw [grunskyCoeff_def, grunskyCoeff_def]
  refine (taylorCoeffZero_swap_of_analyticOnNhd hr_pos han p q).trans ?_
  have heq : (fun ζ ↦ Complex.taylorCoeffZero (fun z ↦ grunskyLocalLog f z ζ) p) =
      fun ζ ↦ Complex.taylorCoeffZero (grunskyLocalLog f ζ) p :=
    funext fun ζ ↦ congrArg (fun g ↦ Complex.taylorCoeffZero g p)
      (funext fun z ↦ grunskyLocalLog_symm f z ζ)
  rw [heq]

/-- For schlicht `f` and fixed `ζ ∈ Metric.ball (0 : ℂ) 1`, `z ↦ grunskyGlobalLog f z ζ` is
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_grunskyGlobalLog_left {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z ↦ grunskyGlobalLog f z ζ) (Metric.ball 0 1) := by
  have han := analyticOnNhd_grunskyGlobalLog_ball one_pos hf.differentiableOn
    fun _ hz _ hw ↦ grunskyDiffQuot_ne_zero_of_isSchlicht hf hz hw
  exact fun z hz ↦
    ((han (z, ζ) ⟨hz, hζ⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
      |>.differentiableWithinAt

/-- Global exponential-logarithm identity on `Metric.ball 0 1` squared for schlicht `f`:
`Complex.exp (grunskyGlobalLog f z ζ) = grunskyDiffQuot f z ζ`. -/
theorem exp_grunskyGlobalLog {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp (grunskyGlobalLog f z ζ) = grunskyDiffQuot f z ζ :=
  exp_grunskyGlobalLog_ball one_pos hf.differentiableOn hf.deriv_zero
    (fun _ hu _ hw ↦ grunskyDiffQuot_ne_zero_of_isSchlicht hf hu hw) hz hζ

/-- Global symmetry `grunskyGlobalLog f z ζ = grunskyGlobalLog f ζ z` on `Metric.ball 0 1` squared
for schlicht `f`. -/
theorem grunskyGlobalLog_symm {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    grunskyGlobalLog f z ζ = grunskyGlobalLog f ζ z :=
  grunskyGlobalLog_symm_ball one_pos hf.differentiableOn hf.deriv_zero
    (fun _ hu _ hw ↦ grunskyDiffQuot_ne_zero_of_isSchlicht hf hu hw) hz hζ

/-- For schlicht `f` and fixed `z ∈ Metric.ball (0 : ℂ) 1`, `ζ ↦ grunskyGlobalLog f z ζ` is
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_grunskyGlobalLog_right {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun ζ ↦ grunskyGlobalLog f z ζ) (Metric.ball 0 1) :=
  (differentiableOn_grunskyGlobalLog_left hf hz).congr fun _ hζ ↦ grunskyGlobalLog_symm hf hz hζ

/-- Local germ agreement of `grunskyGlobalLog f` and `grunskyLocalLog f` near `(0, 0)` for
normalized analytic `f`. -/
theorem eventuallyEq_grunskyGlobalLog_grunskyLocalLog {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    (fun p : ℂ × ℂ ↦ grunskyGlobalLog f p.1 p.2) =ᶠ[𝓝 (0, 0)]
      fun p : ℂ × ℂ ↦ grunskyLocalLog f p.1 p.2 := by
  obtain ⟨r, hr_pos, _, _, heq⟩ := exists_ball_dslope_mem_slitPlane hf
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    ⟨mem_ball_self hr_pos, mem_ball_self hr_pos⟩] with p hp
  exact heq p.1 hp.1 p.2 hp.2

/-- Inner Maclaurin expansion of the `p`-th `z`-coefficient of `grunskyGlobalLog f` on
`Metric.ball (0 : ℂ) 1` for schlicht `f`. -/
theorem hasSum_grunskyCoeff_inner {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) (p : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun q : ℕ ↦ grunskyCoeff f p q * ζ ^ q)
      (Complex.taylorCoeffZero (fun w ↦ grunskyGlobalLog f w ζ) p) := by
  let c : ℂ → ℂ := fun w ↦ Complex.taylorCoeffZero (fun z ↦ grunskyGlobalLog f z w) p
  have han_G := analyticOnNhd_grunskyGlobalLog_ball one_pos hf.differentiableOn
    fun _ hz _ hw ↦ grunskyDiffQuot_ne_zero_of_isSchlicht hf hz hw
  have hG_swap : AnalyticOnNhd ℂ (fun x : ℂ × ℂ ↦ grunskyGlobalLog f x.2 x.1)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
    fun x hx ↦ (han_G (x.2, x.1) ⟨hx.2, hx.1⟩).comp_of_eq
      (analyticAt_snd.prod analyticAt_fst) rfl
  have hsub_sph : Metric.sphere (0 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hc_an : AnalyticOnNhd ℂ c (Metric.ball 0 1) := by
    have han_cps := TauCeti.analyticOnNhd_cauchyPowerSeries_apply_one
      (by norm_num : (0 : ℝ) < 1 / 2) (hG_swap.mono (prod_mono subset_rfl hsub_sph)) p
    exact fun w hw ↦ (han_cps w hw).congr (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
      fun u hu ↦ (taylorCoeffZero_eq_cauchyPowerSeries_apply_one (by norm_num) (by norm_num)
        (differentiableOn_grunskyGlobalLog_left hf hu) p).symm)
  obtain ⟨r, hr_pos, _, _, hglob_eq⟩ := exists_ball_dslope_mem_slitPlane hf.isNormalizedAnalytic
  have hc_ev : c =ᶠ[𝓝 (0 : ℂ)] fun w ↦ Complex.taylorCoeffZero (grunskyLocalLog f w) p := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with w hw
    have heq_r : Set.EqOn (fun z ↦ grunskyGlobalLog f z w) (grunskyLocalLog f w)
        (Metric.ball 0 r) := fun z hz ↦ by
      dsimp only
      rw [hglob_eq z hz w hw, grunskyLocalLog_symm]
    have hev_z : (fun z ↦ grunskyGlobalLog f z w) =ᶠ[𝓝 (0 : ℂ)] grunskyLocalLog f w :=
      heq_r.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
    dsimp only [c]
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, hev_z.iteratedDeriv_eq p]
  have hc_coeff : ∀ q : ℕ, Complex.taylorCoeffZero c q = grunskyCoeff f p q := fun q ↦ by
    rw [grunskyCoeff_symm hf.isNormalizedAnalytic p q, grunskyCoeff_def,
      Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, hc_ev.iteratedDeriv_eq q]
  exact (Complex.hasSum_taylorCoeffZero_mul_pow hc_an.differentiableOn hζ).congr_fun
    fun q ↦ by rw [hc_coeff q]

/-- Full `(p, q ≥ 0)` global Grunsky generating series on `Metric.ball 0 1` squared for every
schlicht function `f`. -/
theorem hasSum_grunskyGlobalLog {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun p : ℕ ↦ (∑' q : ℕ, grunskyCoeff f p q * ζ ^ q) * z ^ p)
      (grunskyGlobalLog f z ζ) :=
  (Complex.hasSum_taylorCoeffZero_mul_pow (differentiableOn_grunskyGlobalLog_left hf hζ)
    hz).congr_fun fun p ↦ by rw [(hasSum_grunskyCoeff_inner hf p hζ).tsum_eq]

/-- Pure mixed `(p, q ≥ 1)` global Grunsky generating series on `Metric.ball 0 1` squared for every
schlicht function `f`, converging to
`grunskyGlobalLog f z ζ - grunskyGlobalLog f z 0 - grunskyGlobalLog f 0 ζ`. -/
theorem hasSum_grunskyGlobalLog_mixed {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {z ζ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun p : ℕ ↦
      (∑' q : ℕ, grunskyCoeff f (p + 1) (q + 1) * ζ ^ (q + 1)) * z ^ (p + 1))
      (grunskyGlobalLog f z ζ - grunskyGlobalLog f z 0 - grunskyGlobalLog f 0 ζ) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let M : ℂ → ℂ := fun w ↦
    grunskyGlobalLog f w ζ - grunskyGlobalLog f w 0 - grunskyGlobalLog f 0 ζ
  have hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1) :=
    ((differentiableOn_grunskyGlobalLog_left hf hζ).sub
      (differentiableOn_grunskyGlobalLog_left hf h0)).sub (differentiableOn_const _)
  have hM0 : M 0 = 0 := by simp [M]
  have hshift_z := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorCoeffZero_mul_pow hM_diff hz)
  simp only [Finset.sum_range_one, Complex.taylorCoeffZero_zero, hM0, pow_zero, mul_one,
    sub_zero] at hshift_z
  refine hshift_z.congr_fun fun p ↦ ?_
  congr 1
  have hinner_ζ := (hasSum_nat_add_iff' 1).mpr (hasSum_grunskyCoeff_inner hf (p + 1) hζ)
  have hc0 : Complex.taylorCoeffZero (fun w ↦ grunskyGlobalLog f w 0) (p + 1) =
      grunskyCoeff f (p + 1) 0 := by
    have hts := (hasSum_grunskyCoeff_inner hf (p + 1) h0).tsum_eq.symm
    rw [tsum_eq_single 0 (fun q hq ↦ by simp [zero_pow hq]), pow_zero, mul_one] at hts
    exact hts
  simp only [Finset.sum_range_one, pow_zero, mul_one] at hinner_ζ
  rw [hinner_ζ.tsum_eq, ← hc0]
  have hd1 : ContDiffAt ℂ (p + 1) (fun w ↦ grunskyGlobalLog f w ζ) 0 :=
    ((differentiableOn_grunskyGlobalLog_left hf hζ).analyticOnNhd isOpen_ball 0 h0).contDiffAt
      |>.of_le le_top
  have hd2 : ContDiffAt ℂ (p + 1) (fun w ↦ grunskyGlobalLog f w 0) 0 :=
    ((differentiableOn_grunskyGlobalLog_left hf h0).analyticOnNhd isOpen_ball 0 h0).contDiffAt
      |>.of_le le_top
  dsimp only [M]
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def,
    iteratedDeriv_fun_sub (hd1.sub hd2) contDiffAt_const, iteratedDeriv_fun_sub hd1 hd2,
    iteratedDeriv_const]
  simp [sub_div]

/-- Axis-term witness: for the Koebe rotation $f(z) = z / (1 - z) \in \mathcal{S}$ at
$(z, \zeta) = (1 / 2, 0) \in \mathbb{D} \times \mathbb{D}$,
`grunskyLocalLog f (1 / 2) 0 = Complex.log 2 ≠ 0`. -/
theorem grunskyLocalLog_div_one_sub_half_zero :
    Complex.IsSchlicht (fun z : ℂ ↦ z / (1 - z)) ∧
      grunskyLocalLog (fun z : ℂ ↦ z / (1 - z)) (1 / 2) 0 = Complex.log 2 ∧
      Complex.log (2 : ℂ) ≠ 0 := by
  have hf : Complex.IsSchlicht (fun z : ℂ ↦ z / (1 - z)) := by
    simpa using (Complex.isBiUnivalent_div_one_sub_mul (c := (1 : ℂ)) (by norm_num)).isSchlicht
  have hd : dslope (fun z : ℂ ↦ z / (1 - z)) 0 (1 / 2) = 2 := by
    rw [dslope_of_ne _ (by norm_num), slope_def_field]; norm_num
  have hlog_ne : Complex.log (2 : ℂ) ≠ 0 := fun h0 ↦ by
    have hexp := Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)
    rw [h0, Complex.exp_zero] at hexp; norm_num at hexp
  exact ⟨hf, by rw [grunskyLocalLog_apply, hd], hlog_ne⟩

/-- At $(z, \zeta) = (1 / 2, 0)$, `grunskyGlobalLog (fun z ↦ z / (1 - z)) (1 / 2) 0 ≠ 0`,
confirming that the pure mixed `(p, q ≥ 1)` sum requires subtracting the axis terms. -/
theorem grunskyGlobalLog_div_one_sub_half_zero_ne_zero :
    grunskyGlobalLog (fun z : ℂ ↦ z / (1 - z)) (1 / 2) 0 ≠ 0 := by
  obtain ⟨hf, _, _⟩ := grunskyLocalLog_div_one_sub_half_zero
  intro h0
  have hexp := exp_grunskyGlobalLog hf
    (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ Metric.ball 0 1)
    (mem_ball_self one_pos)
  rw [h0, Complex.exp_zero, grunskyDiffQuot_of_ne _ (by norm_num)] at hexp
  norm_num at hexp

end GrunskyKernelAndSeries

/-! ### 2. Exact initial Grunsky coefficient formulas -/

section InitialGrunskyIdentities

private lemma taylorCoeffZero_dslope_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (k : ℕ) :
    Complex.taylorCoeffZero (dslope g 0) k = Complex.taylorCoeffZero g (k + 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq : DifferentiableOn ℂ (dslope g 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hg
  have hq_cd : ContDiffAt ℂ (k + 1) (dslope g 0) 0 :=
    ((hq.analyticOnNhd isOpen_ball) 0 h0).contDiffAt.of_le le_top
  have hprod : (fun z : ℂ ↦ z * dslope g 0 z) = fun z ↦ g z - g 0 :=
    funext fun z ↦ by simpa [smul_eq_mul] using sub_smul_dslope g 0 z
  have hmul := iteratedDeriv_fun_mul (n := k + 1) (f := fun z : ℂ ↦ z) (g := dslope g 0)
    (contDiffAt_id (x := (0 : ℂ))) hq_cd
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hmul
  have hzero : ∀ i ∈ Finset.range k,
      ((k + 1).choose (i + 2) : ℂ) * iteratedDeriv (i + 2) (fun z : ℂ ↦ z) 0 *
        iteratedDeriv (k + 1 - (i + 2)) (dslope g 0) 0 = 0 := fun i _ ↦ by
    rw [iteratedDeriv_fun_id_zero]; simp
  rw [Finset.sum_eq_zero hzero, zero_add, Nat.choose_zero_right, Nat.choose_one_right] at hmul
  simp only [iteratedDeriv_fun_id_zero, Nat.reduceEqDiff, ↓reduceIte, mul_zero, zero_mul,
    add_zero, mul_one, zero_add, Nat.add_sub_cancel] at hmul
  have hg_cd : ContDiffAt ℂ (k + 1) g 0 :=
    ((hg.analyticOnNhd isOpen_ball) 0 h0).contDiffAt.of_le le_top
  have hsub := iteratedDeriv_fun_sub (n := k + 1) hg_cd (contDiffAt_const (c := g 0))
  rw [iteratedDeriv_const] at hsub
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero] at hsub
  have hit : iteratedDeriv (k + 1) g 0 = ((k + 1 : ℕ) : ℂ) * iteratedDeriv k (dslope g 0) 0 := by
    rw [← hsub, ← hprod, hmul]
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, hit, Nat.factorial_succ,
    Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]

private lemma dslope_tower_spec {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) ∧
      DifferentiableOn ℂ (dslope (dslope f 0) 0) (Metric.ball 0 1) ∧
      DifferentiableOn ℂ (dslope (dslope (dslope f 0) 0) 0) (Metric.ball 0 1) ∧
      dslope f 0 0 = 1 ∧
      deriv (dslope f 0) 0 = Complex.taylorCoeffZero f 2 ∧
      dslope (dslope f 0) 0 0 = Complex.taylorCoeffZero f 2 ∧
      deriv (dslope (dslope f 0) 0) 0 = Complex.taylorCoeffZero f 3 ∧
      dslope (dslope (dslope f 0) 0) 0 0 = Complex.taylorCoeffZero f 3 ∧
      deriv (dslope (dslope (dslope f 0) 0) 0) 0 = Complex.taylorCoeffZero f 4 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF₁_d : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hf.differentiableOn
  have hF₂_d : DifferentiableOn ℂ (dslope (dslope f 0) 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hF₁_d
  have hF₃_d : DifferentiableOn ℂ (dslope (dslope (dslope f 0) 0) 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hF₂_d
  refine ⟨hF₁_d, hF₂_d, hF₃_d, by simp [dslope_same, hf.deriv_zero],
    by rw [← Complex.taylorCoeffZero_one, taylorCoeffZero_dslope_zero hf.differentiableOn 1],
    by rw [← Complex.taylorCoeffZero_zero (dslope (dslope f 0) 0),
         taylorCoeffZero_dslope_zero hF₁_d 0, taylorCoeffZero_dslope_zero hf.differentiableOn 1],
    by rw [← Complex.taylorCoeffZero_one, taylorCoeffZero_dslope_zero hF₁_d 1,
         taylorCoeffZero_dslope_zero hf.differentiableOn 2],
    by rw [← Complex.taylorCoeffZero_zero (dslope (dslope (dslope f 0) 0) 0),
         taylorCoeffZero_dslope_zero hF₂_d 0, taylorCoeffZero_dslope_zero hF₁_d 1,
         taylorCoeffZero_dslope_zero hf.differentiableOn 2],
    by rw [← Complex.taylorCoeffZero_one, taylorCoeffZero_dslope_zero hF₂_d 1,
         taylorCoeffZero_dslope_zero hF₁_d 2, taylorCoeffZero_dslope_zero hf.differentiableOn 3]⟩

private lemma deriv_and_second_deriv_dslope_at_zero {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f z 0 = dslope f 0 z ∧
      deriv (dslope f z) 0 = dslope (dslope f 0) 0 z ∧
      deriv (deriv (dslope f z)) 0 = 2 * dslope (dslope (dslope f 0) 0) 0 z := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨_, _, _, hF₁_0, _, hF₂_0, _, hF₃_0, _⟩ := dslope_tower_spec hf
  have hq0 : dslope f z 0 = dslope f 0 z := grunskyDiffQuot_symm f 0 z
  have hq_an : AnalyticAt ℂ (dslope f z) 0 :=
    (((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz)).mpr
      hf.differentiableOn).analyticAt (isOpen_ball.mem_nhds h0))
  have hf_an : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hsmul : (fun ζ ↦ (ζ - z) * dslope f z ζ) = fun ζ ↦ f ζ - f z :=
    funext fun ζ ↦ by simpa [smul_eq_mul] using sub_smul_dslope f z ζ
  have hd1_ev : (fun ζ ↦ dslope f z ζ + (ζ - z) * deriv (dslope f z) ζ) =ᶠ[𝓝 (0 : ℂ)] deriv f := by
    filter_upwards [hq_an.eventually_analyticAt, hf_an.eventually_analyticAt] with ζ hqζ hfζ
    have hL : HasDerivAt (fun w ↦ (w - z) * dslope f z w)
        (dslope f z ζ + (ζ - z) * deriv (dslope f z) ζ) ζ :=
      (((hasDerivAt_id' ζ).sub_const z).mul hqζ.differentiableAt.hasDerivAt).congr_deriv (by ring)
    exact (hsmul ▸ hL).deriv.symm.trans (hfζ.differentiableAt.hasDerivAt.sub_const (f z)).deriv
  have hrel1 : z * deriv (dslope f z) 0 = dslope f 0 z - 1 := by
    have h := hd1_ev.self_of_nhds; dsimp only at h
    rw [hq0, hf.deriv_zero] at h; linear_combination -h
  have hrel2 : z * deriv (deriv (dslope f z)) 0 = 2 * deriv (dslope f z) 0 -
      2 * Complex.taylorCoeffZero f 2 := by
    have hd2L : HasDerivAt (fun ζ ↦ dslope f z ζ + (ζ - z) * deriv (dslope f z) ζ)
        (deriv (dslope f z) 0 + (1 * deriv (dslope f z) 0 + (0 - z) * deriv (deriv (dslope f z)) 0))
        0 :=
      hq_an.differentiableAt.hasDerivAt.add
        (((hasDerivAt_id' (0 : ℂ)).sub_const z).mul hq_an.deriv.differentiableAt.hasDerivAt)
    have hEq := hd2L.deriv.symm.trans hd1_ev.deriv_eq
    have ha2 : deriv (deriv f) 0 = 2 * Complex.taylorCoeffZero f 2 := by
      rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]; ring
    rw [ha2] at hEq; linear_combination -hEq
  by_cases hz0 : z = 0
  · subst hz0
    have hd2F₁ : deriv (deriv (dslope f 0)) 0 = 2 * Complex.taylorCoeffZero f 3 := by
      have hc := taylorCoeffZero_dslope_zero hf.differentiableOn 2
      rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one] at hc
      linear_combination 2 * hc
    exact ⟨hq0, by rw [dslope_same], by rw [hd2F₁, hF₃_0]⟩
  · have hq'0 : deriv (dslope f z) 0 = dslope (dslope f 0) 0 z := by
      rw [dslope_of_ne _ hz0, slope_def_field, hF₁_0, sub_zero, ← hrel1,
        mul_div_cancel_left₀ _ hz0]
    have hq''0 : deriv (deriv (dslope f z)) 0 = 2 * dslope (dslope (dslope f 0) 0) 0 z := by
      rw [dslope_of_ne _ hz0, slope_def_field, hF₂_0, sub_zero]
      rw [hq'0] at hrel2
      rw [show 2 * ((dslope (dslope f 0) 0 z - Complex.taylorCoeffZero f 2) / z) =
        (2 * dslope (dslope f 0) 0 z - 2 * Complex.taylorCoeffZero f 2) / z by ring,
        ← hrel2, mul_div_cancel_left₀ _ hz0]
    exact ⟨hq0, hq'0, hq''0⟩

private lemma grunskyLocalLog_taylor_one_two_eventuallyEq {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    (fun z ↦ Complex.taylorCoeffZero (grunskyLocalLog f z) 1) =ᶠ[𝓝 (0 : ℂ)]
        (fun z ↦ dslope (dslope f 0) 0 z / dslope f 0 z) ∧
      (fun z ↦ Complex.taylorCoeffZero (grunskyLocalLog f z) 2) =ᶠ[𝓝 (0 : ℂ)]
        (fun z ↦ dslope (dslope (dslope f 0) 0) 0 z / dslope f 0 z -
          (1 / 2 : ℂ) * (dslope (dslope f 0) 0 z / dslope f 0 z) ^ 2) := by
  obtain ⟨r, hr_pos, hr_le, hslit, _⟩ := exists_ball_dslope_mem_slitPlane hf
  have h0_r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr_pos
  refine ⟨?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds h0_r] with z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr_le hz
    obtain ⟨hq0, hq'0, _⟩ := deriv_and_second_deriv_dslope_at_zero hf hz1
    have hq_diff : DifferentiableOn ℂ (dslope f z) (Metric.ball 0 r) :=
      ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz1)).mpr
        hf.differentiableOn).mono (Metric.ball_subset_ball hr_le)
    have hsym : grunskyLocalLog f z = fun ζ ↦ Complex.log (dslope f z ζ) :=
      funext fun ζ ↦ by rw [grunskyLocalLog_symm, grunskyLocalLog_apply]
    have hd_log : HasDerivAt (fun ζ ↦ Complex.log (dslope f z ζ))
        (deriv (dslope f z) 0 / dslope f z 0) 0 :=
      ((Complex.hasDerivAt_log (hslit 0 h0_r z hz)).comp 0
        ((hq_diff.differentiableAt (isOpen_ball.mem_nhds h0_r)).hasDerivAt)).congr_deriv (by ring)
    rw [hsym, Complex.taylorCoeffZero_one, hd_log.deriv, hq0, hq'0]
  · filter_upwards [isOpen_ball.mem_nhds h0_r] with z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr_le hz
    obtain ⟨hq0, hq'0, hq''0⟩ := deriv_and_second_deriv_dslope_at_zero hf hz1
    have hq_diff : DifferentiableOn ℂ (dslope f z) (Metric.ball 0 r) :=
      ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz1)).mpr
        hf.differentiableOn).mono (Metric.ball_subset_ball hr_le)
    have hsym : grunskyLocalLog f z = fun ζ ↦ Complex.log (dslope f z ζ) :=
      funext fun ζ ↦ by rw [grunskyLocalLog_symm, grunskyLocalLog_apply]
    have hd_ev : deriv (fun ζ ↦ Complex.log (dslope f z ζ)) =ᶠ[𝓝 (0 : ℂ)]
        fun ζ ↦ deriv (dslope f z) ζ / dslope f z ζ := by
      filter_upwards [isOpen_ball.mem_nhds h0_r] with ζ hζ
      have hdζ : HasDerivAt (fun w ↦ Complex.log (dslope f z w))
          (deriv (dslope f z) ζ / dslope f z ζ) ζ :=
        ((Complex.hasDerivAt_log (hslit ζ hζ z hz)).comp ζ
          ((hq_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt)).congr_deriv (by ring)
      exact hdζ.deriv
    have hq0_ne : dslope f z 0 ≠ 0 := Complex.slitPlane_ne_zero (hslit 0 h0_r z hz)
    have hd2 : HasDerivAt (fun ζ ↦ deriv (dslope f z) ζ / dslope f z ζ)
        ((deriv (deriv (dslope f z)) 0 * dslope f z 0 -
          deriv (dslope f z) 0 * deriv (dslope f z) 0) / dslope f z 0 ^ 2) 0 :=
      (((hq_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds h0_r)).hasDerivAt).div
        ((hq_diff.differentiableAt (isOpen_ball.mem_nhds h0_r)).hasDerivAt) hq0_ne
    have h0_ne' : dslope f 0 z ≠ 0 := hq0 ▸ hq0_ne
    rw [hsym, Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one,
      hd_ev.deriv_eq, hd2.deriv, hq0, hq'0, hq''0]
    field_simp [h0_ne']

/-- Axis Grunsky coefficient $g_{1, 0}(f) = a_2$ for normalized analytic `f`. -/
theorem grunskyCoeff_one_zero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyCoeff f 1 0 = Complex.taylorCoeffZero f 2 := by
  obtain ⟨r, hr_pos, _, hslit, _⟩ := exists_ball_dslope_mem_slitPlane hf
  obtain ⟨hF₁, _, _, hF₁_0, hdF₁, _, _, _, _⟩ := dslope_tower_spec hf
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0_r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr_pos
  have hd : HasDerivAt (fun z ↦ Complex.log (dslope f 0 z))
      (deriv (dslope f 0) 0 / dslope f 0 0) 0 :=
    ((Complex.hasDerivAt_log (hslit 0 h0_r 0 h0_r)).comp 0
      ((hF₁.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt)).congr_deriv (by ring)
  rw [grunskyCoeff_def]
  simp only [Complex.taylorCoeffZero_zero, grunskyLocalLog_apply]
  rw [Complex.taylorCoeffZero_one, hd.deriv, hdF₁, hF₁_0, div_one]

/-- Axis Grunsky coefficient $g_{0, 1}(f) = a_2$ for normalized analytic `f`. -/
theorem grunskyCoeff_zero_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyCoeff f 0 1 = Complex.taylorCoeffZero f 2 := by
  rw [grunskyCoeff_symm hf 0 1, grunskyCoeff_one_zero hf]

/-- Initial Grunsky coefficient identity $g_{1, 1}(f) = a_3 - a_2^2$ for every normalized analytic
function `f`. -/
theorem grunskyCoeff_one_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyCoeff f 1 1 = Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hF₁_d, hF₂_d, _, hF₁_0, hdF₁, hF₂_0, hdF₂, _, _⟩ := dslope_tower_spec hf
  have hd_quot : HasDerivAt (fun z ↦ dslope (dslope f 0) 0 z / dslope f 0 z) _ 0 :=
    ((hF₂_d.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt).div
      ((hF₁_d.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt)
      (by rw [hF₁_0]; exact one_ne_zero)
  obtain ⟨hev1, _⟩ := grunskyLocalLog_taylor_one_two_eventuallyEq hf
  rw [grunskyCoeff_def, Complex.taylorCoeffZero_one, hev1.deriv_eq, hd_quot.deriv, hF₁_0, hdF₁,
    hF₂_0, hdF₂]
  ring

/-- Relation between $g_{1, 1}(f)$ and the third-order Schippers (Schwarzian) functional at `0`:
$g_{1, 1}(f) = \frac{1}{6} \sigma_3(f)(0)$. -/
theorem grunskyCoeff_one_one_eq_schippersDeriv {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyCoeff f 1 1 = (1 / 6 : ℂ) * schippersDeriv 3 f 0 := by
  rw [grunskyCoeff_one_one hf, schippersDeriv_three_zero hf]; ring

/-- Initial Grunsky coefficient identity $g_{1, 2}(f) = a_4 - 2 a_2 a_3 + a_2^3$ for every
normalized analytic function `f`. -/
theorem grunskyCoeff_one_two {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyCoeff f 1 2 =
      Complex.taylorCoeffZero f 4 -
        2 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero f 3 +
        Complex.taylorCoeffZero f 2 ^ 3 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hF₁_d, hF₂_d, hF₃_d, hF₁_0, hdF₁, hF₂_0, hdF₂, hF₃_0, hdF₃⟩ := dslope_tower_spec hf
  have h1_ne : dslope f 0 0 ≠ 0 := by rw [hF₁_0]; exact one_ne_zero
  have hd_q1 : HasDerivAt (fun z ↦ dslope (dslope (dslope f 0) 0) 0 z / dslope f 0 z) _ 0 :=
    ((hF₃_d.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt).div
      ((hF₁_d.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt) h1_ne
  have hd_q2 : HasDerivAt (fun z ↦ dslope (dslope f 0) 0 z / dslope f 0 z) _ 0 :=
    ((hF₂_d.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt).div
      ((hF₁_d.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt) h1_ne
  have hd_tot : HasDerivAt
      (fun z ↦ dslope (dslope (dslope f 0) 0) 0 z / dslope f 0 z -
        (1 / 2 : ℂ) * (dslope (dslope f 0) 0 z / dslope f 0 z) ^ 2) _ 0 :=
    hd_q1.sub ((hd_q2.pow 2).const_mul (1 / 2 : ℂ))
  obtain ⟨_, hev2⟩ := grunskyLocalLog_taylor_one_two_eventuallyEq hf
  rw [grunskyCoeff_def, Complex.taylorCoeffZero_one, hev2.deriv_eq, hd_tot.deriv, hF₁_0, hdF₁,
    hF₂_0, hdF₂, hF₃_0, hdF₃]
  ring

/-- Relation between $g_{1, 2}(f)$, $\sigma_4(f)(0)$, and $g_{1, 1}(f)$:
$g_{1, 2}(f) = \frac{1}{24} \sigma_4(f)(0) + a_2 g_{1, 1}(f)$. -/
theorem grunskyCoeff_one_two_eq_schippersDeriv {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyCoeff f 1 2 =
      (1 / 24 : ℂ) * schippersDeriv 4 f 0 +
        Complex.taylorCoeffZero f 2 * grunskyCoeff f 1 1 := by
  rw [grunskyCoeff_one_two hf, schippersDeriv_four_zero hf, grunskyCoeff_one_one hf]; ring

/-- Symmetry specialization $g_{2, 1}(f) = g_{1, 2}(f)$ for normalized analytic `f`. -/
theorem grunskyCoeff_two_one {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    grunskyCoeff f 2 1 = grunskyCoeff f 1 2 :=
  grunskyCoeff_symm hf 2 1

end InitialGrunskyIdentities

/-! ### 3. Initial Grunsky bounds and repaired sharp maxima for lune classes -/

section LuneGrunskyBounds

/-- Sharp upper bound $|g_{1, 1}(f)| \le 1 / 2$ for every lune-starlike function
$f \in \mathcal{S}_{\leftmoon}^*$. -/
theorem IsLuneStarlike.norm_grunskyCoeff_one_one_le {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    ‖grunskyCoeff f 1 1‖ ≤ 1 / 2 := by
  rw [grunskyCoeff_one_one_eq_schippersDeriv hf.isNormalizedAnalytic, norm_mul]
  have h16 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
  rw [h16]; linarith [hf.norm_schippersDeriv_three_zero_le]

/-- Exact value $g_{1, 1}(f_1) = 1 / 2$ for `luneStarlikeExtremalThree`. -/
theorem grunskyCoeff_luneStarlikeExtremalThree_one_one :
    grunskyCoeff luneStarlikeExtremalThree 1 1 = 1 / 2 := by
  rw [grunskyCoeff_one_one_eq_schippersDeriv
    isLuneStarlike_luneStarlikeExtremalThree.isNormalizedAnalytic,
    schippersDeriv_three_luneStarlikeExtremalThree_zero]; ring

/-- Sharp attainment $|g_{1, 1}(f_1)| = 1 / 2$ for `luneStarlikeExtremalThree`. -/
theorem norm_grunskyCoeff_luneStarlikeExtremalThree_one_one :
    ‖grunskyCoeff luneStarlikeExtremalThree 1 1‖ = 1 / 2 := by
  rw [grunskyCoeff_luneStarlikeExtremalThree_one_one]; norm_num

/-- Triangle-inequality upper bound
$|g_{1, 2}(f)| \le \frac{2}{3}\sqrt{\frac{2}{7}} + \frac{1}{2}$ for every
$f \in \mathcal{S}_{\leftmoon}^*$. -/
theorem IsLuneStarlike.norm_grunskyCoeff_one_two_le {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    ‖grunskyCoeff f 1 2‖ ≤ (2 / 3) * Real.sqrt (2 / 7) + 1 / 2 := by
  rw [grunskyCoeff_one_two_eq_schippersDeriv hf.isNormalizedAnalytic]
  have htri := norm_add_le ((1 / 24 : ℂ) * schippersDeriv 4 f 0)
    (Complex.taylorCoeffZero f 2 * grunskyCoeff f 1 1)
  rw [norm_mul, norm_mul, show ‖(1 / 24 : ℂ)‖ = 1 / 24 by norm_num] at htri
  have hprod : ‖Complex.taylorCoeffZero f 2‖ * ‖grunskyCoeff f 1 1‖ ≤ 1 * (1 / 2) :=
    mul_le_mul hf.norm_taylorCoeffZero_two_le hf.norm_grunskyCoeff_one_one_le (norm_nonneg _)
      zero_le_one
  linarith [hf.norm_schippersDeriv_four_zero_le]

/-- Exact sharp upper bound $|g_{1, 2}(f)| \le 1 / 3$ for every lune-starlike function
$f \in \mathcal{S}_{\leftmoon}^*$. -/
theorem IsLuneStarlike.norm_grunskyCoeff_one_two_le_sharp {f : ℂ → ℂ} (hf : IsLuneStarlike f) :
    ‖grunskyCoeff f 1 2‖ ≤ 1 / 3 := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := exists_caratheodory_coeff_of_isLuneStarlike hf
  have hrew : grunskyCoeff f 1 2 =
      (1 / 6 : ℂ) * (Complex.taylorCoeffZero p 3 -
        (5 / 4 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        (5 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3) := by
    rw [grunskyCoeff_one_two hf.isNormalizedAnalytic, ha2, ha3, ha4]; ring
  rw [hrew, norm_mul, show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num]
  linarith [norm_caratheodory_cubic_five_fourths_five_sixteenths_le hp]

/-- Threefold-symmetric lune-starlike extremal `luneStarlikeRealize (fun z ↦ z ^ 3)` attaining
$|g_{1, 2}| = 1 / 3$ on $\mathcal{S}_{\leftmoon}^*$. -/
noncomputable def luneStarlikeGrunskyExtremal : ℂ → ℂ := luneStarlikeRealize (fun z ↦ z ^ 3)

/-- Definitional formula for `luneStarlikeGrunskyExtremal`. -/
theorem luneStarlikeGrunskyExtremal_def :
    luneStarlikeGrunskyExtremal = luneStarlikeRealize (fun z ↦ z ^ 3) := by rfl

private lemma isSchwarzMap_cube : Complex.IsSchwarzMap (fun z : ℂ ↦ z ^ 3) := by
  refine Complex.isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow 3, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

/-- `luneStarlikeGrunskyExtremal` belongs to `IsLuneStarlike`. -/
theorem isLuneStarlike_luneStarlikeGrunskyExtremal :
    IsLuneStarlike luneStarlikeGrunskyExtremal := by
  rw [luneStarlikeGrunskyExtremal_def]
  exact isLuneStarlike_luneStarlikeRealize isSchwarzMap_cube

private lemma taylorCoeffZero_mul_deriv_succ {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (m : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ z * deriv g z) (m + 1) =
      ((m + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero g (m + 1) := by
  have hd : DifferentiableOn ℂ (fun z ↦ z * deriv g z) (Metric.ball 0 1) :=
    differentiableOn_id.mul (hg.deriv isOpen_ball)
  have hds : dslope (fun z ↦ z * deriv g z) 0 = deriv g := funext fun z ↦ by
    by_cases hz : z = 0
    · subst hz; rw [dslope_same]
      exact ((hasDerivAt_id' (0 : ℂ)).mul (((hg.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt)).deriv.trans (by ring)
    · rw [dslope_of_ne _ hz, slope_def_field]; simp [mul_div_cancel_left₀ _ hz]
  rw [← taylorCoeffZero_dslope_zero hd m, hds, Complex.taylorCoeffZero_def,
    Complex.taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul,
    ← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]

private lemma eqOn_luneStarlikeGrunskyExtremal_mul_deriv :
    Set.EqOn luneStarlikeGrunskyExtremal (fun z ↦ z * deriv luneConvexExtremalFour z)
      (Metric.ball 0 1) := fun z hz ↦ by
  dsimp only
  rw [luneStarlikeGrunskyExtremal_def, luneStarlikeRealize_def, luneConvexExtremalFour_def,
    deriv_luneConvexRealize isSchwarzMap_cube hz]

/-- Exact value $g_{1, 2} = 1 / 3$ for `luneStarlikeGrunskyExtremal`. -/
theorem grunskyCoeff_luneStarlikeGrunskyExtremal_one_two :
    grunskyCoeff luneStarlikeGrunskyExtremal 1 2 = 1 / 3 := by
  have hg := isLuneConvex_luneConvexExtremalFour.isNormalizedAnalytic.differentiableOn
  have ha2 : Complex.taylorCoeffZero luneStarlikeGrunskyExtremal 2 = 0 := by
    rw [Complex.taylorCoeffZero_congr_ball eqOn_luneStarlikeGrunskyExtremal_mul_deriv 2,
      taylorCoeffZero_mul_deriv_succ hg 1, taylorCoeffZero_luneConvexExtremalFour_two]; simp
  have ha3 : Complex.taylorCoeffZero luneStarlikeGrunskyExtremal 3 = 0 := by
    rw [Complex.taylorCoeffZero_congr_ball eqOn_luneStarlikeGrunskyExtremal_mul_deriv 3,
      taylorCoeffZero_mul_deriv_succ hg 2, taylorCoeffZero_luneConvexExtremalFour_three]; simp
  have ha4 : Complex.taylorCoeffZero luneStarlikeGrunskyExtremal 4 = 1 / 3 := by
    rw [Complex.taylorCoeffZero_congr_ball eqOn_luneStarlikeGrunskyExtremal_mul_deriv 4,
      taylorCoeffZero_mul_deriv_succ hg 3, taylorCoeffZero_luneConvexExtremalFour_four]; norm_num
  rw [grunskyCoeff_one_two isLuneStarlike_luneStarlikeGrunskyExtremal.isNormalizedAnalytic,
    ha2, ha3, ha4]; ring

/-- Sharp attainment $|g_{1, 2}| = 1 / 3$ for `luneStarlikeGrunskyExtremal`. -/
theorem norm_grunskyCoeff_luneStarlikeGrunskyExtremal_one_two :
    ‖grunskyCoeff luneStarlikeGrunskyExtremal 1 2‖ = 1 / 3 := by
  rw [grunskyCoeff_luneStarlikeGrunskyExtremal_one_two]; norm_num

/-- Strict gap between the exact sharp maximum $1 / 3$ of $|g_{1, 2}|$ on
$\mathcal{S}_{\leftmoon}^*$ and the triangle-inequality upper bound
$\frac{2}{3}\sqrt{\frac{2}{7}} + \frac{1}{2}$. -/
theorem luneStarlike_grunsky_one_two_strict_gap :
    (1 / 3 : ℝ) < (2 / 3) * Real.sqrt (2 / 7) + 1 / 2 := by
  have hs : 0 < Real.sqrt (2 / 7) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Non-attainment refutation on $\mathcal{S}_{\leftmoon}^*$: no function in `IsLuneStarlike`
attains $|g_{1, 2}(f)| = \frac{2}{3}\sqrt{\frac{2}{7}} + \frac{1}{2}$. -/
theorem not_exists_isLuneStarlike_norm_grunskyCoeff_one_two_eq_paper_bound :
    ¬ ∃ f : ℂ → ℂ, IsLuneStarlike f ∧
      ‖grunskyCoeff f 1 2‖ = (2 / 3) * Real.sqrt (2 / 7) + 1 / 2 := by
  rintro ⟨f, hf, heq⟩
  linarith [hf.norm_grunskyCoeff_one_two_le_sharp, luneStarlike_grunsky_one_two_strict_gap]

/-- Sharp upper bound $|g_{1, 1}(f)| \le 1 / 6$ for every lune-convex function
$f \in \mathcal{C}_{\leftmoon}$. -/
theorem IsLuneConvex.norm_grunskyCoeff_one_one_le {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    ‖grunskyCoeff f 1 1‖ ≤ 1 / 6 := by
  rw [grunskyCoeff_one_one_eq_schippersDeriv hf.isNormalizedAnalytic, norm_mul,
    show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num]
  linarith [hf.norm_schippersDeriv_three_zero_le]

/-- Exact value $g_{1, 1}(f_3) = 1 / 6$ for `luneConvexExtremalThree`. -/
theorem grunskyCoeff_luneConvexExtremalThree_one_one :
    grunskyCoeff luneConvexExtremalThree 1 1 = 1 / 6 := by
  rw [grunskyCoeff_one_one_eq_schippersDeriv
    isLuneConvex_luneConvexExtremalThree.isNormalizedAnalytic,
    schippersDeriv_three_luneConvexExtremalThree_zero]; ring

/-- Sharp attainment $|g_{1, 1}(f_3)| = 1 / 6$ for `luneConvexExtremalThree`. -/
theorem norm_grunskyCoeff_luneConvexExtremalThree_one_one :
    ‖grunskyCoeff luneConvexExtremalThree 1 1‖ = 1 / 6 := by
  rw [grunskyCoeff_luneConvexExtremalThree_one_one]; norm_num

/-- Triangle-inequality upper bound $|g_{1, 2}(f)| \le 1 / 6$ for every
$f \in \mathcal{C}_{\leftmoon}$. -/
theorem IsLuneConvex.norm_grunskyCoeff_one_two_le {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    ‖grunskyCoeff f 1 2‖ ≤ 1 / 6 := by
  rw [grunskyCoeff_one_two_eq_schippersDeriv hf.isNormalizedAnalytic]
  have htri := norm_add_le ((1 / 24 : ℂ) * schippersDeriv 4 f 0)
    (Complex.taylorCoeffZero f 2 * grunskyCoeff f 1 1)
  rw [norm_mul, norm_mul, show ‖(1 / 24 : ℂ)‖ = 1 / 24 by norm_num] at htri
  have hprod : ‖Complex.taylorCoeffZero f 2‖ * ‖grunskyCoeff f 1 1‖ ≤ (1 / 2) * (1 / 6) :=
    mul_le_mul hf.norm_taylorCoeffZero_two_le hf.norm_grunskyCoeff_one_one_le (norm_nonneg _)
      (by norm_num)
  linarith [hf.norm_schippersDeriv_four_zero_le]

/-- Exact sharp upper bound $|g_{1, 2}(f)| \le 1 / 12$ for every lune-convex function
$f \in \mathcal{C}_{\leftmoon}$. -/
theorem IsLuneConvex.norm_grunskyCoeff_one_two_le_sharp {f : ℂ → ℂ} (hf : IsLuneConvex f) :
    ‖grunskyCoeff f 1 2‖ ≤ 1 / 12 := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := exists_caratheodory_coeff_of_isLuneConvex hf
  have hrew : grunskyCoeff f 1 2 =
      (1 / 24 : ℂ) * (Complex.taylorCoeffZero p 3 -
        (3 / 4 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        (1 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3) := by
    rw [grunskyCoeff_one_two hf.isNormalizedAnalytic, ha2, ha3, ha4]; ring
  rw [hrew, norm_mul, show ‖(1 / 24 : ℂ)‖ = 1 / 24 by norm_num]
  linarith [norm_caratheodory_cubic_three_fourths_one_sixteenth_le hp]

/-- Exact value $g_{1, 2}(f_4) = 1 / 12$ for `luneConvexExtremalFour`. -/
theorem grunskyCoeff_luneConvexExtremalFour_one_two :
    grunskyCoeff luneConvexExtremalFour 1 2 = 1 / 12 := by
  rw [grunskyCoeff_one_two isLuneConvex_luneConvexExtremalFour.isNormalizedAnalytic,
    taylorCoeffZero_luneConvexExtremalFour_two, taylorCoeffZero_luneConvexExtremalFour_three,
    taylorCoeffZero_luneConvexExtremalFour_four]; ring

/-- Sharp attainment $|g_{1, 2}(f_4)| = 1 / 12$ for `luneConvexExtremalFour`. -/
theorem norm_grunskyCoeff_luneConvexExtremalFour_one_two :
    ‖grunskyCoeff luneConvexExtremalFour 1 2‖ = 1 / 12 := by
  rw [grunskyCoeff_luneConvexExtremalFour_one_two]; norm_num

/-- Non-attainment refutation on $\mathcal{C}_{\leftmoon}$: no function in `IsLuneConvex` attains
$|g_{1, 2}(f)| = 1 / 6$. -/
theorem not_exists_isLuneConvex_norm_grunskyCoeff_one_two_eq_one_sixth :
    ¬ ∃ f : ℂ → ℂ, IsLuneConvex f ∧ ‖grunskyCoeff f 1 2‖ = 1 / 6 := by
  rintro ⟨f, hf, heq⟩
  linarith [hf.norm_grunskyCoeff_one_two_le_sharp]

end LuneGrunskyBounds

/-! ### 4. Initial Grunsky bounds for bean class and complete `IsGreatest` / `sSup` summary -/

section BeanGrunskyAndTableOne

/-- Sharp upper bound $|g_{1, 1}(f)| \le 1 / 6$ for every bean bounded-turning function
$f \in \mathcal{BT}_{\mathfrak{B}}$. -/
theorem IsBeanBoundedTurning.norm_grunskyCoeff_one_one_le {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ‖grunskyCoeff f 1 1‖ ≤ 1 / 6 := by
  rw [grunskyCoeff_one_one_eq_schippersDeriv hf.isNormalizedAnalytic, norm_mul,
    show ‖(1 / 6 : ℂ)‖ = 1 / 6 by norm_num]
  linarith [hf.norm_schippersDeriv_three_zero_le]

/-- Exact value $g_{1, 1}(f_5) = 1 / 6$ for `beanExtremalThree`. -/
theorem grunskyCoeff_beanExtremalThree_one_one :
    grunskyCoeff beanExtremalThree 1 1 = 1 / 6 := by
  rw [grunskyCoeff_one_one_eq_schippersDeriv
    isBeanBoundedTurning_beanExtremalThree.isNormalizedAnalytic,
    schippersDeriv_three_beanExtremalThree_zero]; ring

/-- Sharp attainment $|g_{1, 1}(f_5)| = 1 / 6$ for `beanExtremalThree`. -/
theorem norm_grunskyCoeff_beanExtremalThree_one_one :
    ‖grunskyCoeff beanExtremalThree 1 1‖ = 1 / 6 := by
  rw [grunskyCoeff_beanExtremalThree_one_one]; norm_num

/-- Triangle-inequality upper bound $|g_{1, 2}(f)| \le 1 / 6$ for every
$f \in \mathcal{BT}_{\mathfrak{B}}$. -/
theorem IsBeanBoundedTurning.norm_grunskyCoeff_one_two_le {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ‖grunskyCoeff f 1 2‖ ≤ 1 / 6 := by
  rw [grunskyCoeff_one_two_eq_schippersDeriv hf.isNormalizedAnalytic]
  have htri := norm_add_le ((1 / 24 : ℂ) * schippersDeriv 4 f 0)
    (Complex.taylorCoeffZero f 2 * grunskyCoeff f 1 1)
  rw [norm_mul, norm_mul, show ‖(1 / 24 : ℂ)‖ = 1 / 24 by norm_num] at htri
  have hprod : ‖Complex.taylorCoeffZero f 2‖ * ‖grunskyCoeff f 1 1‖ ≤ (1 / 4) * (1 / 6) :=
    mul_le_mul hf.norm_taylorCoeffZero_two_le hf.norm_grunskyCoeff_one_one_le (norm_nonneg _)
      (by norm_num)
  linarith [hf.norm_schippersDeriv_four_zero_le]

/-- Exact sharp upper bound $|g_{1, 2}(f)| \le 1 / 8$ for every bean bounded-turning function
$f \in \mathcal{BT}_{\mathfrak{B}}$. -/
theorem IsBeanBoundedTurning.norm_grunskyCoeff_one_two_le_sharp {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ‖grunskyCoeff f 1 2‖ ≤ 1 / 8 := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := exists_caratheodory_coeff_of_isBeanBoundedTurning hf
  have hrew : grunskyCoeff f 1 2 =
      (1 / 16 : ℂ) * (Complex.taylorCoeffZero p 3 -
        (19 / 12 : ℂ) * Complex.taylorCoeffZero p 1 * Complex.taylorCoeffZero p 2 +
        (9 / 16 : ℂ) * Complex.taylorCoeffZero p 1 ^ 3) := by
    rw [grunskyCoeff_one_two hf.isNormalizedAnalytic, ha2, ha3, ha4]; ring
  rw [hrew, norm_mul, show ‖(1 / 16 : ℂ)‖ = 1 / 16 by norm_num]
  linarith [norm_caratheodory_cubic_bean_grunsky_le hp]

/-- Exact value $g_{1, 2}(f_6) = 1 / 8$ for `beanExtremalFour`. -/
theorem grunskyCoeff_beanExtremalFour_one_two :
    grunskyCoeff beanExtremalFour 1 2 = 1 / 8 := by
  rw [grunskyCoeff_one_two isBeanBoundedTurning_beanExtremalFour.isNormalizedAnalytic,
    taylorCoeffZero_beanExtremalFour_two, taylorCoeffZero_beanExtremalFour_three,
    taylorCoeffZero_beanExtremalFour_four]; ring

/-- Sharp attainment $|g_{1, 2}(f_6)| = 1 / 8$ for `beanExtremalFour`. -/
theorem norm_grunskyCoeff_beanExtremalFour_one_two :
    ‖grunskyCoeff beanExtremalFour 1 2‖ = 1 / 8 := by
  rw [grunskyCoeff_beanExtremalFour_one_two]; norm_num

/-- Non-attainment refutation on $\mathcal{BT}_{\mathfrak{B}}$: no function in
`IsBeanBoundedTurning` attains $|g_{1, 2}(f)| = 1 / 6$. -/
theorem not_exists_isBeanBoundedTurning_norm_grunskyCoeff_one_two_eq_one_sixth :
    ¬ ∃ f : ℂ → ℂ, IsBeanBoundedTurning f ∧ ‖grunskyCoeff f 1 2‖ = 1 / 6 := by
  rintro ⟨f, hf, heq⟩
  linarith [hf.norm_grunskyCoeff_one_two_le_sharp]

/-- Exact `IsGreatest` characterization of $\max_{f \in \mathcal{S}_{\leftmoon}^*} |g_{1, 1}(f)| =
1 / 2$. -/
theorem isGreatest_luneStarlike_norm_grunskyCoeff_one_one :
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsLuneStarlike f ∧ ‖grunskyCoeff f 1 1‖ = r} (1 / 2) :=
  ⟨⟨luneStarlikeExtremalThree, isLuneStarlike_luneStarlikeExtremalThree,
      norm_grunskyCoeff_luneStarlikeExtremalThree_one_one⟩,
    by rintro _ ⟨f, hf, rfl⟩; exact hf.norm_grunskyCoeff_one_one_le⟩

/-- Exact `IsGreatest` characterization of $\max_{f \in \mathcal{S}_{\leftmoon}^*} |g_{1, 2}(f)| =
1 / 3$. -/
theorem isGreatest_luneStarlike_norm_grunskyCoeff_one_two :
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsLuneStarlike f ∧ ‖grunskyCoeff f 1 2‖ = r} (1 / 3) :=
  ⟨⟨luneStarlikeGrunskyExtremal, isLuneStarlike_luneStarlikeGrunskyExtremal,
      norm_grunskyCoeff_luneStarlikeGrunskyExtremal_one_two⟩,
    by rintro _ ⟨f, hf, rfl⟩; exact hf.norm_grunskyCoeff_one_two_le_sharp⟩

/-- Exact `IsGreatest` characterization of $\max_{f \in \mathcal{C}_{\leftmoon}} |g_{1, 1}(f)| =
1 / 6$. -/
theorem isGreatest_luneConvex_norm_grunskyCoeff_one_one :
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsLuneConvex f ∧ ‖grunskyCoeff f 1 1‖ = r} (1 / 6) :=
  ⟨⟨luneConvexExtremalThree, isLuneConvex_luneConvexExtremalThree,
      norm_grunskyCoeff_luneConvexExtremalThree_one_one⟩,
    by rintro _ ⟨f, hf, rfl⟩; exact hf.norm_grunskyCoeff_one_one_le⟩

/-- Exact `IsGreatest` characterization of $\max_{f \in \mathcal{C}_{\leftmoon}} |g_{1, 2}(f)| =
1 / 12$. -/
theorem isGreatest_luneConvex_norm_grunskyCoeff_one_two :
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsLuneConvex f ∧ ‖grunskyCoeff f 1 2‖ = r} (1 / 12) :=
  ⟨⟨luneConvexExtremalFour, isLuneConvex_luneConvexExtremalFour,
      norm_grunskyCoeff_luneConvexExtremalFour_one_two⟩,
    by rintro _ ⟨f, hf, rfl⟩; exact hf.norm_grunskyCoeff_one_two_le_sharp⟩

/-- Exact `IsGreatest` characterization of $\max_{f \in \mathcal{BT}_{\mathfrak{B}}} |g_{1, 1}(f)| =
1 / 6$. -/
theorem isGreatest_beanBoundedTurning_norm_grunskyCoeff_one_one :
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsBeanBoundedTurning f ∧ ‖grunskyCoeff f 1 1‖ = r} (1 / 6) :=
  ⟨⟨beanExtremalThree, isBeanBoundedTurning_beanExtremalThree,
      norm_grunskyCoeff_beanExtremalThree_one_one⟩,
    by rintro _ ⟨f, hf, rfl⟩; exact hf.norm_grunskyCoeff_one_one_le⟩

/-- Exact `IsGreatest` characterization of $\max_{f \in \mathcal{BT}_{\mathfrak{B}}} |g_{1, 2}(f)| =
1 / 8$. -/
theorem isGreatest_beanBoundedTurning_norm_grunskyCoeff_one_two :
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsBeanBoundedTurning f ∧ ‖grunskyCoeff f 1 2‖ = r} (1 / 8) :=
  ⟨⟨beanExtremalFour, isBeanBoundedTurning_beanExtremalFour,
      norm_grunskyCoeff_beanExtremalFour_one_two⟩,
    by rintro _ ⟨f, hf, rfl⟩; exact hf.norm_grunskyCoeff_one_two_le_sharp⟩

/-- Exact supremum $\sup_{f \in \mathcal{S}_{\leftmoon}^*} |g_{1, 1}(f)| = 1 / 2$. -/
theorem sSup_luneStarlike_norm_grunskyCoeff_one_one :
    sSup {r : ℝ | ∃ f : ℂ → ℂ, IsLuneStarlike f ∧ ‖grunskyCoeff f 1 1‖ = r} = 1 / 2 :=
  isGreatest_luneStarlike_norm_grunskyCoeff_one_one.isLUB.csSup_eq
    ⟨_, isGreatest_luneStarlike_norm_grunskyCoeff_one_one.1⟩

/-- Exact supremum $\sup_{f \in \mathcal{S}_{\leftmoon}^*} |g_{1, 2}(f)| = 1 / 3$. -/
theorem sSup_luneStarlike_norm_grunskyCoeff_one_two :
    sSup {r : ℝ | ∃ f : ℂ → ℂ, IsLuneStarlike f ∧ ‖grunskyCoeff f 1 2‖ = r} = 1 / 3 :=
  isGreatest_luneStarlike_norm_grunskyCoeff_one_two.isLUB.csSup_eq
    ⟨_, isGreatest_luneStarlike_norm_grunskyCoeff_one_two.1⟩

/-- Exact supremum $\sup_{f \in \mathcal{C}_{\leftmoon}} |g_{1, 1}(f)| = 1 / 6$. -/
theorem sSup_luneConvex_norm_grunskyCoeff_one_one :
    sSup {r : ℝ | ∃ f : ℂ → ℂ, IsLuneConvex f ∧ ‖grunskyCoeff f 1 1‖ = r} = 1 / 6 :=
  isGreatest_luneConvex_norm_grunskyCoeff_one_one.isLUB.csSup_eq
    ⟨_, isGreatest_luneConvex_norm_grunskyCoeff_one_one.1⟩

/-- Exact supremum $\sup_{f \in \mathcal{C}_{\leftmoon}} |g_{1, 2}(f)| = 1 / 12$. -/
theorem sSup_luneConvex_norm_grunskyCoeff_one_two :
    sSup {r : ℝ | ∃ f : ℂ → ℂ, IsLuneConvex f ∧ ‖grunskyCoeff f 1 2‖ = r} = 1 / 12 :=
  isGreatest_luneConvex_norm_grunskyCoeff_one_two.isLUB.csSup_eq
    ⟨_, isGreatest_luneConvex_norm_grunskyCoeff_one_two.1⟩

/-- Exact supremum $\sup_{f \in \mathcal{BT}_{\mathfrak{B}}} |g_{1, 1}(f)| = 1 / 6$. -/
theorem sSup_beanBoundedTurning_norm_grunskyCoeff_one_one :
    sSup {r : ℝ | ∃ f : ℂ → ℂ, IsBeanBoundedTurning f ∧ ‖grunskyCoeff f 1 1‖ = r} = 1 / 6 :=
  isGreatest_beanBoundedTurning_norm_grunskyCoeff_one_one.isLUB.csSup_eq
    ⟨_, isGreatest_beanBoundedTurning_norm_grunskyCoeff_one_one.1⟩

/-- Exact supremum $\sup_{f \in \mathcal{BT}_{\mathfrak{B}}} |g_{1, 2}(f)| = 1 / 8$. -/
theorem sSup_beanBoundedTurning_norm_grunskyCoeff_one_two :
    sSup {r : ℝ | ∃ f : ℂ → ℂ, IsBeanBoundedTurning f ∧ ‖grunskyCoeff f 1 2‖ = r} = 1 / 8 :=
  isGreatest_beanBoundedTurning_norm_grunskyCoeff_one_two.isLUB.csSup_eq
    ⟨_, isGreatest_beanBoundedTurning_norm_grunskyCoeff_one_two.1⟩

/-- Complete sharp summary of initial Grunsky coefficient maxima across $\mathcal{S}_{\leftmoon}^*$,
$\mathcal{C}_{\leftmoon}$, and $\mathcal{BT}_{\mathfrak{B}}$. -/
theorem initial_grunsky_table_one_sharp_bounds :
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsLuneStarlike f ∧ ‖grunskyCoeff f 1 1‖ = r} (1 / 2) ∧
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsLuneStarlike f ∧ ‖grunskyCoeff f 1 2‖ = r} (1 / 3) ∧
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsLuneConvex f ∧ ‖grunskyCoeff f 1 1‖ = r} (1 / 6) ∧
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsLuneConvex f ∧ ‖grunskyCoeff f 1 2‖ = r} (1 / 12) ∧
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsBeanBoundedTurning f ∧ ‖grunskyCoeff f 1 1‖ = r} (1 / 6) ∧
    IsGreatest {r : ℝ | ∃ f : ℂ → ℂ, IsBeanBoundedTurning f ∧ ‖grunskyCoeff f 1 2‖ = r} (1 / 8) :=
  ⟨isGreatest_luneStarlike_norm_grunskyCoeff_one_one,
    isGreatest_luneStarlike_norm_grunskyCoeff_one_two,
    isGreatest_luneConvex_norm_grunskyCoeff_one_one,
    isGreatest_luneConvex_norm_grunskyCoeff_one_two,
    isGreatest_beanBoundedTurning_norm_grunskyCoeff_one_one,
    isGreatest_beanBoundedTurning_norm_grunskyCoeff_one_two⟩

end BeanGrunskyAndTableOne

end Papers.arxiv_2608_06667
