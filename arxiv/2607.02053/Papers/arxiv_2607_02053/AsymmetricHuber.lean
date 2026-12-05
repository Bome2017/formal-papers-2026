module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-En Tsai, Ilyas Fatkhullin, Liang
   Zhang, Niao He, "Lower Bounds for Anytime Acceleration of Gradient Descent",
   arXiv:2607.02053, https://arxiv.org/abs/2607.02053. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02053.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Asymmetric Huber Functions and Stepsize Magnitude Bounds

Formalization of the asymmetric Huber construction and stepsize magnitude bounds from
`asymmetric_huber.tex` (arXiv:2607.02053):

1. **Asymmetric Huber function and clamped derivative (`asymHuber`, `asymHuberDeriv`)**:
   piecewise quadratic-linear function on `[-ε, δ]`, recovery of the symmetric Huber function
   `Optimization.huber` when `ε = δ`, global differentiability, convexity, `1`-Lipschitz
   gradient, and uniqueness of the minimizer at `0` when `0 < ε` and `0 < δ`.
2. **Gradient descent trajectory on `asymHuber`**:
   explicit induction along the positive linear ray `[δ, ∞)` up to step `m`, single quadratic
   overshoot at step `m` onto `-(η m - 1) * δ`, and progression along `(-∞, -ε]` through step
   `n + 1`.
3. **Worst-case rate lower bounds and stepsize magnitude bounds**:
   both 1D (`fnRateDim 1`, `gradRateDim 1`) and unrestricted (`fnRate`, `gradRate`) lower bounds
   for any `m ∈ [1, n]` with `1 < η m`, upper bounds on `η n`, and an explicit witness showing
   that permuting `(1, 3)` to `(3, 1)` changes these lower bounds while preserving `quadRate`.

## Main declarations

- **Asymmetric Huber**: `asymHuber`, `asymHuber_def`, `asymHuber_of_ge`, `asymHuber_of_ge_abs`,
  `asymHuber_of_mem_Icc`, `asymHuber_of_le_neg`, `asymHuber_of_le_neg_abs`, `asymHuber_neg`,
  `asymHuber_eq_huber`, `asymHuber_zero`, `asymHuber_nonneg`, `asymHuber_pos_of_ne_zero`,
  `asymHuberDeriv`, `asymHuberDeriv_def`, `asymHuberDeriv_of_ge`, `asymHuberDeriv_of_mem_Icc`,
  `asymHuberDeriv_of_le_neg`, `asymHuberDeriv_eq_huberDeriv`, `asymHuberDeriv_neg`,
  `asymHuberDeriv_zero`, `monotone_asymHuberDeriv`, `hasDerivAt_asymHuber`, `convexOn_asymHuber`,
  `hasLipschitzGrad_asymHuber`, `isMinOn_asymHuber_zero`, `isMinOn_asymHuber_iff`,
  `minimizerSet_asymHuber`.
- **Trajectory**: `gdStepSeq_asymHuberDeriv_of_le`, `gdStepSeq_asymHuberDeriv_at_m`,
  `gdStepSeq_asymHuberDeriv_at_succ_m`, `gdStepSeq_asymHuberDeriv_of_succ_m_le`.
- **Rate and stepsize bounds**: `asymHuber_le_fnRateDim_one`, `asymHuber_le_fnRate`,
  `asymHuber_le_gradRateDim_one`, `asymHuber_le_gradRate`,
  `step_le_one_add_mul_sqrt_fnRateDim_one`, `step_le_one_add_mul_sqrt_fnRate`,
  `step_le_one_add_sqrt_mul_sqrt_gradRateDim_one`, `step_le_one_add_sqrt_mul_sqrt_gradRate`,
  `asymHuber_non_permutation_invariant_witness`.

## Source correspondence

Read against `asymmetric_huber.tex`:

- `\label{eq:asymmetric_huber}`: `asymHuber`, `asymHuber_eq_huber`, `hasLipschitzGrad_asymHuber`,
  `convexOn_asymHuber`, `minimizerSet_asymHuber`.
- `\label{lem:asymmetric_huber}`:
  `asymHuber_le_fnRateDim_one`, `asymHuber_le_fnRate`, `asymHuber_le_gradRateDim_one`,
  `asymHuber_le_gradRate`.
- `\label{lem:asymmetric_huber}`:
  `step_le_one_add_mul_sqrt_fnRateDim_one`, `step_le_one_add_mul_sqrt_fnRate`,
  `step_le_one_add_sqrt_mul_sqrt_gradRateDim_one`, `step_le_one_add_sqrt_mul_sqrt_gradRate`.
- Remark on non-permutation-invariance: `asymHuber_non_permutation_invariant_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2607_02053

/-! ### 1. Asymmetric Huber function and clamped derivative -/

section AsymHuber

/-- The `1`-smooth convex asymmetric Huber function with negative threshold `-ε` and positive
threshold `δ`: quadratic `(1 / 2) * x ^ 2` on `[-ε, δ]` and affine outside. -/
noncomputable def asymHuber (ε δ x : ℝ) : ℝ :=
  if δ ≤ x then δ * |x| - δ ^ 2 / 2
  else if -ε ≤ x then (1 / 2 : ℝ) * x ^ 2
  else ε * |x| - ε ^ 2 / 2

/-- Defining formula for `asymHuber`. -/
theorem asymHuber_def (ε δ x : ℝ) :
    asymHuber ε δ x =
      if δ ≤ x then δ * |x| - δ ^ 2 / 2
      else if -ε ≤ x then (1 / 2 : ℝ) * x ^ 2
      else ε * |x| - ε ^ 2 / 2 := rfl

/-- Evaluation of `asymHuber` on the upper ray `δ ≤ x` in `|x|` form. -/
theorem asymHuber_of_ge_abs {ε δ x : ℝ} (hx : δ ≤ x) :
    asymHuber ε δ x = δ * |x| - δ ^ 2 / 2 := by
  rw [asymHuber_def, ite_eq_left_iff.2 (fun h ↦ False.elim (h hx))]

/-- Evaluation of `asymHuber` on the upper ray `δ ≤ x` when `0 ≤ δ`. -/
@[simp, grind =]
theorem asymHuber_of_ge {ε δ x : ℝ} (hδ : 0 ≤ δ) (hx : δ ≤ x) :
    asymHuber ε δ x = δ * x - δ ^ 2 / 2 := by
  rw [asymHuber_of_ge_abs hx, abs_of_nonneg (hδ.trans hx)]

/-- Evaluation of `asymHuber` in the quadratic regime `x ∈ [-ε, δ]` when `0 ≤ δ`. -/
theorem asymHuber_of_mem_Icc {ε δ x : ℝ} (hδ : 0 ≤ δ) (hx : x ∈ Set.Icc (-ε) δ) :
    asymHuber ε δ x = (1 / 2 : ℝ) * x ^ 2 := by
  rw [asymHuber_def]
  split_ifs with h1 h2
  · have hxe : x = δ := le_antisymm hx.2 h1
    subst hxe; rw [abs_of_nonneg hδ]; ring
  · rfl
  · exact False.elim (h2 hx.1)

/-- Evaluation of `asymHuber` on the lower ray `x ≤ -ε` in signed form when `0 ≤ ε, 0 ≤ δ`. -/
theorem asymHuber_of_le_neg {ε δ x : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hx : x ≤ -ε) :
    asymHuber ε δ x = -ε * x - ε ^ 2 / 2 := by
  rw [asymHuber_def]
  split_ifs with h1 h2
  · have hε0 : ε = 0 := by linarith
    have hδ0 : δ = 0 := by linarith
    have hx0 : x = 0 := by linarith
    simp [hε0, hδ0, hx0]
  · have hxε : x = -ε := le_antisymm hx h2
    subst hxε; ring
  · rw [abs_of_nonpos (by linarith)]; ring

/-- Evaluation of `asymHuber` on the lower ray `x ≤ -ε` in `|x|` form when `0 ≤ ε, 0 ≤ δ`. -/
theorem asymHuber_of_le_neg_abs {ε δ x : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hx : x ≤ -ε) :
    asymHuber ε δ x = ε * |x| - ε ^ 2 / 2 := by
  rw [asymHuber_of_le_neg hε hδ hx, abs_of_nonpos (by linarith)]; ring

/-- Reflection symmetry `asymHuber ε δ (-x) = asymHuber δ ε x` for `0 ≤ ε, 0 ≤ δ`. -/
theorem asymHuber_neg {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (x : ℝ) :
    asymHuber ε δ (-x) = asymHuber δ ε x := by
  rcases le_total δ (-x) with h1 | h1
  · rw [asymHuber_of_ge_abs h1, abs_neg, asymHuber_of_le_neg_abs hδ hε (by linarith)]
  · rcases le_total (-ε) (-x) with h2 | h2
    · rw [asymHuber_of_mem_Icc hδ ⟨h2, h1⟩, asymHuber_of_mem_Icc hε ⟨by linarith, by linarith⟩]
      ring
    · rw [asymHuber_of_le_neg_abs hε hδ h2, abs_neg, asymHuber_of_ge_abs (by linarith)]

/-- When `ε = δ ≥ 0`, `asymHuber δ δ` recovers the symmetric Huber function
`Optimization.huber δ`. -/
theorem asymHuber_eq_huber {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    asymHuber δ δ x = Optimization.huber δ x := by
  rcases le_total δ x with h1 | h1
  · rcases h1.eq_or_lt with rfl | hlt
    · rw [asymHuber_of_ge hδ le_rfl, Optimization.huber_of_abs_le (by rw [abs_of_nonneg hδ])]
      ring
    · rw [asymHuber_of_ge_abs hlt.le,
        Optimization.huber_of_lt_abs (lt_of_lt_of_le hlt (le_abs_self x))]
      ring
  · rcases le_total (-δ) x with h2 | h2
    · rw [asymHuber_of_mem_Icc hδ ⟨h2, h1⟩, Optimization.huber_of_abs_le (abs_le.2 ⟨h2, h1⟩)]
    · rcases h2.eq_or_lt with rfl | hlt
      · rw [asymHuber_of_le_neg hδ hδ le_rfl,
          Optimization.huber_of_abs_le (by rw [abs_neg, abs_of_nonneg hδ])]
        ring
      · rw [asymHuber_of_le_neg_abs hδ hδ hlt.le,
          Optimization.huber_of_lt_abs (by rw [abs_of_nonpos (by linarith)]; linarith)]
        ring

/-- Value of `asymHuber` at `0` for `0 ≤ ε, 0 ≤ δ`. -/
theorem asymHuber_zero {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : asymHuber ε δ 0 = 0 := by
  rw [asymHuber_of_mem_Icc hδ ⟨by linarith, hδ⟩]; ring

/-- Global nonnegativity of `asymHuber ε δ x` for `0 ≤ ε, 0 ≤ δ`. -/
theorem asymHuber_nonneg {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (x : ℝ) :
    0 ≤ asymHuber ε δ x := by
  rcases le_total δ x with h1 | h1
  · rw [asymHuber_of_ge hδ h1]; nlinarith
  · rcases le_total (-ε) x with h2 | h2
    · rw [asymHuber_of_mem_Icc hδ ⟨h2, h1⟩]; positivity
    · rw [asymHuber_of_le_neg hε hδ h2]; nlinarith

/-- Strict positivity of `asymHuber ε δ x` away from `0` when `0 < ε` and `0 < δ`. -/
theorem asymHuber_pos_of_ne_zero {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {x : ℝ} (hx : x ≠ 0) :
    0 < asymHuber ε δ x := by
  rcases le_total δ x with h1 | h1
  · rw [asymHuber_of_ge hδ.le h1]; nlinarith
  · rcases le_total (-ε) x with h2 | h2
    · rw [asymHuber_of_mem_Icc hδ.le ⟨h2, h1⟩]; positivity
    · rw [asymHuber_of_le_neg hε.le hδ.le h2]; nlinarith

/-- Clamped derivative `max (-ε) (min δ x)` of `asymHuber ε δ`. -/
noncomputable def asymHuberDeriv (ε δ x : ℝ) : ℝ := max (-ε) (min δ x)

/-- Defining formula for `asymHuberDeriv`. -/
theorem asymHuberDeriv_def (ε δ x : ℝ) : asymHuberDeriv ε δ x = max (-ε) (min δ x) := rfl

/-- Evaluation of `asymHuberDeriv` on the upper ray `δ ≤ x` when `0 ≤ ε, 0 ≤ δ`. -/
@[simp, grind =]
theorem asymHuberDeriv_of_ge {ε δ x : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hx : δ ≤ x) :
    asymHuberDeriv ε δ x = δ := by
  rw [asymHuberDeriv_def, min_eq_left hx, max_eq_right (by linarith)]

/-- Evaluation of `asymHuberDeriv` in the quadratic regime `x ∈ [-ε, δ]`. -/
theorem asymHuberDeriv_of_mem_Icc {ε δ x : ℝ} (hx : x ∈ Set.Icc (-ε) δ) :
    asymHuberDeriv ε δ x = x := by
  rw [asymHuberDeriv_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Evaluation of `asymHuberDeriv` on the lower ray `x ≤ -ε` when `0 ≤ ε, 0 ≤ δ`. -/
@[simp, grind =]
theorem asymHuberDeriv_of_le_neg {ε δ x : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hx : x ≤ -ε) :
    asymHuberDeriv ε δ x = -ε := by
  rw [asymHuberDeriv_def, min_eq_right (by linarith), max_eq_left hx]

/-- When `ε = δ`, `asymHuberDeriv δ δ` equals `Optimization.huberDeriv δ`. -/
theorem asymHuberDeriv_eq_huberDeriv (δ x : ℝ) :
    asymHuberDeriv δ δ x = Optimization.huberDeriv δ x := by
  rw [asymHuberDeriv_def, Optimization.huberDeriv_def]

/-- Reflection identity `asymHuberDeriv ε δ (-x) = -asymHuberDeriv δ ε x` for `0 ≤ ε, 0 ≤ δ`. -/
theorem asymHuberDeriv_neg {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (x : ℝ) :
    asymHuberDeriv ε δ (-x) = -asymHuberDeriv δ ε x := by
  rcases le_total δ (-x) with h1 | h1
  · rw [asymHuberDeriv_of_ge hε hδ h1, asymHuberDeriv_of_le_neg hδ hε (by linarith), neg_neg]
  · rcases le_total (-ε) (-x) with h2 | h2
    · rw [asymHuberDeriv_of_mem_Icc ⟨h2, h1⟩,
        asymHuberDeriv_of_mem_Icc ⟨by linarith, by linarith⟩]
    · rw [asymHuberDeriv_of_le_neg hε hδ h2, asymHuberDeriv_of_ge hδ hε (by linarith)]

/-- Value of `asymHuberDeriv` at `0` for `0 ≤ ε, 0 ≤ δ`. -/
theorem asymHuberDeriv_zero {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    asymHuberDeriv ε δ 0 = 0 :=
  asymHuberDeriv_of_mem_Icc ⟨by linarith, hδ⟩

/-- Monotonicity of `asymHuberDeriv ε δ` on `ℝ`. -/
theorem monotone_asymHuberDeriv (ε δ : ℝ) : Monotone (asymHuberDeriv ε δ) :=
  fun _ _ h ↦ max_le_max_left (-ε) (min_le_min_left δ h)

private lemma hasDerivAt_asymHuber_at_upper {ε δ : ℝ} (hδ : 0 ≤ δ) (hsum : 0 < ε + δ) :
    HasDerivAt (asymHuber ε δ) δ δ := by
  have hleft : HasDerivWithinAt (asymHuber ε δ) δ (Set.Iic δ) δ := by
    have hq : HasDerivWithinAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) δ (Set.Iic δ) δ := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * δ) δ := by simpa using hasDerivAt_pow 2 δ
      convert (hsq.const_mul (1 / 2 : ℝ)).hasDerivWithinAt using 1; ring
    refine hq.congr_of_eventuallyEq ?_ (asymHuber_of_mem_Icc hδ ⟨by linarith, le_rfl⟩)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show -ε < δ by linarith))] with s hs_le hs_gt
    exact asymHuber_of_mem_Icc hδ ⟨hs_gt.le, hs_le⟩
  have hright : HasDerivWithinAt (asymHuber ε δ) δ (Set.Ici δ) δ := by
    have h0 : HasDerivAt (fun s : ℝ ↦ δ * s - δ ^ 2 / 2) δ δ := by
      simpa using ((hasDerivAt_id δ).const_mul δ).sub_const (δ ^ 2 / 2)
    refine h0.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
    · exact asymHuber_of_ge hδ hs
    · exact asymHuber_of_ge hδ le_rfl
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := δ)]
  exact hleft.union hright

private lemma hasDerivAt_asymHuber_upper_ray {ε δ x : ℝ} (hδ : 0 ≤ δ) (hx : δ < x) :
    HasDerivAt (asymHuber ε δ) δ x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ δ * s - δ ^ 2 / 2) δ x := by
    simpa using ((hasDerivAt_id x).const_mul δ).sub_const (δ ^ 2 / 2)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
  exact asymHuber_of_ge hδ (Set.mem_Ioi.1 hs).le

private lemma hasDerivAt_asymHuber_mid {ε δ x : ℝ} (hδ : 0 ≤ δ) (hlo : -ε < x) (hhi : x < δ) :
    HasDerivAt (asymHuber ε δ) x x := by
  have hq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) x x := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert hsq.const_mul (1 / 2 : ℝ) using 1; ring
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩] with s hs
  exact asymHuber_of_mem_Icc hδ ⟨hs.1.le, hs.2.le⟩

/-- Everywhere differentiability of `asymHuber ε δ` with derivative `asymHuberDeriv ε δ`
for all `0 ≤ ε` and `0 ≤ δ`. -/
theorem hasDerivAt_asymHuber {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (x : ℝ) :
    HasDerivAt (asymHuber ε δ) (asymHuberDeriv ε δ x) x := by
  rcases eq_or_lt_of_le (add_nonneg hε hδ) with h0 | hsum
  · have hε0 : ε = 0 := by linarith
    have hδ0 : δ = 0 := by linarith
    subst hε0 hδ0
    have hzero : asymHuber 0 0 = fun _ ↦ (0 : ℝ) := by
      ext s; rw [asymHuber_def]
      split_ifs with h1 h2
      · simp
      · have hs : s = 0 := by linarith
        simp [hs]
      · simp
    rw [hzero, show asymHuberDeriv 0 0 x = 0 by simp [asymHuberDeriv_def]]
    exact hasDerivAt_const x 0
  · rcases lt_trichotomy δ x with hx_gt | rfl | hx_lt
    · rw [asymHuberDeriv_of_ge hε hδ hx_gt.le]
      exact hasDerivAt_asymHuber_upper_ray hδ hx_gt
    · rw [asymHuberDeriv_of_ge hε hδ le_rfl]
      exact hasDerivAt_asymHuber_at_upper hδ hsum
    · rcases lt_trichotomy (-ε) x with hx_mid | hx_neg | hx_lo
      · rw [asymHuberDeriv_of_mem_Icc ⟨hx_mid.le, hx_lt.le⟩]
        exact hasDerivAt_asymHuber_mid hδ hx_mid hx_lt
      · have hd' : HasDerivAt (asymHuber δ ε) ε (-x) := by
          rw [show -x = ε by linarith]
          exact hasDerivAt_asymHuber_at_upper hε (by linarith : 0 < δ + ε)
        have hcomp := HasDerivAt.comp x hd' (hasDerivAt_neg x)
        have heq : asymHuber δ ε ∘ Neg.neg = asymHuber ε δ :=
          funext fun s ↦ asymHuber_neg hδ hε s
        rw [heq] at hcomp
        rw [asymHuberDeriv_of_le_neg hε hδ (by linarith)]
        simpa [mul_neg, mul_one] using hcomp
      · have hd' : HasDerivAt (asymHuber δ ε) ε (-x) :=
          hasDerivAt_asymHuber_upper_ray hε (by linarith)
        have hcomp := HasDerivAt.comp x hd' (hasDerivAt_neg x)
        have heq : asymHuber δ ε ∘ Neg.neg = asymHuber ε δ :=
          funext fun s ↦ asymHuber_neg hδ hε s
        rw [heq] at hcomp
        rw [asymHuberDeriv_of_le_neg hε hδ hx_lo.le]
        simpa [mul_neg, mul_one] using hcomp

/-- Global convexity of `asymHuber ε δ` on `ℝ` for all `0 ≤ ε` and `0 ≤ δ`. -/
theorem convexOn_asymHuber {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ (asymHuber ε δ) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun x ↦ (hasDerivAt_asymHuber hε hδ x).differentiableAt) ?_
  rw [show deriv (asymHuber ε δ) = asymHuberDeriv ε δ from
    funext fun x ↦ (hasDerivAt_asymHuber hε hδ x).deriv]
  exact monotone_asymHuberDeriv ε δ

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right hx, min_eq_right hy]

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  have h := abs_min_sub_min_le (-c) (-x) (-y)
  rwa [min_neg_neg, min_neg_neg, neg_sub_neg, abs_sub_comm, neg_sub_neg, abs_sub_comm y x] at h

/-- Coordinate-free `1`-smoothness of `asymHuber ε δ` with derivative `asymHuberDeriv ε δ`
for all `0 ≤ ε` and `0 ≤ δ`. -/
theorem hasLipschitzGrad_asymHuber {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    TauCeti.HasLipschitzGrad 1 (asymHuber ε δ) (asymHuberDeriv ε δ) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (hasDerivAt_asymHuber hε hδ x).hasFDerivAt.congr_fderiv ?_; ext; simp
  · rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, asymHuberDeriv_def, asymHuberDeriv_def]
    exact (abs_max_sub_max_le (-ε) (min δ x) (min δ y)).trans (abs_min_sub_min_le δ x y)

/-- Global minimality of `0` for `asymHuber ε δ` when `0 ≤ ε` and `0 ≤ δ`. -/
theorem isMinOn_asymHuber_zero {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsMinOn (asymHuber ε δ) Set.univ 0 :=
  fun x _ ↦ by rw [asymHuber_zero hε hδ]; exact asymHuber_nonneg hε hδ x

/-- Uniqueness of the global minimizer `0` of `asymHuber ε δ` when `0 < ε` and `0 < δ`. -/
theorem isMinOn_asymHuber_iff {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {x : ℝ} :
    IsMinOn (asymHuber ε δ) Set.univ x ↔ x = 0 := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · by_contra hx
    have hle : asymHuber ε δ x ≤ asymHuber ε δ 0 := hmin (Set.mem_univ (0 : ℝ))
    rw [asymHuber_zero hε.le hδ.le] at hle
    exact (asymHuber_pos_of_ne_zero hε hδ hx).not_ge hle
  · rintro rfl; exact isMinOn_asymHuber_zero hε.le hδ.le

/-- Exact minimizer set `minimizerSet (asymHuber ε δ) = {0}` when `0 < ε` and `0 < δ`. -/
theorem minimizerSet_asymHuber {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    minimizerSet (asymHuber ε δ) = {0} := by
  ext x
  rw [mem_minimizerSet_iff, Set.mem_singleton_iff]
  exact isMinOn_asymHuber_iff hε hδ

end AsymHuber

/-! ### 2. Gradient descent trajectory on asymmetric Huber functions -/

section Trajectory

private lemma delta_pos_of_isPosSchedule {η : ℕ → ℝ} (hη : IsPosSchedule η) (m : ℕ) :
    0 < 1 / (1 + stepSum η 1 (m - 1)) := by
  have hsum := stepSum_nonneg hη (le_refl 1) (m - 1)
  positivity

private lemma delta_le_one_of_isPosSchedule {η : ℕ → ℝ} (hη : IsPosSchedule η) (m : ℕ) :
    1 / (1 + stepSum η 1 (m - 1)) ≤ 1 := by
  have hsum := stepSum_nonneg hη (le_refl 1) (m - 1)
  rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith)

private lemma one_sub_stepSum_mul_delta {η : ℕ → ℝ} (hη : IsPosSchedule η) (m : ℕ) :
    1 - stepSum η 1 (m - 1) * (1 / (1 + stepSum η 1 (m - 1))) =
      1 / (1 + stepSum η 1 (m - 1)) := by
  have hsum := stepSum_nonneg hη (le_refl 1) (m - 1)
  have hden : 1 + stepSum η 1 (m - 1) ≠ 0 := by linarith
  field_simp; ring

/-- First trajectory phase (`1 ≤ k ≤ m`): the iterates remain in `[δ, ∞)` and satisfy
`x_k = 1 - η_{1:k-1} * δ`. -/
theorem gdStepSeq_asymHuberDeriv_of_le {η : ℕ → ℝ} (hη : IsPosSchedule η) {m k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : δ = 1 / (1 + stepSum η 1 (m - 1))) :
    gdStepSeq (asymHuberDeriv ε δ) η 1 k = 1 - stepSum η 1 (k - 1) * δ ∧
      δ ≤ gdStepSeq (asymHuberDeriv ε δ) η 1 k := by
  subst hδ
  have hδ_pos : 0 < 1 / (1 + stepSum η 1 (m - 1)) := delta_pos_of_isPosSchedule hη m
  have hδ_le_one : 1 / (1 + stepSum η 1 (m - 1)) ≤ 1 := delta_le_one_of_isPosSchedule hη m
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  induction j with
  | zero =>
    rw [zero_add, gdStepSeq_one, Nat.sub_self, stepSum_of_gt _ (by omega), zero_mul, sub_zero]
    exact ⟨rfl, hδ_le_one⟩
  | succ j ih =>
    have hj1 : 1 ≤ j + 1 := by omega
    have hjm : j + 1 ≤ m := by omega
    obtain ⟨ih_eq, ih_ge⟩ := ih hj1 hjm
    have hstep := gdStepSeq_succ (asymHuberDeriv ε (1 / (1 + stepSum η 1 (m - 1)))) η 1 hj1
    have hderiv :
        asymHuberDeriv ε (1 / (1 + stepSum η 1 (m - 1)))
          (gdStepSeq (asymHuberDeriv ε (1 / (1 + stepSum η 1 (m - 1)))) η 1 (j + 1)) =
          1 / (1 + stepSum η 1 (m - 1)) :=
      asymHuberDeriv_of_ge hε hδ_pos.le ih_ge
    have heq :
        gdStepSeq (asymHuberDeriv ε (1 / (1 + stepSum η 1 (m - 1)))) η 1 (j + 1 + 1) =
          1 - stepSum η 1 (j + 1 + 1 - 1) * (1 / (1 + stepSum η 1 (m - 1))) := by
      rw [hstep, smul_eq_mul, hderiv, ih_eq]
      have hsub1 : j + 1 - 1 = j := by omega
      have hsub2 : j + 1 + 1 - 1 = j + 1 := by omega
      rw [hsub1, hsub2, stepSum_one_succ]; ring
    have hge :
        1 / (1 + stepSum η 1 (m - 1)) ≤
          gdStepSeq (asymHuberDeriv ε (1 / (1 + stepSum η 1 (m - 1)))) η 1 (j + 1 + 1) := by
      rw [heq]
      have hsub2 : j + 1 + 1 - 1 = j + 1 := by omega
      have hmono := stepSum_mono_right hη (le_refl 1) (show j + 1 ≤ m - 1 by omega)
      have hmul := mul_le_mul_of_nonneg_right hmono hδ_pos.le
      have h1 := one_sub_stepSum_mul_delta hη m
      rw [hsub2]; linarith
    exact ⟨heq, hge⟩

/-- At step `m ≥ 1`, the iterate hits the upper threshold `x_m = δ`. -/
theorem gdStepSeq_asymHuberDeriv_at_m {η : ℕ → ℝ} (hη : IsPosSchedule η) {m : ℕ} (hm1 : 1 ≤ m)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ = 1 / (1 + stepSum η 1 (m - 1))) :
    gdStepSeq (asymHuberDeriv ε δ) η 1 m = δ := by
  have h1 := (gdStepSeq_asymHuberDeriv_of_le hη hm1 le_rfl hε hδ).1
  subst hδ; rw [h1, one_sub_stepSum_mul_delta hη m]

/-- At step `m + 1`, the iterate overshoots `0` to `-(η m - 1) * δ`. -/
theorem gdStepSeq_asymHuberDeriv_at_succ_m {η : ℕ → ℝ} (hη : IsPosSchedule η) {m : ℕ}
    (hm1 : 1 ≤ m) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ = 1 / (1 + stepSum η 1 (m - 1))) :
    gdStepSeq (asymHuberDeriv ε δ) η 1 (m + 1) = -(η m - 1) * δ := by
  have hδ_pos : 0 ≤ δ := hδ ▸ (delta_pos_of_isPosSchedule hη m).le
  rw [gdStepSeq_succ _ _ _ hm1, gdStepSeq_asymHuberDeriv_at_m hη hm1 hε hδ,
    asymHuberDeriv_of_ge hε hδ_pos le_rfl, smul_eq_mul]
  ring

/-- Second trajectory phase (`m + 1 ≤ k ≤ n + 1`): the iterates remain in `(-∞, -ε]` and satisfy
`x_k = -(η m - 1) * δ + η_{m+1:k-1} * ε`. -/
theorem gdStepSeq_asymHuberDeriv_of_succ_m_le {η : ℕ → ℝ} (hη : IsPosSchedule η)
    {n m k : ℕ} (hm : m ∈ Finset.Icc 1 n) (hk_lo : m + 1 ≤ k) (hk_hi : k ≤ n + 1)
    {ε δ : ℝ} (hδ : δ = 1 / (1 + stepSum η 1 (m - 1))) (hε_pos : 0 ≤ ε)
    (hε_ub : ε ≤ (η m - 1) * δ / (1 + stepSum η (m + 1) n)) :
    gdStepSeq (asymHuberDeriv ε δ) η 1 k =
        -(η m - 1) * δ + stepSum η (m + 1) (k - 1) * ε ∧
      gdStepSeq (asymHuberDeriv ε δ) η 1 k ≤ -ε := by
  have hm_mem := Finset.mem_Icc.1 hm
  have hm1 : 1 ≤ m := hm_mem.1
  have hδ_pos : 0 < δ := hδ ▸ delta_pos_of_isPosSchedule hη m
  have hS2_nn : 0 ≤ stepSum η (m + 1) n := stepSum_nonneg hη (by omega) n
  have hden_pos : 0 < 1 + stepSum η (m + 1) n := by linarith
  have hprod_le : (1 + stepSum η (m + 1) n) * ε ≤ (η m - 1) * δ := by
    have hmul := mul_le_mul_of_nonneg_left hε_ub hden_pos.le
    rwa [mul_div_cancel₀ _ hden_pos.ne'] at hmul
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk_lo
  induction j with
  | zero =>
    rw [add_zero, Nat.add_sub_cancel, stepSum_of_gt _ (Nat.lt_succ_self m), zero_mul, add_zero,
      gdStepSeq_asymHuberDeriv_at_succ_m hη hm1 hε_pos hδ]
    refine ⟨rfl, ?_⟩
    have h1 : ε ≤ (1 + stepSum η (m + 1) n) * ε := by nlinarith
    linarith
  | succ j ih =>
    have ih_lo : m + 1 ≤ m + 1 + j := by omega
    have ih_hi : m + 1 + j ≤ n + 1 := by omega
    obtain ⟨ih_eq, ih_le⟩ := ih ih_lo ih_hi
    have hk1 : 1 ≤ m + 1 + j := by omega
    have hstep := gdStepSeq_succ (asymHuberDeriv ε δ) η 1 hk1
    have hderiv :
        asymHuberDeriv ε δ (gdStepSeq (asymHuberDeriv ε δ) η 1 (m + 1 + j)) = -ε :=
      asymHuberDeriv_of_le_neg hε_pos hδ_pos.le ih_le
    have hsub1 : m + 1 + j - 1 + 1 = m + 1 + j := by omega
    have hsum_succ :
        stepSum η (m + 1) (m + 1 + j + 1 - 1) =
          stepSum η (m + 1) (m + 1 + j - 1) + η (m + 1 + j) := by
      have hsub2 : m + 1 + j + 1 - 1 = m + 1 + j - 1 + 1 := by omega
      rw [hsub2, stepSum_succ_top η (by omega : m + 1 ≤ m + 1 + j - 1 + 1), hsub1]
    have heq :
        gdStepSeq (asymHuberDeriv ε δ) η 1 (m + 1 + j + 1) =
          -(η m - 1) * δ + stepSum η (m + 1) (m + 1 + j + 1 - 1) * ε := by
      rw [hstep, smul_eq_mul, hderiv, ih_eq, hsum_succ]; ring
    have hle : gdStepSeq (asymHuberDeriv ε δ) η 1 (m + 1 + j + 1) ≤ -ε := by
      rw [heq]
      have hmono := stepSum_mono_right hη (by omega : 1 ≤ m + 1)
        (show m + 1 + j + 1 - 1 ≤ n by omega)
      have hmul := mul_le_mul_of_nonneg_right hmono hε_pos
      linarith
    exact ⟨by simpa only [add_assoc] using heq, by simpa only [add_assoc] using hle⟩

end Trajectory

/-! ### 3. Lower bounds on rates and upper bounds on stepsize magnitudes -/

section Bounds

private lemma asymHuber_witness_props {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (asymHuber ε δ) ∧
      TauCeti.HasLipschitzGrad 1 (asymHuber ε δ) (asymHuberDeriv ε δ) ∧
      IsMinOn (asymHuber ε δ) Set.univ 0 ∧
      ¬ IsMinOn (asymHuber ε δ) Set.univ 1 := by
  refine ⟨convexOn_asymHuber hε.le hδ.le, hasLipschitzGrad_asymHuber hε.le hδ.le,
    isMinOn_asymHuber_zero hε.le hδ.le, fun h1 ↦ ?_⟩
  exact one_ne_zero ((isMinOn_asymHuber_iff hε hδ).1 h1)

/-- Function-value rate lower bound in dimension `1` from the asymmetric Huber construction:
for any `m ∈ [1, n]` with `1 < η m`,
`(η m - 1)^2 / ((1 + η_{1:m-1})^2 * (1 + 2 * η_{m+1:n})) ≤ fnRateDim 1 η n`. -/
theorem asymHuber_le_fnRateDim_one {η : ℕ → ℝ} (hη : IsPosSchedule η) {n m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) (hηm : 1 < η m) :
    (η m - 1) ^ 2 / ((1 + stepSum η 1 (m - 1)) ^ 2 * (1 + 2 * stepSum η (m + 1) n)) ≤
      fnRateDim 1 η n := by
  have hm_mem := Finset.mem_Icc.1 hm
  set S₁ : ℝ := stepSum η 1 (m - 1)
  set S₂ : ℝ := stepSum η (m + 1) n
  have hS₁_nn : 0 ≤ S₁ := stepSum_nonneg hη (le_refl 1) (m - 1)
  have hS₂_nn : 0 ≤ S₂ := stepSum_nonneg hη (by omega) n
  set δ : ℝ := 1 / (1 + S₁)
  have hδ_pos : 0 < δ := delta_pos_of_isPosSchedule hη m
  set ε : ℝ := (η m - 1) * δ / (1 + 2 * S₂)
  have hnum_pos : 0 < (η m - 1) * δ := mul_pos (sub_pos.2 hηm) hδ_pos
  have hden2_pos : 0 < 1 + 2 * S₂ := by linarith
  have hε_pos : 0 < ε := div_pos hnum_pos hden2_pos
  have hε_ub : ε ≤ (η m - 1) * δ / (1 + S₂) := by
    refine div_le_div_of_nonneg_left hnum_pos.le (by linarith) (by linarith)
  obtain ⟨hconv, hsmooth, hmin, hnotmin⟩ := asymHuber_witness_props hε_pos hδ_pos
  have hrate := fnRateDim_one_ge_of_scalar hconv hsmooth hmin hnotmin η n
  obtain ⟨hx_eq, hx_le⟩ := gdStepSeq_asymHuberDeriv_of_succ_m_le hη hm
    (show m + 1 ≤ n + 1 by omega) le_rfl rfl hε_pos.le hε_ub
  have hval :
      asymHuber ε δ (gdStepSeq (asymHuberDeriv ε δ) η 1 (n + 1)) =
        (η m - 1) ^ 2 / (2 * (1 + S₁) ^ 2 * (1 + 2 * S₂)) := by
    rw [asymHuber_of_le_neg hε_pos.le hδ_pos.le hx_le, hx_eq, Nat.add_sub_cancel]
    change -ε * (-(η m - 1) * δ + S₂ * ε) - ε ^ 2 / 2 =
      (η m - 1) ^ 2 / (2 * (1 + S₁) ^ 2 * (1 + 2 * S₂))
    have h1S₁ : 1 + S₁ ≠ 0 := by linarith
    have h1S₂ : 1 + 2 * S₂ ≠ 0 := hden2_pos.ne'
    dsimp only [ε, δ]
    field_simp
    ring
  have hratio :
      (asymHuber ε δ (gdStepSeq (asymHuberDeriv ε δ) η 1 (n + 1)) - asymHuber ε δ 0) /
          ((1 / 2 : ℝ) * (1 - 0) ^ 2) =
        (η m - 1) ^ 2 / ((1 + S₁) ^ 2 * (1 + 2 * S₂)) := by
    rw [hval, asymHuber_zero hε_pos.le hδ_pos.le]
    field_simp
    ring
  rwa [hratio] at hrate

/-- Function-value rate lower bound across all dimensions from the asymmetric Huber
construction. -/
theorem asymHuber_le_fnRate {η : ℕ → ℝ} (hη : IsPosSchedule η) {n m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) (hηm : 1 < η m) :
    (η m - 1) ^ 2 / ((1 + stepSum η 1 (m - 1)) ^ 2 * (1 + 2 * stepSum η (m + 1) n)) ≤
      fnRate η n :=
  (asymHuber_le_fnRateDim_one hη hm hηm).trans (fnRateDim_le_fnRate (le_refl 1) η n)

/-- Gradient-norm rate lower bound in dimension `1` from the asymmetric Huber construction:
for any `m ∈ [1, n]` with `1 < η m`,
`(η m - 1)^2 / ((1 + 2 * η_{1:m-1}) * (1 + η_{m+1:n})^2) ≤ gradRateDim 1 η n`. -/
theorem asymHuber_le_gradRateDim_one {η : ℕ → ℝ} (hη : IsPosSchedule η) {n m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) (hηm : 1 < η m) :
    (η m - 1) ^ 2 / ((1 + 2 * stepSum η 1 (m - 1)) * (1 + stepSum η (m + 1) n) ^ 2) ≤
      gradRateDim 1 η n := by
  have hm_mem := Finset.mem_Icc.1 hm
  set S₁ : ℝ := stepSum η 1 (m - 1)
  set S₂ : ℝ := stepSum η (m + 1) n
  have hS₁_nn : 0 ≤ S₁ := stepSum_nonneg hη (le_refl 1) (m - 1)
  have hS₂_nn : 0 ≤ S₂ := stepSum_nonneg hη (by omega) n
  set δ : ℝ := 1 / (1 + S₁)
  have hδ_pos : 0 < δ := delta_pos_of_isPosSchedule hη m
  have hδ_le_one : δ ≤ 1 := delta_le_one_of_isPosSchedule hη m
  set ε : ℝ := (η m - 1) * δ / (1 + S₂)
  have hnum_pos : 0 < (η m - 1) * δ := mul_pos (sub_pos.2 hηm) hδ_pos
  have hden_pos : 0 < 1 + S₂ := by linarith
  have hε_pos : 0 < ε := div_pos hnum_pos hden_pos
  obtain ⟨hconv, hsmooth, hmin, hnotmin⟩ := asymHuber_witness_props hε_pos hδ_pos
  have hrate := gradRateDim_one_ge_of_scalar hconv hsmooth hmin hnotmin η n
  obtain ⟨_, hx_le⟩ := gdStepSeq_asymHuberDeriv_of_succ_m_le hη hm
    (show m + 1 ≤ n + 1 by omega) le_rfl rfl hε_pos.le le_rfl
  have hderiv :
      asymHuberDeriv ε δ (gdStepSeq (asymHuberDeriv ε δ) η 1 (n + 1)) = -ε :=
    asymHuberDeriv_of_le_neg hε_pos.le hδ_pos.le hx_le
  have hinit : asymHuber ε δ 1 = δ - δ ^ 2 / 2 := by
    rw [asymHuber_of_ge hδ_pos.le hδ_le_one, mul_one]
  have hratio :
      ((1 / 2 : ℝ) *
          (asymHuberDeriv ε δ (gdStepSeq (asymHuberDeriv ε δ) η 1 (n + 1))) ^ 2) /
          (asymHuber ε δ 1 - asymHuber ε δ 0) =
        (η m - 1) ^ 2 / ((1 + 2 * S₁) * (1 + S₂) ^ 2) := by
    rw [hderiv, hinit, asymHuber_zero hε_pos.le hδ_pos.le, sub_zero]
    have h1S₁ : 1 + S₁ ≠ 0 := by linarith
    have h2S₁ : 1 + 2 * S₁ ≠ 0 := by linarith
    have h1S₂ : 1 + S₂ ≠ 0 := hden_pos.ne'
    have hinit' : δ - δ ^ 2 / 2 = (1 + 2 * S₁) / (2 * (1 + S₁) ^ 2) := by
      dsimp only [δ]; field_simp; ring
    rw [hinit']
    dsimp only [ε, δ]
    field_simp
  rwa [hratio] at hrate

/-- Gradient-norm rate lower bound across all dimensions from the asymmetric Huber
construction. -/
theorem asymHuber_le_gradRate {η : ℕ → ℝ} (hη : IsPosSchedule η) {n m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) (hηm : 1 < η m) :
    (η m - 1) ^ 2 / ((1 + 2 * stepSum η 1 (m - 1)) * (1 + stepSum η (m + 1) n) ^ 2) ≤
      gradRate η n :=
  (asymHuber_le_gradRateDim_one hη hm hηm).trans (gradRateDim_le_gradRate (le_refl 1) η n)

/-- Stepsize magnitude bound in terms of `fnRateDim 1`: for any positive schedule `η` and `n ≥ 1`,
`η n ≤ 1 + (1 + η_{1:n-1}) * √(fnRateDim 1 η n)`. -/
theorem step_le_one_add_mul_sqrt_fnRateDim_one {η : ℕ → ℝ} (hη : IsPosSchedule η)
    {n : ℕ} (hn : 1 ≤ n) :
    η n ≤ 1 + (1 + stepSum η 1 (n - 1)) * Real.sqrt (fnRateDim 1 η n) := by
  have hS_nn : 0 ≤ stepSum η 1 (n - 1) := stepSum_nonneg hη (le_refl 1) (n - 1)
  have hden_pos : 0 < 1 + stepSum η 1 (n - 1) := by linarith
  rcases le_or_gt (η n) 1 with hle | hlt
  · have hrhs : 0 ≤ (1 + stepSum η 1 (n - 1)) * Real.sqrt (fnRateDim 1 η n) :=
      mul_nonneg hden_pos.le (Real.sqrt_nonneg _)
    linarith
  · have hbound := asymHuber_le_fnRateDim_one hη (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) hlt
    rw [stepSum_of_gt η (Nat.lt_succ_self n), mul_zero, add_zero, mul_one] at hbound
    rw [← div_pow] at hbound
    have hsqrt := Real.le_sqrt_of_sq_le hbound
    rw [div_le_iff₀ hden_pos] at hsqrt
    linarith

/-- Stepsize magnitude bound in terms of `fnRate`: for any positive schedule `η` and `n ≥ 1`,
`η n ≤ 1 + (1 + η_{1:n-1}) * √(fnRate η n)`. -/
theorem step_le_one_add_mul_sqrt_fnRate {η : ℕ → ℝ} (hη : IsPosSchedule η)
    {n : ℕ} (hn : 1 ≤ n) :
    η n ≤ 1 + (1 + stepSum η 1 (n - 1)) * Real.sqrt (fnRate η n) := by
  have hden_nn : 0 ≤ 1 + stepSum η 1 (n - 1) := by
    linarith [stepSum_nonneg hη (le_refl 1) (n - 1)]
  have hsqrt : Real.sqrt (fnRateDim 1 η n) ≤ Real.sqrt (fnRate η n) :=
    Real.sqrt_le_sqrt (fnRateDim_le_fnRate (le_refl 1) η n)
  exact (step_le_one_add_mul_sqrt_fnRateDim_one hη hn).trans (by gcongr)

/-- Stepsize magnitude bound in terms of `gradRateDim 1`: for any positive schedule `η` and
`n ≥ 1`, `η n ≤ 1 + √(1 + 2 * η_{1:n-1}) * √(gradRateDim 1 η n)`. -/
theorem step_le_one_add_sqrt_mul_sqrt_gradRateDim_one {η : ℕ → ℝ} (hη : IsPosSchedule η)
    {n : ℕ} (hn : 1 ≤ n) :
    η n ≤ 1 + Real.sqrt (1 + 2 * stepSum η 1 (n - 1)) * Real.sqrt (gradRateDim 1 η n) := by
  have hS_nn : 0 ≤ stepSum η 1 (n - 1) := stepSum_nonneg hη (le_refl 1) (n - 1)
  have hden_pos : 0 < 1 + 2 * stepSum η 1 (n - 1) := by linarith
  rcases le_or_gt (η n) 1 with hle | hlt
  · have hrhs :
        0 ≤ Real.sqrt (1 + 2 * stepSum η 1 (n - 1)) * Real.sqrt (gradRateDim 1 η n) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  · have hbound := asymHuber_le_gradRateDim_one hη (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) hlt
    rw [stepSum_of_gt η (Nat.lt_succ_self n), add_zero, one_pow, mul_one,
      div_le_iff₀ hden_pos] at hbound
    have hsqrt := Real.le_sqrt_of_sq_le (by linarith : (η n - 1) ^ 2 ≤
      (1 + 2 * stepSum η 1 (n - 1)) * gradRateDim 1 η n)
    rw [Real.sqrt_mul hden_pos.le] at hsqrt
    linarith

/-- Stepsize magnitude bound in terms of `gradRate`: for any positive schedule `η` and `n ≥ 1`,
`η n ≤ 1 + √(1 + 2 * η_{1:n-1}) * √(gradRate η n)`. -/
theorem step_le_one_add_sqrt_mul_sqrt_gradRate {η : ℕ → ℝ} (hη : IsPosSchedule η)
    {n : ℕ} (hn : 1 ≤ n) :
    η n ≤ 1 + Real.sqrt (1 + 2 * stepSum η 1 (n - 1)) * Real.sqrt (gradRate η n) := by
  have hsqrt : Real.sqrt (gradRateDim 1 η n) ≤ Real.sqrt (gradRate η n) :=
    Real.sqrt_le_sqrt (gradRateDim_le_gradRate (le_refl 1) η n)
  exact (step_le_one_add_sqrt_mul_sqrt_gradRateDim_one hη hn).trans (by gcongr)

/-- Concrete witness of non-permutation-invariance and distinct `fn` vs `grad` lower bounds:
for `η₁ = (1, 3, ...)` and `η₂ = (3, 1, ...)`, the quadratic rate `quadRate · 2` is unchanged,
whereas the asymmetric Huber lower bounds for `fnRateDim 1` and `gradRateDim 1` swap between
`1` and `4 / 3`. -/
theorem asymHuber_non_permutation_invariant_witness :
    let η₁ : ℕ → ℝ := fun k ↦ if k = 2 then 3 else 1
    let η₂ : ℕ → ℝ := fun k ↦ if k = 1 then 3 else 1
    IsPosSchedule η₁ ∧ IsPosSchedule η₂ ∧
      quadRate η₁ 2 = quadRate η₂ 2 ∧
      (1 : ℝ) ≤ fnRateDim 1 η₁ 2 ∧ (4 / 3 : ℝ) ≤ gradRateDim 1 η₁ 2 ∧
      (4 / 3 : ℝ) ≤ fnRateDim 1 η₂ 2 ∧ (1 : ℝ) ≤ gradRateDim 1 η₂ 2 ∧
      (1 : ℝ) ≠ 4 / 3 := by
  intro η₁ η₂
  have hη₁ : IsPosSchedule η₁ := fun k _ ↦ by dsimp only [η₁]; split_ifs <;> norm_num
  have hη₂ : IsPosSchedule η₂ := fun k _ ↦ by dsimp only [η₂]; split_ifs <;> norm_num
  have hquad : quadRate η₁ 2 = quadRate η₂ 2 := by
    have hpoly : quadPolyFun η₁ 2 = quadPolyFun η₂ 2 := by
      ext lam
      rw [quadPolyFun_def, quadPolyFun_def]
      have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      rw [hIcc, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
      dsimp only [η₁, η₂]
      simp only [show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide,
        ite_false, ite_true, one_mul]
      ring
    rw [quadRate_def, quadRate_def, hpoly]
  have hfn₁ : (1 : ℝ) ≤ fnRateDim 1 η₁ 2 := by
    have h := asymHuber_le_fnRateDim_one hη₁ (by decide : 2 ∈ Finset.Icc 1 2)
      (by simp [η₁] : 1 < η₁ 2)
    have hval :
        (η₁ 2 - 1) ^ 2 / ((1 + stepSum η₁ 1 (2 - 1)) ^ 2 * (1 + 2 * stepSum η₁ (2 + 1) 2)) =
          1 := by
      rw [show (2 - 1 : ℕ) = 1 from rfl, stepSum_self, stepSum_of_gt _ (by decide : 2 < 2 + 1)]
      simp only [η₁]; norm_num
    rwa [hval] at h
  have hgr₁ : (4 / 3 : ℝ) ≤ gradRateDim 1 η₁ 2 := by
    have h := asymHuber_le_gradRateDim_one hη₁ (by decide : 2 ∈ Finset.Icc 1 2)
      (by simp [η₁] : 1 < η₁ 2)
    have hval :
        (η₁ 2 - 1) ^ 2 / ((1 + 2 * stepSum η₁ 1 (2 - 1)) * (1 + stepSum η₁ (2 + 1) 2) ^ 2) =
          4 / 3 := by
      rw [show (2 - 1 : ℕ) = 1 from rfl, stepSum_self, stepSum_of_gt _ (by decide : 2 < 2 + 1)]
      simp only [η₁]; norm_num
    rwa [hval] at h
  have hfn₂ : (4 / 3 : ℝ) ≤ fnRateDim 1 η₂ 2 := by
    have h := asymHuber_le_fnRateDim_one hη₂ (by decide : 1 ∈ Finset.Icc 1 2)
      (by simp [η₂] : 1 < η₂ 1)
    have hval :
        (η₂ 1 - 1) ^ 2 / ((1 + stepSum η₂ 1 (1 - 1)) ^ 2 * (1 + 2 * stepSum η₂ (1 + 1) 2)) =
          4 / 3 := by
      rw [Nat.sub_self, stepSum_of_gt _ (by decide : 0 < 1),
        show (1 + 1 : ℕ) = 2 from rfl, stepSum_self]
      simp only [η₂]; norm_num
    rwa [hval] at h
  have hgr₂ : (1 : ℝ) ≤ gradRateDim 1 η₂ 2 := by
    have h := asymHuber_le_gradRateDim_one hη₂ (by decide : 1 ∈ Finset.Icc 1 2)
      (by simp [η₂] : 1 < η₂ 1)
    have hval :
        (η₂ 1 - 1) ^ 2 / ((1 + 2 * stepSum η₂ 1 (1 - 1)) * (1 + stepSum η₂ (1 + 1) 2) ^ 2) =
          1 := by
      rw [Nat.sub_self, stepSum_of_gt _ (by decide : 0 < 1),
        show (1 + 1 : ℕ) = 2 from rfl, stepSum_self]
      simp only [η₂]; norm_num
    rwa [hval] at h
  exact ⟨hη₁, hη₂, hquad, hfn₁, hgr₁, hfn₂, hgr₂, by norm_num⟩

end Bounds

end Papers.arxiv_2607_02053
