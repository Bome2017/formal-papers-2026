module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quansen Jiu, Yuhan Cao, "Periodic Solutions
   to the Steady Viscous Burgers Equation: A Constructive Example", arXiv:2608.05677,
   https://arxiv.org/abs/2608.05677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_05677.ErrorFlow

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# First-Order Error Estimates and Existence of Periodic Error Solutions

Formalization of Section 3.1 (`\label{4.3}`,
`\eqref{4.1}`–`\eqref{4.13}`) of Jiu and Cao, *Periodic Solutions to the Steady Viscous Burgers
Equation: A Constructive Example* (`arXiv:2608.05677`) under standard Lean axioms:

1. **Local Cauchy well-posedness (`lemma_3_1`, `\eqref{4.3}`)**: local existence and uniqueness of
   `C²` solutions on `[0, T₁)` for arbitrary `lam ≠ 0` and `(x₁, y₁)`.
2. **Integrating-factor barriers (`\eqref{4.5}`, `\eqref{44.6}`, `\eqref{44.7}`)**:
   global existence on `[0, 2π / λ²]`, uniform-in-`λ` bounds `-orderOneBound x₁ ≤ v₁ y < 0`,
   barrier sandwiching `orderOneBarLow ≤ orderOneW lam v₁ ≤ orderOneBarUp`, and uniqueness
   (`lemma_4_2`).
3. **Shooting existence and uniqueness (`th_4_1`, `th_4_1_shooting_unique`)**:
   quantitative bounds on the shooting map `orderOnePhi` (`\eqref{4.6}`) and its derivative
   uniformly in `|y₁| < 1` (`\eqref{44.9}`–`\eqref{4.13}`), yielding a unique shooting root and a
   `2π / λ²`-periodic `C²` solution to `\eqref{4.2}` uniformly bounded by `C = 12` for
   `0 < |λ| < 1 / 20`.

## Main declarations

* `Papers.arxiv_2608_05677.lemma_3_1`
* `Papers.arxiv_2608_05677.orderOneBound`, `Papers.arxiv_2608_05677.orderOneRadius`,
  `Papers.arxiv_2608_05677.orderOneW`, `Papers.arxiv_2608_05677.orderOneBarUp`,
  `Papers.arxiv_2608_05677.orderOneBarLow`
* `Papers.arxiv_2608_05677.hasDerivAt_orderOneW`,
  `Papers.arxiv_2608_05677.hasDerivAt_orderOneBarUp`,
  `Papers.arxiv_2608_05677.hasDerivAt_orderOneBarLow`
* `Papers.arxiv_2608_05677.lemma_4_2`
* `Papers.arxiv_2608_05677.orderOnePhi`,
  `Papers.arxiv_2608_05677.orderOne_variational_bounds`,
  `Papers.arxiv_2608_05677.th_4_1_shooting_unique`, `Papers.arxiv_2608_05677.th_4_1`

## Source correspondence

* Section 3.1 (`\label{th4.1}`, `\eqref{4.1}`–`\eqref{4.13}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_05677

open Filter Set Topology
open scoped ContDiff Real

/-! ### Local Cauchy problem (`\eqref{4.3}`) -/

section LocalCauchySection

/-- Local Cauchy well-posedness (`\eqref{4.3}`) for the first-order error equation: for any
`lam ≠ 0` and initial data `(x₁, y₁)`, there exists `T₁ > 0` such that `\eqref{4.3}` admits a
unique `C²` solution on `[0, T₁)`. -/
theorem lemma_3_1 {lam : ℝ} (hlam : lam ≠ 0) (x₁ y₁ : ℝ) :
    ∃ T₁ > 0, ∃ v₁ : ℝ → ℝ,
      ContDiff ℝ 2 v₁ ∧ v₁ 0 = x₁ ∧ deriv v₁ 0 = y₁ ∧
        (∀ y ∈ Ico (0 : ℝ) T₁,
          -deriv (deriv v₁) y + lam ^ 2 * v₁ y * deriv v₁ y -
            (2 + Real.cos (lam ^ 2 * y)) * deriv v₁ y +
            lam ^ 2 * Real.sin (lam ^ 2 * y) * v₁ y -
            lam ^ 2 * Real.cos (lam ^ 2 * y) = 0) ∧
        ∀ w : ℝ → ℝ, w 0 = x₁ → deriv w 0 = y₁ →
          (∀ t ∈ Ico (0 : ℝ) T₁, DifferentiableAt ℝ w t) →
          ContinuousOn (deriv w) (Ico (0 : ℝ) T₁) →
          (∀ t ∈ Ioo (0 : ℝ) T₁,
            DifferentiableAt ℝ (deriv w) t ∧
              -deriv (deriv w) t + lam ^ 2 * w t * deriv w t -
                (2 + Real.cos (lam ^ 2 * t)) * deriv w t +
                lam ^ 2 * Real.sin (lam ^ 2 * t) * w t -
                lam ^ 2 * Real.cos (lam ^ 2 * t) = 0) →
          ∀ t ∈ Ico (0 : ℝ) T₁, w t = v₁ t := by
  obtain ⟨T₁, hT₁, v₁, hcd, hv0, hdv0, hode, huniq⟩ := local_error_cauchy 0 hlam x₁ y₁
  refine ⟨T₁, hT₁, v₁, hcd, hv0, hdv0, ?_, ?_⟩
  · intro y hy; rw [← errorSecondOrderLHS_zero]; exact hode y hy
  · intro w hw0 hdw0 hw_diff hdw_cont hdw_ode
    refine huniq w hw0 hdw0 hw_diff hdw_cont fun t ht ↦ ?_
    exact ⟨(hdw_ode t ht).1, by rw [errorSecondOrderLHS_zero]; exact (hdw_ode t ht).2⟩

end LocalCauchySection

/-! ### Integrating-factor barriers (`\eqref{4.5}`, `\eqref{44.6}`, `\eqref{44.7}`) -/

section BarrierDefinitionsSection

/-- Uniform-in-`λ` lower-bound magnitude `x₁² - 3 x₁ + 2` for `x₁ ≤ -1`. -/
def orderOneBound (x₁ : ℝ) : ℝ := x₁ ^ 2 - 3 * x₁ + 2

theorem orderOneBound_def : orderOneBound = fun x₁ ↦ x₁ ^ 2 - 3 * x₁ + 2 := by
  ext x₁; rw [orderOneBound]

@[simp]
theorem orderOneBound_apply (x₁ : ℝ) : orderOneBound x₁ = x₁ ^ 2 - 3 * x₁ + 2 := by
  rw [orderOneBound]

/-- Cutoff radius `orderOneBound x₁ + 1` keeping `cutoffId` equal to the identity on the
a priori invariant region `[-orderOneBound x₁, 0]`. -/
def orderOneRadius (x₁ : ℝ) : ℝ := orderOneBound x₁ + 1

theorem orderOneRadius_def : orderOneRadius = fun x₁ ↦ orderOneBound x₁ + 1 := by
  ext x₁; rw [orderOneRadius]

theorem orderOneRadius_apply (x₁ : ℝ) : orderOneRadius x₁ = orderOneBound x₁ + 1 := by
  rw [orderOneRadius]

/-- Integrating-factor variable `w₁(y) = exp(2 y + sin(λ² y) / λ²) v(y)` from `\eqref{4.5}`. -/
def orderOneW (lam : ℝ) (v : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (2 * y + Real.sin (lam ^ 2 * y) / lam ^ 2) * v y

theorem orderOneW_def (lam : ℝ) (v : ℝ → ℝ) :
    orderOneW lam v = fun y ↦ Real.exp (2 * y + Real.sin (lam ^ 2 * y) / lam ^ 2) * v y := by
  ext y; rw [orderOneW]

@[simp]
theorem orderOneW_apply (lam : ℝ) (v : ℝ → ℝ) (y : ℝ) :
    orderOneW lam v y = Real.exp (2 * y + Real.sin (lam ^ 2 * y) / lam ^ 2) * v y := by
  rw [orderOneW]

/-- Upper barrier `\overline{w}₁(y) = 2 x₁ / (2 - λ² x₁ y)` solving `\eqref{44.6}`. -/
def orderOneBarUp (lam x₁ y : ℝ) : ℝ := 2 * x₁ / (2 - lam ^ 2 * x₁ * y)

theorem orderOneBarUp_def (lam x₁ : ℝ) :
    orderOneBarUp lam x₁ = fun y ↦ 2 * x₁ / (2 - lam ^ 2 * x₁ * y) := by
  ext y; rw [orderOneBarUp]

@[simp]
theorem orderOneBarUp_apply (lam x₁ y : ℝ) :
    orderOneBarUp lam x₁ y = 2 * x₁ / (2 - lam ^ 2 * x₁ * y) := by rw [orderOneBarUp]

/-- Lower barrier `\underline{w}₁(y) = x₁ + (-x₁² + 3 x₁ - 2) exp(5 π / λ²) y` solving
`\eqref{44.7}`. -/
def orderOneBarLow (lam x₁ y : ℝ) : ℝ :=
  x₁ + (-x₁ ^ 2 + 3 * x₁ - 2) * Real.exp (5 * π / lam ^ 2) * y

theorem orderOneBarLow_def (lam x₁ : ℝ) :
    orderOneBarLow lam x₁ =
      fun y ↦ x₁ + (-x₁ ^ 2 + 3 * x₁ - 2) * Real.exp (5 * π / lam ^ 2) * y := by
  ext y; rw [orderOneBarLow]

@[simp]
theorem orderOneBarLow_apply (lam x₁ y : ℝ) :
    orderOneBarLow lam x₁ y = x₁ + (-x₁ ^ 2 + 3 * x₁ - 2) * Real.exp (5 * π / lam ^ 2) * y := by
  rw [orderOneBarLow]

private def intFactorExp (lam y : ℝ) : ℝ := 2 * y + Real.sin (lam ^ 2 * y) / lam ^ 2

private lemma hasDerivAt_intFactorExp {lam : ℝ} (hlam : lam ≠ 0) (y : ℝ) :
    HasDerivAt (intFactorExp lam) (2 + Real.cos (lam ^ 2 * y)) y := by
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hlin : HasDerivAt (fun t : ℝ ↦ lam ^ 2 * t) (lam ^ 2) y := by
    simpa using (hasDerivAt_id y).const_mul (lam ^ 2)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (lam ^ 2 * t) / lam ^ 2)
      (Real.cos (lam ^ 2 * y)) y := by
    refine (((Real.hasDerivAt_sin (lam ^ 2 * y)).comp y hlin).div_const (lam ^ 2)).congr_deriv ?_
    field_simp [hlam2]
  exact (by simpa using (hasDerivAt_id y).const_mul (2 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y).add hsin

private lemma intFactorExp_nonneg {lam y : ℝ} (hlam : lam ≠ 0) (hy : 0 ≤ y) :
    0 ≤ intFactorExp lam y := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  have hsin : -(lam ^ 2 * y) ≤ Real.sin (lam ^ 2 * y) := by
    have h := (abs_le.mp (Real.abs_sin_le_abs (x := lam ^ 2 * y))).1
    rwa [abs_of_nonneg (mul_nonneg hlam2.le hy)] at h
  have hdiv : 0 ≤ (lam ^ 2 * y + Real.sin (lam ^ 2 * y)) / lam ^ 2 :=
    div_nonneg (by linarith) hlam2.le
  dsimp only [intFactorExp]
  have heq : 2 * y + Real.sin (lam ^ 2 * y) / lam ^ 2 =
      y + (lam ^ 2 * y + Real.sin (lam ^ 2 * y)) / lam ^ 2 := by field_simp [hlam2.ne']; ring
  linarith

private lemma intFactorExp_le {lam y : ℝ} (hlam : lam ≠ 0) (hy : y ≤ 2 * π / lam ^ 2) :
    intFactorExp lam y ≤ 5 * π / lam ^ 2 := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  have h2y : 2 * y ≤ 4 * π / lam ^ 2 := by
    linarith [show 2 * (2 * π / lam ^ 2) = 4 * π / lam ^ 2 by ring]
  have hsin : Real.sin (lam ^ 2 * y) / lam ^ 2 ≤ π / lam ^ 2 :=
    div_le_div_of_nonneg_right ((Real.sin_le_one _).trans (by linarith [Real.two_le_pi]))
      hlam2.le
  dsimp only [intFactorExp]
  linarith [show 4 * π / lam ^ 2 + π / lam ^ 2 = 5 * π / lam ^ 2 by ring]

theorem orderOneW_zero (lam : ℝ) (v : ℝ → ℝ) : orderOneW lam v 0 = v 0 := by simp

theorem orderOneBarUp_zero (lam x₁ : ℝ) : orderOneBarUp lam x₁ 0 = x₁ := by
  simp [orderOneBarUp_apply]

theorem orderOneBarLow_zero (lam x₁ : ℝ) : orderOneBarLow lam x₁ 0 = x₁ := by simp

/-- Integrating-factor ODE `\eqref{4.5}` for `orderOneW lam v` when `v` solves `\eqref{4.4}`. -/
theorem hasDerivAt_orderOneW {lam x₁ y₁ y : ℝ} {v : ℝ → ℝ} (hlam : lam ≠ 0)
    (hv : HasDerivAt v (errorFirstOrderRHS 0 lam x₁ y₁ y (v y)) y) :
    HasDerivAt (orderOneW lam v)
      ((lam ^ 2 / 2) * Real.exp (-(2 * y + Real.sin (lam ^ 2 * y) / lam ^ 2)) *
          orderOneW lam v y ^ 2 +
        Real.exp (2 * y + Real.sin (lam ^ 2 * y) / lam ^ 2) *
          (y₁ - (lam ^ 2 / 2) * x₁ ^ 2 + 3 * x₁ - Real.sin (lam ^ 2 * y))) y := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (intFactorExp lam t))
      (Real.exp (intFactorExp lam y) * (2 + Real.cos (lam ^ 2 * y))) y :=
    (hasDerivAt_intFactorExp hlam y).exp
  change HasDerivAt (fun t ↦ Real.exp (intFactorExp lam t) * v t) _ y
  refine (hexp.mul hv).congr_deriv ?_
  rw [errorFirstOrderRHS_zero, orderOneW_apply]; dsimp only [intFactorExp]
  have hexp_pos : Real.exp (2 * y + Real.sin (lam ^ 2 * y) / lam ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.exp_neg]; field_simp [hexp_pos]; ring

/-- Upper barrier ODE `\eqref{44.6}` for `orderOneBarUp` when `x₁ < 0` and `0 ≤ y`. -/
theorem hasDerivAt_orderOneBarUp (lam : ℝ) {x₁ y : ℝ} (hx₁ : x₁ < 0) (hy : 0 ≤ y) :
    HasDerivAt (orderOneBarUp lam x₁) ((lam ^ 2 / 2) * orderOneBarUp lam x₁ y ^ 2) y := by
  have hnonpos : lam ^ 2 * x₁ * y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg lam) hx₁.le) hy
  have hden_ne : 2 - lam ^ 2 * x₁ * y ≠ 0 := by linarith
  have hden_d : HasDerivAt (fun t : ℝ ↦ 2 - lam ^ 2 * x₁ * t) (-(lam ^ 2 * x₁)) y := by
    have ht : HasDerivAt (fun t : ℝ ↦ lam ^ 2 * x₁ * t) (lam ^ 2 * x₁) y := by
      simpa using (hasDerivAt_id y).const_mul (lam ^ 2 * x₁)
    exact ((hasDerivAt_const y (2 : ℝ)).sub ht).congr_deriv (by ring)
  change HasDerivAt (fun t : ℝ ↦ 2 * x₁ / (2 - lam ^ 2 * x₁ * t)) _ y
  refine ((hasDerivAt_const y (2 * x₁)).div hden_d hden_ne).congr_deriv ?_
  rw [orderOneBarUp_apply]; field_simp [hden_ne]; ring

/-- Lower barrier ODE `\eqref{44.7}` for `orderOneBarLow`. -/
theorem hasDerivAt_orderOneBarLow (lam x₁ y : ℝ) :
    HasDerivAt (orderOneBarLow lam x₁)
      ((-x₁ ^ 2 + 3 * x₁ - 2) * Real.exp (5 * π / lam ^ 2)) y := by
  rw [orderOneBarLow_def]
  have hm := (hasDerivAt_id y).const_mul ((-x₁ ^ 2 + 3 * x₁ - 2) * Real.exp (5 * π / lam ^ 2))
  exact ((hasDerivAt_const y x₁).add hm).congr_deriv (by simp)

end BarrierDefinitionsSection

/-! ### Clamping, exit-time compactness, and Lemma 4.2 -/

section Lemma42Section

private def clampR (R w : ℝ) : ℝ := max (-R) (min R w)

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (w : ℝ) : |clampR R w| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {R w : ℝ} (hw : |w| ≤ R) : clampR R w = w := by
  rcases abs_le.mp hw with ⟨h1, h2⟩
  simp [clampR, min_eq_right h2, max_eq_right h1]

private lemma abs_clampR_sub_le (R w₁ w₂ : ℝ) : |clampR R w₁ - clampR R w₂| ≤ |w₁ - w₂| := by
  have hmin : |min R w₁ - min R w₂| ≤ |w₁ - w₂| := by
    rw [show min R w₁ = -max (-R) (-w₁) by rw [← min_neg_neg, neg_neg, neg_neg],
      show min R w₂ = -max (-R) (-w₂) by rw [← min_neg_neg, neg_neg, neg_neg],
      neg_sub_neg, max_comm (-R) (-w₂), max_comm (-R) (-w₁)]
    have h := abs_max_sub_max_le_abs (-w₂) (-w₁) (-R)
    rwa [show |-w₂ - -w₁| = |w₁ - w₂| by ring_nf] at h
  rw [clampR, clampR, max_comm (-R) (min R w₁), max_comm (-R) (min R w₂)]
  exact (abs_max_sub_max_le_abs (min R w₁) (min R w₂) (-R)).trans hmin

private lemma abs_clampR_sq_sub_le {R : ℝ} (hR : 0 ≤ R) (w₁ w₂ : ℝ) :
    |clampR R w₁ ^ 2 - clampR R w₂ ^ 2| ≤ 2 * R * |w₁ - w₂| := by
  have hsum : |clampR R w₁ + clampR R w₂| ≤ 2 * R :=
    (abs_add_le _ _).trans (by linarith [abs_clampR_le hR w₁, abs_clampR_le hR w₂])
  rw [show clampR R w₁ ^ 2 - clampR R w₂ ^ 2 =
      (clampR R w₁ + clampR R w₂) * (clampR R w₁ - clampR R w₂) by ring, abs_mul]
  exact mul_le_mul hsum (abs_clampR_sub_le R w₁ w₂) (abs_nonneg _) (by positivity)

private lemma exit_time_abs_bound {L M : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 L)) (hf0 : |f 0| < M)
    (hstep : ∀ s₀ ∈ Ioc (0 : ℝ) L, (∀ y ∈ Icc (0 : ℝ) s₀, |f y| ≤ M) → |f s₀| < M) :
    ∀ y ∈ Icc (0 : ℝ) L, |f y| < M := by
  by_contra hnot; push Not at hnot
  obtain ⟨s₁, hs₁, hs₁_ge⟩ := hnot
  let S : Set ℝ := Icc 0 L ∩ (fun y ↦ |f y|) ⁻¹' Ici M
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf_cont.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨s₀, hs₀, hs₀_min⟩ := hS_comp.exists_isLeast ⟨s₁, hs₁, hs₁_ge⟩
  have hs₀_pos : 0 < s₀ := by
    rcases eq_or_lt_of_le hs₀.1.1 with h0 | hpos
    · exfalso; have : M ≤ |f 0| := h0 ▸ hs₀.2; linarith
    · exact hpos
  have hbd_s₀ : ∀ y ∈ Icc (0 : ℝ) s₀, |f y| ≤ M := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.2 with hy_eq | hy_lt
    · rw [hy_eq]
      have hlim : Tendsto (fun u ↦ |f u|) (𝓝[<] s₀) (𝓝 |f s₀|) :=
        (hf_cont.abs s₀ hs₀.1).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with u hu
          exact ⟨hu.1.le, hu.2.le.trans hs₀.1.2⟩))
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with u hu
      by_contra hu_gt; push Not at hu_gt
      linarith [hs₀_min ⟨⟨hu.1.le, hu.2.le.trans hs₀.1.2⟩, hu_gt.le⟩, hu.2]
    · by_contra hy_gt; push Not at hy_gt
      linarith [hs₀_min ⟨⟨hy.1, hy.2.trans hs₀.1.2⟩, hy_gt.le⟩, hy_lt]
  have hs₀_ge : M ≤ |f s₀| := hs₀.2; linarith [hstep s₀ ⟨hs₀_pos, hs₀.1.2⟩ hbd_s₀]

private lemma clamped_orderOne_bounds {lam x₁ y₁ s₀ : ℝ} (hx₁ : x₁ ≤ -1) (hy₁ : |y₁| < 1)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 s₀)) (hu0 : u 0 = x₁)
    (hu_bd : ∀ y ∈ Icc (0 : ℝ) s₀, |u y| ≤ orderOneRadius x₁)
    (hu_ode : ∀ y ∈ Ioo (0 : ℝ) s₀, HasDerivAt u (errorFirstOrderRHS 0 lam x₁ y₁ y (u y)) y) :
    ∀ y ∈ Icc (0 : ℝ) s₀, -orderOneBound x₁ < u y ∧ u y < 0 := by
  set B : ℝ := orderOneBound x₁
  set R : ℝ := orderOneRadius x₁
  have hB_pos : 0 < B := by dsimp only [B]; rw [orderOneBound_apply]; nlinarith
  have hR_pos : 0 < R := by dsimp only [R]; rw [orderOneRadius_apply]; linarith
  have hB_ge_negx₁ : -x₁ ≤ B := by dsimp only [B]; rw [orderOneBound_apply]; nlinarith
  have hinit_low : -B < u 0 := by
    rw [hu0]; dsimp only [B]; rw [orderOneBound_apply]; nlinarith
  have hinit_up : u 0 < 0 := by rw [hu0]; linarith
  let Fc : ℝ → ℝ → ℝ := fun t w ↦ errorFirstOrderRHS 0 lam x₁ y₁ t (clampR R w)
  have hFc_lip : ∀ t ∈ Ioo (0 : ℝ) s₀, ∀ w₁ w₂ : ℝ,
      |Fc t w₁ - Fc t w₂| ≤ (lam ^ 2 * R + 3) * |w₁ - w₂| := fun t _ w₁ w₂ ↦ by
    have hdiff : Fc t w₁ - Fc t w₂ =
        (lam ^ 2 / 2) * (clampR R w₁ ^ 2 - clampR R w₂ ^ 2) -
          (2 + Real.cos (lam ^ 2 * t)) * (clampR R w₁ - clampR R w₂) := by
      dsimp only [Fc]; rw [errorFirstOrderRHS_zero, errorFirstOrderRHS_zero]; ring
    have h1 : |(lam ^ 2 / 2) * (clampR R w₁ ^ 2 - clampR R w₂ ^ 2)| ≤
        lam ^ 2 * R * |w₁ - w₂| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (lam ^ 2 / 2) * |clampR R w₁ ^ 2 - clampR R w₂ ^ 2|
          ≤ (lam ^ 2 / 2) * (2 * R * |w₁ - w₂|) :=
            mul_le_mul_of_nonneg_left (abs_clampR_sq_sub_le hR_pos.le w₁ w₂) (by positivity)
        _ = lam ^ 2 * R * |w₁ - w₂| := by ring
    have hcos : |2 + Real.cos (lam ^ 2 * t)| ≤ 3 := abs_le.mpr
      ⟨by linarith [Real.neg_one_le_cos (lam ^ 2 * t)],
        by linarith [Real.cos_le_one (lam ^ 2 * t)]⟩
    have h2 : |(2 + Real.cos (lam ^ 2 * t)) * (clampR R w₁ - clampR R w₂)| ≤ 3 * |w₁ - w₂| := by
      rw [abs_mul]
      exact mul_le_mul hcos (abs_clampR_sub_le R w₁ w₂) (abs_nonneg _) (by positivity)
    rw [hdiff]; exact (abs_sub _ _).trans (by linarith)
  have hFc_u : ∀ t ∈ Ioo (0 : ℝ) s₀, HasDerivAt u (Fc t (u t)) t := fun t ht ↦ by
    dsimp only [Fc]; rw [clampR_eq_self (hu_bd t (Ioo_subset_Icc_self ht))]; exact hu_ode t ht
  have hsub_low : ∀ t ∈ Ioo (0 : ℝ) s₀, (0 : ℝ) ≤ Fc t (-B) := fun t _ ↦ by
    dsimp only [Fc]
    rw [clampR_eq_self (by
      rw [abs_neg, abs_of_pos hB_pos]; dsimp only [R]; rw [orderOneRadius_apply]; linarith),
      errorFirstOrderRHS_zero]
    have hBsq : x₁ ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonpos (by linarith), abs_of_pos hB_pos]; exact hB_ge_negx₁)
    have h1 : 0 ≤ (lam ^ 2 / 2) * (B ^ 2 - x₁ ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hBsq)
    have h2 : B ≤ (2 + Real.cos (lam ^ 2 * t)) * B :=
      le_mul_of_one_le_left hB_pos.le (by linarith [Real.neg_one_le_cos (lam ^ 2 * t)])
    have h3 : -1 ≤ -Real.sin (lam ^ 2 * t) := by linarith [Real.sin_le_one (lam ^ 2 * t)]
    have hy1_gt : -1 < y₁ := (abs_lt.mp hy₁).1
    have hB_def : B = x₁ ^ 2 - 3 * x₁ + 2 := orderOneBound_apply x₁
    have hmain : (lam ^ 2 / 2) * (-B) ^ 2 - (2 + Real.cos (lam ^ 2 * t)) * (-B) -
        Real.sin (lam ^ 2 * t) + y₁ - (lam ^ 2 / 2) * x₁ ^ 2 + 3 * x₁ =
        (lam ^ 2 / 2) * (B ^ 2 - x₁ ^ 2) + (2 + Real.cos (lam ^ 2 * t)) * B -
          Real.sin (lam ^ 2 * t) + y₁ + 3 * x₁ := by ring
    have hx₁_sq : 0 ≤ x₁ ^ 2 := sq_nonneg x₁
    linarith
  have hsup_up : ∀ t ∈ Ioo (0 : ℝ) s₀, Fc t 0 ≤ 0 := fun t _ ↦ by
    dsimp only [Fc]
    rw [clampR_eq_self (by rw [abs_zero]; exact hR_pos.le), errorFirstOrderRHS_zero]
    have hsin : -Real.sin (lam ^ 2 * t) ≤ 1 := by linarith [Real.neg_one_le_sin (lam ^ 2 * t)]
    have hy1_lt : y₁ < 1 := (abs_lt.mp hy₁).2
    have hsq : 0 ≤ (lam ^ 2 / 2) * x₁ ^ 2 := by positivity
    linarith
  have hlow := ODE.ode_comparison_lt_of_lt (a := 0) (b := s₀) (K := lam ^ 2 * R + 3) (F := Fc)
    (φ₁ := fun _ ↦ -B) (φ₂ := u) (φ₁' := fun _ ↦ 0) (φ₂' := fun t ↦ Fc t (u t))
    (by positivity) continuousOn_const hu_cont (fun t _ ↦ hasDerivAt_const t (-B)) hFc_u
    hFc_lip hsub_low (fun _ _ ↦ le_rfl) hinit_low
  have hup := ODE.ode_comparison_lt_of_lt (a := 0) (b := s₀) (K := lam ^ 2 * R + 3) (F := Fc)
    (φ₁ := u) (φ₂ := fun _ ↦ 0) (φ₁' := fun t ↦ Fc t (u t)) (φ₂' := fun _ ↦ 0)
    (by positivity) hu_cont continuousOn_const hFc_u (fun t _ ↦ hasDerivAt_const t (0 : ℝ))
    hFc_lip (fun _ _ ↦ le_rfl) hsup_up hinit_up
  exact fun y hy ↦ ⟨hlow y hy, hup y hy⟩

private lemma orderOneW_barriers {lam x₁ y₁ : ℝ} (hlam : lam ≠ 0) (hlam_lt : |lam| < 1)
    (hx₁ : x₁ ≤ -1) (hy₁ : |y₁| < 1) {v₁ : ℝ → ℝ}
    (hv_cont : ContinuousOn v₁ (Icc 0 (2 * π / lam ^ 2))) (hv0 : v₁ 0 = x₁)
    (hv_ode : ∀ y ∈ Ioo (0 : ℝ) (2 * π / lam ^ 2),
      HasDerivAt v₁ (errorFirstOrderRHS 0 lam x₁ y₁ y (v₁ y)) y)
    (hv_bd : ∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2), -orderOneBound x₁ ≤ v₁ y ∧ v₁ y < 0) :
    ∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2),
      orderOneBarLow lam x₁ y ≤ orderOneW lam v₁ y ∧
        orderOneW lam v₁ y ≤ orderOneBarUp lam x₁ y := by
  set L : ℝ := 2 * π / lam ^ 2; set B : ℝ := orderOneBound x₁
  have hL_pos : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam)
  have hB_pos : 0 < B := by dsimp only [B]; rw [orderOneBound_apply]; nlinarith
  have hlam2_le : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam_lt.le]
  have hB_neg : -B = -x₁ ^ 2 + 3 * x₁ - 2 := by dsimp only [B]; rw [orderOneBound_apply]; ring
  set Mw : ℝ :=
    max (Real.exp (5 * π / lam ^ 2) * B) (-x₁ + B * Real.exp (5 * π / lam ^ 2) * L) + 1
  have hMw_pos : 0 < Mw := by positivity
  have hMw1 : Real.exp (5 * π / lam ^ 2) * B ≤ Mw := by
    dsimp only [Mw]; exact (le_max_left _ _).trans (by linarith)
  have hw_cont : ContinuousOn (orderOneW lam v₁) (Icc 0 L) :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).add
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const
        (lam ^ 2)))).continuousOn.mul hv_cont
  have hw_bd : ∀ y ∈ Icc 0 L, |orderOneW lam v₁ y| ≤ Mw := fun y hy ↦ by
    rw [orderOneW_apply, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hv_abs : |v₁ y| ≤ B := abs_le.mpr ⟨(hv_bd y hy).1, by linarith [(hv_bd y hy).2]⟩
    exact (mul_le_mul (Real.exp_le_exp.mpr (intFactorExp_le hlam hy.2)) hv_abs
      (abs_nonneg _) (Real.exp_pos _).le).trans hMw1
  have hup_bd : ∀ y ∈ Icc 0 L, |orderOneBarUp lam x₁ y| ≤ Mw := fun y hy ↦ by
    rw [orderOneBarUp_apply]
    have hden_nonpos : lam ^ 2 * x₁ * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg lam) (by linarith)) hy.1
    have hden_pos : 0 < 2 - lam ^ 2 * x₁ * y := by linarith
    have habs : |2 * x₁ / (2 - lam ^ 2 * x₁ * y)| ≤ -x₁ := by
      rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_two, abs_of_nonpos (by linarith),
        div_le_iff₀ hden_pos]; nlinarith
    have hnegx : -x₁ ≤ B := by dsimp only [B]; rw [orderOneBound_apply]; nlinarith
    have hexp1 : 1 ≤ Real.exp (5 * π / lam ^ 2) :=
      Real.one_le_exp (div_nonneg (by positivity) (sq_nonneg lam))
    exact (habs.trans (hnegx.trans (le_mul_of_one_le_left hB_pos.le hexp1))).trans hMw1
  let Gc : ℝ → ℝ → ℝ := fun y w ↦
    (lam ^ 2 / 2) * Real.exp (-intFactorExp lam y) * clampR Mw w ^ 2 +
      Real.exp (intFactorExp lam y) *
        (y₁ - (lam ^ 2 / 2) * x₁ ^ 2 + 3 * x₁ - Real.sin (lam ^ 2 * y))
  have hGc_lip : ∀ y ∈ Ioo 0 L, ∀ w₁ w₂ : ℝ, w₂ ≤ w₁ →
      Gc y w₁ - Gc y w₂ ≤ (lam ^ 2 * Mw) * (w₁ - w₂) := fun y hy w₁ w₂ hw ↦ by
    have hdiff : Gc y w₁ - Gc y w₂ =
        (lam ^ 2 / 2) * Real.exp (-intFactorExp lam y) *
          (clampR Mw w₁ ^ 2 - clampR Mw w₂ ^ 2) := by dsimp only [Gc]; ring
    have hexp_le1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intFactorExp_nonneg hlam hy.1.le))
    rw [hdiff]; refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    calc (lam ^ 2 / 2) * Real.exp (-intFactorExp lam y) * |clampR Mw w₁ ^ 2 - clampR Mw w₂ ^ 2|
        ≤ (lam ^ 2 / 2) * 1 * (2 * Mw * |w₁ - w₂|) := by
          gcongr; exact abs_clampR_sq_sub_le hMw_pos.le w₁ w₂
      _ = (lam ^ 2 * Mw) * (w₁ - w₂) := by rw [abs_of_nonneg (sub_nonneg.mpr hw)]; ring
  have hGc_w : ∀ y ∈ Ioo 0 L, HasDerivAt (orderOneW lam v₁) (Gc y (orderOneW lam v₁ y)) y :=
    fun y hy ↦ by
      dsimp only [Gc]; rw [clampR_eq_self (hw_bd y (Ioo_subset_Icc_self hy))]
      exact hasDerivAt_orderOneW hlam (hv_ode y hy)
  have hGc_low : ∀ y ∈ Ioo 0 L,
      (-x₁ ^ 2 + 3 * x₁ - 2) * Real.exp (5 * π / lam ^ 2) ≤ Gc y (orderOneBarLow lam x₁ y) :=
    fun y hy ↦ by
      dsimp only [Gc]
      have hquad_nn : 0 ≤ (lam ^ 2 / 2) * Real.exp (-intFactorExp lam y) *
          clampR Mw (orderOneBarLow lam x₁ y) ^ 2 := by positivity
      have hbr_low : -B ≤ y₁ - (lam ^ 2 / 2) * x₁ ^ 2 + 3 * x₁ - Real.sin (lam ^ 2 * y) := by
        have hy1 := (abs_lt.mp hy₁).1.le; have hsin := Real.sin_le_one (lam ^ 2 * y)
        have hxsq : (lam ^ 2 / 2) * x₁ ^ 2 ≤ x₁ ^ 2 := by nlinarith [sq_nonneg x₁]
        linarith
      have hE_le := Real.exp_le_exp.mpr (intFactorExp_le hlam hy.2.le)
      have hprod1 : -B * Real.exp (5 * π / lam ^ 2) ≤ -B * Real.exp (intFactorExp lam y) := by
        nlinarith [hB_pos]
      have hprod2 : -B * Real.exp (intFactorExp lam y) ≤ Real.exp (intFactorExp lam y) *
          (y₁ - (lam ^ 2 / 2) * x₁ ^ 2 + 3 * x₁ - Real.sin (lam ^ 2 * y)) := by
        rw [mul_comm (-B)]; exact mul_le_mul_of_nonneg_left hbr_low (Real.exp_pos _).le
      rw [← hB_neg]; linarith
  have hGc_up : ∀ y ∈ Ioo 0 L,
      Gc y (orderOneBarUp lam x₁ y) ≤ (lam ^ 2 / 2) * orderOneBarUp lam x₁ y ^ 2 :=
    fun y hy ↦ by
      dsimp only [Gc]; rw [clampR_eq_self (hup_bd y (Ioo_subset_Icc_self hy))]
      have hexp_le1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intFactorExp_nonneg hlam hy.1.le))
      have h1 : (lam ^ 2 / 2) * Real.exp (-intFactorExp lam y) * orderOneBarUp lam x₁ y ^ 2 ≤
          (lam ^ 2 / 2) * orderOneBarUp lam x₁ y ^ 2 := by
        calc (lam ^ 2 / 2) * Real.exp (-intFactorExp lam y) * orderOneBarUp lam x₁ y ^ 2
            ≤ (lam ^ 2 / 2) * 1 * orderOneBarUp lam x₁ y ^ 2 := by gcongr
          _ = (lam ^ 2 / 2) * orderOneBarUp lam x₁ y ^ 2 := by ring
      have hbr_neg : y₁ - (lam ^ 2 / 2) * x₁ ^ 2 + 3 * x₁ - Real.sin (lam ^ 2 * y) ≤ 0 := by
        have hy1 := (abs_lt.mp hy₁).2.le; have hsin := Real.neg_one_le_sin (lam ^ 2 * y)
        have hxsq : 0 ≤ (lam ^ 2 / 2) * x₁ ^ 2 := by positivity
        linarith
      linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (intFactorExp lam y)).le hbr_neg]
  have hup_cont : ContinuousOn (orderOneBarUp lam x₁) (Icc 0 L) := fun y hy ↦
    (hasDerivAt_orderOneBarUp lam (by linarith) hy.1).continuousAt.continuousWithinAt
  have hlow_cont : ContinuousOn (orderOneBarLow lam x₁) (Icc 0 L) := fun y _ ↦
    (hasDerivAt_orderOneBarLow lam x₁ y).continuousAt.continuousWithinAt
  have hinit_w : orderOneW lam v₁ 0 = x₁ := by rw [orderOneW_zero, hv0]
  have hcmp_low := ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := lam ^ 2 * Mw) (F := Gc)
    (φ₁ := orderOneBarLow lam x₁) (φ₂ := orderOneW lam v₁)
    (φ₁' := fun _ ↦ (-x₁ ^ 2 + 3 * x₁ - 2) * Real.exp (5 * π / lam ^ 2))
    (φ₂' := fun y ↦ Gc y (orderOneW lam v₁ y))
    (by positivity) hlow_cont hw_cont (fun y _ ↦ hasDerivAt_orderOneBarLow lam x₁ y) hGc_w
    hGc_lip hGc_low (fun _ _ ↦ le_rfl) (by rw [orderOneBarLow_zero, hinit_w])
  have hcmp_up := ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := lam ^ 2 * Mw) (F := Gc)
    (φ₁ := orderOneW lam v₁) (φ₂ := orderOneBarUp lam x₁)
    (φ₁' := fun y ↦ Gc y (orderOneW lam v₁ y))
    (φ₂' := fun y ↦ (lam ^ 2 / 2) * orderOneBarUp lam x₁ y ^ 2)
    (by positivity) hw_cont hup_cont hGc_w
    (fun y hy ↦ hasDerivAt_orderOneBarUp lam (by linarith) hy.1.le)
    hGc_lip (fun _ _ ↦ le_rfl) hGc_up (by rw [orderOneBarUp_zero, hinit_w])
  exact fun y hy ↦ ⟨hcmp_low y hy, hcmp_up y hy⟩

/-- Global existence, uniform-in-`λ` bounds, integrating-factor barriers, and uniqueness on
`[0, 2π / λ²]` (`Lemma 4.2`). -/
theorem lemma_4_2 {lam x₁ y₁ : ℝ} (hlam : lam ≠ 0) (hlam_lt : |lam| < 1)
    (hx₁ : x₁ ≤ -1) (hy₁ : |y₁| < 1) :
    let v₁ := errorSolFlow 0 lam x₁ y₁ (orderOneRadius x₁)
    ContDiff ℝ 2 v₁ ∧
      v₁ 0 = x₁ ∧
      deriv v₁ 0 = y₁ ∧
      (∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2),
        HasDerivAt v₁ (errorFirstOrderRHS 0 lam x₁ y₁ y (v₁ y)) y) ∧
      (∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2), -orderOneBound x₁ ≤ v₁ y ∧ v₁ y < 0) ∧
      (∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2),
        orderOneBarLow lam x₁ y ≤ orderOneW lam v₁ y ∧
          orderOneW lam v₁ y ≤ orderOneBarUp lam x₁ y) ∧
      ∀ w : ℝ → ℝ, ContinuousOn w (Icc (0 : ℝ) (2 * π / lam ^ 2)) → w 0 = x₁ →
        (∀ y ∈ Ioo (0 : ℝ) (2 * π / lam ^ 2),
          HasDerivAt w (errorFirstOrderRHS 0 lam x₁ y₁ y (w y)) y) →
        EqOn w v₁ (Icc (0 : ℝ) (2 * π / lam ^ 2)) := by
  set L : ℝ := 2 * π / lam ^ 2
  set B : ℝ := orderOneBound x₁
  set R : ℝ := orderOneRadius x₁
  set v₁ : ℝ → ℝ := errorSolFlow 0 lam x₁ y₁ R
  have hL_pos : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam)
  have hB_pos : 0 < B := by dsimp only [B]; rw [orderOneBound_apply]; nlinarith
  have hR_eq : R = B + 1 := orderOneRadius_apply x₁
  have hR_pos : 0 < R := by linarith
  have hx₁_abs : |x₁| < B + 1 / 2 := by
    rw [abs_of_nonpos (by linarith)]; dsimp only [B]; rw [orderOneBound_apply]; nlinarith
  have hv_abs_lt : ∀ y ∈ Icc 0 L, |v₁ y| < B + 1 / 2 := by
    refine exit_time_abs_bound (continuous_errorSolFlow 0 lam x₁ y₁ R).continuousOn
      (by rwa [show v₁ 0 = x₁ from errorSolFlow_zero_arg 0 lam x₁ y₁ R]) ?_
    intro s₀ hs₀ hbd
    have hbd_R : ∀ y ∈ Icc 0 s₀, |v₁ y| ≤ R := fun y hy ↦ by linarith [hbd y hy]
    have hode_s₀ : ∀ y ∈ Ioo 0 s₀, HasDerivAt v₁ (errorFirstOrderRHS 0 lam x₁ y₁ y (v₁ y)) y :=
      fun y hy ↦ hasDerivAt_errorSolFlow_of_bound hR_pos.le (hbd_R y (Ioo_subset_Icc_self hy))
    have hcmp := clamped_orderOne_bounds hx₁ hy₁
      (continuous_errorSolFlow 0 lam x₁ y₁ R).continuousOn
      (errorSolFlow_zero_arg 0 lam x₁ y₁ R) hbd_R hode_s₀ s₀ ⟨hs₀.1.le, le_rfl⟩
    exact abs_lt.mpr ⟨by linarith [hcmp.1], by linarith [hcmp.2]⟩
  have hv_bd_R : ∀ y ∈ Icc 0 L, |v₁ y| ≤ R := fun y hy ↦ by linarith [hv_abs_lt y hy]
  have hv_ode : ∀ y ∈ Icc 0 L, HasDerivAt v₁ (errorFirstOrderRHS 0 lam x₁ y₁ y (v₁ y)) y :=
    fun y hy ↦ hasDerivAt_errorSolFlow_of_bound hR_pos.le (hv_bd_R y hy)
  have hv_bounds : ∀ y ∈ Icc 0 L, -B ≤ v₁ y ∧ v₁ y < 0 := fun y hy ↦ by
    have hcmp := clamped_orderOne_bounds hx₁ hy₁
      (continuous_errorSolFlow 0 lam x₁ y₁ R).continuousOn
      (errorSolFlow_zero_arg 0 lam x₁ y₁ R) hv_bd_R (fun t ht ↦ hv_ode t (Ioo_subset_Icc_self ht))
      y hy
    exact ⟨hcmp.1.le, hcmp.2⟩
  have hdv0 : deriv v₁ 0 = y₁ := by
    have hd := (hv_ode 0 ⟨le_rfl, hL_pos.le⟩).deriv
    dsimp only [v₁] at hd ⊢; rwa [errorSolFlow_zero_arg, errorFirstOrderRHS_init] at hd
  have hbar := orderOneW_barriers hlam hlam_lt hx₁ hy₁
    (continuous_errorSolFlow 0 lam x₁ y₁ R).continuousOn
    (errorSolFlow_zero_arg 0 lam x₁ y₁ R) (fun t ht ↦ hv_ode t (Ioo_subset_Icc_self ht)) hv_bounds
  refine ⟨contDiff_two_errorSolFlow 0 lam x₁ y₁ R, errorSolFlow_zero_arg 0 lam x₁ y₁ R,
    hdv0, hv_ode, hv_bounds, hbar, ?_⟩
  intro w hw_cont hw0 hw_ode
  have hw_abs_lt : ∀ y ∈ Icc 0 L, |w y| < B + 1 / 2 := by
    refine exit_time_abs_bound hw_cont (by rwa [hw0]) ?_
    intro s₀ hs₀ hbd
    have hbd_R : ∀ y ∈ Icc 0 s₀, |w y| ≤ R := fun y hy ↦ by linarith [hbd y hy]
    have hcmp := clamped_orderOne_bounds hx₁ hy₁
      (hw_cont.mono (Icc_subset_Icc_right hs₀.2)) hw0 hbd_R
      (fun y hy ↦ hw_ode y ⟨hy.1, hy.2.trans_le hs₀.2⟩) s₀ ⟨hs₀.1.le, le_rfl⟩
    exact abs_lt.mpr ⟨by linarith [hcmp.1], by linarith [hcmp.2]⟩
  exact errorSolFlow_eq_of_hasDerivAt hR_pos.le ⟨le_rfl, hL_pos.le⟩ hw_cont hw0
    (fun y hy ↦ by linarith [hw_abs_lt y hy]) hw_ode

end Lemma42Section

/-! ### Shooting function, variational bounds, and Theorem 4.1 -/

section Theorem41Section

/-- Shooting defect `\Phi₁(λ, y₁)` from `\eqref{4.6}` at `x₁ = -2` (`R = orderOneRadius (-2)`). -/
def orderOnePhi (lam y₁ : ℝ) : ℝ :=
  -deriv (errorSolFlow 0 lam (-2) y₁ (orderOneRadius (-2))) (2 * π / lam ^ 2) +
    (lam ^ 2 / 2) *
      errorSolFlow 0 lam (-2) y₁ (orderOneRadius (-2)) (2 * π / lam ^ 2) ^ 2 +
    y₁ - (lam ^ 2 / 2) * (-2 : ℝ) ^ 2

theorem orderOnePhi_def (lam : ℝ) :
    orderOnePhi lam = fun y₁ ↦
      -deriv (errorSolFlow 0 lam (-2) y₁ (orderOneRadius (-2))) (2 * π / lam ^ 2) +
        (lam ^ 2 / 2) *
          errorSolFlow 0 lam (-2) y₁ (orderOneRadius (-2)) (2 * π / lam ^ 2) ^ 2 +
        y₁ - (lam ^ 2 / 2) * (-2 : ℝ) ^ 2 := by
  ext y₁; rw [orderOnePhi]

theorem orderOnePhi_apply (lam y₁ : ℝ) :
    orderOnePhi lam y₁ =
      -deriv (errorSolFlow 0 lam (-2) y₁ (orderOneRadius (-2))) (2 * π / lam ^ 2) +
        (lam ^ 2 / 2) *
          errorSolFlow 0 lam (-2) y₁ (orderOneRadius (-2)) (2 * π / lam ^ 2) ^ 2 +
        y₁ - (lam ^ 2 / 2) * (-2 : ℝ) ^ 2 := by
  rw [orderOnePhi]

private lemma orderOneBound_neg_two : orderOneBound (-2) = 12 := by
  rw [orderOneBound_apply]; norm_num

private lemma orderOneRadius_neg_two : orderOneRadius (-2) = 13 := by
  rw [orderOneRadius_apply, orderOneBound_neg_two]; norm_num

private lemma orderOnePhi_eq {lam y₁ : ℝ} (hlam : lam ≠ 0) (hlam_lt : |lam| < 1)
    (hy₁ : |y₁| < 1) :
    orderOnePhi lam y₁ =
      3 * (errorSolFlow 0 lam (-2) y₁ (orderOneRadius (-2)) (2 * π / lam ^ 2) + 2) := by
  have hL_pos : 0 < 2 * π / lam ^ 2 := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam)
  have h42 := lemma_4_2 hlam hlam_lt (by norm_num : (-2 : ℝ) ≤ -1) hy₁
  have hvL := (h42.2.2.2.1 (2 * π / lam ^ 2) ⟨hL_pos.le, le_rfl⟩).deriv
  have hdef := periodic_boundary_defect (n := 0) (lam := lam) (x₀ := -2) (y₀ := y₁) hlam hvL
  simp only [Nat.mul_zero, zero_add, approxSum_zero, approxBase_apply, Real.cos_zero] at hdef
  rw [orderOnePhi_apply]
  linarith

private lemma exp_neg_three_two_pi_div_le {lam : ℝ} (hlam : lam ≠ 0) :
    Real.exp (-3 * (2 * π / lam ^ 2)) ≤ lam ^ 2 := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  have hgt : 1 / lam ^ 2 ≤ Real.exp (6 * π / lam ^ 2) := by
    have hdiv : 1 / lam ^ 2 ≤ 6 * π / lam ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) hlam2.le
    linarith [Real.add_one_le_exp (6 * π / lam ^ 2)]
  rw [show -3 * (2 * π / lam ^ 2) = -(6 * π / lam ^ 2) by ring, Real.exp_neg]
  exact inv_le_of_inv_le₀ (by positivity) (by simpa [one_div] using hgt)

private lemma orderOnePhi_sub_id_le {lam y₁ : ℝ} (hlam : lam ≠ 0) (hlam_lt : |lam| < 1)
    (hy₁ : |y₁| < 1) :
    |orderOnePhi lam y₁ - y₁| ≤ 79 * lam ^ 2 := by
  set L : ℝ := 2 * π / lam ^ 2
  set v₁ : ℝ → ℝ := errorSolFlow 0 lam (-2) y₁ (orderOneRadius (-2))
  have hL_pos : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam)
  have hlam2_le : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam_lt.le]
  have h42 := lemma_4_2 hlam hlam_lt (by norm_num : (-2 : ℝ) ≤ -1) hy₁
  have hv_bd : ∀ y ∈ Icc 0 L, -12 ≤ v₁ y ∧ v₁ y < 0 := fun y hy ↦ by
    simpa only [orderOneBound_neg_two] using h42.2.2.2.2.1 y hy
  let vtilde : ℝ → ℝ := fun y ↦ -2 + (y₁ / 3) * (1 - Real.exp (-3 * y))
  let r₁ : ℝ → ℝ := fun y ↦ v₁ y - vtilde y
  let q : ℝ → ℝ := fun y ↦
    (lam ^ 2 / 2) * (v₁ y ^ 2 - 4) + (1 - Real.cos (lam ^ 2 * y)) * v₁ y - Real.sin (lam ^ 2 * y)
  have hv_c : ContinuousOn v₁ (Icc 0 L) :=
    (continuous_errorSolFlow 0 lam (-2) y₁ (orderOneRadius (-2))).continuousOn
  have hr_cont : ContinuousOn r₁ (Icc 0 L) :=
    hv_c.sub (by fun_prop : Continuous vtilde).continuousOn
  have hq_cont : ContinuousOn q (Icc 0 L) :=
    ((continuousOn_const.mul (hv_c.pow 2 |>.sub continuousOn_const)).add
      ((by fun_prop : Continuous fun y : ℝ ↦ 1 - Real.cos (lam ^ 2 * y)).continuousOn.mul
        hv_c)).sub (by fun_prop : Continuous fun y : ℝ ↦ Real.sin (lam ^ 2 * y)).continuousOn
  have hr0 : r₁ 0 = 0 := by dsimp only [r₁, vtilde, v₁]; rw [errorSolFlow_zero_arg]; norm_num
  have hr_deriv : ∀ y ∈ Ioo 0 L, HasDerivAt r₁ (-3 * r₁ y + q y) y := fun y hy ↦ by
    have hvt_d : HasDerivAt vtilde (y₁ * Real.exp (-3 * y)) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -3 * t) (-3) y := by
        simpa using (hasDerivAt_id y).const_mul (-3)
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-3 * t)) (3 * Real.exp (-3 * y)) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub hlin.exp).congr_deriv (by ring)
      exact ((hasDerivAt_const y (-2 : ℝ)).add (hsub.const_mul (y₁ / 3))).congr_deriv (by ring)
    refine ((h42.2.2.2.1 y (Ioo_subset_Icc_self hy)).sub hvt_d).congr_deriv ?_
    rw [errorFirstOrderRHS_zero]; dsimp only [r₁, vtilde, q]; ring
  have hq_bd : ∀ y ∈ Icc 0 L,
      |q y| ≤ 70 * lam ^ 2 + lam ^ 2 * (L - y) + 6 * lam ^ 2 * (L - y) ^ 2 := fun y hy ↦ by
    have hvy := hv_bd y hy
    have hv_abs : |v₁ y| ≤ 12 := abs_le.mpr ⟨hvy.1, by linarith [hvy.2]⟩
    have hvsq : |v₁ y ^ 2 - 4| ≤ 140 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v₁ y)], by nlinarith⟩
    have ht1 : |(lam ^ 2 / 2) * (v₁ y ^ 2 - 4)| ≤ 70 * lam ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hvsq (by positivity : 0 ≤ lam ^ 2 / 2)]
    have hL_eq : lam ^ 2 * L = 2 * π := mul_div_cancel₀ (2 * π) (pow_ne_zero 2 hlam)
    have hcos := one_sub_cos_dist_two_pi_le hL_eq (y := y)
    have ht2 : |(1 - Real.cos (lam ^ 2 * y)) * v₁ y| ≤ 6 * lam ^ 2 * (L - y) ^ 2 := by
      rw [abs_mul]
      calc |1 - Real.cos (lam ^ 2 * y)| * |v₁ y|
          ≤ ((lam ^ 2) ^ 2 * (L - y) ^ 2 / 2) * 12 :=
            mul_le_mul hcos hv_abs (abs_nonneg _) (by positivity)
        _ = 6 * (lam ^ 2 * lam ^ 2) * (L - y) ^ 2 := by ring
        _ ≤ 6 * (1 * lam ^ 2) * (L - y) ^ 2 := by gcongr
        _ = 6 * lam ^ 2 * (L - y) ^ 2 := by ring
    have ht3 : |Real.sin (lam ^ 2 * y)| ≤ lam ^ 2 * (L - y) := by
      rw [show lam ^ 2 * y = 2 * π - lam ^ 2 * (L - y) by linarith [hL_eq],
        Real.sin_two_pi_sub, abs_neg]
      calc |Real.sin (lam ^ 2 * (L - y))| ≤ |lam ^ 2 * (L - y)| := Real.abs_sin_le_abs
        _ = lam ^ 2 * (L - y) := abs_of_nonneg (mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hy.2))
    dsimp only [q]
    calc |(lam ^ 2 / 2) * (v₁ y ^ 2 - 4) + (1 - Real.cos (lam ^ 2 * y)) * v₁ y -
            Real.sin (lam ^ 2 * y)|
        ≤ |(lam ^ 2 / 2) * (v₁ y ^ 2 - 4)| + |(1 - Real.cos (lam ^ 2 * y)) * v₁ y| +
            |Real.sin (lam ^ 2 * y)| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 70 * lam ^ 2 + lam ^ 2 * (L - y) + 6 * lam ^ 2 * (L - y) ^ 2 := by linarith
  have hr_L := ode_damping_three_bound hL_pos.le (by positivity) (by positivity) (by positivity)
    hr_cont hq_cont hr0 hr_deriv hq_bd
  have hphi_diff : orderOnePhi lam y₁ - y₁ = 3 * r₁ L - y₁ * Real.exp (-3 * L) := by
    rw [orderOnePhi_eq hlam hlam_lt hy₁]; dsimp only [r₁, vtilde, v₁, L]; ring
  have hexp_L : |y₁ * Real.exp (-3 * L)| ≤ lam ^ 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |y₁| * Real.exp (-3 * L) ≤ 1 * lam ^ 2 :=
          mul_le_mul hy₁.le (exp_neg_three_two_pi_div_le hlam) (Real.exp_pos _).le zero_le_one
      _ = lam ^ 2 := one_mul _
  rw [hphi_diff]
  calc |3 * r₁ L - y₁ * Real.exp (-3 * L)|
      ≤ |3 * r₁ L| + |y₁ * Real.exp (-3 * L)| := abs_sub _ _
    _ = 3 * |r₁ L| + |y₁ * Real.exp (-3 * L)| := by rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 3 * ((70 * lam ^ 2) / 3 + lam ^ 2 / 9 + 2 * (6 * lam ^ 2) / 27) + lam ^ 2 := by gcongr
    _ ≤ 79 * lam ^ 2 := by linarith [sq_nonneg lam]

private lemma linear_var_ode_bounds {L : ℝ} {c z : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Icc 0 L)) (hz0 : z 0 = 0)
    (hz_ode : ∀ y ∈ Ioo 0 L, HasDerivAt z (c y * z y + 1) y)
    (hc_bd : ∀ y ∈ Ioo 0 L, -15 ≤ c y ∧ c y ≤ -1) :
    ∀ y ∈ Icc 0 L,
      0 ≤ z y ∧ z y ≤ 1 ∧
        (1 / 15 : ℝ) * (1 - Real.exp (-15 * y)) ≤ z y ∧ z y ≤ 1 - Real.exp (-y) := by
  let zLow : ℝ → ℝ := fun y ↦ (1 / 15 : ℝ) * (1 - Real.exp (-15 * y))
  let zUp : ℝ → ℝ := fun y ↦ 1 - Real.exp (-y)
  have hzLow_d : ∀ y ∈ Ioo 0 L, HasDerivAt zLow (Real.exp (-15 * y)) y := fun y _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -15 * t) (-15) y := by
      simpa using (hasDerivAt_id y).const_mul (-15)
    exact (((hasDerivAt_const y (1 : ℝ)).sub hlin.exp).const_mul (1 / 15 : ℝ)).congr_deriv
      (by ring)
  have hzUp_d : ∀ y ∈ Ioo 0 L, HasDerivAt zUp (Real.exp (-y)) y := fun y _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t) (-1) y := by
      simpa using (hasDerivAt_id y).const_mul (-1)
    exact ((hasDerivAt_const y (1 : ℝ)).sub hlin.exp).congr_deriv (by ring)
  let F : ℝ → ℝ → ℝ := fun y w ↦ c y * w + 1
  have hF_lip : ∀ y ∈ Ioo 0 L, ∀ w₁ w₂ : ℝ, w₂ ≤ w₁ → F y w₁ - F y w₂ ≤ 15 * (w₁ - w₂) :=
    fun y hy w₁ w₂ hw ↦ by
      dsimp only [F]
      have hcw : c y * (w₁ - w₂) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [(hc_bd y hy).2]) (sub_nonneg.mpr hw)
      have h15 : 0 ≤ 15 * (w₁ - w₂) := by linarith
      linarith [show c y * w₁ + 1 - (c y * w₂ + 1) = c y * (w₁ - w₂) by ring]
  have hsub_low : ∀ y ∈ Ioo 0 L, Real.exp (-15 * y) ≤ F y (zLow y) := fun y hy ↦ by
    dsimp only [F, zLow]
    have hzL_nn : 0 ≤ (1 / 15 : ℝ) * (1 - Real.exp (-15 * y)) := by
      have : Real.exp (-15 * y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hy.1])
      linarith
    linarith [mul_le_mul_of_nonneg_right (hc_bd y hy).1 hzL_nn]
  have hsup_up : ∀ y ∈ Ioo 0 L, F y (zUp y) ≤ Real.exp (-y) := fun y hy ↦ by
    dsimp only [F, zUp]
    have hzU_nn : 0 ≤ 1 - Real.exp (-y) := by
      have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hy.1])
      linarith
    linarith [mul_le_mul_of_nonneg_right (hc_bd y hy).2 hzU_nn]
  have hcmp_low := ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := 15) (F := F)
    (φ₁ := zLow) (φ₂ := z) (φ₁' := fun y ↦ Real.exp (-15 * y)) (φ₂' := fun y ↦ c y * z y + 1)
    (by norm_num) (by fun_prop : Continuous zLow).continuousOn hz_cont hzLow_d hz_ode hF_lip
    hsub_low (fun _ _ ↦ le_rfl) (by simp [zLow, hz0])
  have hcmp_up := ODE.ode_comparison_le_of_le (a := 0) (b := L) (K := 15) (F := F)
    (φ₁ := z) (φ₂ := zUp) (φ₁' := fun y ↦ c y * z y + 1) (φ₂' := fun y ↦ Real.exp (-y))
    (by norm_num) hz_cont (by fun_prop : Continuous zUp).continuousOn hz_ode hzUp_d hF_lip
    (fun _ _ ↦ le_rfl) hsup_up (by simp [zUp, hz0])
  intro y hy
  have hlow_nn : 0 ≤ (1 / 15 : ℝ) * (1 - Real.exp (-15 * y)) := by
    have : Real.exp (-15 * y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hy.1])
    linarith
  have hup_le : 1 - Real.exp (-y) ≤ 1 := by linarith [Real.exp_pos (-y)]
  exact ⟨hlow_nn.trans (hcmp_low y hy), (hcmp_up y hy).trans hup_le, hcmp_low y hy, hcmp_up y hy⟩

/-- Variational bounds `\eqref{4.11}`–`\eqref{4.13}` for `z = errorSolFlowDeriv`: when
`lam ≠ 0`, `|lam| < 1`, and `|y₁| < 1`, `(1/15)(1 - exp(-15 y)) ≤ z y ≤ 1 - exp(-y)` and hence
`0 ≤ z y ≤ 1` for all `y ∈ [0, 2π / λ²]`. -/
theorem orderOne_variational_bounds {lam y₁ : ℝ} (hlam : lam ≠ 0) (hlam_lt : |lam| < 1)
    (hy₁ : |y₁| < 1) :
    let L : ℝ := 2 * π / lam ^ 2
    let z : ℝ → ℝ := errorSolFlowDeriv 0 lam (-2) y₁ (orderOneRadius (-2))
    ∀ y ∈ Icc (0 : ℝ) L,
      0 ≤ z y ∧ z y ≤ 1 ∧
        (1 / 15 : ℝ) * (1 - Real.exp (-15 * y)) ≤ z y ∧ z y ≤ 1 - Real.exp (-y) := by
  set L : ℝ := 2 * π / lam ^ 2
  set R : ℝ := orderOneRadius (-2)
  set v₁ : ℝ → ℝ := errorSolFlow 0 lam (-2) y₁ R
  set z : ℝ → ℝ := errorSolFlowDeriv 0 lam (-2) y₁ R
  have hL_pos : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam)
  have hR_eq : R = 13 := orderOneRadius_neg_two
  have hlam2_le : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam_lt.le]
  have h42 := lemma_4_2 hlam hlam_lt (by norm_num : (-2 : ℝ) ≤ -1) hy₁
  have hv_bd : ∀ y ∈ Icc 0 L, -12 ≤ v₁ y ∧ v₁ y < 0 := fun y hy ↦ by
    simpa only [orderOneBound_neg_two] using h42.2.2.2.2.1 y hy
  have hbd_R : ∀ y ∈ Icc 0 L, |v₁ y| ≤ R := fun y hy ↦ by
    rw [hR_eq]
    exact (abs_le.mpr ⟨(hv_bd y hy).1, by linarith [(hv_bd y hy).2]⟩).trans (by norm_num)
  obtain ⟨hz0, hz_cont, hz_ode⟩ :=
    hasDerivAt_errorSolFlowDeriv (n := 0) (lam := lam) (x₀ := -2) (y₀ := y₁) (R := R) (L := L)
      (by rw [hR_eq]; norm_num) hL_pos.le hbd_R
  let c : ℝ → ℝ := fun y ↦ lam ^ 2 * v₁ y - (2 + Real.cos (lam ^ 2 * y))
  have hz_ode' : ∀ y ∈ Ioo 0 L, HasDerivAt z (c y * z y + 1) y := fun y hy ↦ by
    have h := hz_ode y hy
    rw [Nat.mul_zero, zero_add, approxSum_zero, approxBase_apply] at h
    exact h.congr_deriv (by dsimp only [c]; ring)
  have hc_bd : ∀ y ∈ Ioo 0 L, -15 ≤ c y ∧ c y ≤ -1 := fun y hy ↦ by
    have hvy := hv_bd y (Ioo_subset_Icc_self hy)
    have h1 : -12 ≤ lam ^ 2 * v₁ y := by nlinarith [sq_nonneg lam, hlam2_le, hvy.1, hvy.2]
    have h2 : lam ^ 2 * v₁ y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg lam) hvy.2.le
    dsimp only [c]
    exact ⟨by linarith [Real.cos_le_one (lam ^ 2 * y)],
      by linarith [Real.neg_one_le_cos (lam ^ 2 * y)]⟩
  exact linear_var_ode_bounds hz_cont hz0 hz_ode' hc_bd

private lemma deriv_orderOnePhi_sub_one_le {lam y₁ : ℝ} (hlam : lam ≠ 0) (hlam_lt : |lam| < 1)
    (hy₁ : |y₁| < 1) :
    |deriv (orderOnePhi lam) y₁ - 1| ≤ 16 * lam ^ 2 := by
  set L : ℝ := 2 * π / lam ^ 2
  set R : ℝ := orderOneRadius (-2)
  set v₁ : ℝ → ℝ := errorSolFlow 0 lam (-2) y₁ R
  have hL_pos : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam)
  have hlam2_le : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam_lt.le]
  have h42₁ := lemma_4_2 hlam hlam_lt (by norm_num : (-2 : ℝ) ≤ -1) hy₁
  have hv₁_bd : ∀ y ∈ Icc 0 L, -12 ≤ v₁ y ∧ v₁ y < 0 := fun y hy ↦ by
    simpa only [orderOneBound_neg_two] using h42₁.2.2.2.2.1 y hy
  have hphi_nhds : orderOnePhi lam =ᶠ[𝓝 y₁] fun z ↦ 3 * (errorSolFlow 0 lam (-2) z R L + 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hy₁)] with z hz
    exact orderOnePhi_eq hlam hlam_lt (abs_lt.mpr hz)
  have hparam_d : HasDerivAt (fun z ↦ 3 * (errorSolFlow 0 lam (-2) z R L + 2))
      (3 * deriv (fun z ↦ errorSolFlow 0 lam (-2) z R L) y₁) y₁ :=
    (((contDiff_errorSolFlow_param 0 lam (-2) R L).differentiable
      (by simp) y₁).hasDerivAt.add_const 2).const_mul 3
  have hphi_d : HasDerivAt (orderOnePhi lam) (deriv (orderOnePhi lam) y₁) y₁ :=
    (hparam_d.congr_of_eventuallyEq hphi_nhds).differentiableAt.hasDerivAt
  have hslope_bd : ∀ w ∈ Ioo (-1 : ℝ) 1 \ {y₁},
      |(w - y₁)⁻¹ * (orderOnePhi lam w - orderOnePhi lam y₁) - 1| ≤ 16 * lam ^ 2 := by
    intro w hw
    have hw_abs : |w| < 1 := abs_lt.mpr hw.1
    have hwy : w - y₁ ≠ 0 := sub_ne_zero.mpr hw.2
    set vw : ℝ → ℝ := errorSolFlow 0 lam (-2) w R
    have h42w := lemma_4_2 hlam hlam_lt (by norm_num : (-2 : ℝ) ≤ -1) hw_abs
    have hvw_bd : ∀ y ∈ Icc 0 L, -12 ≤ vw y ∧ vw y < 0 := fun y hy ↦ by
      simpa only [orderOneBound_neg_two] using h42w.2.2.2.2.1 y hy
    let Δ : ℝ → ℝ := fun y ↦ (vw y - v₁ y) / (w - y₁)
    let c : ℝ → ℝ := fun y ↦ (lam ^ 2 / 2) * (vw y + v₁ y) - (2 + Real.cos (lam ^ 2 * y))
    have hΔ_cont : ContinuousOn Δ (Icc 0 L) :=
      ((continuous_errorSolFlow 0 lam (-2) w R).sub
        (continuous_errorSolFlow 0 lam (-2) y₁ R)).div_const (w - y₁) |>.continuousOn
    have hΔ0 : Δ 0 = 0 := by
      dsimp only [Δ, vw, v₁]
      rw [errorSolFlow_zero_arg, errorSolFlow_zero_arg, sub_self, zero_div]
    have hΔ_ode : ∀ y ∈ Ioo 0 L, HasDerivAt Δ (c y * Δ y + 1) y := fun y hy ↦ by
      have hyI := Ioo_subset_Icc_self hy
      refine (((h42w.2.2.2.1 y hyI).sub (h42₁.2.2.2.1 y hyI)).div_const (w - y₁)).congr_deriv ?_
      rw [errorFirstOrderRHS_zero, errorFirstOrderRHS_zero]; dsimp only [Δ, c]
      field_simp [hwy]; ring
    have hc_bd : ∀ y ∈ Ioo 0 L, -15 ≤ c y ∧ c y ≤ -1 := fun y hy ↦ by
      have hyI := Ioo_subset_Icc_self hy
      have h1 : -12 ≤ (lam ^ 2 / 2) * (vw y + v₁ y) := by
        nlinarith [sq_nonneg lam, hlam2_le, (hvw_bd y hyI).1, (hv₁_bd y hyI).1,
          (hvw_bd y hyI).2, (hv₁_bd y hyI).2]
      have h2 : (lam ^ 2 / 2) * (vw y + v₁ y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith [(hvw_bd y hyI).2, (hv₁_bd y hyI).2])
      dsimp only [c]
      exact ⟨by linarith [Real.cos_le_one (lam ^ 2 * y)],
        by linarith [Real.neg_one_le_cos (lam ^ 2 * y)]⟩
    have hΔ01 := linear_var_ode_bounds hΔ_cont hΔ0 hΔ_ode hc_bd
    let s₁ : ℝ → ℝ := fun y ↦ Δ y - (1 / 3 : ℝ) * (1 - Real.exp (-3 * y))
    let q : ℝ → ℝ := fun y ↦
      ((lam ^ 2 / 2) * (vw y + v₁ y) + (1 - Real.cos (lam ^ 2 * y))) * Δ y
    have hvw_c : ContinuousOn vw (Icc 0 L) :=
      (continuous_errorSolFlow 0 lam (-2) w R).continuousOn
    have hv₁_c : ContinuousOn v₁ (Icc 0 L) :=
      (continuous_errorSolFlow 0 lam (-2) y₁ R).continuousOn
    have hs_cont : ContinuousOn s₁ (Icc 0 L) := hΔ_cont.sub (by
      fun_prop : Continuous fun y : ℝ ↦ (1 / 3 : ℝ) * (1 - Real.exp (-3 * y))).continuousOn
    have hq_cont : ContinuousOn q (Icc 0 L) :=
      ((continuousOn_const.mul (hvw_c.add hv₁_c)).add
        (by fun_prop : Continuous fun y : ℝ ↦ 1 - Real.cos (lam ^ 2 * y)).continuousOn).mul
        hΔ_cont
    have hs_ode : ∀ y ∈ Ioo 0 L, HasDerivAt s₁ (-3 * s₁ y + q y) y := fun y hy ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -3 * t) (-3) y := by
        simpa using (hasDerivAt_id y).const_mul (-3)
      have hexp := (((hasDerivAt_const y (1 : ℝ)).sub hlin.exp).const_mul (1 / 3 : ℝ)).congr_deriv
        (by ring)
      refine ((hΔ_ode y hy).sub hexp).congr_deriv ?_; dsimp only [s₁, q, c]; ring
    have hq_bd : ∀ y ∈ Icc 0 L,
        |q y| ≤ 12 * lam ^ 2 + 0 * (L - y) + (lam ^ 2 / 2) * (L - y) ^ 2 := fun y hy ↦ by
      have hΔ_abs : |Δ y| ≤ 1 := abs_le.mpr ⟨by linarith [(hΔ01 y hy).1], (hΔ01 y hy).2.1⟩
      have hsum_abs : |vw y + v₁ y| ≤ 24 := abs_le.mpr
        ⟨by linarith [(hvw_bd y hy).1, (hv₁_bd y hy).1],
          by linarith [(hvw_bd y hy).2, (hv₁_bd y hy).2]⟩
      have h1 : |(lam ^ 2 / 2) * (vw y + v₁ y)| ≤ 12 * lam ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hsum_abs (by positivity : 0 ≤ lam ^ 2 / 2)]
      have hcos : |1 - Real.cos (lam ^ 2 * y)| ≤ (lam ^ 2 / 2) * (L - y) ^ 2 := by
        have hc := one_sub_cos_dist_two_pi_le
          (show lam ^ 2 * L = 2 * π from mul_div_cancel₀ (2 * π) (pow_ne_zero 2 hlam)) (y := y)
        calc |1 - Real.cos (lam ^ 2 * y)| ≤ (lam ^ 2) ^ 2 * (L - y) ^ 2 / 2 := hc
          _ = (lam ^ 2 * lam ^ 2) * (L - y) ^ 2 / 2 := by ring
          _ ≤ (1 * lam ^ 2) * (L - y) ^ 2 / 2 := by gcongr
          _ = (lam ^ 2 / 2) * (L - y) ^ 2 := by ring
      dsimp only [q]; rw [abs_mul]
      calc |(lam ^ 2 / 2) * (vw y + v₁ y) + (1 - Real.cos (lam ^ 2 * y))| * |Δ y|
          ≤ (|(lam ^ 2 / 2) * (vw y + v₁ y)| + |1 - Real.cos (lam ^ 2 * y)|) * 1 :=
            mul_le_mul (abs_add_le _ _) hΔ_abs (abs_nonneg _) (by positivity)
        _ ≤ 12 * lam ^ 2 + 0 * (L - y) + (lam ^ 2 / 2) * (L - y) ^ 2 := by linarith
    have hs_L := ode_damping_three_bound hL_pos.le (by positivity) le_rfl (by positivity)
      hs_cont hq_cont (by simp [s₁, hΔ0]) hs_ode hq_bd
    have hslope_eq : (w - y₁)⁻¹ * (orderOnePhi lam w - orderOnePhi lam y₁) = 3 * Δ L := by
      rw [orderOnePhi_eq hlam hlam_lt hw_abs, orderOnePhi_eq hlam hlam_lt hy₁]
      dsimp only [Δ, vw, v₁]; field_simp [hwy]; ring
    rw [hslope_eq, show 3 * Δ L - 1 = 3 * s₁ L - Real.exp (-3 * L) by dsimp only [s₁]; ring]
    calc |3 * s₁ L - Real.exp (-3 * L)|
        ≤ |3 * s₁ L| + |Real.exp (-3 * L)| := abs_sub _ _
      _ = 3 * |s₁ L| + Real.exp (-3 * L) := by
          rw [abs_mul, abs_of_pos (by norm_num), abs_of_pos (Real.exp_pos _)]
      _ ≤ 3 * ((12 * lam ^ 2) / 3 + 0 / 9 + 2 * (lam ^ 2 / 2) / 27) + lam ^ 2 := by
          gcongr; exact exp_neg_three_two_pi_div_le hlam
      _ ≤ 16 * lam ^ 2 := by linarith [sq_nonneg lam]
  have htend : Tendsto (fun w ↦ |(w - y₁)⁻¹ * (orderOnePhi lam w - orderOnePhi lam y₁) - 1|)
      (𝓝[≠] y₁) (𝓝 |deriv (orderOnePhi lam) y₁ - 1|) := by
    refine (continuous_abs.continuousAt.tendsto.comp
      ((hasDerivAt_iff_tendsto_slope.mp hphi_d).sub_const 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    simp only [Function.comp_def, slope_def_field, inv_mul_eq_div]
  refine le_of_tendsto htend ?_
  filter_upwards [inter_mem_nhdsWithin ({y₁}ᶜ : Set ℝ) (isOpen_Ioo.mem_nhds (abs_lt.mp hy₁))]
    with w hw
  exact hslope_bd w ⟨hw.2, hw.1⟩

/-- Existence and uniqueness of the shooting root `y₁ ∈ (-1, 1)` solving `orderOnePhi lam y₁ = 0`
for `0 < |λ| < 1 / 20`. -/
theorem th_4_1_shooting_unique {lam : ℝ} (hlam : lam ≠ 0) (hlam_lt : |lam| < 1 / 20) :
    ∃! y₁ : ℝ, y₁ ∈ Ioo (-1 : ℝ) 1 ∧ orderOnePhi lam y₁ = 0 := by
  have hlam1 : |lam| < 1 := lt_trans hlam_lt (by norm_num)
  have hlam2 : lam ^ 2 < 1 / 400 := by
    have : |lam| ^ 2 < (1 / 20 : ℝ) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg lam]) hlam_lt
    rw [sq_abs] at this; linarith
  have hphi_deriv_pos : ∀ y₁ ∈ Ioo (-1 : ℝ) 1, 0 < deriv (orderOnePhi lam) y₁ := fun y₁ hy₁ ↦ by
    have h1 : |deriv (orderOnePhi lam) y₁ - 1| < 1 := by
      calc |deriv (orderOnePhi lam) y₁ - 1| ≤ 16 * lam ^ 2 :=
            deriv_orderOnePhi_sub_one_le hlam hlam1 (abs_lt.mpr hy₁)
        _ < 16 * (1 / 400) := by linarith
        _ < 1 := by norm_num
    linarith [(abs_lt.mp h1).1]
  have hphi_cont_Ioo : ContinuousOn (orderOnePhi lam) (Ioo (-1 : ℝ) 1) := fun y₁ hy₁ ↦ by
    have hnhds : orderOnePhi lam =ᶠ[𝓝 y₁]
        fun z ↦ 3 * (errorSolFlow 0 lam (-2) z (orderOneRadius (-2)) (2 * π / lam ^ 2) + 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy₁] with z hz
      exact orderOnePhi_eq hlam hlam1 (abs_lt.mpr hz)
    have hc : Continuous fun z ↦
        3 * (errorSolFlow 0 lam (-2) z (orderOneRadius (-2)) (2 * π / lam ^ 2) + 2) :=
      ((contDiff_errorSolFlow_param 0 lam (-2) (orderOneRadius (-2))
        (2 * π / lam ^ 2)).continuous.add continuous_const).const_mul 3
    exact (hc.continuousAt.congr hnhds.symm).continuousWithinAt
  have hmono : StrictMonoOn (orderOnePhi lam) (Ioo (-1 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 1) hphi_cont_Ioo fun y₁ hy₁ ↦
      hphi_deriv_pos y₁ (by rwa [interior_Ioo] at hy₁)
  have hneg : orderOnePhi lam (-1 / 2) < 0 := by
    linarith [(abs_le.mp (orderOnePhi_sub_id_le hlam hlam1 (by norm_num : |(-1 / 2 : ℝ)| < 1))).2]
  have hpos : 0 < orderOnePhi lam (1 / 2) := by
    linarith [(abs_le.mp (orderOnePhi_sub_id_le hlam hlam1 (by norm_num : |(1 / 2 : ℝ)| < 1))).1]
  have hsub : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (-1 : ℝ) 1 := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := intermediate_value_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (hphi_cont_Ioo.mono hsub) (⟨hneg.le, hpos.le⟩ : (0 : ℝ) ∈ Icc _ _)
  refine ⟨y₁, ⟨hsub hy₁_mem, hy₁_eq⟩, fun y₂ ⟨hy₂_mem, hy₂_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y₂ y₁ with hlt | heq | hgt
  · exfalso; linarith [hmono hy₂_mem (hsub hy₁_mem) hlt]
  · exact heq
  · exfalso; linarith [hmono (hsub hy₁_mem) hy₂_mem hgt]

/-- Existence of a uniform-in-`λ` bounded `2π/λ²`-periodic `C²` solution to the first-order
error equation `\eqref{4.2}` for `0 < |λ| < λ₁` (`Theorem 4.1`). -/
theorem th_4_1 :
    ∃ lam₁ > 0, ∃ C > 0, ∀ {lam : ℝ}, lam ≠ 0 → |lam| < lam₁ →
      ∃ v₁ : ℝ → ℝ,
        ContDiff ℝ 2 v₁ ∧
        Function.Periodic v₁ (2 * π / lam ^ 2) ∧
        v₁ 0 = v₁ (2 * π / lam ^ 2) ∧
        (∀ y : ℝ,
          -deriv (deriv v₁) y + lam ^ 2 * v₁ y * deriv v₁ y -
            (2 + Real.cos (lam ^ 2 * y)) * deriv v₁ y +
            lam ^ 2 * Real.sin (lam ^ 2 * y) * v₁ y -
            lam ^ 2 * Real.cos (lam ^ 2 * y) = 0) ∧
        (∀ y : ℝ, |v₁ y| ≤ C) := by
  refine ⟨1 / 20, by norm_num, 12, by norm_num, fun {lam} hlam hlam_lt ↦ ?_⟩
  have hlam1 : |lam| < 1 := lt_trans hlam_lt (by norm_num)
  obtain ⟨y₁, ⟨hy₁_mem, hy₁_phi⟩, _⟩ := th_4_1_shooting_unique hlam hlam_lt
  have hy₁_abs : |y₁| < 1 := abs_lt.mpr hy₁_mem
  set R : ℝ := orderOneRadius (-2)
  set L : ℝ := 2 * π / lam ^ 2
  set v₁ : ℝ → ℝ := errorSolFlow 0 lam (-2) y₁ R
  have hL_pos : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam)
  have hR_eq : R = 13 := orderOneRadius_neg_two
  have h42 := lemma_4_2 hlam hlam1 (by norm_num : (-2 : ℝ) ≤ -1) hy₁_abs
  have hv_bd_Icc : ∀ y ∈ Icc 0 L, |v₁ y| ≤ 12 := fun y hy ↦ by
    have h := h42.2.2.2.2.1 y hy; rw [orderOneBound_neg_two] at h
    exact abs_le.mpr ⟨h.1, by linarith [h.2]⟩
  have hv_bd_R : ∀ y ∈ Icc 0 L, |v₁ y| ≤ R := fun y hy ↦ by
    rw [hR_eq]; exact (hv_bd_Icc y hy).trans (by norm_num)
  have hvL_eq : v₁ L = -2 := by
    have hphi := orderOnePhi_eq hlam hlam1 hy₁_abs; rw [hy₁_phi] at hphi; linarith
  obtain ⟨hper, hcd2, _, hode2⟩ :=
    errorSolFlow_periodic_of_eq (n := 0) hlam (by rw [hR_eq]; norm_num) hv_bd_R hvL_eq
  refine ⟨v₁, hcd2, hper, ?_, ?_, ?_⟩
  · dsimp only [v₁]; rw [errorSolFlow_zero_arg]; exact hvL_eq.symm
  · intro y; rw [← errorSecondOrderLHS_zero]; exact hode2 y
  · intro y; obtain ⟨y', hy', hyy'⟩ := hper.exists_mem_Ico₀ hL_pos y
    dsimp only [v₁]; rw [hyy']; exact hv_bd_Icc y' (Ico_subset_Icc_self hy')

end Theorem41Section

end Papers.arxiv_2608_05677

end
