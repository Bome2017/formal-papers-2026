module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, Jing-Feng Tian, "The second
   type of power mean bounds for the hypergeometric mean", arXiv:2610.13699,
   https://arxiv.org/abs/2610.13699. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13699.Defs

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parameter Sign Lemmas and Numerical Bounds for Section 2.2 Applications

This module establishes the closed-form endpoint orders, discriminant sign inequalities, and
parameter-region memberships used in the applications of Section 2.2 of *The second type of power
mean bounds for the hypergeometric mean* (`arXiv:2610.13699`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13699.hypergeomFirstOrder_two`,
  `Papers.arxiv_2610_13699.hypergeomSecondOrder_one_two`,
  `Papers.arxiv_2610_13699.lemma1_part1_gt`, `Papers.arxiv_2610_13699.lemma1_part1_lt`,
  `Papers.arxiv_2610_13699.lemma1_part2_gt`, `Papers.arxiv_2610_13699.lemma1_part2_lt`,
  `Papers.arxiv_2610_13699.lemma1_part3`, `Papers.arxiv_2610_13699.lemma1_part4`,
  `Papers.arxiv_2610_13699.mem_secondUpperRegion_one_two`,
  `Papers.arxiv_2610_13699.mem_secondLowerRegion_one_two`: endpoint orders and parameter signs
  for $(b, c) = (1, 2)$ and $a \in (-1, 1)$.
* `Papers.arxiv_2610_13699.hypergeomFirstOrder_one`,
  `Papers.arxiv_2610_13699.hypergeomSecondOrder_self_one`,
  `Papers.arxiv_2610_13699.lemma2_part2`,
  `Papers.arxiv_2610_13699.sin_div_lt_exp_neg_sq_div_six`,
  `Papers.arxiv_2610_13699.hypergeomSecondOrder_self_one_lt_upperRoot`,
  `Papers.arxiv_2610_13699.lowerRoot_lt_half`,
  `Papers.arxiv_2610_13699.lemma2_part3_of_gt`,
  `Papers.arxiv_2610_13699.mem_secondUpperRegion_self_one_of_gt`: endpoint orders, sine bound,
  root comparisons, and conditional parameter signs for $(b, c) = (a, 1)$ with $a \in (0, 1/2]$.
* `Papers.arxiv_2610_13699.hypergeomFirstOrder_cor3`,
  `Papers.arxiv_2610_13699.hypergeomSecondOrder_cor3`,
  `Papers.arxiv_2610_13699.hypergeomFirstOrder_lt_secondOrder_cor3`,
  `Papers.arxiv_2610_13699.deltaParam_pos_cor3`,
  `Papers.arxiv_2610_13699.deltaGammaOne_pos_cor3`,
  `Papers.arxiv_2610_13699.mem_secondUpperRegion_cor3`,
  `Papers.arxiv_2610_13699.hypergeomFirstOrder_cor4`,
  `Papers.arxiv_2610_13699.hypergeomSecondOrder_cor4`,
  `Papers.arxiv_2610_13699.hypergeomSecondOrder_lt_firstOrder_cor4`,
  `Papers.arxiv_2610_13699.deltaParam_neg_cor4`,
  `Papers.arxiv_2610_13699.gammaOne_pos_cor4`,
  `Papers.arxiv_2610_13699.mem_secondLowerRegion_cor4`,
  `Papers.arxiv_2610_13699.remark7_strict_between_cor3`,
  `Papers.arxiv_2610_13699.remark7_strict_between_cor4`: numerical parameter verifications for
  $(-3/2, 1/2, 3)$ and $(-1/2, 9/4, 3)$.

## Source correspondence

* Main source file `The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex`
  in `arXiv:2610.13699`:
  - `\label{L-b=1,c=2}` (lines 363–480).
  - `\label{L-b=a,c=1}` (lines 549–641).
  - Numerical parameter evaluations and `\label{R-C3,4}` (lines 701–747).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_13699

open Filter Real Set
open scoped Topology

/-! ### 1. Mean-Value Helpers for Functions with Monotone Derivative -/

private lemma pos_of_strictMonoOn_deriv_lt_left {s : Set ℝ} {f f' : ℝ → ℝ} {r₁ r₂ x : ℝ}
    (hs : Convex ℝ s) (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hmono : StrictMonoOn f' s)
    (hx : x ∈ s) (hr₁ : r₁ ∈ s) (hr₂ : r₂ ∈ s) (hxr₁ : x < r₁) (hr : r₁ < r₂)
    (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) : 0 < f x := by
  have hsub1 : Icc x r₁ ⊆ s := hs.ordConnected.out hx hr₁
  have hsub2 : Icc r₁ r₂ ⊆ s := hs.ordConnected.out hr₁ hr₂
  have hc1 : ContinuousOn f (Icc x r₁) := fun t ht ↦
    (hd t (hsub1 ht)).differentiableAt.continuousAt.continuousWithinAt
  have hc2 : ContinuousOn f (Icc r₁ r₂) := fun t ht ↦
    (hd t (hsub2 ht)).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope f f' hxr₁ hc1
    fun t ht ↦ hd t (hsub1 ⟨ht.1.le, ht.2.le⟩)
  obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope f f' hr hc2
    fun t ht ↦ hd t (hsub2 ⟨ht.1.le, ht.2.le⟩)
  rw [hz₁, zero_sub] at hsl₁
  rw [hz₁, hz₂, sub_zero, zero_div] at hsl₂
  have hlt : f' ξ₁ < f' ξ₂ := hmono (hsub1 ⟨hξ₁.1.le, hξ₁.2.le⟩)
    (hsub2 ⟨hξ₂.1.le, hξ₂.2.le⟩) (hξ₁.2.trans hξ₂.1)
  rw [hsl₁, hsl₂, neg_div, neg_lt_zero] at hlt
  by_contra hle
  have hnp : f x / (r₁ - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by linarith)
  linarith

private lemma neg_of_strictMonoOn_deriv_mem_Ioo {s : Set ℝ} {f f' : ℝ → ℝ} {r₁ r₂ x : ℝ}
    (hs : Convex ℝ s) (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hmono : StrictMonoOn f' s)
    (hr₁ : r₁ ∈ s) (hr₂ : r₂ ∈ s) (hx : x ∈ Ioo r₁ r₂)
    (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) : f x < 0 := by
  have hx_mem : x ∈ s := hs.ordConnected.out hr₁ hr₂ ⟨hx.1.le, hx.2.le⟩
  have hsub1 : Icc r₁ x ⊆ s := hs.ordConnected.out hr₁ hx_mem
  have hsub2 : Icc x r₂ ⊆ s := hs.ordConnected.out hx_mem hr₂
  have hc1 : ContinuousOn f (Icc r₁ x) := fun t ht ↦
    (hd t (hsub1 ht)).differentiableAt.continuousAt.continuousWithinAt
  have hc2 : ContinuousOn f (Icc x r₂) := fun t ht ↦
    (hd t (hsub2 ht)).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope f f' hx.1 hc1
    fun t ht ↦ hd t (hsub1 ⟨ht.1.le, ht.2.le⟩)
  obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope f f' hx.2 hc2
    fun t ht ↦ hd t (hsub2 ⟨ht.1.le, ht.2.le⟩)
  rw [hz₁, sub_zero] at hsl₁
  rw [hz₂, zero_sub] at hsl₂
  have hlt : f' ξ₁ < f' ξ₂ := hmono (hsub1 ⟨hξ₁.1.le, hξ₁.2.le⟩)
    (hsub2 ⟨hξ₂.1.le, hξ₂.2.le⟩) (hξ₁.2.trans hξ₂.1)
  rw [hsl₁, hsl₂] at hlt
  by_contra hge
  have h0 : 0 ≤ f x := not_lt.mp hge
  have h1 : 0 ≤ f x / (x - r₁) := div_nonneg h0 (by linarith [hx.1])
  have h2 : -f x / (r₂ - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hx.2])
  linarith

private lemma pos_of_strictMonoOn_deriv_gt_right {s : Set ℝ} {f f' : ℝ → ℝ} {r₁ r₂ x : ℝ}
    (hs : Convex ℝ s) (hd : ∀ t ∈ s, HasDerivAt f (f' t) t) (hmono : StrictMonoOn f' s)
    (hx : x ∈ s) (hr₁ : r₁ ∈ s) (hr₂ : r₂ ∈ s) (hr : r₁ < r₂) (hr₂x : r₂ < x)
    (hz₁ : f r₁ = 0) (hz₂ : f r₂ = 0) : 0 < f x := by
  have hsub1 : Icc r₁ r₂ ⊆ s := hs.ordConnected.out hr₁ hr₂
  have hsub2 : Icc r₂ x ⊆ s := hs.ordConnected.out hr₂ hx
  have hc1 : ContinuousOn f (Icc r₁ r₂) := fun t ht ↦
    (hd t (hsub1 ht)).differentiableAt.continuousAt.continuousWithinAt
  have hc2 : ContinuousOn f (Icc r₂ x) := fun t ht ↦
    (hd t (hsub2 ht)).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope f f' hr hc1
    fun t ht ↦ hd t (hsub1 ⟨ht.1.le, ht.2.le⟩)
  obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope f f' hr₂x hc2
    fun t ht ↦ hd t (hsub2 ⟨ht.1.le, ht.2.le⟩)
  rw [hz₁, hz₂, sub_zero, zero_div] at hsl₁
  rw [hz₂, sub_zero] at hsl₂
  have hlt : f' ξ₁ < f' ξ₂ := hmono (hsub1 ⟨hξ₁.1.le, hξ₁.2.le⟩)
    (hsub2 ⟨hξ₂.1.le, hξ₂.2.le⟩) (hξ₁.2.trans hξ₂.1)
  rw [hsl₁, hsl₂] at hlt
  by_contra hle
  have hnp : f x / (x - r₂) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by linarith)
  linarith

/-! ### 2. Parameter Signs for $(b, c) = (1, 2)$ -/

/-- Closed-form evaluation $p_1(a, 2) = (a + 2) / 3$ of the first hypergeometric endpoint order at
$c = 2$. -/
theorem hypergeomFirstOrder_two (a : ℝ) :
    Real.hypergeomFirstOrder a 2 = (a + 2) / 3 := by
  rw [Real.hypergeomFirstOrder_apply]
  ring

/-- Closed-form evaluation of `Real.hypergeomSecondOrder a 1 2` for $a > -1$: equal to $\log 2$ at
$a = 0$ and to $a \log 2 / \log(a + 1)$ for $a \ne 0$. -/
theorem hypergeomSecondOrder_one_two {a : ℝ} (ha : -1 < a) :
    Real.hypergeomSecondOrder a 1 2 =
      if a = 0 then Real.log 2 else a * Real.log 2 / Real.log (a + 1) := by
  have hlog_half : Real.log (1 - (1 : ℝ) / 2) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte]
    rw [Real.hypergeomSecondOrder_zero, hlog_half, show (2 : ℝ) - 1 = 1 by norm_num,
      show (2 : ℝ) = 1 + 1 by norm_num,
      Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
    ring
  · simp only [ha0, ↓reduceIte]
    rw [Real.hypergeomSecondOrder_of_ne_zero ha0, hlog_half]
    have ha1 : 0 < a + 1 := by linarith
    have hGa1 : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha1).ne'
    have hG2a : Real.Gamma (2 + a) = (a + 1) * Real.Gamma (a + 1) := by
      rw [show 2 + a = (a + 1) + 1 by ring, Real.Gamma_add_one ha1.ne']
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hratio : Real.Gamma 2 * Real.Gamma (2 + a - 1) /
        (Real.Gamma (2 + a) * Real.Gamma (2 - 1)) = (a + 1)⁻¹ := by
      rw [show 2 + a - 1 = a + 1 by ring, show (2 : ℝ) - 1 = 1 by norm_num,
        hG2, Real.Gamma_one, hG2a]
      field_simp [ha1.ne', hGa1]
    rw [hratio, Real.log_inv]
    ring

private def q1Aux (a : ℝ) : ℝ :=
  (a + 2) * Real.log (a + 1) - 3 * a * Real.log 2

private def q1AuxDeriv (a : ℝ) : ℝ :=
  Real.log (a + 1) + 1 + (a + 1)⁻¹ - 3 * Real.log 2

private lemma hasDerivAt_q1Aux {a : ℝ} (ha : -1 < a) :
    HasDerivAt q1Aux (q1AuxDeriv a) a := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd_log := ((hasDerivAt_id' a).add_const 1).log ha1
  have hd := (((hasDerivAt_id' a).add_const 2).mul hd_log).sub
    ((hasDerivAt_id' a).const_mul (3 * Real.log 2))
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      simp only [q1Aux, Pi.sub_apply, Pi.mul_apply]; ring)).congr_deriv ?_
  unfold q1AuxDeriv
  field_simp [ha1]
  ring

private lemma hasDerivAt_q1AuxDeriv {a : ℝ} (ha : -1 < a) :
    HasDerivAt q1AuxDeriv (a / (a + 1) ^ 2) a := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd_log := ((hasDerivAt_id' a).add_const 1).log ha1
  have hd_inv := ((hasDerivAt_id' a).add_const 1).inv ha1
  have hd := ((hd_log.add_const 1).add hd_inv).sub_const (3 * Real.log 2)
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [q1AuxDeriv])).congr_deriv ?_
  field_simp [ha1]
  ring

private lemma q1Aux_neg_half : q1Aux (-1 / 2) = 0 := by
  unfold q1Aux
  rw [show (-1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

private lemma q1Aux_zero : q1Aux 0 = 0 := by
  simp [q1Aux]

private lemma q1Aux_one : q1Aux 1 = 0 := by
  unfold q1Aux
  norm_num

private lemma strictAntiOn_q1AuxDeriv : StrictAntiOn q1AuxDeriv (Ioc (-1) 0) := by
  have hcont : ContinuousOn q1AuxDeriv (Ioc (-1) 0) := fun x hx ↦
    (hasDerivAt_q1AuxDeriv hx.1).differentiableAt.continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc (-1) 0) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_q1AuxDeriv hx.1).deriv]
  exact div_neg_of_neg_of_pos hx.2 (sq_pos_of_pos (by linarith [hx.1]))

private lemma strictMonoOn_q1AuxDeriv : StrictMonoOn q1AuxDeriv (Ici 0) := by
  have hcont : ContinuousOn q1AuxDeriv (Ici 0) := fun x hx ↦
    (hasDerivAt_q1AuxDeriv (by linarith [mem_Ici.mp hx])).differentiableAt.continuousAt
      |>.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [mem_Ioi] at hx
  rw [(hasDerivAt_q1AuxDeriv (by linarith)).deriv]
  exact div_pos hx (sq_pos_of_pos (by linarith))

/-- For $a \in (-1/2, 1)$, the first endpoint order $p_1(a, 2)$ is strictly less than the second
endpoint order $p_2(a, 1, 2)$. -/
theorem lemma1_part1_gt {a : ℝ} (ha : a ∈ Set.Ioo (-1 / 2) 1) :
    Real.hypergeomFirstOrder a 2 < Real.hypergeomSecondOrder a 1 2 := by
  rw [hypergeomFirstOrder_two, hypergeomSecondOrder_one_two (by linarith [ha.1])]
  rcases lt_trichotomy a 0 with ha0 | rfl | ha0
  · simp only [ha0.ne, ↓reduceIte]
    have hq_neg : -q1Aux a < 0 := by
      refine neg_of_strictMonoOn_deriv_mem_Ioo (f := fun t ↦ -q1Aux t)
        (f' := fun t ↦ -q1AuxDeriv t) (r₁ := -1 / 2) (r₂ := 0) (convex_Ioc (-1) 0)
        (fun t ht ↦ (hasDerivAt_q1Aux ht.1).neg.congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp))
        (fun u hu v hv huv ↦ neg_lt_neg (strictAntiOn_q1AuxDeriv hu hv huv))
        (by norm_num) (by norm_num) ⟨ha.1, ha0⟩ ?_ ?_
      · simp [q1Aux_neg_half]
      · simp [q1Aux_zero]
    have hlog_neg : Real.log (a + 1) < 0 := Real.log_neg (by linarith [ha.1]) (by linarith)
    rw [← neg_div_neg_eq (a * Real.log 2) (Real.log (a + 1)),
      div_lt_div_iff₀ (by norm_num) (neg_pos.mpr hlog_neg)]
    unfold q1Aux at hq_neg
    linarith
  · simp only [↓reduceIte]
    linarith [Real.log_two_gt_d9]
  · simp only [ha0.ne', ↓reduceIte]
    have hq_neg : q1Aux a < 0 :=
      neg_of_strictMonoOn_deriv_mem_Ioo (convex_Ici 0)
        (fun t ht ↦ hasDerivAt_q1Aux (by linarith [mem_Ici.mp ht])) strictMonoOn_q1AuxDeriv
        (by norm_num) (by norm_num) ⟨ha0, ha.2⟩ q1Aux_zero q1Aux_one
    have hlog_pos : 0 < Real.log (a + 1) := Real.log_pos (by linarith)
    rw [div_lt_div_iff₀ (by norm_num) hlog_pos]
    unfold q1Aux at hq_neg
    linarith

/-- For $a \in (-1, -1/2)$, the second endpoint order $p_2(a, 1, 2)$ is strictly less than the
first endpoint order $p_1(a, 2)$. -/
theorem lemma1_part1_lt {a : ℝ} (ha : a ∈ Set.Ioo (-1) (-1 / 2)) :
    Real.hypergeomSecondOrder a 1 2 < Real.hypergeomFirstOrder a 2 := by
  have ha0 : a ≠ 0 := by linarith [ha.2]
  rw [hypergeomFirstOrder_two, hypergeomSecondOrder_one_two ha.1]
  simp only [ha0, ↓reduceIte]
  have hq_pos : 0 < -q1Aux a := by
    refine pos_of_strictMonoOn_deriv_lt_left (f := fun t ↦ -q1Aux t)
      (f' := fun t ↦ -q1AuxDeriv t) (r₁ := -1 / 2) (r₂ := 0) (convex_Ioc (-1) 0)
      (fun t ht ↦ (hasDerivAt_q1Aux ht.1).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp))
      (fun u hu v hv huv ↦ neg_lt_neg (strictAntiOn_q1AuxDeriv hu hv huv))
      ⟨ha.1, by linarith [ha.2]⟩ (by norm_num) (by norm_num) ha.2 (by norm_num) ?_ ?_
    · simp [q1Aux_neg_half]
    · simp [q1Aux_zero]
  have hlog_neg : Real.log (a + 1) < 0 := Real.log_neg (by linarith [ha.1]) (by linarith [ha.2])
  rw [← neg_div_neg_eq (a * Real.log 2) (Real.log (a + 1)),
    div_lt_div_iff₀ (neg_pos.mpr hlog_neg) (by norm_num)]
  unfold q1Aux at hq_pos
  linarith

private def h1Aux (a : ℝ) : ℝ :=
  (a + 1) * Real.log (a + 1) - a * Real.log 2

private def h1AuxDeriv (a : ℝ) : ℝ :=
  Real.log (a + 1) + 1 - Real.log 2

private lemma hasDerivAt_h1Aux {a : ℝ} (ha : -1 < a) :
    HasDerivAt h1Aux (h1AuxDeriv a) a := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd_log := ((hasDerivAt_id' a).add_const 1).log ha1
  have hd := (((hasDerivAt_id' a).add_const 1).mul hd_log).sub
    ((hasDerivAt_id' a).mul_const (Real.log 2))
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [h1Aux])).congr_deriv ?_
  unfold h1AuxDeriv
  field_simp [ha1]

private lemma strictMonoOn_h1AuxDeriv : StrictMonoOn h1AuxDeriv (Ioi (-1)) := by
  intro u hu v hv huv
  unfold h1AuxDeriv
  have hlog := Real.log_lt_log (by linarith [mem_Ioi.mp hu]) (by linarith : u + 1 < v + 1)
  linarith

private lemma h1Aux_neg_half : h1Aux (-1 / 2) = 0 := by
  unfold h1Aux
  rw [show (-1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

private lemma h1Aux_zero : h1Aux 0 = 0 := by
  simp [h1Aux]

/-- For $a \in (-1/2, 1)$, the linear excess $\delta(p_2(a, 1, 2))$ is strictly positive. -/
theorem lemma1_part2_gt {a : ℝ} (ha : a ∈ Set.Ioo (-1 / 2) 1) :
    0 < deltaParam a 1 2 (Real.hypergeomSecondOrder a 1 2) := by
  rw [deltaParam_apply, hypergeomSecondOrder_one_two (by linarith [ha.1])]
  rcases lt_trichotomy a 0 with ha0 | rfl | ha0
  · simp only [ha0.ne, ↓reduceIte]
    have hh1 : h1Aux a < 0 :=
      neg_of_strictMonoOn_deriv_mem_Ioo (convex_Ioi (-1))
        (fun t ht ↦ hasDerivAt_h1Aux ht) strictMonoOn_h1AuxDeriv
        (by rw [mem_Ioi]; norm_num) (by rw [mem_Ioi]; norm_num) ⟨ha.1, ha0⟩
        h1Aux_neg_half h1Aux_zero
    have hlog_neg : Real.log (a + 1) < 0 := Real.log_neg (by linarith [ha.1]) (by linarith)
    have hdiv : 0 < h1Aux a / Real.log (a + 1) := div_pos_of_neg_of_neg hh1 hlog_neg
    have heq : a - 1 + 2 - a * Real.log 2 / Real.log (a + 1) = h1Aux a / Real.log (a + 1) := by
      unfold h1Aux
      field_simp [hlog_neg.ne]
      ring
    rwa [heq]
  · simp only [↓reduceIte]
    linarith [Real.log_two_lt_d9]
  · simp only [ha0.ne', ↓reduceIte]
    have hh1 : 0 < h1Aux a :=
      pos_of_strictMonoOn_deriv_gt_right (convex_Ioi (-1))
        (fun t ht ↦ hasDerivAt_h1Aux ht) strictMonoOn_h1AuxDeriv
        (by rw [mem_Ioi]; linarith) (by rw [mem_Ioi]; norm_num) (by rw [mem_Ioi]; norm_num)
        (by norm_num) ha0 h1Aux_neg_half h1Aux_zero
    have hlog_pos : 0 < Real.log (a + 1) := Real.log_pos (by linarith)
    have hdiv : 0 < h1Aux a / Real.log (a + 1) := div_pos hh1 hlog_pos
    have heq : a - 1 + 2 - a * Real.log 2 / Real.log (a + 1) = h1Aux a / Real.log (a + 1) := by
      unfold h1Aux
      field_simp [hlog_pos.ne']
      ring
    rwa [heq]

/-- For $a \in (-1, -1/2)$, the linear excess $\delta(p_2(a, 1, 2))$ is strictly negative. -/
theorem lemma1_part2_lt {a : ℝ} (ha : a ∈ Set.Ioo (-1) (-1 / 2)) :
    deltaParam a 1 2 (Real.hypergeomSecondOrder a 1 2) < 0 := by
  have ha0 : a ≠ 0 := by linarith [ha.2]
  rw [deltaParam_apply, hypergeomSecondOrder_one_two ha.1]
  simp only [ha0, ↓reduceIte]
  have hh1 : 0 < h1Aux a :=
    pos_of_strictMonoOn_deriv_lt_left (convex_Ioi (-1))
      (fun t ht ↦ hasDerivAt_h1Aux ht) strictMonoOn_h1AuxDeriv
      ha.1 (by rw [mem_Ioi]; norm_num) (by rw [mem_Ioi]; norm_num)
      ha.2 (by norm_num) h1Aux_neg_half h1Aux_zero
  have hlog_neg : Real.log (a + 1) < 0 := Real.log_neg (by linarith [ha.1]) (by linarith [ha.2])
  have hdiv : h1Aux a / Real.log (a + 1) < 0 := div_neg_of_pos_of_neg hh1 hlog_neg
  have heq : a - 1 + 2 - a * Real.log 2 / Real.log (a + 1) = h1Aux a / Real.log (a + 1) := by
    unfold h1Aux
    field_simp [hlog_neg.ne]
    ring
  rwa [heq]

private def h2Aux (a : ℝ) : ℝ :=
  (a + 2) * Real.log (a + 1) ^ 2 -
    2 * Real.log 2 * (3 * a + 2) * Real.log (a + 1) + 5 * a * Real.log 2 ^ 2

private def h2AuxDeriv (a : ℝ) : ℝ :=
  Real.log (a + 1) ^ 2 + 2 * Real.log (a + 1) + 2 * Real.log (a + 1) * (a + 1)⁻¹ -
    6 * Real.log 2 * Real.log (a + 1) - 6 * Real.log 2 +
    2 * Real.log 2 * (a + 1)⁻¹ + 5 * Real.log 2 ^ 2

private def k2Aux (a : ℝ) : ℝ :=
  a * Real.log (a + 1) + a + 2 - (3 * a + 4) * Real.log 2

private def k2AuxDeriv (a : ℝ) : ℝ :=
  Real.log (a + 1) + 2 - (a + 1)⁻¹ - 3 * Real.log 2

private lemma hasDerivAt_h2Aux {a : ℝ} (ha : -1 < a) :
    HasDerivAt h2Aux (h2AuxDeriv a) a := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd_log := ((hasDerivAt_id' a).add_const 1).log ha1
  have hd1 := ((hasDerivAt_id' a).add_const 2).mul (hd_log.pow 2)
  have hd2 :=
    ((((hasDerivAt_id' a).const_mul 3).add_const 2).const_mul (2 * Real.log 2)).mul hd_log
  have hd3 := (hasDerivAt_id' a).mul_const (5 * Real.log 2 ^ 2)
  refine (((hd1.sub hd2).add hd3).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      simp only [h2Aux, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_deriv
    ?_
  unfold h2AuxDeriv
  simp only [Pi.pow_apply]
  field_simp [ha1]
  ring

private lemma hasDerivAt_h2AuxDeriv {a : ℝ} (ha : -1 < a) :
    HasDerivAt h2AuxDeriv (2 * k2Aux a / (a + 1) ^ 2) a := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd_log := ((hasDerivAt_id' a).add_const 1).log ha1
  have hd_inv := ((hasDerivAt_id' a).add_const 1).inv ha1
  have hd := ((((((hd_log.pow 2).add (hd_log.const_mul 2)).add
    ((hd_log.const_mul 2).mul hd_inv)).sub (hd_log.const_mul (6 * Real.log 2))).sub_const
    (6 * Real.log 2)).add (hd_inv.const_mul (2 * Real.log 2))).add_const (5 * Real.log 2 ^ 2)
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [h2AuxDeriv])).congr_deriv ?_
  unfold k2Aux
  simp only [Pi.inv_apply]
  field_simp [ha1]
  ring

private lemma hasDerivAt_k2Aux {a : ℝ} (ha : -1 < a) :
    HasDerivAt k2Aux (k2AuxDeriv a) a := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd_log := ((hasDerivAt_id' a).add_const 1).log ha1
  have hd := ((((hasDerivAt_id' a).mul hd_log).add (hasDerivAt_id' a)).add_const 2).sub
    ((((hasDerivAt_id' a).const_mul 3).add_const 4).mul_const (Real.log 2))
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [k2Aux])).congr_deriv ?_
  unfold k2AuxDeriv
  field_simp [ha1]
  ring

private lemma strictMonoOn_k2AuxDeriv : StrictMonoOn k2AuxDeriv (Ioi (-1)) := by
  intro u hu v hv huv
  unfold k2AuxDeriv
  have hu1 : 0 < u + 1 := by linarith [mem_Ioi.mp hu]
  have hlog := Real.log_lt_log hu1 (by linarith : u + 1 < v + 1)
  have hinv := inv_strictAnti₀ hu1 (by linarith : u + 1 < v + 1)
  linarith

private lemma h2Aux_neg_half : h2Aux (-1 / 2) = 0 := by
  unfold h2Aux
  rw [show (-1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

private lemma h2Aux_zero : h2Aux 0 = 0 := by
  simp [h2Aux]

private lemma h2AuxDeriv_neg_half_pos : 0 < h2AuxDeriv (-1 / 2) := by
  unfold h2AuxDeriv
  rw [show (-1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, inv_inv]
  have hL := Real.log_two_gt_d9
  nlinarith

private lemma k2Aux_one_neg : k2Aux 1 < 0 := by
  unfold k2Aux
  have hL := Real.log_two_gt_d9
  norm_num
  linarith

private lemma not_h2AuxDeriv_nonpos_nonneg {ξ₁ ξ₂ : ℝ} (h1 : -1 / 2 < ξ₁) (h12 : ξ₁ < ξ₂)
    (h2 : ξ₂ < 1) (hle : h2AuxDeriv ξ₁ ≤ 0) (hge : 0 ≤ h2AuxDeriv ξ₂) : False := by
  have hc1 : ContinuousOn h2AuxDeriv (Icc (-1 / 2) ξ₁) := fun t ht ↦
    (hasDerivAt_h2AuxDeriv (by linarith [ht.1])).differentiableAt.continuousAt.continuousWithinAt
  have hc2 : ContinuousOn h2AuxDeriv (Icc ξ₁ ξ₂) := fun t ht ↦
    (hasDerivAt_h2AuxDeriv (by linarith [ht.1])).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨η₁, hη₁, hsl₁⟩ := exists_hasDerivAt_eq_slope h2AuxDeriv
    (fun t ↦ 2 * k2Aux t / (t + 1) ^ 2) h1 hc1 fun t ht ↦
      hasDerivAt_h2AuxDeriv (by linarith [ht.1])
  obtain ⟨η₂, hη₂, hsl₂⟩ := exists_hasDerivAt_eq_slope h2AuxDeriv
    (fun t ↦ 2 * k2Aux t / (t + 1) ^ 2) h12 hc2 fun t ht ↦
      hasDerivAt_h2AuxDeriv (by linarith [ht.1])
  have hd_neg := h2AuxDeriv_neg_half_pos
  have hk₁_neg : k2Aux η₁ < 0 := by
    have hq : 2 * k2Aux η₁ / (η₁ + 1) ^ 2 < 0 := by
      rw [hsl₁]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith [hη₁.1])
    have hsq : 0 < (η₁ + 1) ^ 2 := sq_pos_of_pos (by linarith [hη₁.1])
    by_contra hk
    have : 0 ≤ 2 * k2Aux η₁ / (η₁ + 1) ^ 2 := div_nonneg (by linarith) hsq.le
    linarith
  have hk₂_nonneg : 0 ≤ k2Aux η₂ := by
    have hq : 0 ≤ 2 * k2Aux η₂ / (η₂ + 1) ^ 2 := by
      rw [hsl₂]
      exact div_nonneg (by linarith) (by linarith [hη₂.1])
    have hsq : 0 < (η₂ + 1) ^ 2 := sq_pos_of_pos (by linarith [hη₂.1])
    by_contra hk
    have : 2 * k2Aux η₂ / (η₂ + 1) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) hsq
    linarith
  have hη12 : η₁ < η₂ := hη₁.2.trans hη₂.1
  have hη21 : η₂ < 1 := hη₂.2.trans h2
  have hck1 : ContinuousOn k2Aux (Icc η₁ η₂) := fun t ht ↦
    (hasDerivAt_k2Aux (by linarith [hη₁.1, ht.1])).differentiableAt.continuousAt.continuousWithinAt
  have hck2 : ContinuousOn k2Aux (Icc η₂ 1) := fun t ht ↦
    (hasDerivAt_k2Aux (by linarith [hη₂.1, ht.1])).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨ζ₁, hζ₁, hksl₁⟩ := exists_hasDerivAt_eq_slope k2Aux k2AuxDeriv hη12 hck1
    fun t ht ↦ hasDerivAt_k2Aux (by linarith [hη₁.1, ht.1])
  obtain ⟨ζ₂, hζ₂, hksl₂⟩ := exists_hasDerivAt_eq_slope k2Aux k2AuxDeriv hη21 hck2
    fun t ht ↦ hasDerivAt_k2Aux (by linarith [hη₂.1, ht.1])
  have hζ_pos : 0 < k2AuxDeriv ζ₁ := by
    rw [hksl₁]
    exact div_pos (by linarith) (by linarith [hζ₁.1])
  have hζ_neg : k2AuxDeriv ζ₂ < 0 := by
    rw [hksl₂]
    exact div_neg_of_neg_of_pos (by linarith [k2Aux_one_neg]) (by linarith [hζ₂.1])
  have hmono := strictMonoOn_k2AuxDeriv (by rw [mem_Ioi]; linarith [hη₁.1, hζ₁.1])
    (by rw [mem_Ioi]; linarith [hη₂.1, hζ₂.1]) (hζ₁.2.trans hζ₂.1)
  linarith

/-- For $a \in (-1/2, 1)$, the quadratic forward difference $\Delta\gamma_1(p_2(a, 1, 2))$ is
strictly positive. -/
theorem lemma1_part3 {a : ℝ} (ha : a ∈ Set.Ioo (-1 / 2) 1) :
    0 < deltaGammaOne a 1 2 (Real.hypergeomSecondOrder a 1 2) := by
  rw [deltaGammaOne_apply, hypergeomSecondOrder_one_two (by linarith [ha.1])]
  rcases lt_trichotomy a 0 with ha0 | rfl | ha0
  · simp only [ha0.ne, ↓reduceIte]
    have hlog_ne : Real.log (a + 1) ≠ 0 :=
      (Real.log_neg (by linarith [ha.1]) (by linarith)).ne
    have hident : -(2 + 3) * (a * Real.log 2 / Real.log (a + 1)) ^ 2 +
        2 * (2 * a - 2 * 1 + 2 * 2 + a * 1) * (a * Real.log 2 / Real.log (a + 1)) -
        a * (a + 2) = -a * h2Aux a / Real.log (a + 1) ^ 2 := by
      unfold h2Aux
      field_simp [hlog_ne]
      ring
    rw [hident]
    have hh2_pos : 0 < h2Aux a := by
      by_contra hle
      have hh2_le : h2Aux a ≤ 0 := not_lt.mp hle
      have hc1 : ContinuousOn h2Aux (Icc (-1 / 2) a) := fun t ht ↦
        (hasDerivAt_h2Aux (by linarith [ht.1])).differentiableAt.continuousAt.continuousWithinAt
      have hc2 : ContinuousOn h2Aux (Icc a 0) := fun t ht ↦
        (hasDerivAt_h2Aux (by linarith [ha.1, ht.1])).differentiableAt.continuousAt
          |>.continuousWithinAt
      obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope h2Aux h2AuxDeriv ha.1 hc1
        fun t ht ↦ hasDerivAt_h2Aux (by linarith [ht.1])
      obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope h2Aux h2AuxDeriv ha0 hc2
        fun t ht ↦ hasDerivAt_h2Aux (by linarith [ha.1, ht.1])
      rw [h2Aux_neg_half, sub_zero] at hsl₁
      rw [h2Aux_zero, zero_sub] at hsl₂
      exact not_h2AuxDeriv_nonpos_nonneg hξ₁.1 (hξ₁.2.trans hξ₂.1) (by linarith [hξ₂.2])
        (by rw [hsl₁]; exact div_nonpos_of_nonpos_of_nonneg hh2_le (by linarith [ha.1]))
        (by rw [hsl₂]; exact div_nonneg (by linarith) (by linarith))
    exact div_pos (by nlinarith) (sq_pos_of_ne_zero hlog_ne)
  · simp only [↓reduceIte]
    have hgt := Real.log_two_gt_d9
    have hlt := Real.log_two_lt_d9
    nlinarith
  · simp only [ha0.ne', ↓reduceIte]
    have hlog_ne : Real.log (a + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hident : -(2 + 3) * (a * Real.log 2 / Real.log (a + 1)) ^ 2 +
        2 * (2 * a - 2 * 1 + 2 * 2 + a * 1) * (a * Real.log 2 / Real.log (a + 1)) -
        a * (a + 2) = -a * h2Aux a / Real.log (a + 1) ^ 2 := by
      unfold h2Aux
      field_simp [hlog_ne]
      ring
    rw [hident]
    have hh2_neg : h2Aux a < 0 := by
      by_contra hge
      have hh2_ge : 0 ≤ h2Aux a := not_lt.mp hge
      have hc1 : ContinuousOn h2Aux (Icc (-1 / 2) 0) := fun t ht ↦
        (hasDerivAt_h2Aux (by linarith [ht.1])).differentiableAt.continuousAt.continuousWithinAt
      have hc2 : ContinuousOn h2Aux (Icc 0 a) := fun t ht ↦
        (hasDerivAt_h2Aux (by linarith [ht.1])).differentiableAt.continuousAt.continuousWithinAt
      obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_hasDerivAt_eq_slope h2Aux h2AuxDeriv
        (by norm_num : (-1 / 2 : ℝ) < 0) hc1 fun t ht ↦ hasDerivAt_h2Aux (by linarith [ht.1])
      obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_hasDerivAt_eq_slope h2Aux h2AuxDeriv ha0 hc2
        fun t ht ↦ hasDerivAt_h2Aux (by linarith [ht.1])
      rw [h2Aux_neg_half, h2Aux_zero, sub_zero, zero_div] at hsl₁
      rw [h2Aux_zero, sub_zero] at hsl₂
      exact not_h2AuxDeriv_nonpos_nonneg hξ₁.1 (hξ₁.2.trans hξ₂.1) (hξ₂.2.trans ha.2)
        (by linarith) (by rw [hsl₂]; exact div_nonneg hh2_ge (by linarith))
    exact div_pos (by nlinarith) (sq_pos_of_ne_zero hlog_ne)

/-- For $a \in (-1, -1/2)$, the initial quadratic term $\gamma_1(p_2(a, 1, 2))$ is strictly
positive. -/
theorem lemma1_part4 {a : ℝ} (ha : a ∈ Set.Ioo (-1) (-1 / 2)) :
    0 < gammaOne a 1 2 (Real.hypergeomSecondOrder a 1 2) := by
  set p := Real.hypergeomSecondOrder a 1 2
  have hfac : gammaOne a 1 2 p = 3 * (Real.hypergeomFirstOrder a 2 - p) * (p - 2 * a) := by
    rw [gammaOne_apply, hypergeomFirstOrder_two]
    ring
  have hp_pos : 0 < p :=
    Real.hypergeomSecondOrder_pos zero_lt_one (max_lt (by norm_num) (by linarith [ha.1]))
  have hlt := lemma1_part1_lt ha
  rw [hfac]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlt)) (by linarith [ha.2])

/-- For $a \in (-1/2, 1)$, the parameter triple $(a, 1, 2)$ belongs to `secondUpperRegion`. -/
theorem mem_secondUpperRegion_one_two {a : ℝ} (ha : a ∈ Set.Ioo (-1 / 2) 1) :
    (a, (1 : ℝ), (2 : ℝ)) ∈ secondUpperRegion := by
  rw [mem_secondUpperRegion_iff, mem_regionE11pm1_iff, mem_regionE00neg1_iff]
  have hd := lemma1_part2_gt ha
  have hdg := lemma1_part3 ha
  exact ⟨Or.inl ⟨hd.le, hdg.le⟩, fun ⟨hd0, _, _⟩ ↦ hd.ne' hd0⟩

/-- For $a \in (-1, -1/2)$, the parameter triple $(a, 1, 2)$ belongs to `secondLowerRegion`. -/
theorem mem_secondLowerRegion_one_two {a : ℝ} (ha : a ∈ Set.Ioo (-1) (-1 / 2)) :
    (a, (1 : ℝ), (2 : ℝ)) ∈ secondLowerRegion := by
  rw [mem_secondLowerRegion_iff, mem_regionEneg1pm11_iff, mem_regionE001_iff]
  have hd := lemma1_part2_lt ha
  have hg1 := lemma1_part4 ha
  exact ⟨Or.inr ⟨hd, hg1.le⟩, fun ⟨hd0, _, _⟩ ↦ hd.ne hd0⟩

/-! ### 3. Parameter Signs and Root Bounds for $(b, c) = (a, 1)$ -/

/-- Closed-form evaluation $p_1(a, 1) = (a + 1) / 2$ of the first hypergeometric endpoint order at
$c = 1$. -/
theorem hypergeomFirstOrder_one (a : ℝ) :
    Real.hypergeomFirstOrder a 1 = (a + 1) / 2 := by
  rw [Real.hypergeomFirstOrder_apply]
  ring

/-- Closed-form evaluation of `Real.hypergeomSecondOrder a a 1` for $a \in (0, 1/2]$ via Euler's
reflection formula. -/
theorem hypergeomSecondOrder_self_one {a : ℝ} (ha : a ∈ Set.Ioc 0 (1 / 2)) :
    Real.hypergeomSecondOrder a a 1 =
      -(a * Real.log (1 - a)) / Real.log (Real.pi * a / Real.sin (Real.pi * a)) := by
  rw [Real.hypergeomSecondOrder_of_ne_zero ha.1.ne', div_one]
  have hpi_a_pos : 0 < Real.pi * a := mul_pos Real.pi_pos ha.1
  have hpi_a_lt : Real.pi * a < Real.pi := by nlinarith [Real.pi_pos, ha.2]
  have hsin_pos : 0 < Real.sin (Real.pi * a) := Real.sin_pos_of_pos_of_lt_pi hpi_a_pos hpi_a_lt
  have hG1a : Real.Gamma (1 + a) = a * Real.Gamma a := by
    rw [add_comm, Real.Gamma_add_one ha.1.ne']
  have hrefl := Real.Gamma_mul_Gamma_one_sub a
  have hratio : Real.Gamma 1 * Real.Gamma (1 + a - a) /
      (Real.Gamma (1 + a) * Real.Gamma (1 - a)) =
      (Real.pi * a / Real.sin (Real.pi * a))⁻¹ := by
    rw [add_sub_cancel_right, Real.Gamma_one, mul_one, hG1a, mul_assoc, hrefl]
    field_simp [ha.1.ne', Real.pi_ne_zero, hsin_pos.ne']
  rw [hratio, Real.log_inv]
  ring

/-- For $a \in (0, 1/2]$, the linear excess $\delta(p_2(a, a, 1)) = 1 - p_2(a, a, 1)$ is strictly
positive. -/
theorem lemma2_part2 {a : ℝ} (ha : a ∈ Set.Ioc 0 (1 / 2)) :
    0 < deltaParam a a 1 (Real.hypergeomSecondOrder a a 1) := by
  rw [deltaParam_apply, sub_self, zero_add, sub_pos]
  exact Real.hypergeomSecondOrder_lt_one (by linarith [ha.2]) ha.1
    (max_lt (by linarith [ha.2]) (by linarith))

/-- Sharp exponential upper bound $\sin x / x < \exp(-x^2 / 6)$ for $x \in (0, \pi)$. -/
theorem sin_div_lt_exp_neg_sq_div_six {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    Real.sin x / x < Real.exp (-x ^ 2 / 6) := by
  have hM_neg : ∀ t ∈ Ioo 0 Real.pi, t * Real.cos t - Real.sin t < 0 := fun t ht ↦ by
    let M : ℝ → ℝ := fun s ↦ s * Real.cos s - Real.sin s
    have hdM : ∀ s, HasDerivAt M (-s * Real.sin s) s := fun s ↦ by
      have h := ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s)).sub (Real.hasDerivAt_sin s)
      exact h.congr_deriv (by ring)
    have hcM : ContinuousOn M (Icc 0 t) := fun s _ ↦
      (hdM s).differentiableAt.continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope M (fun s ↦ -s * Real.sin s) ht.1 hcM
      fun s _ ↦ hdM s
    have hM0 : M 0 = 0 := by simp [M]
    rw [hM0, sub_zero, sub_zero] at hsl
    have hsin_ξ : 0 < Real.sin ξ := Real.sin_pos_of_pos_of_lt_pi hξ.1 (hξ.2.trans ht.2)
    have hneg : M t / t < 0 := by rw [← hsl]; nlinarith [hξ.1]
    by_contra hge
    have : 0 ≤ M t / t := div_nonneg (not_lt.mp hge) ht.1.le
    linarith
  have hN_neg : ∀ t ∈ Ioo 0 Real.pi,
      3 * t * Real.cos t - 3 * Real.sin t + t ^ 2 * Real.sin t < 0 := fun t ht ↦ by
    let N : ℝ → ℝ := fun s ↦ 3 * s * Real.cos s - 3 * Real.sin s + s ^ 2 * Real.sin s
    have hdN : ∀ s, HasDerivAt N (s * (s * Real.cos s - Real.sin s)) s := fun s ↦ by
      have h1 := ((hasDerivAt_id' s).const_mul 3).mul (Real.hasDerivAt_cos s)
      have h2 := (Real.hasDerivAt_sin s).const_mul 3
      have h3 := (hasDerivAt_pow 2 s).mul (Real.hasDerivAt_sin s)
      exact ((h1.sub h2).add h3).congr_deriv (by ring)
    have hcN : ContinuousOn N (Icc 0 t) := fun s _ ↦
      (hdN s).differentiableAt.continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope N (fun s ↦ s * (s * Real.cos s - Real.sin s))
      ht.1 hcN fun s _ ↦ hdN s
    have hN0 : N 0 = 0 := by simp [N]
    rw [hN0, sub_zero, sub_zero] at hsl
    have hMξ := hM_neg ξ ⟨hξ.1, hξ.2.trans ht.2⟩
    have hneg : N t / t < 0 := by rw [← hsl]; nlinarith [hξ.1]
    by_contra hge
    have : 0 ≤ N t / t := div_nonneg (not_lt.mp hge) ht.1.le
    linarith
  let F : ℝ → ℝ := fun t ↦ if t = 0 then 0 else Real.log (Real.sin t / t) + t ^ 2 / 6
  have hdF : ∀ t ∈ Ioo 0 Real.pi, HasDerivAt F
      ((3 * t * Real.cos t - 3 * Real.sin t + t ^ 2 * Real.sin t) / (3 * t * Real.sin t)) t :=
    fun t ht ↦ by
      have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      have hq_pos : 0 < Real.sin t / t := div_pos hsin_t ht.1
      have hd_q : HasDerivAt (fun s ↦ Real.sin s / s)
          ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        ((Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht.1.ne').congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by simp)
      have hd_log := hd_q.log hq_pos.ne'
      have hd_sq := (hasDerivAt_pow 2 t).div_const 6
      refine ((hd_log.add hd_sq).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [isOpen_ne.mem_nhds ht.1.ne'] with s hs
        simp [F, hs]
      · field_simp [ht.1.ne', hsin_t.ne']
        ring
  have hcF0 : ContinuousAt F 0 := by
    rw [continuousAt_iff_punctured_nhds]
    have hsl := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [Real.cos_zero, zero_add, Real.sin_zero, sub_zero, smul_eq_mul] at hsl
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hsl
    rw [Real.log_one] at hlog
    have hsq : Tendsto (fun s : ℝ ↦ s ^ 2 / 6) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ s ^ 2 / 6) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsum := hlog.add hsq
    simp only [add_zero, Function.comp_def] at hsum
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0]
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [mem_compl_singleton_iff] at hs
    simp [F, hs, div_eq_inv_mul]
  have hcF : ContinuousOn F (Icc 0 x) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hcF0.continuousWithinAt
    · exact (hdF t ⟨ht_pos, ht.2.trans_lt hx.2⟩).differentiableAt.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope F
    (fun t ↦ (3 * t * Real.cos t - 3 * Real.sin t + t ^ 2 * Real.sin t) / (3 * t * Real.sin t))
    hx.1 hcF fun t ht ↦ hdF t ⟨ht.1, ht.2.trans hx.2⟩
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, sub_zero] at hsl
  have hsin_ξ : 0 < Real.sin ξ := Real.sin_pos_of_pos_of_lt_pi hξ.1 (hξ.2.trans hx.2)
  have hNξ := hN_neg ξ ⟨hξ.1, hξ.2.trans hx.2⟩
  have hFx_neg : F x < 0 := by
    have hdiv_neg : F x / x < 0 := by
      rw [← hsl]
      exact div_neg_of_neg_of_pos hNξ (by positivity [hξ.1, hsin_ξ])
    by_contra hge
    have : 0 ≤ F x / x := div_nonneg (not_lt.mp hge) hx.1.le
    linarith
  have hFx_eq : F x = Real.log (Real.sin x / x) + x ^ 2 / 6 := by simp [F, hx.1.ne']
  rw [hFx_eq] at hFx_neg
  have hsin_x : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hquot_pos : 0 < Real.sin x / x := div_pos hsin_x hx.1
  rw [← Real.exp_log hquot_pos]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- For $a \in (0, 1/2]$, the second endpoint order $p_2(a, a, 1)$ is strictly bounded above by the
upper root $(a^2 + 2 + \sqrt{a^4 - 4a + 4}) / 4$ of $\Delta\gamma_1(p) = 0$. -/
theorem hypergeomSecondOrder_self_one_lt_upperRoot {a : ℝ} (ha : a ∈ Set.Ioc 0 (1 / 2)) :
    Real.hypergeomSecondOrder a a 1 <
      (a ^ 2 + 2 + Real.sqrt (a ^ 4 - 4 * a + 4)) / 4 := by
  rw [hypergeomSecondOrder_self_one ha]
  have hx_mem : Real.pi * a ∈ Ioo 0 Real.pi :=
    ⟨mul_pos Real.pi_pos ha.1, by nlinarith [Real.pi_pos, ha.2]⟩
  have hsin_pos : 0 < Real.sin (Real.pi * a) := Real.sin_pos_of_pos_of_lt_pi hx_mem.1 hx_mem.2
  have hsin_bd := sin_div_lt_exp_neg_sq_div_six hx_mem
  have hexp_lt : Real.exp ((Real.pi * a) ^ 2 / 6) < Real.pi * a / Real.sin (Real.pi * a) := by
    have hinv := inv_strictAnti₀ (div_pos hsin_pos hx_mem.1) hsin_bd
    rwa [inv_div, ← Real.exp_neg, show -(-(Real.pi * a) ^ 2 / 6) = (Real.pi * a) ^ 2 / 6 by ring]
      at hinv
  have hlog_gt : (Real.pi * a) ^ 2 / 6 < Real.log (Real.pi * a / Real.sin (Real.pi * a)) := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at h
  have hlog1a_neg : Real.log (1 - a) < 0 :=
    Real.log_neg (by linarith [ha.2]) (by linarith [ha.1])
  have hnum_pos : 0 < -(a * Real.log (1 - a)) := by nlinarith [ha.1]
  have hden_pos : 0 < (Real.pi * a) ^ 2 / 6 := by positivity [hx_mem.1]
  have hp_lt_p3 : -(a * Real.log (1 - a)) / Real.log (Real.pi * a / Real.sin (Real.pi * a)) <
      -6 * Real.log (1 - a) / (Real.pi ^ 2 * a) := by
    have h1 : -(a * Real.log (1 - a)) / Real.log (Real.pi * a / Real.sin (Real.pi * a)) <
        -(a * Real.log (1 - a)) / ((Real.pi * a) ^ 2 / 6) :=
      div_lt_div_of_pos_left hnum_pos hden_pos hlog_gt
    refine h1.trans_eq ?_
    field_simp [ha.1.ne', Real.pi_ne_zero]
  have hchord : -Real.log (1 - a) ≤ 2 * Real.log 2 * a := by
    rcases eq_or_lt_of_le ha.2 with rfl | ha_lt
    · rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring_nf
      exact le_rfl
    · let φ : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - 2 * Real.log 2 * t
      let φ' : ℝ → ℝ := fun t ↦ (1 - t)⁻¹ - 2 * Real.log 2
      have hdφ : ∀ t ∈ Iio (1 : ℝ), HasDerivAt φ (φ' t) t := fun t ht ↦ by
        have h1t : 1 - t ≠ 0 := by linarith [mem_Iio.mp ht]
        have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ by simp)
        have hd := (hd_sub.log h1t).neg.sub ((hasDerivAt_id' t).const_mul (2 * Real.log 2))
        exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [φ])).congr_deriv
          (by unfold φ'; field_simp [h1t]; ring)
      have hmonoφ : StrictMonoOn φ' (Iio 1) := fun u hu v hv huv ↦ by
        unfold φ'
        have hinv := inv_strictAnti₀ (by linarith [mem_Iio.mp hv] : 0 < 1 - v)
          (by linarith : 1 - v < 1 - u)
        linarith
      have hφ_neg : φ a < 0 := by
        refine neg_of_strictMonoOn_deriv_mem_Ioo (convex_Iio 1) hdφ hmonoφ
          (by rw [mem_Iio]; norm_num) (by rw [mem_Iio]; norm_num) ⟨ha.1, ha_lt⟩ ?_ ?_
        · simp [φ]
        · simp only [φ, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
      dsimp only [φ] at hφ_neg
      linarith
  have hp3_le : -6 * Real.log (1 - a) / (Real.pi ^ 2 * a) ≤ 12 * Real.log 2 / Real.pi ^ 2 := by
    have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [div_le_div_iff₀ (mul_pos hpi2_pos ha.1) hpi2_pos]
    nlinarith [hpi2_pos, hchord]
  have hnum_sep : 12 * Real.log 2 / Real.pi ^ 2 < 9 / 10 := by
    have hpi := Real.pi_gt_d2
    have hpi_pos := Real.pi_pos
    have hL := Real.log_two_lt_d9
    rw [div_lt_iff₀ (sq_pos_of_pos hpi_pos)]
    nlinarith
  have hroot_gt : (9 : ℝ) / 10 < (a ^ 2 + 2 + Real.sqrt (a ^ 4 - 4 * a + 4)) / 4 := by
    have hrad_pos : 0 ≤ a ^ 4 - 4 * a + 4 := by nlinarith [sq_nonneg (a ^ 2), ha.2]
    have hsq := Real.sq_sqrt hrad_pos
    have hnn := Real.sqrt_nonneg (a ^ 4 - 4 * a + 4)
    have hdiff : (8 / 5 - a ^ 2) ^ 2 < (Real.sqrt (a ^ 4 - 4 * a + 4)) ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg (4 * a - 5 / 2)]
    have hlt_sqrt : 8 / 5 - a ^ 2 < Real.sqrt (a ^ 4 - 4 * a + 4) := by nlinarith
    linarith
  linarith

/-- For $a < 1$, the lower root $(a^2 + 2 - \sqrt{a^4 - 4a + 4}) / 4$ of $\Delta\gamma_1(p) = 0$
for $(b, c) = (a, 1)$ is strictly less than $1 / 2$. -/
theorem lowerRoot_lt_half {a : ℝ} (ha : a < 1) :
    (a ^ 2 + 2 - Real.sqrt (a ^ 4 - 4 * a + 4)) / 4 < 1 / 2 := by
  have hrad_pos : 0 ≤ a ^ 4 - 4 * a + 4 := by nlinarith [sq_nonneg (a ^ 2)]
  have hsq := Real.sq_sqrt hrad_pos
  have hnn := Real.sqrt_nonneg (a ^ 4 - 4 * a + 4)
  have hlt : a ^ 2 < Real.sqrt (a ^ 4 - 4 * a + 4) := by nlinarith [sq_nonneg a]
  linarith

/-- For $a \in (0, 1/2]$ satisfying $(a + 1) / 2 < p_2(a, a, 1)$, the quadratic forward difference
$\Delta\gamma_1(p_2(a, a, 1))$ is strictly positive. -/
theorem lemma2_part3_of_gt {a : ℝ} (ha : a ∈ Set.Ioc 0 (1 / 2))
    (hgt : (a + 1) / 2 < Real.hypergeomSecondOrder a a 1) :
    0 < deltaGammaOne a a 1 (Real.hypergeomSecondOrder a a 1) := by
  set p := Real.hypergeomSecondOrder a a 1
  set s := Real.sqrt (a ^ 4 - 4 * a + 4)
  have hs_sq : s ^ 2 = a ^ 4 - 4 * a + 4 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (a ^ 2), ha.2])
  let p₁ : ℝ := (a ^ 2 + 2 - s) / 4
  let p₂ : ℝ := (a ^ 2 + 2 + s) / 4
  have hfac : deltaGammaOne a a 1 p = 4 * (p - p₁) * (p₂ - p) := by
    rw [deltaGammaOne_apply]
    dsimp only [p₁, p₂]
    linear_combination -1 / 4 * hs_sq
  have hp₁ : p₁ < p := (lowerRoot_lt_half (by linarith [ha.2])).trans (by linarith [ha.1])
  have hp₂ : p < p₂ := hypergeomSecondOrder_self_one_lt_upperRoot ha
  rw [hfac]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp₁)) (sub_pos.mpr hp₂)

/-- For $a \in (0, 1/2]$ satisfying $(a + 1) / 2 < p_2(a, a, 1)$, the parameter triple $(a, a, 1)$
belongs to `secondUpperRegion`. -/
theorem mem_secondUpperRegion_self_one_of_gt {a : ℝ} (ha : a ∈ Set.Ioc 0 (1 / 2))
    (hgt : (a + 1) / 2 < Real.hypergeomSecondOrder a a 1) :
    (a, a, (1 : ℝ)) ∈ secondUpperRegion := by
  rw [mem_secondUpperRegion_iff, mem_regionE11pm1_iff, mem_regionE00neg1_iff]
  have hd := lemma2_part2 ha
  have hdg := lemma2_part3_of_gt ha hgt
  exact ⟨Or.inl ⟨hd.le, hdg.le⟩, fun ⟨hd0, _, _⟩ ↦ hd.ne' hd0⟩

/-! ### 4. Numerical Parameter Verifications for $(-3/2, 1/2, 3)$ and $(-1/2, 9/4, 3)$ -/

private lemma gamma_three_eq : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  norm_num

private lemma gamma_five_halves_eq : Real.Gamma (5 / 2) = 3 * Real.sqrt Real.pi / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- Evaluation $p_1(-3/2, 3) = 3 / 8$ of the first hypergeometric endpoint order at
$(a, c) = (-3/2, 3)$. -/
theorem hypergeomFirstOrder_cor3 :
    Real.hypergeomFirstOrder (-3 / 2) 3 = 3 / 8 := by
  rw [Real.hypergeomFirstOrder_apply]
  norm_num

/-- Closed-form evaluation
$p_2(-3/2, 1/2, 3) = \frac{3 \log(6 / 5)}{2 \log(16 / (3 \pi))}$. -/
theorem hypergeomSecondOrder_cor3 :
    Real.hypergeomSecondOrder (-3 / 2) (1 / 2) 3 =
      3 * Real.log (6 / 5) / (2 * Real.log (16 / (3 * Real.pi))) := by
  rw [Real.hypergeomSecondOrder_of_ne_zero (by norm_num)]
  have hlog_num : Real.log (1 - (1 / 2 : ℝ) / 3) = -Real.log (6 / 5) := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) / 3 = (6 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hG32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hratio : Real.Gamma 3 * Real.Gamma (3 + (-3 / 2) - 1 / 2) /
      (Real.Gamma (3 + (-3 / 2)) * Real.Gamma (3 - 1 / 2)) = 16 / (3 * Real.pi) := by
    rw [show (3 : ℝ) + (-3 / 2) - 1 / 2 = 1 by norm_num,
      show (3 : ℝ) + (-3 / 2) = 3 / 2 by norm_num,
      show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num,
      gamma_three_eq, Real.Gamma_one, hG32, gamma_five_halves_eq]
    have hprod : Real.sqrt Real.pi / 2 * (3 * Real.sqrt Real.pi / 4) = 3 * Real.pi / 8 := by
      calc Real.sqrt Real.pi / 2 * (3 * Real.sqrt Real.pi / 4)
          = 3 * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 8 := by ring
        _ = 3 * Real.pi / 8 := by rw [hsq]
    rw [hprod]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hlog_num, hratio]
  ring

private lemma hypergeomSecondOrder_cor3_bounds :
    3 / 8 < Real.hypergeomSecondOrder (-3 / 2) (1 / 2) 3 ∧
      Real.hypergeomSecondOrder (-3 / 2) (1 / 2) 3 < 3 / 4 := by
  rw [hypergeomSecondOrder_cor3]
  have hpi_gt := Real.pi_gt_three
  have hpi_lt := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  have hden_gt_one : 1 < 16 / (3 * Real.pi) := by
    rw [one_lt_div (by positivity)]
    linarith
  have hlog_den_pos : 0 < Real.log (16 / (3 * Real.pi)) := Real.log_pos hden_gt_one
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (mul_pos (by norm_num) hlog_den_pos)]
    have hlt_pow : 16 / (3 * Real.pi) < (6 / 5 : ℝ) ^ 4 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hlog_lt := Real.log_lt_log (by positivity) hlt_pow
    rw [Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith
  · rw [div_lt_div_iff₀ (mul_pos (by norm_num) hlog_den_pos) (by norm_num)]
    have hgt_pow : (6 / 5 : ℝ) ^ 2 < 16 / (3 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hlog_gt := Real.log_lt_log (by positivity) hgt_pow
    rw [Real.log_pow] at hlog_gt
    push_cast at hlog_gt
    linarith

/-- Strict order comparison $p_1(-3/2, 3) < p_2(-3/2, 1/2, 3)$. -/
theorem hypergeomFirstOrder_lt_secondOrder_cor3 :
    Real.hypergeomFirstOrder (-3 / 2) 3 < Real.hypergeomSecondOrder (-3 / 2) (1 / 2) 3 := by
  rw [hypergeomFirstOrder_cor3]
  exact hypergeomSecondOrder_cor3_bounds.1

/-- Strict positivity $0 < \delta(p_2(-3/2, 1/2, 3))$ for $(-3/2, 1/2, 3)$. -/
theorem deltaParam_pos_cor3 :
    0 < deltaParam (-3 / 2) (1 / 2) 3 (Real.hypergeomSecondOrder (-3 / 2) (1 / 2) 3) := by
  rw [deltaParam_apply]
  linarith [hypergeomSecondOrder_cor3_bounds.2]

/-- Strict positivity $0 < \Delta\gamma_1(p_2(-3/2, 1/2, 3))$ for $(-3/2, 1/2, 3)$. -/
theorem deltaGammaOne_pos_cor3 :
    0 < deltaGammaOne (-3 / 2) (1 / 2) 3 (Real.hypergeomSecondOrder (-3 / 2) (1 / 2) 3) := by
  rw [deltaGammaOne_apply]
  obtain ⟨hlo, hhi⟩ := hypergeomSecondOrder_cor3_bounds
  nlinarith

/-- Membership $(-3/2, 1/2, 3) \in \mathrm{secondUpperRegion}$. -/
theorem mem_secondUpperRegion_cor3 :
    ((-3 / 2 : ℝ), (1 / 2 : ℝ), (3 : ℝ)) ∈ secondUpperRegion := by
  rw [mem_secondUpperRegion_iff, mem_regionE11pm1_iff, mem_regionE00neg1_iff]
  have hd := deltaParam_pos_cor3
  have hdg := deltaGammaOne_pos_cor3
  exact ⟨Or.inl ⟨hd.le, hdg.le⟩, fun ⟨hd0, _, _⟩ ↦ hd.ne' hd0⟩

/-- Evaluation $p_1(-1/2, 3) = 5 / 8$ of the first hypergeometric endpoint order at
$(a, c) = (-1/2, 3)$. -/
theorem hypergeomFirstOrder_cor4 :
    Real.hypergeomFirstOrder (-1 / 2) 3 = 5 / 8 := by
  rw [Real.hypergeomFirstOrder_apply]
  norm_num

/-- Closed-form evaluation
$p_2(-1/2, 9/4, 3) = \frac{\log 2}{\log(\Gamma(3)\Gamma(1/4) / (\Gamma(5/2)\Gamma(3/4)))}$. -/
theorem hypergeomSecondOrder_cor4 :
    Real.hypergeomSecondOrder (-1 / 2) (9 / 4) 3 =
      Real.log 2 / Real.log (Real.Gamma 3 * Real.Gamma (1 / 4) /
        (Real.Gamma (5 / 2) * Real.Gamma (3 / 4))) := by
  rw [Real.hypergeomSecondOrder_of_ne_zero (by norm_num)]
  have hlog_num : Real.log (1 - (9 / 4 : ℝ) / 3) = -2 * Real.log 2 := by
    rw [show (1 : ℝ) - (9 / 4 : ℝ) / 3 = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast
    ring
  rw [hlog_num, show (3 : ℝ) + (-1 / 2) - 9 / 4 = 1 / 4 by norm_num,
    show (3 : ℝ) + (-1 / 2) = 5 / 2 by norm_num,
    show (3 : ℝ) - 9 / 4 = 3 / 4 by norm_num]
  ring

private lemma hypergeomSecondOrder_cor4_bounds :
    1 / 3 < Real.hypergeomSecondOrder (-1 / 2) (9 / 4) 3 ∧
      Real.hypergeomSecondOrder (-1 / 2) (9 / 4) 3 < 49 / 100 := by
  rw [hypergeomSecondOrder_cor4]
  set R := Real.Gamma 3 * Real.Gamma (1 / 4) / (Real.Gamma (5 / 2) * Real.Gamma (3 / 4))
  have hG14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hR_rewrite :
      R = 8 / (3 * Real.sqrt Real.pi) * (Real.Gamma (1 / 4) / Real.Gamma (3 / 4)) := by
    dsimp only [R]
    rw [gamma_three_eq, gamma_five_halves_eq]
    field_simp [hsqrt_pi_pos.ne', hG34.ne']
    ring
  -- Lower bound R > 21 / 5 via shifting to 9 / 4 and Gautschi's inequality
  have hG94 : Real.Gamma (9 / 4) = 5 / 16 * Real.Gamma (1 / 4) := by
    rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hG114 : Real.Gamma (11 / 4) = 21 / 16 * Real.Gamma (3 / 4) := by
    rw [show (11 / 4 : ℝ) = 7 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hgautschi_up : Real.Gamma (11 / 4) / Real.Gamma (9 / 4) ≤ 3 / 2 := by
    have h := Real.Gamma_add_div_Gamma_le_rpow (x := 9 / 4) (s := 1 / 2) (by norm_num)
      ⟨by norm_num, by norm_num⟩
    have hrpow : ((9 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 3 / 2 := by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [show (9 / 4 : ℝ) + 1 / 2 = 11 / 4 by norm_num, hrpow] at h
    exact h
  have hratio_ge : 14 / 5 ≤ Real.Gamma (1 / 4) / Real.Gamma (3 / 4) := by
    rw [hG94, hG114] at hgautschi_up
    rw [div_le_iff₀ (by positivity)] at hgautschi_up
    rw [le_div_iff₀ hG34]
    linarith
  have hsqrt_pi_lt : Real.sqrt Real.pi < 709 / 400 := by
    have hpi_lt := Real.pi_lt_d4
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hR_gt : 21 / 5 < R := by
    rw [hR_rewrite]
    have hfac_gt : 3200 / 2127 < 8 / (3 * Real.sqrt Real.pi) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hfac_pos : 0 < 8 / (3 * Real.sqrt Real.pi) := by positivity
    nlinarith
  -- Upper bound R < 8 via Gautschi's lower inequality at x = 1 / 4
  have hgautschi_lo : 1 / 4 ≤ Real.Gamma (3 / 4) / Real.Gamma (1 / 4) := by
    have h := Real.mul_rpow_le_Gamma_add_div_Gamma (x := 1 / 4) (s := 1 / 2) (by norm_num)
      ⟨by norm_num, by norm_num⟩
    have hrpow : 1 ≤ (3 / 4 : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
    have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (-1 / 2 : ℝ) := by linarith
    rw [show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
      show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at h
    exact h14.trans h
  have hratio_le : Real.Gamma (1 / 4) / Real.Gamma (3 / 4) ≤ 4 := by
    rw [le_div_iff₀ hG14] at hgautschi_lo
    rw [div_le_iff₀ hG34]
    linarith
  have hsqrt_pi_gt : 17 / 10 < Real.sqrt Real.pi := by
    have hpi_gt := Real.pi_gt_three
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hR_lt : R < 8 := by
    rw [hR_rewrite]
    have hfac_lt : 8 / (3 * Real.sqrt Real.pi) < 80 / 51 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hmul : 8 / (3 * Real.sqrt Real.pi) * (Real.Gamma (1 / 4) / Real.Gamma (3 / 4)) ≤
        80 / 51 * 4 := by
      nlinarith [div_pos hG14 hG34]
    linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlogR_pos]
    have hlog_lt : Real.log R < 3 * Real.log 2 := by
      have h := Real.log_lt_log (by linarith) hR_lt
      rwa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat] at h
    linarith
  · rw [div_lt_div_iff₀ hlogR_pos (by norm_num)]
    have hlog2120 : 1 / 21 ≤ Real.log (21 / 20) := by
      have hexp := Real.add_one_le_exp (-1 / 21 : ℝ)
      have hexp' : Real.exp (1 / 21) ≤ 21 / 20 := by
        rw [show (1 / 21 : ℝ) = -(-1 / 21 : ℝ) by norm_num, Real.exp_neg]
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have h := Real.log_le_log (Real.exp_pos _) hexp'
      rwa [Real.log_exp] at h
    have hlog215 : 2 * Real.log 2 + 1 / 21 ≤ Real.log (21 / 5) := by
      have heq : Real.log (21 / 5) = 2 * Real.log 2 + Real.log (21 / 20) := by
        rw [show (21 / 5 : ℝ) = (2 : ℝ) ^ 2 * (21 / 20) by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        norm_num
      linarith
    have hlogR_gt : 2 * Real.log 2 + 1 / 21 < Real.log R :=
      hlog215.trans_lt (Real.log_lt_log (by norm_num) hR_gt)
    linarith [Real.log_two_lt_d9]

/-- Strict order comparison $p_2(-1/2, 9/4, 3) < p_1(-1/2, 3)$. -/
theorem hypergeomSecondOrder_lt_firstOrder_cor4 :
    Real.hypergeomSecondOrder (-1 / 2) (9 / 4) 3 < Real.hypergeomFirstOrder (-1 / 2) 3 := by
  rw [hypergeomFirstOrder_cor4]
  linarith [hypergeomSecondOrder_cor4_bounds.2]

/-- Strict negativity $\delta(p_2(-1/2, 9/4, 3)) < 0$ for $(-1/2, 9/4, 3)$. -/
theorem deltaParam_neg_cor4 :
    deltaParam (-1 / 2) (9 / 4) 3 (Real.hypergeomSecondOrder (-1 / 2) (9 / 4) 3) < 0 := by
  rw [deltaParam_apply]
  linarith [hypergeomSecondOrder_cor4_bounds.1]

/-- Strict positivity $0 < \gamma_1(p_2(-1/2, 9/4, 3))$ for $(-1/2, 9/4, 3)$. -/
theorem gammaOne_pos_cor4 :
    0 < gammaOne (-1 / 2) (9 / 4) 3 (Real.hypergeomSecondOrder (-1 / 2) (9 / 4) 3) := by
  rw [gammaOne_apply]
  obtain ⟨hlo, hhi⟩ := hypergeomSecondOrder_cor4_bounds
  nlinarith

/-- Membership $(-1/2, 9/4, 3) \in \mathrm{secondLowerRegion}$. -/
theorem mem_secondLowerRegion_cor4 :
    ((-1 / 2 : ℝ), (9 / 4 : ℝ), (3 : ℝ)) ∈ secondLowerRegion := by
  rw [mem_secondLowerRegion_iff, mem_regionEneg1pm11_iff, mem_regionE001_iff]
  have hd := deltaParam_neg_cor4
  have hg1 := gammaOne_pos_cor4
  exact ⟨Or.inr ⟨hd, hg1.le⟩, fun ⟨hd0, _, _⟩ ↦ hd.ne hd0⟩

/-- Strict intermediate inequality $\min(2b, 1 - 2a) < c < \max(2b, 1 - 2a)$ at
$(a, b, c) = (-3/2, 1/2, 3)$. -/
theorem remark7_strict_between_cor3 :
    min (2 * (1 / 2 : ℝ)) (1 - 2 * (-3 / 2 : ℝ)) < 3 ∧
      (3 : ℝ) < max (2 * (1 / 2 : ℝ)) (1 - 2 * (-3 / 2 : ℝ)) := by
  norm_num

/-- Strict intermediate inequality $\min(2b, 1 - 2a) < c < \max(2b, 1 - 2a)$ at
$(a, b, c) = (-1/2, 9/4, 3)$. -/
theorem remark7_strict_between_cor4 :
    min (2 * (9 / 4 : ℝ)) (1 - 2 * (-1 / 2 : ℝ)) < 3 ∧
      (3 : ℝ) < max (2 * (9 / 4 : ℝ)) (1 - 2 * (-1 / 2 : ℝ)) := by
  norm_num

end Papers.arxiv_2610_13699

end
