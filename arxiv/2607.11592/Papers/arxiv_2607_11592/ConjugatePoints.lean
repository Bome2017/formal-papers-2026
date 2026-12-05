module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2607_11592.ExponentialJacobian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Lorentzian Problem on $SU(2)$: First Conjugate Time and Equator Chart Roots

Root analysis of the factors $f(t)$ (`conjugateFactorF`) and $g(t)$ (`conjugateFactorG`) of the
hemisphere-chart Jacobian determinant on $(0, 2\pi / \sqrt{\cosh(2\theta_0)}]$, characterization of
the first positive chart-critical time in both regimes $\cosh\theta_0 \ge 3/\sqrt{2}$ and
$1 < \cosh\theta_0 < 3/\sqrt{2}$, sharp intrinsic first-conjugate-time theorem on `SU2`, and a
genuine-carrier counterexample separating equator chart roots from intrinsic conjugate points for
`arXiv:2607.11592` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.11592».existsUnique_conjugateFactorF_zero`
* `Papers.«arxiv-2607.11592».firstConjugateTimeF`
* `Papers.«arxiv-2607.11592».conjugateFactorG_pos_of_three_div_sqrt_two_lt`
* `Papers.«arxiv-2607.11592».existsUnique_conjugateFactorG_zero`
* `Papers.«arxiv-2607.11592».firstRootG`
* `Papers.«arxiv-2607.11592».isLeast_chartCritical_of_three_div_sqrt_two_le`
* `Papers.«arxiv-2607.11592».isLeast_chartCritical_of_lt_three_div_sqrt_two`
* `Papers.«arxiv-2607.11592».isLeast_conjugateTime_eq_firstConjugateTimeF`
* `Papers.«arxiv-2607.11592».exists_chart_root_not_isConjugateTime`

## Source correspondence

* `main.tex`, Section 4.3, Corollary 3 (`main.tex:1061–1235`).

## Formalization notes

In `main.tex` (`arXiv:2607.11592v1`, Section 4.3, Corollary 3,
`main.tex:1061–1235`), the root analysis of the $(y_1, x_2, y_2)$-chart Jacobian factors $f(t)$ and
$g(t)$ on $(0, 2\pi / \sqrt{\cosh(2\theta_0)}]$ is carried out accurately, and for
$1 < \cosh\theta_0 < 3/\sqrt{2}$ the paper concludes that the first conjugate time is a root of
$f(t) g(t) = 0$. Because $g(t) = \sqrt{\cosh(2\theta_0)}\,x_1(t)$ measures crossing of the chart
equator $x_1 = 0$ rather than degeneracy of `normalExpSU2` on `SU2`, `firstConjugateTimeF θ₀` is in
fact the sharp first positive conjugate time on `SU2` for every $\theta_0 \ne 0$
(`isLeast_conjugateTime_eq_firstConjugateTimeF`), whereas `exists_chart_root_not_isConjugateTime`
exhibits $\theta_0$ with $1 < \cosh\theta_0 < 3/\sqrt{2}$ where `firstRootG θ₀` strictly precedes
`firstConjugateTimeF θ₀` and `normalExpSU2` remains a local smooth diffeomorphism.
-/

public section

open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2607_11592

open TauCeti.Manifold
open scoped Papers.arxiv_2607_11592

/-! ### 1. Root Analysis of `conjugateFactorF` on $(0, 2\pi / \sqrt{\cosh(2\theta_0)})$ -/

private theorem hasDerivAt_sin_half_mul (m t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (s / 2 * m)) (m / 2 * Real.cos (t / 2 * m)) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ s / 2 * m) (m / 2) t :=
    (((hasDerivAt_id' t).div_const 2).mul_const m).congr_deriv (by ring)
  exact ha.sin.congr_deriv (by ring)

private theorem hasDerivAt_cos_half_mul (m t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (s / 2 * m)) (-(m / 2) * Real.sin (t / 2 * m)) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ s / 2 * m) (m / 2) t :=
    (((hasDerivAt_id' t).div_const 2).mul_const m).congr_deriv (by ring)
  exact ha.cos.congr_deriv (by ring)

private theorem hasDerivAt_sin_mul_const (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (s * c)) (c * Real.cos (t * c)) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ s * c) c t :=
    ((hasDerivAt_id' t).mul_const c).congr_deriv (by ring)
  exact ha.sin.congr_deriv (by ring)

private theorem hasDerivAt_cos_mul_const (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (s * c)) (-c * Real.sin (t * c)) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ s * c) c t :=
    ((hasDerivAt_id' t).mul_const c).congr_deriv (by ring)
  exact ha.cos.congr_deriv (by ring)

private theorem sin_pos_half_mul_normalParamM {θ₀ t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 2 * Real.pi / normalParamM θ₀) :
    0 < Real.sin (t / 2 * normalParamM θ₀) := by
  have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
  have hlt : t * normalParamM θ₀ < 2 * Real.pi := (lt_div_iff₀ hm).mp ht1
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

/-- Evaluation of `conjugateFactorF θ₀` at $t = 0$. -/
@[simp] theorem conjugateFactorF_zero (θ₀ : ℝ) : conjugateFactorF θ₀ 0 = 0 := by
  rw [conjugateFactorF_def]; simp

/-- Evaluation of `conjugateFactorF θ₀` at $t = \pi / \sqrt{\cosh(2\theta_0)}$. -/
theorem conjugateFactorF_pi_div_normalParamM (θ₀ : ℝ) :
    conjugateFactorF θ₀ (Real.pi / normalParamM θ₀) = 1 := by
  rw [conjugateFactorF_def,
    show Real.pi / normalParamM θ₀ / 2 * normalParamM θ₀ = Real.pi / 2 by
      field_simp [normalParamM_ne_zero θ₀],
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Evaluation of `conjugateFactorF θ₀` at $t = 2\pi / \sqrt{\cosh(2\theta_0)}$. -/
theorem conjugateFactorF_two_pi_div_normalParamM (θ₀ : ℝ) :
    conjugateFactorF θ₀ (2 * Real.pi / normalParamM θ₀) = -2 * Real.pi * Real.sinh θ₀ ^ 2 := by
  rw [conjugateFactorF_def,
    show 2 * Real.pi / normalParamM θ₀ / 2 * normalParamM θ₀ = Real.pi by
      field_simp [normalParamM_ne_zero θ₀],
    Real.cos_pi, Real.sin_pi]
  field_simp [normalParamM_ne_zero θ₀]; ring

/-- For $\theta_0 \ne 0$, `conjugateFactorF θ₀` is strictly negative at
$2\pi / \sqrt{\cosh(2\theta_0)}$. -/
theorem conjugateFactorF_two_pi_div_normalParamM_neg {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    conjugateFactorF θ₀ (2 * Real.pi / normalParamM θ₀) < 0 := by
  rw [conjugateFactorF_two_pi_div_normalParamM]
  have hsh : 0 < Real.sinh θ₀ ^ 2 := sq_pos_of_ne_zero (Real.sinh_ne_zero.mpr hθ₀)
  nlinarith [Real.pi_pos]

/-- Strict positivity of `conjugateFactorF θ₀` on $(0, \pi / \sqrt{\cosh(2\theta_0)}]$. -/
theorem conjugateFactorF_pos_of_mem_Ioc {θ₀ t : ℝ}
    (ht : t ∈ Set.Ioc 0 (Real.pi / normalParamM θ₀)) :
    0 < conjugateFactorF θ₀ t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [conjugateFactorF_pi_div_normalParamM]; exact zero_lt_one
  · have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
    have htm : t * normalParamM θ₀ < Real.pi := (lt_div_iff₀ hm).mp hlt
    have ht0 : 0 < t := ht.1
    have harg_pos : 0 < t / 2 * normalParamM θ₀ := by positivity
    have hcos : 0 < Real.cos (t / 2 * normalParamM θ₀) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsin : 0 < Real.sin (t / 2 * normalParamM θ₀) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
    rw [conjugateFactorF_def]
    have hterm : 0 ≤ normalParamM θ₀ * Real.sinh θ₀ ^ 2 * t * Real.cos (t / 2 * normalParamM θ₀) :=
      by positivity
    linarith

/-- Time derivative of `conjugateFactorF θ₀`. -/
theorem hasDerivAt_conjugateFactorF (θ₀ t : ℝ) :
    HasDerivAt (conjugateFactorF θ₀)
      (normalParamM θ₀ ^ 3 / 2 * Real.cos (t / 2 * normalParamM θ₀) -
        normalParamM θ₀ ^ 2 / 2 * Real.sinh θ₀ ^ 2 * t * Real.sin (t / 2 * normalParamM θ₀)) t := by
  rw [funext (conjugateFactorF_def θ₀)]
  set m := normalParamM θ₀
  have hlin : HasDerivAt (fun s : ℝ ↦ m * Real.sinh θ₀ ^ 2 * s) (m * Real.sinh θ₀ ^ 2) t :=
    ((hasDerivAt_id' t).const_mul (m * Real.sinh θ₀ ^ 2)).congr_deriv (by ring)
  refine ((hlin.mul (hasDerivAt_cos_half_mul m t)).add
    (hasDerivAt_sin_half_mul m t)).congr_deriv ?_
  have hm2 : m ^ 2 = 2 * Real.sinh θ₀ ^ 2 + 1 := by
    dsimp [m]; rw [normalParamM_sq, Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq θ₀]
  linear_combination (m / 2 * Real.cos (t / 2 * m)) * hm2.symm

/-- `conjugateFactorF θ₀` is strictly decreasing on
$[\pi / \sqrt{\cosh(2\theta_0)}, 2\pi / \sqrt{\cosh(2\theta_0)}]$. -/
theorem strictAntiOn_conjugateFactorF (θ₀ : ℝ) :
    StrictAntiOn (conjugateFactorF θ₀)
      (Set.Icc (Real.pi / normalParamM θ₀) (2 * Real.pi / normalParamM θ₀)) := by
  have hcont : Continuous (conjugateFactorF θ₀) := by
    rw [funext (conjugateFactorF_def θ₀)]; fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
  have ht_pos : 0 < t := lt_trans (div_pos Real.pi_pos hm) ht.1
  have h1 : Real.pi < t * normalParamM θ₀ := (div_lt_iff₀ hm).mp ht.1
  have h2 : t * normalParamM θ₀ < 2 * Real.pi := (lt_div_iff₀ hm).mp ht.2
  have hcos : Real.cos (t / 2 * normalParamM θ₀) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos])
  have hsin : 0 < Real.sin (t / 2 * normalParamM θ₀) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)
  rw [(hasDerivAt_conjugateFactorF θ₀ t).deriv]
  have hfirst : normalParamM θ₀ ^ 3 / 2 * Real.cos (t / 2 * normalParamM θ₀) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hcos
  have hsecond : 0 ≤ normalParamM θ₀ ^ 2 / 2 * Real.sinh θ₀ ^ 2 * t *
      Real.sin (t / 2 * normalParamM θ₀) := by positivity
  linarith

/-- For $\theta_0 \ne 0$, `conjugateFactorF θ₀` has a unique root on
$(0, 2\pi / \sqrt{\cosh(2\theta_0)})$. -/
theorem existsUnique_conjugateFactorF_zero {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    ∃! t : ℝ, t ∈ Set.Ioo 0 (2 * Real.pi / normalParamM θ₀) ∧ conjugateFactorF θ₀ t = 0 := by
  let a := Real.pi / normalParamM θ₀
  let b := 2 * Real.pi / normalParamM θ₀
  have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
  have ha_pos : 0 < a := div_pos Real.pi_pos hm
  have hab : a ≤ b := by
    dsimp [a, b]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hm.le
  have hcont : Continuous (conjugateFactorF θ₀) := by
    rw [funext (conjugateFactorF_def θ₀)]; fun_prop
  have hfa : conjugateFactorF θ₀ a = 1 := conjugateFactorF_pi_div_normalParamM θ₀
  have hfb : conjugateFactorF θ₀ b < 0 := conjugateFactorF_two_pi_div_normalParamM_neg hθ₀
  have h0_mem : (0 : ℝ) ∈ Set.Icc (conjugateFactorF θ₀ b) (conjugateFactorF θ₀ a) :=
    ⟨hfb.le, by linarith⟩
  rcases intermediate_value_Icc' hab hcont.continuousOn h0_mem with ⟨t₀, ht₀_Icc, ht₀_zero⟩
  have ht₀_gt : a < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h ↦ by linarith [h ▸ ht₀_zero]
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_Icc.2 fun h ↦ by linarith [h ▸ ht₀_zero]
  refine ⟨t₀, ⟨⟨lt_trans ha_pos ht₀_gt, ht₀_lt⟩, ht₀_zero⟩, fun t ⟨ht_Ioo, ht_zero⟩ ↦ ?_⟩
  have ht_gt : a < t := by
    by_contra hle
    exact (conjugateFactorF_pos_of_mem_Ioc ⟨ht_Ioo.1, not_lt.mp hle⟩).ne' ht_zero
  exact (strictAntiOn_conjugateFactorF θ₀).injOn ⟨ht_gt.le, ht_Ioo.2.le⟩ ht₀_Icc
    (ht_zero.trans ht₀_zero.symm)

/-- The unique root of `conjugateFactorF θ₀` in $(0, 2\pi / \sqrt{\cosh(2\theta_0)})$ for
$\theta_0 \ne 0$ (defaulting to $2\pi$ at $\theta_0 = 0$). -/
def firstConjugateTimeF (θ₀ : ℝ) : ℝ :=
  if h : θ₀ ≠ 0 then Classical.choose (existsUnique_conjugateFactorF_zero h).exists else 2 * Real.pi

/-- Definitional unfolding of `firstConjugateTimeF`. -/
theorem firstConjugateTimeF_def (θ₀ : ℝ) :
    firstConjugateTimeF θ₀ =
      if h : θ₀ ≠ 0 then Classical.choose (existsUnique_conjugateFactorF_zero h).exists
      else 2 * Real.pi := by
  rw [firstConjugateTimeF]

/-- For $\theta_0 \ne 0$, `firstConjugateTimeF θ₀` is a zero of `conjugateFactorF θ₀`. -/
theorem conjugateFactorF_firstConjugateTimeF {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    conjugateFactorF θ₀ (firstConjugateTimeF θ₀) = 0 := by
  rw [firstConjugateTimeF_def]; split_ifs
  exact (Classical.choose_spec (existsUnique_conjugateFactorF_zero hθ₀).exists).2

/-- For $\theta_0 \ne 0$, `firstConjugateTimeF θ₀` lies in
$(\pi / \sqrt{\cosh(2\theta_0)}, 2\pi / \sqrt{\cosh(2\theta_0)})$. -/
theorem firstConjugateTimeF_mem_Ioo {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    firstConjugateTimeF θ₀ ∈
      Set.Ioo (Real.pi / normalParamM θ₀) (2 * Real.pi / normalParamM θ₀) := by
  have hspec : firstConjugateTimeF θ₀ ∈ Set.Ioo 0 (2 * Real.pi / normalParamM θ₀) ∧
      conjugateFactorF θ₀ (firstConjugateTimeF θ₀) = 0 := by
    rw [firstConjugateTimeF_def]; split_ifs
    exact Classical.choose_spec (existsUnique_conjugateFactorF_zero hθ₀).exists
  refine ⟨?_, hspec.1.2⟩
  by_contra hle
  exact (conjugateFactorF_pos_of_mem_Ioc ⟨hspec.1.1, not_lt.mp hle⟩).ne' hspec.2

/-- Strict positivity of `firstConjugateTimeF θ₀` for $\theta_0 \ne 0$. -/
theorem firstConjugateTimeF_pos {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) : 0 < firstConjugateTimeF θ₀ :=
  lt_trans (div_pos Real.pi_pos (normalParamM_pos θ₀)) (firstConjugateTimeF_mem_Ioo hθ₀).1

/-- Upper bound `firstConjugateTimeF θ₀ < 2 * Real.pi / normalParamM θ₀` for $\theta_0 \ne 0$. -/
theorem firstConjugateTimeF_lt_two_pi_div_normalParamM {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    firstConjugateTimeF θ₀ < 2 * Real.pi / normalParamM θ₀ :=
  (firstConjugateTimeF_mem_Ioo hθ₀).2

/-- Uniqueness characterization of `firstConjugateTimeF θ₀` on
$(0, 2\pi / \sqrt{\cosh(2\theta_0)})$. -/
theorem eq_firstConjugateTimeF_of_zero {θ₀ t : ℝ} (hθ₀ : θ₀ ≠ 0)
    (ht : t ∈ Set.Ioo 0 (2 * Real.pi / normalParamM θ₀)) (hf : conjugateFactorF θ₀ t = 0) :
    t = firstConjugateTimeF θ₀ := by
  have huniq := (existsUnique_conjugateFactorF_zero hθ₀).unique ⟨ht, hf⟩
    ⟨⟨firstConjugateTimeF_pos hθ₀, firstConjugateTimeF_lt_two_pi_div_normalParamM hθ₀⟩,
      conjugateFactorF_firstConjugateTimeF hθ₀⟩
  exact huniq

/-- `conjugateFactorF θ₀` is strictly positive on $(0, \mathrm{firstConjugateTimeF}(\theta_0))$. -/
theorem conjugateFactorF_pos_of_mem_Ioo_firstConjugateTimeF {θ₀ t : ℝ} (hθ₀ : θ₀ ≠ 0)
    (ht : t ∈ Set.Ioo 0 (firstConjugateTimeF θ₀)) :
    0 < conjugateFactorF θ₀ t := by
  by_cases hle : t ≤ Real.pi / normalParamM θ₀
  · exact conjugateFactorF_pos_of_mem_Ioc ⟨ht.1, hle⟩
  · push Not at hle
    have hmem := firstConjugateTimeF_mem_Ioo hθ₀
    have hlt := strictAntiOn_conjugateFactorF θ₀ ⟨hle.le, (lt_trans ht.2 hmem.2).le⟩
      ⟨hmem.1.le, hmem.2.le⟩ ht.2
    rwa [conjugateFactorF_firstConjugateTimeF hθ₀] at hlt

/-! ### 2. Root Analysis of `conjugateFactorG` on $[0, 2\pi / \sqrt{\cosh(2\theta_0)}]$ -/

private theorem normalParamM_sq_eq_two_mul_cosh_sq_sub_one (θ₀ : ℝ) :
    normalParamM θ₀ ^ 2 = 2 * Real.cosh θ₀ ^ 2 - 1 := by
  rw [normalParamM_sq, Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq θ₀]

private theorem cosh_lt_normalParamM {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    Real.cosh θ₀ < normalParamM θ₀ := by
  have hc1 : 1 < Real.cosh θ₀ := Real.one_lt_cosh.mpr hθ₀
  have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
  have hsq := normalParamM_sq_eq_two_mul_cosh_sq_sub_one θ₀
  nlinarith

private theorem normalParamM_lt_sqrt_two_mul_cosh (θ₀ : ℝ) :
    normalParamM θ₀ < √2 * Real.cosh θ₀ := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrhs : 0 < √2 * Real.cosh θ₀ := by positivity
  have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
  have hsq := normalParamM_sq_eq_two_mul_cosh_sq_sub_one θ₀
  nlinarith

private theorem normalParamM_lt_two_mul_cosh (θ₀ : ℝ) :
    normalParamM θ₀ < 2 * Real.cosh θ₀ := by
  have hrt : (√2 : ℝ) < 2 := by
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_pos.mpr zero_lt_two]
  nlinarith [normalParamM_lt_sqrt_two_mul_cosh θ₀, Real.cosh_pos θ₀]

/-- For $\theta_0 \ne 0$, the frequency ratio $\sqrt{\cosh(2\theta_0)} / \cosh\theta_0$ lies in
$(1, \sqrt{2})$. -/
theorem normalParamM_div_cosh_mem_Ioo {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    normalParamM θ₀ / Real.cosh θ₀ ∈ Set.Ioo 1 √2 := by
  have hc : 0 < Real.cosh θ₀ := Real.cosh_pos θ₀
  exact ⟨(one_lt_div hc).mpr (cosh_lt_normalParamM hθ₀),
    (div_lt_iff₀ hc).mpr (mul_comm (Real.cosh θ₀) √2 ▸ normalParamM_lt_sqrt_two_mul_cosh θ₀)⟩

/-- Grid ordering $0 < \frac{\pi}{2m} < \frac{\pi}{2\cosh\theta_0} < \frac{\pi}{m} <
\frac{\pi}{\cosh\theta_0} < \frac{2\pi}{m} < \frac{2\pi}{\cosh\theta_0}$ for $\theta_0 \ne 0$. -/
theorem conjugateG_grid_lt {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    0 < Real.pi / (2 * normalParamM θ₀) ∧
      Real.pi / (2 * normalParamM θ₀) < Real.pi / (2 * Real.cosh θ₀) ∧
      Real.pi / (2 * Real.cosh θ₀) < Real.pi / normalParamM θ₀ ∧
      Real.pi / normalParamM θ₀ < Real.pi / Real.cosh θ₀ ∧
      Real.pi / Real.cosh θ₀ < 2 * Real.pi / normalParamM θ₀ ∧
      2 * Real.pi / normalParamM θ₀ < 2 * Real.pi / Real.cosh θ₀ := by
  have hc : 0 < Real.cosh θ₀ := Real.cosh_pos θ₀
  have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
  have hcm : Real.cosh θ₀ < normalParamM θ₀ := cosh_lt_normalParamM hθ₀
  have hm2c : normalParamM θ₀ < 2 * Real.cosh θ₀ := normalParamM_lt_two_mul_cosh θ₀
  refine ⟨by positivity,
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith),
    div_lt_div_of_pos_left Real.pi_pos hm hm2c,
    div_lt_div_of_pos_left Real.pi_pos hc hcm,
    (div_lt_div_iff₀ hc hm).mpr (by nlinarith [Real.pi_pos]),
    div_lt_div_of_pos_left (mul_pos two_pos Real.pi_pos) hc hcm⟩

/-- Comparison $\frac{3\pi}{2\cosh\theta_0} < \frac{2\pi}{\sqrt{\cosh(2\theta_0)}} \iff
\cosh\theta_0 < \frac{3}{\sqrt{2}}$. -/
theorem three_pi_div_two_cosh_lt_iff (θ₀ : ℝ) :
    3 * Real.pi / (2 * Real.cosh θ₀) < 2 * Real.pi / normalParamM θ₀ ↔
      Real.cosh θ₀ < 3 / √2 := by
  have hc : 0 < Real.cosh θ₀ := Real.cosh_pos θ₀
  have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
  have hrt : 0 < (√2 : ℝ) := Real.sqrt_pos.mpr zero_lt_two
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq := normalParamM_sq_eq_two_mul_cosh_sq_sub_one θ₀
  rw [div_lt_div_iff₀ (by positivity) hm, lt_div_iff₀ hrt]
  constructor <;> intro h
  · have h3m : 3 * normalParamM θ₀ < 4 * Real.cosh θ₀ := by nlinarith [Real.pi_pos]
    nlinarith
  · have h2c : 2 * Real.cosh θ₀ ^ 2 < 9 := by nlinarith
    have h3m : 3 * normalParamM θ₀ < 4 * Real.cosh θ₀ := by nlinarith
    nlinarith [Real.pi_pos]

/-- Equality $\frac{3\pi}{2\cosh\theta_0} = \frac{2\pi}{\sqrt{\cosh(2\theta_0)}} \iff
\cosh\theta_0 = \frac{3}{\sqrt{2}}$. -/
theorem three_pi_div_two_cosh_eq_iff (θ₀ : ℝ) :
    3 * Real.pi / (2 * Real.cosh θ₀) = 2 * Real.pi / normalParamM θ₀ ↔
      Real.cosh θ₀ = 3 / √2 := by
  have hc : 0 < Real.cosh θ₀ := Real.cosh_pos θ₀
  have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
  have hrt : 0 < (√2 : ℝ) := Real.sqrt_pos.mpr zero_lt_two
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsq := normalParamM_sq_eq_two_mul_cosh_sq_sub_one θ₀
  rw [div_eq_div_iff (by positivity) hm.ne', eq_div_iff hrt.ne']
  constructor <;> intro h
  · have h3m : 3 * normalParamM θ₀ = 4 * Real.cosh θ₀ := by nlinarith [Real.pi_pos]
    have h2c : 2 * Real.cosh θ₀ ^ 2 = 9 := by nlinarith
    have hsq_rt : (Real.cosh θ₀ * √2) ^ 2 = 3 ^ 2 := by rw [mul_pow, h2]; linarith
    nlinarith [show 0 < Real.cosh θ₀ * √2 by positivity]
  · have hsq_rt : (Real.cosh θ₀ * √2) ^ 2 = 9 := by rw [h]; norm_num
    have h2c : 2 * Real.cosh θ₀ ^ 2 = 9 := by rw [mul_pow, h2] at hsq_rt; linarith
    have h3m : 3 * normalParamM θ₀ = 4 * Real.cosh θ₀ := by nlinarith
    nlinarith [Real.pi_pos]

/-- Comparison $\frac{2\pi}{\sqrt{\cosh(2\theta_0)}} < \frac{3\pi}{2\cosh\theta_0} \iff
\frac{3}{\sqrt{2}} < \cosh\theta_0$. -/
theorem two_pi_div_normalParamM_lt_iff (θ₀ : ℝ) :
    2 * Real.pi / normalParamM θ₀ < 3 * Real.pi / (2 * Real.cosh θ₀) ↔
      3 / √2 < Real.cosh θ₀ := by
  rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq,
    three_pi_div_two_cosh_lt_iff, three_pi_div_two_cosh_eq_iff]

/-- Time derivative of `conjugateFactorG θ₀`. -/
theorem hasDerivAt_conjugateFactorG (θ₀ t : ℝ) :
    HasDerivAt (conjugateFactorG θ₀)
      (-(Real.cosh θ₀ * normalParamM θ₀ / 2) *
          Real.sin (t * Real.cosh θ₀) * Real.cos (t / 2 * normalParamM θ₀) +
        1 / 2 * Real.cos (t * Real.cosh θ₀) * Real.sin (t / 2 * normalParamM θ₀)) t := by
  rw [funext (conjugateFactorG_def θ₀)]
  set c := Real.cosh θ₀; set m := normalParamM θ₀
  have h1 : HasDerivAt (fun s ↦ m * Real.cos (s * c)) (-m * c * Real.sin (t * c)) t :=
    ((hasDerivAt_cos_mul_const c t).const_mul m).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ c * Real.sin (s * c)) (c ^ 2 * Real.cos (t * c)) t :=
    ((hasDerivAt_sin_mul_const c t).const_mul c).congr_deriv (by ring)
  refine ((h1.mul (hasDerivAt_cos_half_mul m t)).add
    (h2.mul (hasDerivAt_sin_half_mul m t))).congr_deriv ?_
  have hm2 : m ^ 2 = 2 * c ^ 2 - 1 := normalParamM_sq_eq_two_mul_cosh_sq_sub_one θ₀
  linear_combination -(1 / 2 * Real.cos (t * c) * Real.sin (t / 2 * m)) * hm2

private theorem sin_neg_of_pi_lt_of_lt_two_pi {x : ℝ} (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) :
    Real.sin x < 0 := by
  have hpos : 0 < Real.sin (x - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [show x = (x - Real.pi) + Real.pi by ring, Real.sin_add_pi]
  linarith

private theorem cos_pos_of_three_pi_div_two_lt_of_lt_two_pi {x : ℝ}
    (h1 : 3 * Real.pi / 2 < x) (h2 : x < 2 * Real.pi) :
    0 < Real.cos x := by
  have hpos : 0 < Real.cos (2 * Real.pi - x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [show x = -(2 * Real.pi - x) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg]
  exact hpos

private theorem cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_two, neg_zero]

private theorem conjugateFactorG_pos_of_mem_Icc_half_pi_div_cosh {θ₀ t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / (2 * Real.cosh θ₀))) :
    0 < conjugateFactorG θ₀ t := by
  set c := Real.cosh θ₀; set m := normalParamM θ₀
  have hc : 0 < c := Real.cosh_pos θ₀
  have hm : 0 < m := normalParamM_pos θ₀
  have hm2c : m < 2 * c := normalParamM_lt_two_mul_cosh θ₀
  have htc_le : t * c ≤ Real.pi / 2 := by
    have := mul_le_mul_of_nonneg_right ht.2 hc.le
    rwa [show Real.pi / (2 * c) * c = Real.pi / 2 by field_simp [hc.ne']] at this
  have htm_lt : t / 2 * m < Real.pi / 2 := by
    have h1 : t * m ≤ Real.pi / (2 * c) * m := mul_le_mul_of_nonneg_right ht.2 hm.le
    have h2 : Real.pi / (2 * c) * m < Real.pi := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    linarith
  have h0_le : 0 ≤ t := ht.1
  have htc_nn : 0 ≤ t * c := by positivity
  have htm_nn : 0 ≤ t / 2 * m := by positivity
  have hcos2 : 0 < Real.cos (t / 2 * m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htm_lt⟩
  have hsin1_nn : 0 ≤ Real.sin (t * c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi htc_nn (by linarith [Real.pi_pos])
  have hsin2_nn : 0 ≤ Real.sin (t / 2 * m) :=
    Real.sin_nonneg_of_nonneg_of_le_pi htm_nn (by linarith [Real.pi_pos])
  rw [conjugateFactorG_def]
  rcases eq_or_lt_of_le htc_le with heq | hlt
  · have ht_pos : 0 < t := by
      by_contra hnp; have ht0 : t = 0 := le_antisymm (not_lt.mp hnp) h0_le
      rw [ht0, zero_mul] at heq; linarith [Real.pi_pos]
    have hsin2 : 0 < Real.sin (t / 2 * m) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [show t * Real.cosh θ₀ = Real.pi / 2 from heq, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, zero_mul, zero_add, mul_one]
    exact mul_pos hc hsin2
  · have hcos1 : 0 < Real.cos (t * c) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hterm1 : 0 < m * Real.cos (t * c) * Real.cos (t / 2 * m) := by positivity
    have hterm2 : 0 ≤ c * Real.sin (t * c) * Real.sin (t / 2 * m) := by positivity
    linarith

private theorem strictAntiOn_conjugateFactorG_mid {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    StrictAntiOn (conjugateFactorG θ₀)
      (Set.Icc (Real.pi / (2 * Real.cosh θ₀)) (Real.pi / normalParamM θ₀)) := by
  have hcont : Continuous (conjugateFactorG θ₀) := by
    rw [funext (conjugateFactorG_def θ₀)]; fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  set c := Real.cosh θ₀; set m := normalParamM θ₀
  have hc : 0 < c := Real.cosh_pos θ₀; have hm : 0 < m := normalParamM_pos θ₀
  have hcm : c < m := cosh_lt_normalParamM hθ₀
  have ht_pos : 0 < t := lt_trans (by positivity) ht.1
  have htm_pos : 0 < t / 2 * m := by positivity
  have htc1 : Real.pi / 2 < t * c := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * c)).mp ht.1; linarith
  have htm : t * m < Real.pi := (lt_div_iff₀ hm).mp ht.2
  have htc2 : t * c < Real.pi := by nlinarith
  have hsin1 : 0 < Real.sin (t * c) := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) htc2
  have hcos1 : Real.cos (t * c) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt htc1 (by linarith [Real.pi_pos])
  have hcos2 : 0 < Real.cos (t / 2 * m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin2 : 0 < Real.sin (t / 2 * m) :=
    Real.sin_pos_of_pos_of_lt_pi htm_pos (by linarith)
  rw [(hasDerivAt_conjugateFactorG θ₀ t).deriv]
  have ht1 : -(c * m / 2) * Real.sin (t * c) * Real.cos (t / 2 * m) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [mul_pos hc hm]) hsin1) hcos2
  have ht2 : 1 / 2 * Real.cos (t * c) * Real.sin (t / 2 * m) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hcos1) hsin2
  linarith

/-- Strict positivity of `conjugateFactorG θ₀` across $[0, \pi / \cosh\theta_0]$ for
$\theta_0 \ne 0$. -/
theorem conjugateFactorG_pos_of_mem_Icc_pi_div_cosh {θ₀ t : ℝ} (hθ₀ : θ₀ ≠ 0)
    (ht : t ∈ Set.Icc 0 (Real.pi / Real.cosh θ₀)) :
    0 < conjugateFactorG θ₀ t := by
  set c := Real.cosh θ₀; set m := normalParamM θ₀
  have hc : 0 < c := Real.cosh_pos θ₀; have hm : 0 < m := normalParamM_pos θ₀
  have hcm : c < m := cosh_lt_normalParamM hθ₀
  have hm2c : m < 2 * c := normalParamM_lt_two_mul_cosh θ₀
  by_cases h1 : t ≤ Real.pi / (2 * c)
  · exact conjugateFactorG_pos_of_mem_Icc_half_pi_div_cosh ⟨ht.1, h1⟩
  push Not at h1
  by_cases h2 : t ≤ Real.pi / m
  · have h_end : 0 < conjugateFactorG θ₀ (Real.pi / m) := by
      rw [conjugateFactorG_def, show Real.pi / m / 2 * m = Real.pi / 2 by field_simp [hm.ne'],
        Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one]
      have harg_lt : Real.pi / m * c < Real.pi := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm]; nlinarith [Real.pi_pos]
      exact mul_pos hc (Real.sin_pos_of_pos_of_lt_pi (by positivity) harg_lt)
    exact lt_of_lt_of_le h_end
      ((strictAntiOn_conjugateFactorG_mid hθ₀).antitoneOn ⟨h1.le, h2⟩
        ⟨(conjugateG_grid_lt hθ₀).2.2.1.le, le_rfl⟩ h2)
  push Not at h2
  have htc_gt : Real.pi / 2 < t * c := by
    have hlow : Real.pi / m * c < t * c := mul_lt_mul_of_pos_right h2 hc
    have hhalf : Real.pi / 2 < Real.pi / m * c := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ two_pos hm]; nlinarith [Real.pi_pos]
    linarith
  have htc_le : t * c ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_right ht.2 hc.le
    rwa [div_mul_cancel₀ _ hc.ne'] at this
  have htm_gt : Real.pi / 2 < t / 2 * m := by
    have := mul_lt_mul_of_pos_right h2 hm
    rw [div_mul_cancel₀ _ hm.ne'] at this; linarith
  have htm_lt : t / 2 * m < Real.pi := by
    have hle : t * m ≤ Real.pi / c * m := mul_le_mul_of_nonneg_right ht.2 hm.le
    have hlt : Real.pi / c * m < 2 * Real.pi := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hc]; nlinarith [Real.pi_pos]
    linarith
  have hcos1 : Real.cos (t * c) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt htc_gt (by linarith [Real.pi_pos])
  have hcos2 : Real.cos (t / 2 * m) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt htm_gt (by linarith [Real.pi_pos])
  have hsin1_nn : 0 ≤ Real.sin (t * c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) htc_le
  have hsin2 : 0 < Real.sin (t / 2 * m) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) htm_lt
  rw [conjugateFactorG_def]
  have hterm1 : 0 < m * Real.cos (t * c) * Real.cos (t / 2 * m) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hm hcos1) hcos2
  have hterm2 : 0 ≤ c * Real.sin (t * c) * Real.sin (t / 2 * m) := by positivity
  linarith

/-- `conjugateFactorG θ₀` is strictly decreasing on
$[\pi / \cosh\theta_0, \min(\frac{3\pi}{2\cosh\theta_0}, \frac{2\pi}{\sqrt{\cosh(2\theta_0)}})]$ for
$\theta_0 \ne 0$. -/
theorem strictAntiOn_conjugateFactorG_right {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    StrictAntiOn (conjugateFactorG θ₀)
      (Set.Icc (Real.pi / Real.cosh θ₀)
        (min (3 * Real.pi / (2 * Real.cosh θ₀)) (2 * Real.pi / normalParamM θ₀))) := by
  have hcont : Continuous (conjugateFactorG θ₀) := by
    rw [funext (conjugateFactorG_def θ₀)]; fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  set c := Real.cosh θ₀; set m := normalParamM θ₀
  have hc : 0 < c := Real.cosh_pos θ₀; have hm : 0 < m := normalParamM_pos θ₀
  have htc1 : Real.pi < t * c := (div_lt_iff₀ hc).mp ht.1
  have htc2 : t * c < 3 * Real.pi / 2 := by
    have hlt : t < 3 * Real.pi / (2 * c) := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have := (lt_div_iff₀ (by positivity : 0 < 2 * c)).mp hlt; linarith
  have htm1 : Real.pi / 2 < t / 2 * m := by
    have hgrid : Real.pi / m < t := lt_trans (conjugateG_grid_lt hθ₀).2.2.2.1 ht.1
    have := (div_lt_iff₀ hm).mp hgrid; linarith
  have htm2 : t / 2 * m < Real.pi := by
    have hlt : t < 2 * Real.pi / m := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have := (lt_div_iff₀ hm).mp hlt; linarith
  have hsin1 : Real.sin (t * c) < 0 :=
    sin_neg_of_pi_lt_of_lt_two_pi htc1 (by linarith [Real.pi_pos])
  have hcos1 : Real.cos (t * c) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)
  have hcos2 : Real.cos (t / 2 * m) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt htm1 (by linarith [Real.pi_pos])
  have hsin2 : 0 < Real.sin (t / 2 * m) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) htm2
  rw [(hasDerivAt_conjugateFactorG θ₀ t).deriv]
  have ht1 : -(c * m / 2) * Real.sin (t * c) * Real.cos (t / 2 * m) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith [mul_pos hc hm]) hsin1) hcos2
  have ht2 : 1 / 2 * Real.cos (t * c) * Real.sin (t / 2 * m) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hcos1) hsin2
  linarith

private theorem three_div_sqrt_two_gt_one : (1 : ℝ) < 3 / √2 := by
  have hrt : 0 < (√2 : ℝ) := Real.sqrt_pos.mpr zero_lt_two
  rw [one_lt_div hrt]
  nlinarith [Real.sq_sqrt zero_le_two]

/-- For $3/\sqrt{2} < \cosh\theta_0$, `conjugateFactorG θ₀` is strictly positive on the entire
closed interval $[0, 2\pi / \sqrt{\cosh(2\theta_0)}]$. -/
theorem conjugateFactorG_pos_of_three_div_sqrt_two_lt {θ₀ t : ℝ} (hθ : 3 / √2 < Real.cosh θ₀)
    (ht : t ∈ Set.Icc 0 (2 * Real.pi / normalParamM θ₀)) :
    0 < conjugateFactorG θ₀ t := by
  have hθ₀ : θ₀ ≠ 0 := Real.one_lt_cosh.mp (lt_trans three_div_sqrt_two_gt_one hθ)
  by_cases hle : t ≤ Real.pi / Real.cosh θ₀
  · exact conjugateFactorG_pos_of_mem_Icc_pi_div_cosh hθ₀ ⟨ht.1, hle⟩
  push Not at hle
  set c := Real.cosh θ₀; set m := normalParamM θ₀
  have hc : 0 < c := Real.cosh_pos θ₀; have hm : 0 < m := normalParamM_pos θ₀
  have hlt_min : 2 * Real.pi / m < 3 * Real.pi / (2 * c) :=
    (two_pi_div_normalParamM_lt_iff θ₀).mpr hθ
  have hmin_eq : min (3 * Real.pi / (2 * c)) (2 * Real.pi / m) = 2 * Real.pi / m :=
    min_eq_right hlt_min.le
  have h_end : 0 < conjugateFactorG θ₀ (2 * Real.pi / m) := by
    rw [conjugateFactorG_def, show 2 * Real.pi / m / 2 * m = Real.pi by field_simp [hm.ne'],
      Real.cos_pi, Real.sin_pi, mul_zero, add_zero]
    have hm2c : m < 2 * c := normalParamM_lt_two_mul_cosh θ₀
    have hang1 : Real.pi < 2 * Real.pi / m * c := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hm]; nlinarith [Real.pi_pos]
    have hang2 : 2 * Real.pi / m * c < 3 * Real.pi / 2 := by
      have := mul_lt_mul_of_pos_right hlt_min hc
      rwa [show 3 * Real.pi / (2 * c) * c = 3 * Real.pi / 2 by field_simp [hc.ne']] at this
    have hcos_neg : Real.cos (2 * Real.pi / m * c) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)
    nlinarith
  have hanti := strictAntiOn_conjugateFactorG_right hθ₀
  rw [hmin_eq] at hanti
  exact lt_of_lt_of_le h_end
    (hanti.antitoneOn ⟨hle.le, ht.2⟩ ⟨(conjugateG_grid_lt hθ₀).2.2.2.2.1.le, le_rfl⟩ ht.2)

/-- For $\cosh\theta_0 = 3/\sqrt{2}$, `conjugateFactorG θ₀` vanishes at
$2\pi / \sqrt{\cosh(2\theta_0)}$. -/
theorem conjugateFactorG_two_pi_div_normalParamM_of_eq_three_div_sqrt_two {θ₀ : ℝ}
    (hθ : Real.cosh θ₀ = 3 / √2) :
    conjugateFactorG θ₀ (2 * Real.pi / normalParamM θ₀) = 0 := by
  have heq : 3 * Real.pi / (2 * Real.cosh θ₀) = 2 * Real.pi / normalParamM θ₀ :=
    (three_pi_div_two_cosh_eq_iff θ₀).mpr hθ
  have hc : 0 < Real.cosh θ₀ := Real.cosh_pos θ₀
  have hm : 0 < normalParamM θ₀ := normalParamM_pos θ₀
  rw [conjugateFactorG_def,
    show 2 * Real.pi / normalParamM θ₀ / 2 * normalParamM θ₀ = Real.pi by field_simp [hm.ne'],
     ← heq,
    show 3 * Real.pi / (2 * Real.cosh θ₀) * Real.cosh θ₀ = 3 * Real.pi / 2 by field_simp [hc.ne'],
    cos_three_pi_div_two, Real.sin_pi]
  ring

/-- For $\cosh\theta_0 = 3/\sqrt{2}$, `conjugateFactorG θ₀` is strictly positive on
$[0, 2\pi / \sqrt{\cosh(2\theta_0)})$. -/
theorem conjugateFactorG_pos_of_eq_three_div_sqrt_two {θ₀ t : ℝ} (hθ : Real.cosh θ₀ = 3 / √2)
    (ht : t ∈ Set.Ico 0 (2 * Real.pi / normalParamM θ₀)) :
    0 < conjugateFactorG θ₀ t := by
  have h1 : 1 < Real.cosh θ₀ := by linarith [three_div_sqrt_two_gt_one]
  have hθ₀ : θ₀ ≠ 0 := Real.one_lt_cosh.mp h1
  by_cases hle : t ≤ Real.pi / Real.cosh θ₀
  · exact conjugateFactorG_pos_of_mem_Icc_pi_div_cosh hθ₀ ⟨ht.1, hle⟩
  push Not at hle
  have heq : 3 * Real.pi / (2 * Real.cosh θ₀) = 2 * Real.pi / normalParamM θ₀ :=
    (three_pi_div_two_cosh_eq_iff θ₀).mpr hθ
  have hanti := strictAntiOn_conjugateFactorG_right hθ₀
  rw [heq, min_self] at hanti
  have hlt := hanti ⟨hle.le, ht.2.le⟩ ⟨(conjugateG_grid_lt hθ₀).2.2.2.2.1.le, le_rfl⟩ ht.2
  rwa [conjugateFactorG_two_pi_div_normalParamM_of_eq_three_div_sqrt_two hθ] at hlt

/-- For $1 < \cosh\theta_0 < 3/\sqrt{2}$, `conjugateFactorG θ₀` is strictly negative on
$[3\pi / (2\cosh\theta_0), 2\pi / \sqrt{\cosh(2\theta_0)}]$. -/
theorem conjugateFactorG_neg_of_lt_three_div_sqrt_two {θ₀ t : ℝ} (h1 : 1 < Real.cosh θ₀)
    (h2 : Real.cosh θ₀ < 3 / √2)
    (ht : t ∈ Set.Icc (3 * Real.pi / (2 * Real.cosh θ₀)) (2 * Real.pi / normalParamM θ₀)) :
    conjugateFactorG θ₀ t < 0 := by
  have hθ₀ : θ₀ ≠ 0 := Real.one_lt_cosh.mp h1
  set c := Real.cosh θ₀; set m := normalParamM θ₀
  have hc : 0 < c := Real.cosh_pos θ₀; have hm : 0 < m := normalParamM_pos θ₀
  have hcm : c < m := cosh_lt_normalParamM hθ₀
  have hlt_int : 3 * Real.pi / (2 * c) < 2 * Real.pi / m :=
    (three_pi_div_two_cosh_lt_iff θ₀).mpr h2
  have htc_ge : 3 * Real.pi / 2 ≤ t * c := by
    have := mul_le_mul_of_nonneg_right ht.1 hc.le
    rwa [show 3 * Real.pi / (2 * c) * c = 3 * Real.pi / 2 by field_simp [hc.ne']] at this
  have htc_lt : t * c < 2 * Real.pi := by
    have hle : t * c ≤ 2 * Real.pi / m * c := mul_le_mul_of_nonneg_right ht.2 hc.le
    have hlt : 2 * Real.pi / m * c < 2 * Real.pi := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hm]; nlinarith [Real.pi_pos]
    linarith
  have htm_gt : Real.pi / 2 < t / 2 * m := by
    have hgrid : Real.pi / m < t :=
      lt_of_lt_of_le (lt_trans (conjugateG_grid_lt hθ₀).2.2.2.1 (by
        rw [div_lt_div_iff₀ hc (by positivity)]; nlinarith [Real.pi_pos])) ht.1
    have := (div_lt_iff₀ hm).mp hgrid; linarith
  have htm_le : t / 2 * m ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_right ht.2 hm.le
    rw [div_mul_cancel₀ _ hm.ne'] at this; linarith
  have hsin1 : Real.sin (t * c) < 0 :=
    sin_neg_of_pi_lt_of_lt_two_pi (by linarith [Real.pi_pos]) htc_lt
  have hcos2 : Real.cos (t / 2 * m) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt htm_gt (by linarith [Real.pi_pos])
  rw [conjugateFactorG_def]
  rcases eq_or_lt_of_le htc_ge with htc_eq | htc_gt
  · have htm_lt : t / 2 * m < Real.pi := by
      have ht_lt : t < 2 * Real.pi / m := by
        have ht_eq : t = 3 * Real.pi / (2 * c) := by
          apply mul_right_cancel₀ hc.ne'
          rw [← htc_eq, show 3 * Real.pi / (2 * c) * c = 3 * Real.pi / 2 by field_simp [hc.ne']]
        rwa [ht_eq]
      have := (lt_div_iff₀ hm).mp ht_lt; linarith
    have hsin2 : 0 < Real.sin (t / 2 * m) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) htm_lt
    rw [show t * Real.cosh θ₀ = 3 * Real.pi / 2 from htc_eq.symm,
      cos_three_pi_div_two, mul_zero, zero_mul, zero_add]
    have hsin_3 : Real.sin (3 * Real.pi / 2) < 0 := by
      rw [htc_eq]; exact hsin1
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hsin_3) hsin2
  · have hcos1 : 0 < Real.cos (t * c) :=
      cos_pos_of_three_pi_div_two_lt_of_lt_two_pi htc_gt htc_lt
    have hsin2_nn : 0 ≤ Real.sin (t / 2 * m) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) htm_le
    have ht1 : m * Real.cos (t * c) * Real.cos (t / 2 * m) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hm hcos1) hcos2
    have ht2 : c * Real.sin (t * c) * Real.sin (t / 2 * m) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg hc hsin1).le hsin2_nn
    linarith

/-- For $1 < \cosh\theta_0 < 3/\sqrt{2}$, `conjugateFactorG θ₀` has a unique root on
$[0, 2\pi / \sqrt{\cosh(2\theta_0)}]$. -/
theorem existsUnique_conjugateFactorG_zero {θ₀ : ℝ} (h1 : 1 < Real.cosh θ₀)
    (h2 : Real.cosh θ₀ < 3 / √2) :
    ∃! t : ℝ, t ∈ Set.Icc 0 (2 * Real.pi / normalParamM θ₀) ∧ conjugateFactorG θ₀ t = 0 := by
  have hθ₀ : θ₀ ≠ 0 := Real.one_lt_cosh.mp h1
  set c := Real.cosh θ₀; set m := normalParamM θ₀
  have hc : 0 < c := Real.cosh_pos θ₀
  let a := Real.pi / c
  let b := 3 * Real.pi / (2 * c)
  have hab_lt : a < b := by
    dsimp [a, b]; rw [div_lt_div_iff₀ hc (by positivity)]; nlinarith [Real.pi_pos]
  have hb_lt : b < 2 * Real.pi / m := (three_pi_div_two_cosh_lt_iff θ₀).mpr h2
  have hga : 0 < conjugateFactorG θ₀ a :=
    conjugateFactorG_pos_of_mem_Icc_pi_div_cosh hθ₀ ⟨by positivity, le_rfl⟩
  have hgb : conjugateFactorG θ₀ b < 0 :=
    conjugateFactorG_neg_of_lt_three_div_sqrt_two h1 h2 ⟨le_rfl, hb_lt.le⟩
  have hcont : Continuous (conjugateFactorG θ₀) := by
    rw [funext (conjugateFactorG_def θ₀)]; fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (conjugateFactorG θ₀ b) (conjugateFactorG θ₀ a) :=
    ⟨hgb.le, hga.le⟩
  rcases intermediate_value_Icc' hab_lt.le hcont.continuousOn h0_mem with ⟨t₀, ht₀_Icc, ht₀_zero⟩
  have ht₀_gt : a < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h ↦ by linarith [h ▸ ht₀_zero]
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_Icc.2 fun h ↦ by linarith [h ▸ ht₀_zero]
  have hanti := strictAntiOn_conjugateFactorG_right hθ₀
  rw [min_eq_left hb_lt.le] at hanti
  refine ⟨t₀, ⟨⟨by linarith [div_pos Real.pi_pos hc], (lt_trans ht₀_lt hb_lt).le⟩, ht₀_zero⟩,
    fun t ⟨ht_Icc, ht_zero⟩ ↦ ?_⟩
  have ht_gt : a < t := by
    by_contra hle
    exact (conjugateFactorG_pos_of_mem_Icc_pi_div_cosh hθ₀ ⟨ht_Icc.1, not_lt.mp hle⟩).ne' ht_zero
  have ht_lt : t < b := by
    by_contra hge
    exact (conjugateFactorG_neg_of_lt_three_div_sqrt_two h1 h2 ⟨not_lt.mp hge, ht_Icc.2⟩).ne
      ht_zero
  exact hanti.injOn ⟨ht_gt.le, ht_lt.le⟩ ht₀_Icc (ht_zero.trans ht₀_zero.symm)

/-- Unique root of `conjugateFactorG θ₀` in $[0, 2\pi / \sqrt{\cosh(2\theta_0)}]$ when
$1 < \cosh\theta_0 < 3/\sqrt{2}$ (defaulting to $2\pi / \sqrt{\cosh(2\theta_0)}$ otherwise). -/
def firstRootG (θ₀ : ℝ) : ℝ :=
  if h : 1 < Real.cosh θ₀ ∧ Real.cosh θ₀ < 3 / √2 then
    Classical.choose (existsUnique_conjugateFactorG_zero h.1 h.2).exists
  else
    2 * Real.pi / normalParamM θ₀

/-- Definitional unfolding of `firstRootG`. -/
theorem firstRootG_def (θ₀ : ℝ) :
    firstRootG θ₀ =
      if h : 1 < Real.cosh θ₀ ∧ Real.cosh θ₀ < 3 / √2 then
        Classical.choose (existsUnique_conjugateFactorG_zero h.1 h.2).exists
      else
        2 * Real.pi / normalParamM θ₀ := by
  rw [firstRootG]

/-- Zero property of `firstRootG θ₀` when $1 < \cosh\theta_0 < 3/\sqrt{2}$. -/
theorem conjugateFactorG_firstRootG {θ₀ : ℝ} (h1 : 1 < Real.cosh θ₀)
    (h2 : Real.cosh θ₀ < 3 / √2) :
    conjugateFactorG θ₀ (firstRootG θ₀) = 0 := by
  rw [firstRootG_def]; simp only [h1, h2, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_conjugateFactorG_zero h1 h2).exists).2

/-- `firstRootG θ₀` lies in $(\pi / \cosh\theta_0, 3\pi / (2\cosh\theta_0))$ when
$1 < \cosh\theta_0 < 3/\sqrt{2}$. -/
theorem firstRootG_mem_Ioo {θ₀ : ℝ} (h1 : 1 < Real.cosh θ₀) (h2 : Real.cosh θ₀ < 3 / √2) :
    firstRootG θ₀ ∈ Set.Ioo (Real.pi / Real.cosh θ₀) (3 * Real.pi / (2 * Real.cosh θ₀)) := by
  have hθ₀ : θ₀ ≠ 0 := Real.one_lt_cosh.mp h1
  have hspec : firstRootG θ₀ ∈ Set.Icc 0 (2 * Real.pi / normalParamM θ₀) ∧
      conjugateFactorG θ₀ (firstRootG θ₀) = 0 := by
    rw [firstRootG_def]; simp only [h1, h2, and_self, ↓reduceDIte]
    exact Classical.choose_spec (existsUnique_conjugateFactorG_zero h1 h2).exists
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact (conjugateFactorG_pos_of_mem_Icc_pi_div_cosh hθ₀ ⟨hspec.1.1, not_lt.mp hle⟩).ne' hspec.2
  · by_contra hge
    exact (conjugateFactorG_neg_of_lt_three_div_sqrt_two h1 h2 ⟨not_lt.mp hge, hspec.1.2⟩).ne
      hspec.2

/-- Strict positivity of `firstRootG θ₀` when $1 < \cosh\theta_0 < 3/\sqrt{2}$. -/
theorem firstRootG_pos {θ₀ : ℝ} (h1 : 1 < Real.cosh θ₀) (h2 : Real.cosh θ₀ < 3 / √2) :
    0 < firstRootG θ₀ :=
  lt_trans (div_pos Real.pi_pos (Real.cosh_pos θ₀)) (firstRootG_mem_Ioo h1 h2).1

/-- `conjugateFactorG θ₀` is strictly positive on $[0, \mathrm{firstRootG}(\theta_0))$ when
$1 < \cosh\theta_0 < 3/\sqrt{2}$. -/
theorem conjugateFactorG_pos_of_mem_Ico_firstRootG {θ₀ t : ℝ} (h1 : 1 < Real.cosh θ₀)
    (h2 : Real.cosh θ₀ < 3 / √2) (ht : t ∈ Set.Ico 0 (firstRootG θ₀)) :
    0 < conjugateFactorG θ₀ t := by
  have hθ₀ : θ₀ ≠ 0 := Real.one_lt_cosh.mp h1
  by_cases hle : t ≤ Real.pi / Real.cosh θ₀
  · exact conjugateFactorG_pos_of_mem_Icc_pi_div_cosh hθ₀ ⟨ht.1, hle⟩
  push Not at hle
  have hmem := firstRootG_mem_Ioo h1 h2
  have hb_lt : 3 * Real.pi / (2 * Real.cosh θ₀) < 2 * Real.pi / normalParamM θ₀ :=
    (three_pi_div_two_cosh_lt_iff θ₀).mpr h2
  have hanti := strictAntiOn_conjugateFactorG_right hθ₀
  rw [min_eq_left hb_lt.le] at hanti
  have hlt := hanti ⟨hle.le, (lt_trans ht.2 hmem.2).le⟩ ⟨hmem.1.le, hmem.2.le⟩ ht.2
  rwa [conjugateFactorG_firstRootG h1 h2] at hlt

/-! ### 3. Chart-Critical Times, Sharp Intrinsic First Conjugate Time, and Counterexample -/

private theorem det_normalExpChartJacobian_eq_zero_iff {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) (t φ₀ : ℝ) :
    (normalExpChartJacobian t θ₀ φ₀).det = 0 ↔
      Real.sin (t / 2 * normalParamM θ₀) = 0 ∨
        conjugateFactorF θ₀ t = 0 ∨ conjugateFactorG θ₀ t = 0 := by
  rw [det_normalExpChartJacobian]
  have hc_ne : Real.sinh θ₀ / (2 * Real.cosh (2 * θ₀) ^ 2 * normalParamM θ₀) ≠ 0 :=
    div_ne_zero (Real.sinh_ne_zero.mpr hθ₀)
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (Real.cosh_pos _).ne'))
        (normalParamM_ne_zero θ₀))
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · rcases mul_eq_zero.mp hz with hfg | hg
    · rcases mul_eq_zero.mp hfg with hs | hf
      · exact Or.inl ((mul_eq_zero.mp hs).resolve_right hc_ne)
      · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hg)
  · rcases h with hs | hf | hg <;> [rw [hs]; rw [hf]; rw [hg]] <;> ring

/-- For $\cosh\theta_0 \ge 3/\sqrt{2}$, the least positive zero of
`(normalExpChartJacobian t θ₀ φ₀).det` is `firstConjugateTimeF θ₀`. -/
theorem isLeast_chartCritical_of_three_div_sqrt_two_le {θ₀ : ℝ} (hθ : 3 / √2 ≤ Real.cosh θ₀)
    (φ₀ : ℝ) :
    IsLeast {t : ℝ | 0 < t ∧ (normalExpChartJacobian t θ₀ φ₀).det = 0}
      (firstConjugateTimeF θ₀) := by
  have hθ₀ : θ₀ ≠ 0 := Real.one_lt_cosh.mp (lt_of_lt_of_le three_div_sqrt_two_gt_one hθ)
  refine ⟨⟨firstConjugateTimeF_pos hθ₀,
    (det_normalExpChartJacobian_eq_zero_iff hθ₀ _ φ₀).mpr
      (Or.inr (Or.inl (conjugateFactorF_firstConjugateTimeF hθ₀)))⟩, fun t ⟨ht0, hdet⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have ht_2pi : t < 2 * Real.pi / normalParamM θ₀ :=
    lt_trans hlt (firstConjugateTimeF_lt_two_pi_div_normalParamM hθ₀)
  have hsin : 0 < Real.sin (t / 2 * normalParamM θ₀) := sin_pos_half_mul_normalParamM ht0 ht_2pi
  have hf : 0 < conjugateFactorF θ₀ t :=
    conjugateFactorF_pos_of_mem_Ioo_firstConjugateTimeF hθ₀ ⟨ht0, hlt⟩
  have hg : 0 < conjugateFactorG θ₀ t := by
    rcases eq_or_lt_of_le hθ with heq | hgt
    · exact conjugateFactorG_pos_of_eq_three_div_sqrt_two heq.symm ⟨ht0.le, ht_2pi⟩
    · exact conjugateFactorG_pos_of_three_div_sqrt_two_lt hgt ⟨ht0.le, ht_2pi.le⟩
  rcases (det_normalExpChartJacobian_eq_zero_iff hθ₀ t φ₀).mp hdet with hs0 | hf0 | hg0
  · exact hsin.ne' hs0
  · exact hf.ne' hf0
  · exact hg.ne' hg0

/-- For $1 < \cosh\theta_0 < 3/\sqrt{2}$, the least positive zero of
`(normalExpChartJacobian t θ₀ φ₀).det` is `min (firstConjugateTimeF θ₀) (firstRootG θ₀)`. -/
theorem isLeast_chartCritical_of_lt_three_div_sqrt_two {θ₀ : ℝ} (h1 : 1 < Real.cosh θ₀)
    (h2 : Real.cosh θ₀ < 3 / √2) (φ₀ : ℝ) :
    IsLeast {t : ℝ | 0 < t ∧ (normalExpChartJacobian t θ₀ φ₀).det = 0}
      (min (firstConjugateTimeF θ₀) (firstRootG θ₀)) := by
  have hθ₀ : θ₀ ≠ 0 := Real.one_lt_cosh.mp h1
  refine ⟨⟨lt_min (firstConjugateTimeF_pos hθ₀) (firstRootG_pos h1 h2), ?_⟩,
    fun t ⟨ht0, hdet⟩ ↦ ?_⟩
  · rcases min_choice (firstConjugateTimeF θ₀) (firstRootG θ₀) with hmin | hmin <;> rw [hmin]
    · exact (det_normalExpChartJacobian_eq_zero_iff hθ₀ _ φ₀).mpr
        (Or.inr (Or.inl (conjugateFactorF_firstConjugateTimeF hθ₀)))
    · exact (det_normalExpChartJacobian_eq_zero_iff hθ₀ _ φ₀).mpr
        (Or.inr (Or.inr (conjugateFactorG_firstRootG h1 h2)))
  · by_contra hlt; push Not at hlt
    have hlt_f : t < firstConjugateTimeF θ₀ := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt_g : t < firstRootG θ₀ := lt_of_lt_of_le hlt (min_le_right _ _)
    have ht_2pi : t < 2 * Real.pi / normalParamM θ₀ :=
      lt_trans hlt_f (firstConjugateTimeF_lt_two_pi_div_normalParamM hθ₀)
    have hsin : 0 < Real.sin (t / 2 * normalParamM θ₀) := sin_pos_half_mul_normalParamM ht0 ht_2pi
    have hf : 0 < conjugateFactorF θ₀ t :=
      conjugateFactorF_pos_of_mem_Ioo_firstConjugateTimeF hθ₀ ⟨ht0, hlt_f⟩
    have hg : 0 < conjugateFactorG θ₀ t :=
      conjugateFactorG_pos_of_mem_Ico_firstRootG h1 h2 ⟨ht0.le, hlt_g⟩
    rcases (det_normalExpChartJacobian_eq_zero_iff hθ₀ t φ₀).mp hdet with hs0 | hf0 | hg0
    · exact hsin.ne' hs0
    · exact hf.ne' hf0
    · exact hg.ne' hg0

/-- Sharp intrinsic first-conjugate-time theorem on `SU2`: for every $\theta_0 \ne 0$ and every
$\varphi_0 \in \mathbb{R}$, the least positive time `t` satisfying `IsConjugateTime θ₀ φ₀ t` is
`firstConjugateTimeF θ₀` (regardless of whether $\cosh\theta_0 \ge 3/\sqrt{2}$ or
$1 < \cosh\theta_0 < 3/\sqrt{2}$). -/
theorem isLeast_conjugateTime_eq_firstConjugateTimeF {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) (φ₀ : ℝ) :
    IsLeast {t : ℝ | 0 < t ∧ IsConjugateTime θ₀ φ₀ t} (firstConjugateTimeF θ₀) := by
  refine ⟨⟨firstConjugateTimeF_pos hθ₀,
    (isConjugateTime_iff hθ₀ φ₀ _).mpr (Or.inr (conjugateFactorF_firstConjugateTimeF hθ₀))⟩,
    fun t ⟨ht0, hconj⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have ht_2pi : t < 2 * Real.pi / normalParamM θ₀ :=
    lt_trans hlt (firstConjugateTimeF_lt_two_pi_div_normalParamM hθ₀)
  rcases (isConjugateTime_iff hθ₀ φ₀ t).mp hconj with hs0 | hf0
  · exact (sin_pos_half_mul_normalParamM ht0 ht_2pi).ne' hs0
  · exact (conjugateFactorF_pos_of_mem_Ioo_firstConjugateTimeF hθ₀ ⟨ht0, hlt⟩).ne' hf0

/-- At $\theta_0 = 0$, the set of positive conjugate times has no least element (since every
$t > 0$ is conjugate along $\theta_0 = 0$). -/
theorem not_exists_isLeast_conjugateTime_zero_theta (φ₀ : ℝ) :
    ¬ ∃ t₀ : ℝ, IsLeast {t : ℝ | 0 < t ∧ IsConjugateTime 0 φ₀ t} t₀ := by
  rintro ⟨t₀, ⟨ht₀_pos, _⟩, hlow⟩
  have hmem : t₀ / 2 ∈ {t : ℝ | 0 < t ∧ IsConjugateTime 0 φ₀ t} :=
    ⟨half_pos ht₀_pos, isConjugateTime_zero_theta φ₀ (t₀ / 2)⟩
  linarith [hlow hmem]

/-- Genuine-carrier counterexample separating equator chart roots from intrinsic conjugate times on
`SU2`: at $\theta_0 = \mathrm{arcosh}(4901 / 4801)$, the equator root `t_g = firstRootG θ₀`
strictly precedes `firstConjugateTimeF θ₀` and is the least positive zero of
`(normalExpChartJacobian t θ₀ 0).det`, yet `normalExpSU2` is a local smooth diffeomorphism at
`![t_g, θ₀, 0]` (`¬ IsConjugateTime θ₀ 0 t_g`). -/
theorem exists_chart_root_not_isConjugateTime :
    ∃ θ₀ t_g : ℝ,
      1 < Real.cosh θ₀ ∧ Real.cosh θ₀ < 3 / √2 ∧
      0 < t_g ∧ t_g < firstConjugateTimeF θ₀ ∧
      conjugateFactorG θ₀ t_g = 0 ∧
      IsLeast {t : ℝ | 0 < t ∧ (normalExpChartJacobian t θ₀ 0).det = 0} t_g ∧
      ¬ IsConjugateTime θ₀ 0 t_g ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ normalExpSU2 ![t_g, θ₀, 0] := by
  let c : ℝ := 4901 / 4801
  let θ₀ : ℝ := Real.arcosh c
  have hc_ge : 1 ≤ c := by dsimp [c]; norm_num
  have hcosh : Real.cosh θ₀ = c := Real.cosh_arcosh hc_ge
  have h1 : 1 < Real.cosh θ₀ := by rw [hcosh]; dsimp [c]; norm_num
  have h2 : Real.cosh θ₀ < 3 / √2 := by
    rw [hcosh]
    have hrt : 0 < (√2 : ℝ) := Real.sqrt_pos.mpr zero_lt_two
    rw [lt_div_iff₀ hrt]
    have hsq : (c * √2) ^ 2 < 9 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; dsimp [c]; norm_num
    nlinarith [show 0 < c * √2 by dsimp [c]; positivity]
  have hθ₀ : θ₀ ≠ 0 := Real.one_lt_cosh.mp h1
  have hm_eq : normalParamM θ₀ = 4999 / 4801 := by
    have hm_pos : 0 < normalParamM θ₀ := normalParamM_pos θ₀
    have hsq : normalParamM θ₀ ^ 2 = (4999 / 4801 : ℝ) ^ 2 := by
      rw [normalParamM_sq_eq_two_mul_cosh_sq_sub_one, hcosh]; dsimp [c]; norm_num
    nlinarith
  have hsinh_sq : Real.sinh θ₀ ^ 2 = 970200 / 4801 ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq θ₀
    rw [hcosh] at h; dsimp [c] at h; linarith
  let t_g := firstRootG θ₀
  let t_s := 3 * Real.pi / (2 * Real.cosh θ₀)
  have htg_pos : 0 < t_g := firstRootG_pos h1 h2
  have htg_lt_ts : t_g < t_s := (firstRootG_mem_Ioo h1 h2).2
  have hts_lt_2pi : t_s < 2 * Real.pi / normalParamM θ₀ :=
    (three_pi_div_two_cosh_lt_iff θ₀).mpr h2
  have hf_ts_pos : 0 < conjugateFactorF θ₀ t_s := by
    rw [conjugateFactorF_def]
    have hang : t_s / 2 * normalParamM θ₀ = 14997 / 19604 * Real.pi := by
      dsimp [t_s]; rw [hcosh, hm_eq]; dsimp [c]; ring
    have hsin_gt : 1 / 2 < Real.sin (t_s / 2 * normalParamM θ₀) := by
      rw [hang, ← Real.sin_pi_sub,
        show Real.pi - 14997 / 19604 * Real.pi = 4607 / 19604 * Real.pi by ring,
        ← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
    have hA_nn : 0 ≤ normalParamM θ₀ * Real.sinh θ₀ ^ 2 * t_s := by
      dsimp [t_s]; rw [hcosh, hm_eq, hsinh_sq]; dsimp [c]; positivity
    have hA_lt : normalParamM θ₀ * Real.sinh θ₀ ^ 2 * t_s < 1 / 2 := by
      dsimp [t_s]; rw [hcosh, hm_eq, hsinh_sq]; dsimp [c]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hfac : 0 < (4999 / 4801 : ℝ) * (970200 / 4801 ^ 2) := by norm_num
      have hdiv_lt : 3 * Real.pi / (2 * (4901 / 4801)) < 3 * 4 / (2 * (4901 / 4801)) :=
        div_lt_div_of_pos_right (by linarith) (by norm_num)
      have hbound : (4999 / 4801 : ℝ) * (970200 / 4801 ^ 2) *
          (3 * Real.pi / (2 * (4901 / 4801))) <
          (4999 / 4801 : ℝ) * (970200 / 4801 ^ 2) * (3 * 4 / (2 * (4901 / 4801))) :=
        mul_lt_mul_of_pos_left hdiv_lt hfac
      have hrat : (4999 / 4801 : ℝ) * (970200 / 4801 ^ 2) *
          (3 * 4 / (2 * (4901 / 4801))) < 1 / 2 := by norm_num
      linarith
    have hcos_ge : -(normalParamM θ₀ * Real.sinh θ₀ ^ 2 * t_s) ≤
        normalParamM θ₀ * Real.sinh θ₀ ^ 2 * t_s * Real.cos (t_s / 2 * normalParamM θ₀) := by
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (t_s / 2 * normalParamM θ₀)) hA_nn
      linarith
    linarith
  have hts_lt_tf : t_s < firstConjugateTimeF θ₀ := by
    by_contra hle; push Not at hle
    have hmem := firstConjugateTimeF_mem_Ioo hθ₀
    have hant := (strictAntiOn_conjugateFactorF θ₀).antitoneOn
      ⟨hmem.1.le, hmem.2.le⟩ ⟨(lt_of_lt_of_le hmem.1 hle).le, hts_lt_2pi.le⟩ hle
    rw [conjugateFactorF_firstConjugateTimeF hθ₀] at hant
    linarith
  have htg_lt_tf : t_g < firstConjugateTimeF θ₀ := lt_trans htg_lt_ts hts_lt_tf
  have hleast_chart : IsLeast {t : ℝ | 0 < t ∧ (normalExpChartJacobian t θ₀ 0).det = 0} t_g := by
    have h := isLeast_chartCritical_of_lt_three_div_sqrt_two h1 h2 0
    rwa [min_eq_right htg_lt_tf.le] at h
  have hnot_conj : ¬ IsConjugateTime θ₀ 0 t_g := fun hconj ↦ by
    have hle := (isLeast_conjugateTime_eq_firstConjugateTimeF hθ₀ 0).2 ⟨htg_pos, hconj⟩
    linarith
  have hdiffeo :
      IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ normalExpSU2 ![t_g, θ₀, 0] := by
    rwa [isConjugateTime_iff_not_isLocalDiffeomorphAt, not_not] at hnot_conj
  exact ⟨θ₀, t_g, h1, h2, htg_pos, htg_lt_tf, conjugateFactorG_firstRootG h1 h2,
    hleast_chart, hnot_conj, hdiffeo⟩

end Papers.arxiv_2607_11592

end
