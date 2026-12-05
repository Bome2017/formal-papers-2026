module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, Masakiyo Miyazawa,
   Yutaka Sakuma, "Diffusion limit for the stationary distribution of a history-dependent
   two-level M/M/1 queue", arXiv:2601.02705, https://arxiv.org/abs/2601.02705. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Scheffe
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Density

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diffusion Limit Density, Component Laplace Integrals, and First Moment

This module formalizes under standard Lean axioms the limiting probability density function
$f = f_{1,1} + f_{2,1} + f_{1,2} + f_{2,2}$ of the diffusion-scaled stationary queue length
for the history-dependent two-level $M/M/1$ queue (`arXiv:2601.02705`), together with its
component moment-generating integrals $\varphi_{i,j}(\theta)$, limiting Borel probability
measure $\nu$, and closed-form mean $\int_0^\infty x \, \nu(dx)$.

## Main declarations

- `Papers.arxiv_2601_02705.limitC0`, `limitC0Den`, `limitC0_den_pos`, `limitC0_pos`:
  normalization constant $C_0$ and strict positivity under $\widetilde{\ell}_d > 0$,
  $\widetilde{\ell}_d < \widetilde{\ell}_u$, $b_2 < 0$, and $\widetilde{\rho}_{12} > 0$.
- `Papers.arxiv_2601_02705.f11`, `f21`, `f12`, `f22`, `limitDensity`:
  piecewise limiting density components on $[0, \widetilde{\ell}_d)$,
  $[\widetilde{\ell}_d, \widetilde{\ell}_u]$, and $(\widetilde{\ell}_u, \infty)$, with
  pointwise nonnegativity and measurability.
- `Papers.arxiv_2601_02705.limitComponentPhi11`, `limitComponentPhi21`,
  `limitComponentPhi12`, `limitComponentPhi22`, `limitTotalPhi`:
  exponential integrals $\varphi_{i,j}(\theta) = \int_{\mathbb{R}} e^{\theta x} f_{i,j}(x)\,dx$,
  integrability for all $\theta \in \mathbb{R}$ (on bounded intervals) and $\theta < -b_2$ (on
  $(\widetilde{\ell}_u, \infty)$), closed-form evaluations, and unit total mass
  `integral_limitDensity_eq_one`.
- `Papers.arxiv_2601_02705.limitCompMeasure11`, `limitCompMeasure21`,
  `limitCompMeasure12`, `limitCompMeasure22`, `limitMeasure`, `limitNu`:
  canonical Lebesgue-density measures on $\mathbb{R}$, `ProbabilityMeasure ℝ` packaging,
  `HasPDF` witness, and `mgf id (limitNu ...) θ` evaluation.
- `Papers.arxiv_2601_02705.integrable_id_limitNu`, `integral_id_limitNu_eq_closed`:
  first-moment integrability and closed-form mean $\int_0^\infty x \, \nu(dx)$ for both
  $b_1 \neq 0$ and $b_1 = 0$.

## Source correspondence

* `main_all_2026_1_6_arxiv.tex` (`arXiv:2601.02705v1`):
  - Section 3 (main diffusion limit density components and normalization constant $C_0$).
  - Section 4 (component Laplace transforms $\varphi_{i,j}(\theta)$ and limiting measures
    $\nu_{i,j}$).
  - Appendix B (direct integral computation of $\varphi_{2,1}(\theta)$).
  - Section 5 (closed-form expression for $\int_0^\infty x \, \nu(dx)$).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Interval Topology

namespace Papers.arxiv_2601_02705

private lemma ite_ne_left {α : Type*} {b : ℝ} (hb : b ≠ 0) (x y : α) :
    (if b ≠ 0 then x else y) = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hb h

private lemma ite_ne_right {α : Type*} {b : ℝ} (hb : b = 0) (x y : α) :
    (if b ≠ 0 then x else y) = y :=
  ite_eq_right_iff.mpr fun h ↦ absurd hb h

/-! ### 1. Normalization constant `limitC0` -/

/-- Denominator appearing in the normalization constant $C_0$ of the limiting diffusion density,
split into the cases $b_1 \neq 0$ and $b_1 = 0$. -/
def limitC0Den (ld lu b1 b2 r12 : ℝ) : ℝ :=
  if b1 ≠ 0 then
    1 - Real.exp (b1 * (lu - ld)) + b1 * (lu - ld) * Real.exp (b1 * lu) -
      (b1 ^ 2 / b2) * (lu - ld) * r12 * Real.exp (b1 * lu)
  else (lu + ld) / 2 - r12 / b2

/-- Unfolding lemma for `limitC0Den`. -/
lemma limitC0Den_def (ld lu b1 b2 r12 : ℝ) :
    limitC0Den ld lu b1 b2 r12 =
      if b1 ≠ 0 then
        1 - Real.exp (b1 * (lu - ld)) + b1 * (lu - ld) * Real.exp (b1 * lu) -
          (b1 ^ 2 / b2) * (lu - ld) * r12 * Real.exp (b1 * lu)
      else (lu + ld) / 2 - r12 / b2 := rfl

/-- Evaluation of `limitC0Den` when $b_1 \neq 0$. -/
lemma limitC0Den_of_ne_zero {ld lu b1 b2 r12 : ℝ} (hb1 : b1 ≠ 0) :
    limitC0Den ld lu b1 b2 r12 =
      1 - Real.exp (b1 * (lu - ld)) + b1 * (lu - ld) * Real.exp (b1 * lu) -
        (b1 ^ 2 / b2) * (lu - ld) * r12 * Real.exp (b1 * lu) := ite_ne_left hb1 _ _

/-- Evaluation of `limitC0Den` when $b_1 = 0$. -/
lemma limitC0Den_of_zero {ld lu b1 b2 r12 : ℝ} (hb1 : b1 = 0) :
    limitC0Den ld lu b1 b2 r12 = (lu + ld) / 2 - r12 / b2 := ite_ne_right hb1 _ _

/-- Normalization constant $C_0$ for the limiting diffusion density. -/
def limitC0 (ld lu b1 b2 r12 : ℝ) : ℝ :=
  if b1 ≠ 0 then
    (1 - Real.exp (b1 * (lu - ld)) + b1 * (lu - ld) * Real.exp (b1 * lu) -
      (b1 ^ 2 / b2) * (lu - ld) * r12 * Real.exp (b1 * lu))⁻¹
  else ((lu + ld) / 2 - r12 / b2)⁻¹

/-- Unfolding lemma for `limitC0`. -/
lemma limitC0_def (ld lu b1 b2 r12 : ℝ) :
    limitC0 ld lu b1 b2 r12 =
      if b1 ≠ 0 then
        (1 - Real.exp (b1 * (lu - ld)) + b1 * (lu - ld) * Real.exp (b1 * lu) -
          (b1 ^ 2 / b2) * (lu - ld) * r12 * Real.exp (b1 * lu))⁻¹
      else ((lu + ld) / 2 - r12 / b2)⁻¹ := rfl

/-- `limitC0` is the reciprocal of `limitC0Den`. -/
lemma limitC0_eq_inv_den (ld lu b1 b2 r12 : ℝ) :
    limitC0 ld lu b1 b2 r12 = (limitC0Den ld lu b1 b2 r12)⁻¹ := by
  by_cases hb1 : b1 = 0
  · rw [limitC0, limitC0Den, ite_ne_right hb1, ite_ne_right hb1]
  · rw [limitC0, limitC0Den, ite_ne_left hb1, ite_ne_left hb1]

/-- Evaluation of `limitC0` when $b_1 \neq 0$. -/
lemma limitC0_of_ne_zero {ld lu b1 b2 r12 : ℝ} (hb1 : b1 ≠ 0) :
    limitC0 ld lu b1 b2 r12 =
      (1 - Real.exp (b1 * (lu - ld)) + b1 * (lu - ld) * Real.exp (b1 * lu) -
        (b1 ^ 2 / b2) * (lu - ld) * r12 * Real.exp (b1 * lu))⁻¹ := ite_ne_left hb1 _ _

/-- Evaluation of `limitC0` when $b_1 = 0$. -/
lemma limitC0_of_zero {ld lu b1 b2 r12 : ℝ} (hb1 : b1 = 0) :
    limitC0 ld lu b1 b2 r12 = ((lu + ld) / 2 - r12 / b2)⁻¹ := ite_ne_right hb1 _ _

/-- Under $0 < \widetilde{\ell}_d < \widetilde{\ell}_u$, $b_2 < 0$, and
$\widetilde{\rho}_{12} > 0$, the denominator `limitC0Den` of $C_0$ is strictly positive. -/
theorem limitC0_den_pos {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    0 < limitC0Den ld lu b1 b2 r12 := by
  have hd : 0 < lu - ld := sub_pos.mpr hlu
  by_cases hb1 : b1 = 0
  · rw [limitC0Den_of_zero hb1]
    have h1 : 0 < (lu + ld) / 2 := by linarith
    have h2 : r12 / b2 < 0 := div_neg_of_pos_of_neg hr12 hb2
    linarith
  · rw [limitC0Den_of_ne_zero hb1]
    set y : ℝ := b1 * (lu - ld)
    have hy : y ≠ 0 := mul_ne_zero hb1 hd.ne'
    have hexp_lt : 1 - y < Real.exp (-y) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr hy); linarith
    have hcore : 0 < 1 - Real.exp y + y * Real.exp y := by
      have hmul := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos y)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
    have hcomp : y * Real.exp y < y * Real.exp (b1 * lu) := by
      rcases lt_or_gt_of_ne hb1 with hb1_neg | hb1_pos
      · have hlu_lt : b1 * lu < y := by dsimp [y]; nlinarith
        exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr hlu_lt)
          (mul_neg_of_neg_of_pos hb1_neg hd)
      · have hlu_gt : y < b1 * lu := by dsimp [y]; nlinarith
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlu_gt) (mul_pos hb1_pos hd)
    have htail : 0 < -((b1 ^ 2 / b2) * (lu - ld) * r12 * Real.exp (b1 * lu)) := by
      have hneg : (b1 ^ 2 / b2) * (lu - ld) * r12 * Real.exp (b1 * lu) < 0 :=
        mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (sq_pos_of_ne_zero hb1) hb2) hd) hr12)
          (Real.exp_pos _)
      linarith
    linarith

/-- Under $0 < \widetilde{\ell}_d < \widetilde{\ell}_u$, $b_2 < 0$, and
$\widetilde{\rho}_{12} > 0$, the normalization constant $C_0$ is strictly positive. -/
theorem limitC0_pos {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    0 < limitC0 ld lu b1 b2 r12 := by
  rw [limitC0_eq_inv_den]
  exact inv_pos.mpr (limitC0_den_pos hld hlu hb2 hr12)

/-- Product identity $C_0 \cdot \mathrm{limitC0Den} = 1$ under the standing assumptions. -/
lemma limitC0_mul_den {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    limitC0 ld lu b1 b2 r12 * limitC0Den ld lu b1 b2 r12 = 1 := by
  rw [limitC0_eq_inv_den]
  exact inv_mul_cancel₀ (limitC0_den_pos hld hlu hb2 hr12).ne'

/-! ### 2. Limiting density components `f11`, `f21`, `f12`, `f22`, and `limitDensity` -/

/-- Limiting density component $f_{1,1}(x)$ supported on $[0, \widetilde{\ell}_d)$. -/
def f11 (ld lu b1 b2 r12 x : ℝ) : ℝ :=
  (Set.Ico 0 ld).indicator
    (fun t ↦ limitC0 ld lu b1 b2 r12 *
      (if b1 ≠ 0 then b1 * (Real.exp (b1 * (lu - ld)) - 1) else 1) * Real.exp (b1 * t)) x

/-- Limiting density component $f_{2,1}(x)$ supported on $[\widetilde{\ell}_d, \widetilde{\ell}_u]$.
-/
def f21 (ld lu b1 b2 r12 x : ℝ) : ℝ :=
  (Set.Icc ld lu).indicator
    (fun t ↦ limitC0 ld lu b1 b2 r12 *
      (if b1 ≠ 0 then b1 * (Real.exp (b1 * lu) - Real.exp (b1 * t))
       else (lu - t) / (lu - ld))) x

/-- Limiting density component $f_{1,2}(x)$ supported on $[\widetilde{\ell}_d, \widetilde{\ell}_u]$.
-/
def f12 (ld lu b1 b2 r12 x : ℝ) : ℝ :=
  (Set.Icc ld lu).indicator
    (fun t ↦ (limitC0 ld lu b1 b2 r12 * r12 / b2) *
      (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
      (Real.exp (b2 * (t - ld)) - 1)) x

/-- Limiting density component $f_{2,2}(x)$ supported on $(\widetilde{\ell}_u, \infty)$. -/
def f22 (ld lu b1 b2 r12 x : ℝ) : ℝ :=
  (Set.Ioi lu).indicator
    (fun t ↦ (limitC0 ld lu b1 b2 r12 * r12 * (Real.exp (b2 * (lu - ld)) - 1) / b2) *
      (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
      Real.exp (b2 * (t - lu))) x

/-- Total limiting probability density $f = f_{1,1} + f_{2,1} + f_{1,2} + f_{2,2}$. -/
def limitDensity (ld lu b1 b2 r12 x : ℝ) : ℝ :=
  f11 ld lu b1 b2 r12 x + f21 ld lu b1 b2 r12 x +
    f12 ld lu b1 b2 r12 x + f22 ld lu b1 b2 r12 x

/-- Unfolding lemma for `limitDensity`. -/
lemma limitDensity_def (ld lu b1 b2 r12 x : ℝ) :
    limitDensity ld lu b1 b2 r12 x =
      f11 ld lu b1 b2 r12 x + f21 ld lu b1 b2 r12 x +
        f12 ld lu b1 b2 r12 x + f22 ld lu b1 b2 r12 x :=
  rfl

lemma f11_of_mem {ld lu b1 b2 r12 x : ℝ} (hx : x ∈ Set.Ico 0 ld) :
    f11 ld lu b1 b2 r12 x =
      limitC0 ld lu b1 b2 r12 *
        (if b1 ≠ 0 then b1 * (Real.exp (b1 * (lu - ld)) - 1) else 1) * Real.exp (b1 * x) :=
  Set.indicator_of_mem hx _

lemma f11_of_notMem {ld lu b1 b2 r12 x : ℝ} (hx : x ∉ Set.Ico 0 ld) :
    f11 ld lu b1 b2 r12 x = 0 := Set.indicator_of_notMem hx _

lemma f21_of_mem {ld lu b1 b2 r12 x : ℝ} (hx : x ∈ Set.Icc ld lu) :
    f21 ld lu b1 b2 r12 x =
      limitC0 ld lu b1 b2 r12 *
        (if b1 ≠ 0 then b1 * (Real.exp (b1 * lu) - Real.exp (b1 * x))
         else (lu - x) / (lu - ld)) := Set.indicator_of_mem hx _

lemma f21_of_notMem {ld lu b1 b2 r12 x : ℝ} (hx : x ∉ Set.Icc ld lu) :
    f21 ld lu b1 b2 r12 x = 0 := Set.indicator_of_notMem hx _

lemma f12_of_mem {ld lu b1 b2 r12 x : ℝ} (hx : x ∈ Set.Icc ld lu) :
    f12 ld lu b1 b2 r12 x =
      (limitC0 ld lu b1 b2 r12 * r12 / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        (Real.exp (b2 * (x - ld)) - 1) := Set.indicator_of_mem hx _

lemma f12_of_notMem {ld lu b1 b2 r12 x : ℝ} (hx : x ∉ Set.Icc ld lu) :
    f12 ld lu b1 b2 r12 x = 0 := Set.indicator_of_notMem hx _

lemma f22_of_mem {ld lu b1 b2 r12 x : ℝ} (hx : x ∈ Set.Ioi lu) :
    f22 ld lu b1 b2 r12 x =
      (limitC0 ld lu b1 b2 r12 * r12 * (Real.exp (b2 * (lu - ld)) - 1) / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        Real.exp (b2 * (x - lu)) := Set.indicator_of_mem hx _

lemma f22_of_notMem {ld lu b1 b2 r12 x : ℝ} (hx : x ∉ Set.Ioi lu) :
    f22 ld lu b1 b2 r12 x = 0 := Set.indicator_of_notMem hx _

/-- The limiting density vanishes identically on $(-\infty, 0)$. -/
lemma limitDensity_eq_zero_of_lt_zero {ld lu b1 b2 r12 x : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hx : x < 0) :
    limitDensity ld lu b1 b2 r12 x = 0 := by
  have h1 : x ∉ Set.Ico 0 ld := fun h ↦ not_le_of_gt hx h.1
  have h2 : x ∉ Set.Icc ld lu := fun h ↦ not_lt_of_ge (hld.le.trans h.1) hx
  have h3 : x ∉ Set.Ioi lu := fun h ↦ not_lt_of_ge (hld.le.trans hlu.le) (h.trans hx)
  simp [limitDensity, f11_of_notMem h1, f21_of_notMem h2, f12_of_notMem h2, f22_of_notMem h3]

/-- Pointwise nonnegativity of $f_{1,1}$. -/
theorem f11_nonneg {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (x : ℝ) :
    0 ≤ f11 ld lu b1 b2 r12 x := by
  unfold f11
  refine Set.indicator_nonneg (fun t _ ↦ ?_) x
  have hC0 : 0 < limitC0 ld lu b1 b2 r12 := limitC0_pos hld hlu hb2 hr12
  have hfac : 0 ≤ (if b1 ≠ 0 then b1 * (Real.exp (b1 * (lu - ld)) - 1) else 1) := by
    by_cases hb1 : b1 = 0
    · rw [ite_ne_right hb1]; exact zero_le_one
    · rw [ite_ne_left hb1]
      have hd : 0 < lu - ld := sub_pos.mpr hlu
      rcases lt_or_gt_of_ne hb1 with hb1_neg | hb1_pos
      · have hexp : Real.exp (b1 * (lu - ld)) - 1 < 0 := by
          have := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hb1_neg hd); linarith
        exact (mul_pos_of_neg_of_neg hb1_neg hexp).le
      · have hexp : 0 < Real.exp (b1 * (lu - ld)) - 1 := by
          have := Real.one_lt_exp_iff.mpr (mul_pos hb1_pos hd); linarith
        exact (mul_pos hb1_pos hexp).le
  exact mul_nonneg (mul_nonneg hC0.le hfac) (Real.exp_nonneg _)

/-- Pointwise nonnegativity of $f_{2,1}$. -/
theorem f21_nonneg {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (x : ℝ) :
    0 ≤ f21 ld lu b1 b2 r12 x := by
  unfold f21
  refine Set.indicator_nonneg (fun t ht ↦ ?_) x
  have hC0 : 0 < limitC0 ld lu b1 b2 r12 := limitC0_pos hld hlu hb2 hr12
  have hfac : 0 ≤ (if b1 ≠ 0 then b1 * (Real.exp (b1 * lu) - Real.exp (b1 * t))
      else (lu - t) / (lu - ld)) := by
    by_cases hb1 : b1 = 0
    · rw [ite_ne_right hb1]
      exact div_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hlu).le
    · rw [ite_ne_left hb1]
      rcases lt_or_gt_of_ne hb1 with hb1_neg | hb1_pos
      · have hexp : Real.exp (b1 * lu) - Real.exp (b1 * t) ≤ 0 := by
          linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 hb1_neg.le)]
        exact mul_nonneg_of_nonpos_of_nonpos hb1_neg.le hexp
      · have hexp : 0 ≤ Real.exp (b1 * lu) - Real.exp (b1 * t) := by
          linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hb1_pos.le)]
        exact mul_nonneg hb1_pos.le hexp
  exact mul_nonneg hC0.le hfac

/-- Pointwise nonnegativity of $f_{1,2}$. -/
theorem f12_nonneg {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (x : ℝ) :
    0 ≤ f12 ld lu b1 b2 r12 x := by
  unfold f12
  refine Set.indicator_nonneg (fun t ht ↦ ?_) x
  have hC0 : 0 < limitC0 ld lu b1 b2 r12 := limitC0_pos hld hlu hb2 hr12
  have hpre : limitC0 ld lu b1 b2 r12 * r12 / b2 < 0 :=
    div_neg_of_pos_of_neg (mul_pos hC0 hr12) hb2
  have hmid : 0 < (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) := by
    by_cases hb1 : b1 = 0
    · rw [ite_ne_right hb1]; exact inv_pos.mpr (sub_pos.mpr hlu)
    · rw [ite_ne_left hb1]; exact mul_pos (sq_pos_of_ne_zero hb1) (Real.exp_pos _)
  have htail : Real.exp (b2 * (t - ld)) - 1 ≤ 0 := by
    have : b2 * (t - ld) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb2.le (sub_nonneg.mpr ht.1)
    linarith [Real.exp_le_one_iff.mpr this]
  exact mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_neg_of_pos hpre hmid).le htail

/-- Pointwise nonnegativity of $f_{2,2}$. -/
theorem f22_nonneg {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (x : ℝ) :
    0 ≤ f22 ld lu b1 b2 r12 x := by
  unfold f22
  refine Set.indicator_nonneg (fun t _ ↦ ?_) x
  have hC0 : 0 < limitC0 ld lu b1 b2 r12 := limitC0_pos hld hlu hb2 hr12
  have hd : 0 < lu - ld := sub_pos.mpr hlu
  have hexp_neg : Real.exp (b2 * (lu - ld)) - 1 < 0 := by
    have := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hb2 hd); linarith
  have hpre : 0 < limitC0 ld lu b1 b2 r12 * r12 * (Real.exp (b2 * (lu - ld)) - 1) / b2 :=
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hC0 hr12) hexp_neg) hb2
  have hmid : 0 < (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) := by
    by_cases hb1 : b1 = 0
    · rw [ite_ne_right hb1]; exact inv_pos.mpr hd
    · rw [ite_ne_left hb1]; exact mul_pos (sq_pos_of_ne_zero hb1) (Real.exp_pos _)
  exact mul_nonneg (mul_pos hpre hmid).le (Real.exp_nonneg _)

/-- Pointwise nonnegativity of the total limiting density `limitDensity`. -/
theorem limitDensity_nonneg {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (x : ℝ) :
    0 ≤ limitDensity ld lu b1 b2 r12 x :=
  add_nonneg
    (add_nonneg (add_nonneg (f11_nonneg hld hlu hb2 hr12 x) (f21_nonneg hld hlu hb2 hr12 x))
      (f12_nonneg hld hlu hb2 hr12 x))
    (f22_nonneg hld hlu hb2 hr12 x)

private lemma continuous_f11_body (ld lu b1 b2 r12 : ℝ) :
    Continuous (fun t : ℝ ↦
      limitC0 ld lu b1 b2 r12 *
        (if b1 ≠ 0 then b1 * (Real.exp (b1 * (lu - ld)) - 1) else 1) * Real.exp (b1 * t)) := by
  fun_prop

private lemma continuous_f21_body (ld lu b1 b2 r12 : ℝ) :
    Continuous (fun t : ℝ ↦
      limitC0 ld lu b1 b2 r12 *
        (if b1 ≠ 0 then b1 * (Real.exp (b1 * lu) - Real.exp (b1 * t))
         else (lu - t) / (lu - ld))) := by
  by_cases hb1 : b1 = 0
  · simp_rw [ite_ne_right hb1]; fun_prop
  · simp_rw [ite_ne_left hb1]; fun_prop

private lemma continuous_f12_body (ld lu b1 b2 r12 : ℝ) :
    Continuous (fun t : ℝ ↦
      (limitC0 ld lu b1 b2 r12 * r12 / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        (Real.exp (b2 * (t - ld)) - 1)) := by
  fun_prop

private lemma continuous_f22_body (ld lu b1 b2 r12 : ℝ) :
    Continuous (fun t : ℝ ↦
      (limitC0 ld lu b1 b2 r12 * r12 * (Real.exp (b2 * (lu - ld)) - 1) / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        Real.exp (b2 * (t - lu))) := by
  fun_prop

/-- Measurability of $f_{1,1}$. -/
@[fun_prop]
theorem measurable_f11 (ld lu b1 b2 r12 : ℝ) : Measurable (f11 ld lu b1 b2 r12) :=
  (continuous_f11_body ld lu b1 b2 r12).measurable.indicator measurableSet_Ico

/-- Measurability of $f_{2,1}$. -/
@[fun_prop]
theorem measurable_f21 (ld lu b1 b2 r12 : ℝ) : Measurable (f21 ld lu b1 b2 r12) :=
  (continuous_f21_body ld lu b1 b2 r12).measurable.indicator measurableSet_Icc

/-- Measurability of $f_{1,2}$. -/
@[fun_prop]
theorem measurable_f12 (ld lu b1 b2 r12 : ℝ) : Measurable (f12 ld lu b1 b2 r12) :=
  (continuous_f12_body ld lu b1 b2 r12).measurable.indicator measurableSet_Icc

/-- Measurability of $f_{2,2}$. -/
@[fun_prop]
theorem measurable_f22 (ld lu b1 b2 r12 : ℝ) : Measurable (f22 ld lu b1 b2 r12) :=
  (continuous_f22_body ld lu b1 b2 r12).measurable.indicator measurableSet_Ioi

/-- Measurability of `limitDensity`. -/
@[fun_prop]
theorem measurable_limitDensity (ld lu b1 b2 r12 : ℝ) :
    Measurable (limitDensity ld lu b1 b2 r12) := by
  unfold limitDensity
  fun_prop

/-! ### 3. Integrability and component Laplace integrals $\varphi_{i,j}(\theta)$ -/

private lemma integral_add4 {f1 f2 f3 f4 : ℝ → ℝ}
    (h1 : Integrable f1) (h2 : Integrable f2) (h3 : Integrable f3) (h4 : Integrable f4) :
    ∫ x, f1 x + f2 x + f3 x + f4 x =
      (∫ x, f1 x) + (∫ x, f2 x) + (∫ x, f3 x) + (∫ x, f4 x) := by
  have h12 : Integrable (fun x ↦ f1 x + f2 x) := h1.add h2
  have h123 : Integrable (fun x ↦ f1 x + f2 x + f3 x) := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]

private lemma hasDerivAt_mul_exp_primitive {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((c * t - 1) / c ^ 2) * Real.exp (c * t))
      (x * Real.exp (c * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (c * t - 1) / c ^ 2) (c / c ^ 2) x := by
    simpa using (((hasDerivAt_id x).const_mul c).sub_const 1).div_const (c ^ 2)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (Real.exp (c * x) * c) x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul c).exp
  convert hlin.mul hexp using 1
  field_simp
  ring

private lemma tendsto_mul_exp_primitive_atTop {c : ℝ} (hc : c < 0) :
    Tendsto (fun t : ℝ ↦ ((c * t - 1) / c ^ 2) * Real.exp (c * t)) atTop (𝓝 0) := by
  have hc_ne : c ≠ 0 := hc.ne
  have ht1 : Tendsto (fun t : ℝ ↦ (1 / c) * (t * Real.exp (-(-c) * t))) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-c) (neg_pos.mpr hc)
    simpa only [Real.rpow_one, mul_zero] using (h.const_mul (1 / c))
  have ht2 : Tendsto (fun t : ℝ ↦ (1 / c ^ 2) * Real.exp (c * t)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)
    simpa only [Function.comp_apply, id_eq, mul_zero] using (h.const_mul (1 / c ^ 2))
  have hsub : (fun t : ℝ ↦ ((c * t - 1) / c ^ 2) * Real.exp (c * t)) =
      fun t : ℝ ↦ (1 / c) * (t * Real.exp (-(-c) * t)) - (1 / c ^ 2) * Real.exp (c * t) := by
    ext t; rw [neg_neg]; field_simp
  rw [hsub]
  simpa only [sub_zero] using ht1.sub ht2

private lemma integral_exp_mul_eq {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (Real.exp (c * x) * c) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul c).exp
    simpa only [mul_div_cancel_right₀ _ hc] using h.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable a b)]
  ring

private lemma integral_mul_exp_mul_eq {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, x * Real.exp (c * x) =
      ((c * b - 1) * Real.exp (c * b) - (c * a - 1) * Real.exp (c * a)) / c ^ 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_mul_exp_primitive hc x)
    ((by fun_prop : Continuous _).intervalIntegrable a b)]
  ring

private lemma integral_sub_mul_exp_mul_eq (lu : ℝ) {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, (lu - x) * Real.exp (c * x) =
      ((lu - b) * c * Real.exp (c * b) + Real.exp (c * b) -
        ((lu - a) * c * Real.exp (c * a) + Real.exp (c * a))) / c ^ 2 := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ lu * Real.exp (c * x)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x * Real.exp (c * x)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hrew : (fun x : ℝ ↦ (lu - x) * Real.exp (c * x)) =
      (fun x ↦ lu * Real.exp (c * x) - x * Real.exp (c * x)) := by
    ext x; ring
  rw [hrew, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_exp_mul_eq hc, integral_mul_exp_mul_eq hc]
  field_simp; ring

private lemma integrableOn_mul_exp_mul_Ioi {c : ℝ} (hc : c < 0) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (c * x)) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_mul_exp_primitive hc.ne x)
    (fun _ hx ↦ mul_nonneg (ha.trans hx.out.le) (Real.exp_nonneg _))
    (tendsto_mul_exp_primitive_atTop hc)

private lemma integral_mul_exp_mul_Ioi {c : ℝ} (hc : c < 0) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Set.Ioi a, x * Real.exp (c * x) = -((c * a - 1) * Real.exp (c * a)) / c ^ 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_mul_exp_primitive hc.ne x)
    (integrableOn_mul_exp_mul_Ioi hc ha) (tendsto_mul_exp_primitive_atTop hc)]
  ring

private lemma integral_indicator_Ico_eq_interval {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x, (Set.Ico a b).indicator g x = ∫ x in a..b, g x := by
  rw [integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab]

private lemma integral_indicator_Icc_eq_interval {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x, (Set.Icc a b).indicator g x = ∫ x in a..b, g x := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

private lemma integrable_mul_f11_of_continuous {w : ℝ → ℝ} (hw : Continuous w)
    (ld lu b1 b2 r12 : ℝ) : Integrable (fun x ↦ w x * f11 ld lu b1 b2 r12 x) := by
  have heq : (fun x ↦ w x * f11 ld lu b1 b2 r12 x) =
      (Set.Ico 0 ld).indicator (fun x ↦ w x *
        (limitC0 ld lu b1 b2 r12 *
          (if b1 ≠ 0 then b1 * (Real.exp (b1 * (lu - ld)) - 1) else 1) * Real.exp (b1 * x))) := by
    ext x; by_cases hx : x ∈ Set.Ico 0 ld
    · rw [Set.indicator_of_mem hx, f11_of_mem hx]
    · rw [Set.indicator_of_notMem hx, f11_of_notMem hx, mul_zero]
  rw [heq]
  exact ((hw.mul (continuous_f11_body ld lu b1 b2 r12)).continuousOn.integrableOn_Icc.mono_set
    Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico

private lemma integrable_mul_f21_of_continuous {w : ℝ → ℝ} (hw : Continuous w)
    (ld lu b1 b2 r12 : ℝ) : Integrable (fun x ↦ w x * f21 ld lu b1 b2 r12 x) := by
  have heq : (fun x ↦ w x * f21 ld lu b1 b2 r12 x) =
      (Set.Icc ld lu).indicator (fun x ↦ w x *
        (limitC0 ld lu b1 b2 r12 *
          (if b1 ≠ 0 then b1 * (Real.exp (b1 * lu) - Real.exp (b1 * x))
           else (lu - x) / (lu - ld)))) := by
    ext x; by_cases hx : x ∈ Set.Icc ld lu
    · rw [Set.indicator_of_mem hx, f21_of_mem hx]
    · rw [Set.indicator_of_notMem hx, f21_of_notMem hx, mul_zero]
  rw [heq]
  have hint : IntegrableOn _ (Set.Icc ld lu) volume :=
    (hw.mul (continuous_f21_body ld lu b1 b2 r12)).continuousOn.integrableOn_Icc
  exact hint.integrable_indicator measurableSet_Icc

private lemma integrable_mul_f12_of_continuous {w : ℝ → ℝ} (hw : Continuous w)
    (ld lu b1 b2 r12 : ℝ) : Integrable (fun x ↦ w x * f12 ld lu b1 b2 r12 x) := by
  have heq : (fun x ↦ w x * f12 ld lu b1 b2 r12 x) =
      (Set.Icc ld lu).indicator (fun x ↦ w x *
        ((limitC0 ld lu b1 b2 r12 * r12 / b2) *
          (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
          (Real.exp (b2 * (x - ld)) - 1))) := by
    ext x; by_cases hx : x ∈ Set.Icc ld lu
    · rw [Set.indicator_of_mem hx, f12_of_mem hx]
    · rw [Set.indicator_of_notMem hx, f12_of_notMem hx, mul_zero]
  rw [heq]
  have hint : IntegrableOn _ (Set.Icc ld lu) volume :=
    (hw.mul (continuous_f12_body ld lu b1 b2 r12)).continuousOn.integrableOn_Icc
  exact hint.integrable_indicator measurableSet_Icc

/-- Integrability of $x \mapsto e^{\theta x} f_{1,1}(x)$ on $\mathbb{R}$ for every
$\theta \in \mathbb{R}$. -/
theorem integrable_exp_mul_f11 (ld lu b1 b2 r12 θ : ℝ) :
    Integrable (fun x ↦ Real.exp (θ * x) * f11 ld lu b1 b2 r12 x) :=
  integrable_mul_f11_of_continuous (by fun_prop) ld lu b1 b2 r12

/-- Integrability of $x \mapsto e^{\theta x} f_{2,1}(x)$ on $\mathbb{R}$ for every
$\theta \in \mathbb{R}$. -/
theorem integrable_exp_mul_f21 (ld lu b1 b2 r12 θ : ℝ) :
    Integrable (fun x ↦ Real.exp (θ * x) * f21 ld lu b1 b2 r12 x) :=
  integrable_mul_f21_of_continuous (by fun_prop) ld lu b1 b2 r12

/-- Integrability of $x \mapsto e^{\theta x} f_{1,2}(x)$ on $\mathbb{R}$ for every
$\theta \in \mathbb{R}$. -/
theorem integrable_exp_mul_f12 (ld lu b1 b2 r12 θ : ℝ) :
    Integrable (fun x ↦ Real.exp (θ * x) * f12 ld lu b1 b2 r12 x) :=
  integrable_mul_f12_of_continuous (by fun_prop) ld lu b1 b2 r12

/-- Integrability of $x \mapsto e^{\theta x} f_{2,2}(x)$ on $\mathbb{R}$ for all
$\theta < -b_2$. -/
theorem integrable_exp_mul_f22 {ld lu b1 b2 r12 θ : ℝ} (hθ : θ < -b2) :
    Integrable (fun x ↦ Real.exp (θ * x) * f22 ld lu b1 b2 r12 x) := by
  let P : ℝ := (limitC0 ld lu b1 b2 r12 * r12 * (Real.exp (b2 * (lu - ld)) - 1) / b2) *
    (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹)
  let c : ℝ := P * Real.exp (-b2 * lu)
  have heq : (fun x ↦ Real.exp (θ * x) * f22 ld lu b1 b2 r12 x) =
      (Set.Ioi lu).indicator (fun x ↦ c * Real.exp ((θ + b2) * x)) := by
    ext x
    by_cases hx : x ∈ Set.Ioi lu
    · rw [Set.indicator_of_mem hx, f22_of_mem hx]
      have hexp : Real.exp (θ * x) * Real.exp (b2 * (x - lu)) =
          Real.exp (-b2 * lu) * Real.exp ((θ + b2) * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      change Real.exp (θ * x) * (P * Real.exp (b2 * (x - lu))) = c * Real.exp ((θ + b2) * x)
      rw [mul_left_comm, hexp]; dsimp [c]; ring
    · rw [Set.indicator_of_notMem hx, f22_of_notMem hx, mul_zero]
  rw [heq]
  have hint : IntegrableOn (fun x ↦ c * Real.exp ((θ + b2) * x)) (Set.Ioi lu) :=
    (integrableOn_exp_mul_Ioi (by linarith : θ + b2 < 0) lu).const_mul c
  exact hint.integrable_indicator measurableSet_Ioi

/-- Integrability of $x \mapsto e^{\theta x} f(x)$ on $\mathbb{R}$ for all $\theta < -b_2$. -/
theorem integrable_exp_mul_limitDensity {ld lu b1 b2 r12 θ : ℝ} (hθ : θ < -b2) :
    Integrable (fun x ↦ Real.exp (θ * x) * limitDensity ld lu b1 b2 r12 x) := by
  have heq : (fun x ↦ Real.exp (θ * x) * limitDensity ld lu b1 b2 r12 x) =
      (fun x ↦ Real.exp (θ * x) * f11 ld lu b1 b2 r12 x +
        Real.exp (θ * x) * f21 ld lu b1 b2 r12 x +
        Real.exp (θ * x) * f12 ld lu b1 b2 r12 x +
        Real.exp (θ * x) * f22 ld lu b1 b2 r12 x) := by
    ext x; simp only [limitDensity]; ring
  rw [heq]
  exact (((integrable_exp_mul_f11 ld lu b1 b2 r12 θ).add
    (integrable_exp_mul_f21 ld lu b1 b2 r12 θ)).add
    (integrable_exp_mul_f12 ld lu b1 b2 r12 θ)).add
    (integrable_exp_mul_f22 hθ)

/-- Integrability of $f_{1,1}$ on $\mathbb{R}$. -/
theorem integrable_f11 (ld lu b1 b2 r12 : ℝ) : Integrable (f11 ld lu b1 b2 r12) := by
  simpa using integrable_exp_mul_f11 ld lu b1 b2 r12 0

/-- Integrability of $f_{2,1}$ on $\mathbb{R}$. -/
theorem integrable_f21 (ld lu b1 b2 r12 : ℝ) : Integrable (f21 ld lu b1 b2 r12) := by
  simpa using integrable_exp_mul_f21 ld lu b1 b2 r12 0

/-- Integrability of $f_{1,2}$ on $\mathbb{R}$. -/
theorem integrable_f12 (ld lu b1 b2 r12 : ℝ) : Integrable (f12 ld lu b1 b2 r12) := by
  simpa using integrable_exp_mul_f12 ld lu b1 b2 r12 0

/-- Integrability of $f_{2,2}$ on $\mathbb{R}$ when $b_2 < 0$. -/
theorem integrable_f22 {ld lu b1 b2 r12 : ℝ} (hb2 : b2 < 0) :
    Integrable (f22 ld lu b1 b2 r12) := by
  simpa using integrable_exp_mul_f22 (ld := ld) (lu := lu) (b1 := b1) (r12 := r12)
    (by linarith : (0 : ℝ) < -b2)

/-- Integrability of `limitDensity` on $\mathbb{R}$ when $b_2 < 0$. -/
theorem integrable_limitDensity {ld lu b1 b2 r12 : ℝ} (hb2 : b2 < 0) :
    Integrable (limitDensity ld lu b1 b2 r12) := by
  simpa using integrable_exp_mul_limitDensity (ld := ld) (lu := lu) (b1 := b1) (r12 := r12)
    (by linarith : (0 : ℝ) < -b2)

/-- Component Laplace transform $\varphi_{1,1}(\theta) = \int e^{\theta x} f_{1,1}(x)\,dx$. -/
def limitComponentPhi11 (ld lu b1 b2 r12 θ : ℝ) : ℝ :=
  ∫ x, Real.exp (θ * x) * f11 ld lu b1 b2 r12 x

/-- Component Laplace transform $\varphi_{2,1}(\theta) = \int e^{\theta x} f_{2,1}(x)\,dx$. -/
def limitComponentPhi21 (ld lu b1 b2 r12 θ : ℝ) : ℝ :=
  ∫ x, Real.exp (θ * x) * f21 ld lu b1 b2 r12 x

/-- Component Laplace transform $\varphi_{1,2}(\theta) = \int e^{\theta x} f_{1,2}(x)\,dx$. -/
def limitComponentPhi12 (ld lu b1 b2 r12 θ : ℝ) : ℝ :=
  ∫ x, Real.exp (θ * x) * f12 ld lu b1 b2 r12 x

/-- Component Laplace transform $\varphi_{2,2}(\theta) = \int e^{\theta x} f_{2,2}(x)\,dx$. -/
def limitComponentPhi22 (ld lu b1 b2 r12 θ : ℝ) : ℝ :=
  ∫ x, Real.exp (θ * x) * f22 ld lu b1 b2 r12 x

/-- Total Laplace transform $\varphi(\theta) = \int e^{\theta x} f(x)\,dx$. -/
def limitTotalPhi (ld lu b1 b2 r12 θ : ℝ) : ℝ :=
  ∫ x, Real.exp (θ * x) * limitDensity ld lu b1 b2 r12 x

/-- Decomposition $\varphi(\theta) = \varphi_{1,1}(\theta) + \varphi_{2,1}(\theta) +
\varphi_{1,2}(\theta) + \varphi_{2,2}(\theta)$ for $\theta < -b_2$. -/
theorem limitTotalPhi_eq_sum {ld lu b1 b2 r12 θ : ℝ} (hθ : θ < -b2) :
    limitTotalPhi ld lu b1 b2 r12 θ =
      limitComponentPhi11 ld lu b1 b2 r12 θ + limitComponentPhi21 ld lu b1 b2 r12 θ +
        limitComponentPhi12 ld lu b1 b2 r12 θ + limitComponentPhi22 ld lu b1 b2 r12 θ := by
  dsimp [limitTotalPhi, limitComponentPhi11, limitComponentPhi21,
    limitComponentPhi12, limitComponentPhi22]
  have heq : (fun x ↦ Real.exp (θ * x) * limitDensity ld lu b1 b2 r12 x) =
      (fun x ↦ Real.exp (θ * x) * f11 ld lu b1 b2 r12 x +
        Real.exp (θ * x) * f21 ld lu b1 b2 r12 x +
        Real.exp (θ * x) * f12 ld lu b1 b2 r12 x +
        Real.exp (θ * x) * f22 ld lu b1 b2 r12 x) := by
    ext x; simp only [limitDensity]; ring
  rw [heq]
  exact integral_add4 (integrable_exp_mul_f11 ld lu b1 b2 r12 θ)
    (integrable_exp_mul_f21 ld lu b1 b2 r12 θ)
    (integrable_exp_mul_f12 ld lu b1 b2 r12 θ)
    (integrable_exp_mul_f22 hθ)

/-- Closed-form evaluation of $\varphi_{1,1}(\theta)$ for $\theta + b_1 \neq 0$ and
$\widetilde{\ell}_d \ge 0$. -/
theorem limitComponentPhi11_eq {ld lu b1 b2 r12 θ : ℝ} (hld : 0 ≤ ld) (hθ : θ + b1 ≠ 0) :
    limitComponentPhi11 ld lu b1 b2 r12 θ =
      limitC0 ld lu b1 b2 r12 *
        (if b1 ≠ 0 then b1 * (Real.exp (b1 * (lu - ld)) - 1) else 1) *
        ((Real.exp ((θ + b1) * ld) - 1) / (θ + b1)) := by
  let A : ℝ := limitC0 ld lu b1 b2 r12 *
    (if b1 ≠ 0 then b1 * (Real.exp (b1 * (lu - ld)) - 1) else 1)
  have heq : (fun x ↦ Real.exp (θ * x) * f11 ld lu b1 b2 r12 x) =
      (Set.Ico 0 ld).indicator (fun x ↦ A * Real.exp ((θ + b1) * x)) := by
    ext x
    by_cases hx : x ∈ Set.Ico 0 ld
    · rw [Set.indicator_of_mem hx, f11_of_mem hx]
      have hexp : Real.exp (θ * x) * (A * Real.exp (b1 * x)) = A * Real.exp ((θ + b1) * x) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      simpa [A, mul_assoc] using hexp
    · rw [Set.indicator_of_notMem hx, f11_of_notMem hx, mul_zero]
  dsimp [limitComponentPhi11]
  rw [heq, integral_indicator_Ico_eq_interval hld, intervalIntegral.integral_const_mul,
    integral_exp_mul_eq hθ]
  simp [A]

/-- Closed-form evaluation of $\varphi_{2,1}(\theta)$ for $\theta \neq 0$, $\theta + b_1 \neq 0$,
and $\widetilde{\ell}_d < \widetilde{\ell}_u$. -/
theorem limitComponentPhi21_eq {ld lu b1 b2 r12 θ : ℝ}
    (hlu : ld < lu) (hθ : θ ≠ 0) (hθb1 : θ + b1 ≠ 0) :
    limitComponentPhi21 ld lu b1 b2 r12 θ =
      if b1 ≠ 0 then
        limitC0 ld lu b1 b2 r12 * b1 *
          ((Real.exp ((θ + b1) * ld) - Real.exp ((θ + b1) * lu)) / (θ + b1) +
            Real.exp (b1 * lu) * ((Real.exp (θ * lu) - Real.exp (θ * ld)) / θ))
      else
        limitC0 ld lu b1 b2 r12 *
          ((θ * Real.exp (θ * ld) * (ld - lu) + Real.exp (θ * lu) - Real.exp (θ * ld)) /
            (θ ^ 2 * (lu - ld))) := by
  dsimp [limitComponentPhi21]
  by_cases hb1 : b1 = 0
  · rw [ite_ne_right hb1]
    let C : ℝ := limitC0 ld lu b1 b2 r12 / (lu - ld)
    have heq : (fun x ↦ Real.exp (θ * x) * f21 ld lu b1 b2 r12 x) =
        (Set.Icc ld lu).indicator (fun x ↦ C * ((lu - x) * Real.exp (θ * x))) := by
      ext x
      by_cases hx : x ∈ Set.Icc ld lu
      · rw [Set.indicator_of_mem hx, f21_of_mem hx, ite_ne_right hb1]; dsimp [C]; ring
      · rw [Set.indicator_of_notMem hx, f21_of_notMem hx, mul_zero]
    rw [heq, integral_indicator_Icc_eq_interval hlu.le, intervalIntegral.integral_const_mul,
      integral_sub_mul_exp_mul_eq lu hθ ld lu]
    have hld_ne : lu - ld ≠ 0 := (sub_pos.mpr hlu).ne'
    dsimp [C]; field_simp; ring
  · rw [ite_ne_left hb1]
    let A : ℝ := limitC0 ld lu b1 b2 r12 * b1
    have heq : (fun x ↦ Real.exp (θ * x) * f21 ld lu b1 b2 r12 x) =
        (Set.Icc ld lu).indicator
          (fun x ↦ A * (Real.exp (b1 * lu) * Real.exp (θ * x) - Real.exp ((θ + b1) * x))) := by
      ext x
      by_cases hx : x ∈ Set.Icc ld lu
      · rw [Set.indicator_of_mem hx, f21_of_mem hx, ite_ne_left hb1]
        have hexp : Real.exp (θ * x) * Real.exp (b1 * x) = Real.exp ((θ + b1) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (θ * x) *
              (limitC0 ld lu b1 b2 r12 * (b1 * (Real.exp (b1 * lu) - Real.exp (b1 * x))))
            = A * (Real.exp (b1 * lu) * Real.exp (θ * x) -
                Real.exp (θ * x) * Real.exp (b1 * x)) := by dsimp [A]; ring
          _ = A * (Real.exp (b1 * lu) * Real.exp (θ * x) - Real.exp ((θ + b1) * x)) := by
              rw [hexp]
      · rw [Set.indicator_of_notMem hx, f21_of_notMem hx, mul_zero]
    have hi1 : IntervalIntegrable (fun x ↦ Real.exp (b1 * lu) * Real.exp (θ * x)) volume ld lu :=
      (by fun_prop : Continuous _).intervalIntegrable ld lu
    have hi2 : IntervalIntegrable (fun x ↦ Real.exp ((θ + b1) * x)) volume ld lu :=
      (by fun_prop : Continuous _).intervalIntegrable ld lu
    rw [heq, integral_indicator_Icc_eq_interval hlu.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_exp_mul_eq hθ, integral_exp_mul_eq hθb1]
    dsimp [A]; ring

/-- Closed-form evaluation of $\varphi_{1,2}(\theta)$ for $\theta \neq 0$, $\theta + b_2 \neq 0$,
and $\widetilde{\ell}_d < \widetilde{\ell}_u$. -/
theorem limitComponentPhi12_eq {ld lu b1 b2 r12 θ : ℝ}
    (hlu : ld < lu) (hθ : θ ≠ 0) (hθb2 : θ + b2 ≠ 0) :
    limitComponentPhi12 ld lu b1 b2 r12 θ =
      if b1 ≠ 0 then
        (limitC0 ld lu b1 b2 r12 * r12 / b2) * b1 ^ 2 * Real.exp (b1 * lu) *
          ((Real.exp (θ * ld) - Real.exp (θ * lu)) / θ +
            (Real.exp (θ * lu + b2 * (lu - ld)) - Real.exp (θ * ld)) / (θ + b2))
      else
        (limitC0 ld lu b1 b2 r12 * r12 / (b2 * (lu - ld))) *
          ((Real.exp (θ * ld) - Real.exp (θ * lu)) / θ +
            (Real.exp (θ * lu + b2 * (lu - ld)) - Real.exp (θ * ld)) / (θ + b2)) := by
  dsimp [limitComponentPhi12]
  let P : ℝ := (limitC0 ld lu b1 b2 r12 * r12 / b2) *
    (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹)
  have heq : (fun x ↦ Real.exp (θ * x) * f12 ld lu b1 b2 r12 x) =
      (Set.Icc ld lu).indicator
        (fun x ↦ P * (Real.exp (-b2 * ld) * Real.exp ((θ + b2) * x) - Real.exp (θ * x))) := by
    ext x
    by_cases hx : x ∈ Set.Icc ld lu
    · rw [Set.indicator_of_mem hx, f12_of_mem hx]
      have hexp : Real.exp (θ * x) * Real.exp (b2 * (x - ld)) =
          Real.exp (-b2 * ld) * Real.exp ((θ + b2) * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (θ * x) * (P * (Real.exp (b2 * (x - ld)) - 1))
          = P * (Real.exp (θ * x) * Real.exp (b2 * (x - ld)) - Real.exp (θ * x)) := by ring
        _ = P * (Real.exp (-b2 * ld) * Real.exp ((θ + b2) * x) - Real.exp (θ * x)) := by rw [hexp]
    · rw [Set.indicator_of_notMem hx, f12_of_notMem hx, mul_zero]
  have hi1 : IntervalIntegrable (fun x ↦ Real.exp (-b2 * ld) * Real.exp ((θ + b2) * x))
      volume ld lu :=
    (by fun_prop : Continuous _).intervalIntegrable ld lu
  have hi2 : IntervalIntegrable (fun x ↦ Real.exp (θ * x)) volume ld lu :=
    (by fun_prop : Continuous _).intervalIntegrable ld lu
  rw [heq, integral_indicator_Icc_eq_interval hlu.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    integral_exp_mul_eq hθb2, integral_exp_mul_eq hθ]
  have hexp_u : Real.exp (-b2 * ld) * Real.exp ((θ + b2) * lu) =
      Real.exp (θ * lu + b2 * (lu - ld)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_d : Real.exp (-b2 * ld) * Real.exp ((θ + b2) * ld) = Real.exp (θ * ld) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : P * (Real.exp (-b2 * ld) * ((Real.exp ((θ + b2) * lu) -
        Real.exp ((θ + b2) * ld)) / (θ + b2)) - (Real.exp (θ * lu) - Real.exp (θ * ld)) / θ) =
      P * ((Real.exp (θ * ld) - Real.exp (θ * lu)) / θ +
        (Real.exp (θ * lu + b2 * (lu - ld)) - Real.exp (θ * ld)) / (θ + b2)) := by
    have hsplit : Real.exp (-b2 * ld) *
          ((Real.exp ((θ + b2) * lu) - Real.exp ((θ + b2) * ld)) / (θ + b2)) =
        (Real.exp (-b2 * ld) * Real.exp ((θ + b2) * lu) -
          Real.exp (-b2 * ld) * Real.exp ((θ + b2) * ld)) / (θ + b2) := by ring
    rw [hsplit, hexp_u, hexp_d]; ring
  rw [hmul]
  by_cases hb1 : b1 = 0
  · rw [ite_ne_right hb1]; dsimp [P]; rw [ite_ne_right hb1]
    rw [div_eq_mul_inv (limitC0 ld lu b1 b2 r12 * r12) (b2 * (lu - ld)), mul_inv]; ring
  · rw [ite_ne_left hb1]; dsimp [P]; rw [ite_ne_left hb1]; ring

/-- Closed-form evaluation of $\varphi_{2,2}(\theta)$ for $\theta < -b_2$. -/
theorem limitComponentPhi22_eq {ld lu b1 b2 r12 θ : ℝ} (hθ : θ < -b2) :
    limitComponentPhi22 ld lu b1 b2 r12 θ =
      if b1 ≠ 0 then
        (limitC0 ld lu b1 b2 r12 * r12 / b2) * b1 ^ 2 * Real.exp (b1 * lu) *
          (1 - Real.exp (b2 * (lu - ld))) * (Real.exp (θ * lu) / (θ + b2))
      else
        (limitC0 ld lu b1 b2 r12 * r12 / (b2 * (lu - ld))) *
          (1 - Real.exp (b2 * (lu - ld))) * (Real.exp (θ * lu) / (θ + b2)) := by
  dsimp [limitComponentPhi22]
  let P : ℝ := (limitC0 ld lu b1 b2 r12 * r12 * (Real.exp (b2 * (lu - ld)) - 1) / b2) *
    (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹)
  let c : ℝ := P * Real.exp (-b2 * lu)
  have heq : (fun x ↦ Real.exp (θ * x) * f22 ld lu b1 b2 r12 x) =
      (Set.Ioi lu).indicator (fun x ↦ c * Real.exp ((θ + b2) * x)) := by
    ext x
    by_cases hx : x ∈ Set.Ioi lu
    · rw [Set.indicator_of_mem hx, f22_of_mem hx]
      have hexp : Real.exp (θ * x) * Real.exp (b2 * (x - lu)) =
          Real.exp (-b2 * lu) * Real.exp ((θ + b2) * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      change Real.exp (θ * x) * (P * Real.exp (b2 * (x - lu))) = c * Real.exp ((θ + b2) * x)
      rw [mul_left_comm, hexp]; dsimp [c]; ring
    · rw [Set.indicator_of_notMem hx, f22_of_notMem hx, mul_zero]
  rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : θ + b2 < 0) lu]
  have hexp : Real.exp (-b2 * lu) * Real.exp ((θ + b2) * lu) = Real.exp (θ * lu) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsimpl : c * (-Real.exp ((θ + b2) * lu) / (θ + b2)) =
      (limitC0 ld lu b1 b2 r12 * r12 / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        (1 - Real.exp (b2 * (lu - ld))) *
        (Real.exp (-b2 * lu) * Real.exp ((θ + b2) * lu) / (θ + b2)) := by
    dsimp [c, P]; ring
  rw [hsimpl, hexp]
  by_cases hb1 : b1 = 0
  · rw [ite_ne_right hb1, ite_ne_right hb1]
    rw [div_eq_mul_inv (limitC0 ld lu b1 b2 r12 * r12) (b2 * (lu - ld)), mul_inv]; ring
  · rw [ite_ne_left hb1, ite_ne_left hb1]; ring

/-- Direct integral of $f_{1,1}$ over $\mathbb{R}$. -/
theorem integral_f11 {ld lu b1 b2 r12 : ℝ} (hld : 0 ≤ ld) :
    ∫ x, f11 ld lu b1 b2 r12 x =
      if b1 ≠ 0 then
        limitC0 ld lu b1 b2 r12 * (Real.exp (b1 * (lu - ld)) - 1) * (Real.exp (b1 * ld) - 1)
      else
        limitC0 ld lu b1 b2 r12 * ld := by
  by_cases hb1 : b1 = 0
  · rw [ite_ne_right hb1]
    have heq : f11 ld lu b1 b2 r12 =
        (Set.Ico 0 ld).indicator (fun _ ↦ limitC0 ld lu b1 b2 r12) := by
      ext x
      by_cases hx : x ∈ Set.Ico 0 ld
      · rw [Set.indicator_of_mem hx, f11_of_mem hx, ite_ne_right hb1, hb1]; simp
      · rw [Set.indicator_of_notMem hx, f11_of_notMem hx]
    rw [heq, integral_indicator_Ico_eq_interval hld, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm]
  · rw [ite_ne_left hb1]
    have h := limitComponentPhi11_eq (ld := ld) (lu := lu) (b2 := b2) (r12 := r12) hld
      (by simpa : (0 : ℝ) + b1 ≠ 0)
    dsimp [limitComponentPhi11] at h
    simp only [zero_mul, Real.exp_zero, one_mul, zero_add] at h
    rw [h, ite_ne_left hb1]
    field_simp

/-- Direct integral of $f_{2,1}$ over $\mathbb{R}$. -/
theorem integral_f21 {ld lu b1 b2 r12 : ℝ} (hlu : ld < lu) :
    ∫ x, f21 ld lu b1 b2 r12 x =
      if b1 ≠ 0 then
        limitC0 ld lu b1 b2 r12 *
          (b1 * (lu - ld) * Real.exp (b1 * lu) - (Real.exp (b1 * lu) - Real.exp (b1 * ld)))
      else
        limitC0 ld lu b1 b2 r12 * ((lu - ld) / 2) := by
  by_cases hb1 : b1 = 0
  · rw [ite_ne_right hb1]
    let C : ℝ := limitC0 ld lu b1 b2 r12 / (lu - ld)
    have heq : f21 ld lu b1 b2 r12 = (Set.Icc ld lu).indicator (fun x ↦ C * (lu - x)) := by
      ext x
      by_cases hx : x ∈ Set.Icc ld lu
      · rw [Set.indicator_of_mem hx, f21_of_mem hx, ite_ne_right hb1]; dsimp [C]; ring
      · rw [Set.indicator_of_notMem hx, f21_of_notMem hx]
    rw [heq, integral_indicator_Icc_eq_interval hlu.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable ld lu),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    have hld_ne : lu - ld ≠ 0 := (sub_pos.mpr hlu).ne'
    dsimp [C]; field_simp; ring
  · rw [ite_ne_left hb1]
    let A : ℝ := limitC0 ld lu b1 b2 r12 * b1
    have heq : f21 ld lu b1 b2 r12 =
        (Set.Icc ld lu).indicator (fun x ↦ A * (Real.exp (b1 * lu) - Real.exp (b1 * x))) := by
      ext x
      by_cases hx : x ∈ Set.Icc ld lu
      · rw [Set.indicator_of_mem hx, f21_of_mem hx, ite_ne_left hb1]; dsimp [A]; ring
      · rw [Set.indicator_of_notMem hx, f21_of_notMem hx]
    rw [heq, integral_indicator_Icc_eq_interval hlu.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable ld lu),
      intervalIntegral.integral_const, smul_eq_mul, integral_exp_mul_eq hb1]
    dsimp [A]; field_simp

/-- Direct integral of $f_{1,2}$ over $\mathbb{R}$. -/
theorem integral_f12 {ld lu b1 b2 r12 : ℝ} (hlu : ld < lu) (hb2 : b2 < 0) :
    ∫ x, f12 ld lu b1 b2 r12 x =
      (limitC0 ld lu b1 b2 r12 * r12 / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        ((Real.exp (b2 * (lu - ld)) - 1) / b2 - (lu - ld)) := by
  let P : ℝ := (limitC0 ld lu b1 b2 r12 * r12 / b2) *
    (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹)
  have heq : f12 ld lu b1 b2 r12 =
      (Set.Icc ld lu).indicator (fun x ↦ P * (Real.exp (-b2 * ld) * Real.exp (b2 * x) - 1)) := by
    ext x; by_cases hx : x ∈ Set.Icc ld lu
    · rw [Set.indicator_of_mem hx, f12_of_mem hx]
      have hexp : Real.exp (b2 * (x - ld)) = Real.exp (-b2 * ld) * Real.exp (b2 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      change P * (Real.exp (b2 * (x - ld)) - 1) = P * (Real.exp (-b2 * ld) * Real.exp (b2 * x) - 1)
      rw [hexp]
    · rw [Set.indicator_of_notMem hx, f12_of_notMem hx]
  have hi1 : IntervalIntegrable (fun x ↦ Real.exp (-b2 * ld) * Real.exp (b2 * x)) volume ld lu :=
    (by fun_prop : Continuous _).intervalIntegrable ld lu
  rw [heq, integral_indicator_Icc_eq_interval hlu.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi1 intervalIntegrable_const, intervalIntegral.integral_const_mul,
    integral_exp_mul_eq hb2.ne, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hexp_u : Real.exp (-b2 * ld) * Real.exp (b2 * lu) = Real.exp (b2 * (lu - ld)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_d : Real.exp (-b2 * ld) * Real.exp (b2 * ld) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hsplit : Real.exp (-b2 * ld) * ((Real.exp (b2 * lu) - Real.exp (b2 * ld)) / b2) =
      (Real.exp (-b2 * ld) * Real.exp (b2 * lu) - Real.exp (-b2 * ld) * Real.exp (b2 * ld)) /
        b2 := by ring
  rw [hsplit, hexp_u, hexp_d]

/-- Direct integral of $f_{2,2}$ over $\mathbb{R}$. -/
theorem integral_f22 {ld lu b1 b2 r12 : ℝ} (hb2 : b2 < 0) :
    ∫ x, f22 ld lu b1 b2 r12 x =
      -(limitC0 ld lu b1 b2 r12 * r12 / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        ((Real.exp (b2 * (lu - ld)) - 1) / b2) := by
  have h := limitComponentPhi22_eq (ld := ld) (lu := lu) (b1 := b1) (r12 := r12)
    (by linarith : (0 : ℝ) < -b2)
  dsimp [limitComponentPhi22] at h
  simp only [zero_mul, Real.exp_zero, one_mul, zero_add] at h
  rw [h]
  by_cases hb1 : b1 = 0
  · rw [ite_ne_right hb1, ite_ne_right hb1]
    rw [div_eq_mul_inv (limitC0 ld lu b1 b2 r12 * r12) (b2 * (lu - ld)), mul_inv]; ring
  · rw [ite_ne_left hb1, ite_ne_left hb1]; ring

/-- The limiting density `limitDensity` integrates to $1$ over $\mathbb{R}$. -/
theorem integral_limitDensity_eq_one {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    ∫ x, limitDensity ld lu b1 b2 r12 x = 1 := by
  have hsum : ∫ x, limitDensity ld lu b1 b2 r12 x =
      (∫ x, f11 ld lu b1 b2 r12 x) + (∫ x, f21 ld lu b1 b2 r12 x) +
        (∫ x, f12 ld lu b1 b2 r12 x) + (∫ x, f22 ld lu b1 b2 r12 x) := by
    change ∫ x, f11 ld lu b1 b2 r12 x + f21 ld lu b1 b2 r12 x +
        f12 ld lu b1 b2 r12 x + f22 ld lu b1 b2 r12 x = _
    exact integral_add4 (integrable_f11 ld lu b1 b2 r12) (integrable_f21 ld lu b1 b2 r12)
      (integrable_f12 ld lu b1 b2 r12) (integrable_f22 hb2)
  rw [hsum, integral_f11 hld.le, integral_f21 hlu, integral_f12 hlu hb2, integral_f22 hb2]
  have hmul : limitC0 ld lu b1 b2 r12 * limitC0Den ld lu b1 b2 r12 = 1 :=
    limitC0_mul_den hld hlu hb2 hr12
  have hb2_ne : b2 ≠ 0 := hb2.ne
  have hld_ne : lu - ld ≠ 0 := (sub_pos.mpr hlu).ne'
  by_cases hb1 : b1 = 0
  · simp_rw [ite_ne_right hb1]
    rw [limitC0Den_of_zero hb1] at hmul
    calc _ = limitC0 ld lu b1 b2 r12 * ((lu + ld) / 2 - r12 / b2) := by field_simp; ring
      _ = 1 := hmul
  · simp_rw [ite_ne_left hb1]
    rw [limitC0Den_of_ne_zero hb1] at hmul
    have hexp_split : Real.exp (b1 * (lu - ld)) * Real.exp (b1 * ld) = Real.exp (b1 * lu) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnum :
        limitC0 ld lu b1 b2 r12 * (Real.exp (b1 * (lu - ld)) - 1) * (Real.exp (b1 * ld) - 1) +
            limitC0 ld lu b1 b2 r12 *
              (b1 * (lu - ld) * Real.exp (b1 * lu) - (Real.exp (b1 * lu) - Real.exp (b1 * ld))) +
            limitC0 ld lu b1 b2 r12 * r12 / b2 * (b1 ^ 2 * Real.exp (b1 * lu)) *
              ((Real.exp (b2 * (lu - ld)) - 1) / b2 - (lu - ld)) +
            -(limitC0 ld lu b1 b2 r12 * r12 / b2) * (b1 ^ 2 * Real.exp (b1 * lu)) *
              ((Real.exp (b2 * (lu - ld)) - 1) / b2) =
          limitC0 ld lu b1 b2 r12 *
            (1 - Real.exp (b1 * (lu - ld)) +
              Real.exp (b1 * (lu - ld)) * Real.exp (b1 * ld) - Real.exp (b1 * lu) +
              b1 * (lu - ld) * Real.exp (b1 * lu) -
              (b1 ^ 2 / b2) * (lu - ld) * r12 * Real.exp (b1 * lu)) := by field_simp; ring
    rw [hnum, hexp_split]
    simpa [sub_add_cancel] using hmul

/-- At $\theta = 0$, the total Laplace transform `limitTotalPhi` equals $1$. -/
theorem limitTotalPhi_zero {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    limitTotalPhi ld lu b1 b2 r12 0 = 1 := by
  simpa [limitTotalPhi] using integral_limitDensity_eq_one hld hlu hb2 hr12

/-! ### 4. Limiting component measures and probability measure `limitNu` -/

/-- Limiting Borel measure $\nu_{1,1}$ with Lebesgue density $f_{1,1}$. -/
def limitCompMeasure11 (ld lu b1 b2 r12 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f11 ld lu b1 b2 r12 x))

/-- Limiting Borel measure $\nu_{2,1}$ with Lebesgue density $f_{2,1}$. -/
def limitCompMeasure21 (ld lu b1 b2 r12 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f21 ld lu b1 b2 r12 x))

/-- Limiting Borel measure $\nu_{1,2}$ with Lebesgue density $f_{1,2}$. -/
def limitCompMeasure12 (ld lu b1 b2 r12 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f12 ld lu b1 b2 r12 x))

/-- Limiting Borel measure $\nu_{2,2}$ with Lebesgue density $f_{2,2}$. -/
def limitCompMeasure22 (ld lu b1 b2 r12 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f22 ld lu b1 b2 r12 x))

/-- Total limiting Borel measure $\nu$ with Lebesgue density `limitDensity`. -/
def limitMeasure (ld lu b1 b2 r12 : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (limitDensity ld lu b1 b2 r12 x))

/-- Decomposition $\nu = \nu_{1,1} + \nu_{2,1} + \nu_{1,2} + \nu_{2,2}$. -/
theorem limitMeasure_eq_sum {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    limitMeasure ld lu b1 b2 r12 =
      limitCompMeasure11 ld lu b1 b2 r12 + limitCompMeasure21 ld lu b1 b2 r12 +
        limitCompMeasure12 ld lu b1 b2 r12 + limitCompMeasure22 ld lu b1 b2 r12 := by
  have heq : (fun x ↦ ENNReal.ofReal (limitDensity ld lu b1 b2 r12 x)) =
      (fun x ↦ ENNReal.ofReal (f11 ld lu b1 b2 r12 x)) +
        (fun x ↦ ENNReal.ofReal (f21 ld lu b1 b2 r12 x)) +
        (fun x ↦ ENNReal.ofReal (f12 ld lu b1 b2 r12 x)) +
        (fun x ↦ ENNReal.ofReal (f22 ld lu b1 b2 r12 x)) := by
    ext x
    dsimp [limitDensity]
    rw [ENNReal.ofReal_add
      (add_nonneg (add_nonneg (f11_nonneg hld hlu hb2 hr12 x) (f21_nonneg hld hlu hb2 hr12 x))
        (f12_nonneg hld hlu hb2 hr12 x))
      (f22_nonneg hld hlu hb2 hr12 x),
      ENNReal.ofReal_add
        (add_nonneg (f11_nonneg hld hlu hb2 hr12 x) (f21_nonneg hld hlu hb2 hr12 x))
        (f12_nonneg hld hlu hb2 hr12 x),
      ENNReal.ofReal_add (f11_nonneg hld hlu hb2 hr12 x) (f21_nonneg hld hlu hb2 hr12 x)]
  dsimp [limitMeasure, limitCompMeasure11, limitCompMeasure21,
    limitCompMeasure12, limitCompMeasure22]
  rw [heq,
    withDensity_add_left
      (((measurable_f11 ld lu b1 b2 r12).ennreal_ofReal.add
        (measurable_f21 ld lu b1 b2 r12).ennreal_ofReal).add
        (measurable_f12 ld lu b1 b2 r12).ennreal_ofReal),
    withDensity_add_left
      ((measurable_f11 ld lu b1 b2 r12).ennreal_ofReal.add
        (measurable_f21 ld lu b1 b2 r12).ennreal_ofReal),
    withDensity_add_left (measurable_f11 ld lu b1 b2 r12).ennreal_ofReal]

/-- Under the standing parameters, `limitMeasure` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_limitMeasure {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    IsProbabilityMeasure (limitMeasure ld lu b1 b2 r12) :=
  MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (integrable_limitDensity hb2)
    (ae_of_all _ (limitDensity_nonneg hld hlu hb2 hr12))
    (integral_limitDensity_eq_one hld hlu hb2 hr12)

/-- The limiting probability measure $\nu$ packaged as a `ProbabilityMeasure ℝ`. -/
def limitNu (ld lu b1 b2 r12 : ℝ)
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) : ProbabilityMeasure ℝ :=
  ⟨limitMeasure ld lu b1 b2 r12, isProbabilityMeasure_limitMeasure hld hlu hb2 hr12⟩

@[simp]
lemma coe_limitNu {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    ((limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : ProbabilityMeasure ℝ) : Measure ℝ) =
      limitMeasure ld lu b1 b2 r12 :=
  rfl

/-- The identity random variable under `limitNu` has a Lebesgue probability density function. -/
theorem hasPDF_limitNu {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    HasPDF id (limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_limitDensity ld lu b1 b2 r12).ennreal_ofReal.aemeasurable
    (HasLaw.id (μ := limitMeasure ld lu b1 b2 r12))

/-- The Radon–Nikodym Lebesgue density of `limitNu` agrees almost everywhere with
`ENNReal.ofReal ∘ limitDensity`. -/
theorem pdf_limitNu_eq {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    pdf id (limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (limitDensity ld lu b1 b2 r12 x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_limitDensity ld lu b1 b2 r12).ennreal_ofReal.aemeasurable
    (HasLaw.id (μ := limitMeasure ld lu b1 b2 r12))

/-- For every Borel set $E \subseteq \mathbb{R}$, $\nu(E) = \int_E f(x)\,dx$. -/
theorem limitNu_real_eq {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12)
    {E : Set ℝ} (hE : MeasurableSet E) :
    (limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ).real E =
      ∫ x in E, limitDensity ld lu b1 b2 r12 x :=
  TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (limitDensity_nonneg hld hlu hb2 hr12))
    hE (measurable_limitDensity ld lu b1 b2 r12).aemeasurable

/-- Exponential integrability $\int_{\mathbb{R}} e^{\theta x}\,\nu(dx) < \infty$ for all
$\theta < -b_2$. -/
theorem integrable_exp_mul_limitNu {ld lu b1 b2 r12 θ : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (hθ : θ < -b2) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * x))
      (limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) := by
  rw [coe_limitNu, limitMeasure,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_limitDensity ld lu b1 b2 r12).aemeasurable
      (ae_of_all _ (limitDensity_nonneg hld hlu hb2 hr12))]
  simpa only [smul_eq_mul, mul_comm (limitDensity ld lu b1 b2 r12 _)] using
    integrable_exp_mul_limitDensity (ld := ld) (lu := lu) (b1 := b1) (r12 := r12) hθ

/-- Integral representation of the moment-generating function of `limitNu` for all
$\theta \in \mathbb{R}$. -/
theorem mgf_id_limitNu_eq_integral {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (θ : ℝ) :
    mgf id (limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) θ =
      ∫ x, Real.exp (θ * x) * limitDensity ld lu b1 b2 r12 x := by
  rw [mgf, coe_limitNu, limitMeasure,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_limitDensity ld lu b1 b2 r12).aemeasurable
      (ae_of_all _ (limitDensity_nonneg hld hlu hb2 hr12))]
  simp only [id_eq, smul_eq_mul, mul_comm]

/-- Component decomposition of the moment-generating function of `limitNu` for $\theta < -b_2$. -/
theorem mgf_id_limitNu {ld lu b1 b2 r12 θ : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (hθ : θ < -b2) :
    mgf id (limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) θ =
      limitComponentPhi11 ld lu b1 b2 r12 θ + limitComponentPhi21 ld lu b1 b2 r12 θ +
        limitComponentPhi12 ld lu b1 b2 r12 θ + limitComponentPhi22 ld lu b1 b2 r12 θ := by
  rw [mgf_id_limitNu_eq_integral]
  exact limitTotalPhi_eq_sum hθ

/-! ### 5. First-moment integrability and closed-form mean of `limitNu` -/

/-- Integrability of $x \mapsto x f_{1,1}(x)$ on $\mathbb{R}$. -/
theorem integrable_mul_f11 (ld lu b1 b2 r12 : ℝ) :
    Integrable (fun x : ℝ ↦ x * f11 ld lu b1 b2 r12 x) :=
  integrable_mul_f11_of_continuous continuous_id ld lu b1 b2 r12

/-- Integrability of $x \mapsto x f_{2,1}(x)$ on $\mathbb{R}$. -/
theorem integrable_mul_f21 (ld lu b1 b2 r12 : ℝ) :
    Integrable (fun x : ℝ ↦ x * f21 ld lu b1 b2 r12 x) :=
  integrable_mul_f21_of_continuous continuous_id ld lu b1 b2 r12

/-- Integrability of $x \mapsto x f_{1,2}(x)$ on $\mathbb{R}$. -/
theorem integrable_mul_f12 (ld lu b1 b2 r12 : ℝ) :
    Integrable (fun x : ℝ ↦ x * f12 ld lu b1 b2 r12 x) :=
  integrable_mul_f12_of_continuous continuous_id ld lu b1 b2 r12

/-- Integrability of $x \mapsto x f_{2,2}(x)$ on $\mathbb{R}$ when $\widetilde{\ell}_u \ge 0$
and $b_2 < 0$. -/
theorem integrable_mul_f22 {ld lu b1 b2 r12 : ℝ} (hlu : 0 ≤ lu) (hb2 : b2 < 0) :
    Integrable (fun x : ℝ ↦ x * f22 ld lu b1 b2 r12 x) := by
  let P : ℝ := (limitC0 ld lu b1 b2 r12 * r12 * (Real.exp (b2 * (lu - ld)) - 1) / b2) *
    (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹)
  let c : ℝ := P * Real.exp (-b2 * lu)
  have heq : (fun x : ℝ ↦ x * f22 ld lu b1 b2 r12 x) =
      (Set.Ioi lu).indicator (fun x ↦ c * (x * Real.exp (b2 * x))) := by
    ext x
    by_cases hx : x ∈ Set.Ioi lu
    · rw [Set.indicator_of_mem hx, f22_of_mem hx]
      have hexp : Real.exp (b2 * (x - lu)) = Real.exp (-b2 * lu) * Real.exp (b2 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      change x * (P * Real.exp (b2 * (x - lu))) = c * (x * Real.exp (b2 * x))
      rw [hexp]; dsimp [c]; ring
    · rw [Set.indicator_of_notMem hx, f22_of_notMem hx, mul_zero]
  rw [heq]
  exact IntegrableOn.integrable_indicator ((integrableOn_mul_exp_mul_Ioi hb2 hlu).const_mul c)
    measurableSet_Ioi

/-- Integrability of $x \mapsto x f(x)$ on $\mathbb{R}$. -/
theorem integrable_mul_limitDensity {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) :
    Integrable (fun x : ℝ ↦ x * limitDensity ld lu b1 b2 r12 x) := by
  have heq : (fun x : ℝ ↦ x * limitDensity ld lu b1 b2 r12 x) =
      (fun x ↦ x * f11 ld lu b1 b2 r12 x + x * f21 ld lu b1 b2 r12 x +
        x * f12 ld lu b1 b2 r12 x + x * f22 ld lu b1 b2 r12 x) := by
    ext x; simp only [limitDensity]; ring
  rw [heq]
  exact (((integrable_mul_f11 ld lu b1 b2 r12).add (integrable_mul_f21 ld lu b1 b2 r12)).add
    (integrable_mul_f12 ld lu b1 b2 r12)).add (integrable_mul_f22 (hld.trans hlu).le hb2)

/-- First-moment integrability of `id` under `limitNu`. -/
theorem integrable_id_limitNu {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    Integrable (fun x : ℝ ↦ x) (limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) := by
  rw [coe_limitNu, limitMeasure,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_limitDensity ld lu b1 b2 r12).aemeasurable
      (ae_of_all _ (limitDensity_nonneg hld hlu hb2 hr12))]
  simpa only [smul_eq_mul, mul_comm (limitDensity ld lu b1 b2 r12 _)] using
    integrable_mul_limitDensity hld hlu hb2

/-- Expressing the mean $\int_{\mathbb{R}} x\,\nu(dx)$ as $\int_{\mathbb{R}} x f(x)\,dx$. -/
lemma integral_id_limitNu_eq_integral_mul {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    ∫ x : ℝ, x ∂(limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) =
      ∫ x : ℝ, x * limitDensity ld lu b1 b2 r12 x := by
  rw [coe_limitNu, limitMeasure,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_limitDensity ld lu b1 b2 r12).aemeasurable
      (ae_of_all _ (limitDensity_nonneg hld hlu hb2 hr12))]
  simp only [smul_eq_mul, mul_comm]

/-- Equivalence between the full-line mean $\int_{\mathbb{R}} x\,\nu(dx)$ and the half-line
mean $\int_0^\infty x\,\nu(dx)$. -/
theorem integral_id_limitNu_eq_setIntegral_Ioi {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    ∫ x : ℝ, x ∂(limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) =
      ∫ x in Set.Ioi 0, x ∂(limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) := by
  rw [← integral_indicator measurableSet_Ioi, coe_limitNu, limitMeasure,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_limitDensity ld lu b1 b2 r12).aemeasurable
      (ae_of_all _ (limitDensity_nonneg hld hlu hb2 hr12)),
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_limitDensity ld lu b1 b2 r12).aemeasurable
      (ae_of_all _ (limitDensity_nonneg hld hlu hb2 hr12))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hzero : limitDensity ld lu b1 b2 r12 x = 0 :=
      limitDensity_eq_zero_of_lt_zero hld hlu hx
    have hnot : x ∉ Set.Ioi (0 : ℝ) := not_lt_of_gt hx
    simp [Set.indicator_of_notMem hnot, hzero]
  · simp
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]

private lemma integral_mul_f11_eq {ld lu b1 b2 r12 : ℝ} (hld : 0 ≤ ld) :
    ∫ x, x * f11 ld lu b1 b2 r12 x =
      if b1 ≠ 0 then
        limitC0 ld lu b1 b2 r12 * ((Real.exp (b1 * (lu - ld)) - 1) / b1) *
          ((b1 * ld - 1) * Real.exp (b1 * ld) + 1)
      else
        limitC0 ld lu b1 b2 r12 * (ld ^ 2 / 2) := by
  by_cases hb1 : b1 = 0
  · rw [ite_ne_right hb1]
    have heq : (fun x ↦ x * f11 ld lu b1 b2 r12 x) =
        (Set.Ico 0 ld).indicator (fun x ↦ limitC0 ld lu b1 b2 r12 * x) := by
      ext x
      by_cases hx : x ∈ Set.Ico 0 ld
      · rw [Set.indicator_of_mem hx, f11_of_mem hx, ite_ne_right hb1, hb1]; simp [mul_comm]
      · rw [Set.indicator_of_notMem hx, f11_of_notMem hx, mul_zero]
    rw [heq, integral_indicator_Ico_eq_interval hld, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  · rw [ite_ne_left hb1]
    let A : ℝ := limitC0 ld lu b1 b2 r12 * b1 * (Real.exp (b1 * (lu - ld)) - 1)
    have heq : (fun x ↦ x * f11 ld lu b1 b2 r12 x) =
        (Set.Ico 0 ld).indicator (fun x ↦ A * (x * Real.exp (b1 * x))) := by
      ext x
      by_cases hx : x ∈ Set.Ico 0 ld
      · rw [Set.indicator_of_mem hx, f11_of_mem hx, ite_ne_left hb1]; dsimp [A]; ring
      · rw [Set.indicator_of_notMem hx, f11_of_notMem hx, mul_zero]
    rw [heq, integral_indicator_Ico_eq_interval hld, intervalIntegral.integral_const_mul,
      integral_mul_exp_mul_eq hb1]
    dsimp [A]
    simp only [mul_zero, zero_sub, Real.exp_zero, mul_one]
    field_simp
    ring

private lemma integral_mul_f21_eq {ld lu b1 b2 r12 : ℝ} (hlu : ld < lu) :
    ∫ x, x * f21 ld lu b1 b2 r12 x =
      if b1 ≠ 0 then
        limitC0 ld lu b1 b2 r12 *
          (b1 * Real.exp (b1 * lu) * ((lu ^ 2 - ld ^ 2) / 2) -
            ((b1 * lu - 1) * Real.exp (b1 * lu) - (b1 * ld - 1) * Real.exp (b1 * ld)) / b1)
      else
        limitC0 ld lu b1 b2 r12 * ((lu ^ 2 + lu * ld - 2 * ld ^ 2) / 6) := by
  by_cases hb1 : b1 = 0
  · rw [ite_ne_right hb1]
    let C : ℝ := limitC0 ld lu b1 b2 r12 / (lu - ld)
    have heq : (fun x ↦ x * f21 ld lu b1 b2 r12 x) =
        (Set.Icc ld lu).indicator (fun x ↦ C * (lu * x - x ^ 2)) := by
      ext x
      by_cases hx : x ∈ Set.Icc ld lu
      · rw [Set.indicator_of_mem hx, f21_of_mem hx, ite_ne_right hb1]; dsimp [C]; ring
      · rw [Set.indicator_of_notMem hx, f21_of_notMem hx, mul_zero]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ lu * x) volume ld lu :=
      (by fun_prop : Continuous _).intervalIntegrable ld lu
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume ld lu :=
      (by fun_prop : Continuous _).intervalIntegrable ld lu
    rw [heq, integral_indicator_Icc_eq_interval hlu.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    have hld_ne : lu - ld ≠ 0 := (sub_pos.mpr hlu).ne'
    dsimp [C]; field_simp; ring
  · rw [ite_ne_left hb1]
    let A : ℝ := limitC0 ld lu b1 b2 r12 * b1
    have heq : (fun x ↦ x * f21 ld lu b1 b2 r12 x) =
        (Set.Icc ld lu).indicator
          (fun x ↦ A * (Real.exp (b1 * lu) * x - x * Real.exp (b1 * x))) := by
      ext x
      by_cases hx : x ∈ Set.Icc ld lu
      · rw [Set.indicator_of_mem hx, f21_of_mem hx, ite_ne_left hb1]; dsimp [A]; ring
      · rw [Set.indicator_of_notMem hx, f21_of_notMem hx, mul_zero]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.exp (b1 * lu) * x) volume ld lu :=
      (by fun_prop : Continuous _).intervalIntegrable ld lu
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ x * Real.exp (b1 * x)) volume ld lu :=
      (by fun_prop : Continuous _).intervalIntegrable ld lu
    rw [heq, integral_indicator_Icc_eq_interval hlu.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_id, integral_mul_exp_mul_eq hb1]
    dsimp [A]; field_simp

private lemma integral_mul_f12_eq {ld lu b1 b2 r12 : ℝ} (hlu : ld < lu) (hb2 : b2 < 0) :
    ∫ x, x * f12 ld lu b1 b2 r12 x =
      (limitC0 ld lu b1 b2 r12 * r12 / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        (((b2 * lu - 1) * Real.exp (b2 * (lu - ld)) - (b2 * ld - 1)) / b2 ^ 2 -
          (lu ^ 2 - ld ^ 2) / 2) := by
  let P : ℝ := (limitC0 ld lu b1 b2 r12 * r12 / b2) *
    (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹)
  have heq : (fun x ↦ x * f12 ld lu b1 b2 r12 x) =
      (Set.Icc ld lu).indicator
        (fun x ↦ P * (Real.exp (-b2 * ld) * (x * Real.exp (b2 * x)) - x)) := by
    ext x; by_cases hx : x ∈ Set.Icc ld lu
    · rw [Set.indicator_of_mem hx, f12_of_mem hx]
      have hexp : Real.exp (b2 * (x - ld)) = Real.exp (-b2 * ld) * Real.exp (b2 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      change x * (P * (Real.exp (b2 * (x - ld)) - 1)) =
        P * (Real.exp (-b2 * ld) * (x * Real.exp (b2 * x)) - x)
      rw [hexp]; ring
    · rw [Set.indicator_of_notMem hx, f12_of_notMem hx, mul_zero]
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.exp (-b2 * ld) * (x * Real.exp (b2 * x))) volume ld lu :=
    (by fun_prop : Continuous _).intervalIntegrable ld lu
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ x) volume ld lu :=
    (by fun_prop : Continuous _).intervalIntegrable ld lu
  rw [heq, integral_indicator_Icc_eq_interval hlu.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, integral_mul_exp_mul_eq hb2.ne, integral_id]
  have hexp_u : Real.exp (-b2 * ld) * Real.exp (b2 * lu) = Real.exp (b2 * (lu - ld)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_d : Real.exp (-b2 * ld) * Real.exp (b2 * ld) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hsplit : Real.exp (-b2 * ld) *
        (((b2 * lu - 1) * Real.exp (b2 * lu) - (b2 * ld - 1) * Real.exp (b2 * ld)) / b2 ^ 2) =
      ((b2 * lu - 1) * (Real.exp (-b2 * ld) * Real.exp (b2 * lu)) -
        (b2 * ld - 1) * (Real.exp (-b2 * ld) * Real.exp (b2 * ld))) / b2 ^ 2 := by ring
  rw [hsplit, hexp_u, hexp_d, mul_one]

private lemma integral_mul_f22_eq {ld lu b1 b2 r12 : ℝ} (hlu : 0 ≤ lu) (hb2 : b2 < 0) :
    ∫ x, x * f22 ld lu b1 b2 r12 x =
      -(limitC0 ld lu b1 b2 r12 * r12 / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        ((Real.exp (b2 * (lu - ld)) - 1) * (b2 * lu - 1) / b2 ^ 2) := by
  let P : ℝ := (limitC0 ld lu b1 b2 r12 * r12 * (Real.exp (b2 * (lu - ld)) - 1) / b2) *
    (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹)
  let c : ℝ := P * Real.exp (-b2 * lu)
  have heq : (fun x : ℝ ↦ x * f22 ld lu b1 b2 r12 x) =
      (Set.Ioi lu).indicator (fun x ↦ c * (x * Real.exp (b2 * x))) := by
    ext x; by_cases hx : x ∈ Set.Ioi lu
    · rw [Set.indicator_of_mem hx, f22_of_mem hx]
      have hexp : Real.exp (b2 * (x - lu)) = Real.exp (-b2 * lu) * Real.exp (b2 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      change x * (P * Real.exp (b2 * (x - lu))) = c * (x * Real.exp (b2 * x))
      rw [hexp]; dsimp [c]; ring
    · rw [Set.indicator_of_notMem hx, f22_of_notMem hx, mul_zero]
  rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_mul_exp_mul_Ioi hb2 hlu]
  have hexp : Real.exp (-b2 * lu) * Real.exp (b2 * lu) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hsimpl : c * (-((b2 * lu - 1) * Real.exp (b2 * lu)) / b2 ^ 2) =
      -(limitC0 ld lu b1 b2 r12 * r12 / b2) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) *
        ((Real.exp (b2 * (lu - ld)) - 1) * (b2 * lu - 1) *
          (Real.exp (-b2 * lu) * Real.exp (b2 * lu)) / b2 ^ 2) := by
    dsimp [c, P]; ring
  rw [hsimpl, hexp]; ring

private lemma integral_id_limitNu_eq_sum_pieces {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    ∫ x : ℝ, x ∂(limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) =
      (∫ x, x * f11 ld lu b1 b2 r12 x) + (∫ x, x * f21 ld lu b1 b2 r12 x) +
        (∫ x, x * f12 ld lu b1 b2 r12 x) + (∫ x, x * f22 ld lu b1 b2 r12 x) := by
  rw [integral_id_limitNu_eq_integral_mul]
  have heq : (fun x : ℝ ↦ x * limitDensity ld lu b1 b2 r12 x) =
      fun x ↦ x * f11 ld lu b1 b2 r12 x + x * f21 ld lu b1 b2 r12 x +
        x * f12 ld lu b1 b2 r12 x + x * f22 ld lu b1 b2 r12 x := by
    ext x; simp only [limitDensity]; ring
  rw [heq]
  exact integral_add4 (integrable_mul_f11 ld lu b1 b2 r12)
    (integrable_mul_f21 ld lu b1 b2 r12) (integrable_mul_f12 ld lu b1 b2 r12)
    (integrable_mul_f22 (hld.trans hlu).le hb2)

/-- Closed-form mean $\int_0^\infty x \, \nu(dx)$ when $b_1 \neq 0$. -/
theorem integral_id_limitNu_of_ne_zero {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (hb1 : b1 ≠ 0) :
    ∫ x : ℝ, x ∂(limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) =
      limitC0 ld lu b1 b2 r12 *
        ((Real.exp (b1 * (lu - ld)) - 1) / b1 +
          Real.exp (b1 * lu) * (b1 * (lu ^ 2 - ld ^ 2) / 2 - lu + ld) +
          (b1 ^ 2 * r12 * Real.exp (b1 * lu) / b2 ^ 2) *
            (lu - ld - b2 * (lu ^ 2 - ld ^ 2) / 2)) := by
  rw [integral_id_limitNu_eq_sum_pieces hld hlu hb2 hr12,
    integral_mul_f11_eq hld.le, integral_mul_f21_eq hlu,
    integral_mul_f12_eq hlu hb2, integral_mul_f22_eq (hld.trans hlu).le hb2]
  simp_rw [ite_ne_left hb1]
  have hb2_ne : b2 ≠ 0 := hb2.ne
  have hexp_split : Real.exp (b1 * (lu - ld)) * Real.exp (b1 * ld) = Real.exp (b1 * lu) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 :
      limitC0 ld lu b1 b2 r12 * ((Real.exp (b1 * (lu - ld)) - 1) / b1) *
          ((b1 * ld - 1) * Real.exp (b1 * ld) + 1) +
        limitC0 ld lu b1 b2 r12 *
          (b1 * Real.exp (b1 * lu) * ((lu ^ 2 - ld ^ 2) / 2) -
            ((b1 * lu - 1) * Real.exp (b1 * lu) - (b1 * ld - 1) * Real.exp (b1 * ld)) / b1) +
        (limitC0 ld lu b1 b2 r12 * r12 / b2) * (b1 ^ 2 * Real.exp (b1 * lu)) *
          (((b2 * lu - 1) * Real.exp (b2 * (lu - ld)) - (b2 * ld - 1)) / b2 ^ 2 -
            (lu ^ 2 - ld ^ 2) / 2) +
        -(limitC0 ld lu b1 b2 r12 * r12 / b2) * (b1 ^ 2 * Real.exp (b1 * lu)) *
          ((Real.exp (b2 * (lu - ld)) - 1) * (b2 * lu - 1) / b2 ^ 2) =
      limitC0 ld lu b1 b2 r12 *
        ((Real.exp (b1 * (lu - ld)) - 1) / b1 +
          (b1 * ld - 1) / b1 * (Real.exp (b1 * (lu - ld)) * Real.exp (b1 * ld)) -
          (b1 * lu - 1) / b1 * Real.exp (b1 * lu) +
          b1 * Real.exp (b1 * lu) * ((lu ^ 2 - ld ^ 2) / 2) +
          (b1 ^ 2 * r12 * Real.exp (b1 * lu) / b2 ^ 2) *
            (lu - ld - b2 * (lu ^ 2 - ld ^ 2) / 2)) := by
    field_simp; ring
  rw [h1, hexp_split]
  field_simp; ring

/-- Closed-form mean $\int_0^\infty x \, \nu(dx)$ when $b_1 = 0$. -/
theorem integral_id_limitNu_of_zero {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) (hb1 : b1 = 0) :
    ∫ x : ℝ, x ∂(limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) =
      limitC0 ld lu b1 b2 r12 *
        ((lu ^ 2 + lu * ld + ld ^ 2) / 6 +
          (r12 / b2 ^ 2) * (1 - b2 * (lu + ld) / 2)) := by
  rw [integral_id_limitNu_eq_sum_pieces hld hlu hb2 hr12,
    integral_mul_f11_eq hld.le, integral_mul_f21_eq hlu,
    integral_mul_f12_eq hlu hb2, integral_mul_f22_eq (hld.trans hlu).le hb2]
  simp_rw [ite_ne_right hb1]
  have hb2_ne : b2 ≠ 0 := hb2.ne
  have hld_ne : lu - ld ≠ 0 := (sub_pos.mpr hlu).ne'
  field_simp; ring

/-- Closed-form mean $\int_0^\infty x \, \nu(dx)$ covering both $b_1 \neq 0$ and $b_1 = 0$. -/
theorem integral_id_limitNu_eq_closed {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    ∫ x : ℝ, x ∂(limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) =
      if b1 ≠ 0 then
        limitC0 ld lu b1 b2 r12 *
          ((Real.exp (b1 * (lu - ld)) - 1) / b1 +
            Real.exp (b1 * lu) * (b1 * (lu ^ 2 - ld ^ 2) / 2 - lu + ld) +
            (b1 ^ 2 * r12 * Real.exp (b1 * lu) / b2 ^ 2) *
              (lu - ld - b2 * (lu ^ 2 - ld ^ 2) / 2))
      else
        limitC0 ld lu b1 b2 r12 *
          ((lu ^ 2 + lu * ld + ld ^ 2) / 6 +
            (r12 / b2 ^ 2) * (1 - b2 * (lu + ld) / 2)) := by
  by_cases hb1 : b1 = 0
  · rw [ite_ne_right hb1]; exact integral_id_limitNu_of_zero hld hlu hb2 hr12 hb1
  · rw [ite_ne_left hb1]; exact integral_id_limitNu_of_ne_zero hld hlu hb2 hr12 hb1

end Papers.arxiv_2601_02705

end
