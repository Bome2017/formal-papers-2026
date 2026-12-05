module

/- Source paper attribution (adapted work):
   Title: "An elementary proof of the Komlós conjecture"
   Authors: Sankeerth Rao Karingula, Shachar Lovett
   Source: arXiv:2609.20979v2 (https://arxiv.org/abs/2609.20979v2)
   Copyright (c) 2026 Sankeerth Rao Karingula, Shachar Lovett. Retained under CC BY 4.0.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Disclaimer of warranties: Section 5 of CC BY 4.0 (provided without warranties).
   Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
   this adapted work does not imply endorsement by the original authors. -/

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Continuous Near-Invariant Product Density in the Cube (`arXiv:2609.20979`, Section 4)

This module formalizes the continuous product probability density on $[-6, 6]^d$ and its
directional-energy and $L^1$ shift-distance bounds from Section 4 of Sankeerth Rao Karingula and
Shachar Lovett, *An elementary proof of the Komlós conjecture* (`arXiv:2609.20979`).

Given the one-dimensional tent square-root profile
$$b(t) := \frac{1}{12} \max\{6 - |t|, 0\},$$
the $d$-dimensional product square-root $f(x) := \prod_{k=1}^d b(x_k)$ and product density
$F(x) := f(x)^2$ on `EuclideanSpace ℝ (Fin d)` satisfy:
1. $\int_{\mathbb{R}} b(t)^2 \, dt = 1$, $\int_{\mathbb{R}} b'(t)^2 \, dt = \frac{1}{12}$, and
   $\int_{\mathbb{R}} b(t) b'(t) \, dt = 0$, making $F$ a continuous origin-symmetric probability
   density supported on $[-6, 6]^d$ with mean zero;
2. Directional derivative energy
   $\int_{\mathbb{R}^d} (v \cdot \nabla f(x))^2 \, dx = \|v\|_2^2 / 12$;
3. Translation $L^2$ difference bound
   $\int_{\mathbb{R}^d} (f(x + v) - f(x))^2 \, dx \le \|v\|_2^2 / 12$
   and continuous shift statistical-distance bound
   $$\frac{1}{2} \int_{\mathbb{R}^d} |F(x + v) - F(x)| \, dx \le \frac{\|v\|_2}{\sqrt{12}}.$$

## Main declarations

- **Cube domain $[-6, 6]^d$**:
  `Papers.«arxiv-2609.20979».cubeSet`, `Papers.«arxiv-2609.20979».cubeSet_def`,
  `Papers.«arxiv-2609.20979».mem_cubeSet_iff`,
  `Papers.«arxiv-2609.20979».mem_cubeSet_iff_abs_le_six`,
  `Papers.«arxiv-2609.20979».mem_cubeSet_iff_norm_ofLp_le_six`,
  `Papers.«arxiv-2609.20979».zero_mem_cubeSet`, `Papers.«arxiv-2609.20979».neg_mem_cubeSet`,
  `Papers.«arxiv-2609.20979».convex_cubeSet`, `Papers.«arxiv-2609.20979».isClosed_cubeSet`,
  `Papers.«arxiv-2609.20979».isCompact_cubeSet`.
- **One-dimensional tent profile $b(t)$**:
  `Papers.«arxiv-2609.20979».tentRoot`, `Papers.«arxiv-2609.20979».tentRoot_def`,
  `Papers.«arxiv-2609.20979».tentRoot_nonneg`, `Papers.«arxiv-2609.20979».tentRoot_le_half`,
  `Papers.«arxiv-2609.20979».tentRoot_zero`, `Papers.«arxiv-2609.20979».tentRoot_neg`,
  `Papers.«arxiv-2609.20979».tentRoot_eq_zero_of_six_le_abs`,
  `Papers.«arxiv-2609.20979».tentRoot_eq_zero_iff`,
  `Papers.«arxiv-2609.20979».tentRoot_pos_iff`,
  `Papers.«arxiv-2609.20979».continuous_tentRoot`,
  `Papers.«arxiv-2609.20979».abs_tentRoot_sub_tentRoot_le`,
  `Papers.«arxiv-2609.20979».lipschitzWith_tentRoot`,
  `Papers.«arxiv-2609.20979».integrable_tentRoot`,
  `Papers.«arxiv-2609.20979».integrable_tentRoot_sq`,
  `Papers.«arxiv-2609.20979».integrable_deriv_tentRoot_sq`,
  `Papers.«arxiv-2609.20979».integrable_tentRoot_mul_deriv_tentRoot`,
  `Papers.«arxiv-2609.20979».integral_tentRoot_sq`,
  `Papers.«arxiv-2609.20979».integral_deriv_tentRoot_sq`,
  `Papers.«arxiv-2609.20979».integral_tentRoot_mul_deriv_tentRoot`,
  `Papers.«arxiv-2609.20979».integral_tentRoot_shift_sub_sq_le`.
- **Multidimensional product square-root $f$ and cube density $F = f^2$**:
  `Papers.«arxiv-2609.20979».cubeTentRoot`, `Papers.«arxiv-2609.20979».cubeTentRoot_def`,
  `Papers.«arxiv-2609.20979».cubeDensity`, `Papers.«arxiv-2609.20979».cubeDensity_def`,
  `Papers.«arxiv-2609.20979».cubeDensity_eq_prod_sq`,
  `Papers.«arxiv-2609.20979».cubeTentRoot_nonneg`,
  `Papers.«arxiv-2609.20979».cubeDensity_nonneg`,
  `Papers.«arxiv-2609.20979».cubeTentRoot_zero`,
  `Papers.«arxiv-2609.20979».cubeDensity_zero`,
  `Papers.«arxiv-2609.20979».cubeTentRoot_neg`,
  `Papers.«arxiv-2609.20979».cubeDensity_neg`,
  `Papers.«arxiv-2609.20979».continuous_cubeTentRoot`,
  `Papers.«arxiv-2609.20979».continuous_cubeDensity`,
  `Papers.«arxiv-2609.20979».cubeTentRoot_eq_zero_of_notMem_cubeSet`,
  `Papers.«arxiv-2609.20979».cubeDensity_eq_zero_of_notMem_cubeSet`,
  `Papers.«arxiv-2609.20979».support_cubeTentRoot_subset_cubeSet`,
  `Papers.«arxiv-2609.20979».support_cubeDensity_subset_cubeSet`,
  `Papers.«arxiv-2609.20979».closure_support_cubeDensity_subset_cubeSet`,
  `Papers.«arxiv-2609.20979».hasCompactSupport_cubeTentRoot`,
  `Papers.«arxiv-2609.20979».hasCompactSupport_cubeDensity`,
  `Papers.«arxiv-2609.20979».integrable_cubeTentRoot_sq`,
  `Papers.«arxiv-2609.20979».integrable_cubeDensity`,
  `Papers.«arxiv-2609.20979».integral_cubeTentRoot_sq`,
  `Papers.«arxiv-2609.20979».integral_cubeDensity`,
  `Papers.«arxiv-2609.20979».integrable_id_smul_cubeDensity`,
  `Papers.«arxiv-2609.20979».integral_id_smul_cubeDensity`.
- **Directional energy, translation $L^2$ difference, and continuous shift bound**:
  `Papers.«arxiv-2609.20979».integrable_fderiv_cubeTentRoot_sq`,
  `Papers.«arxiv-2609.20979».integral_fderiv_cubeTentRoot_sq`,
  `Papers.«arxiv-2609.20979».integrable_lineDeriv_cubeTentRoot_sq`,
  `Papers.«arxiv-2609.20979».integral_lineDeriv_cubeTentRoot_sq`,
  `Papers.«arxiv-2609.20979».integrable_cubeTentRoot_shift_sub_sq`,
  `Papers.«arxiv-2609.20979».integral_cubeTentRoot_shift_sub_sq_le`,
  `Papers.«arxiv-2609.20979».integrable_abs_cubeDensity_shift_sub`,
  `Papers.«arxiv-2609.20979».half_integral_abs_cubeDensity_shift_sub_le_sqrt`,
  `Papers.«arxiv-2609.20979».half_integral_abs_cubeDensity_shift_sub_le`,
  `Papers.«arxiv-2609.20979».half_integral_abs_cubeDensity_sub_shift_le`,
  `Papers.«arxiv-2609.20979».half_integral_abs_cubeDensity_shift_sub_le_one_third`,
  `Papers.«arxiv-2609.20979».exists_continuous_cube_density`,
  `Papers.«arxiv-2609.20979».cubeTentRoot_zero_fin3`,
  `Papers.«arxiv-2609.20979».cubeDensity_zero_fin3`,
  `Papers.«arxiv-2609.20979».half_integral_abs_cubeDensity_shift_single_fin3_bounds`.

## Source correspondence

- `\label{sec:cube}` (Section 4 setup): `Papers.«arxiv-2609.20979».cubeSet`,
  `Papers.«arxiv-2609.20979».tentRoot`, `Papers.«arxiv-2609.20979».cubeTentRoot`,
  `Papers.«arxiv-2609.20979».cubeDensity`, `Papers.«arxiv-2609.20979».integral_tentRoot_sq`,
  `Papers.«arxiv-2609.20979».integral_deriv_tentRoot_sq`,
  `Papers.«arxiv-2609.20979».integral_tentRoot_mul_deriv_tentRoot`,
  `Papers.«arxiv-2609.20979».integral_cubeDensity`,
  `Papers.«arxiv-2609.20979».integral_id_smul_cubeDensity`.
- `\label{eq:directional-energy}` (Eq. (4)):
  `Papers.«arxiv-2609.20979».integral_fderiv_cubeTentRoot_sq`,
  `Papers.«arxiv-2609.20979».integral_lineDeriv_cubeTentRoot_sq`.
- `\label{eq:continuous-shift}` (Eq. (5)):
  `Papers.«arxiv-2609.20979».integral_cubeTentRoot_shift_sub_sq_le`,
  `Papers.«arxiv-2609.20979».half_integral_abs_cubeDensity_shift_sub_le_sqrt`,
  `Papers.«arxiv-2609.20979».half_integral_abs_cubeDensity_shift_sub_le`.
- `\label{lemma:continuous-cube}` (Section 4 continuous cube density lemma):
  `Papers.«arxiv-2609.20979».exists_continuous_cube_density`.
-/

public section

namespace Papers.arxiv_2609_20979

open MeasureTheory
open scoped NNReal

/-! ### 1. The symmetric cube $[-6, 6]^d$ in $\mathbb{R}^d$ -/

/-- The closed coordinate cube $[-6, 6]^d$ inside `EuclideanSpace ℝ (Fin d)`. -/
def cubeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, x k ∈ Set.Icc (-6 : ℝ) 6}

/-- Definitional unfolding of `cubeSet`. -/
theorem cubeSet_def (d : ℕ) :
    cubeSet d = {x | ∀ k : Fin d, x k ∈ Set.Icc (-6 : ℝ) 6} := by
  rfl

@[simp, grind =]
theorem mem_cubeSet_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeSet d ↔ ∀ k : Fin d, x k ∈ Set.Icc (-6 : ℝ) 6 :=
  Iff.rfl

/-- Membership in `cubeSet d` is equivalent to every coordinate having absolute value at
most `6`. -/
theorem mem_cubeSet_iff_abs_le_six {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeSet d ↔ ∀ k : Fin d, |x k| ≤ 6 := by
  simp only [mem_cubeSet_iff, Set.mem_Icc, abs_le]

/-- Membership in `cubeSet d` is equivalent to the $\ell_\infty$ norm `‖WithLp.ofLp x‖` being at
most `6`. -/
theorem mem_cubeSet_iff_norm_ofLp_le_six {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeSet d ↔ ‖WithLp.ofLp x‖ ≤ 6 := by
  rw [mem_cubeSet_iff_abs_le_six, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  simp only [Real.norm_eq_abs]

/-- The origin belongs to `cubeSet d`. -/
theorem zero_mem_cubeSet (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ cubeSet d := by
  intro k
  simp only [PiLp.zero_apply, Set.mem_Icc]
  norm_num

/-- The cube `cubeSet d` is symmetric under negation. -/
theorem neg_mem_cubeSet {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cubeSet d) :
    -x ∈ cubeSet d := by
  rw [mem_cubeSet_iff_abs_le_six] at hx ⊢
  intro k
  simpa only [PiLp.neg_apply, abs_neg] using hx k

/-- The coordinate cube `cubeSet d` is convex over `ℝ`. -/
theorem convex_cubeSet (d : ℕ) : Convex ℝ (cubeSet d) := by
  intro x hx y hy a b ha hb hab k
  simp only [Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hxk := hx k
  have hyk := hy k
  simp only [Set.mem_Icc] at hxk hyk
  constructor <;> nlinarith

/-- The coordinate cube `cubeSet d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_cubeSet (d : ℕ) : IsClosed (cubeSet d) := by
  have heq : cubeSet d =
      ⋂ k : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) k) ⁻¹' Set.Icc (-6 : ℝ) 6 := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

/-- The coordinate cube `cubeSet d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_cubeSet (d : ℕ) : IsCompact (cubeSet d) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_cubeSet d) ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
    (r := 6 * Real.sqrt d)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [mem_cubeSet_iff_abs_le_six] at hx
  have hsq : ‖x‖ ^ 2 ≤ (6 * Real.sqrt d) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ k : Fin d, (x k) ^ 2 ≤ ∑ _k : Fin d, (6 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ by
          have hk := hx k
          nlinarith [abs_le.mp hk]
      _ = 6 ^ 2 * (d : ℝ) := by
        simp [mul_comm]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-! ### 2. One-dimensional tent square-root $b(t)$ and calculus identities -/

/-- One-dimensional tent square-root $b(t) := \frac{1}{12} \max\{6 - |t|, 0\}$. -/
noncomputable def tentRoot (t : ℝ) : ℝ :=
  (1 / 12 : ℝ) * max (6 - |t|) 0

/-- Definitional unfolding of `tentRoot`. -/
theorem tentRoot_def (t : ℝ) : tentRoot t = (1 / 12 : ℝ) * max (6 - |t|) 0 := by
  rfl

/-- `tentRoot` is everywhere nonnegative. -/
theorem tentRoot_nonneg (t : ℝ) : 0 ≤ tentRoot t := by
  rw [tentRoot_def]
  positivity

/-- `tentRoot` is bounded above by `1 / 2`. -/
theorem tentRoot_le_half (t : ℝ) : tentRoot t ≤ 1 / 2 := by
  rw [tentRoot_def]
  have hmax : max (6 - |t|) 0 ≤ 6 := max_le (by linarith [abs_nonneg t]) (by norm_num)
  linarith

@[simp]
theorem tentRoot_zero : tentRoot 0 = 1 / 2 := by
  rw [tentRoot_def]
  norm_num

@[simp]
theorem tentRoot_neg (t : ℝ) : tentRoot (-t) = tentRoot t := by
  simp [tentRoot_def]

/-- `tentRoot t` vanishes when `6 ≤ |t|`. -/
theorem tentRoot_eq_zero_of_six_le_abs {t : ℝ} (ht : 6 ≤ |t|) : tentRoot t = 0 := by
  rw [tentRoot_def, max_eq_right (by linarith), mul_zero]

/-- `tentRoot t = 0` if and only if `6 ≤ |t|`. -/
theorem tentRoot_eq_zero_iff {t : ℝ} : tentRoot t = 0 ↔ 6 ≤ |t| := by
  rw [tentRoot_def, mul_eq_zero]
  constructor
  · rintro (h12 | hmax)
    · norm_num at h12
    · have hle : 6 - |t| ≤ 0 := by
        have h1 : 6 - |t| ≤ max (6 - |t|) 0 := le_max_left _ _
        linarith
      linarith
  · intro ht
    exact Or.inr (max_eq_right (by linarith))

/-- `0 < tentRoot t` if and only if `|t| < 6`. -/
theorem tentRoot_pos_iff {t : ℝ} : 0 < tentRoot t ↔ |t| < 6 := by
  constructor
  · intro h
    by_contra hge
    exact h.ne' (tentRoot_eq_zero_of_six_le_abs (not_lt.mp hge))
  · intro h
    exact lt_of_le_of_ne (tentRoot_nonneg t)
      (Ne.symm (tentRoot_eq_zero_iff.not.mpr (not_le.mpr h)))

/-- `tentRoot` is continuous on `ℝ`. -/
theorem continuous_tentRoot : Continuous tentRoot := by
  rw [show tentRoot = fun t : ℝ ↦ (1 / 12 : ℝ) * max (6 - |t|) 0 from funext tentRoot_def]
  fun_prop

/-- `tentRoot` is `(1 / 12)`-Lipschitz in absolute-value form. -/
theorem abs_tentRoot_sub_tentRoot_le (s t : ℝ) :
    |tentRoot s - tentRoot t| ≤ (1 / 12 : ℝ) * |s - t| := by
  rw [tentRoot_def, tentRoot_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    |max (6 - |s|) 0 - max (6 - |t|) 0| ≤ |(6 - |s|) - (6 - |t|)| := by
      set u : ℝ := 6 - |s|
      set w : ℝ := 6 - |t|
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 w with hw | hw <;>
        simp only [max_eq_left, max_eq_right, hu, hw] <;>
        exact abs_le.mpr ⟨by linarith [neg_abs_le (u - w), le_abs_self (u - w)],
          by linarith [neg_abs_le (u - w), le_abs_self (u - w)]⟩
    _ = |(|t| - |s|)| := by
      have hsub : (6 - |s|) - (6 - |t|) = |t| - |s| := by ring
      rw [hsub]
    _ ≤ |s - t| := by
      rw [abs_sub_comm s t]
      exact abs_abs_sub_abs_le_abs_sub t s

/-- `tentRoot` is `(1 / 12)`-Lipschitz with respect to the standard metric on `ℝ`. -/
theorem lipschitzWith_tentRoot : LipschitzWith (1 / 12) tentRoot := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simpa only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    abs_tentRoot_sub_tentRoot_le s t

private lemma support_tentRoot_subset_Icc :
    Function.support tentRoot ⊆ Set.Icc (-6 : ℝ) 6 := by
  intro t ht
  rw [Function.mem_support, ne_eq, tentRoot_eq_zero_iff, not_le] at ht
  exact Set.mem_Icc.mpr (abs_lt.mp ht |>.imp le_of_lt le_of_lt)

/-- `tentRoot` is integrable on `ℝ`. -/
theorem integrable_tentRoot : Integrable tentRoot :=
  (integrableOn_iff_integrable_of_support_subset support_tentRoot_subset_Icc).mp
    continuous_tentRoot.continuousOn.integrableOn_Icc

/-- `tentRoot ^ 2` is integrable on `ℝ`. -/
theorem integrable_tentRoot_sq : Integrable (fun t : ℝ ↦ tentRoot t ^ 2) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.Icc (-6 : ℝ) 6) ?_).mp
    (continuous_tentRoot.pow 2).continuousOn.integrableOn_Icc
  intro t ht
  exact support_tentRoot_subset_Icc fun h0 ↦ ht (by simp [h0])

/-- The total integral of `tentRoot t ^ 2` over `ℝ` is `1`. -/
theorem integral_tentRoot_sq : ∫ t : ℝ, tentRoot t ^ 2 = 1 := by
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (-6 : ℝ) 6 → tentRoot t ^ 2 = 0 := by
    intro t ht
    have h6 : 6 ≤ |t| := by
      by_contra hlt
      exact ht (Set.mem_Icc.mpr (abs_lt.mp (not_le.mp hlt) |>.imp le_of_lt le_of_lt))
    simp [tentRoot_eq_zero_of_six_le_abs h6]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-6 : ℝ) ≤ 6)]
  have hcont : Continuous (fun t : ℝ ↦ tentRoot t ^ 2) := continuous_tentRoot.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-6) 0) (hcont.intervalIntegrable 0 6)]
  have hleft : ∫ t in (-6 : ℝ)..0, tentRoot t ^ 2 = 1 / 2 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ tentRoot t ^ 2) (fun t : ℝ ↦ ((6 + t) / 12) ^ 2)
        (Set.uIcc (-6 : ℝ) 0) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (-6 : ℝ) ≤ 0)] at ht
      have habs : |t| = -t := abs_of_nonpos ht.2
      have hmax : max (6 - |t|) 0 = 6 + t := by
        rw [habs, sub_neg_eq_add]
        exact max_eq_left (by linarith [ht.1])
      dsimp only
      rw [tentRoot_def, hmax]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (-6 : ℝ) 0,
        HasDerivAt (fun u : ℝ ↦ (6 + u) ^ 3 / 432) (((6 + t) / 12) ^ 2) t := by
      intro t _
      have hd := (((hasDerivAt_id t).const_add 6).pow 3).div_const 432
      exact (hd.congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ ((6 + t) / 12) ^ 2).intervalIntegrable (-6) 0)]
    norm_num
  have hright : ∫ t in (0 : ℝ)..6, tentRoot t ^ 2 = 1 / 2 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ tentRoot t ^ 2) (fun t : ℝ ↦ ((6 - t) / 12) ^ 2)
        (Set.uIcc (0 : ℝ) 6) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
      have habs : |t| = t := abs_of_nonneg ht.1
      have hmax : max (6 - |t|) 0 = 6 - t := by
        rw [habs]
        exact max_eq_left (by linarith [ht.2])
      dsimp only
      rw [tentRoot_def, hmax]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 6,
        HasDerivAt (fun u : ℝ ↦ -(6 - u) ^ 3 / 432) (((6 - t) / 12) ^ 2) t := by
      intro t _
      have hd := ((((hasDerivAt_id t).const_sub 6).pow 3).neg).div_const 432
      exact (hd.congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ ((6 - t) / 12) ^ 2).intervalIntegrable 0 6)]
    norm_num
  linarith

private lemma hasDerivAt_tentRoot_of_lt_neg_six {t : ℝ} (ht : t < -6) :
    HasDerivAt tentRoot 0 t := by
  refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
  simp only [Set.mem_Iio] at hu
  exact tentRoot_eq_zero_of_six_le_abs (by linarith [abs_of_neg (by linarith : u < 0)])

private lemma hasDerivAt_tentRoot_of_mem_Ioo_neg_six_zero {t : ℝ}
    (ht : t ∈ Set.Ioo (-6 : ℝ) 0) : HasDerivAt tentRoot (1 / 12) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ (6 + u) / 12) (1 / 12) t := by
    have hd0 := ((hasDerivAt_id t).const_add 6).div_const 12
    exact hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [tentRoot_def, abs_of_neg hu.2, sub_neg_eq_add, max_eq_left (by linarith [hu.1])]
  ring

private lemma hasDerivAt_tentRoot_of_mem_Ioo_zero_six {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 6) : HasDerivAt tentRoot (-1 / 12) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ (6 - u) / 12) (-1 / 12) t := by
    have hd0 := ((hasDerivAt_id t).const_sub 6).div_const 12
    exact hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [tentRoot_def, abs_of_pos hu.1, max_eq_left (by linarith [hu.2])]
  ring

private lemma hasDerivAt_tentRoot_of_six_lt {t : ℝ} (ht : 6 < t) :
    HasDerivAt tentRoot 0 t := by
  refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
  simp only [Set.mem_Ioi] at hu
  exact tentRoot_eq_zero_of_six_le_abs (by linarith [abs_of_pos (by linarith : 0 < u)])

private lemma differentiableAt_tentRoot_of_ne_breakpoints {t : ℝ}
    (hm6 : t ≠ -6) (h0 : t ≠ 0) (h6 : t ≠ 6) : DifferentiableAt ℝ tentRoot t := by
  rcases lt_trichotomy t (-6) with hlt | rfl | hgt
  · exact (hasDerivAt_tentRoot_of_lt_neg_six hlt).differentiableAt
  · exact (hm6 rfl).elim
  · rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
    · exact (hasDerivAt_tentRoot_of_mem_Ioo_neg_six_zero ⟨hgt, hlt0⟩).differentiableAt
    · exact (h0 rfl).elim
    · rcases lt_trichotomy t 6 with hlt6 | rfl | hgt6
      · exact (hasDerivAt_tentRoot_of_mem_Ioo_zero_six ⟨hgt0, hlt6⟩).differentiableAt
      · exact (h6 rfl).elim
      · exact (hasDerivAt_tentRoot_of_six_lt hgt6).differentiableAt

private lemma ae_ne_breakpoints_real :
    ∀ᵐ t : ℝ ∂volume, t ≠ -6 ∧ t ≠ 0 ∧ t ≠ 6 := by
  have hm6 : ∀ᵐ t : ℝ ∂volume, t ≠ -6 := by simp [ae_iff]
  have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  have h6 : ∀ᵐ t : ℝ ∂volume, t ≠ 6 := by simp [ae_iff]
  filter_upwards [hm6, h0, h6] with t h1 h2 h3 using ⟨h1, h2, h3⟩

private lemma deriv_tentRoot_sq_ae_eq_indicator :
    (fun t : ℝ ↦ deriv tentRoot t ^ 2) =ᵐ[volume]
      Set.indicator (Set.Ioo (-6 : ℝ) 6) (fun _ ↦ (1 / 144 : ℝ)) := by
  filter_upwards [ae_ne_breakpoints_real] with t ⟨hm6, h0, h6⟩
  rcases lt_trichotomy t (-6) with hlt | rfl | hgt
  · have hnot : t ∉ Set.Ioo (-6 : ℝ) 6 := fun h ↦ (lt_irrefl _) (hlt.trans h.1)
    rw [(hasDerivAt_tentRoot_of_lt_neg_six hlt).deriv, Set.indicator_of_notMem hnot]
    norm_num
  · exact (hm6 rfl).elim
  · rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
    · have hmem : t ∈ Set.Ioo (-6 : ℝ) 6 := ⟨hgt, by linarith⟩
      rw [(hasDerivAt_tentRoot_of_mem_Ioo_neg_six_zero ⟨hgt, hlt0⟩).deriv,
        Set.indicator_of_mem hmem]
      norm_num
    · exact (h0 rfl).elim
    · rcases lt_trichotomy t 6 with hlt6 | rfl | hgt6
      · have hmem : t ∈ Set.Ioo (-6 : ℝ) 6 := ⟨by linarith, hlt6⟩
        rw [(hasDerivAt_tentRoot_of_mem_Ioo_zero_six ⟨hgt0, hlt6⟩).deriv,
          Set.indicator_of_mem hmem]
        norm_num
      · exact (h6 rfl).elim
      · have hnot : t ∉ Set.Ioo (-6 : ℝ) 6 := fun h ↦ (lt_irrefl _) (h.2.trans hgt6)
        rw [(hasDerivAt_tentRoot_of_six_lt hgt6).deriv, Set.indicator_of_notMem hnot]
        norm_num

/-- `deriv tentRoot ^ 2` is integrable on `ℝ`. -/
theorem integrable_deriv_tentRoot_sq : Integrable (fun t : ℝ ↦ deriv tentRoot t ^ 2) := by
  have hind : Integrable (Set.indicator (Set.Ioo (-6 : ℝ) 6) (fun _ : ℝ ↦ (1 / 144 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  exact hind.congr deriv_tentRoot_sq_ae_eq_indicator.symm

/-- The integral of `deriv tentRoot t ^ 2` over `ℝ` is `1 / 12`. -/
theorem integral_deriv_tentRoot_sq : ∫ t : ℝ, deriv tentRoot t ^ 2 = 1 / 12 := by
  rw [integral_congr_ae deriv_tentRoot_sq_ae_eq_indicator, integral_indicator measurableSet_Ioo,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]
  norm_num

private noncomputable def tentMulDerivPiece (t : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (-6 : ℝ) 0) (fun u ↦ tentRoot u * (1 / 12)) t +
    Set.indicator (Set.Ioo (0 : ℝ) 6) (fun u ↦ tentRoot u * (-1 / 12)) t

private lemma tentRoot_mul_deriv_ae_eq_piece :
    (fun t : ℝ ↦ tentRoot t * deriv tentRoot t) =ᵐ[volume] tentMulDerivPiece := by
  filter_upwards [ae_ne_breakpoints_real] with t ⟨hm6, h0, h6⟩
  dsimp only [tentMulDerivPiece]
  rcases lt_trichotomy t (-6) with hlt | rfl | hgt
  · have h1 : t ∉ Set.Ioo (-6 : ℝ) 0 := fun h ↦ (lt_irrefl _) (hlt.trans h.1)
    have h2 : t ∉ Set.Ioo (0 : ℝ) 6 := fun h ↦ by linarith [h.1]
    rw [(hasDerivAt_tentRoot_of_lt_neg_six hlt).deriv, Set.indicator_of_notMem h1,
      Set.indicator_of_notMem h2]
    ring
  · exact (hm6 rfl).elim
  · rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
    · have h1 : t ∈ Set.Ioo (-6 : ℝ) 0 := ⟨hgt, hlt0⟩
      have h2 : t ∉ Set.Ioo (0 : ℝ) 6 := fun h ↦ (lt_irrefl _) (hlt0.trans h.1)
      rw [(hasDerivAt_tentRoot_of_mem_Ioo_neg_six_zero h1).deriv, Set.indicator_of_mem h1,
        Set.indicator_of_notMem h2]
      ring
    · exact (h0 rfl).elim
    · rcases lt_trichotomy t 6 with hlt6 | rfl | hgt6
      · have h1 : t ∉ Set.Ioo (-6 : ℝ) 0 := fun h ↦ (lt_irrefl _) (hgt0.trans h.2)
        have h2 : t ∈ Set.Ioo (0 : ℝ) 6 := ⟨hgt0, hlt6⟩
        rw [(hasDerivAt_tentRoot_of_mem_Ioo_zero_six h2).deriv, Set.indicator_of_notMem h1,
          Set.indicator_of_mem h2]
        ring
      · exact (h6 rfl).elim
      · have h1 : t ∉ Set.Ioo (-6 : ℝ) 0 := fun h ↦ by linarith [h.2]
        have h2 : t ∉ Set.Ioo (0 : ℝ) 6 := fun h ↦ (lt_irrefl _) (h.2.trans hgt6)
        rw [(hasDerivAt_tentRoot_of_six_lt hgt6).deriv, Set.indicator_of_notMem h1,
          Set.indicator_of_notMem h2]
        ring

private lemma integrable_tentMulDerivPiece : Integrable tentMulDerivPiece := by
  change Integrable fun t : ℝ ↦
    Set.indicator (Set.Ioo (-6 : ℝ) 0) (fun u ↦ tentRoot u * (1 / 12)) t +
      Set.indicator (Set.Ioo (0 : ℝ) 6) (fun u ↦ tentRoot u * (-1 / 12)) t
  refine Integrable.add ?_ ?_
  · rw [integrable_indicator_iff measurableSet_Ioo]
    exact (continuous_tentRoot.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  · rw [integrable_indicator_iff measurableSet_Ioo]
    exact (continuous_tentRoot.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self

/-- `tentRoot t * deriv tentRoot t` is integrable on `ℝ`. -/
theorem integrable_tentRoot_mul_deriv_tentRoot :
    Integrable (fun t : ℝ ↦ tentRoot t * deriv tentRoot t) :=
  integrable_tentMulDerivPiece.congr tentRoot_mul_deriv_ae_eq_piece.symm

/-- The integral of `tentRoot t * deriv tentRoot t` over `ℝ` vanishes by oddness. -/
theorem integral_tentRoot_mul_deriv_tentRoot :
    ∫ t : ℝ, tentRoot t * deriv tentRoot t = 0 := by
  rw [integral_congr_ae tentRoot_mul_deriv_ae_eq_piece]
  have hodd : ∀ t : ℝ, tentMulDerivPiece (-t) = -tentMulDerivPiece t := by
    intro t
    dsimp only [tentMulDerivPiece]
    by_cases hneg : t ∈ Set.Ioo (-6 : ℝ) 0
    · have hpos : -t ∈ Set.Ioo (0 : ℝ) 6 := ⟨by linarith [hneg.2], by linarith [hneg.1]⟩
      have hnneg : -t ∉ Set.Ioo (-6 : ℝ) 0 := fun h ↦ by linarith [h.2, hpos.1]
      have hnpos : t ∉ Set.Ioo (0 : ℝ) 6 := fun h ↦ by linarith [h.1, hneg.2]
      rw [Set.indicator_of_notMem hnneg, Set.indicator_of_mem hpos,
        Set.indicator_of_mem hneg, Set.indicator_of_notMem hnpos, tentRoot_neg]
      ring
    · by_cases hpos : t ∈ Set.Ioo (0 : ℝ) 6
      · have hmneg : -t ∈ Set.Ioo (-6 : ℝ) 0 := ⟨by linarith [hpos.2], by linarith [hpos.1]⟩
        have hmpos : -t ∉ Set.Ioo (0 : ℝ) 6 := fun h ↦ by linarith [h.1, hmneg.2]
        rw [Set.indicator_of_mem hmneg, Set.indicator_of_notMem hmpos,
          Set.indicator_of_notMem hneg, Set.indicator_of_mem hpos, tentRoot_neg]
        ring
      · have hmneg : -t ∉ Set.Ioo (-6 : ℝ) 0 :=
          fun h ↦ hpos ⟨by linarith [h.2], by linarith [h.1]⟩
        have hmpos : -t ∉ Set.Ioo (0 : ℝ) 6 :=
          fun h ↦ hneg ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [Set.indicator_of_notMem hmneg, Set.indicator_of_notMem hmpos,
          Set.indicator_of_notMem hneg, Set.indicator_of_notMem hpos]
        ring
  have hself : ∫ t : ℝ, tentMulDerivPiece t = -(∫ t : ℝ, tentMulDerivPiece t) := by
    conv_lhs => rw [← integral_neg_eq_self tentMulDerivPiece volume]
    simp_rw [hodd, integral_neg]
  linarith

private noncomputable def tentAutocorr (s : ℝ) : ℝ :=
  ∫ t : ℝ, tentRoot (t + s) * tentRoot t

private lemma integrable_tentRoot_shift_mul (s : ℝ) :
    Integrable (fun t : ℝ ↦ tentRoot (t + s) * tentRoot t) := by
  have hcont : Continuous (fun t : ℝ ↦ tentRoot (t + s) * tentRoot t) :=
    (continuous_tentRoot.comp (continuous_id.add continuous_const)).mul continuous_tentRoot
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.Icc (-6 : ℝ) 6) ?_).mp
    hcont.continuousOn.integrableOn_Icc
  intro t ht
  exact support_tentRoot_subset_Icc fun h0 ↦ ht (by simp [h0])

private lemma tentAutocorr_nonneg (s : ℝ) : 0 ≤ tentAutocorr s :=
  integral_nonneg fun t ↦ mul_nonneg (tentRoot_nonneg (t + s)) (tentRoot_nonneg t)

private lemma tentAutocorr_neg (s : ℝ) : tentAutocorr (-s) = tentAutocorr s := by
  dsimp only [tentAutocorr]
  rw [← integral_add_right_eq_self (fun t : ℝ ↦ tentRoot (t + -s) * tentRoot t) s]
  congr 1
  ext t
  ring_nf

private lemma integral_tentRoot_shift_sub_sq_eq (s : ℝ) :
    ∫ t : ℝ, (tentRoot (t + s) - tentRoot t) ^ 2 = 2 * (1 - tentAutocorr s) := by
  have heq : (fun t : ℝ ↦ (tentRoot (t + s) - tentRoot t) ^ 2) =
      fun t : ℝ ↦ (tentRoot (t + s) ^ 2 + tentRoot t ^ 2) -
        2 * (tentRoot (t + s) * tentRoot t) := by
    ext t
    ring
  have hadd : Integrable (fun t : ℝ ↦ tentRoot (t + s) ^ 2 + tentRoot t ^ 2) :=
    (integrable_tentRoot_sq.comp_add_right s).add integrable_tentRoot_sq
  have hmul : Integrable (fun t : ℝ ↦ 2 * (tentRoot (t + s) * tentRoot t)) :=
    (integrable_tentRoot_shift_mul s).const_mul 2
  rw [heq, integral_sub hadd hmul,
    integral_add (integrable_tentRoot_sq.comp_add_right s) integrable_tentRoot_sq,
    integral_add_right_eq_self (fun t : ℝ ↦ tentRoot t ^ 2) s, integral_tentRoot_sq,
    integral_const_mul]
  dsimp only [tentAutocorr]
  ring

private lemma tentAutocorr_le_one (s : ℝ) : tentAutocorr s ≤ 1 := by
  have hnonneg : 0 ≤ ∫ t : ℝ, (tentRoot (t + s) - tentRoot t) ^ 2 :=
    integral_nonneg fun t ↦ sq_nonneg _
  rw [integral_tentRoot_shift_sub_sq_eq] at hnonneg
  linarith

private lemma tentAutocorr_eq_of_mem_Icc_zero_six {s : ℝ} (hs0 : 0 ≤ s) (hs6 : s ≤ 6) :
    tentAutocorr s = 1 - s ^ 2 / 24 + s ^ 3 / 288 := by
  dsimp only [tentAutocorr]
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (-6 : ℝ) (6 - s) → tentRoot (t + s) * tentRoot t = 0 := by
    intro t ht
    by_cases ht1 : t < -6
    · rw [tentRoot_eq_zero_of_six_le_abs (t := t)
        (by linarith [abs_of_neg (by linarith : t < 0)]), mul_zero]
    · have ht2 : 6 - s < t := by
        by_contra hle
        exact ht ⟨not_lt.mp ht1, not_lt.mp hle⟩
      rw [tentRoot_eq_zero_of_six_le_abs (t := t + s)
        (by linarith [abs_of_pos (by linarith : 0 < t + s)]), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (-6 : ℝ) ≤ 6 - s)]
  have hcont : Continuous (fun t : ℝ ↦ tentRoot (t + s) * tentRoot t) :=
    (continuous_tentRoot.comp (continuous_id.add continuous_const)).mul continuous_tentRoot
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-6) (-s)) (hcont.intervalIntegrable (-s) (6 - s)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-s) 0) (hcont.intervalIntegrable 0 (6 - s))]
  have hp1 : ∫ t in (-6 : ℝ)..(-s), tentRoot (t + s) * tentRoot t =
      (6 - s) ^ 3 / 432 + s * (6 - s) ^ 2 / 288 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ tentRoot (t + s) * tentRoot t)
        (fun t : ℝ ↦ ((6 + t + s) / 12) * ((6 + t) / 12)) (Set.uIcc (-6 : ℝ) (-s)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith : (-6 : ℝ) ≤ -s)] at ht
      have hts_abs : |t + s| = -(t + s) := abs_of_nonpos (by linarith [ht.2])
      have ht_abs : |t| = -t := abs_of_nonpos (by linarith [ht.2, hs0])
      dsimp only
      rw [tentRoot_def, tentRoot_def, hts_abs, ht_abs, sub_neg_eq_add, sub_neg_eq_add,
        max_eq_left (by linarith [ht.1, hs0]), max_eq_left (by linarith [ht.1])]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (-6 : ℝ) (-s),
        HasDerivAt (fun u : ℝ ↦ (6 + u) ^ 3 / 432 + s * (6 + u) ^ 2 / 288)
          (((6 + t + s) / 12) * ((6 + t) / 12)) t := by
      intro t _
      have hd1 := (((hasDerivAt_id t).const_add 6).pow 3).div_const 432
      have hd2 := ((((hasDerivAt_id t).const_add 6).pow 2).const_mul s).div_const 288
      exact ((hd1.add hd2).congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦
        ((6 + t + s) / 12) * ((6 + t) / 12)).intervalIntegrable (-6) (-s))]
    ring
  have hp2 : ∫ t in (-s : ℝ)..0, tentRoot (t + s) * tentRoot t =
      s / 4 - s ^ 2 / 24 + s ^ 3 / 864 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ tentRoot (t + s) * tentRoot t)
        (fun t : ℝ ↦ ((6 - t - s) / 12) * ((6 + t) / 12)) (Set.uIcc (-s : ℝ) 0) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith : (-s : ℝ) ≤ 0)] at ht
      have hts_abs : |t + s| = t + s := abs_of_nonneg (by linarith [ht.1])
      have ht_abs : |t| = -t := abs_of_nonpos ht.2
      dsimp only
      rw [tentRoot_def, tentRoot_def, hts_abs, ht_abs, sub_neg_eq_add,
        max_eq_left (by linarith [ht.2, hs6]), max_eq_left (by linarith [ht.1, hs6])]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (-s : ℝ) 0,
        HasDerivAt (fun u : ℝ ↦ ((36 - 6 * s) * u - s * u ^ 2 / 2 - u ^ 3 / 3) / 144)
          (((6 - t - s) / 12) * ((6 + t) / 12)) t := by
      intro t _
      have hd1 := (hasDerivAt_id t).const_mul (36 - 6 * s)
      have hd2 := (((hasDerivAt_id t).pow 2).const_mul s).div_const 2
      have hd3 := ((hasDerivAt_id t).pow 3).div_const 3
      exact ((((hd1.sub hd2).sub hd3).div_const 144).congr_deriv
        (by dsimp; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦
        ((6 - t - s) / 12) * ((6 + t) / 12)).intervalIntegrable (-s) 0)]
    ring
  have hp3 : ∫ t in (0 : ℝ)..(6 - s), tentRoot (t + s) * tentRoot t =
      1 / 2 - s / 8 + s ^ 3 / 864 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ tentRoot (t + s) * tentRoot t)
        (fun t : ℝ ↦ ((6 - t - s) / 12) * ((6 - t) / 12)) (Set.uIcc (0 : ℝ) (6 - s)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 6 - s)] at ht
      have hts_abs : |t + s| = t + s := abs_of_nonneg (by linarith [ht.1, hs0])
      have ht_abs : |t| = t := abs_of_nonneg ht.1
      dsimp only
      rw [tentRoot_def, tentRoot_def, hts_abs, ht_abs,
        max_eq_left (by linarith [ht.2]), max_eq_left (by linarith [ht.2, hs0])]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (6 - s),
        HasDerivAt (fun u : ℝ ↦ -(6 - u) ^ 3 / 432 + s * (6 - u) ^ 2 / 288)
          (((6 - t - s) / 12) * ((6 - t) / 12)) t := by
      intro t _
      have hd1 := ((((hasDerivAt_id t).const_sub 6).pow 3).neg).div_const 432
      have hd2 := ((((hasDerivAt_id t).const_sub 6).pow 2).const_mul s).div_const 288
      exact ((hd1.add hd2).congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦
        ((6 - t - s) / 12) * ((6 - t) / 12)).intervalIntegrable 0 (6 - s))]
    ring
  rw [hp1, hp2, hp3]
  ring

/-- The one-dimensional $L^2$ translation difference of `tentRoot` is at most `s ^ 2 / 12`. -/
theorem integral_tentRoot_shift_sub_sq_le (s : ℝ) :
    ∫ t : ℝ, (tentRoot (t + s) - tentRoot t) ^ 2 ≤ s ^ 2 / 12 := by
  rw [integral_tentRoot_shift_sub_sq_eq]
  have hwlog : ∀ u : ℝ, 0 ≤ u → 2 * (1 - tentAutocorr u) ≤ u ^ 2 / 12 := by
    intro u hu
    rcases le_or_gt u 6 with hu6 | hu6
    · rw [tentAutocorr_eq_of_mem_Icc_zero_six hu hu6]
      have hu3 : 0 ≤ u ^ 3 := by positivity
      linarith
    · have hrho := tentAutocorr_nonneg u
      nlinarith
  rcases le_or_gt 0 s with hs | hs
  · exact hwlog s hs
  · have hneg := hwlog (-s) (by linarith)
    rwa [tentAutocorr_neg, neg_sq] at hneg

/-! ### 3. Product square-root $f(x)$ and cube density $F(x) = f(x)^2$ -/

/-- Multidimensional product square-root $f(x) := \prod_{k=1}^d b(x_k)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cubeTentRoot {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, tentRoot (x k)

/-- Definitional unfolding of `cubeTentRoot`. -/
theorem cubeTentRoot_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    cubeTentRoot x = ∏ k : Fin d, tentRoot (x k) := by
  rfl

/-- Multidimensional product probability density $F(x) := f(x)^2$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cubeDensity {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cubeTentRoot x ^ 2

/-- Definitional unfolding of `cubeDensity`. -/
theorem cubeDensity_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    cubeDensity x = cubeTentRoot x ^ 2 := by
  rfl

/-- `cubeDensity x` factors as $\prod_{k=1}^d b(x_k)^2$. -/
theorem cubeDensity_eq_prod_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    cubeDensity x = ∏ k : Fin d, tentRoot (x k) ^ 2 := by
  rw [cubeDensity_def, cubeTentRoot_def, Finset.prod_pow]

/-- `cubeTentRoot` is everywhere nonnegative. -/
theorem cubeTentRoot_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cubeTentRoot x :=
  Finset.prod_nonneg fun k _ ↦ tentRoot_nonneg (x k)

/-- `cubeDensity` is everywhere nonnegative. -/
theorem cubeDensity_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cubeDensity x :=
  sq_nonneg (cubeTentRoot x)

/-- Value of `cubeTentRoot` at the origin in dimension `d`. -/
theorem cubeTentRoot_zero (d : ℕ) :
    cubeTentRoot (0 : EuclideanSpace ℝ (Fin d)) = (1 / 2 : ℝ) ^ d := by
  simp [cubeTentRoot_def]

/-- Value of `cubeDensity` at the origin in dimension `d`. -/
theorem cubeDensity_zero (d : ℕ) :
    cubeDensity (0 : EuclideanSpace ℝ (Fin d)) = (1 / 4 : ℝ) ^ d := by
  rw [cubeDensity_def, cubeTentRoot_zero, ← pow_mul, mul_comm]
  have h14 : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rw [pow_mul, h14]

@[simp]
theorem cubeTentRoot_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    cubeTentRoot (-x) = cubeTentRoot x := by
  simp [cubeTentRoot_def]

@[simp]
theorem cubeDensity_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    cubeDensity (-x) = cubeDensity x := by
  simp [cubeDensity_def]

/-- `cubeTentRoot` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_cubeTentRoot (d : ℕ) : Continuous (cubeTentRoot (d := d)) := by
  rw [show (cubeTentRoot (d := d)) = fun x ↦ ∏ k : Fin d, tentRoot (x k) from
    funext cubeTentRoot_def]
  exact continuous_finsetProd Finset.univ fun k _ ↦
    continuous_tentRoot.comp (PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k).continuous

/-- `cubeDensity` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_cubeDensity (d : ℕ) : Continuous (cubeDensity (d := d)) :=
  (continuous_cubeTentRoot d).pow 2

/-- `cubeTentRoot` vanishes outside `cubeSet d`. -/
theorem cubeTentRoot_eq_zero_of_notMem_cubeSet {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ cubeSet d) : cubeTentRoot x = 0 := by
  rw [mem_cubeSet_iff_abs_le_six] at hx
  push Not at hx
  obtain ⟨k, hk⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ k) (tentRoot_eq_zero_of_six_le_abs hk.le)

/-- `cubeDensity` vanishes outside `cubeSet d`. -/
theorem cubeDensity_eq_zero_of_notMem_cubeSet {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ cubeSet d) : cubeDensity x = 0 := by
  rw [cubeDensity_def, cubeTentRoot_eq_zero_of_notMem_cubeSet hx, sq, zero_mul]

/-- The support of `cubeTentRoot` is contained in `cubeSet d`. -/
theorem support_cubeTentRoot_subset_cubeSet (d : ℕ) :
    Function.support (cubeTentRoot (d := d)) ⊆ cubeSet d := by
  intro x hx
  by_contra hnot
  exact hx (cubeTentRoot_eq_zero_of_notMem_cubeSet hnot)

/-- The support of `cubeDensity` is contained in `cubeSet d`. -/
theorem support_cubeDensity_subset_cubeSet (d : ℕ) :
    Function.support (cubeDensity (d := d)) ⊆ cubeSet d := by
  intro x hx
  by_contra hnot
  exact hx (cubeDensity_eq_zero_of_notMem_cubeSet hnot)

/-- The topological support `closure (Function.support cubeDensity)` is contained in
`cubeSet d`. -/
theorem closure_support_cubeDensity_subset_cubeSet (d : ℕ) :
    closure (Function.support (cubeDensity (d := d))) ⊆ cubeSet d :=
  closure_minimal (support_cubeDensity_subset_cubeSet d) (isClosed_cubeSet d)

/-- `cubeTentRoot` has compact support on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasCompactSupport_cubeTentRoot (d : ℕ) : HasCompactSupport (cubeTentRoot (d := d)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_cubeSet d)
    (support_cubeTentRoot_subset_cubeSet d)

/-- `cubeDensity` has compact support on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasCompactSupport_cubeDensity (d : ℕ) : HasCompactSupport (cubeDensity (d := d)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_cubeSet d)
    (support_cubeDensity_subset_cubeSet d)

/-- `cubeTentRoot ^ 2` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_cubeTentRoot_sq (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ cubeTentRoot x ^ 2) :=
  (continuous_cubeDensity d).integrable_of_hasCompactSupport (hasCompactSupport_cubeDensity d)

/-- `cubeDensity` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_cubeDensity (d : ℕ) : Integrable (cubeDensity (d := d)) :=
  integrable_cubeTentRoot_sq d

/-- `cubeDensity` integrates to `1` over `EuclideanSpace ℝ (Fin d)` for every `d : ℕ`. -/
theorem integral_cubeDensity (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), cubeDensity x = 1 := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [MeasurableEquiv.symm_symm] at hmp
  rw [← hmp.integral_comp']
  have heq : (fun y : Fin d → ℝ ↦ cubeDensity (MeasurableEquiv.toLp 2 (Fin d → ℝ) y)) =
      fun y : Fin d → ℝ ↦ ∏ k : Fin d, tentRoot (y k) ^ 2 := by
    ext y
    simp [cubeDensity_eq_prod_sq]
  rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_pow (f := fun t : ℝ ↦ tentRoot t ^ 2),
    integral_tentRoot_sq, one_pow]

/-- `cubeTentRoot ^ 2` integrates to `1` over `EuclideanSpace ℝ (Fin d)` for every `d : ℕ`. -/
theorem integral_cubeTentRoot_sq (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), cubeTentRoot x ^ 2 = 1 :=
  integral_cubeDensity d

/-- The first-moment integrand `cubeDensity x • x` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_id_smul_cubeDensity (d : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ cubeDensity x • x) :=
  ((continuous_cubeDensity d).smul continuous_id).integrable_of_hasCompactSupport
    (hasCompactSupport_cubeDensity d).smul_right

/-- `cubeDensity` has mean zero on `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_id_smul_cubeDensity (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), cubeDensity x • x = 0 := by
  have hneg : ∫ x : EuclideanSpace ℝ (Fin d), cubeDensity x • x =
      -(∫ x : EuclideanSpace ℝ (Fin d), cubeDensity x • x) := by
    conv_lhs =>
      rw [← integral_neg_eq_self (fun x : EuclideanSpace ℝ (Fin d) ↦ cubeDensity x • x) volume]
    simp_rw [cubeDensity_neg, smul_neg, integral_neg]
  ext k
  have hk := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) hneg
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hk ⊢
  linarith

/-! ### 4. Directional derivative energy -/

private noncomputable def cubeDirectionalFormula {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, v k * ∏ j : Fin d, if j = k then deriv tentRoot (y j) else tentRoot (y j)

private lemma ae_forall_coord_ne_breakpoints (d : ℕ) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : Fin d, x k ≠ -6 ∧ x k ≠ 0 ∧ x k ≠ 6 := by
  rw [ae_all_iff]
  intro k
  have hqmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x k)
      volume volume :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ (volume : Measure ℝ)) k).comp
      (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving
  have hnull : ∀ c : ℝ, ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x k ≠ c := by
    intro c
    have hset : {x : EuclideanSpace ℝ (Fin d) | ¬x k ≠ c} =
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹' {c} := by
      ext x
      simp
    rw [ae_iff, hset]
    exact hqmp.preimage_null (measure_singleton c)
  filter_upwards [hnull (-6), hnull 0, hnull 6] with x h1 h2 h3 using ⟨h1, h2, h3⟩

private lemma hasFDerivAt_cubeTentRoot_of_ne_breakpoints {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k : Fin d, x k ≠ -6 ∧ x k ≠ 0 ∧ x k ≠ 6) :
    HasFDerivAt cubeTentRoot
      (∑ k : Fin d, (∏ j ∈ Finset.univ.erase k, tentRoot (x j)) •
        (deriv tentRoot (x k) • PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k)) x := by
  rw [show (cubeTentRoot (d := d)) = fun y ↦ ∏ k : Fin d, tentRoot (y k) from
    funext cubeTentRoot_def]
  refine HasFDerivAt.finsetProd (u := Finset.univ) fun k _ ↦ ?_
  have hk_deriv : HasFDerivAt
      (tentRoot ∘ PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k)
      (deriv tentRoot (x k) • PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k) x :=
    HasDerivAt.comp_hasFDerivAt x
      (differentiableAt_tentRoot_of_ne_breakpoints (hx k).1 (hx k).2.1 (hx k).2.2).hasDerivAt
      (PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) k).hasFDerivAt
  exact hk_deriv

private lemma fderiv_cubeTentRoot_apply_of_ne_breakpoints {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (v : EuclideanSpace ℝ (Fin d))
    (hx : ∀ k : Fin d, x k ≠ -6 ∧ x k ≠ 0 ∧ x k ≠ 6) :
    fderiv ℝ cubeTentRoot x v = cubeDirectionalFormula v (WithLp.ofLp x) := by
  rw [(hasFDerivAt_cubeTentRoot_of_ne_breakpoints hx).fderiv]
  dsimp only [cubeDirectionalFormula]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, PiLp.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  have herase : ∏ j ∈ Finset.univ.erase k,
      (if j = k then deriv tentRoot (x j) else tentRoot (x j)) =
      ∏ j ∈ Finset.univ.erase k, tentRoot (x j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [herase]
  ring

private lemma lineDeriv_cubeTentRoot_apply_of_ne_breakpoints {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (v : EuclideanSpace ℝ (Fin d))
    (hx : ∀ k : Fin d, x k ≠ -6 ∧ x k ≠ 0 ∧ x k ≠ 6) :
    lineDeriv ℝ cubeTentRoot x v = cubeDirectionalFormula v (WithLp.ofLp x) := by
  rw [((hasFDerivAt_cubeTentRoot_of_ne_breakpoints hx).hasLineDerivAt v).lineDeriv,
    ← (hasFDerivAt_cubeTentRoot_of_ne_breakpoints hx).fderiv]
  exact fderiv_cubeTentRoot_apply_of_ne_breakpoints v hx

private lemma integrable_coord_factor_pair {d : ℕ} (k₁ k₂ j : Fin d) :
    Integrable (fun t : ℝ ↦
      (if j = k₁ then deriv tentRoot t else tentRoot t) *
        (if j = k₂ then deriv tentRoot t else tentRoot t)) := by
  split_ifs
  · simpa only [← sq] using integrable_deriv_tentRoot_sq
  · have hcomm : (fun t : ℝ ↦ deriv tentRoot t * tentRoot t) =
        fun t : ℝ ↦ tentRoot t * deriv tentRoot t := by
      ext t; ring
    rw [hcomm]
    exact integrable_tentRoot_mul_deriv_tentRoot
  · exact integrable_tentRoot_mul_deriv_tentRoot
  · simpa only [← sq] using integrable_tentRoot_sq

private lemma integrable_cubeDirectionalFormula_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : Fin d → ℝ ↦ cubeDirectionalFormula v y ^ 2) := by
  have heq : (fun y : Fin d → ℝ ↦ cubeDirectionalFormula v y ^ 2) =
      fun y : Fin d → ℝ ↦ ∑ k₁ : Fin d, ∑ k₂ : Fin d, (v k₁ * v k₂) *
        ∏ j : Fin d, (if j = k₁ then deriv tentRoot (y j) else tentRoot (y j)) *
          (if j = k₂ then deriv tentRoot (y j) else tentRoot (y j)) := by
    ext y
    dsimp only [cubeDirectionalFormula]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun k₁ _ ↦
    integrable_finsetSum Finset.univ fun k₂ _ ↦
      (Integrable.fintype_prod_dep fun j ↦ integrable_coord_factor_pair k₁ k₂ j).const_mul _

private lemma integral_cubeDirectionalFormula_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y : Fin d → ℝ, cubeDirectionalFormula v y ^ 2 = ‖v‖ ^ 2 / 12 := by
  have heq : (fun y : Fin d → ℝ ↦ cubeDirectionalFormula v y ^ 2) =
      fun y : Fin d → ℝ ↦ ∑ k₁ : Fin d, ∑ k₂ : Fin d, (v k₁ * v k₂) *
        ∏ j : Fin d, (if j = k₁ then deriv tentRoot (y j) else tentRoot (y j)) *
          (if j = k₂ then deriv tentRoot (y j) else tentRoot (y j)) := by
    ext y
    dsimp only [cubeDirectionalFormula]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hint : ∀ k₁ k₂ : Fin d, Integrable (fun y : Fin d → ℝ ↦ (v k₁ * v k₂) *
      ∏ j : Fin d, (if j = k₁ then deriv tentRoot (y j) else tentRoot (y j)) *
        (if j = k₂ then deriv tentRoot (y j) else tentRoot (y j))) volume :=
    fun k₁ k₂ ↦
      (Integrable.fintype_prod_dep fun j ↦ integrable_coord_factor_pair k₁ k₂ j).const_mul _
  rw [heq, integral_finsetSum Finset.univ fun k₁ _ ↦
    integrable_finsetSum Finset.univ fun k₂ _ ↦ hint k₁ k₂]
  have hinner : ∀ k₁ : Fin d,
      (∫ y : Fin d → ℝ, ∑ k₂ : Fin d, (v k₁ * v k₂) *
        ∏ j : Fin d, (if j = k₁ then deriv tentRoot (y j) else tentRoot (y j)) *
          (if j = k₂ then deriv tentRoot (y j) else tentRoot (y j))) = v k₁ ^ 2 / 12 := by
    intro k₁
    rw [integral_finsetSum Finset.univ fun k₂ _ ↦ hint k₁ k₂]
    have hterm : ∀ k₂ : Fin d,
        (∫ y : Fin d → ℝ, (v k₁ * v k₂) *
          ∏ j : Fin d, (if j = k₁ then deriv tentRoot (y j) else tentRoot (y j)) *
            (if j = k₂ then deriv tentRoot (y j) else tentRoot (y j))) =
          if k₂ = k₁ then v k₁ ^ 2 / 12 else 0 := by
      intro k₂
      rw [integral_const_mul, MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun j (t : ℝ) ↦
          (if j = k₁ then deriv tentRoot t else tentRoot t) *
            (if j = k₂ then deriv tentRoot t else tentRoot t))]
      by_cases hk : k₂ = k₁
      · subst hk
        simp only [↓reduceIte]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₂)]
        have hdiag : (∫ t : ℝ, (if k₂ = k₂ then deriv tentRoot t else tentRoot t) *
            (if k₂ = k₂ then deriv tentRoot t else tentRoot t)) = 1 / 12 := by
          simp only [↓reduceIte, ← sq, integral_deriv_tentRoot_sq]
        have hoff : ∏ j ∈ Finset.univ.erase k₂,
            (∫ t : ℝ, (if j = k₂ then deriv tentRoot t else tentRoot t) *
              (if j = k₂ then deriv tentRoot t else tentRoot t)) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hne : j ≠ k₂ := Finset.ne_of_mem_erase hj
          simp only [hne, ↓reduceIte, ← sq, integral_tentRoot_sq]
        rw [hdiag, hoff]
        ring
      · simp only [hk, ↓reduceIte]
        have hzero : ∏ j : Fin d, (∫ t : ℝ,
            (if j = k₁ then deriv tentRoot t else tentRoot t) *
              (if j = k₂ then deriv tentRoot t else tentRoot t)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k₁) ?_
          have hne : k₁ ≠ k₂ := Ne.symm hk
          simp only [↓reduceIte, hne]
          have hcomm : (fun t : ℝ ↦ deriv tentRoot t * tentRoot t) =
              fun t : ℝ ↦ tentRoot t * deriv tentRoot t := by
            ext t; ring
          rw [hcomm, integral_tentRoot_mul_deriv_tentRoot]
        rw [hzero, mul_zero]
    simp_rw [hterm]
    simp
  simp_rw [hinner, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]

/-- `(fderiv ℝ cubeTentRoot x v) ^ 2` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_fderiv_cubeTentRoot_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (fderiv ℝ cubeTentRoot x v) ^ 2) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      cubeDirectionalFormula v (WithLp.ofLp x) ^ 2) := by
    change Integrable ((fun y : Fin d → ℝ ↦ cubeDirectionalFormula v y ^ 2) ∘
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
      (integrable_cubeDirectionalFormula_sq v)
  refine hcomp.congr ?_
  filter_upwards [ae_forall_coord_ne_breakpoints d] with x hx
  rw [fderiv_cubeTentRoot_apply_of_ne_breakpoints v hx]

/-- Directional derivative energy identity:
$\int_{\mathbb{R}^d} (v \cdot \nabla f(x))^2 \, dx = \|v\|_2^2 / 12$. -/
theorem integral_fderiv_cubeTentRoot_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), (fderiv ℝ cubeTentRoot x v) ^ 2 = ‖v‖ ^ 2 / 12 := by
  have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦ (fderiv ℝ cubeTentRoot x v) ^ 2) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦ cubeDirectionalFormula v (WithLp.ofLp x) ^ 2 := by
    filter_upwards [ae_forall_coord_ne_breakpoints d] with x hx
    rw [fderiv_cubeTentRoot_apply_of_ne_breakpoints v hx]
  rw [integral_congr_ae hae]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  calc
    (∫ x : EuclideanSpace ℝ (Fin d), cubeDirectionalFormula v (WithLp.ofLp x) ^ 2) =
        ∫ y : Fin d → ℝ, cubeDirectionalFormula v y ^ 2 :=
      hmp.integral_comp' (fun y : Fin d → ℝ ↦ cubeDirectionalFormula v y ^ 2)
    _ = ‖v‖ ^ 2 / 12 := integral_cubeDirectionalFormula_sq v

/-- `(lineDeriv ℝ cubeTentRoot x v) ^ 2` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_lineDeriv_cubeTentRoot_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (lineDeriv ℝ cubeTentRoot x v) ^ 2) := by
  refine (integrable_fderiv_cubeTentRoot_sq v).congr ?_
  filter_upwards [ae_forall_coord_ne_breakpoints d] with x hx
  rw [fderiv_cubeTentRoot_apply_of_ne_breakpoints v hx,
    lineDeriv_cubeTentRoot_apply_of_ne_breakpoints v hx]

/-- Directional derivative energy identity in `lineDeriv` form:
$\int_{\mathbb{R}^d} (\partial_v f(x))^2 \, dx = \|v\|_2^2 / 12$. -/
theorem integral_lineDeriv_cubeTentRoot_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), (lineDeriv ℝ cubeTentRoot x v) ^ 2 = ‖v‖ ^ 2 / 12 := by
  rw [← integral_fderiv_cubeTentRoot_sq v]
  refine integral_congr_ae ?_
  filter_upwards [ae_forall_coord_ne_breakpoints d] with x hx
  rw [lineDeriv_cubeTentRoot_apply_of_ne_breakpoints v hx,
    fderiv_cubeTentRoot_apply_of_ne_breakpoints v hx]

/-! ### 5. Translation $L^2$ difference and continuous shift bound -/

private lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ s, a i ≤ 1 := Finset.prod_le_one₀ hs0 hs1
    have hak1 : a k ≤ 1 := h1 k (Finset.mem_insert_self k s)
    have hak0 : 0 ≤ a k := h0 k (Finset.mem_insert_self k s)
    have hih := ih hs0 hs1
    nlinarith

private lemma integrable_cubeTentRoot_shift_mul {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ cubeTentRoot (x + v) * cubeTentRoot x) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [MeasurableEquiv.symm_symm] at hmp
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have heq : ((fun x : EuclideanSpace ℝ (Fin d) ↦ cubeTentRoot (x + v) * cubeTentRoot x) ∘
      MeasurableEquiv.toLp 2 (Fin d → ℝ)) =
      fun y : Fin d → ℝ ↦ ∏ k : Fin d, tentRoot (y k + v k) * tentRoot (y k) := by
    ext y
    simp [cubeTentRoot_def, ← Finset.prod_mul_distrib]
  rw [heq]
  exact Integrable.fintype_prod_dep fun k ↦ integrable_tentRoot_shift_mul (v k)

private lemma integral_cubeTentRoot_shift_mul {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), cubeTentRoot (x + v) * cubeTentRoot x =
      ∏ k : Fin d, tentAutocorr (v k) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [MeasurableEquiv.symm_symm] at hmp
  rw [← hmp.integral_comp']
  have heq : (fun y : Fin d → ℝ ↦
      cubeTentRoot (MeasurableEquiv.toLp 2 (Fin d → ℝ) y + v) *
        cubeTentRoot (MeasurableEquiv.toLp 2 (Fin d → ℝ) y)) =
      fun y : Fin d → ℝ ↦ ∏ k : Fin d, tentRoot (y k + v k) * tentRoot (y k) := by
    ext y
    simp [cubeTentRoot_def, ← Finset.prod_mul_distrib]
  rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun k (t : ℝ) ↦ tentRoot (t + v k) * tentRoot t)]
  rfl

/-- `(cubeTentRoot (x + v) - cubeTentRoot x) ^ 2` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_cubeTentRoot_shift_sub_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        (cubeDensity (x + v) + cubeDensity x) - 2 * (cubeTentRoot (x + v) * cubeTentRoot x) := by
    ext x
    simp only [cubeDensity_def]
    ring
  rw [heq]
  exact (((integrable_cubeDensity d).comp_add_right v).add (integrable_cubeDensity d)).sub
    ((integrable_cubeTentRoot_shift_mul v).const_mul 2)

/-- Translation $L^2$ difference bound for `cubeTentRoot`:
$\int_{\mathbb{R}^d} (f(x + v) - f(x))^2 \, dx \le \|v\|_2^2 / 12$. -/
theorem integral_cubeTentRoot_shift_sub_sq_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2 ≤
      ‖v‖ ^ 2 / 12 := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2) =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        (cubeDensity (x + v) + cubeDensity x) - 2 * (cubeTentRoot (x + v) * cubeTentRoot x) := by
    ext x
    simp only [cubeDensity_def]
    ring
  have hadd : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      cubeDensity (x + v) + cubeDensity x) :=
    ((integrable_cubeDensity d).comp_add_right v).add (integrable_cubeDensity d)
  have hmul : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      2 * (cubeTentRoot (x + v) * cubeTentRoot x)) :=
    (integrable_cubeTentRoot_shift_mul v).const_mul 2
  rw [heq, integral_sub hadd hmul,
    integral_add ((integrable_cubeDensity d).comp_add_right v) (integrable_cubeDensity d),
    integral_add_right_eq_self (cubeDensity (d := d)) v, integral_cubeDensity d,
    integral_const_mul, integral_cubeTentRoot_shift_mul v]
  have hprod : 1 - ∏ k : Fin d, tentAutocorr (v k) ≤ ∑ k : Fin d, (1 - tentAutocorr (v k)) :=
    one_sub_prod_le_sum_one_sub Finset.univ (fun k ↦ tentAutocorr (v k))
      (fun k _ ↦ tentAutocorr_nonneg (v k)) (fun k _ ↦ tentAutocorr_le_one (v k))
  calc
    1 + 1 - 2 * ∏ k : Fin d, tentAutocorr (v k)
      = 2 * (1 - ∏ k : Fin d, tentAutocorr (v k)) := by ring
    _ ≤ 2 * ∑ k : Fin d, (1 - tentAutocorr (v k)) := by linarith
    _ = ∑ k : Fin d, 2 * (1 - tentAutocorr (v k)) := by rw [Finset.mul_sum]
    _ ≤ ∑ k : Fin d, (v k) ^ 2 / 12 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← integral_tentRoot_shift_sub_sq_eq]
      exact integral_tentRoot_shift_sub_sq_le (v k)
    _ = ‖v‖ ^ 2 / 12 := by
      rw [← Finset.sum_div, EuclideanSpace.real_norm_sq_eq]

/-- `|cubeDensity (x + v) - cubeDensity x|` is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_abs_cubeDensity_shift_sub {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |cubeDensity (x + v) - cubeDensity x|) :=
  (((integrable_cubeDensity d).comp_add_right v).sub (integrable_cubeDensity d)).abs

private lemma half_abs_sq_sub_sq_le_weighted {s f₁ f₂ : ℝ} (hs : 0 < s)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) :
    (1 / 2 : ℝ) * |f₁ ^ 2 - f₂ ^ 2| ≤
      (1 / (2 * s)) * (f₁ - f₂) ^ 2 + (s / 4) * (f₁ ^ 2 + f₂ ^ 2) := by
  have habs : |f₁ ^ 2 - f₂ ^ 2| = |f₁ - f₂| * (f₁ + f₂) := by
    have hfac : f₁ ^ 2 - f₂ ^ 2 = (f₁ - f₂) * (f₁ + f₂) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg hf₁ hf₂)]
  rw [habs]
  have hnum : 2 * s * (|f₁ - f₂| * (f₁ + f₂)) ≤
      2 * (f₁ - f₂) ^ 2 + s ^ 2 * (f₁ ^ 2 + f₂ ^ 2) := by
    nlinarith [sq_nonneg (2 * |f₁ - f₂| - s * (f₁ + f₂)), sq_nonneg (s * (f₁ - f₂)),
      sq_abs (f₁ - f₂)]
  have hdiv := (div_le_div_iff_of_pos_right (by positivity : 0 < 4 * s)).mpr hnum
  have hlhs : (1 / 2 : ℝ) * (|f₁ - f₂| * (f₁ + f₂)) =
      2 * s * (|f₁ - f₂| * (f₁ + f₂)) / (4 * s) := by
    field_simp
    ring
  have hrhs : (1 / (2 * s)) * (f₁ - f₂) ^ 2 + (s / 4) * (f₁ ^ 2 + f₂ ^ 2) =
      (2 * (f₁ - f₂) ^ 2 + s ^ 2 * (f₁ ^ 2 + f₂ ^ 2)) / (4 * s) := by
    field_simp
    ring
  rw [hlhs, hrhs]
  exact hdiv

/-- Intermediate Cauchy--Schwarz bound for the shift statistical distance:
$$\frac{1}{2} \int_{\mathbb{R}^d} |F(x + v) - F(x)| \, dx
  \le \left(\int_{\mathbb{R}^d} (f(x + v) - f(x))^2 \, dx\right)^{1/2}.$$ -/
theorem half_integral_abs_cubeDensity_shift_sub_le_sqrt {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), |cubeDensity (x + v) - cubeDensity x| ≤
      Real.sqrt
        (∫ x : EuclideanSpace ℝ (Fin d), (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2) := by
  set E : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2
  have hE_nonneg : 0 ≤ E := integral_nonneg fun x ↦ sq_nonneg _
  rcases eq_or_lt_of_le hE_nonneg with hE0 | hE_pos
  · have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
        (integrable_cubeTentRoot_shift_sub_sq v)).mp hE0.symm
    have habs_ae : (fun x : EuclideanSpace ℝ (Fin d) ↦
        |cubeDensity (x + v) - cubeDensity x|) =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      have hsub : cubeTentRoot (x + v) - cubeTentRoot x = 0 := sq_eq_zero_iff.mp hx
      have heq_f : cubeTentRoot (x + v) = cubeTentRoot x := sub_eq_zero.mp hsub
      simp [cubeDensity_def, heq_f]
    rw [← hE0, Real.sqrt_zero, integral_congr_ae habs_ae, Pi.zero_def, integral_zero, mul_zero]
  · set s : ℝ := Real.sqrt E
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hE_pos
    have hs_sq : s ^ 2 = E := Real.sq_sqrt hE_nonneg
    rw [← integral_const_mul]
    have hpart1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 / (2 * s)) * (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2) :=
      (integrable_cubeTentRoot_shift_sub_sq v).const_mul _
    have hsum_dens : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        cubeDensity (x + v) + cubeDensity x) :=
      ((integrable_cubeDensity d).comp_add_right v).add (integrable_cubeDensity d)
    have hpart2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (s / 4) * (cubeDensity (x + v) + cubeDensity x)) :=
      hsum_dens.const_mul _
    have hrhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 / (2 * s)) * (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2 +
          (s / 4) * (cubeDensity (x + v) + cubeDensity x)) :=
      hpart1.add hpart2
    calc
      (∫ x : EuclideanSpace ℝ (Fin d),
          (1 / 2 : ℝ) * |cubeDensity (x + v) - cubeDensity x|) ≤
          ∫ x : EuclideanSpace ℝ (Fin d),
            ((1 / (2 * s)) * (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2 +
              (s / 4) * (cubeDensity (x + v) + cubeDensity x)) := by
        refine integral_mono ((integrable_abs_cubeDensity_shift_sub v).const_mul _) hrhs_int
          fun x ↦ ?_
        simpa only [cubeDensity_def] using
          half_abs_sq_sub_sq_le_weighted hs_pos (cubeTentRoot_nonneg (x + v))
            (cubeTentRoot_nonneg x)
      _ = (1 / (2 * s)) * E + (s / 4) * (1 + 1) := by
        rw [integral_add hpart1 hpart2, integral_const_mul, integral_const_mul,
          integral_add ((integrable_cubeDensity d).comp_add_right v) (integrable_cubeDensity d),
          integral_add_right_eq_self (cubeDensity (d := d)) v, integral_cubeDensity d]
      _ = s := by
        rw [← hs_sq]
        field_simp
        ring

/-- Continuous shift statistical-distance bound:
$$\frac{1}{2} \int_{\mathbb{R}^d} |F(x + v) - F(x)| \, dx \le \frac{\|v\|_2}{\sqrt{12}}.$$ -/
theorem half_integral_abs_cubeDensity_shift_sub_le {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), |cubeDensity (x + v) - cubeDensity x| ≤
      ‖v‖ / Real.sqrt 12 := by
  calc
    (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), |cubeDensity (x + v) - cubeDensity x|
      ≤ Real.sqrt (∫ x : EuclideanSpace ℝ (Fin d), (cubeTentRoot (x + v) - cubeTentRoot x) ^ 2) :=
        half_integral_abs_cubeDensity_shift_sub_le_sqrt v
    _ ≤ Real.sqrt (‖v‖ ^ 2 / 12) :=
        Real.sqrt_le_sqrt (integral_cubeTentRoot_shift_sub_sq_le v)
    _ = ‖v‖ / Real.sqrt 12 := by
        rw [Real.sqrt_div (sq_nonneg ‖v‖), Real.sqrt_sq (norm_nonneg v)]

/-- Subtracted-shift statistical-distance bound:
$$\frac{1}{2} \int_{\mathbb{R}^d} |F(x - v) - F(x)| \, dx \le \frac{\|v\|_2}{\sqrt{12}}.$$ -/
theorem half_integral_abs_cubeDensity_sub_shift_le {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), |cubeDensity (x - v) - cubeDensity x| ≤
      ‖v‖ / Real.sqrt 12 := by
  simpa only [sub_eq_add_neg, norm_neg] using half_integral_abs_cubeDensity_shift_sub_le (-v)

private lemma inv_sqrt_twelve_le_one_third : (1 : ℝ) / Real.sqrt 12 ≤ 1 / 3 := by
  have h3_le : (3 : ℝ) ≤ Real.sqrt 12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) h3_le

/-- For every vector `v` in the Euclidean unit ball (`‖v‖ ≤ 1`), the continuous shift statistical
distance of `cubeDensity` is at most `1 / 3`. -/
theorem half_integral_abs_cubeDensity_shift_sub_le_one_third {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) :
    (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), |cubeDensity (x + v) - cubeDensity x| ≤
      1 / 3 := by
  calc
    (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d), |cubeDensity (x + v) - cubeDensity x|
      ≤ ‖v‖ / Real.sqrt 12 := half_integral_abs_cubeDensity_shift_sub_le v
    _ ≤ 1 / Real.sqrt 12 := by gcongr
    _ ≤ 1 / 3 := inv_sqrt_twelve_le_one_third

/-- Existence of a continuous, origin-symmetric probability density supported on $[-6, 6]^d$
whose shift statistical distance along any $v \in \mathbb{R}^d$ is at most
$\|v\|_2 / \sqrt{12}$. -/
theorem exists_continuous_cube_density (d : ℕ) :
    ∃ F : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous F ∧
      (∀ x, 0 ≤ F x) ∧
      Integrable F ∧
      (∫ x, F x = 1) ∧
      (∀ x ∉ cubeSet d, F x = 0) ∧
      (∀ x, F (-x) = F x) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        (1 / 2 : ℝ) * ∫ x, |F (x + v) - F x| ≤ ‖v‖ / Real.sqrt 12 :=
  ⟨cubeDensity (d := d), continuous_cubeDensity d, cubeDensity_nonneg, integrable_cubeDensity d,
    integral_cubeDensity d, fun _ hx ↦ cubeDensity_eq_zero_of_notMem_cubeSet hx, cubeDensity_neg,
    half_integral_abs_cubeDensity_shift_sub_le⟩

/-! ### 6. Concrete three-dimensional non-vacuity benchmarks -/

/-- Value of `cubeTentRoot` at the origin in $\mathbb{R}^3$. -/
theorem cubeTentRoot_zero_fin3 :
    cubeTentRoot (0 : EuclideanSpace ℝ (Fin 3)) = 1 / 8 := by
  rw [cubeTentRoot_zero]
  norm_num

/-- Value of `cubeDensity` at the origin in $\mathbb{R}^3$. -/
theorem cubeDensity_zero_fin3 :
    cubeDensity (0 : EuclideanSpace ℝ (Fin 3)) = 1 / 64 := by
  rw [cubeDensity_zero]
  norm_num

/-- Along the standard unit vector $e_0 \in \mathbb{R}^3$, the shift statistical distance of
`cubeDensity` is strictly positive and bounded above by $1 / \sqrt{12}$. -/
theorem half_integral_abs_cubeDensity_shift_single_fin3_bounds :
    let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    0 < (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3), |cubeDensity (x + v) - cubeDensity x| ∧
      (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 3), |cubeDensity (x + v) - cubeDensity x| ≤
        1 / Real.sqrt 12 := by
  intro v
  constructor
  · have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin 3), |cubeDensity (x + v) - cubeDensity x| := by
      refine integral_pos_of_integrable_nonneg_ne_zero (x := 0)
        (((continuous_cubeDensity 3).comp (continuous_id.add continuous_const)).sub
          (continuous_cubeDensity 3)).abs
        (integrable_abs_cubeDensity_shift_sub v)
        (fun x ↦ abs_nonneg _) ?_
      rw [zero_add, cubeDensity_zero_fin3]
      have hvval : cubeDensity v = 25 / 2304 := by
        rw [cubeDensity_def, cubeTentRoot_def, Fin.prod_univ_three]
        have h0 : v 0 = 1 := by simp [v]
        have h1 : v 1 = 0 := by simp [v]
        have h2 : v 2 = 0 := by simp [v]
        rw [h0, h1, h2, tentRoot_zero]
        have ht1 : tentRoot 1 = 5 / 12 := by
          rw [tentRoot_def, abs_of_pos (by norm_num : (0 : ℝ) < 1)]
          norm_num
        rw [ht1]
        norm_num
      rw [hvval]
      norm_num
    linarith
  · have hnorm : ‖v‖ = 1 := by simp [v]
    simpa only [hnorm] using half_integral_abs_cubeDensity_shift_sub_le v

end Papers.arxiv_2609_20979
