/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Xun Qian,
   Peter Richtárik, "Broximal Alignment for Global Non-Convex Optimization", arXiv:2604.13483,
   https://arxiv.org/abs/2604.13483. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_13483/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2604_13483.Basic
public import Papers.arxiv_2604_13483.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Geometric Alignment Characterization and Toy Examples

Formalizes the midpoint-ball geometric equivalence for Assumption 1, the illustrative non-convex
examples from Section 3.2 and Appendix B.1, and the closed-set lowering construction.

## Main declarations

- `xInner_le_zero_iff_mem_midpoint_xBall`: midpoint-ball equivalence for Assumption 1.
- `sinAbsFun`, `sinAbsFun_inBroximalAligned`, `sinAbsFun_exists_localMin_periodic`,
  `sinAbsFun_not_convex`: $f(x) = |x| + 10\sin(x)$ is non-convex with infinitely many non-global
  local minima spaced by $2\pi$ and belongs to $\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$
  for $t \ge 2\pi$.
- `puncturedNormSq`, `puncturedNormSq_globalMinimizers`,
  `puncturedNormSq_not_isConnected_globalMinimizers`, `puncturedNormSq_inBroximalAligned`:
  punctured squared-norm objective with disconnected minimizer set $\{0, a\}$.
- `lowerOnClosed`, `lowerOnClosed_properties`, `lowerOnClosed_inBroximalAligned`: closed-set
  lowering preserves properness, lower semicontinuity, and Broximal Alignment.

## Source correspondence

Read against `example_paper.tex` (`arXiv:2604.13483`): Section 3.1, Section 3.2, Appendix B.1.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2604_13483

/-! ### Geometric midpoint ball characterization for Assumption 1 -/

section GeometricCharacterization

variable {d : ℕ}

/-- The alignment inequality $\langle x - u, x_\star - u \rangle_{\mathbf{X}} \le 0$ holds iff
$u \in \mathcal{B}_{\mathbf{X}}(\frac{1}{2}(x + x_\star),
\frac{1}{2}\|x - x_\star\|_{\mathbf{X}})$. -/
theorem xInner_le_zero_iff_mem_midpoint_xBall {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.PosDef) (x u xStar : EuclideanSpace ℝ (Fin d)) :
    xInner X (x - u) (xStar - u) ≤ 0 ↔
      u ∈ xBall X ((1 / 2 : ℝ) • (x + xStar)) ((1 / 2 : ℝ) * xNorm X (x - xStar)) := by
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (x + xStar)
  let r : ℝ := (1 / 2 : ℝ) * xNorm X (x - xStar)
  let b : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (x - xStar)
  let a : EuclideanSpace ℝ (Fin d) := u - m
  have hr_nonneg : 0 ≤ r := mul_nonneg (by norm_num) (xNorm_nonneg X (x - xStar))
  have hxu : x - u = b - a := by dsimp [a, b, m]; module
  have hxsu : xStar - u = -b - a := by dsimp [a, b, m]; module
  have hbn : xNorm X b = r := by
    dsimp [b, r]; rw [xNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hinner : xInner X (x - u) (xStar - u) = xNorm X a ^ 2 - r ^ 2 := by
    simp only [hxu, hxsu, xInner_sub_left, xInner_sub_right, xInner_neg_right]
    rw [xInner_comm hX b a, ← xNorm_sq hX a, ← xNorm_sq hX b, hbn]; ring
  rw [mem_xBall_iff, hinner, sub_nonpos]
  change xNorm X a ^ 2 ≤ r ^ 2 ↔ xNorm X a ≤ r
  exact ⟨fun h ↦ by nlinarith [xNorm_nonneg X a, hr_nonneg],
    fun h ↦ pow_le_pow_left₀ (xNorm_nonneg X a) h 2⟩

end GeometricCharacterization

/-! ### Private one-dimensional Euclidean helpers -/

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫ = u 0 * v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [mul_comm]

/-! ### Non-convex one-dimensional example $f(x) = |x| + 10\sin(x)$ -/

section SinAbsExample

/-- The one-dimensional non-convex objective $f(x) = |x| + 10 \sin(x)$ lifted to `EReal`. -/
noncomputable def sinAbsFun (x : EuclideanSpace ℝ (Fin 1)) : EReal :=
  ((|x 0| + 10 * Real.sin (x 0) : ℝ) : EReal)

/-- Definitional evaluation of `sinAbsFun`. -/
theorem sinAbsFun_apply (x : EuclideanSpace ℝ (Fin 1)) :
    sinAbsFun x = ((|x 0| + 10 * Real.sin (x 0) : ℝ) : EReal) := by rfl

private noncomputable def sinAbsReal (r : ℝ) : ℝ := |r| + 10 * Real.sin r

private lemma continuous_sinAbsReal : Continuous sinAbsReal :=
  continuous_abs.add (continuous_const.mul Real.continuous_sin)

private lemma sinAbsReal_sub_two_pi_lt {r : ℝ} (hr : Real.pi < r) :
    sinAbsReal (r - 2 * Real.pi) < sinAbsReal r := by
  have habs : |r - 2 * Real.pi| < |r| := by
    rw [abs_of_pos (by linarith [Real.pi_pos] : 0 < r), abs_lt]
    constructor <;> linarith [Real.pi_pos]
  dsimp [sinAbsReal]; rw [Real.sin_sub_two_pi]; linarith [Real.pi_pos]

private lemma sinAbsReal_add_two_pi_lt {r : ℝ} (hr : r < -Real.pi) :
    sinAbsReal (r + 2 * Real.pi) < sinAbsReal r := by
  have habs : |r + 2 * Real.pi| < |r| := by
    rw [abs_of_neg (by linarith [Real.pi_pos] : r < 0), abs_lt]
    constructor <;> linarith [Real.pi_pos]
  dsimp [sinAbsReal]; rw [Real.sin_add_two_pi]; linarith [Real.pi_pos]

private lemma sinAbsReal_neg_pi_div_two : sinAbsReal (-Real.pi / 2) = Real.pi / 2 - 10 := by
  dsimp [sinAbsReal]
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, abs_neg,
    abs_of_pos (by linarith [Real.pi_pos]), Real.sin_neg, Real.sin_pi_div_two]
  ring

private lemma sin_add_nat_mul_two_pi (y : ℝ) (k : ℕ) :
    Real.sin (y + 2 * Real.pi * k) = Real.sin y := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; rw [mul_add, mul_one, ← add_assoc, Real.sin_add_two_pi, ih]

private lemma sinAbsReal_sub_nat_mul_two_pi {r : ℝ} (hr : r < 0) (k : ℕ) :
    sinAbsReal (r - 2 * Real.pi * k) = sinAbsReal r + 2 * Real.pi * k := by
  have hk_nonneg : (0 : ℝ) ≤ 2 * Real.pi * k := by positivity
  have hsin : Real.sin (r - 2 * Real.pi * k) = Real.sin r := by
    simpa [sub_add_cancel] using (sin_add_nat_mul_two_pi (r - 2 * Real.pi * k) k).symm
  dsimp [sinAbsReal]
  rw [abs_of_neg (by linarith : r - 2 * Real.pi * k < 0), abs_of_neg hr, hsin]
  ring

private lemma exists_sinAbsReal_globalMin :
    ∃ rStar ∈ Ioo (-Real.pi) 0, ∀ r : ℝ, sinAbsReal rStar ≤ sinAbsReal r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨rStar, hrStar_mem, hrStar_min⟩ :=
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_isMinOn
      ⟨0, by linarith, by linarith⟩ continuous_sinAbsReal.continuousOn
  have hrStar_le_half : sinAbsReal rStar ≤ Real.pi / 2 - 10 := by
    rw [← sinAbsReal_neg_pi_div_two]; exact hrStar_min ⟨by linarith, by linarith⟩
  have hge_outside : ∀ r : ℝ, Real.pi ≤ |r| → Real.pi / 2 - 10 < sinAbsReal r := fun r hr ↦ by
    have hsin : -1 ≤ Real.sin r := Real.neg_one_le_sin r; dsimp [sinAbsReal]; linarith
  have hge_nonneg : ∀ r ∈ Icc 0 Real.pi, Real.pi / 2 - 10 < sinAbsReal r := fun r hr ↦ by
    have hsin : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2
    dsimp [sinAbsReal]; linarith [Real.pi_lt_four, abs_nonneg r]
  have hrStar_gt : -Real.pi < rStar := by
    by_contra hle; push Not at hle
    linarith [hge_outside rStar (by rw [abs_of_neg (by linarith : rStar < 0)]; linarith)]
  have hrStar_lt : rStar < 0 := by
    by_contra hge; push Not at hge; linarith [hge_nonneg rStar ⟨hge, hrStar_mem.2⟩]
  refine ⟨rStar, ⟨hrStar_gt, hrStar_lt⟩, fun r ↦ ?_⟩
  by_cases hr : r ∈ Icc (-Real.pi) Real.pi
  · exact hrStar_min hr
  · rw [mem_Icc, not_and_or, not_le, not_le] at hr
    refine le_of_lt (lt_of_le_of_lt hrStar_le_half (hge_outside r ?_))
    rcases hr with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- `sinAbsFun` has infinitely many local minimizers spaced every $2\pi$, all of which except
the global minimizer are strictly suboptimal. -/
theorem sinAbsFun_exists_localMin_periodic :
    ∃ rStar ∈ Ioo (-Real.pi) 0,
      (∀ k : ℕ, IsLocalMin sinAbsFun (WithLp.toLp 2 (fun _ ↦ rStar - 2 * Real.pi * k))) ∧
      (∀ k : ℕ, 1 ≤ k →
        WithLp.toLp 2 (fun _ ↦ rStar - 2 * Real.pi * k) ∉ globalMinimizers sinAbsFun) := by
  obtain ⟨rStar, hrStar_Ioo, hrStar_min⟩ := exists_sinAbsReal_globalMin
  refine ⟨rStar, hrStar_Ioo, fun k ↦ ?_, fun k hk hmin ↦ ?_⟩
  · have hopen : IsOpen ((EuclideanSpace.proj (0 : Fin 1)) ⁻¹'
        Ioo (-Real.pi - 2 * Real.pi * k) (-(2 * Real.pi * k))) :=
      isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    have hmem : WithLp.toLp 2 (fun _ : Fin 1 ↦ rStar - 2 * Real.pi * k) ∈
        (EuclideanSpace.proj (0 : Fin 1)) ⁻¹'
          Ioo (-Real.pi - 2 * Real.pi * k) (-(2 * Real.pi * k)) := by
      change rStar - 2 * Real.pi * k ∈ Ioo (-Real.pi - 2 * Real.pi * k) (-(2 * Real.pi * k))
      exact ⟨by linarith [hrStar_Ioo.1], by linarith [hrStar_Ioo.2]⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    change z 0 ∈ Ioo (-Real.pi - 2 * Real.pi * k) (-(2 * Real.pi * k)) at hz
    have hc_eq := sinAbsReal_sub_nat_mul_two_pi hrStar_Ioo.2 k
    have hz_eq : sinAbsReal (z 0) = sinAbsReal (z 0 + 2 * Real.pi * k) + 2 * Real.pi * k := by
      simpa [add_sub_cancel_right] using
        sinAbsReal_sub_nat_mul_two_pi (by linarith [hz.2] : z 0 + 2 * Real.pi * k < 0) k
    change ((sinAbsReal (rStar - 2 * Real.pi * k) : ℝ) : EReal) ≤ ((sinAbsReal (z 0) : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff, hc_eq, hz_eq]
    linarith [hrStar_min (z 0 + 2 * Real.pi * k)]
  · have hle : sinAbsReal (rStar - 2 * Real.pi * k) ≤ sinAbsReal rStar :=
      EReal.coe_le_coe_iff.mp
        ((mem_globalMinimizers_iff.mp hmin).2 (WithLp.toLp 2 (fun _ ↦ rStar)))
    have hk_pos : (0 : ℝ) < 2 * Real.pi * k :=
      mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hk)
    linarith [sinAbsReal_sub_nat_mul_two_pi hrStar_Ioo.2 k, hk_pos]

/-- `sinAbsFun` (as a real-valued objective) is not convex on $\mathbb{R}$. -/
theorem sinAbsFun_not_convex :
    ¬ ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (sinAbsFun x).toReal) := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -Real.pi / 2)
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 3 * Real.pi / 2)
  have hmid := hconv.2 (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hxy_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = WithLp.toLp 2 (fun _ ↦ Real.pi / 2) := by
    ext i; fin_cases i
    change (1 / 2 : ℝ) * (-Real.pi / 2) + (1 / 2 : ℝ) * (3 * Real.pi / 2) = Real.pi / 2; ring
  have hval : ∀ z : EuclideanSpace ℝ (Fin 1), (sinAbsFun z).toReal = sinAbsReal (z 0) :=
    fun z ↦ by rw [sinAbsFun_apply, EReal.toReal_coe]; rfl
  have hx_val : sinAbsReal (x 0) = Real.pi / 2 - 10 := by
    simpa [x] using sinAbsReal_neg_pi_div_two
  have hy_val : sinAbsReal (y 0) = 3 * Real.pi / 2 - 10 := by
    change |3 * Real.pi / 2| + 10 * Real.sin (3 * Real.pi / 2) = 3 * Real.pi / 2 - 10
    rw [abs_of_pos (by linarith), show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]; ring
  have hm_val : sinAbsReal (Real.pi / 2) = Real.pi / 2 + 10 := by
    change |Real.pi / 2| + 10 * Real.sin (Real.pi / 2) = Real.pi / 2 + 10
    rw [abs_of_pos (by linarith), Real.sin_pi_div_two]; ring
  rw [hxy_eq] at hmid; dsimp only at hmid; rw [hval, hval, hval] at hmid
  change sinAbsReal (Real.pi / 2) ≤ (1 / 2 : ℝ) * sinAbsReal (x 0) +
    (1 / 2 : ℝ) * sinAbsReal (y 0) at hmid
  rw [hm_val, hx_val, hy_val] at hmid; linarith [Real.pi_lt_four]

/-- For every radius $t \ge 2\pi$, the function $f(x) = |x| + 10\sin(x)$ belongs to
$\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$. -/
theorem sinAbsFun_inBroximalAligned {t : ℝ} (ht : 2 * Real.pi ≤ t) :
    InBroximalAligned (1 : Matrix (Fin 1) (Fin 1) ℝ) t sinAbsFun := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hprop : VariationalAnalysis.IsProperPotential sinAbsFun :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun z ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hlsc : LowerSemicontinuous sinAbsFun :=
    (continuous_coe_real_ereal.comp (continuous_sinAbsReal.comp
      (EuclideanSpace.proj (0 : Fin 1)).continuous)).lowerSemicontinuous
  obtain ⟨rStar, hrStar_Ioo, hrStar_min⟩ := exists_sinAbsReal_globalMin
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ rStar)
  have hxStar_min : xStar ∈ globalMinimizers sinAbsFun :=
    mem_globalMinimizers_iff.mpr
      ⟨EReal.coe_ne_top _, fun y ↦ EReal.coe_le_coe_iff.mpr (hrStar_min (y 0))⟩
  have hbrox_real : ∀ {x u : EuclideanSpace ℝ (Fin 1)}, u ∈ brox 1 t sinAbsFun x →
      ∀ r : ℝ, |r - x 0| ≤ t → sinAbsReal (u 0) ≤ sinAbsReal r := fun {x u} hu r hr ↦ by
    have hy_ball : WithLp.toLp 2 (fun _ ↦ r) ∈ xBall 1 x t := by
      rw [mem_xBall_iff, xNorm_one, norm_fin1]; simpa using hr
    exact EReal.coe_le_coe_iff.mp ((mem_brox_iff.mp hu).2 _ hy_ball)
  have has1 : SatisfiesAs1 (1 : Matrix (Fin 1) (Fin 1) ℝ) t sinAbsFun := by
    rw [satisfiesAs1_iff]
    refine ⟨xStar, satisfiesAs1At_iff.mpr ⟨hxStar_min, fun x hx u hu ↦ ?_⟩⟩
    have hx_far : t < |x 0 - rStar| := by
      have hnot := hx.2; rw [mem_globalMinimizers_add_xBall_iff] at hnot
      have hxStar_not : xStar ∉ xBall 1 x t := fun hb ↦ hnot ⟨xStar, hxStar_min, hb⟩
      rw [mem_xBall_iff, xNorm_one, norm_fin1, PiLp.sub_apply, abs_sub_comm] at hxStar_not
      exact lt_of_not_ge hxStar_not
    have hu_ball : |u 0 - x 0| ≤ t := by
      have hb := (mem_brox_iff.mp hu).1
      rwa [mem_xBall_iff, xNorm_one, norm_fin1, PiLp.sub_apply] at hb
    rw [xInner_one, inner_fin1, PiLp.sub_apply, PiLp.sub_apply]
    change (x 0 - u 0) * (rStar - u 0) ≤ 0
    rw [lt_abs] at hx_far
    rcases hx_far with hright | hleft
    · have hu_gt : rStar < u 0 := by linarith [(abs_le.mp hu_ball).1]
      have hu_le : u 0 ≤ x 0 := by
        by_contra hgt; push Not at hgt
        have hstep : |(u 0 - 2 * Real.pi) - x 0| ≤ t := by
          rw [abs_le]; constructor <;> linarith [(abs_le.mp hu_ball).2]
        linarith [hbrox_real hu (u 0 - 2 * Real.pi) hstep,
          sinAbsReal_sub_two_pi_lt (by linarith [hrStar_Ioo.1] : Real.pi < u 0)]
      nlinarith
    · have hu_lt : u 0 < rStar := by linarith [(abs_le.mp hu_ball).2]
      have hu_ge : x 0 ≤ u 0 := by
        by_contra hlt; push Not at hlt
        have hstep : |(u 0 + 2 * Real.pi) - x 0| ≤ t := by
          rw [abs_le]; constructor <;> linarith [(abs_le.mp hu_ball).1]
        linarith [hbrox_real hu (u 0 + 2 * Real.pi) hstep,
          sinAbsReal_add_two_pi_lt (by linarith [hrStar_Ioo.2] : u 0 < -Real.pi)]
      nlinarith
  have has2 : SatisfiesAs2 (1 : Matrix (Fin 1) (Fin 1) ℝ) t sinAbsFun := by
    rw [satisfiesAs2_iff]; intro x _ hbrox
    have hx_mem : x ∈ brox 1 t sinAbsFun x := by rw [hbrox]; exact mem_singleton x
    by_cases hgt : Real.pi < x 0
    · have hball : |(x 0 - 2 * Real.pi) - x 0| ≤ t := by
        simpa [abs_neg, abs_of_pos (by linarith : 0 < 2 * Real.pi)] using ht
      linarith [hbrox_real hx_mem (x 0 - 2 * Real.pi) hball, sinAbsReal_sub_two_pi_lt hgt]
    · by_cases hlt : x 0 < -Real.pi
      · have hball : |(x 0 + 2 * Real.pi) - x 0| ≤ t := by
          simpa [abs_of_pos (by linarith : 0 < 2 * Real.pi)] using ht
        linarith [hbrox_real hx_mem (x 0 + 2 * Real.pi) hball, sinAbsReal_add_two_pi_lt hlt]
      · push Not at hgt hlt
        have hxStar_ball : xStar ∈ xBall 1 x t := by
          rw [mem_xBall_iff, xNorm_one, norm_fin1, PiLp.sub_apply, abs_le]
          change -t ≤ rStar - x 0 ∧ rStar - x 0 ≤ t
          constructor <;> linarith [hrStar_Ioo.1, hrStar_Ioo.2]
        exact brox_subset_globalMinimizers_of_inter_nonempty
          ⟨xStar, hxStar_ball, hxStar_min⟩ hx_mem
  exact inBroximalAligned_iff.mpr ⟨hprop, hlsc, has1, has2⟩

end SinAbsExample

/-! ### Punctured squared-norm example with disconnected minimizer set -/

section PuncturedNormSqExample

variable {d : ℕ}

/-- The punctured squared-norm objective equal to $0$ at $a$ and $\|x\|^2$ for $x \ne a$. -/
noncomputable def puncturedNormSq (a x : EuclideanSpace ℝ (Fin d)) : EReal := by
  classical exact if x = a then 0 else ((‖x‖ ^ 2 : ℝ) : EReal)

/-- Definitional evaluation of `puncturedNormSq`. -/
theorem puncturedNormSq_apply (a x : EuclideanSpace ℝ (Fin d)) :
    puncturedNormSq a x = by
      classical exact if x = a then 0 else ((‖x‖ ^ 2 : ℝ) : EReal) := by rfl

/-- `puncturedNormSq a` vanishes at `a`. -/
@[simp]
theorem puncturedNormSq_self (a : EuclideanSpace ℝ (Fin d)) : puncturedNormSq a a = 0 := by
  classical simp [puncturedNormSq_apply]

/-- Away from `a`, `puncturedNormSq a x` equals `‖x‖ ^ 2`. -/
theorem puncturedNormSq_of_ne {a x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ a) :
    puncturedNormSq a x = ((‖x‖ ^ 2 : ℝ) : EReal) := by
  classical simp [puncturedNormSq_apply, hx]

/-- `puncturedNormSq a` is everywhere nonnegative. -/
theorem puncturedNormSq_nonneg (a x : EuclideanSpace ℝ (Fin d)) : 0 ≤ puncturedNormSq a x := by
  by_cases hx : x = a <;>
    [simp [hx]; (rw [puncturedNormSq_of_ne hx]; exact_mod_cast sq_nonneg ‖x‖)]

/-- The global minimizer set of `puncturedNormSq a` is $\{0, a\}$. -/
theorem puncturedNormSq_globalMinimizers (a : EuclideanSpace ℝ (Fin d)) :
    globalMinimizers (puncturedNormSq a) = {0, a} := by
  have hzero : puncturedNormSq a 0 = 0 := by
    by_cases ha : (0 : EuclideanSpace ℝ (Fin d)) = a <;> simp [ha, puncturedNormSq_of_ne]
  ext x; rw [mem_globalMinimizers_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, hmin⟩
    by_cases hxa : x = a
    · exact Or.inr hxa
    · left
      have hle : puncturedNormSq a x ≤ 0 := by simpa [hzero] using hmin 0
      rw [puncturedNormSq_of_ne hxa] at hle
      have hsq : ‖x‖ ^ 2 ≤ 0 := by exact_mod_cast hle
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x))
  · rintro (rfl | hxa)
    · exact ⟨by rw [hzero]; exact EReal.zero_ne_top,
        fun y ↦ by rw [hzero]; exact puncturedNormSq_nonneg a y⟩
    · rw [hxa]
      exact ⟨by simp, fun y ↦ by rw [puncturedNormSq_self]; exact puncturedNormSq_nonneg a y⟩

/-- Whenever $a \ne 0$, the global minimizer set of `puncturedNormSq a` is disconnected. -/
theorem puncturedNormSq_not_isConnected_globalMinimizers {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ≠ 0) : ¬ IsConnected (globalMinimizers (puncturedNormSq a)) := by
  rw [puncturedNormSq_globalMinimizers]; intro hconn
  have hsub : ({0, a} : Set (EuclideanSpace ℝ (Fin d))) ⊆ {a}ᶜ ∪ {0}ᶜ := by
    rintro x (rfl | rfl) <;>
      [exact Or.inl (by simpa using ha.symm); exact Or.inr (by simpa using ha)]
  obtain ⟨x, hxS, hxU, hxV⟩ := hconn.isPreconnected {a}ᶜ {0}ᶜ
    isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl hsub
    ⟨0, mem_insert 0 {a}, by simpa using ha.symm⟩
    ⟨a, mem_insert_of_mem 0 (mem_singleton a), by simpa using ha⟩
  rcases hxS with rfl | hxa <;> [exact hxV (mem_singleton 0); exact hxU hxa]

/-- For every radius $t > 0$, `puncturedNormSq a` belongs to
$\mathcal{F}_{\mathbf{I}}^{\mathrm{BA}}(t)$. -/
theorem puncturedNormSq_inBroximalAligned (a : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    InBroximalAligned (1 : Matrix (Fin d) (Fin d) ℝ) t (puncturedNormSq a) := by
  have hprop : VariationalAnalysis.IsProperPotential (puncturedNormSq a) := by
    rw [VariationalAnalysis.isProperPotential_iff]; refine ⟨fun z ↦ ?_, a, by simp⟩
    by_cases hza : z = a <;>
      [simp [hza]; (rw [puncturedNormSq_of_ne hza]; exact EReal.coe_ne_bot _)]
  have hlsc : LowerSemicontinuous (puncturedNormSq a) := by
    intro x y hy
    by_cases hxa : x = a
    · rw [hxa, puncturedNormSq_self] at hy
      exact Filter.Eventually.of_forall fun z ↦ lt_of_lt_of_le hy (puncturedNormSq_nonneg a z)
    · rw [puncturedNormSq_of_ne hxa] at hy
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) :=
        continuous_coe_real_ereal.comp (continuous_norm.pow 2)
      filter_upwards [Filter.inter_mem (hcont.lowerSemicontinuous x y hy)
        (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hxa))] with z ⟨_, hz2⟩
      rwa [puncturedNormSq_of_ne (by simpa using hz2)]
  have hzero_min : (0 : EuclideanSpace ℝ (Fin d)) ∈ globalMinimizers (puncturedNormSq a) := by
    rw [puncturedNormSq_globalMinimizers]; exact mem_insert 0 {a}
  have has1 : SatisfiesAs1 (1 : Matrix (Fin d) (Fin d) ℝ) t (puncturedNormSq a) := by
    rw [satisfiesAs1_iff]
    refine ⟨0, satisfiesAs1At_iff.mpr ⟨hzero_min, fun x hx u hu ↦ ?_⟩⟩
    have hnot := hx.2; rw [mem_globalMinimizers_add_xBall_iff] at hnot
    have h0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉ xBall 1 x t := fun hb ↦ hnot ⟨0, hzero_min, hb⟩
    have ha_not : a ∉ xBall 1 x t := fun hb ↦
      hnot ⟨a, by rw [puncturedNormSq_globalMinimizers]; exact mem_insert_of_mem 0 rfl, hb⟩
    have hx_gt : t < ‖x‖ := by
      rw [mem_xBall_iff, xNorm_one, zero_sub, norm_neg] at h0_not; exact lt_of_not_ge h0_not
    have hx_pos : 0 < ‖x‖ := lt_trans ht hx_gt
    let u0 : EuclideanSpace ℝ (Fin d) := (1 - t / ‖x‖) • x
    have hu0_ball : u0 ∈ xBall 1 x t := by
      rw [mem_xBall_iff, xNorm_one, show u0 - x = -(t / ‖x‖) • x from by dsimp [u0]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ht hx_pos),
        div_mul_cancel₀ _ hx_pos.ne']
    have hu_mem : u ∈ xBall 1 x t := (mem_brox_iff.mp hu).1
    have hu_ne_a : u ≠ a := fun h ↦ ha_not (h ▸ hu_mem)
    have hu0_ne_a : u0 ≠ a := fun h ↦ ha_not (h ▸ hu0_ball)
    have hle_u0 : puncturedNormSq a u ≤ puncturedNormSq a u0 := (mem_brox_iff.mp hu).2 u0 hu0_ball
    rw [puncturedNormSq_of_ne hu_ne_a, puncturedNormSq_of_ne hu0_ne_a] at hle_u0
    have hu0_norm : ‖u0‖ = ‖x‖ - t := by
      dsimp [u0]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ((div_lt_one hx_pos).mpr hx_gt)),
        sub_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']
    have hnorm_u_sq : ‖u‖ ^ 2 ≤ (‖x‖ - t) ^ 2 := by
      have h1 : ‖u‖ ^ 2 ≤ ‖u0‖ ^ 2 := by exact_mod_cast hle_u0
      rwa [hu0_norm] at h1
    have hxu_sq : ‖x - u‖ ^ 2 ≤ t ^ 2 := by
      rw [mem_xBall_iff, xNorm_one, norm_sub_rev] at hu_mem
      exact pow_le_pow_left₀ (norm_nonneg _) hu_mem 2
    have hdecomp : ‖x‖ ^ 2 = ‖x - u‖ ^ 2 + 2 * ⟪x - u, u⟫ + ‖u‖ ^ 2 := by
      simpa [sub_add_cancel] using norm_add_sq_real (x - u) u
    rw [xInner_one, zero_sub, inner_neg_right]; nlinarith
  have has2 : SatisfiesAs2 (1 : Matrix (Fin d) (Fin d) ℝ) t (puncturedNormSq a) := by
    rw [satisfiesAs2_iff]; intro x _ hbrox
    rw [puncturedNormSq_globalMinimizers, mem_insert_iff, mem_singleton_iff]
    by_contra hne; push Not at hne; rcases hne with ⟨hx0, hxa⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let s : ℝ := min (t / ‖x‖) (1 / 2)
    have hs_pos : 0 < s := lt_min (div_pos ht hx_pos) (by norm_num)
    have hs_le_half : s ≤ 1 / 2 := min_le_right _ _
    let y : EuclideanSpace ℝ (Fin d) := (1 - s) • x
    have hy_ball : y ∈ xBall 1 x t := by
      rw [mem_xBall_iff, xNorm_one, show y - x = (-s) • x from by dsimp [y]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx_pos.le).trans_eq
        (div_mul_cancel₀ _ hx_pos.ne')
    have hx_mem : x ∈ brox 1 t (puncturedNormSq a) x := by rw [hbrox]; exact mem_singleton x
    have hle : puncturedNormSq a x ≤ puncturedNormSq a y := (mem_brox_iff.mp hx_mem).2 y hy_ball
    rw [puncturedNormSq_of_ne hxa] at hle
    by_cases hya : y = a
    · rw [hya, puncturedNormSq_self] at hle
      have hsq : ‖x‖ ^ 2 ≤ 0 := by exact_mod_cast hle
      nlinarith [sq_pos_of_pos hx_pos]
    · rw [puncturedNormSq_of_ne hya] at hle
      have hsq : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by exact_mod_cast hle
      have hy_norm : ‖y‖ = (1 - s) * ‖x‖ := by
        dsimp [y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [hy_norm, mul_pow] at hsq
      have h1 : (1 - s) ^ 2 < 1 := by nlinarith
      nlinarith [sq_pos_of_pos hx_pos]
  exact inBroximalAligned_iff.mpr ⟨hprop, hlsc, has1, has2⟩

end PuncturedNormSqExample

/-! ### Lowering a Broximal Aligned function on a closed subset -/

section LowerOnClosed

variable {d : ℕ}

/-- Lowering an extended-real function `g` to the value `g xStar` on a subset `C`. -/
noncomputable def lowerOnClosed (g : EuclideanSpace ℝ (Fin d) → EReal)
    (xStar : EuclideanSpace ℝ (Fin d)) (C : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EReal := by
  classical exact if x ∈ C then g xStar else g x

/-- Definitional evaluation of `lowerOnClosed`. -/
theorem lowerOnClosed_apply (g : EuclideanSpace ℝ (Fin d) → EReal)
    (xStar : EuclideanSpace ℝ (Fin d)) (C : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    lowerOnClosed g xStar C x = by classical exact if x ∈ C then g xStar else g x := by rfl

/-- On `C`, `lowerOnClosed g xStar C` equals `g xStar`. -/
theorem lowerOnClosed_of_mem {g : EuclideanSpace ℝ (Fin d) → EReal}
    {xStar : EuclideanSpace ℝ (Fin d)} {C : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C) : lowerOnClosed g xStar C x = g xStar := by
  classical simp [lowerOnClosed_apply, hx]

/-- Outside `C`, `lowerOnClosed g xStar C` agrees with `g`. -/
theorem lowerOnClosed_of_notMem {g : EuclideanSpace ℝ (Fin d) → EReal}
    {xStar : EuclideanSpace ℝ (Fin d)} {C : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ C) : lowerOnClosed g xStar C x = g x := by
  classical simp [lowerOnClosed_apply, hx]

/-- Lowering `g` to its minimum value on `C ⊆ effDom g` preserves the effective domain. -/
theorem lowerOnClosed_effDom {g : EuclideanSpace ℝ (Fin d) → EReal}
    {xStar : EuclideanSpace ℝ (Fin d)} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hxStar : xStar ∈ globalMinimizers g) (hC_dom : C ⊆ effDom g) :
    effDom (lowerOnClosed g xStar C) = effDom g := by
  ext x; rw [mem_effDom_iff, mem_effDom_iff]
  by_cases hx : x ∈ C
  · rw [lowerOnClosed_of_mem hx]
    exact ⟨fun _ ↦ mem_effDom_iff.mp (hC_dom hx), fun _ ↦ (mem_globalMinimizers_iff.mp hxStar).1⟩
  · rw [lowerOnClosed_of_notMem hx]

/-- Lowering a proper, lower semicontinuous function satisfying both alignment conditions to its
global minimum value on a closed subset `C ⊆ effDom g` preserves properness, lower semicontinuity,
both alignment conditions (with witness `xStar`), and enlarges `globalMinimizers` by `C`. -/
theorem lowerOnClosed_properties {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EReal} {xStar : EuclideanSpace ℝ (Fin d)}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hprop : VariationalAnalysis.IsProperPotential g) (hlsc : LowerSemicontinuous g)
    (hg_as1 : SatisfiesAs1At X t g xStar) (hg_as2 : SatisfiesAs2 X t g)
    (hC_closed : IsClosed C) (hC_dom : C ⊆ effDom g) :
    VariationalAnalysis.IsProperPotential (lowerOnClosed g xStar C) ∧
      LowerSemicontinuous (lowerOnClosed g xStar C) ∧
      globalMinimizers (lowerOnClosed g xStar C) = globalMinimizers g ∪ C ∧
      SatisfiesAs1At X t (lowerOnClosed g xStar C) xStar ∧
      SatisfiesAs2 X t (lowerOnClosed g xStar C) := by
  let f := lowerOnClosed g xStar C
  have hxStar_min : xStar ∈ globalMinimizers g := (satisfiesAs1At_iff.mp hg_as1).1
  have hxStar_top : g xStar ≠ ⊤ := (mem_globalMinimizers_iff.mp hxStar_min).1
  have hxStar_le : ∀ z, g xStar ≤ g z := (mem_globalMinimizers_iff.mp hxStar_min).2
  have hdom : effDom f = effDom g := lowerOnClosed_effDom hxStar_min hC_dom
  have hmin_le_f : ∀ z, g xStar ≤ f z := fun z ↦ by
    by_cases hz : z ∈ C <;> [exact (lowerOnClosed_of_mem hz).symm.le;
      exact (hxStar_le z).trans (lowerOnClosed_of_notMem hz).symm.le]
  have hf_le_g : ∀ z, f z ≤ g z := fun z ↦ by
    by_cases hz : z ∈ C <;> [exact (lowerOnClosed_of_mem hz).trans_le (hxStar_le z);
      exact (lowerOnClosed_of_notMem hz).le]
  have hf_xStar : f xStar = g xStar := le_antisymm (hf_le_g xStar) (hmin_le_f xStar)
  have hf_prop : VariationalAnalysis.IsProperPotential f := by
    rw [VariationalAnalysis.isProperPotential_iff]
    refine ⟨fun z ↦ ?_, xStar, by rw [hf_xStar]; exact hxStar_top⟩
    by_cases hz : z ∈ C <;> [rw [show f z = g xStar from lowerOnClosed_of_mem hz];
      rw [show f z = g z from lowerOnClosed_of_notMem hz]] <;> exact hprop.ne_bot _
  have hf_lsc : LowerSemicontinuous f := by
    intro x y hy
    by_cases hx : x ∈ C
    · rw [show f x = g xStar from lowerOnClosed_of_mem hx] at hy
      exact Filter.Eventually.of_forall fun z ↦ lt_of_lt_of_le hy (hmin_le_f z)
    · rw [show f x = g x from lowerOnClosed_of_notMem hx] at hy
      filter_upwards [Filter.inter_mem (hlsc x y hy) (hC_closed.isOpen_compl.mem_nhds hx)]
        with z ⟨hz1, hz2⟩
      rwa [show f z = g z from lowerOnClosed_of_notMem hz2]
  have hf_min : globalMinimizers f = globalMinimizers g ∪ C := by
    ext x; rw [mem_globalMinimizers_iff, mem_union, mem_globalMinimizers_iff]
    constructor
    · rintro ⟨hx_top, hx_le⟩
      by_cases hxC : x ∈ C
      · exact Or.inr hxC
      · left; have hfx : f x = g x := lowerOnClosed_of_notMem hxC
        exact ⟨by rwa [← hfx],
          fun y ↦ le_trans (by rw [← hfx, ← hf_xStar]; exact hx_le xStar) (hxStar_le y)⟩
    · rintro (⟨-, hx_le⟩ | hxC)
      · have hgx : g x = g xStar := le_antisymm (hx_le xStar) (hxStar_le x)
        have hfx : f x = g xStar := le_antisymm (hgx ▸ hf_le_g x) (hmin_le_f x)
        exact ⟨by rw [hfx]; exact hxStar_top, fun y ↦ by rw [hfx]; exact hmin_le_f y⟩
      · have hfx : f x = g xStar := lowerOnClosed_of_mem hxC
        exact ⟨by rw [hfx]; exact hxStar_top, fun y ↦ by rw [hfx]; exact hmin_le_f y⟩
  have hf_as1 : SatisfiesAs1At X t f xStar := by
    rw [satisfiesAs1At_iff]; refine ⟨by rw [hf_min]; exact Or.inl hxStar_min, fun x hx u hu ↦ ?_⟩
    have hx_not_f := hx.2; rw [mem_globalMinimizers_add_xBall_iff] at hx_not_f
    have hx_not_g : x ∉ globalMinimizers g + xBall X 0 t := by
      rw [mem_globalMinimizers_add_xBall_iff]; rintro ⟨z, hzMin, hzBall⟩
      exact hx_not_f ⟨z, by rw [hf_min]; exact Or.inl hzMin, hzBall⟩
    have hball_eq : ∀ z ∈ xBall X x t, f z = g z := fun z hz ↦
      lowerOnClosed_of_notMem fun hC ↦ hx_not_f ⟨z, by rw [hf_min]; exact Or.inr hC, hz⟩
    have hu_g : u ∈ brox X t g x := by
      rw [mem_brox_iff] at hu ⊢
      exact ⟨hu.1, fun y hy ↦ by rw [← hball_eq u hu.1, ← hball_eq y hy]; exact hu.2 y hy⟩
    exact (satisfiesAs1At_iff.mp hg_as1).2 x ⟨hdom ▸ hx.1, hx_not_g⟩ u hu_g
  have hf_as2 : SatisfiesAs2 X t f := by
    rw [satisfiesAs2_iff]; intro x hx hbrox
    by_cases hxC : x ∈ C
    · rw [hf_min]; exact Or.inr hxC
    · have hdisj : ∀ z ∈ xBall X x t, z ∉ C := fun z hzBall hzC ↦ by
        have hz_brox : z ∈ brox X t f x := by
          rw [mem_brox_iff]
          exact ⟨hzBall, fun y _ ↦ (lowerOnClosed_of_mem hzC).trans_le (hmin_le_f y)⟩
        rw [hbrox, mem_singleton_iff] at hz_brox; exact hxC (hz_brox ▸ hzC)
      have hfz : ∀ z ∈ xBall X x t, f z = g z :=
        fun z hz ↦ lowerOnClosed_of_notMem (hdisj z hz)
      have hbrox_g : brox X t g x = {x} := by
        rw [← hbrox]; ext z; rw [mem_brox_iff, mem_brox_iff]
        exact ⟨fun ⟨hzB, hzM⟩ ↦ ⟨hzB, fun y hy ↦ by rw [hfz z hzB, hfz y hy]; exact hzM y hy⟩,
          fun ⟨hzB, hzM⟩ ↦ ⟨hzB, fun y hy ↦ by rw [← hfz z hzB, ← hfz y hy]; exact hzM y hy⟩⟩
      rw [hf_min]; exact Or.inl ((satisfiesAs2_iff.mp hg_as2) x (hdom ▸ hx) hbrox_g)
  exact ⟨hf_prop, hf_lsc, hf_min, hf_as1, hf_as2⟩

/-- Corollary: lowering a Broximal Aligned function on a closed subset of its effective domain
produces another function in $\mathcal{F}_{\mathbf{X}}^{\mathrm{BA}}(t)$. -/
theorem lowerOnClosed_inBroximalAligned {X : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EReal} {xStar : EuclideanSpace ℝ (Fin d)}
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hprop : VariationalAnalysis.IsProperPotential g) (hlsc : LowerSemicontinuous g)
    (hg_as1 : SatisfiesAs1At X t g xStar) (hg_as2 : SatisfiesAs2 X t g)
    (hC_closed : IsClosed C) (hC_dom : C ⊆ effDom g) :
    InBroximalAligned X t (lowerOnClosed g xStar C) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := lowerOnClosed_properties hprop hlsc hg_as1 hg_as2 hC_closed hC_dom
  exact inBroximalAligned_iff.mpr ⟨h1, h2, satisfiesAs1_iff.mpr ⟨xStar, h4⟩, h5⟩

end LowerOnClosed

end Papers.arxiv_2604_13483
