module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Kuruc, Juan Ruiz-Álvarez, Bo Wang,
   Dionisio-Félix Yáñez, "Data dependent Shepard approximation through and adaptive modification
   of the shape parameter", arXiv:2606.20332, https://arxiv.org/abs/2606.20332. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20332.BenchmarksAndIntegration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Joint Intended-Domain Witness in 2D (`frankeJump2D`)

Concrete non-vacuity and joint intended-domain witness instantiating the adaptive Shepard
smearing-belt hypotheses and error guarantees in 2D for José Kuruc, Juan Ruiz-Álvarez, Bo Wang,
and Dionisio F. Yáñez, *Data dependent Shepard approximation through an adaptive modification of
the shape parameter* (`arXiv:2606.20332`, `main_arxiv.tex`):

* `AdaptiveShepard.joint_witness_2D_frankeJump2D`: jointly verifies all hypotheses of Remark 3's
  compact-support theorem (`error_le_of_compact_support_zero_far_of_interfaceDist_le`) and
  Section 4's 2D 5-point stencil indicator `indicatorGrid2D` on `frankeJump2D`
  (`\eqref{frankesdisc}`) in `EuclideanSpace ℝ (Fin 2)` across the circular interface
  `x² + y² = (3 / 10)²` with `wendlandC2RBF`, Section 5's parameters `c = 10⁻¹⁶`, `C = 1`,
  `t = 1`, nonconstant plus-side nodes, and nonempty near and far wrong-side sets.

## Main declarations

* `AdaptiveShepard.joint_witness_2D_frankeJump2D`

## Source correspondence

`main_arxiv.tex` (`arXiv:2606.20332`):
* Section 3 (`\label{thm:thinning-local}`, Remark 3), Section 4 (`\eqref{ud2}`),
  and Section 5 (`\eqref{frankesfunction}`, `\eqref{frankesdisc}`):
  `AdaptiveShepard.joint_witness_2D_frankeJump2D`.

-/

@[expose] public section

namespace Papers.arxiv_2606_20332

namespace AdaptiveShepard

private lemma abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp a), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
    Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
  have hc_le : Real.exp c ≤ 1 := Real.exp_le_one_iff.mpr (hc.2.le.trans hb)
  have heq : Real.exp b - Real.exp a = Real.exp c * (b - a) :=
    (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm
  rw [abs_sub_comm (Real.exp a), abs_sub_comm a,
    abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hlt)),
    abs_of_pos (sub_pos.mpr hlt), heq]
  exact mul_le_of_le_one_left (sub_pos.mpr hlt).le hc_le

private lemma rpow27_le_exp_nat (n : ℕ) : (27 / 10 : ℝ) ^ n ≤ Real.exp n := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (27 / 10 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) he.le n
    _ = Real.exp n := by rw [← Real.exp_nat_mul]; ring_nf

private lemma log_two_inv_sub_ten16_le_one :
    Real.log (1 / ((2 : ℝ)⁻¹ - 10 ^ (-16 : ℝ))) ≤ 1 := by
  have hc_lt : (10 : ℝ) ^ (-16 : ℝ) < 1 / 10 := by
    have hpow : (10 : ℝ) ^ (-16 : ℝ) < (10 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    simpa [Real.rpow_neg_one] using hpow
  have hc_pos : (0 : ℝ) < 10 ^ (-16 : ℝ) := by positivity
  have hden : 0 < (2 : ℝ)⁻¹ - 10 ^ (-16 : ℝ) := by linarith
  have hlt_exp : 1 / ((2 : ℝ)⁻¹ - 10 ^ (-16 : ℝ)) < Real.exp 1 := by
    have h1 : 1 / ((2 : ℝ)⁻¹ - 10 ^ (-16 : ℝ)) ≤ 5 / 2 := by
      rw [div_le_iff₀ hden]; linarith
    linarith [Real.exp_one_gt_d9]
  exact ((Real.log_lt_log (div_pos zero_lt_one hden) hlt_exp).trans_eq (Real.log_exp 1)).le

private lemma norm_lp2_eq (u v : ℝ) :
    ‖WithLp.toLp 2 (![u, v] : Fin 2 → ℝ)‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma abs_linear_sq_sub_le {a b u v M B : ℝ}
    (h1 : |a * u + b + (a * v + b)| ≤ M) (hd : |u - v| ≤ 1 / 500)
    (ha : 0 ≤ a) (hMB : M * (a * (1 / 500)) ≤ B) :
    |(a * u + b) ^ 2 - (a * v + b) ^ 2| ≤ B := by
  rw [sq_sub_sq, abs_mul]
  have h2 : |a * u + b - (a * v + b)| ≤ a * (1 / 500) := by
    simpa [show a * u + b - (a * v + b) = a * (u - v) by ring, abs_mul, abs_of_nonneg ha] using
      mul_le_mul_of_nonneg_left hd ha
  exact (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans hMB

private lemma franke2D_sub_le_of_box {z w : EuclideanSpace ℝ (Fin 2)}
    (hz0 : z 0 ∈ Set.Icc (2 / 10 : ℝ) (1 / 2)) (hw0 : w 0 ∈ Set.Icc (2 / 10 : ℝ) (1 / 2))
    (hz1 : z 1 ∈ Set.Icc (-(1 / 100 : ℝ)) (1 / 100))
    (hw1 : w 1 ∈ Set.Icc (-(1 / 100 : ℝ)) (1 / 100))
    (hd0 : |z 0 - w 0| ≤ 1 / 500) (hd1 : |z 1 - w 1| ≤ 1 / 500) :
    |franke2D z - franke2D w| ≤ 1 / 5 := by
  have ht1 :
      |Real.exp (-(1 / 4 : ℝ) * ((9 * z 0 - 2) ^ 2 + (9 * z 1 - 2) ^ 2)) -
        Real.exp (-(1 / 4 : ℝ) * ((9 * w 0 - 2) ^ 2 + (9 * w 1 - 2) ^ 2))| ≤ 1 / 20 := by
    refine (abs_exp_sub_exp_le_of_nonpos (by nlinarith) (by nlinarith)).trans ?_
    have hsq0 : |(9 * z 0 + (-2)) ^ 2 - (9 * w 0 + (-2)) ^ 2| ≤ 1 / 10 :=
      abs_linear_sq_sub_le (M := 5)
        (abs_le.mpr ⟨by linarith [hz0.1, hw0.1], by linarith [hz0.2, hw0.2]⟩)
        hd0 (by norm_num) (by norm_num)
    have hsq1 : |(9 * z 1 + (-2)) ^ 2 - (9 * w 1 + (-2)) ^ 2| ≤ 1 / 10 :=
      abs_linear_sq_sub_le (M := 5)
        (abs_le.mpr ⟨by linarith [hz1.1, hw1.1], by linarith [hz1.2, hw1.2]⟩)
        hd1 (by norm_num) (by norm_num)
    have hre : -(1 / 4 : ℝ) * ((9 * z 0 - 2) ^ 2 + (9 * z 1 - 2) ^ 2) -
        -(1 / 4 : ℝ) * ((9 * w 0 - 2) ^ 2 + (9 * w 1 - 2) ^ 2) =
        -(1 / 4 : ℝ) * (((9 * z 0 + (-2)) ^ 2 - (9 * w 0 + (-2)) ^ 2) +
          ((9 * z 1 + (-2)) ^ 2 - (9 * w 1 + (-2)) ^ 2)) := by ring
    rw [hre, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hsq0 hsq1))
      (by norm_num)).trans (by norm_num)
  have ht2 :
      |Real.exp (-(1 / 49 : ℝ) * (9 * z 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * z 1 + 1)) -
        Real.exp (-(1 / 49 : ℝ) * (9 * w 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * w 1 + 1))| ≤ 1 / 30 := by
    have ha : -(1 / 49 : ℝ) * (9 * z 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * z 1 + 1) ≤ 0 := by
      have hy : 0 ≤ 9 * z 1 + 1 := by linarith [hz1.1]
      nlinarith [sq_nonneg (9 * z 0 + 1)]
    have hb : -(1 / 49 : ℝ) * (9 * w 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * w 1 + 1) ≤ 0 := by
      have hy : 0 ≤ 9 * w 1 + 1 := by linarith [hw1.1]
      nlinarith [sq_nonneg (9 * w 0 + 1)]
    refine (abs_exp_sub_exp_le_of_nonpos ha hb).trans ?_
    have hsq0 : |(9 * z 0 + 1) ^ 2 - (9 * w 0 + 1) ^ 2| ≤ 1 / 4 :=
      abs_linear_sq_sub_le (M := 11)
        (abs_le.mpr ⟨by linarith [hz0.1, hw0.1], by linarith [hz0.2, hw0.2]⟩)
        hd0 (by norm_num) (by norm_num)
    have hlin1 : |(1 / 10 : ℝ) * (9 * (z 1 - w 1))| ≤ 1 / 500 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
        abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      linarith
    have hre : -(1 / 49 : ℝ) * (9 * z 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * z 1 + 1) -
        (-(1 / 49 : ℝ) * (9 * w 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * w 1 + 1)) =
        -(1 / 49 : ℝ) * ((9 * z 0 + 1) ^ 2 - (9 * w 0 + 1) ^ 2) -
          (1 / 10 : ℝ) * (9 * (z 1 - w 1)) := by ring
    rw [hre]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 49)]
    linarith [mul_le_mul_of_nonneg_left hsq0 (by norm_num : (0 : ℝ) ≤ 1 / 49)]
  have ht3 :
      |Real.exp (-(1 / 4 : ℝ) * ((9 * z 0 - 7) ^ 2 + (9 * z 1 - 3) ^ 2)) -
        Real.exp (-(1 / 4 : ℝ) * ((9 * w 0 - 7) ^ 2 + (9 * w 1 - 3) ^ 2))| ≤ 1 / 10 := by
    refine (abs_exp_sub_exp_le_of_nonpos (by nlinarith) (by nlinarith)).trans ?_
    have hsq0 : |(9 * z 0 + (-7)) ^ 2 - (9 * w 0 + (-7)) ^ 2| ≤ 1 / 5 :=
      abs_linear_sq_sub_le (M := 11)
        (abs_le.mpr ⟨by linarith [hz0.1, hw0.1], by linarith [hz0.2, hw0.2]⟩)
        hd0 (by norm_num) (by norm_num)
    have hsq1 : |(9 * z 1 + (-3)) ^ 2 - (9 * w 1 + (-3)) ^ 2| ≤ 1 / 5 :=
      abs_linear_sq_sub_le (M := 7)
        (abs_le.mpr ⟨by linarith [hz1.1, hw1.1], by linarith [hz1.2, hw1.2]⟩)
        hd1 (by norm_num) (by norm_num)
    have hre : -(1 / 4 : ℝ) * ((9 * z 0 - 7) ^ 2 + (9 * z 1 - 3) ^ 2) -
        -(1 / 4 : ℝ) * ((9 * w 0 - 7) ^ 2 + (9 * w 1 - 3) ^ 2) =
        -(1 / 4 : ℝ) * (((9 * z 0 + (-7)) ^ 2 - (9 * w 0 + (-7)) ^ 2) +
          ((9 * z 1 + (-3)) ^ 2 - (9 * w 1 + (-3)) ^ 2)) := by ring
    rw [hre, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hsq0 hsq1))
      (by norm_num)).trans (by norm_num)
  have ht4 :
      |Real.exp (-((9 * z 0 - 4) ^ 2) - (9 * z 1 - 7) ^ 2) -
        Real.exp (-((9 * w 0 - 4) ^ 2) - (9 * w 1 - 7) ^ 2)| ≤ 2 / 5 := by
    refine (abs_exp_sub_exp_le_of_nonpos (by nlinarith) (by nlinarith)).trans ?_
    have hsq0 : |(9 * z 0 + (-4)) ^ 2 - (9 * w 0 + (-4)) ^ 2| ≤ 1 / 10 :=
      abs_linear_sq_sub_le (M := 5)
        (abs_le.mpr ⟨by linarith [hz0.1, hw0.1], by linarith [hz0.2, hw0.2]⟩)
        hd0 (by norm_num) (by norm_num)
    have hsq1 : |(9 * z 1 + (-7)) ^ 2 - (9 * w 1 + (-7)) ^ 2| ≤ 3 / 10 :=
      abs_linear_sq_sub_le (M := 15)
        (abs_le.mpr ⟨by linarith [hz1.1, hw1.1], by linarith [hz1.2, hw1.2]⟩)
        hd1 (by norm_num) (by norm_num)
    have hre : -((9 * z 0 - 4) ^ 2) - (9 * z 1 - 7) ^ 2 -
        (-((9 * w 0 - 4) ^ 2) - (9 * w 1 - 7) ^ 2) =
        -(((9 * z 0 + (-4)) ^ 2 - (9 * w 0 + (-4)) ^ 2) +
          ((9 * z 1 + (-7)) ^ 2 - (9 * w 1 + (-7)) ^ 2)) := by ring
    rw [hre, abs_neg]
    exact ((abs_add_le _ _).trans (add_le_add hsq0 hsq1)).trans (by norm_num)
  rw [franke2D_def, franke2D_def]
  set A1 := Real.exp (-(1 / 4 : ℝ) * ((9 * z 0 - 2) ^ 2 + (9 * z 1 - 2) ^ 2))
  set B1 := Real.exp (-(1 / 4 : ℝ) * ((9 * w 0 - 2) ^ 2 + (9 * w 1 - 2) ^ 2))
  set A2 := Real.exp (-(1 / 49 : ℝ) * (9 * z 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * z 1 + 1))
  set B2 := Real.exp (-(1 / 49 : ℝ) * (9 * w 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * w 1 + 1))
  set A3 := Real.exp (-(1 / 4 : ℝ) * ((9 * z 0 - 7) ^ 2 + (9 * z 1 - 3) ^ 2))
  set B3 := Real.exp (-(1 / 4 : ℝ) * ((9 * w 0 - 7) ^ 2 + (9 * w 1 - 3) ^ 2))
  set A4 := Real.exp (-((9 * z 0 - 4) ^ 2) - (9 * z 1 - 7) ^ 2)
  set B4 := Real.exp (-((9 * w 0 - 4) ^ 2) - (9 * w 1 - 7) ^ 2)
  have hre : ((3 / 4 : ℝ) * A1 + (3 / 4 : ℝ) * A2 + (1 / 2 : ℝ) * A3 - (1 / 5 : ℝ) * A4) -
      ((3 / 4 : ℝ) * B1 + (3 / 4 : ℝ) * B2 + (1 / 2 : ℝ) * B3 - (1 / 5 : ℝ) * B4) =
      (3 / 4 : ℝ) * (A1 - B1) + (3 / 4 : ℝ) * (A2 - B2) + (1 / 2 : ℝ) * (A3 - B3) -
        (1 / 5 : ℝ) * (A4 - B4) := by ring
  rw [hre]
  calc |(3 / 4 : ℝ) * (A1 - B1) + (3 / 4 : ℝ) * (A2 - B2) + (1 / 2 : ℝ) * (A3 - B3) -
          (1 / 5 : ℝ) * (A4 - B4)|
      ≤ |(3 / 4 : ℝ) * (A1 - B1)| + |(3 / 4 : ℝ) * (A2 - B2)| + |(1 / 2 : ℝ) * (A3 - B3)| +
          |(1 / 5 : ℝ) * (A4 - B4)| := by grw [abs_sub, abs_add_le, abs_add_le]
    _ = (3 / 4 : ℝ) * |A1 - B1| + (3 / 4 : ℝ) * |A2 - B2| + (1 / 2 : ℝ) * |A3 - B3| +
          (1 / 5 : ℝ) * |A4 - B4| := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
    _ ≤ (3 / 4 : ℝ) * (1 / 20) + (3 / 4 : ℝ) * (1 / 30) + (1 / 2 : ℝ) * (1 / 10) +
          (1 / 5 : ℝ) * (2 / 5) := by gcongr
    _ ≤ 1 / 5 := by norm_num

private lemma franke2D_bounds (p : EuclideanSpace ℝ (Fin 2)) (hp1 : 0 ≤ p 1) :
    -(1 / 5 : ℝ) ≤ franke2D p ∧ franke2D p ≤ 2 := by
  rw [franke2D_def]
  have h1 : Real.exp (-(1 / 4 : ℝ) * ((9 * p 0 - 2) ^ 2 + (9 * p 1 - 2) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-(1 / 49 : ℝ) * (9 * p 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * p 1 + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (9 * p 0 + 1)])
  have h3 : Real.exp (-(1 / 4 : ℝ) * ((9 * p 0 - 7) ^ 2 + (9 * p 1 - 3) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h4 : Real.exp (-((9 * p 0 - 4) ^ 2) - (9 * p 1 - 7) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hp1' := Real.exp_pos (-(1 / 4 : ℝ) * ((9 * p 0 - 2) ^ 2 + (9 * p 1 - 2) ^ 2))
  have hp2' := Real.exp_pos (-(1 / 49 : ℝ) * (9 * p 0 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * p 1 + 1))
  have hp3' := Real.exp_pos (-(1 / 4 : ℝ) * ((9 * p 0 - 7) ^ 2 + (9 * p 1 - 3) ^ 2))
  have hp4' := Real.exp_pos (-((9 * p 0 - 4) ^ 2) - (9 * p 1 - 7) ^ 2)
  exact ⟨by linarith, by linarith⟩

private lemma uniformStencil2D_lp_mem_box {u h_step : ℝ} (hh : 0 ≤ h_step) (j : Fin 5) :
    uniformStencil2D (WithLp.toLp 2 ![u, 0]) h_step j 0 ∈ Set.Icc (u - h_step) (u + h_step) ∧
      uniformStencil2D (WithLp.toLp 2 ![u, 0]) h_step j 1 ∈ Set.Icc (-h_step) h_step := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> fin_cases j <;>
    simp [uniformStencil2D_def, basisVec2D_def, EuclideanSpace.basisFun_apply] <;> linarith

private lemma franke2D_uniformStencil2D_sub_le {u : ℝ} (hu0 : 21 / 100 ≤ u) (hu1 : u ≤ 49 / 100)
    (j : Fin 5) :
    |franke2D (uniformStencil2D (WithLp.toLp 2 ![u, 0]) (1 / 500) j) -
      franke2D (WithLp.toLp 2 ![u, 0])| ≤ 1 / 5 := by
  have hc := uniformStencil2D_lp_mem_box (u := u) (h_step := 1 / 500) (by norm_num) j
  refine franke2D_sub_le_of_box
    ⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩
    ⟨by simp only [Matrix.cons_val_zero]; linarith,
     by simp only [Matrix.cons_val_zero]; linarith⟩
    ⟨by linarith [hc.2.1], by linarith [hc.2.2]⟩
    ⟨by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num,
     by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num⟩ ?_ ?_
  · simp only [Matrix.cons_val_zero]
    rw [abs_le]; exact ⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    rw [abs_le]; exact ⟨by linarith [hc.2.1], by linarith [hc.2.2]⟩

private noncomputable def w2Dlp (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]

private def w2DIplus : Finset (Fin 4) := {0, 3}

private def w2DIminus : Finset (Fin 4) := {1, 2}

private noncomputable def w2DNode : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![w2Dlp (391 / 1000) 0, w2Dlp (299 / 1000) 0, w2Dlp 0 0, w2Dlp 1 0]

private noncomputable def w2DX : EuclideanSpace ℝ (Fin 2) := w2Dlp (39 / 100) 0

private noncomputable def w2DF (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z 0 ^ 2 + z 1 ^ 2 - (3 / 10 : ℝ) ^ 2

private noncomputable def w2DSigma : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z : EuclideanSpace ℝ (Fin 2) | z 0 ^ 2 + z 1 ^ 2 - (3 / 10 : ℝ) ^ 2 = 0}

private noncomputable def w2Dc : ℝ := 10 ^ (-16 : ℝ)

private noncomputable def w2DInd (i : Fin 4) : ℝ :=
  scatteredIndicator (uniformStencil2D (w2DNode i) (1 / 500)) (uniformWeights2D (1 / 500))
    frankeJump2D

private noncomputable def w2DEps (i : Fin 4) : ℝ := adaptiveShape 100 w2Dc 1 1 (w2DInd i)

private noncomputable def w2DPhiDen : ℝ :=
  wendlandC2RBF (w2DEps 0 * localPlusDist w2DIplus w2DNode w2DX)

private lemma w2DF_continuous : Continuous w2DF := by
  have hz0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hz1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact ((hz0.pow 2).add (hz1.pow 2)).sub continuous_const

private lemma w2Dc_pos : 0 < w2Dc := by rw [w2Dc]; positivity

private lemma w2Dc_lt : w2Dc < 1 / 10 := by
  have hpow : (10 : ℝ) ^ (-16 : ℝ) < (10 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  simpa [w2Dc, Real.rpow_neg_one] using hpow

private lemma w2D_norm_sub_lp (u v : ℝ) : ‖w2Dlp u 0 - w2Dlp v 0‖ = |u - v| := by
  have heq : w2Dlp u 0 - w2Dlp v 0 = w2Dlp (u - v) 0 := by ext a; fin_cases a <;> simp [w2Dlp]
  rw [heq, w2Dlp, norm_lp2_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma w2D_hid_lp {u : ℝ} (hu : 0 ≤ u) :
    interfaceDist w2DSigma (w2Dlp u 0) = |u - 3 / 10| := by
  have hq0 : w2Dlp (3 / 10) 0 ∈ w2DSigma := by
    change ((3 / 10 : ℝ) ^ 2 + 0 ^ 2 - (3 / 10 : ℝ) ^ 2) = 0; ring
  refine le_antisymm ?_ ?_
  · calc interfaceDist w2DSigma (w2Dlp u 0) ≤ ‖w2Dlp u 0 - w2Dlp (3 / 10) 0‖ :=
        interfaceDist_le_norm_sub hq0
      _ = |u - 3 / 10| := w2D_norm_sub_lp u (3 / 10)
  · rw [interfaceDist_def, Metric.infDist_eq_iInf]
    have hne : Nonempty w2DSigma := ⟨⟨w2Dlp (3 / 10) 0, hq0⟩⟩
    refine le_ciInf fun ⟨q, hq⟩ ↦ ?_
    have hq_norm : ‖q‖ = 3 / 10 := by
      have hsq : q 0 ^ 2 + q 1 ^ 2 = (3 / 10 : ℝ) ^ 2 := sub_eq_zero.mp hq
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, hsq, Real.sqrt_sq (by norm_num)]
    have hpu_norm : ‖w2Dlp u 0‖ = u := by
      rw [w2Dlp, norm_lp2_eq]; simp [Real.sqrt_sq hu]
    have hrev := abs_norm_sub_norm_le (w2Dlp u 0) q
    rw [hpu_norm, hq_norm, ← dist_eq_norm] at hrev
    exact hrev

private lemma w2D_node0 : w2DNode 0 = w2Dlp (391 / 1000) 0 := rfl
private lemma w2D_node1 : w2DNode 1 = w2Dlp (299 / 1000) 0 := rfl
private lemma w2D_node2 : w2DNode 2 = w2Dlp 0 0 := rfl
private lemma w2D_node3 : w2DNode 3 = w2Dlp 1 0 := rfl

private lemma w2D_near : nearWrongNodes w2DIminus w2DNode w2DSigma (1 / 5) = {1} := by
  ext i
  simp only [mem_nearWrongNodes, w2DIminus, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hle⟩
    · rfl
    · exfalso; rw [w2D_node2, w2D_hid_lp le_rfl] at hle; norm_num at hle
  · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; rw [w2D_node1, w2D_hid_lp (by norm_num)]; norm_num

private lemma w2D_far : farWrongNodes w2DIminus w2DNode w2DSigma (1 / 5) = {2} := by
  ext i
  simp only [mem_farWrongNodes, w2DIminus, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hgt⟩
    · exfalso; rw [w2D_node1, w2D_hid_lp (by norm_num)] at hgt; norm_num at hgt
    · rfl
  · rintro rfl; refine ⟨Or.inr rfl, ?_⟩; rw [w2D_node2, w2D_hid_lp le_rfl]; norm_num

private lemma w2D_localPlus : ‖w2DX - w2DNode 0‖ = localPlusDist w2DIplus w2DNode w2DX := by
  have hle : localPlusDist w2DIplus w2DNode w2DX ≤ ‖w2DX - w2DNode 0‖ :=
    localPlusDist_le_norm_sub (by decide : (0 : Fin 4) ∈ w2DIplus)
  have hge : ‖w2DX - w2DNode 0‖ ≤ localPlusDist w2DIplus w2DNode w2DX := by
    obtain ⟨j, hj, hdj⟩ :=
      exists_eq_localPlusDist (⟨0, by decide⟩ : w2DIplus.Nonempty) w2DNode w2DX
    rw [← hdj]
    simp only [w2DIplus, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact le_rfl
    · rw [w2D_node0, w2D_node3, w2DX, w2D_norm_sub_lp, w2D_norm_sub_lp]; norm_num
  exact le_antisymm hge hle

private lemma w2D_local_val : localPlusDist w2DIplus w2DNode w2DX = 1 / 1000 := by
  rw [← w2D_localPlus, w2D_node0, w2DX, w2D_norm_sub_lp]; norm_num

private lemma w2D_I0_le : w2DInd 0 ≤ 16 / 25 := by
  rw [w2DInd, scatteredIndicator_uniformStencil2D frankeJump2D (w2DNode 0) (by norm_num),
    indicatorGrid2D_def, fivePointLaplacian2D_def, w2D_node0, ← sq_abs]
  let u0 := w2Dlp (391 / 1000) 0
  have hst_eq (j : Fin 5) :
      frankeJump2D (uniformStencil2D u0 (1 / 500) j) =
        2 + franke2D (uniformStencil2D u0 (1 / 500) j) := by
    rw [frankeJump2D_def, ite_eq_left]
    have hc := (uniformStencil2D_lp_mem_box (u := 391 / 1000) (h_step := 1 / 500)
      (by norm_num) j).1.1
    have hz0 : 3 / 10 ≤ uniformStencil2D u0 (1 / 500) j 0 := by
      dsimp only [u0, w2Dlp] at hc ⊢; linarith
    nlinarith [sq_nonneg (uniformStencil2D u0 (1 / 500) j 1)]
  have hs0 := hst_eq 0; have hs1 := hst_eq 1; have hs2 := hst_eq 2
  have hs3 := hst_eq 3; have hs4 := hst_eq 4
  simp only [uniformStencil2D_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hs0 hs1 hs2 hs3 hs4
  rw [hs0, hs1, hs2, hs3, hs4]
  have hb (j : Fin 5) :
      |franke2D (uniformStencil2D u0 (1 / 500) j) - franke2D u0| ≤ 1 / 5 :=
    franke2D_uniformStencil2D_sub_le (by norm_num) (by norm_num) j
  have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3; have hb4 := hb 4
  simp only [uniformStencil2D_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hb1 hb2 hb3 hb4
  have hre : (2 + franke2D (u0 + (1 / 500 : ℝ) • basisVec2D 0)) +
        (2 + franke2D (u0 - (1 / 500 : ℝ) • basisVec2D 0)) +
        (2 + franke2D (u0 + (1 / 500 : ℝ) • basisVec2D 1)) +
        (2 + franke2D (u0 - (1 / 500 : ℝ) • basisVec2D 1)) - 4 * (2 + franke2D u0) =
      (franke2D (u0 + (1 / 500 : ℝ) • basisVec2D 0) - franke2D u0) +
        (franke2D (u0 - (1 / 500 : ℝ) • basisVec2D 0) - franke2D u0) +
        (franke2D (u0 + (1 / 500 : ℝ) • basisVec2D 1) - franke2D u0) +
        (franke2D (u0 - (1 / 500 : ℝ) • basisVec2D 1) - franke2D u0) := by ring
  have h45 : |(2 + franke2D (u0 + (1 / 500 : ℝ) • basisVec2D 0)) +
        (2 + franke2D (u0 - (1 / 500 : ℝ) • basisVec2D 0)) +
        (2 + franke2D (u0 + (1 / 500 : ℝ) • basisVec2D 1)) +
        (2 + franke2D (u0 - (1 / 500 : ℝ) • basisVec2D 1)) - 4 * (2 + franke2D u0)| ≤ 4 / 5 := by
    rw [hre]
    calc |(_ : ℝ) + _ + _ + _| ≤
          |franke2D (u0 + (1 / 500 : ℝ) • basisVec2D 0) - franke2D u0| +
            |franke2D (u0 - (1 / 500 : ℝ) • basisVec2D 0) - franke2D u0| +
            |franke2D (u0 + (1 / 500 : ℝ) • basisVec2D 1) - franke2D u0| +
            |franke2D (u0 - (1 / 500 : ℝ) • basisVec2D 1) - franke2D u0| := by
          grw [abs_add_le, abs_add_le, abs_add_le]
      _ ≤ 4 / 5 := by linarith
  exact (pow_le_pow_left₀ (abs_nonneg _) h45 2).trans_eq (by norm_num)

private lemma w2D_I1_ge : 4 ≤ w2DInd 1 := by
  rw [w2DInd, scatteredIndicator_uniformStencil2D frankeJump2D (w2DNode 1) (by norm_num),
    indicatorGrid2D_def, fivePointLaplacian2D_def, w2D_node1, ← sq_abs]
  let u1 := w2Dlp (299 / 1000) 0
  have hst1_ge : frankeJump2D (u1 + (1 / 500 : ℝ) • basisVec2D 0) =
      2 + franke2D (u1 + (1 / 500 : ℝ) • basisVec2D 0) := by
    rw [frankeJump2D_def, ite_eq_left]
    have h0 : (u1 + (1 / 500 : ℝ) • basisVec2D 0) 0 = 301 / 1000 := by
      simp [u1, w2Dlp, basisVec2D_def, EuclideanSpace.basisFun_apply]; norm_num
    have h1 : (u1 + (1 / 500 : ℝ) • basisVec2D 0) 1 = 0 := by
      simp [u1, w2Dlp, basisVec2D_def, EuclideanSpace.basisFun_apply]
    rw [h0, h1]; norm_num
  have hinner (j : Fin 5) (hj : j ≠ 1) :
      frankeJump2D (uniformStencil2D u1 (1 / 500) j) =
        -1 + franke2D (uniformStencil2D u1 (1 / 500) j) := by
    rw [frankeJump2D_def, ite_eq_right]
    push Not
    fin_cases j
    · simp [uniformStencil2D_def, u1, w2Dlp]; norm_num
    · exact absurd rfl hj
    · simp [uniformStencil2D_def, basisVec2D_def, EuclideanSpace.basisFun_apply, u1, w2Dlp]
      norm_num
    · simp [uniformStencil2D_def, basisVec2D_def, EuclideanSpace.basisFun_apply, u1, w2Dlp]
      norm_num
    · simp [uniformStencil2D_def, basisVec2D_def, EuclideanSpace.basisFun_apply, u1, w2Dlp]
      norm_num
  have hs0 := hinner 0 (by decide); have hs2 := hinner 2 (by decide)
  have hs3 := hinner 3 (by decide); have hs4 := hinner 4 (by decide)
  simp only [uniformStencil2D_def, Matrix.cons_val_zero, Matrix.cons_val]
    at hs0 hs2 hs3 hs4
  rw [hst1_ge, hs0, hs2, hs3, hs4]
  have hb (j : Fin 5) :
      |franke2D (uniformStencil2D u1 (1 / 500) j) - franke2D u1| ≤ 1 / 5 :=
    franke2D_uniformStencil2D_sub_le (by norm_num) (by norm_num) j
  have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3; have hb4 := hb 4
  simp only [uniformStencil2D_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hb1 hb2 hb3 hb4
  have hre : (2 + franke2D (u1 + (1 / 500 : ℝ) • basisVec2D 0)) +
        (-1 + franke2D (u1 - (1 / 500 : ℝ) • basisVec2D 0)) +
        (-1 + franke2D (u1 + (1 / 500 : ℝ) • basisVec2D 1)) +
        (-1 + franke2D (u1 - (1 / 500 : ℝ) • basisVec2D 1)) - 4 * (-1 + franke2D u1) =
      3 + ((franke2D (u1 + (1 / 500 : ℝ) • basisVec2D 0) - franke2D u1) +
        (franke2D (u1 - (1 / 500 : ℝ) • basisVec2D 0) - franke2D u1) +
        (franke2D (u1 + (1 / 500 : ℝ) • basisVec2D 1) - franke2D u1) +
        (franke2D (u1 - (1 / 500 : ℝ) • basisVec2D 1) - franke2D u1)) := by ring
  have hge2 : 2 ≤ |(2 + franke2D (u1 + (1 / 500 : ℝ) • basisVec2D 0)) +
        (-1 + franke2D (u1 - (1 / 500 : ℝ) • basisVec2D 0)) +
        (-1 + franke2D (u1 + (1 / 500 : ℝ) • basisVec2D 1)) +
        (-1 + franke2D (u1 - (1 / 500 : ℝ) • basisVec2D 1)) - 4 * (-1 + franke2D u1)| := by
    rw [hre]
    have h1 := (abs_le.mp hb1).1; have h2 := (abs_le.mp hb2).1
    have h3 := (abs_le.mp hb3).1; have h4 := (abs_le.mp hb4).1
    exact le_trans (by linarith) (le_abs_self _)
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hge2 2)

private lemma w2D_eps0_le : w2DEps 0 ≤ 280 := by
  rw [w2DEps, adaptiveShape_def, decayWeight_def,
    show ((1 : ℝ) * w2DInd 0) ^ (1 : ℝ) = w2DInd 0 by simp]
  have hexp_ge : (9 / 25 : ℝ) ≤ Real.exp (-w2DInd 0) :=
    (by linarith [w2D_I0_le] : (9 / 25 : ℝ) ≤ -w2DInd 0 + 1).trans (Real.add_one_le_exp _)
  have hden_ge : (9 / 25 : ℝ) ≤ w2Dc + Real.exp (-w2DInd 0) := by linarith [w2Dc_pos]
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge).trans (by norm_num)

private lemma w2D_eps_nonneg (i : Fin 4) : 0 ≤ w2DEps i := by
  rw [w2DEps, adaptiveShape_def]
  exact div_nonneg (by norm_num) (add_pos w2Dc_pos (decayWeight_pos _ _ _)).le

private lemma w2D_phiDen_gt : 1 / 2 < w2DPhiDen := by
  rw [w2DPhiDen]
  have harg_nn : 0 ≤ w2DEps 0 * localPlusDist w2DIplus w2DNode w2DX :=
    mul_nonneg (w2D_eps_nonneg 0) (localPlusDist_nonneg _ _ _)
  have harg_le : w2DEps 0 * localPlusDist w2DIplus w2DNode w2DX ≤ 7 / 25 := by
    rw [w2D_local_val]
    exact (mul_le_mul_of_nonneg_right w2D_eps0_le (by norm_num)).trans (by norm_num)
  have hw_eval : (1 / 2 : ℝ) < wendlandC2RBF (7 / 25) := by
    rw [wendlandC2RBF_def, posPart_of_nonneg (by norm_num)]
    norm_num
  exact hw_eval.trans_le (antitoneOn_wendlandC2RBF harg_nn (by norm_num) harg_le)

private lemma w2D_w3_zero : wendlandC2RBF (w2DEps 3 * ‖w2DX - w2DNode 3‖) = 0 := by
  apply wendlandC2RBF_of_one_le
  have hε3_ge : (50 : ℝ) ≤ w2DEps 3 := by
    have hI3_nn : 0 ≤ w2DInd 3 := scatteredIndicator_nonneg _ _ _
    have h1 : 100 / (1 + w2Dc) ≤ w2DEps 3 := by
      rw [w2DEps]
      exact le_adaptiveShape (by norm_num) w2Dc_pos (by norm_num) hI3_nn
    have h2 : (50 : ℝ) ≤ 100 / (1 + w2Dc) := by
      rw [le_div_iff₀ (by linarith [w2Dc_pos])]; linarith [w2Dc_lt]
    exact h2.trans h1
  have hd3 : ‖w2DX - w2DNode 3‖ = 61 / 100 := by
    rw [w2D_node3, w2DX, w2D_norm_sub_lp]; norm_num
  rw [hd3]
  exact (by norm_num : (1 : ℝ) ≤ 50 * (61 / 100)).trans
    (mul_le_mul_of_nonneg_right hε3_ge (by norm_num))

private lemma w2D_hsmooth_le :
    |∑ i ∈ w2DIplus,
          wendlandC2RBF (w2DEps i * ‖w2DX - w2DNode i‖) *
            (frankeJump2D (w2DNode i) - frankeJump2D w2DX)| /
        (sideWeightSum w2DIplus w2DNode wendlandC2RBF w2DEps w2DX +
          sideWeightSum w2DIminus w2DNode wendlandC2RBF w2DEps w2DX) ≤
      (1 / 5 : ℝ) := by
  have hw0_pos : 0 < wendlandC2RBF (w2DEps 0 * ‖w2DX - w2DNode 0‖) := by
    rw [w2D_localPlus, ← w2DPhiDen]; exact lt_trans (by norm_num) w2D_phiDen_gt
  have hWp_pos : 0 < sideWeightSum w2DIplus w2DNode wendlandC2RBF w2DEps w2DX := by
    rw [sideWeightSum_def, w2DIplus, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3), w2D_w3_zero]
    linarith
  have hWm_nn : 0 ≤ sideWeightSum w2DIminus w2DNode wendlandC2RBF w2DEps w2DX :=
    sideWeightSum_nonneg fun i _ ↦ wendlandC2RBF_nonneg (mul_nonneg (w2D_eps_nonneg i)
      (norm_nonneg _))
  have htot_pos : 0 < sideWeightSum w2DIplus w2DNode wendlandC2RBF w2DEps w2DX +
      sideWeightSum w2DIminus w2DNode wendlandC2RBF w2DEps w2DX :=
    add_pos_of_pos_of_nonneg hWp_pos hWm_nn
  have hdiff0 : |frankeJump2D (w2DNode 0) - frankeJump2D w2DX| ≤ (1 / 5 : ℝ) := by
    have hf0 : frankeJump2D (w2DNode 0) = 2 + franke2D (w2DNode 0) := by
      rw [frankeJump2D_def, w2D_node0, ite_eq_left]; simp [w2Dlp]; norm_num
    have hfx : frankeJump2D w2DX = 2 + franke2D w2DX := by
      rw [frankeJump2D_def, ite_eq_left]; simp [w2DX, w2Dlp]; norm_num
    rw [hf0, hfx, show (2 + franke2D (w2DNode 0)) - (2 + franke2D w2DX) =
      franke2D (w2DNode 0) - franke2D w2DX by ring]
    refine franke2D_sub_le_of_box ?_ ?_ ?_ ?_ ?_ ?_
    · rw [w2D_node0]; simp only [w2Dlp, Set.mem_Icc, Matrix.cons_val_zero]; constructor <;> norm_num
    · rw [w2DX]; simp only [w2Dlp, Set.mem_Icc, Matrix.cons_val_zero]; constructor <;> norm_num
    · rw [w2D_node0]; simp only [w2Dlp, Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor <;> norm_num
    · rw [w2DX]; simp only [w2Dlp, Set.mem_Icc, Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor <;> norm_num
    · rw [w2D_node0, w2DX]; simp only [w2Dlp, Matrix.cons_val_zero]; norm_num
    · rw [w2D_node0, w2DX]; simp only [w2Dlp, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have hnum_eq :
      (∑ i ∈ w2DIplus, wendlandC2RBF (w2DEps i * ‖w2DX - w2DNode i‖) *
          (frankeJump2D (w2DNode i) - frankeJump2D w2DX)) =
        wendlandC2RBF (w2DEps 0 * ‖w2DX - w2DNode 0‖) *
          (frankeJump2D (w2DNode 0) - frankeJump2D w2DX) := by
    rw [w2DIplus, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3), w2D_w3_zero, zero_mul, add_zero]
  have hWp_ge : wendlandC2RBF (w2DEps 0 * ‖w2DX - w2DNode 0‖) ≤
      sideWeightSum w2DIplus w2DNode wendlandC2RBF w2DEps w2DX := by
    rw [sideWeightSum_def, w2DIplus, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3), w2D_w3_zero,
      add_zero]
  rw [hnum_eq, abs_mul, abs_of_pos hw0_pos, div_le_iff₀ htot_pos]
  calc wendlandC2RBF (w2DEps 0 * ‖w2DX - w2DNode 0‖) *
          |frankeJump2D (w2DNode 0) - frankeJump2D w2DX|
      ≤ wendlandC2RBF (w2DEps 0 * ‖w2DX - w2DNode 0‖) * (1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hdiff0 hw0_pos.le
    _ ≤ (1 / 5 : ℝ) * (sideWeightSum w2DIplus w2DNode wendlandC2RBF w2DEps w2DX +
          sideWeightSum w2DIminus w2DNode wendlandC2RBF w2DEps w2DX) := by nlinarith

private lemma w2D_htrig_1 :
    ∀ i ∈ nearWrongNodes w2DIminus w2DNode w2DSigma (1 / 5),
      Real.log (1 / ((2 : ℝ)⁻¹ - w2Dc)) ≤ ((1 : ℝ) * w2DInd i) ^ (1 : ℝ) := by
  intro i hi
  rw [w2D_near, Finset.mem_singleton] at hi
  subst hi
  have hlt : Real.log (1 / ((2 : ℝ)⁻¹ - w2Dc)) ≤ 1 := by
    simpa [w2Dc] using log_two_inv_sub_ten16_le_one
  exact (hlt.trans (by norm_num : (1 : ℝ) ≤ 4)).trans (by simpa using w2D_I1_ge)

private lemma w2D_hjump_le :
    ∀ i ∈ w2DIminus, |frankeJump2D (w2DNode i) - frankeJump2D w2DX| ≤ 6 := by
  have hfx_bounds := franke2D_bounds w2DX (by simp [w2DX, w2Dlp])
  have hfx_eq : frankeJump2D w2DX = 2 + franke2D w2DX := by
    rw [frankeJump2D_def, ite_eq_left]; simp [w2DX, w2Dlp]; norm_num
  intro i hi
  have hi_bounds : -(1 / 5 : ℝ) ≤ franke2D (w2DNode i) ∧ franke2D (w2DNode i) ≤ 2 := by
    simp only [w2DIminus, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> apply franke2D_bounds <;>
      [rw [w2D_node1]; rw [w2D_node2]] <;> simp [w2Dlp]
  have hi_eq : frankeJump2D (w2DNode i) = -1 + franke2D (w2DNode i) := by
    simp only [w2DIminus, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [frankeJump2D_def, ite_eq_right]
    push Not
    rcases hi with rfl | rfl
    · rw [w2D_node1]; simp only [w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [w2D_node2]; simp only [w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  rw [hi_eq, hfx_eq, abs_le]
  exact ⟨by linarith [hi_bounds.1, hfx_bounds.2], by linarith [hi_bounds.2, hfx_bounds.1]⟩

private lemma w2D_hthresh_le :
    smearingThreshold (nearBoundCoeff (nearWrongNodes w2DIminus w2DNode w2DSigma (1 / 5))
        (Real.exp 10)) 6 (1 - 1 / 5) w2DPhiDen 0 10 1 (2 * 100) ≤
      interfaceDist w2DSigma w2DX := by
  rw [smearingThreshold_def, w2D_near, nearBoundCoeff_def, Finset.card_singleton, Nat.cast_one,
    one_mul, mul_zero, sub_zero, div_one (1 : ℝ), Real.rpow_one]
  have hden_ge : (2 / 5 : ℝ) ≤ (1 - 1 / 5) * w2DPhiDen := by linarith [w2D_phiDen_gt]
  have hden_pos : 0 < (1 - 1 / 5 : ℝ) * w2DPhiDen := lt_of_lt_of_le (by norm_num) hden_ge
  have harg_le : Real.exp 10 * 6 / ((1 - 1 / 5) * w2DPhiDen) ≤ 15 * Real.exp 10 := by
    rw [div_le_iff₀ hden_pos]
    calc Real.exp 10 * 6 = Real.exp 10 * (15 * (2 / 5)) := by norm_num
      _ ≤ Real.exp 10 * (15 * ((1 - 1 / 5) * w2DPhiDen)) := by gcongr
      _ = 15 * Real.exp 10 * ((1 - 1 / 5) * w2DPhiDen) := by ring
  have hexp3 : (15 : ℝ) ≤ Real.exp 3 :=
    (by norm_num : (15 : ℝ) ≤ (27 / 10 : ℝ) ^ 3).trans (by simpa using rpow27_le_exp_nat 3)
  have harg_exp13 : Real.exp 10 * 6 / ((1 - 1 / 5) * w2DPhiDen) ≤ Real.exp 13 := by
    refine harg_le.trans ?_
    calc 15 * Real.exp 10 ≤ Real.exp 3 * Real.exp 10 := by gcongr
      _ = Real.exp 13 := by rw [← Real.exp_add]; norm_num
  have hlog_le : Real.log (Real.exp 10 * 6 / ((1 - 1 / 5) * w2DPhiDen)) ≤ 13 := by
    have hpos : 0 < Real.exp 10 * 6 / ((1 - 1 / 5) * w2DPhiDen) :=
      div_pos (mul_pos (Real.exp_pos _) (by norm_num)) hden_pos
    exact (Real.log_le_log hpos harg_exp13).trans_eq (Real.log_exp 13)
  have hmax_le : max 0 (Real.log (Real.exp 10 * 6 / ((1 - 1 / 5) * w2DPhiDen))) ≤ 13 :=
    max_le (by norm_num) hlog_le
  have hid_x : interfaceDist w2DSigma w2DX = 9 / 100 := by
    rw [w2DX, w2D_hid_lp (by norm_num)]; norm_num
  rw [hid_x]
  calc (1 / (2 * 100 : ℝ)) * ((1 / 10 : ℝ) *
          max 0 (Real.log (Real.exp 10 * 6 / ((1 - 1 / 5) * w2DPhiDen))))
      ≤ (1 / (2 * 100 : ℝ)) * ((1 / 10 : ℝ) * 13) := by gcongr
    _ ≤ 9 / 100 := by norm_num

private lemma w2D_herr_le :
    pointwiseError frankeJump2D
      (adaptiveShepardInterp (w2DIplus ∪ w2DIminus) w2DNode (frankeJump2D ∘ w2DNode) wendlandC2RBF
        w2DEps) w2DX ≤ 1 := by
  have hdisj : Disjoint w2DIplus w2DIminus := by rw [w2DIplus, w2DIminus]; decide
  have hx_belt : interfaceDist w2DSigma w2DX ≤ 1 / 10 := by
    rw [w2DX, w2D_hid_lp (by norm_num)]; norm_num
  have hR_cond : (1 : ℝ) / (100 / (1 + w2Dc)) ≤ 1 / 5 - 1 / 10 := by
    have hdiv : (1 : ℝ) / (100 / (1 + w2Dc)) = (1 + w2Dc) / 100 := by field_simp
    rw [hdiv]
    linarith [w2Dc_lt]
  have hnear_eps : ∀ i ∈ nearWrongNodes w2DIminus w2DNode w2DSigma (1 / 5),
      2 * 100 ≤ w2DEps i := fun i hi ↦
    mul_le_adaptiveShape_of_log_le (by norm_num) w2Dc_pos (by linarith [w2Dc_lt])
      (w2D_htrig_1 i hi)
  have hfar_eps : ∀ i ∈ farWrongNodes w2DIminus w2DNode w2DSigma (1 / 5),
      100 / (1 + w2Dc) ≤ w2DEps i := fun _ _ ↦
    le_adaptiveShape (by norm_num) w2Dc_pos (by norm_num) (scatteredIndicator_nonneg _ _ _)
  have hSig : w2DSigma = {z | w2DF z = 0} := rfl
  have hFminus : ∀ i ∈ w2DIminus, w2DF (w2DNode i) < 0 := fun i hi ↦ by
    simp only [w2DIminus, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [w2D_node1]; simp only [w2DF, w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [w2D_node2]; simp only [w2DF, w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hnear_dist : ∀ i ∈ nearWrongNodes w2DIminus w2DNode w2DSigma (1 / 5),
      interfaceDist w2DSigma w2DX ≤ ‖w2DX - w2DNode i‖ := fun i hi ↦ by
    rw [hSig]
    exact interfaceDist_le_norm_sub_of_continuous_sep w2DF_continuous
      (by simp [w2DF, w2DX, w2Dlp]; norm_num) (hFminus i (mem_nearWrongNodes.mp hi).1).le
  have hB3 : w2DPhiDen ≤ sideWeightSum w2DIplus w2DNode wendlandC2RBF w2DEps w2DX := by
    rw [w2DPhiDen]
    refine bound_B3_plus_den_of_eq (j_star := 0) (by rw [w2DIplus]; decide) w2D_localPlus
      fun i _ ↦ wendlandC2RBF_nonneg (mul_nonneg (w2D_eps_nonneg i) (norm_nonneg _))
  rw [pointwiseError_def, abs_sub_comm]
  exact error_le_of_compact_support_zero_far_of_interfaceDist_le (Sigma := w2DSigma)
    (R := 1 / 5) (d_belt := 1 / 10) (ρ := 1) (δ_smooth := 1 / 5) (φ_den := w2DPhiDen) hdisj
    (expDecayBound_wendlandC2RBF_sharp (by norm_num : (0 : ℝ) < 10))
    (fun _ hr ↦ wendlandC2RBF_nonneg hr) (fun _ hs ↦ wendlandC2RBF_of_one_le hs) w2Dc_pos
    (by norm_num) hx_belt hR_cond (by norm_num) (interfaceDist_nonneg w2DSigma w2DX)
    (by norm_num) w2D_hjump_le (lt_trans (by norm_num) w2D_phiDen_gt) hB3 (by norm_num)
    w2D_hsmooth_le hnear_eps hnear_dist hfar_eps w2D_hthresh_le

private lemma w2D_nonconst : frankeJump2D (w2DNode 0) ≠ frankeJump2D (w2DNode 3) := by
  have hf0_eq : frankeJump2D (w2DNode 0) = 2 + franke2D (w2DNode 0) := by
    rw [frankeJump2D_def, w2D_node0, ite_eq_left]; simp [w2Dlp]; norm_num
  have hf3_eq : frankeJump2D (w2DNode 3) = 2 + franke2D (w2DNode 3) := by
    rw [frankeJump2D_def, w2D_node3, ite_eq_left]; simp [w2Dlp]; norm_num
  have hf0_ge : 89 / 250 ≤ franke2D (w2DNode 0) := by
    rw [franke2D_def, w2D_node0]
    simp only [w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht1_nn : 0 ≤ (3 / 4 : ℝ) * Real.exp
        (-(1 / 4 : ℝ) * ((9 * (391 / 1000) - 2) ^ 2 + (9 * 0 - 2) ^ 2)) := by positivity
    have ht3_nn : 0 ≤ (1 / 2 : ℝ) * Real.exp
        (-(1 / 4 : ℝ) * ((9 * (391 / 1000) - 7) ^ 2 + (9 * 0 - 3) ^ 2)) := by positivity
    have ht2_ge : (9 / 25 : ℝ) ≤ (3 / 4 : ℝ) * Real.exp
        (-(1 / 49 : ℝ) * (9 * (391 / 1000) + 1) ^ 2 - (1 / 10 : ℝ) * (9 * 0 + 1)) := by
      have harg_ge : -(52 / 100 : ℝ) ≤
          -(1 / 49 : ℝ) * (9 * (391 / 1000) + 1) ^ 2 - (1 / 10 : ℝ) * (9 * 0 + 1) := by norm_num
      have hexp : (48 / 100 : ℝ) ≤ Real.exp
          (-(1 / 49 : ℝ) * (9 * (391 / 1000) + 1) ^ 2 - (1 / 10 : ℝ) * (9 * 0 + 1)) := by
        linarith [Real.add_one_le_exp (-(52 / 100 : ℝ)), Real.exp_le_exp.mpr harg_ge]
      linarith
    have ht4_le : Real.exp (-((9 * (391 / 1000) - 4) ^ 2) - (9 * 0 - 7) ^ 2) ≤ 1 / 50 := by
      have hexp4 : (50 : ℝ) ≤ Real.exp 4 :=
        (by norm_num : (50 : ℝ) ≤ (27 / 10 : ℝ) ^ 4).trans (by simpa using rpow27_le_exp_nat 4)
      have harg : -((9 * (391 / 1000 : ℝ) - 4) ^ 2) - (9 * (0 : ℝ) - 7) ^ 2 ≤ -4 := by norm_num
      have hexp_inv : Real.exp (-4) ≤ 1 / 50 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp4
      exact (Real.exp_le_exp.mpr harg).trans hexp_inv
    linarith
  have hf3_le : franke2D (w2DNode 3) ≤ 1 / 5 := by
    rw [franke2D_def, w2D_node3]
    simp only [w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hexp2 : (7 : ℝ) ≤ Real.exp 2 :=
      (by norm_num : (7 : ℝ) ≤ (27 / 10 : ℝ) ^ 2).trans (by simpa using rpow27_le_exp_nat 2)
    have hexp3 : (19 : ℝ) ≤ Real.exp 3 :=
      (by norm_num : (19 : ℝ) ≤ (27 / 10 : ℝ) ^ 3).trans (by simpa using rpow27_le_exp_nat 3)
    have hinv2 : Real.exp (-2) ≤ 1 / 7 := by
      simpa [one_div, Real.exp_neg] using inv_anti₀ (by norm_num) hexp2
    have hinv3 : Real.exp (-3) ≤ 1 / 19 := by
      simpa [one_div, Real.exp_neg] using inv_anti₀ (by norm_num) hexp3
    have ht1_le : Real.exp (-(1 / 4 : ℝ) * ((9 * 1 - 2) ^ 2 + (9 * 0 - 2) ^ 2)) ≤ 1 / 19 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans hinv3
    have ht2_le : Real.exp (-(1 / 49 : ℝ) * (9 * 1 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * 0 + 1)) ≤
        1 / 7 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans hinv2
    have ht3_le : Real.exp (-(1 / 4 : ℝ) * ((9 * 1 - 7) ^ 2 + (9 * 0 - 3) ^ 2)) ≤ 1 / 19 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans hinv3
    have ht4_nn : 0 ≤ Real.exp (-((9 * 1 - 4) ^ 2) - (9 * 0 - 7) ^ 2) := (Real.exp_pos _).le
    calc (3 / 4 : ℝ) *
            Real.exp (-(1 / 4 : ℝ) * ((9 * 1 - 2) ^ 2 + (9 * 0 - 2) ^ 2)) +
          (3 / 4 : ℝ) *
            Real.exp (-(1 / 49 : ℝ) * (9 * 1 + 1) ^ 2 - (1 / 10 : ℝ) * (9 * 0 + 1)) +
          (1 / 2 : ℝ) *
            Real.exp (-(1 / 4 : ℝ) * ((9 * 1 - 7) ^ 2 + (9 * 0 - 3) ^ 2)) -
          (1 / 5 : ℝ) * Real.exp (-((9 * 1 - 4) ^ 2) - (9 * 0 - 7) ^ 2)
        ≤ (3 / 4 : ℝ) * (1 / 19) + (3 / 4 : ℝ) * (1 / 7) + (1 / 2 : ℝ) * (1 / 19) -
            (1 / 5 : ℝ) * 0 := by gcongr
      _ ≤ 1 / 5 := by norm_num
  rw [hf0_eq, hf3_eq]
  linarith

/-- Concrete joint intended-domain witness in 2D on `frankeJump2D`: instantiates
`error_le_of_compact_support_zero_far_of_interfaceDist_le` on `EuclideanSpace ℝ (Fin 2)` with
the circular interface `x² + y² - 0.3² = 0`, `wendlandC2RBF`, adaptive parameters
`c = 10 ^ (-16 : ℝ), C = 1, t = 1`, 2D 5-point stencil indicators `indicatorGrid2D`, at least
two nonconstant plus-side nodes, and nonempty near and far wrong-side sets. -/
theorem joint_witness_2D_frankeJump2D :
    ∃ (Iplus Iminus : Finset (Fin 4)) (node : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (h_step : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (R d_belt C₁ C₂ p ε c C t κ M_jump δ δ_smooth :
        ℝ) (j_star : Fin 4),
      Disjoint Iplus Iminus ∧
      (∀ i ∈ Iplus, 0 < node i 0 ^ 2 + node i 1 ^ 2 - (3 / 10 : ℝ) ^ 2) ∧
      (∀ i ∈ Iminus, node i 0 ^ 2 + node i 1 ^ 2 - (3 / 10 : ℝ) ^ 2 < 0) ∧
      0 ≤ x 0 ^ 2 + x 1 ^ 2 - (3 / 10 : ℝ) ^ 2 ∧
      (nearWrongNodes Iminus node
        {z : EuclideanSpace ℝ (Fin 2) | z 0 ^ 2 + z 1 ^ 2 - (3 / 10 : ℝ) ^ 2 = 0} R).Nonempty ∧
      (farWrongNodes Iminus node
        {z : EuclideanSpace ℝ (Fin 2) | z 0 ^ 2 + z 1 ^ 2 - (3 / 10 : ℝ) ^ 2 = 0} R).Nonempty ∧
      (∃ i₁ ∈ Iplus, ∃ i₂ ∈ Iplus, i₁ ≠ i₂ ∧ frankeJump2D (node i₁) ≠ frankeJump2D (node i₂)) ∧
      j_star ∈ Iplus ∧
      ‖x - node j_star‖ = localPlusDist Iplus node x ∧
      ExpDecayBound wendlandC2RBF C₁ C₂ p ∧
      0 < c ∧ c < κ⁻¹ ∧ 0 < ε ∧ 0 ≤ C ∧
      interfaceDist
        {z : EuclideanSpace ℝ (Fin 2) | z 0 ^ 2 + z 1 ^ 2 - (3 / 10 : ℝ) ^ 2 = 0} x ≤ d_belt ∧
      (1 : ℝ) / (ε / (1 + c)) ≤ R - d_belt ∧
      0 ≤ M_jump ∧
      (∀ i ∈ nearWrongNodes Iminus node
        {z : EuclideanSpace ℝ (Fin 2) | z 0 ^ 2 + z 1 ^ 2 - (3 / 10 : ℝ) ^ 2 = 0} R,
        Real.log (1 / (κ⁻¹ - c)) ≤
          (C * scatteredIndicator (uniformStencil2D (node i) h_step) (uniformWeights2D h_step)
            frankeJump2D) ^ t) ∧
      (∀ i ∈ Iminus, |frankeJump2D (node i) - frankeJump2D x| ≤ M_jump) ∧
      δ_smooth < δ ∧
      |∑ i ∈ Iplus,
            wendlandC2RBF (adaptiveShape ε c C t (scatteredIndicator
              (uniformStencil2D (node i) h_step) (uniformWeights2D h_step) frankeJump2D) *
              ‖x - node i‖) * (frankeJump2D (node i) - frankeJump2D x)| /
          (sideWeightSum Iplus node wendlandC2RBF (fun i ↦ adaptiveShape ε c C t
              (scatteredIndicator (uniformStencil2D (node i) h_step)
                (uniformWeights2D h_step) frankeJump2D)) x +
            sideWeightSum Iminus node wendlandC2RBF (fun i ↦ adaptiveShape ε c C t
              (scatteredIndicator (uniformStencil2D (node i) h_step)
                (uniformWeights2D h_step) frankeJump2D)) x) ≤ δ_smooth ∧
      smearingThreshold
          (nearBoundCoeff (nearWrongNodes Iminus node
            {z : EuclideanSpace ℝ (Fin 2) | z 0 ^ 2 + z 1 ^ 2 - (3 / 10 : ℝ) ^ 2 = 0} R) C₁)
          M_jump (δ - δ_smooth)
          (wendlandC2RBF (adaptiveShape ε c C t (scatteredIndicator
            (uniformStencil2D (node j_star) h_step) (uniformWeights2D h_step) frankeJump2D) *
            localPlusDist Iplus node x)) 0 C₂ p (κ * ε) ≤
        interfaceDist
          {z : EuclideanSpace ℝ (Fin 2) | z 0 ^ 2 + z 1 ^ 2 - (3 / 10 : ℝ) ^ 2 = 0} x ∧
      pointwiseError frankeJump2D
        (adaptiveShepardInterp (Iplus ∪ Iminus) node (frankeJump2D ∘ node) wendlandC2RBF
          (fun i ↦ adaptiveShape ε c C t (scatteredIndicator (uniformStencil2D (node i) h_step)
            (uniformWeights2D h_step) frankeJump2D))) x ≤ δ := by
  have hx_belt : interfaceDist w2DSigma w2DX ≤ 1 / 10 := by
    rw [w2DX, w2D_hid_lp (by norm_num)]; norm_num
  have hR_cond : (1 : ℝ) / (100 / (1 + w2Dc)) ≤ 1 / 5 - 1 / 10 := by
    have hdiv : (1 : ℝ) / (100 / (1 + w2Dc)) = (1 + w2Dc) / 100 := by field_simp
    rw [hdiv]; linarith [w2Dc_lt]
  refine ⟨w2DIplus, w2DIminus, w2DNode, 1 / 500, w2DX, 1 / 5, 1 / 10, Real.exp 10, 10, 1, 100,
    w2Dc, 1, 1, 2, 6, 1, 1 / 5, 0, ?_, ?_, ?_, by simp [w2DX, w2Dlp]; norm_num, ?_, ?_,
    ⟨0, by rw [w2DIplus]; decide, 3, by rw [w2DIplus]; decide, by decide, w2D_nonconst⟩,
    by rw [w2DIplus]; decide, w2D_localPlus,
    expDecayBound_wendlandC2RBF_sharp (by norm_num : (0 : ℝ) < 10), w2Dc_pos,
    by linarith [w2Dc_lt], by norm_num, by norm_num, hx_belt, hR_cond, by norm_num, w2D_htrig_1,
    w2D_hjump_le, by norm_num, w2D_hsmooth_le, w2D_hthresh_le, w2D_herr_le⟩
  · rw [w2DIplus, w2DIminus]; decide
  · intro i hi
    simp only [w2DIplus, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [w2D_node0]; simp only [w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [w2D_node3]; simp only [w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · intro i hi
    simp only [w2DIminus, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [w2D_node1]; simp only [w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [w2D_node2]; simp only [w2Dlp, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · change (nearWrongNodes w2DIminus w2DNode w2DSigma (1 / 5)).Nonempty
    rw [w2D_near]; exact Finset.singleton_nonempty 1
  · change (farWrongNodes w2DIminus w2DNode w2DSigma (1 / 5)).Nonempty
    rw [w2D_far]; exact Finset.singleton_nonempty 2

end AdaptiveShepard

end Papers.arxiv_2606_20332

end
