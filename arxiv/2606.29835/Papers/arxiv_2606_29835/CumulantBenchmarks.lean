module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buxin Su, Weijie Su, Chendi Wang, "A
   Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial
   Census", arXiv:2606.29835 (v1), https://arxiv.org/abs/2606.29835v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29835.EdgeworthBounds
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import PaperLib.Probability.Distributions.DiscreteGaussianSubgaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import TauCeti.Probability.Distributions.DiscreteGaussian.Moments

/-!
# Numerical Fourth Cumulant Ratio Benchmarks (`fact:lambda_4`)

This module formalizes the numerical benchmark values for the standardized discrete Gaussian fourth
cumulant ratio $\lambda_4(\sigma) = \kappa_4 / \kappa_2^2$ across all seven parameter choices
$\sigma^2 \in \{0.1, 0.2, 0.4, 1.0, 2.0, 4.0, 10.0\}$ from Appendix A.1 (`fact:lambda_4`) of Su,
Su, and Wang (*A Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S.
Decennial Census*, `arXiv:2606.29835v1`), using truncated direct series for small $\sigma^2$ and
Poisson-theta series enclosures for $\sigma^2 \ge 1$.

## Main declarations

- `Papers.arxiv_2606_29835.fact_lambda_4`

## Source correspondence

- `arxiv_sections/08_appendix.tex` (Appendix A.1, `fact:lambda_4`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_29835

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Topology

/-! ### Numerical fourth cumulant ratio benchmarks (`fact:lambda_4`) -/
section FactLambda4

private lemma exp_neg_half_bounds :
    (0.606530 : ℝ) < Real.exp (-1 / 2) ∧ Real.exp (-1 / 2) < 0.606531 := by
  have hsq : Real.exp (-1 / 2) ^ 2 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos (-1 / 2 : ℝ)
  have h1 := Real.exp_neg_one_gt_d9
  have h2 := Real.exp_neg_one_lt_d9
  constructor <;> nlinarith

private lemma exp_neg_quarter_bounds :
    (0.778800 : ℝ) < Real.exp (-1 / 4) ∧ Real.exp (-1 / 4) < 0.778802 := by
  have hsq : Real.exp (-1 / 4) ^ 2 = Real.exp (-1 / 2) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos (-1 / 4 : ℝ)
  obtain ⟨h1, h2⟩ := exp_neg_half_bounds
  constructor <;> nlinarith

private lemma exp_neg_one_d7_bounds :
    (0.3678794 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 0.3678795 :=
  ⟨by linarith [Real.exp_neg_one_gt_d9], by linarith [Real.exp_neg_one_lt_d9]⟩

private lemma four_add_pow_four_le (n : ℕ) : ((n : ℝ) + 4) ^ 4 ≤ 256 * (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 256 * (3 : ℝ) ^ (n + 1) = 3 * (256 * (3 : ℝ) ^ n) by ring, Nat.cast_succ]
    have hx4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : ((n : ℝ) + 1) + 4 ≤ (5 / 4 : ℝ) * ((n : ℝ) + 4) := by linarith
    have hpow := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow] at hpow
    have hstep : (((n : ℝ) + 1) + 4) ^ 4 ≤ 3 * ((n : ℝ) + 4) ^ 4 :=
      hpow.trans (mul_le_mul_of_nonneg_right (by norm_num : (5 / 4 : ℝ) ^ 4 ≤ 3) (by positivity))
    linarith

private lemma discreteGaussian_small_tail_le {s B : ℝ} (hs : 0 < s) (hs2 : 5 / 4 ≤ 1 / (2 * s ^ 2))
    (hB : Real.exp (-16 / (2 * s ^ 2)) ≤ B) (r : ℕ) (hr : r ≤ 4) :
    ∑' n : ℕ, ((n : ℝ) + 4) ^ r * Real.exp (-((n : ℝ) + 4) ^ 2 / (2 * s ^ 2)) ≤
      256 * B * (100 / 99) := by
  have hexp10 : Real.exp (-8 / (2 * s ^ 2)) ≤ (1 / 1000 : ℝ) := by
    have hmul8 : -8 / (2 * s ^ 2) = -8 * (1 / (2 * s ^ 2)) := by ring
    have hle : -8 / (2 * s ^ 2) ≤ -(10 : ℝ) := by linarith
    have hex : Real.exp (-8 / (2 * s ^ 2)) ≤ Real.exp (-1) ^ 10 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)
    have hp : Real.exp (-1) ^ 10 ≤ (0.37 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) 10
    exact hex.trans (hp.trans (by norm_num))
  have hterm (n : ℕ) : ((n : ℝ) + 4) ^ r * Real.exp (-((n : ℝ) + 4) ^ 2 / (2 * s ^ 2)) ≤
      (256 * B) * (1 / 100 : ℝ) ^ n := by
    have hrpow : ((n : ℝ) + 4) ^ r ≤ ((n : ℝ) + 4) ^ 4 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr
    have hexp_n : Real.exp (-((n : ℝ) + 4) ^ 2 / (2 * s ^ 2)) ≤
        Real.exp (-16 / (2 * s ^ 2)) * Real.exp (-8 / (2 * s ^ 2)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hsq : (16 : ℝ) + 8 * (n : ℝ) ≤ ((n : ℝ) + 4) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : 0 ≤ 1 / (2 * s ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hsq hpos
      linarith [show -((n : ℝ) + 4) ^ 2 / (2 * s ^ 2) = -(((n : ℝ) + 4) ^ 2 * (1 / (2 * s ^ 2)))
        by ring, show -16 / (2 * s ^ 2) + (n : ℝ) * (-8 / (2 * s ^ 2)) =
          -((16 + 8 * (n : ℝ)) * (1 / (2 * s ^ 2))) by ring]
    have hpow_le : (3 : ℝ) ^ n * Real.exp (-8 / (2 * s ^ 2)) ^ n ≤ (1 / 100 : ℝ) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    calc ((n : ℝ) + 4) ^ r * Real.exp (-((n : ℝ) + 4) ^ 2 / (2 * s ^ 2))
        ≤ (256 * (3 : ℝ) ^ n) * (B * Real.exp (-8 / (2 * s ^ 2)) ^ n) :=
          mul_le_mul (hrpow.trans (four_add_pow_four_le n))
            (hexp_n.trans (mul_le_mul_of_nonneg_right hB (pow_nonneg (Real.exp_pos _).le n)))
            (Real.exp_pos _).le (by positivity)
      _ = (256 * B) * ((3 : ℝ) ^ n * Real.exp (-8 / (2 * s ^ 2)) ^ n) := by ring
      _ ≤ (256 * B) * (1 / 100 : ℝ) ^ n := by
          gcongr; exact mul_nonneg (by norm_num) ((Real.exp_pos _).le.trans hB)
  have hgeom : Summable fun n : ℕ ↦ (256 * B) * (1 / 100 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumm : Summable fun n : ℕ ↦
      ((n : ℝ) + 4) ^ r * Real.exp (-((n : ℝ) + 4) ^ 2 / (2 * s ^ 2)) :=
    hgeom.of_nonneg_of_le (fun _ ↦ by positivity) hterm
  exact (hsumm.tsum_le_tsum hterm hgeom).trans_eq (by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring)

private lemma discreteGaussian_moment_trunc_bounds {s : ℝ} (hs : 0 < s)
    (hs2 : 5 / 4 ≤ 1 / (2 * s ^ 2)) {B T : ℝ} (hB : Real.exp (-16 / (2 * s ^ 2)) ≤ B)
    (hT : 2 * (256 * B * (100 / 99)) ≤ T)
    {w1l w1h w2l w2h w3l w3h : ℝ}
    (hw1l : w1l ≤ Real.exp (-1 / (2 * s ^ 2))) (hw1h : Real.exp (-1 / (2 * s ^ 2)) ≤ w1h)
    (hw2l : w2l ≤ Real.exp (-4 / (2 * s ^ 2))) (hw2h : Real.exp (-4 / (2 * s ^ 2)) ≤ w2h)
    (hw3l : w3l ≤ Real.exp (-9 / (2 * s ^ 2))) (hw3h : Real.exp (-9 / (2 * s ^ 2)) ≤ w3h) :
    (1 + 2 * (w1l + w2l + w3l) ≤ Real.gaussianLatticeSum 0 s ∧
      Real.gaussianLatticeSum 0 s ≤ 1 + 2 * (w1h + w2h + w3h) + T) ∧
    (2 * (w1l + 4 * w2l + 9 * w3l) ≤
        ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * s ^ 2)) ∧
      ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * s ^ 2)) ≤
        2 * (w1h + 4 * w2h + 9 * w3h) + T) ∧
    (2 * (w1l + 16 * w2l + 81 * w3l) ≤
        ∑' k : ℤ, (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * s ^ 2)) ∧
      ∑' k : ℤ, (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * s ^ 2)) ≤
        2 * (w1h + 16 * w2h + 81 * w3h) + T) := by
  have hsplit_r (p : ℕ) (hp : p ≤ 2) :
      ∑' k : ℤ, (k : ℝ) ^ (2 * p) * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * s ^ 2)) =
        (if p = 0 then 1 else 0) +
          2 * (Real.exp (-1 / (2 * s ^ 2)) + (2 : ℝ) ^ (2 * p) * Real.exp (-4 / (2 * s ^ 2)) +
            (3 : ℝ) ^ (2 * p) * Real.exp (-9 / (2 * s ^ 2))) +
          2 * ∑' n : ℕ, ((n : ℝ) + 4) ^ (2 * p) * Real.exp (-((n : ℝ) + 4) ^ 2 / (2 * s ^ 2)) := by
    have hsumm := Real.summable_pow_mul_exp_neg_sub_sq (2 * p) 0 hs.ne'
    have hev : Function.Even fun z : ℤ ↦
        (z : ℝ) ^ (2 * p) * Real.exp (-((z : ℝ) - 0) ^ 2 / (2 * s ^ 2)) := by
      intro z; simp only [Int.cast_neg, sub_zero, neg_sq, Even.neg_pow (even_two_mul p)]
    have hsZ := tsum_int_eq_zero_add_two_mul_tsum_pnat hev hsumm
    have hpnat : ∑' m : ℕ+, ((m : ℤ) : ℝ) ^ (2 * p) * Real.exp (-(((m : ℤ) : ℝ) - 0) ^ 2 /
          (2 * s ^ 2)) =
        ∑' m : ℕ, ((m : ℝ) + 1) ^ (2 * p) * Real.exp (-((m : ℝ) + 1) ^ 2 / (2 * s ^ 2)) := by
      rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦
        ((m : ℤ) : ℝ) ^ (2 * p) * Real.exp (-(((m : ℤ) : ℝ) - 0) ^ 2 / (2 * s ^ 2)))]
      refine tsum_congr fun m ↦ ?_
      push_cast; simp only [sub_zero]
    have hsumm_nat : Summable fun m : ℕ ↦
        ((m : ℝ) + 1) ^ (2 * p) * Real.exp (-((m : ℝ) + 1) ^ 2 / (2 * s ^ 2)) := by
      refine (hsumm.comp_injective (add_left_injective 1 |>.comp Nat.cast_injective)).congr
        fun m ↦ by simp only [Function.comp_apply, sub_zero]; push_cast; rfl
    have hsum3 := hsumm_nat.sum_add_tsum_nat_add 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hsum3
    norm_num at hsum3
    have hshift : ∑' n : ℕ, ((n : ℝ) + 3 + 1) ^ (2 * p) *
          Real.exp (-((n : ℝ) + 3 + 1) ^ 2 / (2 * s ^ 2)) =
        ∑' n : ℕ, ((n : ℝ) + 4) ^ (2 * p) * Real.exp (-((n : ℝ) + 4) ^ 2 / (2 * s ^ 2)) :=
      tsum_congr fun n ↦ by ring_nf
    have hz0 : ((0 : ℤ) : ℝ) ^ (2 * p) * Real.exp (-(((0 : ℤ) : ℝ) - 0) ^ 2 / (2 * s ^ 2)) =
        if p = 0 then 1 else 0 := by
      rcases eq_or_ne p 0 with rfl | hne <;> simp [*]
    rw [hsZ, hpnat, ← hsum3, hshift, hz0, two_nsmul]
    ring_nf
  have hZ_eq : Real.gaussianLatticeSum 0 s =
      ∑' k : ℤ, Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * s ^ 2)) := by
    rw [Real.gaussianLatticeSum_def]
  have hS0 := hsplit_r 0 (by decide)
  have hS2 := hsplit_r 1 (by decide)
  have hS4 := hsplit_r 2 (by decide)
  have htail0 := (discreteGaussian_small_tail_le hs hs2 hB 0 (by decide)).trans
    (by linarith [mul_le_mul_of_nonneg_left (le_refl (256 * B * (100 / 99))) zero_le_two] :
      256 * B * (100 / 99) ≤ T / 2)
  have htail2 := (discreteGaussian_small_tail_le hs hs2 hB 2 (by decide)).trans
    (by linarith : 256 * B * (100 / 99) ≤ T / 2)
  have htail4 := (discreteGaussian_small_tail_le hs hs2 hB 4 (by decide)).trans
    (by linarith : 256 * B * (100 / 99) ≤ T / 2)
  have hnn0 : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 4) ^ (2 * 0) * Real.exp (-((n : ℝ) + 4) ^ 2 /
      (2 * s ^ 2)) := tsum_nonneg fun _ ↦ by positivity
  have hnn2 : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 4) ^ (2 * 1) * Real.exp (-((n : ℝ) + 4) ^ 2 /
      (2 * s ^ 2)) := tsum_nonneg fun _ ↦ by positivity
  have hnn4 : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 4) ^ (2 * 2) * Real.exp (-((n : ℝ) + 4) ^ 2 /
      (2 * s ^ 2)) := tsum_nonneg fun _ ↦ by positivity
  simp only [mul_zero, pow_zero, one_mul, ↓reduceIte, mul_one,
    show (2 : ℕ) * 2 = 4 from rfl, OfNat.ofNat_ne_zero, one_ne_zero] at hS0 hS2 hS4
  simp only [mul_zero, pow_zero, one_mul, mul_one,
    show (2 : ℕ) * 2 = 4 from rfl] at htail0 htail2 htail4 hnn0 hnn2 hnn4
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num, show (3 : ℝ) ^ 2 = 9 by norm_num] at hS2
  rw [show (2 : ℝ) ^ 4 = 16 by norm_num, show (3 : ℝ) ^ 4 = 81 by norm_num] at hS4
  rw [hZ_eq, hS0]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma cumulantRatio_four_eq_moment_ratio {s : ℝ} (hs : 0 < s) :
    cumulantRatio 4 s =
      (∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 s) /
        (∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s) ^ 2 - 3 := by
  have hκ2 := cumulant_two_discreteGaussian hs
  have hκ2_pos := cumulant_two_discreteGaussian_pos hs
  have hκ4 := cumulant_four_discreteGaussian hs
  rw [cumulantRatio_apply, hκ4, show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num,
    Real.rpow_natCast, hκ2]
  have hm2_ne : ∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s ≠ 0 := by
    rw [← hκ2]; exact hκ2_pos.ne'
  field_simp [hm2_ne]

private lemma cumulantRatio_four_small_enclosure {s : ℝ} (hs : 0 < s)
    {Zl Zh N2l N2h N4l N4h lo hi : ℝ} (hZl : 0 < Zl) (hZ : Zl ≤ Real.gaussianLatticeSum 0 s ∧
      Real.gaussianLatticeSum 0 s ≤ Zh)
    (hN2l : 0 < N2l) (hN2 : N2l ≤ ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 /
      (2 * s ^ 2)) ∧ ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * s ^ 2)) ≤ N2h)
    (hN4l : 0 ≤ N4l) (hN4 : N4l ≤ ∑' k : ℤ, (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) - 0) ^ 2 /
      (2 * s ^ 2)) ∧ ∑' k : ℤ, (k : ℝ) ^ 4 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * s ^ 2)) ≤ N4h)
    (hlo : lo < (N4l / Zh) / (N2h / Zl) ^ 2 - 3)
    (hhi : (N4h / Zl) / (N2l / Zh) ^ 2 - 3 < hi) :
    lo < cumulantRatio 4 s ∧ cumulantRatio 4 s < hi := by
  have hZpos := Real.gaussianLatticeSum_pos 0 hs.ne'
  have hZh_pos : 0 < Zh := hZl.trans_le (hZ.1.trans hZ.2)
  have hm2_eq := integral_pow_intCast_discreteGaussianMeasure 0 hs 2
  have hm4_eq := integral_pow_intCast_discreteGaussianMeasure 0 hs 4
  have hm2_lo : N2l / Zh ≤ ∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s := by
    rw [hm2_eq]
    exact div_le_div₀ (hN2l.le.trans hN2.1) hN2.1 hZpos hZ.2
  have hm2_hi : ∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s ≤ N2h / Zl := by
    rw [hm2_eq]
    exact div_le_div₀ (hN2l.le.trans (hN2.1.trans hN2.2)) hN2.2 hZl hZ.1
  have hm4_lo : N4l / Zh ≤ ∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 s := by
    rw [hm4_eq]
    exact div_le_div₀ (hN4l.trans hN4.1) hN4.1 hZpos hZ.2
  have hm4_hi : ∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 s ≤ N4h / Zl := by
    rw [hm4_eq]
    exact div_le_div₀ (hN4l.trans (hN4.1.trans hN4.2)) hN4.2 hZl hZ.1
  have hm2_lo_pos : 0 < N2l / Zh := div_pos hN2l hZh_pos
  have hm2_pos : 0 < ∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s :=
    hm2_lo_pos.trans_le hm2_lo
  have hrat_lo : (N4l / Zh) / (N2h / Zl) ^ 2 ≤
      (∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 s) /
        (∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s) ^ 2 := by
    refine div_le_div₀ (integral_nonneg fun _ ↦ by positivity) hm4_lo (sq_pos_of_pos hm2_pos) ?_
    exact pow_le_pow_left₀ hm2_pos.le hm2_hi 2
  have hrat_hi : (∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 s) /
        (∫ k : ℤ, (k : ℝ) ^ 2 ∂discreteGaussianMeasure 0 s) ^ 2 ≤ (N4h / Zl) / (N2l / Zh) ^ 2 := by
    refine div_le_div₀ (div_nonneg (hN4l.trans (hN4.1.trans hN4.2)) hZl.le) hm4_hi
      (sq_pos_of_pos hm2_lo_pos) ?_
    exact pow_le_pow_left₀ hm2_lo_pos.le hm2_lo 2
  rw [cumulantRatio_four_eq_moment_ratio hs]
  exact ⟨by linarith, by linarith⟩

private lemma fact_lambda4_01 :
    |cumulantRatio 4 (Real.sqrt (1 / 10)) - 72.21| < 1 / 200 := by
  have hs : 0 < Real.sqrt (1 / 10) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt (1 / 10) ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
  obtain ⟨he1l, he1h⟩ := exp_neg_one_d7_bounds
  have he5l : (0.00673794 : ℝ) ≤ Real.exp (-1 / (2 * Real.sqrt (1 / 10) ^ 2)) := by
    rw [hs2, show (-1 / (2 * (1 / 10 : ℝ)) : ℝ) = ((5 : ℕ) : ℝ) * (-1) by norm_num,
      Real.exp_nat_mul]
    have hpow := pow_le_pow_left₀ (by norm_num) he1l.le 5
    exact (by norm_num : (0.00673794 : ℝ) ≤ 0.3678794 ^ 5).trans hpow
  have he5h : Real.exp (-1 / (2 * Real.sqrt (1 / 10) ^ 2)) ≤ 0.00673796 := by
    rw [hs2, show (-1 / (2 * (1 / 10 : ℝ)) : ℝ) = ((5 : ℕ) : ℝ) * (-1) by norm_num,
      Real.exp_nat_mul]
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le he1h.le 5
    exact hpow.trans (by norm_num)
  have he20l : (2.061e-9 : ℝ) ≤ Real.exp (-4 / (2 * Real.sqrt (1 / 10) ^ 2)) := by
    rw [hs2, show (-4 / (2 * (1 / 10 : ℝ)) : ℝ) = ((4 : ℕ) : ℝ) * (-5) by norm_num,
      Real.exp_nat_mul, show (-5 : ℝ) = -1 / (2 * Real.sqrt (1 / 10) ^ 2) by rw [hs2]; norm_num]
    have hpow := pow_le_pow_left₀ (by norm_num) he5l 4
    exact (by norm_num : (2.061e-9 : ℝ) ≤ 0.00673794 ^ 4).trans hpow
  have he20h : Real.exp (-4 / (2 * Real.sqrt (1 / 10) ^ 2)) ≤ 2.062e-9 := by
    rw [hs2, show (-4 / (2 * (1 / 10 : ℝ)) : ℝ) = ((4 : ℕ) : ℝ) * (-5) by norm_num,
      Real.exp_nat_mul, show (-5 : ℝ) = -1 / (2 * Real.sqrt (1 / 10) ^ 2) by rw [hs2]; norm_num]
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le he5h 4
    exact hpow.trans (by norm_num)
  have he45h : Real.exp (-9 / (2 * Real.sqrt (1 / 10) ^ 2)) ≤ 3e-20 := by
    rw [hs2, show (-9 / (2 * (1 / 10 : ℝ)) : ℝ) = ((9 : ℕ) : ℝ) * (-5) by norm_num,
      Real.exp_nat_mul, show (-5 : ℝ) = -1 / (2 * Real.sqrt (1 / 10) ^ 2) by rw [hs2]; norm_num]
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le he5h 9
    exact hpow.trans (by norm_num)
  have he80h : Real.exp (-16 / (2 * Real.sqrt (1 / 10) ^ 2)) ≤ 1e-34 := by
    rw [hs2, show (-16 / (2 * (1 / 10 : ℝ)) : ℝ) = ((80 : ℕ) : ℝ) * (-1) by norm_num,
      Real.exp_nat_mul]
    have he1_37 : Real.exp (-1) ≤ 0.37 := he1h.le.trans (by norm_num)
    have hp5 : Real.exp (-1) ^ 5 ≤ 7 / 1000 :=
      (pow_le_pow_left₀ (Real.exp_pos _).le he1_37 5).trans (by norm_num)
    have hp20 : Real.exp (-1) ^ 20 ≤ 3e-9 := by
      rw [show (20 : ℕ) = 5 * 4 from rfl, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hp5 4).trans (by norm_num)
    rw [show (80 : ℕ) = 20 * 4 from rfl, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp20 4).trans (by norm_num)
  obtain ⟨hZ, hS2, hS4⟩ := discreteGaussian_moment_trunc_bounds hs (by rw [hs2]; norm_num)
    he80h (by norm_num : 2 * (256 * (1e-34 : ℝ) * (100 / 99)) ≤ 1e-30) he5l he5h he20l he20h
    (Real.exp_pos _).le he45h
  have henc := cumulantRatio_four_small_enclosure hs (by norm_num) hZ (by norm_num) hS2
    (by norm_num) hS4 (lo := 72.21 - 1 / 200) (hi := 72.21 + 1 / 200) (by norm_num) (by norm_num)
  exact abs_lt.mpr ⟨by linarith [henc.1], by linarith [henc.2]⟩

private lemma fact_lambda4_02 :
    |cumulantRatio 4 (Real.sqrt (1 / 5)) - 4.12| < 1 / 200 := by
  have hs : 0 < Real.sqrt (1 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt (1 / 5) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨he1l, he1h⟩ := exp_neg_one_d7_bounds
  obtain ⟨hehl, hehh⟩ := exp_neg_half_bounds
  have he25l : (0.0820848 : ℝ) ≤ Real.exp (-1 / (2 * Real.sqrt (1 / 5) ^ 2)) := by
    rw [hs2, show (-1 / (2 * (1 / 5 : ℝ)) : ℝ) = ((2 : ℕ) : ℝ) * (-1) + (-1 / 2) by norm_num,
      Real.exp_add, Real.exp_nat_mul]
    have hmul := mul_le_mul (pow_le_pow_left₀ (by norm_num) he1l.le 2) hehl.le (by norm_num)
      (by positivity)
    exact (by norm_num : (0.0820848 : ℝ) ≤ 0.3678794 ^ 2 * 0.606530).trans hmul
  have he25h : Real.exp (-1 / (2 * Real.sqrt (1 / 5) ^ 2)) ≤ 0.0820852 := by
    rw [hs2, show (-1 / (2 * (1 / 5 : ℝ)) : ℝ) = ((2 : ℕ) : ℝ) * (-1) + (-1 / 2) by norm_num,
      Real.exp_add, Real.exp_nat_mul]
    have hmul := mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he1h.le 2) hehh.le
      (Real.exp_pos _).le (by positivity)
    exact hmul.trans (by norm_num)
  have he10l : (4.5399e-5 : ℝ) ≤ Real.exp (-4 / (2 * Real.sqrt (1 / 5) ^ 2)) := by
    rw [hs2, show (-4 / (2 * (1 / 5 : ℝ)) : ℝ) = ((2 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) * (-1)) by
      norm_num, Real.exp_nat_mul, Real.exp_nat_mul]
    have hp5 := (by norm_num : (0.00673794 : ℝ) ≤ 0.3678794 ^ 5).trans
      (pow_le_pow_left₀ (by norm_num) he1l.le 5)
    exact (by norm_num : (4.5399e-5 : ℝ) ≤ 0.00673794 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hp5 2)
  have he10h : Real.exp (-4 / (2 * Real.sqrt (1 / 5) ^ 2)) ≤ 4.5401e-5 := by
    rw [hs2, show (-4 / (2 * (1 / 5 : ℝ)) : ℝ) = ((2 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) * (-1)) by
      norm_num, Real.exp_nat_mul, Real.exp_nat_mul]
    have hp5 := (pow_le_pow_left₀ (Real.exp_pos _).le he1h.le 5).trans
      (by norm_num : (0.3678795 : ℝ) ^ 5 ≤ 0.00673796)
    exact (pow_le_pow_left₀ (by positivity) hp5 2).trans (by norm_num)
  have he225h : Real.exp (-9 / (2 * Real.sqrt (1 / 5) ^ 2)) ≤ 2e-10 := by
    rw [hs2, show (-9 / (2 * (1 / 5 : ℝ)) : ℝ) = ((4 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) * (-1)) +
      (-1 / (2 * Real.sqrt (1 / 5) ^ 2)) by rw [hs2]; norm_num, Real.exp_add, Real.exp_nat_mul,
      Real.exp_nat_mul]
    have hp5 := (pow_le_pow_left₀ (Real.exp_pos _).le he1h.le 5).trans
      (by norm_num : (0.3678795 : ℝ) ^ 5 ≤ 0.00673796)
    have hp20 := (pow_le_pow_left₀ (by positivity) hp5 4).trans (by norm_num : (0.00673796 : ℝ) ^ 4
      ≤ 2.062e-9)
    have hmul := mul_le_mul hp20 he25h (Real.exp_pos _).le (by norm_num)
    exact hmul.trans (by norm_num)
  have he40h : Real.exp (-16 / (2 * Real.sqrt (1 / 5) ^ 2)) ≤ 1e-17 := by
    rw [hs2, show (-16 / (2 * (1 / 5 : ℝ)) : ℝ) = ((40 : ℕ) : ℝ) * (-1) by norm_num,
      Real.exp_nat_mul]
    have hp5 := (pow_le_pow_left₀ (Real.exp_pos _).le (he1h.le.trans (by norm_num)) 5).trans
      (by norm_num : (0.37 : ℝ) ^ 5 ≤ 7 / 1000)
    have hp20' : Real.exp (-1) ^ 20 ≤ 3e-9 := by
      rw [show (20 : ℕ) = 5 * 4 from rfl, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hp5 4).trans (by norm_num)
    rw [show (40 : ℕ) = 20 * 2 from rfl, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hp20' 2).trans (by norm_num)
  obtain ⟨hZ, hS2, hS4⟩ := discreteGaussian_moment_trunc_bounds hs (by rw [hs2]; norm_num)
    he40h (by norm_num : 2 * (256 * (1e-17 : ℝ) * (100 / 99)) ≤ 1e-13) he25l he25h he10l he10h
    (Real.exp_pos _).le he225h
  have henc := cumulantRatio_four_small_enclosure hs (by norm_num) hZ (by norm_num) hS2
    (by norm_num) hS4 (lo := 4.12 - 1 / 200) (hi := 4.12 + 1 / 200) (by norm_num) (by norm_num)
  exact abs_lt.mpr ⟨by linarith [henc.1], by linarith [henc.2]⟩

private lemma fact_lambda4_04 :
    |cumulantRatio 4 (Real.sqrt (2 / 5)) - 0.19| < 1 / 200 := by
  have hs : 0 < Real.sqrt (2 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨he1l, he1h⟩ := exp_neg_one_d7_bounds
  obtain ⟨heql, heqh⟩ := exp_neg_quarter_bounds
  have he125l : (0.286504 : ℝ) ≤ Real.exp (-1 / (2 * Real.sqrt (2 / 5) ^ 2)) := by
    rw [hs2, show (-1 / (2 * (2 / 5 : ℝ)) : ℝ) = (-1) + (-1 / 4) by norm_num, Real.exp_add]
    exact (by norm_num : (0.286504 : ℝ) ≤ 0.3678794 * 0.778800).trans
      (mul_le_mul he1l.le heql.le (by norm_num) (by positivity))
  have he125h : Real.exp (-1 / (2 * Real.sqrt (2 / 5) ^ 2)) ≤ 0.286506 := by
    rw [hs2, show (-1 / (2 * (2 / 5 : ℝ)) : ℝ) = (-1) + (-1 / 4) by norm_num, Real.exp_add]
    exact (mul_le_mul he1h.le heqh.le (Real.exp_pos _).le (by positivity)).trans (by norm_num)
  have he5l : (0.00673794 : ℝ) ≤ Real.exp (-4 / (2 * Real.sqrt (2 / 5) ^ 2)) := by
    rw [hs2, show (-4 / (2 * (2 / 5 : ℝ)) : ℝ) = ((5 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (0.00673794 : ℝ) ≤ 0.3678794 ^ 5).trans
      (pow_le_pow_left₀ (by norm_num) he1l.le 5)
  have he5h : Real.exp (-4 / (2 * Real.sqrt (2 / 5) ^ 2)) ≤ 0.00673796 := by
    rw [hs2, show (-4 / (2 * (2 / 5 : ℝ)) : ℝ) = ((5 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he1h.le 5).trans (by norm_num)
  have he11l : (1.300e-5 : ℝ) ≤ Real.exp (-9 / (2 * Real.sqrt (2 / 5) ^ 2)) := by
    rw [hs2, show (-9 / (2 * (2 / 5 : ℝ)) : ℝ) = ((2 : ℕ) : ℝ) * (-4 / (2 * Real.sqrt (2 / 5) ^ 2))
      + (-1 / (2 * Real.sqrt (2 / 5) ^ 2)) by rw [hs2]; norm_num, Real.exp_add, Real.exp_nat_mul]
    exact (by norm_num : (1.300e-5 : ℝ) ≤ 0.00673794 ^ 2 * 0.286504).trans
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) he5l 2) he125l (by norm_num) (by positivity))
  have he11h : Real.exp (-9 / (2 * Real.sqrt (2 / 5) ^ 2)) ≤ 1.301e-5 := by
    rw [hs2, show (-9 / (2 * (2 / 5 : ℝ)) : ℝ) = ((2 : ℕ) : ℝ) * (-4 / (2 * Real.sqrt (2 / 5) ^ 2))
      + (-1 / (2 * Real.sqrt (2 / 5) ^ 2)) by rw [hs2]; norm_num, Real.exp_add, Real.exp_nat_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he5h 2) he125h (Real.exp_pos _).le
      (by positivity)).trans (by norm_num)
  have he20h : Real.exp (-16 / (2 * Real.sqrt (2 / 5) ^ 2)) ≤ 3e-9 := by
    rw [hs2, show (-16 / (2 * (2 / 5 : ℝ)) : ℝ) = ((20 : ℕ) : ℝ) * (-1) by norm_num,
      Real.exp_nat_mul, show (20 : ℕ) = 5 * 4 from rfl, pow_mul]
    have hp5 := (pow_le_pow_left₀ (Real.exp_pos _).le (he1h.le.trans (by norm_num)) 5).trans
      (by norm_num : (0.37 : ℝ) ^ 5 ≤ 7 / 1000)
    exact (pow_le_pow_left₀ (by positivity) hp5 4).trans (by norm_num)
  obtain ⟨hZ, hS2, hS4⟩ := discreteGaussian_moment_trunc_bounds hs (by rw [hs2]; norm_num)
    he20h (by norm_num : 2 * (256 * (3e-9 : ℝ) * (100 / 99)) ≤ 2e-6) he125l he125h he5l he5h he11l
    he11h
  have henc := cumulantRatio_four_small_enclosure hs (by norm_num) hZ (by norm_num) hS2
    (by norm_num) hS4 (lo := 0.19 - 1 / 200) (hi := 0.19 + 1 / 200) (by norm_num) (by norm_num)
  exact abs_lt.mpr ⟨by linarith [henc.1], by linarith [henc.2]⟩

private lemma summable_theta_series_local {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * q ^ ((n + 1) ^ 2) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hgeom : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * q ^ (n + 1) :=
    ((summable_pow_mul_geometric_of_norm_lt_one k hnorm).comp_injective
      (add_left_injective 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  exact hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)) (by positivity)

private lemma iteratedDeriv_tsum_local {f : ℕ → ℝ → ℝ} {v : ℕ → ℕ → ℝ} {N : ℕ∞}
    (hf : ∀ n, ContDiff ℝ N (f n)) (hv : ∀ k : ℕ, (k : ℕ∞) ≤ N → Summable (v k))
    (h'f : ∀ (k n : ℕ) (x : ℝ), (k : ℕ∞) ≤ N → ‖iteratedDeriv k (f n) x‖ ≤ v k n)
    {k : ℕ} (hk : (k : ℕ∞) ≤ N) (x : ℝ) :
    iteratedDeriv k (fun y ↦ ∑' n : ℕ, f n y) x = ∑' n : ℕ, iteratedDeriv k (f n) x := by
  have hF := iteratedFDeriv_tsum_apply hf hv (fun k' n x' hk' ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact h'f k' n x' hk') hk x
  have hsumF : Summable fun n : ℕ ↦ iteratedFDeriv ℝ k (f n) x :=
    (hv k hk).of_norm_bounded fun n ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact h'f k n x hk
  change (iteratedFDeriv ℝ k (fun y ↦ ∑' n : ℕ, f n y) x) (fun _ ↦ 1) =
    ∑' n : ℕ, (iteratedFDeriv ℝ k (f n) x) (fun _ ↦ 1)
  rw [hF]; exact ContinuousMultilinearMap.tsum_eval hsumF fun _ ↦ 1

private lemma iteratedDeriv_cos_local (k : ℕ) :
    iteratedDeriv k Real.cos = fun x ↦ Real.cos (x + (k : ℝ) * (Real.pi / 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; ext x
    have hd : HasDerivAt (fun y ↦ Real.cos (y + (k : ℝ) * (Real.pi / 2)))
        (-Real.sin (x + (k : ℝ) * (Real.pi / 2))) x :=
      (((hasDerivAt_id x).add_const _).cos).congr_deriv (by simp)
    rw [hd.deriv, Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi_div_two]

private lemma log_iteratedDeriv_two_and_four {h : ℝ → ℝ} (h_cd : ContDiff ℝ (⊤ : ℕ∞) h)
    (h_pos : ∀ c, 0 < h c) (hh1 : iteratedDeriv 1 h 0 = 0) (hh3 : iteratedDeriv 3 h 0 = 0) :
    iteratedDeriv 2 (fun c ↦ Real.log (h c)) 0 = iteratedDeriv 2 h 0 / h 0 ∧
    (h 0) ^ 2 * iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 =
      h 0 * iteratedDeriv 4 h 0 - 3 * (iteratedDeriv 2 h 0) ^ 2 := by
  have h_log_cd : ContDiff ℝ (⊤ : ℕ∞) (fun c ↦ Real.log (h c)) := h_cd.log fun c ↦ (h_pos c).ne'
  let u : ℝ → ℝ := deriv (fun c ↦ Real.log (h c))
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := h_log_cd.iterate_deriv 1
  have hmul_eq : deriv h = h * u := by
    ext c
    have hd_log : HasDerivAt (fun x ↦ Real.log (h x)) (deriv h c / h c) c :=
      ((h_cd.differentiable (by simp)).differentiableAt.hasDerivAt).log (h_pos c).ne'
    change deriv h c = h c * deriv (fun x ↦ Real.log (h x)) c
    rw [hd_log.deriv, mul_div_cancel₀ _ (h_pos c).ne']
  have hu0 : u 0 = 0 := by
    have h0 := congrFun hmul_eq 0
    rw [Pi.mul_apply, ← iteratedDeriv_one, hh1] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (h_pos 0).ne'
  have h_cd_at (n : ℕ) : ContDiffAt ℝ n h 0 :=
    (h_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hu_cd_at (n : ℕ) : ContDiffAt ℝ n u 0 :=
    (hu_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hu1 : iteratedDeriv 1 u 0 = iteratedDeriv 2 h 0 / h 0 := by
    have h1 := congrFun (congrArg (iteratedDeriv 1) hmul_eq) 0
    rw [← iteratedDeriv_succ', iteratedDeriv_mul (h_cd_at 1) (hu_cd_at 1),
      Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, one_mul, Nat.choose_self,
      tsub_self, iteratedDeriv_zero, hh1, zero_mul, add_zero] at h1
    exact eq_div_of_mul_eq (h_pos 0).ne' (by linarith)
  have hlog2 : iteratedDeriv 2 (fun c ↦ Real.log (h c)) 0 = iteratedDeriv 2 h 0 / h 0 := by
    rw [← hu1]
    exact congrFun (iteratedDeriv_succ' (n := 1) (f := fun c ↦ Real.log (h c))) 0
  have h3 := congrFun (congrArg (iteratedDeriv 3) hmul_eq) 0
  rw [← iteratedDeriv_succ', iteratedDeriv_mul (h_cd_at 3) (hu_cd_at 3),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h3
  have hc31 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
  have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
  simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, one_mul, hc31, hc32,
    Nat.choose_self, tsub_self, show (3 - 1 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl,
    iteratedDeriv_zero, hh1, hh3, hu0, zero_mul, mul_zero, add_zero] at h3
  have hu3 : iteratedDeriv 3 u 0 = iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 :=
    congrFun (iteratedDeriv_succ' (n := 3) (f := fun c ↦ Real.log (h c))).symm 0
  rw [hu1, hu3] at h3
  have hmul := congrArg (fun t ↦ h 0 * t) h3
  field_simp [(h_pos 0).ne'] at hmul
  exact ⟨hlog2, by linarith⟩

private lemma cumulantRatio_four_eq_poisson {s : ℝ} (hs : 0 < s) :
    let q : ℝ := Real.exp (-2 * Real.pi ^ 2 * s ^ 2)
    let S : ℕ → ℝ := fun p ↦ ∑' n : ℕ, ((n : ℝ) + 1) ^ p * q ^ ((n + 1) ^ 2)
    cumulantRatio 4 s =
      32 * Real.pi ^ 4 * (s ^ 2) ^ 2 * ((1 + 2 * S 0) * S 4 - 6 * S 2 ^ 2) /
        ((1 + 2 * S 0) - 8 * Real.pi ^ 2 * s ^ 2 * S 2) ^ 2 := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hs
  let q : ℝ := Real.exp (-2 * Real.pi ^ 2 * s ^ 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt_one : q < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_mul, neg_mul, neg_lt_zero]; positivity)
  let hterm : ℕ → ℝ → ℝ := fun n c ↦
    q ^ ((n + 1) ^ 2) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * c)
  let h : ℝ → ℝ := fun c ↦ 1 + 2 * ∑' n : ℕ, hterm n c
  let S : ℕ → ℝ := fun p ↦ ∑' n : ℕ, ((n : ℝ) + 1) ^ p * q ^ ((n + 1) ^ 2)
  have hterm_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (hterm n) := fun n ↦ by dsimp [hterm]; fun_prop
  let v : ℕ → ℕ → ℝ := fun k n ↦ (2 * Real.pi) ^ k * (((n : ℝ) + 1) ^ k * q ^ ((n + 1) ^ 2))
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → Summable (v k) := fun k _ ↦
    (summable_theta_series_local hq_pos.le hq_lt_one k).mul_left _
  have hterm_bound : ∀ (k n : ℕ) (x : ℝ), (k : ℕ∞) ≤ ⊤ →
      ‖iteratedDeriv k (hterm n) x‖ ≤ v k n := fun k n x _ ↦ by
    have hid : iteratedDeriv k (hterm n) x =
        q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ k *
          iteratedDeriv k Real.cos (2 * Real.pi * ((n : ℝ) + 1) * x) := by
      change iteratedDeriv k (fun y ↦ q ^ ((n + 1) ^ 2) *
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * y)) x = _
      rw [iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_comp_const_mul Real.contDiff_cos (2 * Real.pi * ((n : ℝ) + 1))) x]
      ring
    rw [hid, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), iteratedDeriv_cos_local]
    refine (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq ?_
    dsimp [v]; rw [mul_pow]; ring
  have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) fun c ↦ ∑' n : ℕ, hterm n c :=
    contDiff_tsum hterm_cd hv_sum fun k n x hk ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hterm_bound k n x hk
  have h_cd : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_const.add (contDiff_const.mul hsum_cd)
  have h_eq_lattice (c : ℝ) :
      Real.gaussianLatticeSum c s = (Real.sqrt (2 * Real.pi) * s) * h c := by
    rw [Real.gaussianLatticeSum_eq_poisson c hs.ne', abs_of_pos hs]; congr 1
    have hsum_z : Summable fun n : ℤ ↦
        Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * (n : ℝ) ^ 2) * Real.cos (2 * Real.pi * (n : ℝ) * c) :=
      (Real.summable_pow_mul_exp_neg_sub_sq 0 0
        (by positivity : 1 / (2 * Real.pi * s) ≠ 0)).of_norm_bounded fun n ↦ by
          have hexp : Real.exp (-((n : ℝ) - 0) ^ 2 / (2 * (1 / (2 * Real.pi * s)) ^ 2)) =
              Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by
            congr 1; field_simp; ring
          rw [pow_zero, one_mul, hexp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat
      (fun n : ℤ ↦ by simp [Real.cos_neg]) hsum_z
    have hpnat : (∑' n : ℕ+, Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * ((n : ℤ) : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * ((n : ℤ) : ℝ) * c)) = ∑' n : ℕ, hterm n c := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
        Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * ((n : ℤ) : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * ((n : ℤ) : ℝ) * c))]
      refine tsum_congr fun n ↦ ?_
      simp only [hterm, q, ← Real.exp_nat_mul]
      congr 2 <;> push_cast <;> ring
    rw [hsplit, hpnat]; simp [h]
  have h_pos (c : ℝ) : 0 < h c := by
    have h1 := Real.gaussianLatticeSum_pos c hs.ne'; rw [h_eq_lattice c] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have h_log_cd : ContDiff ℝ (⊤ : ℕ∞) (fun c ↦ Real.log (h c)) :=
    h_cd.log fun c ↦ (h_pos c).ne'
  have h_cgf_eq : cgf (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 s) =
      fun t : ℝ ↦ (s ^ 2 / 2 * t ^ 2 + (Real.log (Real.sqrt (2 * Real.pi) * s) -
        Real.log (Real.gaussianLatticeSum 0 s))) + Real.log (h (s ^ 2 * t)) := by
    ext t
    rw [cgf_intCast_discreteGaussianMeasure 0 hs t, zero_mul, zero_add, zero_add,
      h_eq_lattice (s ^ 2 * t), Real.log_mul (by positivity) (h_pos _).ne']; ring
  have h_quad_2 : iteratedDeriv 2 (fun t : ℝ ↦ s ^ 2 / 2 * t ^ 2 +
      (Real.log (Real.sqrt (2 * Real.pi) * s) - Real.log (Real.gaussianLatticeSum 0 s))) 0 =
      s ^ 2 := by
    rw [iteratedDeriv_fun_add (by fun_prop) contDiffAt_const, iteratedDeriv_const,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    simp
  have h_quad_4 : iteratedDeriv 4 (fun t : ℝ ↦ s ^ 2 / 2 * t ^ 2 +
      (Real.log (Real.sqrt (2 * Real.pi) * s) - Real.log (Real.gaussianLatticeSum 0 s))) 0 = 0 := by
    rw [iteratedDeriv_fun_add (by fun_prop) contDiffAt_const, iteratedDeriv_const,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    simp
  have h_log_4 : ContDiff ℝ 4 (fun c ↦ Real.log (h c)) :=
    h_log_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have h_log_2 : ContDiff ℝ 2 (fun c ↦ Real.log (h c)) :=
    h_log_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have h_cum2 : cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 s) =
      s ^ 2 + (s ^ 2) ^ 2 * iteratedDeriv 2 (fun c ↦ Real.log (h c)) 0 := by
    have h_sum_2 : iteratedDeriv 2 (fun t : ℝ ↦ (s ^ 2 / 2 * t ^ 2 +
          (Real.log (Real.sqrt (2 * Real.pi) * s) - Real.log (Real.gaussianLatticeSum 0 s))) +
          Real.log (h (s ^ 2 * t))) 0 =
        iteratedDeriv 2 (fun t : ℝ ↦ s ^ 2 / 2 * t ^ 2 +
          (Real.log (Real.sqrt (2 * Real.pi) * s) - Real.log (Real.gaussianLatticeSum 0 s))) 0 +
        iteratedDeriv 2 (fun t : ℝ ↦ Real.log (h (s ^ 2 * t))) 0 :=
      iteratedDeriv_fun_add (by fun_prop)
        ((h_log_2.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    have h_comp : iteratedDeriv 2 (fun t : ℝ ↦ Real.log (h (s ^ 2 * t))) 0 =
        (s ^ 2) ^ 2 * iteratedDeriv 2 (fun c ↦ Real.log (h c)) 0 := by
      simpa only [mul_zero] using congrFun (iteratedDeriv_comp_const_mul h_log_2 (s ^ 2)) 0
    rw [cumulant_def, h_cgf_eq, h_sum_2, h_quad_2, h_comp]
  have h_cum4 : cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianMeasure 0 s) =
      (s ^ 2) ^ 4 * iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 := by
    have h_sum_4 : iteratedDeriv 4 (fun t : ℝ ↦ (s ^ 2 / 2 * t ^ 2 +
          (Real.log (Real.sqrt (2 * Real.pi) * s) - Real.log (Real.gaussianLatticeSum 0 s))) +
          Real.log (h (s ^ 2 * t))) 0 =
        iteratedDeriv 4 (fun t : ℝ ↦ s ^ 2 / 2 * t ^ 2 +
          (Real.log (Real.sqrt (2 * Real.pi) * s) - Real.log (Real.gaussianLatticeSum 0 s))) 0 +
        iteratedDeriv 4 (fun t : ℝ ↦ Real.log (h (s ^ 2 * t))) 0 :=
      iteratedDeriv_fun_add (by fun_prop)
        ((h_log_4.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    have h_comp : iteratedDeriv 4 (fun t : ℝ ↦ Real.log (h (s ^ 2 * t))) 0 =
        (s ^ 2) ^ 4 * iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 := by
      simpa only [mul_zero] using congrFun (iteratedDeriv_comp_const_mul h_log_4 (s ^ 2)) 0
    rw [cumulant_def, h_cgf_eq, h_sum_4, h_quad_4, zero_add, h_comp]
  have h_deriv_k (k : ℕ) :
      iteratedDeriv k h 0 = (if k = 0 then 1 else 0) +
        2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ k *
          iteratedDeriv k Real.cos 0 := by
    have hts := iteratedDeriv_tsum_local hterm_cd hv_sum hterm_bound (le_top : (k : ℕ∞) ≤ ⊤) 0
    have hterm_val (n : ℕ) : iteratedDeriv k (hterm n) 0 =
        q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ k * iteratedDeriv k Real.cos 0 := by
      change iteratedDeriv k (fun y ↦ q ^ ((n + 1) ^ 2) *
        Real.cos (2 * Real.pi * ((n : ℝ) + 1) * y)) 0 = _
      rw [iteratedDeriv_const_mul_field,
        congrFun (iteratedDeriv_comp_const_mul Real.contDiff_cos (2 * Real.pi * ((n : ℝ) + 1))) 0,
        mul_zero]; ring
    have hcd_sum : ContDiffAt ℝ k (fun c ↦ 2 * ∑' n : ℕ, hterm n c) 0 :=
      (contDiff_const.mul (hsum_cd.of_le (WithTop.coe_le_coe.mpr le_top))).contDiffAt
    change iteratedDeriv k (fun c ↦ 1 + 2 * ∑' n : ℕ, hterm n c) 0 = _
    rw [iteratedDeriv_fun_add contDiffAt_const hcd_sum, iteratedDeriv_const_mul_field, hts]
    simp_rw [hterm_val]
    rcases eq_or_ne k 0 with rfl | hk <;> simp [iteratedDeriv_const, *]
  have hcos2 : iteratedDeriv 2 Real.cos 0 = -1 := by
    rw [iteratedDeriv_cos_local]; dsimp
    rw [zero_add, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have hcos4 : iteratedDeriv 4 Real.cos 0 = 1 := by
    rw [iteratedDeriv_cos_local]; dsimp
    rw [zero_add, show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi]
  have hh1 : iteratedDeriv 1 h 0 = 0 := by rw [h_deriv_k 1, iteratedDeriv_cos_local]; simp
  have hh2 : iteratedDeriv 2 h 0 = -8 * Real.pi ^ 2 * S 2 := by
    rw [h_deriv_k 2, hcos2]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]
    rw [show (∑' n : ℕ, q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ 2 * (-1)) =
      -4 * Real.pi ^ 2 * S 2 by rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring]; ring
  have hh3 : iteratedDeriv 3 h 0 = 0 := by
    rw [h_deriv_k 3, iteratedDeriv_cos_local]
    simp [show (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hh4 : iteratedDeriv 4 h 0 = 32 * Real.pi ^ 4 * S 4 := by
    rw [h_deriv_k 4, hcos4]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]
    rw [show (∑' n : ℕ, q ^ ((n + 1) ^ 2) * (2 * Real.pi * ((n : ℝ) + 1)) ^ 4 * 1) =
      16 * Real.pi ^ 4 * S 4 by rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring]; ring
  obtain ⟨hlog2, hlog4⟩ := log_iteratedDeriv_two_and_four h_cd h_pos hh1 hh3
  have hh0_eq : h 0 = 1 + 2 * S 0 := by simp [h, hterm, S]
  have hh0_pos : 0 < h 0 := h_pos 0
  have h12S0 : 1 + 2 * S 0 ≠ 0 := by linarith [hh0_eq, hh0_pos]
  have hκ2_pos := cumulant_two_discreteGaussian_pos hs
  have h_cum2_eq : cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 s) =
      s ^ 2 * (1 + 2 * S 0 - 8 * Real.pi ^ 2 * s ^ 2 * S 2) / (1 + 2 * S 0) := by
    rw [h_cum2, hlog2, hh2, ← hh0_eq]
    field_simp [hh0_pos.ne']
    ring
  have h_cum4_eq : cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianMeasure 0 s) =
      (s ^ 2) ^ 4 * (32 * Real.pi ^ 4 * ((1 + 2 * S 0) * S 4 - 6 * S 2 ^ 2)) /
        (1 + 2 * S 0) ^ 2 := by
    rw [hh4, hh2, hh0_eq] at hlog4
    have hlog4_div : iteratedDeriv 4 (fun c ↦ Real.log (h c)) 0 =
        32 * Real.pi ^ 4 * ((1 + 2 * S 0) * S 4 - 6 * S 2 ^ 2) / (1 + 2 * S 0) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 h12S0)]
      linarith
    rw [h_cum4, hlog4_div]; ring
  have hden_ne : 1 + 2 * S 0 - 8 * Real.pi ^ 2 * s ^ 2 * S 2 ≠ 0 := by
    intro heq
    rw [heq, mul_zero, zero_div] at h_cum2_eq
    exact hκ2_pos.ne' h_cum2_eq
  have hgoal : cumulantRatio 4 s =
      32 * Real.pi ^ 4 * (s ^ 2) ^ 2 * ((1 + 2 * S 0) * S 4 - 6 * S 2 ^ 2) /
        ((1 + 2 * S 0) - 8 * Real.pi ^ 2 * s ^ 2 * S 2) ^ 2 := by
    rw [cumulantRatio_apply, show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast,
      h_cum4_eq, h_cum2_eq]
    field_simp [hs.ne', h12S0, hden_ne]
  exact hgoal

private lemma two_add_pow_four_le (n : ℕ) : ((n : ℝ) + 2) ^ 4 ≤ 16 * (6 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 16 * (6 : ℝ) ^ (n + 1) = 6 * (16 * (6 : ℝ) ^ n) by ring, Nat.cast_succ]
    have hx2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : ((n : ℝ) + 1) + 2 ≤ (3 / 2 : ℝ) * ((n : ℝ) + 2) := by linarith
    have hpow := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow] at hpow
    have hstep : (((n : ℝ) + 1) + 2) ^ 4 ≤ 6 * ((n : ℝ) + 2) ^ 4 :=
      hpow.trans (mul_le_mul_of_nonneg_right (by norm_num : (3 / 2 : ℝ) ^ 4 ≤ 6) (by positivity))
    linarith

private lemma theta_series_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) {p : ℕ} (hp : p ≤ 4) :
    q ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ p * q ^ ((n + 1) ^ 2) ∧
    ∑' n : ℕ, ((n : ℝ) + 1) ^ p * q ^ ((n + 1) ^ 2) ≤ q + 32 * q ^ 4 := by
  have hq_lt : q < 1 := hq1.trans_lt (by norm_num)
  have hsumm := summable_theta_series_local hq0.le hq_lt p
  have hlo : q ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ p * q ^ ((n + 1) ^ 2) := by
    simpa using hsumm.le_tsum 0 fun _ _ ↦ by positivity
  have hsplit := hsumm.tsum_eq_zero_add
  have htail_le : ∑' n : ℕ, ((n : ℝ) + 1 + 1) ^ p * q ^ ((n + 1 + 1) ^ 2) ≤ 32 * q ^ 4 := by
    have hterm (n : ℕ) :
        ((n : ℝ) + 1 + 1) ^ p * q ^ ((n + 1 + 1) ^ 2) ≤ (16 * q ^ 4) * (1 / 2 : ℝ) ^ n := by
      have hr : ((n : ℝ) + 1 + 1) ^ p ≤ ((n : ℝ) + 2) ^ 4 := by
        rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
        exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hp
      have hqpow : q ^ ((n + 1 + 1) ^ 2) ≤ q ^ 4 * (q ^ 5) ^ n := by
        rw [← pow_mul, ← pow_add]
        exact pow_le_pow_of_le_one hq0.le hq_lt.le (by nlinarith [Nat.le_mul_self n])
      have hratio : 6 * q ^ 5 ≤ 1 / 2 := by
        have hq5 := pow_le_pow_left₀ hq0.le hq1 5
        linarith
      calc ((n : ℝ) + 1 + 1) ^ p * q ^ ((n + 1 + 1) ^ 2)
          ≤ (16 * (6 : ℝ) ^ n) * (q ^ 4 * (q ^ 5) ^ n) :=
            mul_le_mul (hr.trans (two_add_pow_four_le n)) hqpow (by positivity) (by positivity)
        _ = (16 * q ^ 4) * (6 * q ^ 5) ^ n := by rw [mul_pow]; ring
        _ ≤ (16 * q ^ 4) * (1 / 2 : ℝ) ^ n := by gcongr
    have hgeom : Summable fun n : ℕ ↦ (16 * q ^ 4) * (1 / 2 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs_tail : Summable fun n : ℕ ↦ ((n : ℝ) + 1 + 1) ^ p * q ^ ((n + 1 + 1) ^ 2) :=
      (hsumm.comp_injective (add_left_injective 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    exact (hs_tail.tsum_le_tsum hterm hgeom).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring)
  simp only [Nat.cast_zero, zero_add, one_pow, zero_add, pow_one, Nat.cast_add, Nat.cast_one,
    one_mul] at hsplit
  exact ⟨hlo, by linarith⟩

private lemma exp_neg_two_pi_sq_bounds :
    (267527e-14 : ℝ) < Real.exp (-2 * Real.pi ^ 2) ∧
      Real.exp (-2 * Real.pi ^ 2) < 267532e-14 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  let r : ℝ := 20 - 2 * Real.pi ^ 2
  have hr_lo : 0.260786 < r := by dsimp [r]; nlinarith
  have hr_hi : r < 0.260800 := by dsimp [r]; nlinarith
  have hexp_r_lo : 1.297949 < Real.exp r := by
    have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ r) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hs
    have hfac : ∀ k : ℕ, k ≤ 5 → (0.260786 : ℝ) ^ k ≤ r ^ k := fun k _ ↦
      pow_le_pow_left₀ (by norm_num) hr_lo.le k
    have hr2 := hfac 2 (by decide)
    have hr3 := hfac 3 (by decide)
    have hr4 := hfac 4 (by decide)
    have hr5 := hfac 5 (by decide)
    norm_num at hs hr2 hr3 hr4 hr5 ⊢
    linarith
  have hexp_r_hi : Real.exp r < 1.297970 := by
    have hb := Real.exp_bound' (by linarith : 0 ≤ r) (by linarith : r ≤ 1) (n := 6) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    have hfac : ∀ k : ℕ, r ^ k ≤ (0.260800 : ℝ) ^ k := fun k ↦
      pow_le_pow_left₀ (by linarith) hr_hi.le k
    have hr2 := hfac 2
    have hr3 := hfac 3
    have hr4 := hfac 4
    have hr5 := hfac 5
    have hr6 := hfac 6
    norm_num at hb hr2 hr3 hr4 hr5 hr6 ⊢
    linarith
  have he2_lo : (0.13533528 : ℝ) < Real.exp (-1) ^ 2 := by
    have := pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) (n := 2) (by decide)
    exact (by norm_num : (0.13533528 : ℝ) < 0.36787944116 ^ 2).trans this
  have he2_hi : Real.exp (-1) ^ 2 < 0.13533529 := by
    have := pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos _).le (n := 2) (by decide)
    exact this.trans (by norm_num)
  have he4_lo : (0.018315638 : ℝ) < Real.exp (-1) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact (by norm_num : (0.018315638 : ℝ) < 0.13533528 ^ 2).trans
      (pow_lt_pow_left₀ he2_lo (by norm_num) (n := 2) (by decide))
  have he4_hi : Real.exp (-1) ^ 4 < 0.018315642 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact (pow_lt_pow_left₀ he2_hi (by positivity) (n := 2) (by decide)).trans (by norm_num)
  have he20_lo : (0.018315638 : ℝ) ^ 5 < Real.exp (-20) := by
    rw [show (-20 : ℝ) = ((20 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul,
      show (20 : ℕ) = 4 * 5 from rfl, pow_mul]
    exact pow_lt_pow_left₀ he4_lo (by norm_num) (n := 5) (by decide)
  have he20_hi : Real.exp (-20) < (0.018315642 : ℝ) ^ 5 := by
    rw [show (-20 : ℝ) = ((20 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul,
      show (20 : ℕ) = 4 * 5 from rfl, pow_mul]
    exact pow_lt_pow_left₀ he4_hi (by positivity) (n := 5) (by decide)
  have hsplit : Real.exp (-2 * Real.pi ^ 2) = Real.exp (-20) * Real.exp r := by
    rw [← Real.exp_add]; congr 1; dsimp [r]; ring
  rw [hsplit]
  have hlo : (267527e-14 : ℝ) < Real.exp (-20) * Real.exp r :=
    (by norm_num : (267527e-14 : ℝ) ≤ (0.018315638 : ℝ) ^ 5 * 1.297949).trans_lt
      (mul_lt_mul' he20_lo.le hexp_r_lo (by norm_num) (Real.exp_pos _))
  have hhi : Real.exp (-20) * Real.exp r < 267532e-14 :=
    (mul_lt_mul' he20_hi.le hexp_r_hi (Real.exp_pos _).le (by positivity)).trans_le (by norm_num)
  exact ⟨hlo, hhi⟩

private lemma fact_lambda4_large_enclosure {s s2 : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = s2)
    {ql qh lo hi : ℝ} (hql_pos : 0 < ql) (hqh_small : qh ≤ 1 / 1000) (hlo_nn : 0 ≤ lo)
    (hq : ql ≤ Real.exp (-2 * Real.pi ^ 2 * s ^ 2) ∧ Real.exp (-2 * Real.pi ^ 2 * s ^ 2) ≤ qh)
    (hlo : lo < 32 * 3.141592 ^ 4 * s2 ^ 2 * ((1 + 2 * ql) * ql - 6 * (qh + 32 * qh ^ 4) ^ 2) /
      (1 + 2 * (qh + 32 * qh ^ 4) - 8 * 3.141592 ^ 2 * s2 * ql) ^ 2)
    (hhi : 32 * 3.141593 ^ 4 * s2 ^ 2 * ((1 + 2 * (qh + 32 * qh ^ 4)) * (qh + 32 * qh ^ 4) -
      6 * ql ^ 2) / (1 + 2 * ql - 8 * 3.141593 ^ 2 * s2 * (qh + 32 * qh ^ 4)) ^ 2 < hi)
    (hden_lo_pos : 0 < 1 + 2 * ql - 8 * 3.141593 ^ 2 * s2 * (qh + 32 * qh ^ 4)) :
    lo < cumulantRatio 4 s ∧ cumulantRatio 4 s < hi := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi2_lo : (3.141592 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 ≤ 3.141593 ^ 2 := by nlinarith
  have hpi4_lo : (3.141592 : ℝ) ^ 4 ≤ Real.pi ^ 4 := by nlinarith
  have hpi4_hi : Real.pi ^ 4 ≤ 3.141593 ^ 4 := by nlinarith
  set q : ℝ := Real.exp (-2 * Real.pi ^ 2 * s ^ 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_small : q ≤ 1 / 1000 := hq.2.trans hqh_small
  obtain ⟨hS0l, hS0h⟩ := theta_series_bounds hq_pos hq_small (p := 0) (by decide)
  obtain ⟨hS2l, hS2h⟩ := theta_series_bounds hq_pos hq_small (p := 2) (by decide)
  obtain ⟨hS4l, hS4h⟩ := theta_series_bounds hq_pos hq_small (p := 4) (by decide)
  have hT_mono : q + 32 * q ^ 4 ≤ qh + 32 * qh ^ 4 := by
    have := pow_le_pow_left₀ hq_pos.le hq.2 4
    linarith [hq.2]
  set Sh := qh + 32 * qh ^ 4
  set S0 := ∑' n : ℕ, ((n : ℝ) + 1) ^ 0 * q ^ ((n + 1) ^ 2)
  set S2 := ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ ((n + 1) ^ 2)
  set S4 := ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * q ^ ((n + 1) ^ 2)
  have hS0_b : ql ≤ S0 ∧ S0 ≤ Sh := ⟨hq.1.trans hS0l, hS0h.trans hT_mono⟩
  have hS2_b : ql ≤ S2 ∧ S2 ≤ Sh := ⟨hq.1.trans hS2l, hS2h.trans hT_mono⟩
  have hS4_b : ql ≤ S4 ∧ S4 ≤ Sh := ⟨hq.1.trans hS4l, hS4h.trans hT_mono⟩
  have hs2_pos : 0 < s2 := by rw [← hs2]; exact sq_pos_of_ne_zero hs.ne'
  have hnum_diff_lo : (1 + 2 * ql) * ql - 6 * Sh ^ 2 ≤ (1 + 2 * S0) * S4 - 6 * S2 ^ 2 := by
    have hm1 : (1 + 2 * ql) * ql ≤ (1 + 2 * S0) * S4 :=
      mul_le_mul (by linarith [hS0_b.1]) hS4_b.1 hql_pos.le (by linarith)
    have hm2 : S2 ^ 2 ≤ Sh ^ 2 := pow_le_pow_left₀ (hql_pos.le.trans hS2_b.1) hS2_b.2 2
    linarith
  have hnum_diff_hi : (1 + 2 * S0) * S4 - 6 * S2 ^ 2 ≤ (1 + 2 * Sh) * Sh - 6 * ql ^ 2 := by
    have hm1 : (1 + 2 * S0) * S4 ≤ (1 + 2 * Sh) * Sh :=
      mul_le_mul (by linarith [hS0_b.2]) hS4_b.2 (hql_pos.le.trans hS4_b.1)
        (by linarith [hql_pos.le.trans hS0_b.1])
    have hm2 : ql ^ 2 ≤ S2 ^ 2 := pow_le_pow_left₀ hql_pos.le hS2_b.1 2
    linarith
  have hden_lo : 1 + 2 * ql - 8 * 3.141593 ^ 2 * s2 * Sh ≤
      1 + 2 * S0 - 8 * Real.pi ^ 2 * s ^ 2 * S2 := by
    rw [hs2]
    have hmul : Real.pi ^ 2 * s2 * S2 ≤ 3.141593 ^ 2 * s2 * Sh :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpi2_hi hs2_pos.le) hS2_b.2
        (hql_pos.le.trans hS2_b.1) (by positivity)
    linarith [hS0_b.1]
  have hden_hi : 1 + 2 * S0 - 8 * Real.pi ^ 2 * s ^ 2 * S2 ≤
      1 + 2 * Sh - 8 * 3.141592 ^ 2 * s2 * ql := by
    rw [hs2]
    have hmul : 3.141592 ^ 2 * s2 * ql ≤ Real.pi ^ 2 * s2 * S2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpi2_lo hs2_pos.le) hS2_b.1 hql_pos.le (by positivity)
    linarith [hS0_b.2]
  have hden_pos : 0 < 1 + 2 * S0 - 8 * Real.pi ^ 2 * s ^ 2 * S2 := hden_lo_pos.trans_le hden_lo
  have hden_hi_pos : 0 < 1 + 2 * Sh - 8 * 3.141592 ^ 2 * s2 * ql := hden_pos.trans_le hden_hi
  have hnum_diff_lo_nn : 0 ≤ (1 + 2 * ql) * ql - 6 * Sh ^ 2 := by
    have hdiv_pos : 0 < 32 * 3.141592 ^ 4 * s2 ^ 2 * ((1 + 2 * ql) * ql - 6 * Sh ^ 2) /
        (1 + 2 * Sh - 8 * 3.141592 ^ 2 * s2 * ql) ^ 2 := hlo_nn.trans_lt hlo
    have hmul_pos := (div_pos_iff_of_pos_right (sq_pos_of_pos hden_hi_pos)).mp hdiv_pos
    exact (pos_of_mul_pos_right hmul_pos (by positivity)).le
  have hnum_diff_nn : 0 ≤ (1 + 2 * S0) * S4 - 6 * S2 ^ 2 :=
    hnum_diff_lo_nn.trans hnum_diff_lo
  have hnum_lo : 32 * 3.141592 ^ 4 * s2 ^ 2 * ((1 + 2 * ql) * ql - 6 * Sh ^ 2) ≤
      32 * Real.pi ^ 4 * (s ^ 2) ^ 2 * ((1 + 2 * S0) * S4 - 6 * S2 ^ 2) := by
    rw [hs2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi4_lo (by norm_num))
      (sq_nonneg s2)) hnum_diff_lo hnum_diff_lo_nn (by positivity)
  have hnum_hi : 32 * Real.pi ^ 4 * (s ^ 2) ^ 2 * ((1 + 2 * S0) * S4 - 6 * S2 ^ 2) ≤
      32 * 3.141593 ^ 4 * s2 ^ 2 * ((1 + 2 * Sh) * Sh - 6 * ql ^ 2) := by
    rw [hs2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi4_hi (by norm_num))
      (sq_nonneg s2)) hnum_diff_hi hnum_diff_nn (by positivity)
  have hlam := cumulantRatio_four_eq_poisson hs
  have hS0_eq : (∑' n : ℕ, ((n : ℝ) + 1) ^ 0 * Real.exp (-2 * Real.pi ^ 2 * s ^ 2) ^
      ((n + 1) ^ 2)) = S0 := rfl
  have hS2_eq : (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * Real.pi ^ 2 * s ^ 2) ^
      ((n + 1) ^ 2)) = S2 := rfl
  have hS4_eq : (∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-2 * Real.pi ^ 2 * s ^ 2) ^
      ((n + 1) ^ 2)) = S4 := rfl
  dsimp only at hlam
  rw [hS0_eq, hS2_eq, hS4_eq] at hlam
  rw [hlam]
  refine ⟨hlo.trans_le ?_, ?_⟩
  · exact div_le_div₀ (by positivity) hnum_lo (sq_pos_of_pos hden_pos)
      (pow_le_pow_left₀ hden_pos.le hden_hi 2)
  · refine (div_le_div₀ (mul_nonneg (by positivity) (hnum_diff_nn.trans hnum_diff_hi))
      hnum_hi (sq_pos_of_pos hden_lo_pos)
      (pow_le_pow_left₀ hden_lo_pos.le hden_lo 2)).trans_lt hhi

private lemma fact_lambda4_large_upper {s s2 : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = s2)
    {qh hi : ℝ} (hqh_small : qh ≤ 1 / 1000)
    (hq : Real.exp (-2 * Real.pi ^ 2 * s ^ 2) ≤ qh)
    (hden_lo_pos : 0 < 1 - 8 * 3.141593 ^ 2 * s2 * (2 * qh))
    (hhi : 32 * 3.141593 ^ 4 * s2 ^ 2 * ((1 + 4 * qh) * (2 * qh)) /
      (1 - 8 * 3.141593 ^ 2 * s2 * (2 * qh)) ^ 2 < hi) :
    cumulantRatio 4 s < hi := by
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi2_hi : Real.pi ^ 2 ≤ 3.141593 ^ 2 := by nlinarith [Real.pi_pos]
  have hpi4_hi : Real.pi ^ 4 ≤ 3.141593 ^ 4 := by nlinarith [Real.pi_pos]
  set q : ℝ := Real.exp (-2 * Real.pi ^ 2 * s ^ 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hqh_nn : 0 ≤ qh := hq_pos.le.trans hq
  have hq_small : q ≤ 1 / 1000 := hq.trans hqh_small
  obtain ⟨hS0l, hS0h⟩ := theta_series_bounds hq_pos hq_small (p := 0) (by decide)
  obtain ⟨hS2l, hS2h⟩ := theta_series_bounds hq_pos hq_small (p := 2) (by decide)
  obtain ⟨hS4l, hS4h⟩ := theta_series_bounds hq_pos hq_small (p := 4) (by decide)
  have hq4_le : 32 * q ^ 4 ≤ q := by
    have hq3 : 32 * q ^ 3 ≤ 1 := by
      have : q ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hq_pos.le hq_small 3
      linarith
    nlinarith [hq_pos]
  have hq_le_2qh : q + 32 * q ^ 4 ≤ 2 * qh := by linarith
  set S0 := ∑' n : ℕ, ((n : ℝ) + 1) ^ 0 * q ^ ((n + 1) ^ 2)
  set S2 := ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * q ^ ((n + 1) ^ 2)
  set S4 := ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * q ^ ((n + 1) ^ 2)
  have hS0_b : 0 ≤ S0 ∧ S0 ≤ 2 * qh := ⟨(hq_pos.le).trans hS0l, hS0h.trans hq_le_2qh⟩
  have hS2_b : 0 ≤ S2 ∧ S2 ≤ 2 * qh := ⟨(hq_pos.le).trans hS2l, hS2h.trans hq_le_2qh⟩
  have hS4_b : 0 ≤ S4 ∧ S4 ≤ 2 * qh := ⟨(hq_pos.le).trans hS4l, hS4h.trans hq_le_2qh⟩
  have hs2_pos : 0 < s2 := by rw [← hs2]; exact sq_pos_of_ne_zero hs.ne'
  have hden_lo : 1 - 8 * 3.141593 ^ 2 * s2 * (2 * qh) ≤
      1 + 2 * S0 - 8 * Real.pi ^ 2 * s ^ 2 * S2 := by
    rw [hs2]
    have hmul : Real.pi ^ 2 * s2 * S2 ≤ 3.141593 ^ 2 * s2 * (2 * qh) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpi2_hi hs2_pos.le) hS2_b.2 hS2_b.1 (by positivity)
    linarith [hS0_b.1]
  have hden_pos : 0 < 1 + 2 * S0 - 8 * Real.pi ^ 2 * s ^ 2 * S2 := hden_lo_pos.trans_le hden_lo
  have hlam := cumulantRatio_four_eq_poisson hs
  have hS0_eq : (∑' n : ℕ, ((n : ℝ) + 1) ^ 0 * Real.exp (-2 * Real.pi ^ 2 * s ^ 2) ^
      ((n + 1) ^ 2)) = S0 := rfl
  have hS2_eq : (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * Real.pi ^ 2 * s ^ 2) ^
      ((n + 1) ^ 2)) = S2 := rfl
  have hS4_eq : (∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-2 * Real.pi ^ 2 * s ^ 2) ^
      ((n + 1) ^ 2)) = S4 := rfl
  dsimp only at hlam
  rw [hS0_eq, hS2_eq, hS4_eq] at hlam
  have hlam_pos := cumulantRatio_four_pos hs
  rw [hlam] at hlam_pos
  have hnum_diff_nn : 0 ≤ (1 + 2 * S0) * S4 - 6 * S2 ^ 2 := by
    have hm := (div_pos_iff_of_pos_right (sq_pos_of_pos hden_pos)).mp hlam_pos
    exact (pos_of_mul_pos_right hm (by positivity)).le
  have hnum_diff_hi : (1 + 2 * S0) * S4 - 6 * S2 ^ 2 ≤ (1 + 4 * qh) * (2 * qh) := by
    have hm1 : (1 + 2 * S0) * S4 ≤ (1 + 2 * (2 * qh)) * (2 * qh) :=
      mul_le_mul (by linarith [hS0_b.2]) hS4_b.2 hS4_b.1 (by linarith [hS0_b.1])
    linarith [sq_nonneg S2]
  have hnum_hi : 32 * Real.pi ^ 4 * (s ^ 2) ^ 2 * ((1 + 2 * S0) * S4 - 6 * S2 ^ 2) ≤
      32 * 3.141593 ^ 4 * s2 ^ 2 * ((1 + 4 * qh) * (2 * qh)) := by
    rw [hs2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi4_hi (by norm_num))
      (sq_nonneg s2)) hnum_diff_hi hnum_diff_nn (by positivity)
  rw [hlam]
  exact (div_le_div₀ (by positivity) hnum_hi (sq_pos_of_pos hden_lo_pos)
    (pow_le_pow_left₀ hden_lo_pos.le hden_lo 2)).trans_lt hhi

/-- **Benchmark fourth cumulant ratios (`fact:lambda_4`)**: rigorous rational enclosures for
$\lambda_4(\sigma)$ across all seven benchmark parameters
$\sigma^2 \in \{0.1, 0.2, 0.4, 1.0, 2.0, 4.0, 10.0\}$. -/
theorem fact_lambda_4 :
    |cumulantRatio 4 (Real.sqrt (1 / 10)) - 72.21| < 1 / 200 ∧
    |cumulantRatio 4 (Real.sqrt (1 / 5)) - 4.12| < 1 / 200 ∧
    |cumulantRatio 4 (Real.sqrt (2 / 5)) - 0.19| < 1 / 200 ∧
    |cumulantRatio 4 1 - 8.34e-6| < 1e-8 ∧
    |cumulantRatio 4 (Real.sqrt 2) - 8.92e-14| < 1e-16 ∧
    |cumulantRatio 4 2 - 2.55e-30| < 1e-32 ∧
    (0 < cumulantRatio 4 (Real.sqrt 10) ∧
      cumulantRatio 4 (Real.sqrt 10) < (10 : ℝ) ^ (-50 : ℤ)) := by
  obtain ⟨hq1l, hq1h⟩ := exp_neg_two_pi_sq_bounds
  have h1 : |cumulantRatio 4 1 - 8.34e-6| < 1e-8 := by
    have hq_eq : -2 * Real.pi ^ 2 * (1 : ℝ) ^ 2 = -2 * Real.pi ^ 2 := by ring
    have hq : (267527e-14 : ℝ) ≤ Real.exp (-2 * Real.pi ^ 2 * (1 : ℝ) ^ 2) ∧
        Real.exp (-2 * Real.pi ^ 2 * (1 : ℝ) ^ 2) ≤ 267532e-14 := by
      rw [hq_eq]; exact ⟨hq1l.le, hq1h.le⟩
    have henc := fact_lambda4_large_enclosure (s := 1) (s2 := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hq (lo := 8.34e-6 - 1e-8) (hi := 8.34e-6 + 1e-8)
      (by norm_num) (by norm_num) (by norm_num)
    exact abs_lt.mpr ⟨by linarith [henc.1], by linarith [henc.2]⟩
  have hq2l : (715706e-23 : ℝ) ≤ Real.exp (-2 * Real.pi ^ 2 * Real.sqrt 2 ^ 2) := by
    rw [Real.sq_sqrt (by norm_num),
      show -2 * Real.pi ^ 2 * 2 = ((2 : ℕ) : ℝ) * (-2 * Real.pi ^ 2) by ring, Real.exp_nat_mul]
    exact (by norm_num : (715706e-23 : ℝ) ≤ (267527e-14 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hq1l.le 2)
  have hq2h : Real.exp (-2 * Real.pi ^ 2 * Real.sqrt 2 ^ 2) ≤ 715734e-23 := by
    rw [Real.sq_sqrt (by norm_num),
      show -2 * Real.pi ^ 2 * 2 = ((2 : ℕ) : ℝ) * (-2 * Real.pi ^ 2) by ring, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hq1h.le 2).trans (by norm_num)
  have h2 : |cumulantRatio 4 (Real.sqrt 2) - 8.92e-14| < 1e-16 := by
    have henc := fact_lambda4_large_enclosure (s := Real.sqrt 2) (s2 := 2)
      (Real.sqrt_pos.mpr (by norm_num)) (Real.sq_sqrt (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num) ⟨hq2l, hq2h⟩ (lo := 8.92e-14 - 1e-16) (hi := 8.92e-14 + 1e-16)
      (by norm_num) (by norm_num) (by norm_num)
    exact abs_lt.mpr ⟨by linarith [henc.1], by linarith [henc.2]⟩
  have hq4l : (512235e-40 : ℝ) ≤ Real.exp (-2 * Real.pi ^ 2 * (2 : ℝ) ^ 2) := by
    rw [show -2 * Real.pi ^ 2 * (2 : ℝ) ^ 2 = ((2 : ℕ) : ℝ) * (-2 * Real.pi ^ 2 * Real.sqrt 2 ^ 2)
      by rw [Real.sq_sqrt (by norm_num)]; ring, Real.exp_nat_mul]
    exact (by norm_num : (512235e-40 : ℝ) ≤ (715706e-23 : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) hq2l 2)
  have hq4h : Real.exp (-2 * Real.pi ^ 2 * (2 : ℝ) ^ 2) ≤ 512276e-40 := by
    rw [show -2 * Real.pi ^ 2 * (2 : ℝ) ^ 2 = ((2 : ℕ) : ℝ) * (-2 * Real.pi ^ 2 * Real.sqrt 2 ^ 2)
      by rw [Real.sq_sqrt (by norm_num)]; ring, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hq2h 2).trans (by norm_num)
  have h4 : |cumulantRatio 4 2 - 2.55e-30| < 1e-32 := by
    have henc := fact_lambda4_large_enclosure (s := 2) (s2 := 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ⟨hq4l, hq4h⟩
      (lo := 2.55e-30 - 1e-32) (hi := 2.55e-30 + 1e-32) (by norm_num) (by norm_num) (by norm_num)
    exact abs_lt.mpr ⟨by linarith [henc.1], by linarith [henc.2]⟩
  have h10_pos : 0 < cumulantRatio 4 (Real.sqrt 10) :=
    cumulantRatio_four_pos (Real.sqrt_pos.mpr (by norm_num))
  have hq10h : Real.exp (-2 * Real.pi ^ 2 * Real.sqrt 10 ^ 2) ≤ 1e-58 := by
    rw [Real.sq_sqrt (by norm_num),
      show -2 * Real.pi ^ 2 * 10 = ((10 : ℕ) : ℝ) * (-2 * Real.pi ^ 2) by ring, Real.exp_nat_mul,
      show (10 : ℕ) = 2 * 5 from rfl, pow_mul]
    have hq1_3e9 : Real.exp (-2 * Real.pi ^ 2) ≤ 3e-9 := hq1h.le.trans (by norm_num)
    have hq2_17 : Real.exp (-2 * Real.pi ^ 2) ^ 2 ≤ 1e-17 :=
      (pow_le_pow_left₀ (Real.exp_pos _).le hq1_3e9 2).trans (by norm_num)
    exact (pow_le_pow_left₀ (by positivity) hq2_17 5).trans (by norm_num)
  have h10_hi : cumulantRatio 4 (Real.sqrt 10) < (10 : ℝ) ^ (-50 : ℤ) :=
    fact_lambda4_large_upper (s := Real.sqrt 10) (s2 := 10) (Real.sqrt_pos.mpr (by norm_num))
      (Real.sq_sqrt (by norm_num)) (by norm_num) hq10h (by norm_num) (by norm_num)
  exact ⟨fact_lambda4_01, fact_lambda4_02, fact_lambda4_04, h1, h2, h4, h10_pos, h10_hi⟩

end FactLambda4

end Papers.arxiv_2606_29835
end
