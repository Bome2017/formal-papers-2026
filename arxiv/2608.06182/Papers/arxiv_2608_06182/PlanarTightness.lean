module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "On Same-Sample and Independent-Sample Stochastic Extragradient
for Monotone Variational Inequalities", arXiv:2608.06182 (v1),
https://arxiv.org/abs/2608.06182v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_06182.PlanarCounterexample
public import Papers.arxiv_2608_06182.Setup

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Unbounded-Domain High-Probability Tightness Counterexample on the Plane

This module formalizes `\label{theorem:unbounded-gap-high-probability-tightness}` from Yoon and
Loizou (`arXiv:2608.06182v1`), showing that even with square-summable step sizes
`∑ γ_k^2 < ∞`, no uniform bounded-probability gap guarantee holds for either `S-SEG` or `I-SEG` on
the unbounded two-dimensional monotone VIP counterexample (`X = Set.univ`, `F = rotJ`,
`planarSampleOp 2 0`, `x0 ≠ 0`):

1. **Modulus convergence for square-summable step sizes**:
   - `sseg_unbounded_tightness_norm_converges` and `iseg_unbounded_tightness_norm_converges`: if
     `0 < γ k ≤ 1 / 16` and `Summable (fun k ↦ (γ k) ^ 2)`, then almost surely
     `‖x k ω‖ → R_inf` for some `R_inf > 0`.
2. **Harmonic step sizes `γ k = η / (k + 1)` (`0 < η ≤ 1 / 16`)**:
   - `sseg_unbounded_tightness_harmonic_cesaro` and `iseg_unbounded_tightness_harmonic_cesaro`:
     almost surely `‖x k ω‖ → R_inf > 0` and both ergodic averages `ergodicAvg x k ω` and
     `ergodicAvg xHat k ω` satisfy `‖·‖ → R_inf / Real.sqrt (1 + η ^ 2)`.
   - `sseg_unbounded_tightness_law_and_gap_tail`, `iseg_unbounded_tightness_law_and_gap_tail`, and
     `unbounded_gap_high_probability_tightness`: the law of `R_inf` is unbounded and for every
     `D > 0` and `M : ℝ`, both `ballGap Set.univ rotJ 0 D (ergodicAvg x k ω)` and
     `ballGap Set.univ rotJ 0 D (ergodicAvg xHat k ω)` converge to a limit exceeding `M` with
     strictly positive probability, proved entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_06182.sseg_unbounded_tightness_norm_converges`
- `Papers.arxiv_2608_06182.iseg_unbounded_tightness_norm_converges`
- `Papers.arxiv_2608_06182.sseg_unbounded_tightness_harmonic_cesaro`
- `Papers.arxiv_2608_06182.iseg_unbounded_tightness_harmonic_cesaro`
- `Papers.arxiv_2608_06182.sseg_unbounded_tightness_law_and_gap_tail`
- `Papers.arxiv_2608_06182.iseg_unbounded_tightness_law_and_gap_tail`
- `Papers.arxiv_2608_06182.unbounded_gap_high_probability_tightness`

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2608.06182v1`):
`\label{theorem:unbounded-gap-high-probability-tightness}` (lines 1797–1953).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_06182

section ComplexFactorBounds

private lemma norm_ssegFactor_two_zero_sub_one_le {s γ : ℝ} (hs : s ^ 2 = 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 16) : ‖ssegFactor 2 0 s γ γ - 1‖ ≤ 4 * γ := by
  have hs_abs : |s| = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  have hγ₂ : γ ^ 2 ≤ γ / 16 := by nlinarith
  have hre : |(ssegFactor 2 0 s γ γ - 1).re| ≤ (35 / 16 : ℝ) * γ := by
    simp only [Complex.sub_re, ssegFactor_re, Complex.one_re, mul_zero, add_zero, one_pow,
      add_sub_cancel_left]
    rw [show γ * ((2 ^ 2 - 1) * γ - s * 2) = 3 * γ ^ 2 - 2 * s * γ by ring]
    have htri := abs_sub_le (3 * γ ^ 2) 0 (2 * s * γ)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (sq_nonneg γ), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      hs_abs, mul_one, abs_of_nonneg hγ₀] at htri
    linarith
  have him : |(ssegFactor 2 0 s γ γ - 1).im| ≤ (5 / 4 : ℝ) * γ := by
    simp only [Complex.sub_im, ssegFactor_im, Complex.one_im, mul_zero, add_zero, one_mul,
      sub_zero]
    rw [show γ * (2 * s * 2 * γ - 1) = 4 * s * γ ^ 2 - γ by ring]
    have htri := abs_sub_le (4 * s * γ ^ 2) 0 γ
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      hs_abs, mul_one, abs_of_nonneg (sq_nonneg γ), abs_of_nonneg hγ₀] at htri
    linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma norm_isegFactor_two_zero_sub_one_le {u s γ : ℝ} (hu : u ^ 2 = 1) (hs : s ^ 2 = 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 16) : ‖isegFactor 2 0 u s γ γ - 1‖ ≤ 4 * γ := by
  have hsu : |4 * s * u - 1| ≤ 5 := by
    rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hsu2 : |2 * (s + u)| ≤ 4 := by
    rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  have hγ₂ : γ ^ 2 ≤ γ / 16 := by nlinarith
  have hre : |(isegFactor 2 0 u s γ γ - 1).re| ≤ (37 / 16 : ℝ) * γ := by
    simp only [Complex.sub_re, isegFactor_re, Complex.one_re, mul_zero, add_zero, one_mul,
      add_sub_cancel_left]
    rw [show γ * ((2 ^ 2 * s * u - 1) * γ - s * 2) = (4 * s * u - 1) * γ ^ 2 - 2 * s * γ by ring]
    have htri := abs_sub_le ((4 * s * u - 1) * γ ^ 2) 0 (2 * s * γ)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg γ), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), hs_abs, mul_one, abs_of_nonneg hγ₀] at htri
    have hmul : |4 * s * u - 1| * γ ^ 2 ≤ 5 * γ ^ 2 := mul_le_mul_of_nonneg_right hsu (sq_nonneg γ)
    linarith
  have him : |(isegFactor 2 0 u s γ γ - 1).im| ≤ (5 / 4 : ℝ) * γ := by
    simp only [Complex.sub_im, isegFactor_im, Complex.one_im, mul_zero, add_zero, sub_zero]
    rw [show γ * (2 * (s + u) * γ - 1) = 2 * (s + u) * γ ^ 2 - γ by ring]
    have htri := abs_sub_le (2 * (s + u) * γ ^ 2) 0 γ
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg γ),
      abs_of_nonneg hγ₀] at htri
    have hmul : |2 * (s + u)| * γ ^ 2 ≤ 4 * γ ^ 2 := mul_le_mul_of_nonneg_right hsu2 (sq_nonneg γ)
    linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma norm_clog_sub_linear_le {w : ℂ} {s γ : ℝ} (hγ₁ : γ ≤ 1 / 16)
    (hw : ‖w - 1‖ ≤ 4 * γ)
    (hlin : ‖(w - 1) + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ)‖ ≤ 9 * γ ^ 2) :
    ‖Complex.log w + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ)‖ ≤ 25 * γ ^ 2 := by
  set z : ℂ := w - 1
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hw (by linarith)
  have hlog := Complex.norm_log_one_add_sub_self_le hz_lt
  rw [show (1 : ℂ) + z = w by dsimp only [z]; ring] at hlog
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos.mpr hz_lt) (by norm_num)]; linarith
  have hlog_sq : ‖Complex.log w - z‖ ≤ 16 * γ ^ 2 := by
    calc ‖Complex.log w - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hlog
      _ ≤ (4 * γ) ^ 2 * 2 / 2 := by gcongr
      _ = 16 * γ ^ 2 := by ring
  have hsplit : Complex.log w + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ) =
      (Complex.log w - z) + (z + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ)) := by
    dsimp only [z]; ring
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)

private lemma norm_clog_ssegFactor_two_zero_sub_le {s γ : ℝ} (hs : s ^ 2 = 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 16) :
    ‖Complex.log (ssegFactor 2 0 s γ γ) + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ)‖ ≤
      25 * γ ^ 2 := by
  refine norm_clog_sub_linear_le hγ₁ (norm_ssegFactor_two_zero_sub_one_le hs hγ₀ hγ₁) ?_
  have hs_abs : |s| = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
  have heq : (ssegFactor 2 0 s γ γ - 1) + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ) =
      ((3 * γ ^ 2 : ℝ) : ℂ) + Complex.I * ((4 * s * γ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      ssegFactor_re, ssegFactor_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, one_pow,
      one_mul, sub_zero] <;> ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 3 * γ ^ 2), abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), hs_abs, abs_of_nonneg (sq_nonneg γ)]
  linarith [sq_nonneg γ]

private lemma norm_clog_isegFactor_two_zero_sub_le {u s γ : ℝ} (hu : u ^ 2 = 1) (hs : s ^ 2 = 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / 16) :
    ‖Complex.log (isegFactor 2 0 u s γ γ) + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ)‖ ≤
      25 * γ ^ 2 := by
  refine norm_clog_sub_linear_le hγ₁ (norm_isegFactor_two_zero_sub_one_le hu hs hγ₀ hγ₁) ?_
  have hsu : |4 * s * u - 1| ≤ 5 := by
    rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hsu2 : |2 * (s + u)| ≤ 4 := by
    rcases sq_eq_one_iff.mp hu with rfl | rfl <;>
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have heq : (isegFactor 2 0 u s γ γ - 1) + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ) =
      (((4 * s * u - 1) * γ ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * (s + u) * γ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      isegFactor_re, isegFactor_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, one_mul,
      sub_zero] <;> ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg γ)]
  nlinarith [sq_nonneg γ]

private lemma abs_log_norm_sub_linear_le {w : ℂ} {s γ : ℝ}
    (h : ‖Complex.log w + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ)‖ ≤ 25 * γ ^ 2) :
    |Real.log ‖w‖ + 2 * s * γ| ≤ 25 * γ ^ 2 := by
  have hre : Real.log ‖w‖ + 2 * s * γ =
      (Complex.log w + Complex.I * (γ : ℂ) - ((-2 * s * γ : ℝ) : ℂ)).re := by
    rw [← Complex.log_re w]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]; ring
  rw [hre]; exact (Complex.abs_re_le_norm _).trans h

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

private lemma deterministic_complex_limit_of_bounds {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0)
    {z f : ℕ → ℂ} {s γ : ℕ → ℝ} (hz0 : z 0 = planarToComplex x0)
    (hstep : ∀ k, z (k + 1) = f k * z k) (hγ₁ : ∀ k, γ k ≤ 1 / 16)
    (hf : ∀ k, ‖f k - 1‖ ≤ 4 * γ k)
    (hlog : ∀ k, ‖Complex.log (f k) + Complex.I * (γ k : ℂ) - ((-2 * s k * γ k : ℝ) : ℂ)‖ ≤
      25 * (γ k) ^ 2)
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    (hs_sum : ∃ S : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (-2 * s k * γ k)) atTop (𝓝 S)) :
    ∃ B_inf : ℂ, B_inf ≠ 0 ∧
      Tendsto (fun N ↦ z N * Complex.exp (Complex.I * ((∑ k ∈ Finset.range N, γ k : ℝ) : ℂ)))
        atTop (𝓝 B_inf) ∧ Tendsto (fun N ↦ ‖z N‖) atTop (𝓝 ‖B_inf‖) := by
  have hf_ne : ∀ k, f k ≠ 0 := fun k hk ↦ by
    have h1 : (1 : ℝ) ≤ 4 * γ k := by simpa [hk] using hf k
    linarith [hγ₁ k]
  have hz_prod : ∀ N, z N = (∏ k ∈ Finset.range N, f k) * z 0 := fun N ↦ by
    induction N with | zero => simp | succ k ih => rw [hstep k, ih, Finset.prod_range_succ]; ring
  have hprod_exp : ∀ N,
      z N * Complex.exp (Complex.I * ((∑ k ∈ Finset.range N, γ k : ℝ) : ℂ)) =
        z 0 * Complex.exp
          (∑ k ∈ Finset.range N, (Complex.log (f k) + Complex.I * (γ k : ℂ))) := fun N ↦ by
    have hlog_prod : ∏ k ∈ Finset.range N, f k =
        Complex.exp (∑ k ∈ Finset.range N, Complex.log (f k)) := by
      rw [Complex.exp_sum]; exact Finset.prod_congr rfl fun k _ ↦ (Complex.exp_log (hf_ne k)).symm
    rw [hz_prod N, hlog_prod, mul_comm _ (z 0), mul_assoc, ← Complex.exp_add]
    congr 2; rw [Finset.sum_add_distrib, Complex.ofReal_sum, Finset.mul_sum]
  obtain ⟨S_s, hS_s⟩ := hs_sum
  have hS_c : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ((-2 * s k * γ k : ℝ) : ℂ))
      atTop (𝓝 (S_s : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto S_s).comp hS_s).congr fun N ↦ by simp
  have hL : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (Complex.log (f k) + Complex.I * (γ k : ℂ)))
      atTop (𝓝 ((S_s : ℂ) + ∑' k,
        (Complex.log (f k) + Complex.I * (γ k : ℂ) - ((-2 * s k * γ k : ℝ) : ℂ)))) :=
    (hS_c.add (Summable.of_norm_bounded (hγ_sq.mul_left 25) hlog).hasSum.tendsto_sum_nat).congr
      fun N ↦ by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let B_inf : ℂ := z 0 * Complex.exp ((S_s : ℂ) + ∑' k,
    (Complex.log (f k) + Complex.I * (γ k : ℂ) - ((-2 * s k * γ k : ℝ) : ℂ)))
  have hB_ne : B_inf ≠ 0 := mul_ne_zero
    (by rw [hz0]; exact fun h ↦ hx0 (planarToComplex.map_eq_zero_iff.mp h)) (Complex.exp_ne_zero _)
  have hB_lim :
      Tendsto (fun N ↦ z N * Complex.exp (Complex.I * ((∑ k ∈ Finset.range N, γ k : ℝ) : ℂ)))
        atTop (𝓝 B_inf) :=
    (((Complex.continuous_exp.tendsto _).comp hL).const_mul (z 0)).congr fun N ↦ (hprod_exp N).symm
  exact ⟨B_inf, hB_ne, hB_lim, hB_lim.norm.congr fun N ↦ by
    rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]⟩

end ComplexFactorBounds

section HarmonicCesaroRiemann

private lemma norm_exp_I_mul_sub_exp_I_mul_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  have h1 : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := fun θ ↦ by
    have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, sub_zero, mul_comm Complex.I (θ : ℂ),
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2)
        rw [mul_div_cancel₀ θ two_ne_zero] at h
        linarith [Real.cos_sq_add_sin_sq (θ / 2)]
      have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      have hsc := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_nonneg (Real.cos θ - 1), sq_nonneg (Real.sin θ)]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (abs_nonneg θ), sq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hfac : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (Complex.I * (θ₂ : ℂ)) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; simp only [Complex.ofReal_sub]; ring
  rw [hfac, norm_mul, norm_exp_I_mul_ofReal, one_mul]; exact h1 (θ₁ - θ₂)

private lemma cpow_ofReal_pos_eq_exp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp ((Real.log x : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

private lemma cpow_ofReal_div_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    (a : ℂ) ^ w = ((a / b : ℝ) : ℂ) ^ w * (b : ℂ) ^ w := by
  rw [cpow_ofReal_pos_eq_exp ha, cpow_ofReal_pos_eq_exp (div_pos ha hb),
    cpow_ofReal_pos_eq_exp hb, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    ← Real.log_mul (div_pos ha hb).ne' hb.ne', div_mul_cancel₀ a hb.ne']

private lemma norm_ofReal_cpow_neg_I_mul {x : ℝ} (hx : 0 < x) (r : ℝ) :
    ‖(x : ℂ) ^ (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

private lemma harmonic_real_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add, Nat.cast_one, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one]

private lemma sum_Ico_one_inv_eq_harmonic (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), (k : ℝ)⁻¹ = ((harmonic N : ℚ) : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), ih, harmonic_succ]; push_cast; rfl

private lemma tendsto_cesaro_of_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), u k) atTop (𝓝 0) :=
  ((tendsto_add_atTop_iff_nat 1).mpr
    (Filter.IsRegularMatrix.tendsto_toeplitzTransform (W := Filter.cesaroKernel) hu)).congr
    fun N ↦ by rw [Filter.toeplitzTransform_cesaroKernel, Nat.cast_add, Nat.cast_one]

private lemma tendsto_harmonic_div_add_one :
    Tendsto (fun N : ℕ ↦ ((harmonic N : ℚ) : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
  have hces := tendsto_cesaro_of_tendsto_zero
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  refine squeeze_zero (fun N ↦ div_nonneg (by rw [harmonic_real_eq]; positivity) (by positivity))
    (fun N ↦ ?_) hces
  rw [div_eq_inv_mul, smul_eq_mul, harmonic_real_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (by dsimp; positivity)

private lemma tendsto_harmonic_atTop :
    Tendsto (fun N : ℕ ↦ ((harmonic N : ℚ) : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  exact (Real.tendsto_harmonic_sub_log_add_one.add_atTop hlog).congr fun N ↦ by simp

private lemma tendsto_riemann_sum_cpow_neg_I_mul {η : ℝ} (hη : 0 < η) :
    Tendsto
      (fun N : ℕ ↦
        (((N : ℝ) + 1 : ℝ) : ℂ)⁻¹ *
          ∑ k ∈ Finset.range (N + 1), (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ)) -
        (1 - Complex.I * (η : ℂ))⁻¹ * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))))
      atTop (𝓝 0) := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-Complex.I * (η : ℂ))
  let h : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹
  have hh_pos : ∀ N, 0 < h N := fun N ↦ by dsimp only [h]; positivity
  have hint_sub : ∀ (N k : ℕ), k ∈ Finset.Ico 1 (N + 1) →
      IntervalIntegrable g volume ((k : ℝ) * h N) (((k + 1 : ℕ) : ℝ) * h N) := fun N k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have ha : h N ≤ (k : ℝ) * h N := by
      simpa [h] using
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk.1 : (1 : ℝ) ≤ k) (hh_pos N).le
    have hb : ((k + 1 : ℕ) : ℝ) * h N ≤ 1 := by
      have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk.2
      calc ((k + 1 : ℕ) : ℝ) * h N ≤ ((N : ℝ) + 1) * h N := by gcongr
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hcont : ContinuousOn g (Set.Icc (h N) 1) := by
      have hlog_cont : ContinuousOn Real.log (Set.Icc (h N) 1) :=
        Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc (h N) 1) ↦
          ne_of_gt (lt_of_lt_of_le (hh_pos N) ht.1)
      refine (ContinuousOn.cexp ((continuousOn_const (c := -Complex.I * (η : ℂ))).mul
        (Complex.continuous_ofReal.comp_continuousOn hlog_cont))).congr fun t ht ↦ ?_
      dsimp only [g]; rw [cpow_ofReal_pos_eq_exp (lt_of_lt_of_le (hh_pos N) ht.1), mul_comm]; rfl
    have hle : (k : ℝ) * h N ≤ ((k + 1 : ℕ) : ℝ) * h N := by
      gcongr; exact_mod_cast Nat.le_succ k
    have hsub : Set.Icc ((k : ℝ) * h N) (((k + 1 : ℕ) : ℝ) * h N) ⊆ Set.Icc (h N) 1 :=
      Set.Icc_subset_Icc ha hb
    exact (hcont.mono hsub).intervalIntegrable_of_Icc hle
  have hsum_int : ∀ N : ℕ,
      ∑ k ∈ Finset.Ico 1 (N + 1),
        ∫ t in ((k : ℝ) * h N)..(((k + 1 : ℕ) : ℝ) * h N), g t =
      ∫ t in (h N)..1, g t := fun N ↦ by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ ↦ (k : ℝ) * h N)
      (Nat.succ_le_succ (Nat.zero_le N)) fun k hk ↦ hint_sub N k (Finset.mem_Ico.mpr hk)
    simpa [h, Nat.cast_add, Nat.cast_one, one_mul,
      mul_inv_cancel₀ (by positivity : (N : ℝ) + 1 ≠ 0)] using h1
  have hcell : ∀ (N k : ℕ), k ∈ Finset.Ico 1 (N + 1) →
      ‖((h N : ℂ) * g (((k + 1 : ℕ) : ℝ) * h N)) -
        ∫ t in ((k : ℝ) * h N)..(((k + 1 : ℕ) : ℝ) * h N), g t‖ ≤ (η / (k : ℝ)) * h N :=
    fun N k hk ↦ by
      have hk_pos : 0 < k := (Finset.mem_Ico.mp hk).1
      set a : ℝ := (k : ℝ) * h N
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * h N
      have ha_pos : 0 < a := mul_pos (Nat.cast_pos.mpr hk_pos) (hh_pos N)
      have hab : a ≤ b := by dsimp only [a, b]; gcongr; exact_mod_cast Nat.le_succ k
      have hba : b - a = h N := by dsimp only [a, b]; push_cast; ring
      have hconst : (h N : ℂ) * g b = ∫ _t in a..b, g b := by
        rw [intervalIntegral.integral_const, hba, Complex.real_smul]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub N k hk)]
      have hpt : ∀ t ∈ Set.uIoc a b, ‖g b - g t‖ ≤ η / (k : ℝ) := fun t ht ↦ by
        rw [Set.uIoc_of_le hab] at ht
        have ht_pos : 0 < t := lt_trans ha_pos ht.1
        have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
        rw [show g b = Complex.exp (Complex.I * ((-η * Real.log b : ℝ) : ℂ)) by
            simp only [g, cpow_ofReal_pos_eq_exp hb_pos, Complex.ofReal_mul, Complex.ofReal_neg]
            ring,
          show g t = Complex.exp (Complex.I * ((-η * Real.log t : ℝ) : ℂ)) by
            simp only [g, cpow_ofReal_pos_eq_exp ht_pos, Complex.ofReal_mul, Complex.ofReal_neg]
            ring]
        refine (norm_exp_I_mul_sub_exp_I_mul_le _ _).trans ?_
        have hdiff : |-η * Real.log b - (-η * Real.log t)| = η * Real.log (b / t) := by
          rw [show -η * Real.log b - (-η * Real.log t) = -(η * (Real.log b - Real.log t)) by ring,
            abs_neg, ← Real.log_div hb_pos.ne' ht_pos.ne',
            abs_of_nonneg (mul_nonneg hη.le (Real.log_nonneg ((one_le_div ht_pos).mpr ht.2)))]
        rw [hdiff, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos (div_pos hb_pos ht_pos)).trans ?_) hη.le
        have hbt : b / t ≤ b / a := div_le_div_of_nonneg_left hb_pos.le ha_pos ht.1.le
        have hba' : b / a - 1 = (k : ℝ)⁻¹ := by
          dsimp only [a, b]; rw [mul_div_mul_right _ _ (hh_pos N).ne']
          push_cast; field_simp [Nat.cast_ne_zero.mpr hk_pos.ne']; ring
        linarith
      calc ‖∫ t in a..b, (g b - g t)‖ ≤ (η / (k : ℝ)) * |b - a| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = (η / (k : ℝ)) * h N := by rw [hba, abs_of_pos (hh_pos N)]
  have herr_lim : Tendsto (fun N : ℕ ↦ h N + η * (((harmonic N : ℚ) : ℝ) / ((N : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto h atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa using h1.add (tendsto_harmonic_div_add_one.const_mul η)
  have hriem_sub : Tendsto
      (fun N : ℕ ↦
        (h N : ℂ) * ∑ k ∈ Finset.range (N + 1), g (((k + 1 : ℕ) : ℝ) * h N) -
          ∫ t in (h N)..1, g t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) herr_lim
    have hsplit : (h N : ℂ) * ∑ k ∈ Finset.range (N + 1), g (((k + 1 : ℕ) : ℝ) * h N) =
        (h N : ℂ) * g (((0 + 1 : ℕ) : ℝ) * h N) +
          ∑ k ∈ Finset.Ico 1 (N + 1), (h N : ℂ) * g (((k + 1 : ℕ) : ℝ) * h N) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), mul_add,
        Finset.mul_sum]
    have hsub_eq : (h N : ℂ) * ∑ k ∈ Finset.range (N + 1), g (((k + 1 : ℕ) : ℝ) * h N) -
          ∫ t in (h N)..1, g t =
        (h N : ℂ) * g (((0 + 1 : ℕ) : ℝ) * h N) +
          ∑ k ∈ Finset.Ico 1 (N + 1), ((h N : ℂ) * g (((k + 1 : ℕ) : ℝ) * h N) -
            ∫ t in ((k : ℝ) * h N)..(((k + 1 : ℕ) : ℝ) * h N), g t) := by
      rw [hsplit, ← hsum_int N, Finset.sum_sub_distrib]; ring
    have hhead : ‖(h N : ℂ) * g (((0 + 1 : ℕ) : ℝ) * h N)‖ = h N := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hh_pos N).le,
        norm_ofReal_cpow_neg_I_mul (by positivity), mul_one]
    have htail : ‖∑ k ∈ Finset.Ico 1 (N + 1), ((h N : ℂ) * g (((k + 1 : ℕ) : ℝ) * h N) -
          ∫ t in ((k : ℝ) * h N)..(((k + 1 : ℕ) : ℝ) * h N), g t)‖ ≤
        η * (((harmonic N : ℚ) : ℝ) / ((N : ℝ) + 1)) := by
      calc ‖∑ k ∈ Finset.Ico 1 (N + 1), _‖ ≤ ∑ k ∈ Finset.Ico 1 (N + 1), ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico 1 (N + 1), (η / (k : ℝ)) * h N := Finset.sum_le_sum (hcell N)
        _ = η * (((harmonic N : ℚ) : ℝ) / ((N : ℝ) + 1)) := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
              sum_Ico_one_inv_eq_harmonic, h]; ring
    rw [hsub_eq]; exact (norm_add_le _ _).trans (add_le_add hhead.le htail)
  have hint_lim : Tendsto (fun N : ℕ ↦ ∫ t in (h N)..1, g t) atTop
      (𝓝 (1 - Complex.I * (η : ℂ))⁻¹) := by
    have hpow : Tendsto (fun N : ℕ ↦ (h N : ℂ) ^ (1 - Complex.I * (η : ℂ))) atTop (𝓝 0) := by
      have h1 : Tendsto h atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (h1.congr fun N ↦ by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hh_pos N)]; simp [h])
    have hdiv :=
      ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow).div_const (1 - Complex.I * (η : ℂ))
    rw [sub_zero, one_div] at hdiv
    exact hdiv.congr fun N ↦ by
      have heq := integral_cpow (a := h N) (b := 1)
        (Or.inl (by simp : -1 < (-Complex.I * (η : ℂ)).re))
      simp only [Complex.ofReal_one, Complex.one_cpow] at heq
      rw [heq]; congr 1 <;> ring
  have hcomb : Tendsto (fun N : ℕ ↦
        (h N : ℂ) * ∑ k ∈ Finset.range (N + 1), g (((k + 1 : ℕ) : ℝ) * h N) -
          (1 - Complex.I * (η : ℂ))⁻¹) atTop (𝓝 0) := by
    have ht := hriem_sub.add
      (hint_lim.sub (tendsto_const_nhds (x := (1 - Complex.I * (η : ℂ))⁻¹)))
    rw [sub_self, add_zero] at ht; exact ht.congr fun N ↦ by ring
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_zero_iff_norm_tendsto_zero.mp hcomb).congr
    fun N ↦ ?_)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfac :
      (((N : ℝ) + 1 : ℝ) : ℂ)⁻¹ *
          ∑ k ∈ Finset.range (N + 1), (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ)) -
        (1 - Complex.I * (η : ℂ))⁻¹ * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))) =
      ((h N : ℂ) * ∑ k ∈ Finset.range (N + 1), g (((k + 1 : ℕ) : ℝ) * h N) -
        (1 - Complex.I * (η : ℂ))⁻¹) * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))) := by
    rw [sub_mul, mul_assoc, Finset.sum_mul]; simp only [h, Complex.ofReal_inv]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [g, div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using
      cpow_ofReal_div_mul (by positivity : (0 : ℝ) < (k : ℝ) + 1) hN_pos (-Complex.I * (η : ℂ))
  rw [hfac, norm_mul, norm_ofReal_cpow_neg_I_mul hN_pos, mul_one]

private lemma deterministic_harmonic_cesaro_of_complex_limit {η : ℝ} (hη : 0 < η)
    {z zHat : ℕ → ℂ} {B_inf : ℂ} (hB : B_inf ≠ 0)
    (hlim : Tendsto
      (fun N ↦ z N * Complex.exp (Complex.I * ((∑ k ∈ Finset.range N, η / ((k : ℝ) + 1) : ℝ) : ℂ)))
      atTop (𝓝 B_inf))
    (hdiff : ∀ k, ‖zHat k - z k‖ ≤ 3 * (η / ((k : ℝ) + 1)) * ‖z k‖) :
    let R_inf : ℝ := ‖B_inf‖
    0 < R_inf ∧
      Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 R_inf) ∧
      Tendsto (fun N : ℕ ↦ ‖((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), z k‖)
        atTop (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) ∧
      Tendsto (fun N : ℕ ↦ ‖((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), zHat k‖)
        atTop (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) := by
  intro R_inf
  have hR_pos : 0 < R_inf := norm_pos_iff.mpr hB
  have hnorm_z : Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 R_inf) :=
    hlim.norm.congr fun N ↦ by rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
  have hharm_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, η / ((k : ℝ) + 1) = η * ((harmonic N : ℚ) : ℝ) :=
    fun N ↦ by rw [harmonic_real_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let A_inf : ℂ := B_inf * Complex.exp (-Complex.I * (η : ℂ) * (Real.eulerMascheroniConstant : ℂ))
  have hA_norm : ‖A_inf‖ = R_inf := by
    have heq : -Complex.I * (η : ℂ) * (Real.eulerMascheroniConstant : ℂ) =
        Complex.I * ((-(η * Real.eulerMascheroniConstant) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring
    dsimp only [A_inf]; rw [heq, norm_mul, norm_exp_I_mul_ofReal, mul_one]
  have hEuler : Tendsto
      (fun N : ℕ ↦ Complex.exp (-Complex.I * (η : ℂ) *
        ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (-Complex.I * (η : ℂ) * (Real.eulerMascheroniConstant : ℂ)))) :=
    (Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
        Real.tendsto_harmonic_sub_log_add_one))
  have hA_lim : Tendsto (fun N : ℕ ↦ z N * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * (η : ℂ))))
      atTop (𝓝 A_inf) := by
    refine (hlim.mul hEuler).congr fun N ↦ ?_
    rw [hharm_sum N, mul_assoc, ← Complex.exp_add,
      cpow_ofReal_pos_eq_exp (by positivity : (0 : ℝ) < (N : ℝ) + 1) (Complex.I * (η : ℂ))]
    congr 2; simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring
  have hr_lim : Tendsto
      (fun N : ℕ ↦ z N - A_inf * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))))
      atTop (𝓝 0) := by
    have hsub0 : Tendsto
        (fun N : ℕ ↦ z N * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * (η : ℂ))) - A_inf)
        atTop (𝓝 0) := by
      simpa [sub_self] using hA_lim.sub (tendsto_const_nhds (x := A_inf))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_zero_iff_norm_tendsto_zero.mp hsub0).congr fun N ↦ ?_)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hcp : (((N : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * (η : ℂ)) *
        (((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hN_pos.ne'),
        show Complex.I * (η : ℂ) + -Complex.I * (η : ℂ) = 0 by ring, Complex.cpow_zero]
    have hre : z N - A_inf * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))) =
        (z N * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * (η : ℂ))) - A_inf) *
          ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))) := by
      calc z N - A_inf * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ)))
          = z N * 1 - A_inf * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))) := by rw [mul_one]
        _ = z N * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * (η : ℂ)) *
              ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ)))) -
              A_inf * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))) := by rw [hcp]
        _ = (z N * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (Complex.I * (η : ℂ))) - A_inf) *
              ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))) := by ring
    rw [hre, norm_mul, norm_ofReal_cpow_neg_I_mul hN_pos, mul_one]
  have havg_approx : Tendsto
      (fun N : ℕ ↦ (((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), z k) -
        (A_inf / (1 - Complex.I * (η : ℂ))) * ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ))))
      atTop (𝓝 0) := by
    have hriem := (tendsto_riemann_sum_cpow_neg_I_mul hη).const_mul A_inf
    rw [mul_zero] at hriem
    have hcomb := hriem.add (tendsto_cesaro_of_tendsto_zero hr_lim)
    rw [add_zero] at hcomb
    exact hcomb.congr fun N ↦ by
      simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hden : ‖1 - Complex.I * (η : ℂ)‖ = Real.sqrt (1 + η ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring_nf
  have hnorm_avg_z :
      Tendsto (fun N : ℕ ↦ ‖((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), z k‖)
        atTop (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) := by
    have hdiff0 : Tendsto
        (fun N : ℕ ↦ ‖((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), z k‖ -
          R_inf / Real.sqrt (1 + η ^ 2)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ ?_) (by simpa only [norm_zero] using havg_approx.norm))
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have htarget : ‖(A_inf / (1 - Complex.I * (η : ℂ))) *
          ((((N : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (η : ℂ)))‖ = R_inf / Real.sqrt (1 + η ^ 2) := by
        rw [norm_mul, norm_div, hA_norm, hden, norm_ofReal_cpow_neg_I_mul hN_pos, mul_one]
      rw [Real.norm_eq_abs, ← htarget]; exact abs_norm_sub_norm_le _ _
    exact tendsto_sub_nhds_zero_iff.mp hdiff0
  have hzHat_diff_lim : Tendsto (fun k ↦ zHat k - z k) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ η / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul η
    have hinv := (hdiv.const_mul 3).mul hnorm_z
    rw [mul_zero, zero_mul] at hinv
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff hinv)
  have hnorm_avg_zHat :
      Tendsto (fun N : ℕ ↦ ‖((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), zHat k‖)
        atTop (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) := by
    have hces := (tendsto_cesaro_of_tendsto_zero hzHat_diff_lim).norm
    rw [norm_zero] at hces
    have hdiff0 : Tendsto (fun N : ℕ ↦
        ‖((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), zHat k‖ -
          ‖((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), z k‖) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ ?_) hces)
      rw [Real.norm_eq_abs, ← show
          (((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), zHat k) -
            (((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), z k) =
          ((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), (zHat k - z k) by
        rw [← smul_sub, ← Finset.sum_sub_distrib]]
      exact abs_norm_sub_norm_le _ _
    have hsum := hdiff0.add hnorm_avg_z
    rw [zero_add] at hsum; exact hsum.congr fun N ↦ by ring
  exact ⟨hR_pos, hnorm_z, hnorm_avg_z, hnorm_avg_zHat⟩

end HarmonicCesaroRiemann

section RademacherMartingaleAndTail

private lemma isMartingaleDifference_sseg_sign :
    IsMartingaleDifference (fun k (ω : ℕ → Fin 2) ↦ signOfIdx (ω k))
      iidBitFiltration iidBitMeasure := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ((measurable_of_finite signOfIdx).comp
      (measurable_iidBitFiltration_of_lt (Nat.lt_succ_self k))).stronglyMeasurable,
    integrable_signOfIdx_iidBitMeasure, condExp_signOfIdx_iidBitFiltration⟩

private lemma isMartingaleDifference_iseg_sign :
    IsMartingaleDifference (fun k (ω : ℕ → Fin 2 × Fin 2) ↦ signOfIdx (ω k).2)
      iidBitPairFiltration iidBitPairMeasure := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ((measurable_of_finite signOfIdx).comp
      (measurable_snd_iidBitPairFiltration_of_lt (Nat.lt_succ_self k))).stronglyMeasurable,
    fun k ↦ Integrable.of_bound ((measurable_of_finite signOfIdx).comp
      (measurable_snd.comp (measurable_pi_apply k))).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by simp), fun k ↦ ?_⟩
  have htower := condExp_condExp_of_le (μ := iidBitPairMeasure) (iidBitPairFiltration_le_half k)
    (iidBitPairHalfFiltration.le k) (f := fun ω : ℕ → Fin 2 × Fin 2 ↦ signOfIdx (ω k).2)
  have hzero := condExp_congr_ae (μ := iidBitPairMeasure) (m := iidBitPairFiltration k)
    (condExp_signOfIdx_snd_iidBitPairHalfFiltration k)
  rw [condExp_zero] at hzero; exact htower.symm.trans hzero

private lemma ae_tendsto_weighted_sign_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {sign : ℕ → Ω → ℝ}
    (hmd : IsMartingaleDifference sign ℱ μ) (hsq : ∀ k ω, (sign k ω) ^ 2 = 1)
    {γ : ℕ → ℝ} (hγ_sq : Summable (fun k ↦ (γ k) ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ S : ℝ,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (-2 * sign k ω * γ k)) atTop (𝓝 S) := by
  have hd_L2 : ∀ k, MemLp (sign k) 2 μ := fun k ↦
    MemLp.of_bound ((hmd.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), sq_abs, hsq k ω, Real.sqrt_one])
  have hw_L2 : ∀ k, MemLp (fun ω ↦ (-2 * γ k) • sign k ω) 2 μ :=
    fun k ↦ (hd_L2 k).const_smul (-2 * γ k)
  have hsum_int : Summable (fun k ↦ ∫ ω, (-2 * γ k) ^ 2 * ‖sign k ω‖ ^ 2 ∂μ) := by
    have hpt : ∀ k, ∫ ω, (-2 * γ k) ^ 2 * ‖sign k ω‖ ^ 2 ∂μ = 4 * (γ k) ^ 2 := fun k ↦ by
      have h1 : ∀ ω, (-2 * γ k) ^ 2 * ‖sign k ω‖ ^ 2 = 4 * (γ k) ^ 2 := fun ω ↦ by
        rw [Real.norm_eq_abs, sq_abs, hsq k ω, mul_one]; ring
      simp_rw [h1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact (hγ_sq.mul_left 4).congr fun k ↦ (hpt k).symm
  obtain ⟨S_lim, _, _, hae⟩ := hmd.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
    (fun _ ↦ stronglyMeasurable_const) hw_L2 hsum_int
  filter_upwards [hae] with ω hω
  exact ⟨S_lim ω, hω.congr fun N ↦ by
    rw [weightedNoiseSum_def]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]; ring⟩

private lemma exists_prefix_inter_tail_pos {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {sign : ℕ → Ω → ℝ}
    (hmd : IsMartingaleDifference sign ℱ μ) (hsq : ∀ k ω, (sign k ω) ^ 2 = 1)
    {shift : ℕ → Ω → Ω} (hshift_meas : ∀ m, Measurable (shift m))
    (hshift_map : ∀ m, μ.map (shift m) = μ)
    (hshift_indep : ∀ m,
      ProbabilityTheory.Indep (ℱ m) (MeasurableSpace.comap (shift m) inferInstance) μ)
    (hsign_shift : ∀ m j ω, sign (m + j) ω = sign j (shift m ω))
    {E : ℕ → Set Ω} (hE_meas : ∀ m, MeasurableSet[ℱ m] (E m))
    (hE_prob : ∀ m, μ (E m) = (1 / 2 : ℝ≥0∞) ^ m)
    (hE_sign : ∀ m ω, ω ∈ E m → ∀ j < m, sign j ω = -1)
    {γ : ℕ → ℝ} (hγ_sq : Summable (fun k ↦ (γ k) ^ 2)) (m : ℕ)
    (hm_tail : 4 * ∑' j, (γ (m + j)) ^ 2 ≤ 1 / 2) :
    ∃ A : Set Ω, MeasurableSet A ∧ 0 < μ.real A ∧
      ∀ ω ∈ A, (∀ j < m, sign j ω = -1) ∧
        ∃ L_tail : ℝ, -1 ≤ L_tail ∧
          Tendsto (fun K ↦ ∑ j ∈ Finset.range K, (-2 * sign (m + j) ω * γ (m + j)))
            atTop (𝓝 L_tail) := by
  let a : ℕ → ℝ := fun j ↦ -2 * γ (m + j)
  let w : ℕ → Ω → ℝ := fun j _ ↦ a j
  have hd_L2 : ∀ j, MemLp (sign j) 2 μ := fun j ↦
    MemLp.of_bound ((hmd.stronglyMeasurable_succ j).mono (ℱ.le (j + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), sq_abs, hsq j ω, Real.sqrt_one])
  have hw_L2 : ∀ j, MemLp (fun ω ↦ w j ω • sign j ω) 2 μ := fun j ↦ (hd_L2 j).const_smul (a j)
  have htail_sum : Summable (fun j ↦ (γ (m + j)) ^ 2) :=
    ((summable_nat_add_iff m).mpr hγ_sq).congr fun j ↦ by rw [add_comm]
  have hint_j : ∀ j, ∫ ω, w j ω ^ 2 * ‖sign j ω‖ ^ 2 ∂μ = 4 * (γ (m + j)) ^ 2 := fun j ↦ by
    have hpt : ∀ ω, w j ω ^ 2 * ‖sign j ω‖ ^ 2 = 4 * (γ (m + j)) ^ 2 := fun ω ↦ by
      dsimp only [w, a]; rw [Real.norm_eq_abs, sq_abs, hsq j ω, mul_one]; ring
    simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  obtain ⟨S_lim, hS_L2, hS_lp, hS_ae⟩ := hmd.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
    (w := w) (fun _ ↦ stronglyMeasurable_const) hw_L2
    ((htail_sum.mul_left 4).congr fun j ↦ (hint_j j).symm)
  let S_meas : Ω → ℝ := hS_L2.aestronglyMeasurable.mk S_lim
  have hS_meas_sm : StronglyMeasurable S_meas := hS_L2.aestronglyMeasurable.stronglyMeasurable_mk
  have hS_ae_eq : S_lim =ᵐ[μ] S_meas := hS_L2.aestronglyMeasurable.ae_eq_mk
  let T : ℝ := Real.sqrt (4 * ∑' j, (γ (m + j)) ^ 2)
  have heLp_le : eLpNorm S_lim 2 μ ≤ ENNReal.ofReal T := by
    have hSn_le : ∀ n : ℕ, eLpNorm (weightedNoiseSum w sign n) 2 μ ≤ ENNReal.ofReal T := fun n ↦ by
      rw [(memLp_weightedNoiseSum hw_L2 n).eLpNorm_eq_integral_rpow_norm two_ne_zero
        ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      rw [hmd.integral_norm_weightedNoiseSum_sq_eq (w := w) (fun _ ↦ stronglyMeasurable_const)
        hw_L2 n]
      simp_rw [hint_j]; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (htail_sum.sum_le_tsum (Finset.range n) fun _ _ ↦ sq_nonneg _) (by norm_num)
    have hdiff_lim : Tendsto (fun n ↦ eLpNorm (S_lim - weightedNoiseSum w sign n) 2 μ)
        atTop (𝓝 0) :=
      hS_lp.congr fun n ↦ by rw [← eLpNorm_neg]; congr 1; ext ω; simp
    have hrhs : Tendsto (fun n ↦ ENNReal.ofReal T + eLpNorm (S_lim - weightedNoiseSum w sign n) 2 μ)
        atTop (𝓝 (ENNReal.ofReal T + 0)) := tendsto_const_nhds.add hdiff_lim
    rw [add_zero] at hrhs
    refine ge_of_tendsto hrhs (Eventually.of_forall fun n ↦ ?_)
    have hsplit : S_lim = weightedNoiseSum w sign n + (S_lim - weightedNoiseSum w sign n) := by
      ext ω; simp
    calc eLpNorm S_lim 2 μ =
          eLpNorm (weightedNoiseSum w sign n + (S_lim - weightedNoiseSum w sign n)) 2 μ := by
          rw [← hsplit]
      _ ≤ eLpNorm (weightedNoiseSum w sign n) 2 μ +
            eLpNorm (S_lim - weightedNoiseSum w sign n) 2 μ :=
          eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal T + eLpNorm (S_lim - weightedNoiseSum w sign n) 2 μ := by
          gcongr; exact hSn_le n
  have hS_sq_int : ∫ ω, (S_meas ω) ^ 2 ∂μ ≤ 4 * ∑' j, (γ (m + j)) ^ 2 := by
    have heq_int : ∫ ω, (S_meas ω) ^ 2 ∂μ = ∫ ω, ‖S_lim ω‖ ^ 2 ∂μ :=
      integral_congr_ae
        (hS_ae_eq.mono fun ω hω ↦ by dsimp only; rw [← hω, Real.norm_eq_abs, sq_abs])
    rw [heq_int]
    have hlhs := heLp_le
    rw [hS_L2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at hlhs
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow] at hlhs
    have hsq1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((ENNReal.ofReal_le_ofReal_iff (by dsimp only [T]; positivity)).mp hlhs) 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (by positivity : 0 ≤ 4 * ∑' j, (γ (m + j)) ^ 2)] at hsq1
  have hmarkov : μ.real {ω | 1 ≤ (S_meas ω) ^ 2} ≤ 1 / 2 := by
    have hmeas_int : Integrable (fun ω ↦ (S_meas ω) ^ 2) μ :=
      (hS_L2.integrable_norm_pow (by norm_num)).congr
        (hS_ae_eq.mono fun ω hω ↦ by dsimp only; rw [← hω, Real.norm_eq_abs, sq_abs])
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (S_meas ω))
      hmeas_int 1
    rw [one_mul] at hmk; exact hmk.trans (hS_sq_int.trans hm_tail)
  let GoodS : Set Ω := {ω | -1 ≤ S_meas ω}
  have hGoodS_meas : MeasurableSet GoodS := measurableSet_le measurable_const hS_meas_sm.measurable
  have hGoodS_prob : (1 / 2 : ℝ) ≤ μ.real GoodS := by
    have hsub : {ω | (S_meas ω) ^ 2 < 1} ⊆ GoodS := fun ω hω ↦ by
      change (S_meas ω) ^ 2 < 1 at hω; change -1 ≤ S_meas ω; nlinarith
    have hcompl : {ω | (S_meas ω) ^ 2 < 1} = {ω | 1 ≤ (S_meas ω) ^ 2}ᶜ := by ext ω; simp
    have hmeas_ge : MeasurableSet {ω | 1 ≤ (S_meas ω) ^ 2} :=
      measurableSet_le measurable_const (hS_meas_sm.measurable.pow_const 2)
    have hprob_lt : 1 / 2 ≤ μ.real {ω | (S_meas ω) ^ 2 < 1} := by
      rw [hcompl, measureReal_compl hmeas_ge, probReal_univ]; linarith
    exact hprob_lt.trans (measureReal_mono hsub)
  let Sn : ℕ → Ω → ℝ := fun K τ ↦ ∑ j ∈ Finset.range K, (-2 * sign j τ * γ (m + j))
  have hSn_meas : ∀ K, Measurable (Sn K) := fun K ↦ Finset.measurable_sum _ fun j _ ↦
    (((hmd.stronglyMeasurable_succ j).mono (ℱ.le (j + 1))).measurable.const_mul (-2)).mul_const
      (γ (m + j))
  let B : Set Ω := GoodS ∩ ⋂ q : ℕ, ⋃ N : ℕ, ⋂ K ≥ N, {τ | |Sn K τ - S_meas τ| ≤ ((q : ℝ) + 1)⁻¹}
  have hB_meas : MeasurableSet B := hGoodS_meas.inter (MeasurableSet.iInter fun q ↦
    MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun K ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((hSn_meas K).sub hS_meas_sm.measurable).norm measurable_const)
  have hB_prob : (1 / 2 : ℝ) ≤ μ.real B := by
    have hae_B : ∀ᵐ τ ∂μ, τ ∈ GoodS → τ ∈ B := by
      filter_upwards [hS_ae, hS_ae_eq] with τ hτ_lim hτ_eq hτ_good
      refine ⟨hτ_good, Set.mem_iInter.mpr fun q ↦ ?_⟩
      have hconv : Tendsto (fun K ↦ Sn K τ) atTop (𝓝 (S_meas τ)) := by
        rw [← hτ_eq]; refine hτ_lim.congr fun K ↦ ?_
        rw [weightedNoiseSum_def]; exact Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [w, a]; rw [smul_eq_mul]; ring
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv ((q : ℝ) + 1)⁻¹ (by positivity)
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun K ↦ Set.mem_iInter.mpr fun hKN ↦ by
        simpa [Real.dist_eq] using (hN K hKN).le⟩
    exact hGoodS_prob.trans (ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono_ae (hae_B.mono fun _ h hG ↦ h hG)))
  let A : Set Ω := E m ∩ (shift m ⁻¹' B)
  have hA_meas : MeasurableSet A := (ℱ.le m _ (hE_meas m)).inter ((hshift_meas m) hB_meas)
  have hA_prob : μ A = (1 / 2 : ℝ≥0∞) ^ m * μ B := by
    rw [(Indep_iff _ _ μ).mp (hshift_indep m) (E m) (shift m ⁻¹' B) (hE_meas m) ⟨B, hB_meas, rfl⟩,
      hE_prob m, ← Measure.map_apply (hshift_meas m) hB_meas, hshift_map m]
  have hA_pos : 0 < μ.real A := by
    rw [Measure.real, hA_prob, ENNReal.toReal_mul, ENNReal.toReal_pow]
    have hB_pos : 0 < μ.real B := lt_of_lt_of_le (by norm_num) hB_prob
    change 0 < ((1 / 2 : ℝ≥0∞).toReal ^ m) * μ.real B
    norm_num; exact hB_pos
  refine ⟨A, hA_meas, hA_pos, fun ω ⟨hωE, hωB⟩ ↦ ⟨hE_sign m ω hωE, S_meas (shift m ω), hωB.1, ?_⟩⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hωB.2 q)
  refine ⟨N, fun K hKN ↦ ?_⟩
  have hsum_eq : ∑ j ∈ Finset.range K, (-2 * sign (m + j) ω * γ (m + j)) = Sn K (shift m ω) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hsign_shift m j ω]
  rw [hsum_eq, Real.dist_eq]
  exact (Set.mem_iInter.mp (Set.mem_iInter.mp hN K) hKN).trans_lt (by simpa [one_div] using hq)

end RademacherMartingaleAndTail

section MainTheorems

private lemma hilbertProjection_univ_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hne : (Set.univ : Set E).Nonempty) (hcomp : IsComplete (Set.univ : Set E))
    (hconv : Convex ℝ (Set.univ : Set E)) (v : E) :
    GameTheory.hilbertProjection Set.univ hne hcomp hconv v = v :=
  GameTheory.hilbertProjection_eq_self hne hcomp hconv (Set.mem_univ v)

private lemma sseg_planar_step {hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty}
    {hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}
    {hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}
    (γ : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : ℕ → Fin 2) :
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    planarToComplex (x (k + 1) ω) =
      ssegFactor 2 0 (signOfIdx (ω k)) (γ k) (γ k) * planarToComplex (x k ω) := by
  intro x
  rw [show x (k + 1) ω = x k ω - γ k • planarSampleOp 2 0 (ω k)
      (x k ω - γ k • planarSampleOp 2 0 (ω k) (x k ω)) by
    simp only [x, segIter_succ, segExtrap_eq, hilbertProjection_univ_eq]]
  exact planarToComplex_ssegStep 2 0 (ω k) (γ k) (γ k) (x k ω)

private lemma iseg_planar_step {hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty}
    {hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}
    {hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}
    (γ : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : ℕ → Fin 2 × Fin 2) :
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    planarToComplex (x (k + 1) ω) =
      isegFactor 2 0 (signOfIdx (ω k).1) (signOfIdx (ω k).2) (γ k) (γ k) *
        planarToComplex (x k ω) := by
  intro x
  rw [show x (k + 1) ω = x k ω - γ k • planarSampleOp 2 0 (ω k).2
      (x k ω - γ k • planarSampleOp 2 0 (ω k).1 (x k ω)) by
    simp only [x, segIter_succ, segExtrap_eq, hilbertProjection_univ_eq]]
  exact planarToComplex_isegStep 2 0 (ω k).1 (ω k).2 (γ k) (γ k) (x k ω)

private lemma planar_extrap_diff_bound {Ω : Type*}
    {hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty}
    {hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}
    {hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}
    {γ : ℕ → ℝ} (hγ₀ : ∀ k, 0 ≤ γ k) (iSeq iHatSeq : ℕ → Ω → Fin 2)
    (x0 : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : Ω) :
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ iSeq iHatSeq (fun _ ↦ x0)
    let xHat :=
      segExtrap Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ iSeq iHatSeq (fun _ ↦ x0)
    ‖planarToComplex (xHat k ω) - planarToComplex (x k ω)‖ ≤
      3 * γ k * ‖planarToComplex (x k ω)‖ := by
  intro x xHat
  have hxHat_eq : planarToComplex (xHat k ω) =
      (1 - (γ k : ℂ) *
          ((signOfIdx (iSeq k ω) * 2 : ℝ) + Complex.I * (1 + signOfIdx (iSeq k ω) * 0 : ℝ))) *
        planarToComplex (x k ω) := by
    rw [show xHat k ω = x k ω - γ k • planarSampleOp 2 0 (iSeq k ω) (x k ω) by
      simp only [xHat, x, segExtrap_eq, hilbertProjection_univ_eq]]
    exact planarToComplex_extrapStep 2 0 (iSeq k ω) (γ k) (x k ω)
  rw [hxHat_eq,
    show (1 - (γ k : ℂ) *
          ((signOfIdx (iSeq k ω) * 2 : ℝ) + Complex.I * (1 + signOfIdx (iSeq k ω) * 0 : ℝ))) *
        planarToComplex (x k ω) - planarToComplex (x k ω) =
      -((γ k : ℂ) * ((signOfIdx (iSeq k ω) * 2 : ℝ) + Complex.I)) * planarToComplex (x k ω) by
      simp only [mul_zero, add_zero, Complex.ofReal_one, mul_one]; ring]
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hγ₀ k)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hfac : ‖((signOfIdx (iSeq k ω) * 2 : ℝ) : ℂ) + Complex.I‖ ≤ 3 := by
    calc ‖((signOfIdx (iSeq k ω) * 2 : ℝ) : ℂ) + Complex.I‖
        ≤ ‖((signOfIdx (iSeq k ω) * 2 : ℝ) : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = 3 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_signOfIdx,
          Complex.norm_I]; norm_num
  nlinarith [hγ₀ k]

private lemma harmonic_steps_sq_summable {η : ℝ} :
    Summable (fun k : ℕ ↦ (η / ((k : ℝ) + 1)) ^ 2) := by
  have h2 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
    refine ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr one_lt_two)).congr
      fun k ↦ ?_
    push_cast; rw [one_div, ← Real.rpow_neg (by positivity)]
  refine (h2.mul_left (η ^ 2)).congr fun k ↦ ?_
  rw [div_pow, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, div_eq_mul_inv]

/-- **Unbounded-domain tightness, Part 1 (`S-SEG`)**: on the two-dimensional monotone counterexample
`(ρ, ν) = (2, 0)` (`X = Set.univ`, `F = rotJ`, `planarSampleOp 2 0`, `x0 ≠ 0`), if `S-SEG` is run
with square-summable step sizes `0 < γ k ≤ 1 / 16`, then almost surely `‖x k ω‖ → R_inf` for some
`R_inf > 0`. -/
theorem sseg_unbounded_tightness_norm_converges
    (hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) {γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ 1 / 16)
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2)) :
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    ∀ᵐ ω ∂iidBitMeasure, ∃ R_inf > 0, Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) := by
  intro x
  filter_upwards [ae_tendsto_weighted_sign_sum isMartingaleDifference_sseg_sign
    (fun k ω ↦ signOfIdx_sq (ω k)) hγ_sq] with ω hω
  obtain ⟨B_inf, hB_ne, _, hnorm⟩ := deterministic_complex_limit_of_bounds hx0
    (z := fun k ↦ planarToComplex (x k ω))
    (f := fun k ↦ ssegFactor 2 0 (signOfIdx (ω k)) (γ k) (γ k))
    (s := fun k ↦ signOfIdx (ω k))
    rfl (fun k ↦ sseg_planar_step γ x0 k ω) hγ_le
    (fun k ↦ norm_ssegFactor_two_zero_sub_one_le (signOfIdx_sq _) (hγ_pos k).le (hγ_le k))
    (fun k ↦ norm_clog_ssegFactor_two_zero_sub_le (signOfIdx_sq _) (hγ_pos k).le (hγ_le k))
    hγ_sq hω
  exact ⟨‖B_inf‖, norm_pos_iff.mpr hB_ne, hnorm.congr fun k ↦ norm_planarToComplex (x k ω)⟩

/-- **Unbounded-domain tightness, Part 1 (`I-SEG`)**: on the two-dimensional monotone counterexample
`(ρ, ν) = (2, 0)` (`X = Set.univ`, `F = rotJ`, `planarSampleOp 2 0`, `x0 ≠ 0`), if `I-SEG` is run
with square-summable step sizes `0 < γ k ≤ 1 / 16`, then almost surely `‖x k ω‖ → R_inf` for some
`R_inf > 0`. -/
theorem iseg_unbounded_tightness_norm_converges
    (hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) {γ : ℕ → ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ 1 / 16)
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2)) :
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    ∀ᵐ ω ∂iidBitPairMeasure, ∃ R_inf > 0, Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) := by
  intro x
  filter_upwards [ae_tendsto_weighted_sign_sum isMartingaleDifference_iseg_sign
    (fun k ω ↦ signOfIdx_sq (ω k).2) hγ_sq] with ω hω
  obtain ⟨B_inf, hB_ne, _, hnorm⟩ := deterministic_complex_limit_of_bounds hx0
    (z := fun k ↦ planarToComplex (x k ω))
    (f := fun k ↦ isegFactor 2 0 (signOfIdx (ω k).1) (signOfIdx (ω k).2) (γ k) (γ k))
    (s := fun k ↦ signOfIdx (ω k).2)
    rfl (fun k ↦ iseg_planar_step γ x0 k ω) hγ_le
    (fun k ↦ norm_isegFactor_two_zero_sub_one_le (signOfIdx_sq _) (signOfIdx_sq _)
      (hγ_pos k).le (hγ_le k))
    (fun k ↦ norm_clog_isegFactor_two_zero_sub_le (signOfIdx_sq _) (signOfIdx_sq _)
      (hγ_pos k).le (hγ_le k))
    hγ_sq hω
  exact ⟨‖B_inf‖, norm_pos_iff.mpr hB_ne, hnorm.congr fun k ↦ norm_planarToComplex (x k ω)⟩

/-- **Unbounded-domain tightness, Part 2 (`S-SEG`, Cesàro convergence)**: for `γ k = η / (k + 1)`
with `0 < η ≤ 1 / 16`, almost surely `‖x k ω‖ → R_inf > 0` and both `‖ergodicAvg x k ω‖` and
`‖ergodicAvg xHat k ω‖` converge to `R_inf / Real.sqrt (1 + η ^ 2)`. -/
theorem sseg_unbounded_tightness_harmonic_cesaro
    (hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16) :
    let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 1)
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    let xHat := segExtrap Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    ∀ᵐ ω ∂iidBitMeasure, ∃ R_inf > 0,
      Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) ∧
      Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ x j ω) k‖) atTop
        (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) ∧
      Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop
        (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) := by
  intro γ x xHat
  have hγ₀ : ∀ k, 0 ≤ γ k := fun _ ↦ by dsimp only [γ]; positivity
  have hγ₁ : ∀ k, γ k ≤ 1 / 16 := fun k ↦ by
    calc γ k ≤ η / 1 := div_le_div_of_nonneg_left hη_pos.le zero_lt_one (by linarith)
      _ ≤ 1 / 16 := by linarith
  filter_upwards [ae_tendsto_weighted_sign_sum isMartingaleDifference_sseg_sign
    (fun k ω ↦ signOfIdx_sq (ω k)) harmonic_steps_sq_summable] with ω hω
  obtain ⟨B_inf, hB_ne, hB_lim, _⟩ := deterministic_complex_limit_of_bounds hx0
    (z := fun k ↦ planarToComplex (x k ω))
    (f := fun k ↦ ssegFactor 2 0 (signOfIdx (ω k)) (γ k) (γ k))
    (s := fun k ↦ signOfIdx (ω k)) rfl (fun k ↦ sseg_planar_step γ x0 k ω) hγ₁
    (fun k ↦ norm_ssegFactor_two_zero_sub_one_le (signOfIdx_sq _) (hγ₀ k) (hγ₁ k))
    (fun k ↦ norm_clog_ssegFactor_two_zero_sub_le (signOfIdx_sq _) (hγ₀ k) (hγ₁ k))
    harmonic_steps_sq_summable hω
  obtain ⟨hR_pos, hnorm_z, hnorm_avg_z, hnorm_avg_zHat⟩ :=
    deterministic_harmonic_cesaro_of_complex_limit hη_pos hB_ne hB_lim
      (planar_extrap_diff_bound hγ₀ (fun k ω ↦ ω k) (fun k ω ↦ ω k) x0 · ω)
  refine ⟨‖B_inf‖, hR_pos, hnorm_z.congr (fun k ↦ norm_planarToComplex _),
    hnorm_avg_z.congr (fun k ↦ ?_), hnorm_avg_zHat.congr (fun k ↦ ?_)⟩
  · rw [← norm_planarToComplex (ergodicAvg (fun j ↦ x j ω) k), ergodicAvg_def, map_smul, map_sum]
  · rw [← norm_planarToComplex (ergodicAvg (fun j ↦ xHat j ω) k), ergodicAvg_def, map_smul,
      map_sum]

/-- **Unbounded-domain tightness, Part 2 (`I-SEG`, Cesàro convergence)**: for `γ k = η / (k + 1)`
with `0 < η ≤ 1 / 16`, almost surely `‖x k ω‖ → R_inf > 0` and both `‖ergodicAvg x k ω‖` and
`‖ergodicAvg xHat k ω‖` converge to `R_inf / Real.sqrt (1 + η ^ 2)`. -/
theorem iseg_unbounded_tightness_harmonic_cesaro
    (hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16) :
    let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 1)
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    let xHat := segExtrap Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    ∀ᵐ ω ∂iidBitPairMeasure, ∃ R_inf > 0,
      Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) ∧
      Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ x j ω) k‖) atTop
        (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) ∧
      Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop
        (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) := by
  intro γ x xHat
  have hγ₀ : ∀ k, 0 ≤ γ k := fun _ ↦ by dsimp only [γ]; positivity
  have hγ₁ : ∀ k, γ k ≤ 1 / 16 := fun k ↦ by
    calc γ k ≤ η / 1 := div_le_div_of_nonneg_left hη_pos.le zero_lt_one (by linarith)
      _ ≤ 1 / 16 := by linarith
  filter_upwards [ae_tendsto_weighted_sign_sum isMartingaleDifference_iseg_sign
    (fun k ω ↦ signOfIdx_sq (ω k).2) harmonic_steps_sq_summable] with ω hω
  obtain ⟨B_inf, hB_ne, hB_lim, _⟩ := deterministic_complex_limit_of_bounds hx0
    (z := fun k ↦ planarToComplex (x k ω))
    (f := fun k ↦ isegFactor 2 0 (signOfIdx (ω k).1) (signOfIdx (ω k).2) (γ k) (γ k))
    (s := fun k ↦ signOfIdx (ω k).2) rfl (fun k ↦ iseg_planar_step γ x0 k ω) hγ₁
    (fun k ↦ norm_isegFactor_two_zero_sub_one_le (signOfIdx_sq _) (signOfIdx_sq _)
      (hγ₀ k) (hγ₁ k))
    (fun k ↦ norm_clog_isegFactor_two_zero_sub_le (signOfIdx_sq _) (signOfIdx_sq _)
      (hγ₀ k) (hγ₁ k))
    harmonic_steps_sq_summable hω
  obtain ⟨hR_pos, hnorm_z, hnorm_avg_z, hnorm_avg_zHat⟩ :=
    deterministic_harmonic_cesaro_of_complex_limit hη_pos hB_ne hB_lim
      (planar_extrap_diff_bound hγ₀ (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) x0 · ω)
  refine ⟨‖B_inf‖, hR_pos, hnorm_z.congr (fun k ↦ norm_planarToComplex _),
    hnorm_avg_z.congr (fun k ↦ ?_), hnorm_avg_zHat.congr (fun k ↦ ?_)⟩
  · rw [← norm_planarToComplex (ergodicAvg (fun j ↦ x j ω) k), ergodicAvg_def, map_smul, map_sum]
  · rw [← norm_planarToComplex (ergodicAvg (fun j ↦ xHat j ω) k), ergodicAvg_def, map_smul,
      map_sum]

private lemma log_limit_lower_bound_of_prefix_tail {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0)
    {z f : ℕ → ℂ} {s γ : ℕ → ℝ} (hz0 : z 0 = planarToComplex x0)
    (hstep : ∀ k, z (k + 1) = f k * z k) (hf_ne : ∀ k, f k ≠ 0)
    (hlog_norm : ∀ k, |Real.log ‖f k‖ + 2 * s k * γ k| ≤ 25 * (γ k) ^ 2)
    (hγ_sq : Summable (fun k ↦ (γ k) ^ 2))
    {m : ℕ} (hm_sign : ∀ j < m, s j = -1) {L_tail : ℝ} (hL_ge : -1 ≤ L_tail)
    (hL_lim : Tendsto (fun K ↦ ∑ j ∈ Finset.range K, (-2 * s (m + j) * γ (m + j)))
      atTop (𝓝 L_tail))
    {R_inf : ℝ} (hR_pos : 0 < R_inf) (hR_lim : Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 R_inf)) :
    Real.log ‖x0‖ + 2 * ∑ j ∈ Finset.range m, γ j - 50 * ∑' k, (γ k) ^ 2 - 1 ≤ Real.log R_inf := by
  have hz_prod : ∀ N, z N = (∏ k ∈ Finset.range N, f k) * z 0 := fun N ↦ by
    induction N with | zero => simp | succ k ih => rw [hstep k, ih, Finset.prod_range_succ]; ring
  have hlog_z : ∀ K : ℕ, Real.log ‖z (m + K)‖ = Real.log ‖x0‖ +
      ∑ j ∈ Finset.range m, Real.log ‖f j‖ + ∑ j ∈ Finset.range K, Real.log ‖f (m + j)‖ :=
    fun K ↦ by
      have hprod_ne : ∏ k ∈ Finset.range (m + K), ‖f k‖ ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ norm_ne_zero_iff.mpr (hf_ne k)
      rw [hz_prod (m + K), norm_mul, norm_prod, hz0, norm_planarToComplex,
        Real.log_mul hprod_ne (norm_pos_iff.mpr hx0).ne',
        Real.log_prod (fun k _ ↦ norm_ne_zero_iff.mpr (hf_ne k)), Finset.sum_range_add]
      ring
  have hpref : 2 * ∑ j ∈ Finset.range m, γ j - 25 * ∑' k, (γ k) ^ 2 ≤
      ∑ j ∈ Finset.range m, Real.log ‖f j‖ := by
    have hsum1 : ∑ j ∈ Finset.range m, (2 * γ j - 25 * (γ j) ^ 2) ≤
        ∑ j ∈ Finset.range m, Real.log ‖f j‖ :=
      Finset.sum_le_sum fun j hj ↦ by
        have hb := (abs_le.mp (hlog_norm j)).1
        rw [hm_sign j (Finset.mem_range.mp hj)] at hb; linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    linarith [hγ_sq.sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _]
  have htail_pt : ∀ K : ℕ,
      ∑ j ∈ Finset.range K, (-2 * s (m + j) * γ (m + j)) - 25 * ∑' k, (γ k) ^ 2 ≤
        ∑ j ∈ Finset.range K, Real.log ‖f (m + j)‖ := fun K ↦ by
    have hsum1 : ∑ j ∈ Finset.range K, (-2 * s (m + j) * γ (m + j) - 25 * (γ (m + j)) ^ 2) ≤
        ∑ j ∈ Finset.range K, Real.log ‖f (m + j)‖ :=
      Finset.sum_le_sum fun j (_ : j ∈ Finset.range K) ↦ by
        linarith [(abs_le.mp (hlog_norm (m + j))).1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum1
    have hico : ∑ j ∈ Finset.range K, (γ (m + j)) ^ 2 = ∑ k ∈ Finset.Ico m (m + K), (γ k) ^ 2 := by
      rw [Finset.sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel_left]
    linarith [hico ▸ hγ_sq.sum_le_tsum (Finset.Ico m (m + K)) fun _ _ ↦ sq_nonneg _]
  have hpt : ∀ K : ℕ, Real.log ‖x0‖ + 2 * ∑ j ∈ Finset.range m, γ j - 50 * ∑' k, (γ k) ^ 2 +
      ∑ j ∈ Finset.range K, (-2 * s (m + j) * γ (m + j)) ≤ Real.log ‖z (m + K)‖ := fun K ↦ by
    rw [hlog_z K]; linarith [hpref, htail_pt K]
  have hlog_rhs : Tendsto (fun K : ℕ ↦ Real.log ‖z (m + K)‖) atTop (𝓝 (Real.log R_inf)) :=
    (Real.continuousAt_log hR_pos.ne').tendsto.comp
      (((tendsto_add_atTop_iff_nat m).mpr hR_lim).congr fun K ↦ by rw [add_comm])
  linarith [le_of_tendsto_of_tendsto (tendsto_const_nhds.add hL_lim) hlog_rhs
    (Eventually.of_forall hpt)]

private lemma exists_large_m_for_tail (η target_log : ℝ) (hη : 0 < η) (C_const : ℝ) :
    ∃ m : ℕ, 4 * ∑' j, (η / (((m + j : ℕ) : ℝ) + 1)) ^ 2 ≤ 1 / 2 ∧
      target_log < C_const + 2 * (η * ((harmonic m : ℚ) : ℝ)) := by
  let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 1)
  have htail_zero : Tendsto (fun m ↦ 4 * ∑' j, (γ (m + j)) ^ 2) atTop (𝓝 0) := by
    have ht := (tendsto_sum_nat_add (fun k ↦ (γ k) ^ 2)).const_mul 4
    rw [mul_zero] at ht
    exact ht.congr fun m ↦ by congr 1; exact tsum_congr fun j ↦ by rw [add_comm m j]
  have hdiv : Tendsto (fun m : ℕ ↦ C_const + 2 * (η * ((harmonic m : ℚ) : ℝ))) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_harmonic_atTop.const_mul_atTop hη).const_mul_atTop two_pos)
  obtain ⟨m, hm1, hm2⟩ :=
    ((htail_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hdiv.eventually_gt_atTop target_log)).exists
  exact ⟨m, by simpa [γ, Nat.cast_add] using hm1, hm2⟩

private lemma measureReal_inter_ae_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A Good : Set Ω} (hA : 0 < μ.real A) (hGood : ∀ᵐ ω ∂μ, ω ∈ Good) :
    0 < μ.real (A ∩ Good) := by
  have hle : μ A ≤ μ (A ∩ Good) := by
    calc μ A ≤ μ ((A ∩ Good) ∪ Goodᶜ) :=
          measure_mono fun ω hω ↦ by by_cases h : ω ∈ Good <;> simp [hω, h]
      _ ≤ μ (A ∩ Good) + μ Goodᶜ := measure_union_le _ _
      _ = μ (A ∩ Good) := by
          rw [show Goodᶜ = {a | a ∉ Good} from rfl, ae_iff.mp hGood, add_zero]
  exact hA.trans_le (ENNReal.toReal_mono (measure_ne_top μ _) hle)

private lemma ballGap_univ_rotJ {D : ℝ} (hD : 0 ≤ D) (v : EuclideanSpace ℝ (Fin 2)) :
    ballGap Set.univ rotJ 0 D v = D * ‖v‖ := by
  rw [ballGap_def, restrictedGap_def, Set.univ_inter, rotJ_restrictedGap_closedBall D hD v]

private lemma planar_law_and_gap_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty}
    {hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}
    {hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))}
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16)
    {iSeq iHatSeq : ℕ → Ω → Fin 2} {f : ℕ → Ω → ℂ} {sign : ℕ → Ω → ℝ}
    (hstep : ∀ (k : ℕ) (ω : Ω),
      let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 1)
      let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
        iSeq iHatSeq (fun _ ↦ x0)
      planarToComplex (x (k + 1) ω) = f k ω * planarToComplex (x k ω))
    (hf_norm : ∀ (k : ℕ) (ω : Ω), ‖f k ω - 1‖ ≤ 4 * (η / ((k : ℝ) + 1)))
    (hlog : ∀ (k : ℕ) (ω : Ω),
      ‖Complex.log (f k ω) + Complex.I * ((η / ((k : ℝ) + 1) : ℝ) : ℂ) -
        ((-2 * sign k ω * (η / ((k : ℝ) + 1)) : ℝ) : ℂ)‖ ≤ 25 * (η / ((k : ℝ) + 1)) ^ 2)
    (hmd : IsMartingaleDifference sign ℱ μ) (hsq : ∀ k ω, (sign k ω) ^ 2 = 1)
    {shift : ℕ → Ω → Ω} (hshift_meas : ∀ m, Measurable (shift m))
    (hshift_map : ∀ m, μ.map (shift m) = μ)
    (hshift_indep : ∀ m,
      ProbabilityTheory.Indep (ℱ m) (MeasurableSpace.comap (shift m) inferInstance) μ)
    (hsign_shift : ∀ m j ω, sign (m + j) ω = sign j (shift m ω))
    {E : ℕ → Set Ω} (hE_meas : ∀ m, MeasurableSet[ℱ m] (E m))
    (hE_prob : ∀ m, μ (E m) = (1 / 2 : ℝ≥0∞) ^ m)
    (hE_sign : ∀ m ω, ω ∈ E m → ∀ j < m, sign j ω = -1)
    (hces :
      let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 1)
      let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
        iSeq iHatSeq (fun _ ↦ x0)
      let xHat := segExtrap Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
        iSeq iHatSeq (fun _ ↦ x0)
      ∀ᵐ ω ∂μ, ∃ R_inf > 0, Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ x j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2)))) :
    let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 1)
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ iSeq iHatSeq (fun _ ↦ x0)
    let xHat :=
      segExtrap Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ iSeq iHatSeq (fun _ ↦ x0)
    (∀ M : ℝ, 0 < μ.real
      {ω | ∃ R_inf > 0, Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) ∧ M < R_inf}) ∧
    (∀ D > 0, ∀ M : ℝ,
      0 < μ.real
        {ω | ∃ l, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ x j ω) k))
          atTop (𝓝 l) ∧ M < l} ∧
      0 < μ.real {ω | ∃ l,
          Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k))
            atTop (𝓝 l) ∧ M < l}) := by
  intro γ x xHat
  have hγ₁ : ∀ k, γ k ≤ 1 / 16 := fun k ↦ by
    calc γ k ≤ η / 1 := div_le_div_of_nonneg_left hη_pos.le zero_lt_one (by linarith)
      _ ≤ 1 / 16 := by linarith
  have hlaw : ∀ K : ℝ, 0 < μ.real
      {ω | ∃ R_inf > 0, Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ x j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) ∧ K < R_inf} := fun K ↦ by
    let K' : ℝ := max K 1
    have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    let C_const : ℝ := Real.log ‖x0‖ - 50 * ∑' k, (γ k) ^ 2 - 1
    obtain ⟨m, hm_tail, hm_log⟩ := exists_large_m_for_tail η (Real.log K') hη_pos C_const
    obtain ⟨A, _, hA_pos, hA_prop⟩ := exists_prefix_inter_tail_pos hmd hsq hshift_meas hshift_map
      hshift_indep hsign_shift hE_meas hE_prob hE_sign harmonic_steps_sq_summable m hm_tail
    have hgood_mem : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ R_inf > 0, Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ x j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ xHat j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2)))} := hces
    refine (measureReal_inter_ae_pos hA_pos hgood_mem).trans_le
      (measureReal_mono fun ω ⟨hωA, R_inf, hR_pos, hx_lim, havg, havgH⟩ ↦ ?_)
    obtain ⟨hm_sign, L_tail, hL_ge, hL_lim⟩ := hA_prop ω hωA
    have hlog_R := log_limit_lower_bound_of_prefix_tail hx0
      (z := fun k ↦ planarToComplex (x k ω))
      (f := fun k ↦ f k ω) (s := fun k ↦ sign k ω) rfl (fun k ↦ hstep k ω)
      (fun k hk ↦ by
        have h1 : (1 : ℝ) ≤ 4 * γ k := by simpa [hk] using hf_norm k ω
        linarith [hγ₁ k])
      (fun k ↦ abs_log_norm_sub_linear_le (hlog k ω))
      harmonic_steps_sq_summable hm_sign hL_ge hL_lim hR_pos
      (hx_lim.congr fun k ↦ (norm_planarToComplex _).symm)
    have hsum_eq : ∑ j ∈ Finset.range m, γ j = η * ((harmonic m : ℚ) : ℝ) := by
      rw [harmonic_real_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [γ]; ring
    rw [hsum_eq] at hlog_R
    have hK'_lt : K' < R_inf := (Real.log_lt_log_iff hK'_pos hR_pos).mp
      (by dsimp only [C_const] at hm_log; linarith)
    exact ⟨R_inf, hR_pos, hx_lim, havg, havgH, lt_of_le_of_lt (le_max_left K 1) hK'_lt⟩
  refine ⟨fun M ↦ (hlaw M).trans_le (measureReal_mono ?_), fun D hD M ↦ ⟨?_, ?_⟩⟩
  · rintro ω ⟨R_inf, hR_pos, hx_lim, -, -, hM⟩; exact ⟨R_inf, hR_pos, hx_lim, hM⟩
  · let K : ℝ := (Real.sqrt (1 + η ^ 2) / D) * M
    refine (hlaw K).trans_le (measureReal_mono fun ω ⟨R_inf, hR_pos, _, havg, _, hK⟩ ↦
      ⟨D * (R_inf / Real.sqrt (1 + η ^ 2)),
        (havg.const_mul D).congr fun k ↦ (ballGap_univ_rotJ hD.le _).symm, ?_⟩)
    have hsqrt : 0 < Real.sqrt (1 + η ^ 2) := by positivity
    calc M = D * (K / Real.sqrt (1 + η ^ 2)) := by dsimp only [K]; field_simp
      _ < D * (R_inf / Real.sqrt (1 + η ^ 2)) := by gcongr
  · let K : ℝ := (Real.sqrt (1 + η ^ 2) / D) * M
    refine (hlaw K).trans_le (measureReal_mono fun ω ⟨R_inf, hR_pos, _, _, havgH, hK⟩ ↦
      ⟨D * (R_inf / Real.sqrt (1 + η ^ 2)),
        (havgH.const_mul D).congr fun k ↦ (ballGap_univ_rotJ hD.le _).symm, ?_⟩)
    have hsqrt : 0 < Real.sqrt (1 + η ^ 2) := by positivity
    calc M = D * (K / Real.sqrt (1 + η ^ 2)) := by dsimp only [K]; field_simp
      _ < D * (R_inf / Real.sqrt (1 + η ^ 2)) := by gcongr

/-- **Unbounded law and positive tail probabilities (`S-SEG`)**: for `γ k = η / (k + 1)` with
`0 < η ≤ 1 / 16` on the `(2, 0)` counterexample (`x0 ≠ 0`), the limiting modulus `R_inf` has an
unbounded law, and for every `D > 0` and `M : ℝ`, both `ergodicAvg x` and `ergodicAvg xHat` have
`ballGap Set.univ rotJ 0 D` converging to a limit `> M` with strictly positive probability. -/
theorem sseg_unbounded_tightness_law_and_gap_tail
    (hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16) :
    let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 1)
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    let xHat := segExtrap Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
    (∀ M : ℝ, 0 < iidBitMeasure.real
      {ω | ∃ R_inf > 0, Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) ∧ M < R_inf}) ∧
    (∀ D > 0, ∀ M : ℝ,
      0 < iidBitMeasure.real
        {ω | ∃ l, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ x j ω) k))
          atTop (𝓝 l) ∧ M < l} ∧
      0 < iidBitMeasure.real
        {ω | ∃ l, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k))
          atTop (𝓝 l) ∧ M < l}) := by
  have hγ₀ : ∀ k : ℕ, 0 ≤ η / ((k : ℝ) + 1) := fun _ ↦ by positivity
  have hγ₁ : ∀ k : ℕ, η / ((k : ℝ) + 1) ≤ 1 / 16 := fun k ↦ by
    calc η / ((k : ℝ) + 1) ≤ η / 1 :=
          div_le_div_of_nonneg_left hη_pos.le zero_lt_one (by linarith)
      _ ≤ 1 / 16 := by linarith
  have hE_meas : ∀ n, MeasurableSet[iidBitFiltration n] {ω : ℕ → Fin 2 | ∀ j < n, ω j = 1} :=
    fun n ↦ by
      rw [show {ω : ℕ → Fin 2 | ∀ j < n, ω j = 1} = ⋂ j : Fin n, (fun ω ↦ ω j.1) ⁻¹' {1} by
        ext ω; simp [Fin.forall_iff]]
      exact MeasurableSet.iInter fun j ↦
        (measurable_iidBitFiltration_of_lt j.2) MeasurableSet.of_discrete
  exact planar_law_and_gap_tail hx0 hη_pos hη_le
    (fun k ω ↦ sseg_planar_step (fun k : ℕ ↦ η / ((k : ℝ) + 1)) x0 k ω)
    (fun k ω ↦ norm_ssegFactor_two_zero_sub_one_le (signOfIdx_sq (ω k)) (hγ₀ k) (hγ₁ k))
    (fun k ω ↦ norm_clog_ssegFactor_two_zero_sub_le (signOfIdx_sq (ω k)) (hγ₀ k) (hγ₁ k))
    isMartingaleDifference_sseg_sign (fun k ω ↦ signOfIdx_sq (ω k))
    (fun m ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (m + j))
    map_shift_iidBitMeasure indep_iidBitFiltration_shift (fun _ _ _ ↦ rfl)
    hE_meas (fun n ↦ iidBitMeasure_prefix_eq n 1) (fun _ _ hω j hj ↦ by simp [hω j hj])
    (sseg_unbounded_tightness_harmonic_cesaro hne hcomp hconv hx0 hη_pos hη_le)

/-- **Unbounded law and positive tail probabilities (`I-SEG`)**: for `γ k = η / (k + 1)` with
`0 < η ≤ 1 / 16` on the `(2, 0)` counterexample (`x0 ≠ 0`), the limiting modulus `R_inf` has an
unbounded law, and for every `D > 0` and `M : ℝ`, both `ergodicAvg x` and `ergodicAvg xHat` have
`ballGap Set.univ rotJ 0 D` converging to a limit `> M` with strictly positive probability. -/
theorem iseg_unbounded_tightness_law_and_gap_tail
    (hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16) :
    let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 1)
    let x := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    let xHat := segExtrap Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
      (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
    (∀ M : ℝ, 0 < iidBitPairMeasure.real
      {ω | ∃ R_inf > 0, Tendsto (fun k ↦ ‖x k ω‖) atTop (𝓝 R_inf) ∧ M < R_inf}) ∧
    (∀ D > 0, ∀ M : ℝ,
      0 < iidBitPairMeasure.real
        {ω | ∃ l, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ x j ω) k))
          atTop (𝓝 l) ∧ M < l} ∧
      0 < iidBitPairMeasure.real
        {ω | ∃ l, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ xHat j ω) k))
          atTop (𝓝 l) ∧ M < l}) := by
  have hγ₀ : ∀ k : ℕ, 0 ≤ η / ((k : ℝ) + 1) := fun _ ↦ by positivity
  have hγ₁ : ∀ k : ℕ, η / ((k : ℝ) + 1) ≤ 1 / 16 := fun k ↦ by
    calc η / ((k : ℝ) + 1) ≤ η / 1 :=
          div_le_div_of_nonneg_left hη_pos.le zero_lt_one (by linarith)
      _ ≤ 1 / 16 := by linarith
  have hE_meas : ∀ n, MeasurableSet[iidBitPairFiltration n]
      {ω : ℕ → Fin 2 × Fin 2 | ∀ j < n, (ω j).2 = 1} := fun n ↦ by
    rw [show {ω : ℕ → Fin 2 × Fin 2 | ∀ j < n, (ω j).2 = 1} =
        ⋂ j : Fin n, (fun ω ↦ (ω j.1).2) ⁻¹' {1} by ext ω; simp [Fin.forall_iff]]
    exact MeasurableSet.iInter fun j ↦
      (measurable_snd_iidBitPairFiltration_of_lt j.2) MeasurableSet.of_discrete
  exact planar_law_and_gap_tail hx0 hη_pos hη_le
    (fun k ω ↦ iseg_planar_step (fun k : ℕ ↦ η / ((k : ℝ) + 1)) x0 k ω)
    (fun k ω ↦ norm_isegFactor_two_zero_sub_one_le (signOfIdx_sq (ω k).1) (signOfIdx_sq (ω k).2)
      (hγ₀ k) (hγ₁ k))
    (fun k ω ↦ norm_clog_isegFactor_two_zero_sub_le (signOfIdx_sq (ω k).1) (signOfIdx_sq (ω k).2)
      (hγ₀ k) (hγ₁ k))
    isMartingaleDifference_iseg_sign (fun k ω ↦ signOfIdx_sq (ω k).2)
    (fun m ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (m + j))
    map_shift_iidBitPairMeasure indep_iidBitPairFiltration_shift (fun _ _ _ ↦ rfl)
    hE_meas (fun n ↦ iidBitPairMeasure_snd_prefix_eq n 1) (fun _ _ hω j hj ↦ by simp [hω j hj])
    (iseg_unbounded_tightness_harmonic_cesaro hne hcomp hconv hx0 hη_pos hη_le)

/-- Tightness of unbounded-domain high-probability SEG guarantees for both `S-SEG`
(`iidBitMeasure`) and `I-SEG` (`iidBitPairMeasure`) on the `(ρ, ν) = (2, 0)` planar
counterexample (`X = Set.univ`, `F = rotJ`, `planarSampleOp 2 0`, `x0 ≠ 0`). -/
theorem unbounded_gap_high_probability_tightness
    (hne : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hcomp : IsComplete (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
    {x0 : EuclideanSpace ℝ (Fin 2)} (hx0 : x0 ≠ 0) :
    (∀ {γ : ℕ → ℝ}, (∀ k, 0 < γ k) → (∀ k, γ k ≤ 1 / 16) → Summable (fun k ↦ (γ k) ^ 2) →
      (∀ᵐ ω ∂iidBitMeasure, ∃ R_inf > 0,
        Tendsto (fun k ↦ ‖segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
          (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0) k ω‖) atTop (𝓝 R_inf)) ∧
      (∀ᵐ ω ∂iidBitPairMeasure, ∃ R_inf > 0,
        Tendsto (fun k ↦ ‖segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
          (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0) k ω‖) atTop (𝓝 R_inf))) ∧
    (∀ {η : ℝ}, 0 < η → η ≤ 1 / 16 →
      let γ : ℕ → ℝ := fun k ↦ η / ((k : ℝ) + 1)
      let xS := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
        (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
      let xHatS := segExtrap Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
        (fun k ω ↦ ω k) (fun k ω ↦ ω k) (fun _ ↦ x0)
      let xI := segIter Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
        (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
      let xHatI := segExtrap Set.univ hne hcomp hconv (planarSampleOp 2 0) γ γ
        (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) (fun _ ↦ x0)
      (∀ᵐ ω ∂iidBitMeasure, ∃ R_inf > 0, Tendsto (fun k ↦ ‖xS k ω‖) atTop (𝓝 R_inf) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ xS j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ xHatS j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2)))) ∧
      (∀ᵐ ω ∂iidBitPairMeasure, ∃ R_inf > 0, Tendsto (fun k ↦ ‖xI k ω‖) atTop (𝓝 R_inf) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ xI j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2))) ∧
        Tendsto (fun k ↦ ‖ergodicAvg (fun j ↦ xHatI j ω) k‖) atTop
          (𝓝 (R_inf / Real.sqrt (1 + η ^ 2)))) ∧
      (∀ M : ℝ,
        0 < iidBitMeasure.real
          {ω | ∃ R_inf > 0, Tendsto (fun k ↦ ‖xS k ω‖) atTop (𝓝 R_inf) ∧ M < R_inf} ∧
        0 < iidBitPairMeasure.real
          {ω | ∃ R_inf > 0, Tendsto (fun k ↦ ‖xI k ω‖) atTop (𝓝 R_inf) ∧ M < R_inf}) ∧
      (∀ D > 0, ∀ M : ℝ,
        0 < iidBitMeasure.real
          {ω | ∃ l, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ xS j ω) k))
            atTop (𝓝 l) ∧ M < l} ∧
        0 < iidBitMeasure.real
          {ω | ∃ l, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ xHatS j ω) k))
            atTop (𝓝 l) ∧ M < l} ∧
        0 < iidBitPairMeasure.real
          {ω | ∃ l, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ xI j ω) k))
            atTop (𝓝 l) ∧ M < l} ∧
        0 < iidBitPairMeasure.real
          {ω | ∃ l, Tendsto (fun k ↦ ballGap Set.univ rotJ 0 D (ergodicAvg (fun j ↦ xHatI j ω) k))
            atTop (𝓝 l) ∧ M < l})) := by
  refine ⟨fun hγ₀ hγ₁ hγ_sq ↦
    ⟨sseg_unbounded_tightness_norm_converges hne hcomp hconv hx0 hγ₀ hγ₁ hγ_sq,
      iseg_unbounded_tightness_norm_converges hne hcomp hconv hx0 hγ₀ hγ₁ hγ_sq⟩,
    fun hη₀ hη₁ ↦ ?_⟩
  obtain ⟨hS_law, hS_gap⟩ := sseg_unbounded_tightness_law_and_gap_tail hne hcomp hconv hx0 hη₀ hη₁
  obtain ⟨hI_law, hI_gap⟩ := iseg_unbounded_tightness_law_and_gap_tail hne hcomp hconv hx0 hη₀ hη₁
  exact ⟨sseg_unbounded_tightness_harmonic_cesaro hne hcomp hconv hx0 hη₀ hη₁,
    iseg_unbounded_tightness_harmonic_cesaro hne hcomp hconv hx0 hη₀ hη₁,
    fun M ↦ ⟨hS_law M, hI_law M⟩,
    fun D hD M ↦ ⟨(hS_gap D hD M).1, (hS_gap D hD M).2, (hI_gap D hD M).1, (hI_gap D hD M).2⟩⟩

end MainTheorems

end Papers.arxiv_2608_06182

end
