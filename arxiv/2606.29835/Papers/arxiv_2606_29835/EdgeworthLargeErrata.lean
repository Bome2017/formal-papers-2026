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

public import Papers.arxiv_2606_29835.EdgeworthExpansion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Real.Basic
import TauCeti.Probability.Distributions.DiscreteGaussian.Moments

/-!
# Edgeworth Upper-Threshold Counterexamples (`c sqrt(log m) > pi B_m`)

This module formalizes compiling counterexamples on genuine discrete Gaussian carriers for the
omitted $c\sqrt{\log m} \le \pi B_m$ guard in Item 3 of `README.md#formalization-notes` for Su, Su,
and Wang (*A
Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial Census*,
`arXiv:2606.29835v1`):

- `erratum_large_c_lemma_omega4`: at $m = 2$, $\sigma = 1/10$, $c = 10\pi B_2 / \sqrt{\log 2}$,
  both $0 \le c$ and $U^2(c) < 1$ hold while $c\sqrt{\log 2} = 10\pi B_2 > \pi B_2$, reversing
  `lemma: omega4`.
- `erratum_large_c_thm_edgeworth_bound`: under the same valid parameters,
  `edgeworthBound 2 (1/10) c` strictly underestimates `edgeworthRemainder 2 (1/10) 0` and
  $\sup_y R_2(y)$, violating `eqn:edgeworth_bound`.

## Main declarations

- `Papers.arxiv_2606_29835.erratum_large_c_lemma_omega4`
- `Papers.arxiv_2606_29835.erratum_large_c_thm_edgeworth_bound`

## Source correspondence

- `arxiv_sections/06_theory.tex` (`thm:edgeworth`, `eqn:edgeworth_bound`) and
  `arxiv_sections/08_appendix.tex` (`lemma: omega4`).

## Formalization Notes

See `README.md#formalization-notes` Item 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29835

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Topology

/-! ### Discrete Gaussian, remainder, and moment-ratio helpers at $\sigma = 1/10$ -/

section Helpers

private lemma edgeworthRemainder_bddAbove_large {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    BddAbove (Set.range fun k : ℤ ↦ edgeworthRemainder m σ ((k : ℝ) / stdScale m σ)) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  let B : ℝ := stdScale m σ
  have hB : 0 < B := stdScale_pos hm hσ
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlam : 0 ≤ cumulantRatio 4 σ := (cumulantRatio_four_pos hσ).le
  have hsqrt2pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hexp3 : ∀ u : ℝ, 0 ≤ u → 1 + u + u ^ 2 / 2 ≤ Real.exp u := fun u hu ↦ by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    exact h
  refine ⟨1 + (1 / B) * (1 + cumulantRatio 4 σ / 24 * 23), ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  let y : ℝ := (k : ℝ) / B
  have h01 : Real.exp (-y ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg y])
  have h2_le : y ^ 2 * Real.exp (-y ^ 2 / 2) ≤ 2 := by
    have hmul : y ^ 2 / 2 ≤ Real.exp (y ^ 2 / 2) := by
      linarith [hexp3 (y ^ 2 / 2) (by positivity), sq_nonneg (y ^ 2 / 2)]
    rw [show -y ^ 2 / 2 = -(y ^ 2 / 2) by ring, Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have h4_le : y ^ 4 * Real.exp (-y ^ 2 / 2) ≤ 8 := by
    have hmul : y ^ 4 / 8 ≤ Real.exp (y ^ 2 / 2) := by
      have : (y ^ 2 / 2) ^ 2 / 2 = y ^ 4 / 8 := by ring
      linarith [hexp3 (y ^ 2 / 2) (by positivity), sq_nonneg y]
    rw [show -y ^ 2 / 2 = -(y ^ 2 / 2) by ring, Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have hpoly_le : |Real.exp (-y ^ 2 / 2) * (3 - 6 * y ^ 2 + y ^ 4)| ≤ 23 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : |3 - 6 * y ^ 2 + y ^ 4| ≤ 3 + 6 * y ^ 2 + y ^ 4 :=
      (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg (sq_nonneg y)]))
        (by rw [abs_of_nonneg (by positivity : 0 ≤ y ^ 4)]))
    have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-y ^ 2 / 2)).le
    have hexp_poly : Real.exp (-y ^ 2 / 2) * (3 + 6 * y ^ 2 + y ^ 4) =
        3 * Real.exp (-y ^ 2 / 2) + 6 * (y ^ 2 * Real.exp (-y ^ 2 / 2)) +
          y ^ 4 * Real.exp (-y ^ 2 / 2) := by ring
    linarith
  have hterm : |(1 / B) * (Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
      (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4))| ≤
      (1 / B) * (1 + cumulantRatio 4 σ / 24 * 23) := by
    rw [show (1 / B) * (Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
        (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4)) =
      (1 / B) * (1 / Real.sqrt (2 * Real.pi)) *
        (Real.exp (-y ^ 2 / 2) + cumulantRatio 4 σ / (24 * (m : ℝ)) *
          (Real.exp (-y ^ 2 / 2) * (3 - 6 * y ^ 2 + y ^ 4))) by ring,
      abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / B),
      abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi))]
    have hpi1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hsqrt2pi (by positivity)
    have hmul_le : |cumulantRatio 4 σ / (24 * (m : ℝ)) *
        (Real.exp (-y ^ 2 / 2) * (3 - 6 * y ^ 2 + y ^ 4))| ≤ cumulantRatio 4 σ / 24 * 23 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (div_le_div_of_nonneg_left hlam (by norm_num) (by linarith)) hpoly_le
        (abs_nonneg _) (by positivity)
    have hsum_le : |Real.exp (-y ^ 2 / 2) + cumulantRatio 4 σ / (24 * (m : ℝ)) *
        (Real.exp (-y ^ 2 / 2) * (3 - 6 * y ^ 2 + y ^ 4))| ≤
        1 + cumulantRatio 4 σ / 24 * 23 :=
      (abs_add_le _ _).trans (by rw [abs_of_pos (Real.exp_pos _)]; linarith)
    calc (1 / B) * (1 / Real.sqrt (2 * Real.pi)) * _ ≤ (1 / B) * 1 *
          (1 + cumulantRatio 4 σ / 24 * 23) := by gcongr
      _ = (1 / B) * (1 + cumulantRatio 4 σ / 24 * 23) := by rw [mul_one]
  rw [edgeworthRemainder_apply]
  refine (abs_sub _ _).trans (add_le_add ?_ hterm)
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private lemma abs_pow_three_le_pow_four_large (k : ℤ) : |(k : ℝ)| ^ 3 ≤ (k : ℝ) ^ 4 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    calc |(k : ℝ)| ^ 3 ≤ |(k : ℝ)| ^ 4 := pow_le_pow_right₀ h1 (by decide)
      _ = (k : ℝ) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

private lemma cos_taylor4_bounds_large (x : ℝ) :
    1 - x ^ 2 / 2 ≤ Real.cos x ∧ Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  refine ⟨Real.one_sub_sq_div_two_le_cos, ?_⟩
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    simpa only [Real.cos_abs, sq_abs, show |x| ^ 4 = x ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]] using
      h |x| (abs_nonneg x)
  intro t ht
  let f : ℝ → ℝ := fun y ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y
  have hf_d (y : ℝ) : HasDerivAt f (-y + y ^ 3 / 6 + Real.sin y) y := by
    have h1 := ((hasDerivAt_const y 1).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)
    exact (h1.sub (Real.hasDerivAt_cos y)).congr_deriv (by ring)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ ↦ (hf_d y).continuousAt
    |>.continuousWithinAt) (fun y _ ↦ (hf_d y).differentiableAt.differentiableWithinAt)
    fun y hy ↦ by rw [(hf_d y).deriv]; linarith [Real.sin_ge_sub_cube (interior_subset hy)]
  have := hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [f, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    zero_pow (by decide : 4 ≠ 0), add_zero, Real.cos_zero, sub_self] at this
  linarith

private lemma discreteGaussianCharFun_re_even_pow_bounds_large {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    1 - t ^ 2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) / 2 ≤
        (discreteGaussianCharFun σ (t : ℂ)).re ∧
      (discreteGaussianCharFun σ (t : ℂ)).re ≤
        1 - t ^ 2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) / 2 +
          t ^ 4 * (∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 σ) / 24 := by
  let μ := discreteGaussianMeasure 0 σ
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have hcf := discreteGaussianCharFun_real_eq_charFun hσ t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)] at hcf
  have hpt (k : ℤ) : Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  have hint : Integrable (fun k : ℤ ↦ Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun k ↦ by
      rw [hpt, Complex.norm_exp_ofReal_mul_I])
  have hre : (discreteGaussianCharFun σ (t : ℂ)).re = ∫ k : ℤ, Real.cos (t * (k : ℝ)) ∂μ := by
    have hr := congrArg Complex.re hcf
    rwa [show (∫ k : ℤ, Complex.exp ((t : ℂ) * ((k : ℝ) : ℂ) * Complex.I) ∂μ).re =
        ∫ k : ℤ, Real.cos (t * (k : ℝ)) ∂μ by
      simpa only [Complex.reCLM_apply, hpt, Complex.exp_ofReal_mul_I_re] using
        (Complex.reCLM.integral_comp_comm hint).symm] at hr
  have hcos : Integrable (fun k : ℤ ↦ Real.cos (t * (k : ℝ))) μ :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun k ↦ by
      simpa using Real.abs_cos_le_one (t * (k : ℝ)))
  have hi2 := integrable_pow_intCast_discreteGaussianMeasure 0 σ 2
  have hi4 := integrable_pow_intCast_discreteGaussianMeasure 0 σ 4
  have hlo : Integrable (fun k : ℤ ↦ 1 - (t ^ 2 / 2) * (k : ℝ) ^ 2) μ :=
    (integrable_const 1).sub (hi2.const_mul _)
  have hhi : Integrable
      (fun k : ℤ ↦ 1 - (t ^ 2 / 2) * (k : ℝ) ^ 2 + (t ^ 4 / 24) * (k : ℝ) ^ 4) μ :=
    hlo.add (hi4.const_mul _)
  have hκ2 := cumulant_two_discreteGaussian hσ
  rw [hre]
  refine ⟨?_, ?_⟩
  · have hm := integral_mono hlo hcos fun k ↦ by
      have hb := (cos_taylor4_bounds_large (t * (k : ℝ))).1; rw [mul_pow] at hb; linarith
    rw [integral_sub (integrable_const 1) (hi2.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, ← hκ2] at hm
    linarith
  · have hm := integral_mono hcos hhi fun k ↦ by
      have hb := (cos_taylor4_bounds_large (t * (k : ℝ))).2
      rw [mul_pow, mul_pow] at hb; linarith
    rw [integral_add hlo (hi4.const_mul _), integral_sub (integrable_const 1) (hi2.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, ← hκ2]
      at hm
    linarith

private lemma edgeworth_tail_integral_eq_large {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    let gTail : ℝ → ℝ :=
      fun ζ ↦ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))
    Integrable gTail ∧
      (1 / (Real.pi * stdScale m σ)) * ∫ ζ in Ioi (0 : ℝ), gTail ζ =
        (1 / stdScale m σ) * ((1 / Real.sqrt (2 * Real.pi)) *
          (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * 3)) := by
  intro gTail
  have hB : 0 < stdScale m σ := stdScale_pos hm hσ
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have h0 : Integrable fun ζ : ℝ ↦ Real.exp (-ζ ^ 2 / 2) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only; rw [show -(1 / 2 : ℝ) * ζ ^ 2 = -ζ ^ 2 / 2 by ring]
  have h4 : Integrable fun ζ : ℝ ↦ ζ ^ 4 * Real.exp (-ζ ^ 2 / 2) := by
    have hIoi : IntegrableOn (fun ζ : ℝ ↦ |ζ| ^ 4 * Real.exp (-ζ ^ 2 / 2)) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
        (s := ((4 : ℕ) : ℝ)) (by norm_num)).congr_fun
        (fun ζ hζ ↦ by dsimp only; rw [Real.rpow_natCast, abs_of_pos hζ]; ring_nf)
        measurableSet_Ioi
    have hall : Integrable fun ζ : ℝ ↦ |ζ| ^ 4 * Real.exp (-ζ ^ 2 / 2) := by
      rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
        integrableOn_Ici_iff_integrableOn_Ioi]
      refine ⟨?_, hIoi⟩
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      simpa [Function.comp_def, neg_preimage, neg_Iio, neg_zero] using hIoi
    refine hall.congr (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have hg_int : Integrable gTail :=
    (h0.add (h4.const_mul (cumulantRatio 4 σ / (24 * (m : ℝ))))).congr
      (Eventually.of_forall fun ζ ↦ by simp only [Pi.add_apply, gTail]; ring)
  have hg_val : ∫ ζ : ℝ, gTail ζ = 2 * Real.pi * ((1 / Real.sqrt (2 * Real.pi)) *
      (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * 3)) := by
    have he := eqn_edgeworth_fourier_general hm 0 (cumulantRatio 4 σ)
    have hrew : (fun ζ : ℝ ↦ (Complex.exp (-Complex.I * (ζ : ℂ) * ((0 : ℝ) : ℂ)) *
        Complex.exp (-(ζ : ℂ) ^ 2 / 2) *
        (1 + (cumulantRatio 4 σ : ℂ) * (ζ : ℂ) ^ 4 / (24 * (m : ℂ)))).re) = gTail := by
      ext ζ
      have he1 : Complex.exp (-(ζ : ℂ) ^ 2 / 2) = ((Real.exp (-ζ ^ 2 / 2) : ℝ) : ℂ) := by
        rw [show -(ζ : ℂ) ^ 2 / 2 = ((-ζ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, he1, gTail]
      have he2 : ((Real.exp (-ζ ^ 2 / 2) : ℝ) : ℂ) *
          (1 + (cumulantRatio 4 σ : ℂ) * (ζ : ℂ) ^ 4 / (24 * (m : ℂ))) =
          ((Real.exp (-ζ ^ 2 / 2) *
            (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ))) : ℝ) : ℂ) := by
        push_cast; ring
      rw [he2, Complex.ofReal_re]
    rw [hrew] at he
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero] at he
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi] at he ⊢
    linarith [he]
  have heven : ∫ ζ : ℝ, gTail ζ = 2 * ∫ ζ in Ioi (0 : ℝ), gTail ζ := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding gTail (Iic 0)
    rw [show Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 by ext ζ; simp] at hmp
    have hIic : ∫ ζ in Iic (0 : ℝ), gTail ζ = ∫ ζ in Ioi (0 : ℝ), gTail ζ := by
      rw [← hmp, integral_Ici_eq_integral_Ioi]
      exact setIntegral_congr_fun measurableSet_Ioi fun ζ _ ↦ by
        dsimp only [gTail]; rw [neg_sq, show (-ζ) ^ 4 = ζ ^ 4 by ring]
    linarith [intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hg_int.integrableOn hg_int.integrableOn, hIic]
  refine ⟨hg_int, ?_⟩
  have hIoi : ∫ ζ in Ioi (0 : ℝ), gTail ζ = Real.pi * ((1 / Real.sqrt (2 * Real.pi)) *
      (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * 3)) := by
    linarith [hg_val, heven]
  rw [hIoi]
  field_simp [Real.pi_ne_zero, hB.ne']

private lemma exp_neg_fifty_bounds :
    (1e-22 : ℝ) ≤ Real.exp (-50) ∧ Real.exp (-50) ≤ 2e-22 := by
  have h1l : (0.367879 : ℝ) ≤ Real.exp (-1) :=
    (by norm_num : (0.367879 : ℝ) ≤ 0.36787944116).trans Real.exp_neg_one_gt_d9.le
  have h1h : Real.exp (-1) ≤ 0.367880 :=
    Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  have h5l : (0.006737 : ℝ) ≤ Real.exp (-5) := by
    rw [show (-5 : ℝ) = ((5 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (0.006737 : ℝ) ≤ (0.367879 : ℝ) ^ 5).trans
      (pow_le_pow_left₀ (by norm_num) h1l 5)
  have h5h : Real.exp (-5) ≤ 0.006738 := by
    rw [show (-5 : ℝ) = ((5 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1h 5).trans (by norm_num)
  rw [show (-50 : ℝ) = ((10 : ℕ) : ℝ) * (-5) by norm_num, Real.exp_nat_mul]
  exact ⟨(by norm_num : (1e-22 : ℝ) ≤ (0.006737 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by norm_num) h5l 10),
    (pow_le_pow_left₀ (Real.exp_pos _).le h5h 10).trans (by norm_num)⟩

private lemma n_add_two_pow_twelve_le (n : ℕ) : ((n : ℝ) + 2) ^ 12 ≤ 4096 * (130 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 4096 * (130 : ℝ) ^ (n + 1) = 130 * (4096 * (130 : ℝ) ^ n) by ring, Nat.cast_succ]
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : (n : ℝ) + 1 + 2 ≤ (3 / 2 : ℝ) * ((n : ℝ) + 2) := by linarith
    have hpow := pow_le_pow_left₀ (by linarith) h1 12
    rw [mul_pow] at hpow
    exact (hpow.trans (mul_le_mul_of_nonneg_right (by norm_num : (3 / 2 : ℝ) ^ 12 ≤ 130)
      (by positivity))).trans (by linarith)

private lemma dgauss_tenth_sum_bounds {r : ℕ} (hr : r ≤ 12) :
    (if r = 0 then (1 : ℝ) else 0) + 2 * Real.exp (-50) ≤
        ∑' k : ℤ, |(k : ℝ)| ^ r * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2)) ∧
      ∑' k : ℤ, |(k : ℝ)| ^ r * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2)) ≤
        (if r = 0 then (1 : ℝ) else 0) + 3 * Real.exp (-50) := by
  let f : ℤ → ℝ :=
    fun k ↦ |(k : ℝ)| ^ r * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2))
  have hsumm_raw : Summable fun k : ℤ ↦
      (k : ℝ) ^ r * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2)) :=
    Real.summable_pow_mul_exp_neg_sub_sq r 0 (by norm_num)
  have hsumm : Summable f :=
    hsumm_raw.norm.congr fun k ↦ by
      simp only [f, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos (-((k : ℝ) - 0) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2)))]
  have hev (k : ℤ) : f (-k) = f k := by
    simp only [f, Int.cast_neg, sub_zero, neg_sq, abs_neg]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat hev hsumm
  have hpnat : (∑' k : ℕ+, f (k : ℤ)) =
      ∑' n : ℕ, ((n : ℝ) + 1) ^ r * Real.exp (-50 * ((n : ℝ) + 1) ^ 2) :=
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℤ))).trans
      (tsum_congr fun n ↦ by
        simp only [f]; push_cast
        rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), sub_zero]
        congr 2; ring)
  have hsumm_nat : Summable fun n : ℕ ↦
      ((n : ℝ) + 1) ^ r * Real.exp (-50 * ((n : ℝ) + 1) ^ 2) := by
    refine (hsumm.comp_injective (add_left_injective 1 |>.comp Nat.cast_injective)).congr
      fun n ↦ ?_
    simp only [Function.comp_apply, f]; push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), sub_zero]
    congr 2; ring
  have hpeel := hsumm_nat.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, one_mul,
    mul_one] at hpeel
  have hshift : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ r *
        Real.exp (-50 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2)) =
      ∑' n : ℕ, ((n : ℝ) + 2) ^ r * Real.exp (-50 * ((n : ℝ) + 2) ^ 2) :=
    tsum_congr fun n ↦ by push_cast; ring_nf
  have hq := exp_neg_fifty_bounds
  have hq4_le : Real.exp (-50) ^ 4 ≤ (2e-22 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hq.2 4
  have hratio : 130 * Real.exp (-50) ^ 4 ≤ (1 / 1000 : ℝ) := by
    have : 130 * (2e-22 : ℝ) ^ 4 ≤ 1 / 1000 := by norm_num
    nlinarith
  have hterm (n : ℕ) : ((n : ℝ) + 2) ^ r * Real.exp (-50 * ((n : ℝ) + 2) ^ 2) ≤
      (4096 * Real.exp (-50) ^ 4) * (130 * Real.exp (-50) ^ 4) ^ n := by
    have hr_le : ((n : ℝ) + 2) ^ r ≤ ((n : ℝ) + 2) ^ 12 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr
    have hexp_le : Real.exp (-50 * ((n : ℝ) + 2) ^ 2) ≤
        Real.exp (-50) ^ 4 * (Real.exp (-50) ^ 4) ^ n := by
      have hsq : (4 : ℝ) + 4 * (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hmul50 : 50 * (4 + 4 * (n : ℝ)) ≤ 50 * ((n : ℝ) + 2) ^ 2 := by linarith
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have harg : ((4 : ℕ) : ℝ) * (-50 : ℝ) + (n : ℝ) * (((4 : ℕ) : ℝ) * (-50 : ℝ)) =
          -(50 * (4 + 4 * (n : ℝ))) := by push_cast; ring
      rw [harg]
      linarith
    calc ((n : ℝ) + 2) ^ r * Real.exp (-50 * ((n : ℝ) + 2) ^ 2)
        ≤ (4096 * (130 : ℝ) ^ n) * (Real.exp (-50) ^ 4 * (Real.exp (-50) ^ 4) ^ n) :=
          mul_le_mul (hr_le.trans (n_add_two_pow_twelve_le n)) hexp_le (by positivity)
            (by positivity)
      _ = (4096 * Real.exp (-50) ^ 4) * ((130 : ℝ) ^ n * (Real.exp (-50) ^ 4) ^ n) := by ring
      _ = (4096 * Real.exp (-50) ^ 4) * (130 * Real.exp (-50) ^ 4) ^ n := by rw [← mul_pow]
  have hgeom : Summable fun n : ℕ ↦
      (4096 * Real.exp (-50) ^ 4) * (130 * Real.exp (-50) ^ 4) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hsumm_tail : Summable fun n : ℕ ↦
      ((n : ℝ) + 2) ^ r * Real.exp (-50 * ((n : ℝ) + 2) ^ 2) :=
    hgeom.of_nonneg_of_le (fun _ ↦ by positivity) hterm
  have htail_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 2) ^ r * Real.exp (-50 * ((n : ℝ) + 2) ^ 2) :=
    tsum_nonneg fun _ ↦ by positivity
  have htail_le : (∑' n : ℕ, ((n : ℝ) + 2) ^ r * Real.exp (-50 * ((n : ℝ) + 2) ^ 2)) ≤
      (1 / 2) * Real.exp (-50) := by
    calc (∑' n : ℕ, ((n : ℝ) + 2) ^ r * Real.exp (-50 * ((n : ℝ) + 2) ^ 2))
        ≤ ∑' n : ℕ, (4096 * Real.exp (-50) ^ 4) * (130 * Real.exp (-50) ^ 4) ^ n :=
          hsumm_tail.tsum_le_tsum hterm hgeom
      _ = (4096 * Real.exp (-50) ^ 4) / (1 - 130 * Real.exp (-50) ^ 4) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith), div_eq_mul_inv]
      _ ≤ (4096 * ((2e-22 : ℝ) ^ 3 * Real.exp (-50))) / (999 / 1000) := by
          gcongr
          · have hq3 : Real.exp (-50) ^ 3 ≤ (2e-22 : ℝ) ^ 3 :=
              pow_le_pow_left₀ (Real.exp_pos _).le hq.2 3
            calc Real.exp (-50) ^ 4 = Real.exp (-50) ^ 3 * Real.exp (-50) := by ring
              _ ≤ (2e-22 : ℝ) ^ 3 * Real.exp (-50) :=
                mul_le_mul_of_nonneg_right hq3 (Real.exp_pos _).le
          · linarith
      _ ≤ (1 / 2) * Real.exp (-50) := by
          rw [div_le_iff₀ (by norm_num)]
          have hnum : (4096 : ℝ) * (2e-22 : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * (999 / 1000) := by norm_num
          have hmul := mul_le_mul_of_nonneg_right hnum (Real.exp_pos (-50 : ℝ)).le
          linarith
  have hf0 : f 0 = if r = 0 then 1 else 0 := by
    dsimp only [f]; rcases r with _ | r <;> simp
  change _ ≤ ∑' k : ℤ, f k ∧ ∑' k : ℤ, f k ≤ _
  rw [hsplit, hf0, hpnat, ← hpeel, hshift, nsmul_eq_mul, Nat.cast_ofNat]
  constructor <;> linarith

private lemma gaussianLatticeSum_zero_tenth_bounds :
    1 ≤ Real.gaussianLatticeSum 0 (1 / 10) ∧
      Real.gaussianLatticeSum 0 (1 / 10) ≤ 1 + 3 * Real.exp (-50) := by
  have h := dgauss_tenth_sum_bounds (r := 0) (by decide)
  have hZ : Real.gaussianLatticeSum 0 (1 / 10) =
      ∑' k : ℤ, |(k : ℝ)| ^ 0 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2)) := by
    rw [Real.gaussianLatticeSum_def]; simp only [pow_zero, one_mul]
  rw [hZ]; simp only [↓reduceIte] at h
  exact ⟨by linarith [Real.exp_pos (-50 : ℝ)], h.2⟩

private lemma dgauss_tenth_even_integral_bounds {p : ℕ} (hp1 : 1 ≤ p) (hp6 : p ≤ 6) :
    Real.exp (-50) ≤ ∫ k : ℤ, (k : ℝ) ^ (2 * p) ∂discreteGaussianMeasure 0 (1 / 10) ∧
      ∫ k : ℤ, (k : ℝ) ^ (2 * p) ∂discreteGaussianMeasure 0 (1 / 10) ≤ 3 * Real.exp (-50) := by
  have hZ := gaussianLatticeSum_zero_tenth_bounds
  have hq := exp_neg_fifty_bounds
  have hZ_le2 : Real.gaussianLatticeSum 0 (1 / 10) ≤ 2 := by linarith [hZ.2, hq.2]
  have hsum := dgauss_tenth_sum_bounds (r := 2 * p) (by omega)
  have hne0 : 2 * p ≠ 0 := by omega
  simp only [hne0, ↓reduceIte, zero_add] at hsum
  have heq : (∑' k : ℤ, (k : ℝ) ^ (2 * p) *
        Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2))) =
      ∑' k : ℤ, |(k : ℝ)| ^ (2 * p) * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2)) := by
    refine tsum_congr fun k ↦ ?_
    rw [pow_mul, ← sq_abs, ← pow_mul]
  rw [integral_pow_intCast_discreteGaussianMeasure 0 (by norm_num : (0 : ℝ) < 1 / 10) (2 * p), heq]
  constructor
  · rw [le_div_iff₀ (by linarith [hZ.1])]
    nlinarith [Real.exp_pos (-50 : ℝ)]
  · exact (div_le_self (tsum_nonneg fun _ ↦ by positivity) hZ.1).trans hsum.2

private lemma cumulant_two_dgauss_tenth_bounds :
    Real.exp (-50) ≤ cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 (1 / 10)) ∧
      cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 (1 / 10)) ≤ 3 * Real.exp (-50) := by
  rw [cumulant_two_discreteGaussian (by norm_num : (0 : ℝ) < 1 / 10)]
  simpa using dgauss_tenth_even_integral_bounds (p := 1) le_rfl (by decide)

private lemma absMomentRatio_three_tenth_bound :
    absMomentRatio 3 (1 / 10) *
        cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 (1 / 10)) ^ (3 / 2 : ℝ) ≤
      3 * Real.exp (-50) := by
  have hκ_pos : 0 < cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 (1 / 10)) :=
    cumulant_two_discreteGaussian_pos (by norm_num)
  rw [absMomentRatio_apply, show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hκ_pos _).ne']
  have hmono : (∫ k : ℤ, |(k : ℝ)| ^ 3 ∂discreteGaussianMeasure 0 (1 / 10)) ≤
      ∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 (1 / 10) :=
    integral_mono ((integrable_pow_intCast_discreteGaussianMeasure 0 (1 / 10) 3).norm.congr
        (Eventually.of_forall fun k ↦ by simp))
      (integrable_pow_intCast_discreteGaussianMeasure 0 (1 / 10) 4)
      abs_pow_three_le_pow_four_large
  exact hmono.trans (dgauss_tenth_even_integral_bounds (p := 2) (by decide) (by decide)).2

private lemma absMomentRatio_mul_ten_pi_B_pow {p : ℕ} (hp1 : 1 ≤ p) (hp6 : p ≤ 6) :
    absMomentRatio (2 * p) (1 / 10) * (10 * Real.pi * stdScale 2 (1 / 10)) ^ (2 * p) ≤
      (2000 : ℝ) ^ p * (3 * Real.exp (-50)) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 (by norm_num : (0 : ℝ) < 1 / 10)
  have hκ_pos := cumulant_two_discreteGaussian_pos (by norm_num : (0 : ℝ) < 1 / 10)
  have hB_sq : stdScale 2 (1 / 10) ^ 2 =
      2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 (1 / 10)) := by
    rw [stdScale_apply, Real.sq_sqrt (mul_nonneg (by norm_num) (variance_nonneg _ _)),
      ← cumulant_two_eq_variance (by simp)]
    norm_num
  have heq : (∫ k : ℤ, |(k : ℝ)| ^ (2 * p) ∂discreteGaussianMeasure 0 (1 / 10)) =
      ∫ k : ℤ, (k : ℝ) ^ (2 * p) ∂discreteGaussianMeasure 0 (1 / 10) :=
    integral_congr_ae (Eventually.of_forall fun k ↦ by
      dsimp only; rw [pow_mul, pow_mul, sq_abs])
  rw [absMomentRatio_apply, heq,
    show ((2 * p : ℕ) : ℝ) / 2 = (p : ℝ) by push_cast; ring, Real.rpow_natCast,
    show (10 * Real.pi * stdScale 2 (1 / 10)) ^ (2 * p) =
      ((10 * Real.pi * stdScale 2 (1 / 10)) ^ 2) ^ p by rw [← pow_mul],
    show (10 * Real.pi * stdScale 2 (1 / 10)) ^ 2 =
      100 * Real.pi ^ 2 * stdScale 2 (1 / 10) ^ 2 by ring,
    hB_sq, show 100 * Real.pi ^ 2 *
        (2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 (1 / 10))) =
      (200 * Real.pi ^ 2) *
        cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 (1 / 10)) by ring,
    mul_pow, mul_comm ((200 * Real.pi ^ 2) ^ p), ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero p hκ_pos.ne')]
  have h200 : 200 * Real.pi ^ 2 ≤ 2000 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  have hm := (dgauss_tenth_even_integral_bounds hp1 hp6).2
  have hm_nn : 0 ≤ ∫ k : ℤ, (k : ℝ) ^ (2 * p) ∂discreteGaussianMeasure 0 (1 / 10) :=
    integral_nonneg fun _ ↦ by rw [pow_mul]; positivity
  calc (∫ k : ℤ, (k : ℝ) ^ (2 * p) ∂discreteGaussianMeasure 0 (1 / 10)) * (200 * Real.pi ^ 2) ^ p
      = (200 * Real.pi ^ 2) ^ p *
          ∫ k : ℤ, (k : ℝ) ^ (2 * p) ∂discreteGaussianMeasure 0 (1 / 10) := mul_comm _ _
    _ ≤ (2000 : ℝ) ^ p * (3 * Real.exp (-50)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h200 p) hm hm_nn (by positivity)

private lemma pow_2000_exp50_le {p : ℕ} {B : ℝ} (hB : (2000 : ℝ) ^ p * (3 * (2e-22 : ℝ)) ≤ B)
    {X : ℝ} (hX : X ≤ (2000 : ℝ) ^ p * (3 * Real.exp (-50))) : X ≤ B := by
  have hq := exp_neg_fifty_bounds.2
  calc X ≤ (2000 : ℝ) ^ p * (3 * Real.exp (-50)) := hX
    _ ≤ (2000 : ℝ) ^ p * (3 * (2e-22 : ℝ)) := by gcongr
    _ ≤ B := hB

end Helpers

/-! ### Counterexamples when $c\sqrt{\log m} > \pi B_m$ (`lemma: omega4` and `thm:edgeworth`) -/

section LargeThresholdCounterexamples

private lemma log_two_bounds_large : (0.69 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.7 :=
  ⟨(by norm_num : (0.69 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9,
    Real.log_two_lt_d9.trans (by norm_num)⟩

private lemma tenth_counterexample_params :
    let σ : ℝ := 1 / 10
    let B : ℝ := stdScale 2 σ
    let c : ℝ := 10 * Real.pi * B / Real.sqrt (Real.log 2)
    0 < B ∧ B ≤ 5e-11 ∧ 0 ≤ c ∧ c * Real.sqrt (Real.log 2) = 10 * Real.pi * B ∧
      Real.pi * B < c * Real.sqrt (Real.log 2) ∧
      edgeworthUpperUm 2 σ c < 1e-12 ∧
      Real.exp (-c ^ 2 / 2 * Real.log 2 +
        ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * c ^ 3 *
          absMomentRatio 3 σ * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ))) < 2 := by
  intro σ B c
  have hlog_bounds := log_two_bounds_large
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog_bounds.1
  have hsqrt_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog_pos
  have hσ : (0 : ℝ) < σ := by dsimp [σ]; norm_num
  have hB_def : B = stdScale 2 σ := rfl
  have hB_pos : 0 < B := stdScale_pos (by decide) hσ
  have hq := exp_neg_fifty_bounds
  have hκ := cumulant_two_dgauss_tenth_bounds
  have hκ_pos := cumulant_two_discreteGaussian_pos hσ
  have hB_sq : B ^ 2 =
      2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) := by
    have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
    rw [hB_def, stdScale_apply, Real.sq_sqrt (mul_nonneg (by norm_num) (variance_nonneg _ _)),
      ← cumulant_two_eq_variance (by simp), Nat.cast_ofNat]
  have hB_le : B ≤ 5e-11 := by
    rw [← Real.sqrt_sq hB_pos.le, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [hB_sq]
    linarith [hκ.2, hq.2]
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hcZ : c * Real.sqrt (Real.log 2) = 10 * Real.pi * B := by
    dsimp [c]; field_simp [hsqrt_pos.ne']
  have hpi_lt : Real.pi * B < c * Real.sqrt (Real.log 2) := by
    rw [hcZ]
    have hpb : 0 < Real.pi * B := mul_pos Real.pi_pos hB_pos
    linarith
  have hp1 : absMomentRatio 2 σ * (10 * Real.pi * B) ^ 2 ≤
      (2000 : ℝ) ^ 1 * (3 * Real.exp (-50)) :=
    absMomentRatio_mul_ten_pi_B_pow (p := 1) le_rfl (by decide)
  have hp2 : absMomentRatio 4 σ * (10 * Real.pi * B) ^ 4 ≤
      (2000 : ℝ) ^ 2 * (3 * Real.exp (-50)) :=
    absMomentRatio_mul_ten_pi_B_pow (p := 2) (by decide) (by decide)
  have hp3 : absMomentRatio 6 σ * (10 * Real.pi * B) ^ 6 ≤
      (2000 : ℝ) ^ 3 * (3 * Real.exp (-50)) :=
    absMomentRatio_mul_ten_pi_B_pow (p := 3) (by decide) (by decide)
  have hT2_le : (10 * Real.pi * B) ^ 2 ≤ 1e-16 := by
    have h1 := pow_2000_exp50_le (p := 1) (by norm_num : (2000 : ℝ) ^ 1 * (3 * 2e-22) ≤ 1e-16) hp1
    rwa [absMomentRatio_two_eq_one hσ, one_mul] at h1
  have hT4_le : absMomentRatio 4 σ * (10 * Real.pi * B) ^ 4 ≤ 1e-13 :=
    pow_2000_exp50_le (p := 2) (by norm_num) hp2
  have hT6_le : absMomentRatio 6 σ * (10 * Real.pi * B) ^ 6 ≤ 1e-10 :=
    pow_2000_exp50_le (p := 3) (by norm_num) hp3
  have hUm_lt : edgeworthUpperUm 2 σ c < 1e-12 := by
    rw [edgeworthUpperUm_apply, Nat.cast_ofNat]
    have h2 : c ^ 2 * (Real.log 2 / (2 * (2 : ℝ))) = (10 * Real.pi * B) ^ 2 / 4 := by
      have hsq : c ^ 2 * Real.log 2 = (c * Real.sqrt (Real.log 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlog_pos.le]
      rw [show c ^ 2 * (Real.log 2 / (2 * 2)) = (c ^ 2 * Real.log 2) / 4 by ring,
        hsq, hcZ]
    have h4 : c ^ 4 * (absMomentRatio 4 σ / 24) * (Real.log 2 / 2) ^ 2 =
        absMomentRatio 4 σ * (10 * Real.pi * B) ^ 4 / 96 := by
      have h4' : c ^ 4 * Real.log 2 ^ 2 = (c * Real.sqrt (Real.log 2)) ^ 4 := by
        rw [mul_pow, show Real.sqrt (Real.log 2) ^ 4 =
          (Real.sqrt (Real.log 2) ^ 2) ^ 2 by ring, Real.sq_sqrt hlog_pos.le]
      rw [show c ^ 4 * (absMomentRatio 4 σ / 24) * (Real.log 2 / 2) ^ 2 =
        absMomentRatio 4 σ * (c ^ 4 * Real.log 2 ^ 2) / 96 by ring, h4', hcZ]
    have h6 : c ^ 6 * (absMomentRatio 6 σ / 720) * (Real.log 2 / 2) ^ 3 =
        absMomentRatio 6 σ * (10 * Real.pi * B) ^ 6 / 5760 := by
      have h6' : c ^ 6 * Real.log 2 ^ 3 = (c * Real.sqrt (Real.log 2)) ^ 6 := by
        rw [mul_pow, show Real.sqrt (Real.log 2) ^ 6 =
          (Real.sqrt (Real.log 2) ^ 2) ^ 3 by ring, Real.sq_sqrt hlog_pos.le]
      rw [show c ^ 6 * (absMomentRatio 6 σ / 720) * (Real.log 2 / 2) ^ 3 =
        absMomentRatio 6 σ * (c ^ 6 * Real.log 2 ^ 3) / 5760 by ring, h6', hcZ]
    rw [h2, h4, h6]
    linarith [hT2_le, hT4_le, hT6_le]
  have hE_lt : Real.exp (-c ^ 2 / 2 * Real.log 2 +
      ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * c ^ 3 *
        absMomentRatio 3 σ * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ))) < 2 := by
    have hlog2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) hlog2
    have hshev : (Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3) < 1 := by
      have hgt : 3.99 < theta0 := theta0_gt_399
      have hlt : theta0 < 4 := theta0_lt_4
      have hpos : 0 < 2 * theta0 ^ 3 := by positivity
      have hth2 : theta0 ^ 2 < 16 := by nlinarith [hlt]
      have hth3 : (60 : ℝ) < theta0 ^ 3 := by
        have : (3.99 : ℝ) ^ 3 < theta0 ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
        linarith
      rw [div_lt_one hpos]
      linarith [Real.cos_le_one theta0]
    have hshev_pos : 0 < (Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3) := by
      have h := shevtsovaB_theta0_pos
      rw [shevtsovaB_theta0] at h
      linarith [show (Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3) =
        ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / theta0 ^ 3) / 2 by ring]
    have hB_cubed : B ^ 3 = (2 * Real.sqrt 2) *
        cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ (3 / 2 : ℝ) := by
      have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
      have hr : Real.sqrt (cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ)) ^ 3 =
          cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκ_pos.le]; norm_num
      rw [hB_def, stdScale_apply, Real.sqrt_mul (by positivity), mul_pow,
        ← cumulant_two_eq_variance (by simp), Nat.cast_ofNat, hr]
      have h23 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Real.sq_sqrt zero_le_two]
      rw [h23]
    have hlog_eq : Real.sqrt (Real.log 2) ^ 3 / Real.sqrt 2 =
        (Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hlog_pos.le, mul_comm, Real.rpow_mul hlog_pos.le, Real.rpow_natCast,
        ← Real.div_rpow (pow_nonneg hlog_pos.le 3) zero_le_two]
    have hcomb : c ^ 3 * absMomentRatio 3 σ * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ)) =
        2000 * Real.pi ^ 3 * (absMomentRatio 3 σ *
          cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ (3 / 2 : ℝ)) := by
      rw [← hlog_eq,
        show c ^ 3 * absMomentRatio 3 σ * (Real.sqrt (Real.log 2) ^ 3 / Real.sqrt 2) =
          ((c * Real.sqrt (Real.log 2)) ^ 3 / Real.sqrt 2) * absMomentRatio 3 σ by ring,
        hcZ, mul_pow, hB_cubed]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hs2]; ring
    have hpi3 : Real.pi ^ 3 ≤ 3.15 ^ 3 :=
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
    have hcomb_lt : c ^ 3 * absMomentRatio 3 σ * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ)) ≤ 1e-14 := by
      rw [hcomb]
      have ha3 := absMomentRatio_three_tenth_bound
      have ha3_nn : 0 ≤ absMomentRatio 3 σ *
          cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ (3 / 2 : ℝ) := by
        have := absMomentRatio_nonneg 3 σ; positivity
      calc 2000 * Real.pi ^ 3 * (absMomentRatio 3 σ *
            cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ (3 / 2 : ℝ))
          ≤ 2000 * 3.15 ^ 3 * (3 * Real.exp (-50)) := by gcongr
        _ ≤ 2000 * 3.15 ^ 3 * (3 * (2e-22 : ℝ)) := by gcongr; exact hq.2
        _ ≤ 1e-14 := by norm_num
    have hterm1 : -c ^ 2 / 2 * Real.log 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg c]) hlog_pos.le
    have hterm2 : ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * c ^ 3 *
        absMomentRatio 3 σ * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ)) ≤ 8e-14 := by
      have hc3 : 0 ≤ c ^ 3 * absMomentRatio 3 σ * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ)) := by
        have := absMomentRatio_nonneg 3 σ; positivity
      have hmul : ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 *
            (c ^ 3 * absMomentRatio 3 σ * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ))) ≤
          1 * 8 * 1e-14 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hshev.le (by norm_num)) hcomb_lt hc3 (by norm_num)
      linarith
    linarith [hterm1, hterm2, hlog_bounds.1]
  exact ⟨hB_pos, hB_le, hc_nn, hcZ, hpi_lt, hUm_lt, hE_lt⟩

/-- **Counterexample to unguarded `lemma: omega4` when $c\sqrt{\log m} > \pi B_m$**: for
$m = 2$, $\sigma = 1 / 10$, and $c = 10\pi B_2 / \sqrt{\log 2}$, both $0 \le c$ and $U^2(c) < 1$
hold, yet the reversed integration limits make the right-hand side strictly less than
`edgeworthLambda4 2 (1 / 10) c`. -/
theorem erratum_large_c_lemma_omega4 :
    ∃ (m : ℕ) (σ c : ℝ),
      1 ≤ m ∧ 0 < σ ∧ 0 ≤ c ∧ edgeworthUpperUm m σ c < 1 ∧
      ((1 / (Real.pi * stdScale m σ)) *
          ∫ ζ in (c * Real.sqrt (Real.log m))..(Real.pi * stdScale m σ),
            Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))) +
        Real.exp (-c ^ 2 / 2 * Real.log m + ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) /
          (2 * theta0 ^ 3)) * 8 * c ^ 3 * absMomentRatio 3 σ *
          ((Real.log m ^ 3 / (m : ℝ)) ^ (1 / 2 : ℝ))) <
        edgeworthLambda4 m σ c := by
  let σ : ℝ := 1 / 10
  let B : ℝ := stdScale 2 σ
  let c : ℝ := 10 * Real.pi * B / Real.sqrt (Real.log 2)
  obtain ⟨hB_pos, hB_le, hc_nn, hcZ, _, hUm_lt, hE_lt⟩ := tenth_counterexample_params
  have hB_ne : B ≠ 0 := by dsimp [B]; exact hB_pos.ne'
  have hσ : (0 : ℝ) < σ := by dsimp [σ]; norm_num
  have hκ := cumulant_two_dgauss_tenth_bounds
  have hq := exp_neg_fifty_bounds
  have hlam4_pos := cumulantRatio_four_pos hσ
  have hlam4_le : cumulantRatio 4 σ ≤ absMomentRatio 4 σ := by
    rw [absMomentRatio_four_eq hσ]; linarith
  have hb_pos : 0 < Real.pi * B := mul_pos Real.pi_pos hB_pos
  have h10pi : 10 * Real.pi ≤ 32 := by linarith [Real.pi_lt_d2]
  have h10b_le : 10 * Real.pi * B ≤ 1e-8 :=
    (mul_le_mul h10pi hB_le hB_pos.le (by norm_num)).trans (by norm_num)
  have hba : Real.pi * B ≤ 10 * Real.pi * B := by linarith [hb_pos]
  let gTail : ℝ → ℝ := fun ζ ↦ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * 2))
  have hg_cont : Continuous gTail := by dsimp only [gTail]; fun_prop
  have hgt_lo : ∀ ζ ∈ Icc (Real.pi * B) (10 * Real.pi * B), 0.99 ≤ gTail ζ := by
    rintro ζ ⟨hζ1, hζ2⟩
    have hζ_le : ζ ≤ 1e-8 := hζ2.trans h10b_le
    have hζ2 : ζ ^ 2 ≤ 1e-16 :=
      (pow_le_pow_left₀ (hb_pos.le.trans hζ1) hζ_le 2).trans (by norm_num)
    have hexp : 0.99 ≤ Real.exp (-ζ ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (-ζ ^ 2 / 2), hζ2]
    have hpoly : 1 ≤ 1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * 2) := by
      have : 0 ≤ cumulantRatio 4 σ * ζ ^ 4 / (24 * 2) := by positivity
      linarith
    dsimp only [gTail]
    calc (0.99 : ℝ) = 0.99 * 1 := by ring
      _ ≤ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * 2)) :=
        mul_le_mul hexp hpoly zero_le_one (Real.exp_pos _).le
  have hgt_hi : ∀ ζ ∈ Icc (Real.pi * B) (10 * Real.pi * B), gTail ζ ≤ 1.001 := by
    rintro ζ ⟨hζ1, hζ2⟩
    have hζ_nn : 0 ≤ ζ := hb_pos.le.trans hζ1
    have hexp : Real.exp (-ζ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ζ])
    have hp2 := absMomentRatio_mul_ten_pi_B_pow (p := 2) (by decide) (by decide)
    have h4_bnd : absMomentRatio 4 σ * (10 * Real.pi * B) ^ 4 ≤ 1e-8 :=
      pow_2000_exp50_le (p := 2) (by norm_num) hp2
    have h4 : cumulantRatio 4 σ * ζ ^ 4 ≤ 1e-8 :=
      (mul_le_mul hlam4_le (pow_le_pow_left₀ hζ_nn hζ2 4) (by positivity)
        (absMomentRatio_nonneg 4 σ)).trans h4_bnd
    dsimp only [gTail]
    have hpoly : 1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * 2) ≤ 1.001 := by linarith
    calc Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * 2))
        ≤ 1 * 1.001 := mul_le_mul hexp hpoly (by positivity) zero_le_one
      _ = 1.001 := one_mul _
  have hint_g : (1 / (Real.pi * B)) *
      ∫ ζ in (c * Real.sqrt (Real.log 2))..(Real.pi * B), gTail ζ ≤ -8.91 := by
    rw [hcZ, intervalIntegral.integral_symm]
    have hm := intervalIntegral.integral_mono_on hba
      ((continuous_const : Continuous fun _ : ℝ ↦ (0.99 : ℝ)).intervalIntegrable (μ := volume)
        _ _)
      (hg_cont.intervalIntegrable (μ := volume) _ _) hgt_lo
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show 10 * Real.pi * B - Real.pi * B = 9 * (Real.pi * B) by ring] at hm
    have hdiv : 8.91 ≤ (1 / (Real.pi * B)) * ∫ ζ in (Real.pi * B)..(10 * Real.pi * B), gTail ζ := by
      calc (8.91 : ℝ) = (1 / (Real.pi * B)) * (9 * (Real.pi * B) * 0.99) := by
            field_simp [Real.pi_ne_zero, hB_ne]; ring
        _ ≤ (1 / (Real.pi * B)) * ∫ ζ in (Real.pi * B)..(10 * Real.pi * B), gTail ζ :=
            mul_le_mul_of_nonneg_left hm (by positivity)
    linarith
  let diffFn : ℝ → ℝ := fun ζ ↦
    |gTail ζ - (discreteGaussianCharFun σ ((ζ / B : ℝ) : ℂ) ^ 2).re|
  have hdiff_cont : Continuous diffFn := by
    dsimp only [diffFn, gTail]
    exact (hg_cont.sub (Complex.continuous_re.comp
      (((differentiable_discreteGaussianCharFun hσ).continuous.comp
        (Complex.continuous_ofReal.comp (continuous_id.div_const _))).pow 2))).abs
  have hdiff_le : ∀ ζ ∈ Icc (Real.pi * B) (10 * Real.pi * B), diffFn ζ ≤ 1 / 100 := by
    rintro ζ hζ
    have hζ_nn : 0 ≤ ζ := hb_pos.le.trans hζ.1
    have ht_le : ζ / B ≤ 32 := by
      rw [div_le_iff₀ hB_pos]
      calc ζ ≤ 10 * Real.pi * B := hζ.2
        _ ≤ 32 * B := mul_le_mul_of_nonneg_right h10pi hB_pos.le
    have hcf := discreteGaussianCharFun_re_even_pow_bounds_large hσ (ζ / B)
    let r : ℝ := (discreteGaussianCharFun σ ((ζ / B : ℝ) : ℂ)).re
    have hr_lo : 1 - 1e-10 ≤ r := by
      have ht2 : (ζ / B) ^ 2 *
          cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) / 2 ≤ 1e-10 := by
        have hsq : (ζ / B) ^ 2 ≤ 32 ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hζ_nn hB_pos.le) ht_le 2
        have hκ2 : cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ≤ 6e-22 := by
          linarith [hκ.2, hq.2]
        calc (ζ / B) ^ 2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) / 2
            ≤ (32 ^ 2) * (6e-22) / 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hsq hκ2 (cumulant_two_discreteGaussian_pos hσ).le (by norm_num))
                (by norm_num)
          _ ≤ 1e-10 := by norm_num
      linarith [hcf.1, ht2]
    have hr_hi : r ≤ 1 := discreteGaussianCharFun_re_le_one hσ (ζ / B)
    have hr_sq_eq : (discreteGaussianCharFun σ ((ζ / B : ℝ) : ℂ) ^ 2).re = r ^ 2 := by
      have him := discreteGaussianCharFun_im_eq_zero σ (ζ / B)
      have hcc : discreteGaussianCharFun σ ((ζ / B : ℝ) : ℂ) = (r : ℂ) :=
        Complex.ext rfl him
      rw [hcc, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hr2_lo : 1 - 1e-9 ≤ r ^ 2 := by
      have hsq : (1 - 1e-10 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr_lo 2
      linarith
    have hr2_hi : r ^ 2 ≤ 1 := by
      have hr_nn : 0 ≤ r := by linarith
      exact (pow_le_pow_left₀ hr_nn hr_hi 2).trans (by norm_num)
    have hg1 := hgt_lo ζ hζ
    have hg2 := hgt_hi ζ hζ
    dsimp only [diffFn]
    rw [hr_sq_eq, abs_le]
    constructor <;> linarith [hr2_lo, hr2_hi, hg1, hg2]
  have hlam4_ge : -(1 / 10 : ℝ) ≤ edgeworthLambda4 2 σ c := by
    rw [edgeworthLambda4_apply, Nat.cast_ofNat]
    change -(1 / 10 : ℝ) ≤ (1 / (Real.pi * B)) *
      ∫ ζ in (c * Real.sqrt (Real.log 2))..(Real.pi * B), diffFn ζ
    rw [hcZ, intervalIntegral.integral_symm]
    have hm := intervalIntegral.integral_mono_on hba (hdiff_cont.intervalIntegrable (μ := volume)
        _ _)
      ((continuous_const : Continuous fun _ : ℝ ↦ (1 / 100 : ℝ)).intervalIntegrable (μ := volume)
        _ _) hdiff_le
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show 10 * Real.pi * B - Real.pi * B = 9 * (Real.pi * B) by ring] at hm
    have hdiv : (1 / (Real.pi * B)) * ∫ ζ in (Real.pi * B)..(10 * Real.pi * B), diffFn ζ ≤
        9 / 100 := by
      calc (1 / (Real.pi * B)) * ∫ ζ in (Real.pi * B)..(10 * Real.pi * B), diffFn ζ
          ≤ (1 / (Real.pi * B)) * (9 * (Real.pi * B) * (1 / 100)) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = 9 / 100 := by field_simp [Real.pi_ne_zero, hB_ne]
    linarith
  refine ⟨2, σ, c, by decide, hσ, hc_nn, hUm_lt.trans (by norm_num), ?_⟩
  rw [Nat.cast_ofNat]
  have hlhs_eq : (1 / (Real.pi * stdScale 2 σ)) *
      ∫ ζ in (c * Real.sqrt (Real.log 2))..(Real.pi * stdScale 2 σ),
        Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * 2)) =
      (1 / (Real.pi * B)) * ∫ ζ in (c * Real.sqrt (Real.log 2))..(Real.pi * B), gTail ζ := rfl
  rw [hlhs_eq]
  linarith [hint_g, hE_lt, hlam4_ge]

private lemma tenth_rhsFn_le :
    let σ : ℝ := 1 / 10
    let B : ℝ := stdScale 2 σ
    let c : ℝ := 10 * Real.pi * B / Real.sqrt (Real.log 2)
    ∀ ζ ∈ Icc (0 : ℝ) (10 * Real.pi * B),
      Real.exp (-ζ ^ 2 / 2) *
        (edgeworthLambda5' 2 σ c ζ + edgeworthLambda6' 2 σ c ζ + edgeworthLambda7' 2 σ c ζ) ≤
        1 / 100 := by
  intro σ B c
  obtain ⟨hB_pos, hB_le, _, hcZ, _, hUm_lt, _⟩ := tenth_counterexample_params
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_bounds_large.1
  have h10pi : 10 * Real.pi ≤ 32 := by linarith [Real.pi_lt_d2]
  have h10b_le : 10 * Real.pi * B ≤ 1e-8 :=
    (mul_le_mul h10pi hB_le hB_pos.le (by norm_num)).trans (by norm_num)
  have hp2 := absMomentRatio_mul_ten_pi_B_pow (p := 2) (by decide) (by decide)
  have hp3 := absMomentRatio_mul_ten_pi_B_pow (p := 3) (by decide) (by decide)
  have hp4 := absMomentRatio_mul_ten_pi_B_pow (p := 4) (by decide) (by decide)
  have hp5 := absMomentRatio_mul_ten_pi_B_pow (p := 5) (by decide) (by decide)
  have hp6 := absMomentRatio_mul_ten_pi_B_pow (p := 6) (by decide) (by decide)
  have hT4_top : absMomentRatio 4 σ * (10 * Real.pi * B) ^ 4 ≤ 1e-9 :=
    pow_2000_exp50_le (p := 2) (by norm_num) hp2
  have hT6_top : absMomentRatio 6 σ * (10 * Real.pi * B) ^ 6 ≤ 1e-9 :=
    pow_2000_exp50_le (p := 3) (by norm_num) hp3
  have hT8_top : absMomentRatio 8 σ * (10 * Real.pi * B) ^ 8 ≤ 1e-7 :=
    pow_2000_exp50_le (p := 4) (by norm_num) hp4
  have hT10_top : absMomentRatio 10 σ * (10 * Real.pi * B) ^ 10 ≤ 1e-4 :=
    pow_2000_exp50_le (p := 5) (by norm_num) hp5
  have hT12_top : absMomentRatio 12 σ * (10 * Real.pi * B) ^ 12 ≤ 0.04 :=
    pow_2000_exp50_le (p := 6) (by norm_num) hp6
  rintro ζ ⟨hζ0, hζ_le⟩
  have hk4 := absMomentRatio_nonneg 4 σ; have hk6 := absMomentRatio_nonneg 6 σ
  have hk8 := absMomentRatio_nonneg 8 σ; have hk10 := absMomentRatio_nonneg 10 σ
  have hk12 := absMomentRatio_nonneg 12 σ
  have hpow_le {n : ℕ} : ζ ^ n ≤ (10 * Real.pi * B) ^ n := pow_le_pow_left₀ hζ0 hζ_le n
  have hK4 : absMomentRatio 4 σ * ζ ^ 4 ≤ 1e-9 :=
    (mul_le_mul_of_nonneg_left (hpow_le (n := 4)) hk4).trans hT4_top
  have hK6 : absMomentRatio 6 σ * ζ ^ 6 ≤ 1e-9 :=
    (mul_le_mul_of_nonneg_left (hpow_le (n := 6)) hk6).trans hT6_top
  have hK8 : absMomentRatio 8 σ * ζ ^ 8 ≤ 1e-7 :=
    (mul_le_mul_of_nonneg_left (hpow_le (n := 8)) hk8).trans hT8_top
  have hK10 : absMomentRatio 10 σ * ζ ^ 10 ≤ 1e-4 :=
    (mul_le_mul_of_nonneg_left (hpow_le (n := 10)) hk10).trans hT10_top
  have hK12 : absMomentRatio 12 σ * ζ ^ 12 ≤ 0.04 :=
    (mul_le_mul_of_nonneg_left (hpow_le (n := 12)) hk12).trans hT12_top
  have h1m : 1 / (1 - edgeworthUpperUm 2 σ c) ^ 2 ≤ 2 := by
    have h1m_ge : 1 - (1e-12 : ℝ) ≤ 1 - edgeworthUpperUm 2 σ c := by linarith [hUm_lt]
    have hsq_ge : (1 - (1e-12 : ℝ)) ^ 2 ≤ (1 - edgeworthUpperUm 2 σ c) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h1m_ge 2
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsq_ge)]
    linarith [hsq_ge]
  have h1m_pos : 0 ≤ 1 / (1 - edgeworthUpperUm 2 σ c) ^ 2 := by positivity
  have hUm_zeta : edgeworthUm 2 σ ζ ≤ 1e-6 := by
    rw [edgeworthUm_apply]; linarith [hK4, hK6, hK8, hK10, hK12]
  have hUm_top : edgeworthUm 2 σ (c * Real.sqrt (Real.log 2)) ≤ 1e-6 := by
    rw [hcZ, edgeworthUm_apply]; linarith [hT4_top, hT6_top, hT8_top, hT10_top, hT12_top]
  have hζ4_le : ζ ^ 4 ≤ 1e-32 :=
    (pow_le_pow_left₀ hζ0 (hζ_le.trans h10b_le) 4).trans (by norm_num)
  have hlam5 : edgeworthLambda5' 2 σ c ζ ≤ 1e-3 := by
    rw [edgeworthLambda5'_apply]
    have htail : absMomentRatio 6 σ * ζ ^ 6 / (48 * 2 ^ 2) +
        absMomentRatio 8 σ * ζ ^ 8 / (640 * 2 ^ 3) +
        absMomentRatio 10 σ * ζ ^ 10 / (17280 * 2 ^ 4) +
        absMomentRatio 12 σ * ζ ^ 12 / (1036800 * 2 ^ 5) ≤ 1e-7 := by
      linarith [hK6, hK8, hK10, hK12]
    have htail_nn : 0 ≤ absMomentRatio 6 σ * ζ ^ 6 / (48 * 2 ^ 2) +
        absMomentRatio 8 σ * ζ ^ 8 / (640 * 2 ^ 3) +
        absMomentRatio 10 σ * ζ ^ 10 / (17280 * 2 ^ 4) +
        absMomentRatio 12 σ * ζ ^ 12 / (1036800 * 2 ^ 5) := by positivity
    have hdiv16 : ζ ^ 4 / (8 * 2) ≤ 1e-32 / 16 := by
      simpa only [show (8 * 2 : ℝ) = 16 by norm_num] using
        div_le_div_of_nonneg_right hζ4_le (by norm_num : (0 : ℝ) ≤ 8 * 2)
    have hadd1 : 1 / (1 - edgeworthUpperUm 2 σ c) ^ 2 + 1 ≤ 3 := by linarith [h1m]
    have hmain : ζ ^ 4 / (8 * 2) * (1 / (1 - edgeworthUpperUm 2 σ c) ^ 2 + 1) ≤ 1e-32 :=
      (mul_le_mul hdiv16 hadd1 (by positivity) (by norm_num)).trans (by norm_num)
    have htail_mul : 1 / (1 - edgeworthUpperUm 2 σ c) ^ 2 *
        (absMomentRatio 6 σ * ζ ^ 6 / (48 * 2 ^ 2) +
          absMomentRatio 8 σ * ζ ^ 8 / (640 * 2 ^ 3) +
          absMomentRatio 10 σ * ζ ^ 10 / (17280 * 2 ^ 4) +
          absMomentRatio 12 σ * ζ ^ 12 / (1036800 * 2 ^ 5)) ≤ 2 * 1e-7 :=
      mul_le_mul h1m htail htail_nn (by norm_num)
    linarith [hmain, hK6, htail_mul]
  have hW_le : absMomentRatio 4 σ * ζ ^ 4 / (24 * 2) +
      absMomentRatio 6 σ * ζ ^ 6 / (720 * 2 ^ 2) +
      edgeworthUm 2 σ ζ / (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2) ≤ 1e-5 := by
    have hUm_nn : 0 ≤ edgeworthUm 2 σ ζ := by rw [edgeworthUm_apply]; positivity
    have hdiv : edgeworthUm 2 σ ζ / (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2) ≤ (1e-6 : ℝ) := by
      have h1 : edgeworthUm 2 σ ζ * (1 / (1 - edgeworthUpperUm 2 σ c) ^ 2) ≤ 1e-6 * 2 :=
        mul_le_mul hUm_zeta h1m (by positivity) (by norm_num)
      have h2 : edgeworthUm 2 σ ζ / (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2) =
          (edgeworthUm 2 σ ζ * (1 / (1 - edgeworthUpperUm 2 σ c) ^ 2)) / 2 := by
        rw [mul_one_div, div_div, mul_comm]
      rw [h2]; linarith [h1]
    linarith [hK4, hK6, hdiv]
  have hW_nn : 0 ≤ absMomentRatio 4 σ * ζ ^ 4 / (24 * 2) +
      absMomentRatio 6 σ * ζ ^ 6 / (720 * 2 ^ 2) +
      edgeworthUm 2 σ ζ / (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2) := by
    have hUm_nn : 0 ≤ edgeworthUm 2 σ ζ := by rw [edgeworthUm_apply]; positivity
    positivity
  have hlam6 : edgeworthLambda6' 2 σ c ζ ≤ 1e-9 := by
    rw [edgeworthLambda6'_apply]
    have hsq : (absMomentRatio 4 σ * ζ ^ 4 / (24 * 2) +
        absMomentRatio 6 σ * ζ ^ 6 / (720 * 2 ^ 2) +
        edgeworthUm 2 σ ζ / (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2)) ^ 2 ≤ (1e-5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hW_nn hW_le 2
    linarith [hsq]
  have hWtop_le : c ^ 4 * absMomentRatio 4 σ / 24 * (Real.log 2 ^ 2 / 2) +
      c ^ 6 * absMomentRatio 6 σ / 720 * (Real.log 2 ^ 3 / 2 ^ 2) +
      edgeworthUm 2 σ (c * Real.sqrt (Real.log 2)) /
        (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2) ≤ 1 / 2 := by
    have h4_eq : c ^ 4 * absMomentRatio 4 σ / 24 * (Real.log 2 ^ 2 / 2) =
        absMomentRatio 4 σ * (10 * Real.pi * B) ^ 4 / 48 := by
      have h4' : c ^ 4 * Real.log 2 ^ 2 = (c * Real.sqrt (Real.log 2)) ^ 4 := by
        rw [mul_pow, show Real.sqrt (Real.log 2) ^ 4 =
          (Real.sqrt (Real.log 2) ^ 2) ^ 2 by ring, Real.sq_sqrt hlog_pos.le]
      rw [show c ^ 4 * absMomentRatio 4 σ / 24 * (Real.log 2 ^ 2 / 2) =
        absMomentRatio 4 σ * (c ^ 4 * Real.log 2 ^ 2) / 48 by ring, h4', hcZ]
    have h6_eq : c ^ 6 * absMomentRatio 6 σ / 720 * (Real.log 2 ^ 3 / 2 ^ 2) =
        absMomentRatio 6 σ * (10 * Real.pi * B) ^ 6 / 2880 := by
      have h6' : c ^ 6 * Real.log 2 ^ 3 = (c * Real.sqrt (Real.log 2)) ^ 6 := by
        rw [mul_pow, show Real.sqrt (Real.log 2) ^ 6 =
          (Real.sqrt (Real.log 2) ^ 2) ^ 3 by ring, Real.sq_sqrt hlog_pos.le]
      rw [show c ^ 6 * absMomentRatio 6 σ / 720 * (Real.log 2 ^ 3 / 2 ^ 2) =
        absMomentRatio 6 σ * (c ^ 6 * Real.log 2 ^ 3) / 2880 by ring, h6', hcZ]
    have hdiv : edgeworthUm 2 σ (c * Real.sqrt (Real.log 2)) /
          (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2) ≤ (1e-6 : ℝ) := by
      have h1 : edgeworthUm 2 σ (c * Real.sqrt (Real.log 2)) *
            (1 / (1 - edgeworthUpperUm 2 σ c) ^ 2) ≤ 1e-6 * 2 :=
        mul_le_mul hUm_top h1m h1m_pos (by norm_num)
      have h2 : edgeworthUm 2 σ (c * Real.sqrt (Real.log 2)) /
            (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2) =
          (edgeworthUm 2 σ (c * Real.sqrt (Real.log 2)) *
            (1 / (1 - edgeworthUpperUm 2 σ c) ^ 2)) / 2 := by
        rw [mul_one_div, div_div, mul_comm 2 ((1 - edgeworthUpperUm 2 σ c) ^ 2)]
      rw [h2]; linarith [h1]
    rw [h4_eq, h6_eq]; linarith [hT4_top, hT6_top, hdiv]
  have hexp_top : Real.exp (c ^ 4 * absMomentRatio 4 σ / 24 * (Real.log 2 ^ 2 / 2) +
      c ^ 6 * absMomentRatio 6 σ / 720 * (Real.log 2 ^ 3 / 2 ^ 2) +
      edgeworthUm 2 σ (c * Real.sqrt (Real.log 2)) /
        (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2)) ≤ 3 := by
    calc Real.exp _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hWtop_le
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hlam7 : edgeworthLambda7' 2 σ c ζ ≤ 1e-14 := by
    rw [edgeworthLambda7'_apply, Nat.cast_ofNat]
    have hcub : (absMomentRatio 4 σ * ζ ^ 4 / (24 * 2) +
        absMomentRatio 6 σ * ζ ^ 6 / (720 * 2 ^ 2) +
        edgeworthUm 2 σ ζ / (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2)) ^ 3 ≤ (1e-5 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hW_nn hW_le 3
    have h3nn : 0 ≤ (absMomentRatio 4 σ * ζ ^ 4 / (24 * 2) +
        absMomentRatio 6 σ * ζ ^ 6 / (720 * 2 ^ 2) +
        edgeworthUm 2 σ ζ / (2 * (1 - edgeworthUpperUm 2 σ c) ^ 2)) ^ 3 :=
      pow_nonneg hW_nn 3
    calc (1 / 6 : ℝ) * Real.exp _ * _ ^ 3
        ≤ ((1 / 6 : ℝ) * 3) * (1e-5 : ℝ) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_top (by norm_num)) hcub h3nn (by norm_num)
      _ ≤ 1e-14 := by norm_num
  have hexp_le : Real.exp (-ζ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ζ])
  have hlam_sum_nn : 0 ≤ edgeworthLambda5' 2 σ c ζ +
      edgeworthLambda6' 2 σ c ζ + edgeworthLambda7' 2 σ c ζ := by
    have h5 : 0 ≤ edgeworthLambda5' 2 σ c ζ := by rw [edgeworthLambda5'_apply]; positivity
    have h6 : 0 ≤ edgeworthLambda6' 2 σ c ζ := by rw [edgeworthLambda6'_apply]; positivity
    have h7 : 0 ≤ edgeworthLambda7' 2 σ c ζ := by
      rw [edgeworthLambda7'_apply]
      have hUm_nn : 0 ≤ edgeworthUm 2 σ ζ := by rw [edgeworthUm_apply]; positivity
      positivity
    linarith
  calc Real.exp (-ζ ^ 2 / 2) * (edgeworthLambda5' 2 σ c ζ +
        edgeworthLambda6' 2 σ c ζ + edgeworthLambda7' 2 σ c ζ)
      ≤ 1 * (1e-3 + 1e-9 + 1e-14) :=
        mul_le_mul hexp_le (by linarith [hlam5, hlam6, hlam7]) hlam_sum_nn zero_le_one
    _ ≤ 1 / 100 := by norm_num

/-- **Counterexample to unguarded `thm:edgeworth` (`eqn:edgeworth_bound`) when
$c\sqrt{\log m} > \pi B_m$**: for $m = 2$, $\sigma = 1 / 10$, and
$c = 10\pi B_2 / \sqrt{\log 2}$, both $0 \le c$ and $U^2(c) < 1$ hold, yet `edgeworthBound`
falls below `edgeworthRemainder 2 (1 / 10) 0` and $\sup_y R_2(y)$ by more than `6.8`. -/
theorem erratum_large_c_thm_edgeworth_bound :
    ∃ (m : ℕ) (σ c : ℝ),
      1 ≤ m ∧ 0 < σ ∧ 0 ≤ c ∧ edgeworthUpperUm m σ c < 1 ∧
      edgeworthBound m σ c < edgeworthRemainder m σ ((0 : ℤ) / stdScale m σ) ∧
      edgeworthBound m σ c < sSup (Set.range fun k : ℤ ↦
        edgeworthRemainder m σ ((k : ℝ) / stdScale m σ)) := by
  let σ : ℝ := 1 / 10
  let B : ℝ := stdScale 2 σ
  let c : ℝ := 10 * Real.pi * B / Real.sqrt (Real.log 2)
  obtain ⟨hB_pos, hB_le, hc_nn, hcZ, _, hUm_lt, hE_lt⟩ := tenth_counterexample_params
  have hB_ne : B ≠ 0 := by dsimp [B]; exact hB_pos.ne'
  have hσ : (0 : ℝ) < σ := by dsimp [σ]; norm_num
  have hB_def : B = stdScale 2 σ := rfl
  have hκ_pos := cumulant_two_discreteGaussian_pos hσ
  have hb_pos : 0 < Real.pi * B := mul_pos Real.pi_pos hB_pos
  have h10pi : 10 * Real.pi ≤ 32 := by linarith [Real.pi_lt_d2]
  have h10b_le : 10 * Real.pi * B ≤ 1e-8 :=
    (mul_le_mul h10pi hB_le hB_pos.le (by norm_num)).trans (by norm_num)
  let gTail : ℝ → ℝ :=
    fun ζ ↦ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * 2))
  obtain ⟨hg_int_raw, hg_Ioi⟩ := edgeworth_tail_integral_eq_large (m := 2) (by decide) hσ
  rw [Nat.cast_ofNat] at hg_int_raw hg_Ioi
  have hg_int : Integrable gTail := hg_int_raw
  let E0 : ℝ := (1 / B) * ((1 / Real.sqrt (2 * Real.pi)) *
    (1 + cumulantRatio 4 σ / (24 * 2) * 3))
  have hE0_eq : (1 / (Real.pi * B)) * ∫ ζ in Ioi (0 : ℝ), gTail ζ = E0 := hg_Ioi
  have hsplit_Ioi : (∫ ζ in (0 : ℝ)..(10 * Real.pi * B), gTail ζ) +
      ∫ ζ in Ioi (10 * Real.pi * B), gTail ζ = ∫ ζ in Ioi (0 : ℝ), gTail ζ := by
    have hunion : Ioc (0 : ℝ) (10 * Real.pi * B) ∪ Ioi (10 * Real.pi * B) = Ioi 0 :=
      Ioc_union_Ioi_eq_Ioi (by positivity)
    have hdisj : Disjoint (Ioc (0 : ℝ) (10 * Real.pi * B)) (Ioi (10 * Real.pi * B)) :=
      Ioc_disjoint_Ioi_same
    rw [intervalIntegral.integral_of_le (by positivity),
      ← setIntegral_union hdisj measurableSet_Ioi
        (hg_int.integrableOn.mono_set Ioc_subset_Ioi_self)
        (hg_int.integrableOn.mono_set (Ioi_subset_Ioi (by positivity))),
      hunion]
  have hgt_0 : ∀ ζ ∈ Icc (0 : ℝ) (10 * Real.pi * B), 0.99 ≤ gTail ζ := by
    rintro ζ ⟨hζ1, hζ2⟩
    have hζ_le : ζ ≤ 1e-8 := hζ2.trans h10b_le
    have hζ2 : ζ ^ 2 ≤ 1e-16 := (pow_le_pow_left₀ hζ1 hζ_le 2).trans (by norm_num)
    have hexp : 0.99 ≤ Real.exp (-ζ ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (-ζ ^ 2 / 2), hζ2]
    have hlam4 := (cumulantRatio_four_pos hσ).le
    have hpoly : 1 ≤ 1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * 2) := by
      have : 0 ≤ cumulantRatio 4 σ * ζ ^ 4 / (24 * 2) := by positivity
      linarith
    dsimp only [gTail]
    calc (0.99 : ℝ) = 0.99 * 1 := by ring
      _ ≤ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * 2)) :=
        mul_le_mul hexp hpoly zero_le_one (Real.exp_pos _).le
  have hg_cont : Continuous gTail := by dsimp only [gTail]; fun_prop
  have hint_0_10b : 9.9 ≤ (1 / (Real.pi * B)) * ∫ ζ in (0 : ℝ)..(10 * Real.pi * B), gTail ζ := by
    have hm := intervalIntegral.integral_mono_on (by positivity : 0 ≤ 10 * Real.pi * B)
      ((continuous_const : Continuous fun _ : ℝ ↦ (0.99 : ℝ)).intervalIntegrable (μ := volume)
        _ _)
      (hg_cont.intervalIntegrable (μ := volume) _ _) hgt_0
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    calc (9.9 : ℝ) = (1 / (Real.pi * B)) * (10 * Real.pi * B * 0.99) := by
          field_simp [Real.pi_ne_zero, hB_ne]; ring
      _ ≤ (1 / (Real.pi * B)) * ∫ ζ in (0 : ℝ)..(10 * Real.pi * B), gTail ζ :=
          mul_le_mul_of_nonneg_left hm (by positivity)
  have hT1 : (1 / (Real.pi * B)) * ∫ ζ in Ioi (c * Real.sqrt (Real.log 2)), gTail ζ ≤
      E0 - 9.9 := by
    rw [hcZ, ← hE0_eq, ← hsplit_Ioi, mul_add]
    linarith [hint_0_10b]
  have hpre_eq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (Real.pi *
      cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ))) =
      1 / (Real.pi * B) := by
    have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
    have hB_fac : B = (2 : ℝ) ^ (1 / 2 : ℝ) *
        cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ) := by
      rw [hB_def, stdScale_apply, ← cumulant_two_eq_variance (by simp), Nat.cast_ofNat,
        Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have h2_ne : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have hκ_ne : cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hκ_pos _).ne'
    rw [hB_fac, Real.rpow_neg zero_le_two]
    field_simp [Real.pi_ne_zero, h2_ne, hκ_ne]
  let rhsFn : ℝ → ℝ := fun ζ ↦ Real.exp (-ζ ^ 2 / 2) *
    (edgeworthLambda5' 2 σ c ζ + edgeworthLambda6' 2 σ c ζ + edgeworthLambda7' 2 σ c ζ)
  have hrhs_cont : Continuous rhsFn := by
    dsimp only [rhsFn]
    simp_rw [edgeworthLambda5'_apply, edgeworthLambda6'_apply, edgeworthLambda7'_apply,
      edgeworthUm_apply]
    fun_prop
  have hrhs_le : ∀ ζ ∈ Icc (0 : ℝ) (10 * Real.pi * B), rhsFn ζ ≤ 1 / 100 := tenth_rhsFn_le
  have hT2 : (1 / (Real.pi * B)) * ∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log 2)), rhsFn ζ ≤
      1 / 10 := by
    rw [hcZ]
    have hm := intervalIntegral.integral_mono_on (by positivity : 0 ≤ 10 * Real.pi * B)
      (hrhs_cont.intervalIntegrable (μ := volume) _ _)
      ((continuous_const : Continuous fun _ : ℝ ↦ (1 / 100 : ℝ)).intervalIntegrable (μ := volume)
        _ _) hrhs_le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    calc (1 / (Real.pi * B)) * ∫ ζ in (0 : ℝ)..(10 * Real.pi * B), rhsFn ζ
        ≤ (1 / (Real.pi * B)) * (10 * Real.pi * B * (1 / 100)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 1 / 10 := by field_simp [Real.pi_ne_zero, hB_ne]; ring
  have hbound_lt : edgeworthBound 2 σ c < E0 - 1 := by
    rw [edgeworthBound_apply, Nat.cast_ofNat, hpre_eq]
    have hsum_lt : (1 / (Real.pi * B)) * (∫ ζ in Ioi (c * Real.sqrt (Real.log 2)), gTail ζ) +
        (1 / (Real.pi * B)) * (∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log 2)), rhsFn ζ) +
        Real.exp (-c ^ 2 / 2 * Real.log 2 +
          ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * c ^ 3 *
            absMomentRatio 3 σ * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ))) <
        (E0 - 9.9) + (1 / 10) + 2 :=
      add_lt_add_of_le_of_lt (add_le_add hT1 hT2) hE_lt
    exact hsum_lt.trans_le (by linarith)
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have hrem_ge : E0 - 1 ≤ edgeworthRemainder 2 σ ((0 : ℤ) / stdScale 2 σ) := by
    rw [edgeworthRemainder_apply, Nat.cast_ofNat, Int.cast_zero, zero_div]
    simp only [neg_zero, zero_div, Real.exp_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      sub_zero, zero_pow (by decide : 4 ≠ 0), add_zero]
    have hp : (Measure.pi fun _ : Fin 2 ↦ discreteGaussianMeasure 0 σ).real
        {x : Fin 2 → ℤ | (∑ i : Fin 2, (x i : ℝ)) / stdScale 2 σ = 0} ≤ 1 := measureReal_le_one
    have hE0_eq' : (1 / stdScale 2 σ) * (1 / Real.sqrt (2 * Real.pi)) *
        (1 + cumulantRatio 4 σ / (24 * 2) * 3) = E0 := by
      dsimp [E0, B]; ring
    rw [hE0_eq']
    have hsub : E0 - (Measure.pi fun _ : Fin 2 ↦ discreteGaussianMeasure 0 σ).real
        {x : Fin 2 → ℤ | (∑ i : Fin 2, (x i : ℝ)) / stdScale 2 σ = 0} ≤
        |(Measure.pi fun _ : Fin 2 ↦ discreteGaussianMeasure 0 σ).real
          {x : Fin 2 → ℤ | (∑ i : Fin 2, (x i : ℝ)) / stdScale 2 σ = 0} - E0| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  refine ⟨2, σ, c, by decide, hσ, hc_nn, hUm_lt.trans (by norm_num),
    hbound_lt.trans_le hrem_ge, ?_⟩
  exact (hbound_lt.trans_le hrem_ge).trans_le
    (le_csSup (edgeworthRemainder_bddAbove_large (by decide : 1 ≤ 2) hσ) ⟨0, rfl⟩)

end LargeThresholdCounterexamples

end Papers.arxiv_2606_29835

end
