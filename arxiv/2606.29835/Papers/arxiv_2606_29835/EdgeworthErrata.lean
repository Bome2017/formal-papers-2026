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
import Papers.arxiv_2606_29835.CumulantBenchmarks
import TauCeti.Probability.Distributions.DiscreteGaussian.Moments

/-!
# Edgeworth Negative-Threshold Counterexamples (`c < 0`)

This module formalizes compiling counterexamples on genuine discrete Gaussian carriers for the
omitted $0 \le c$ guard in Item 3 of `README.md#formalization-notes` for Su, Su, and Wang (*A
Sieve-Accelerated
Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial Census*,
`arXiv:2606.29835v1`):

- `erratum_neg_c_lemma_omega3`: at $m = 2$, $\sigma = 1$, $c = -1$, $U^2(c) < 1$ holds yet the
  oriented central integral reverses sign and makes `lemma: omega3` false.
- `erratum_neg_c_thm_edgeworth_bound`: choosing $c \in (-10, -1)$ with
  $U^2(c) = 9999/10000 < 1$ makes `edgeworthBound 2 1 c < 0`, violating `eqn:edgeworth_bound`.

Counterexamples for the omitted upper guard $c\sqrt{\log m} \le \pi B_m$ live in
`EdgeworthLargeErrata.lean`.

## Main declarations

- `Papers.arxiv_2606_29835.erratum_neg_c_lemma_omega3`
- `Papers.arxiv_2606_29835.erratum_neg_c_thm_edgeworth_bound`

## Source correspondence

- `arxiv_sections/06_theory.tex` (`thm:edgeworth`, `eqn:edgeworth_bound`) and
  `arxiv_sections/08_appendix.tex` (`lemma: omega3`).

## Formalization Notes

See `README.md#formalization-notes` Item 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_29835

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Topology

/-! ### Discrete Gaussian and Taylor helpers -/

section Helpers

private lemma gaussianLatticeSum_zero_ge_one (s : ℝ) (hs : s ≠ 0) :
    1 ≤ Real.gaussianLatticeSum 0 s := by
  rw [Real.gaussianLatticeSum_def]
  simpa using (Real.hasSum_gaussianLatticeSum 0 hs).summable.le_tsum (0 : ℤ)
    fun _ _ ↦ by positivity

private lemma gaussianLatticeSum_zero_one_lt_three :
    Real.gaussianLatticeSum 0 1 < 3 := by
  let f : ℤ → ℝ := fun k ↦ Real.exp (-(k : ℝ) ^ 2 / 2)
  have hsumm : Summable f := by
    simpa [f] using (Real.hasSum_gaussianLatticeSum 0 one_ne_zero).summable
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k : ℤ ↦ by simp [f]) hsumm
  have hpnat : (∑' k : ℕ+, f (k : ℤ)) =
      ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) ^ 2 / 2) :=
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℤ))).trans
      (tsum_congr fun n ↦ by simp only [f]; push_cast; rfl)
  have hsumm_nat : Summable fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) ^ 2 / 2) := by
    have hfn : (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) ^ 2 / 2)) =
        fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) := by
      ext n; simp [f]
    rw [hfn]
    exact hsumm.comp_injective fun _ _ h ↦ by omega
  have hexp_half : Real.exp (-1 / 2) < 0.62 := by
    have hsq : Real.exp (-1 / 2) ^ 2 < (0.62 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      exact Real.exp_neg_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (-1 / 2)]
  have hexp_three_halves : Real.exp (-3 / 2) < 0.23 := by
    have hsq : Real.exp (-3 / 2) ^ 2 < (0.23 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul,
        show (2 : ℕ) * (-3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
      have hpow : Real.exp (-1) ^ 3 < (0.37 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (Real.exp_neg_one_lt_d9.trans (by norm_num))
          (Real.exp_pos (-1)).le (by decide)
      exact hpow.trans (by norm_num)
    nlinarith [Real.exp_pos (-3 / 2)]
  have hterm_le (n : ℕ) :
      Real.exp (-((n : ℝ) + 1) ^ 2 / 2) ≤ (0.62 : ℝ) * (0.23 : ℝ) ^ n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq_ge : (1 : ℝ) + 3 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rcases n with _ | n
      · norm_num
      · push_cast; nlinarith
    have hexp_le : Real.exp (-((n : ℝ) + 1) ^ 2 / 2) ≤
        Real.exp (-1 / 2) * Real.exp (-3 / 2) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      linarith
    exact hexp_le.trans (mul_le_mul hexp_half.le
      (pow_le_pow_left₀ (Real.exp_pos _).le hexp_three_halves.le n)
      (pow_nonneg (Real.exp_pos _).le n) (by norm_num))
  have hgeom : Summable fun n : ℕ ↦ (0.62 : ℝ) * (0.23 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_le : (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) ^ 2 / 2)) ≤ 62 / 77 := by
    calc (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) ^ 2 / 2))
        ≤ ∑' n : ℕ, (0.62 : ℝ) * (0.23 : ℝ) ^ n :=
          hsumm_nat.tsum_le_tsum hterm_le hgeom
      _ = 0.62 / (1 - 0.23) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      _ = 62 / 77 := by norm_num
  have hsum_eq : Real.gaussianLatticeSum 0 1 =
      1 + 2 * ∑' n : ℕ, Real.exp (-((n : ℝ) + 1) ^ 2 / 2) := by
    rw [Real.gaussianLatticeSum_def]
    have hZ : (∑' n : ℤ, Real.exp (-((n : ℝ) - 0) ^ 2 / (2 * 1 ^ 2))) = ∑' n : ℤ, f n :=
      tsum_congr fun n ↦ by simp [f]
    rw [hZ, hsplit, hpnat]; simp [f]
  linarith

private lemma edgeworthRemainder_bddAbove {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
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

private lemma cos_taylor4_bounds (x : ℝ) :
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

private lemma exp_neg_taylor3_bounds {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have h1 : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ Real.exp (-y) := fun y _ ↦ by
    linarith [Real.add_one_le_exp (-y)]
  have h2_fn : ∀ y : ℝ, 0 ≤ y → Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    let f : ℝ → ℝ := fun y ↦ 1 - y + y ^ 2 / 2 - Real.exp (-y)
    have hfd (y : ℝ) : HasDerivAt f (Real.exp (-y) - (1 - y)) y := by
      have h1' := ((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add
        ((hasDerivAt_pow 2 y).div_const 2)
      exact (h1'.sub (hasDerivAt_neg y).exp).congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ ↦ (hfd y).continuousAt
      |>.continuousWithinAt) (fun y _ ↦ (hfd y).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by rw [(hfd y).deriv]; linarith [h1 y (interior_subset hy)]
    intro y hy; have := hmono (by simp : (0 : ℝ) ∈ Ici 0) hy hy
    simp only [f, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, neg_zero,
      Real.exp_zero, sub_self] at this
    linarith
  have h3_fn : ∀ y : ℝ, 0 ≤ y → 1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
    let g : ℝ → ℝ := fun y ↦ Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6)
    have hgd (y : ℝ) : HasDerivAt g (1 - y + y ^ 2 / 2 - Real.exp (-y)) y := by
      have h1' := (((hasDerivAt_const y 1).sub (hasDerivAt_id y)).add
        ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)
      exact ((hasDerivAt_neg y).exp.sub h1').congr_deriv (by ring)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ ↦ (hgd y).continuousAt
      |>.continuousWithinAt) (fun y _ ↦ (hgd y).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by rw [(hgd y).deriv]; linarith [h2_fn y (interior_subset hy)]
    intro y hy; have := hmono (by simp : (0 : ℝ) ∈ Ici 0) hy hy
    simp only [g, neg_zero, Real.exp_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      add_zero, zero_pow (by decide : 3 ≠ 0), sub_self] at this
    linarith
  exact ⟨h3_fn u hu, h2_fn u hu⟩

private lemma discreteGaussianCharFun_re_even_pow_bounds {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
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
      have hb := (cos_taylor4_bounds (t * (k : ℝ))).1; rw [mul_pow] at hb; linarith
    rw [integral_sub (integrable_const 1) (hi2.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, ← hκ2] at hm
    linarith
  · have hm := integral_mono hcos hhi fun k ↦ by
      have hb := (cos_taylor4_bounds (t * (k : ℝ))).2; rw [mul_pow, mul_pow] at hb; linarith
    rw [integral_add hlo (hi4.const_mul _), integral_sub (integrable_const 1) (hi2.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, ← hκ2]
      at hm
    linarith

private lemma intervalIntegral_pow_four_ge {Z : ℝ} (hZ : 0 ≤ Z) :
    (Z / 2) * (Z / 2) ^ 4 ≤ ∫ ζ in (0 : ℝ)..Z, ζ ^ 4 := by
  have hc : Continuous fun ζ : ℝ ↦ ζ ^ 4 := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (Z / 2))
    (hc.intervalIntegrable (μ := volume) (Z / 2) Z)
  have h1 : 0 ≤ ∫ ζ in (0 : ℝ)..(Z / 2), ζ ^ 4 :=
    intervalIntegral.integral_nonneg (by linarith) fun ζ _ ↦ by positivity
  have h2 : (Z / 2) * (Z / 2) ^ 4 ≤ ∫ ζ in (Z / 2)..Z, ζ ^ 4 := by
    have hm := intervalIntegral.integral_mono_on (by linarith : Z / 2 ≤ Z)
      ((continuous_const : Continuous fun _ : ℝ ↦ (Z / 2) ^ 4).intervalIntegrable _ _)
      (hc.intervalIntegrable (μ := volume) (Z / 2) Z)
      fun ζ hζ ↦ pow_le_pow_left₀ (by linarith) hζ.1 4
    simpa [intervalIntegral.integral_const, smul_eq_mul,
      show Z - Z / 2 = Z / 2 by ring] using hm
  linarith

private lemma edgeworth_tail_integral_eq {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (_hσ : 0 < σ) :
    let gTail : ℝ → ℝ :=
      fun ζ ↦ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 σ * ζ ^ 4 / (24 * (m : ℝ)))
    Integrable gTail ∧
      ∫ ζ : ℝ, gTail ζ = 2 * Real.pi * ((1 / Real.sqrt (2 * Real.pi)) *
        (1 + cumulantRatio 4 σ / (24 * (m : ℝ)) * 3)) := by
  intro gTail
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
  exact ⟨hg_int, hg_val⟩

end Helpers

/-! ### Counterexamples when $c < 0$ (`lemma: omega3` and `thm:edgeworth`) -/

section NegThresholdCounterexamples

private lemma dgauss_one_sixth_raw_lt :
    ∑' k : ℤ, (k : ℝ) ^ 6 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 42 := by
  let f : ℤ → ℝ := fun k ↦ (k : ℝ) ^ 6 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2))
  have hsumm : Summable f := Real.summable_pow_mul_exp_neg_sub_sq 6 0 one_ne_zero
  have hev (k : ℤ) : f (-k) = f k := by
    simp only [f, Int.cast_neg, sub_zero, neg_sq]
    rw [show ((-k : ℝ) ^ 6) = (k : ℝ) ^ 6 by ring]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat hev hsumm
  have hpnat : (∑' k : ℕ+, f (k : ℤ)) =
      ∑' n : ℕ, ((n : ℝ) + 1) ^ 6 * Real.exp (-((n : ℝ) + 1) ^ 2 / 2) :=
    (tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n : ℤ))).trans
      (tsum_congr fun n ↦ by simp only [f]; push_cast; simp)
  have hsumm_nat : Summable fun n : ℕ ↦
      ((n : ℝ) + 1) ^ 6 * Real.exp (-((n : ℝ) + 1) ^ 2 / 2) := by
    refine (hsumm.comp_injective (add_left_injective 1 |>.comp Nat.cast_injective)).congr
      fun n ↦ by simp only [Function.comp_apply, f]; push_cast; simp
  have hpeel := hsumm_nat.sum_add_tsum_nat_add 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hpeel
  norm_num at hpeel
  have hshift : (∑' n : ℕ, ((n : ℝ) + 3 + 1) ^ 6 * Real.exp (-((n : ℝ) + 3 + 1) ^ 2 / 2)) =
      ∑' n : ℕ, ((n : ℝ) + 4) ^ 6 * Real.exp (-((n : ℝ) + 4) ^ 2 / 2) :=
    tsum_congr fun n ↦ by ring_nf
  have hexp1 : Real.exp (-1) < 0.37 := Real.exp_neg_one_lt_d9.trans (by norm_num)
  have hexp_half : Real.exp (-1 / 2) < 0.62 := by
    have hsq : Real.exp (-1 / 2) ^ 2 < (0.62 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith
    nlinarith [Real.exp_pos (-1 / 2)]
  have hexp_two : Real.exp (-2) < 0.14 := by
    rw [show (-2 : ℝ) = ((2 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ hexp1 (Real.exp_pos (-1)).le (by decide)).trans (by norm_num)
  have hexp_nine_halves : Real.exp (-9 / 2) < 0.012 := by
    have hsq : Real.exp (-9 / 2) ^ 2 < (0.012 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul,
        show (2 : ℕ) * (-9 / 2 : ℝ) = ((9 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ hexp1 (Real.exp_pos (-1)).le (by decide)).trans (by norm_num)
    nlinarith [Real.exp_pos (-9 / 2)]
  have hexp_four : Real.exp (-4) ≤ 1 / 50 := by
    rw [show (-4 : ℝ) = ((4 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos (-1)).le hexp1.le 4).trans (by norm_num)
  have hexp_eight : Real.exp (-8) ≤ 1 / 2000 := by
    rw [show (-8 : ℝ) = ((2 : ℕ) : ℝ) * (-4) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos (-4)).le hexp_four 2).trans (by norm_num)
  have hpoly (n : ℕ) : ((n : ℝ) + 4) ^ 6 ≤ 4096 * (4 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show 4096 * (4 : ℝ) ^ (n + 1) = 4 * (4096 * (4 : ℝ) ^ n) by ring, Nat.cast_succ]
      have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (n : ℝ) + 1 + 4 ≤ (5 / 4 : ℝ) * ((n : ℝ) + 4) := by linarith
      have hpow := pow_le_pow_left₀ (by linarith) h1 6
      rw [mul_pow] at hpow
      exact (hpow.trans (mul_le_mul_of_nonneg_right (by norm_num : (5 / 4 : ℝ) ^ 6 ≤ 4)
        (by positivity))).trans (by linarith)
  have hterm (n : ℕ) :
      ((n : ℝ) + 4) ^ 6 * Real.exp (-((n : ℝ) + 4) ^ 2 / 2) ≤
        (4096 / 2000 : ℝ) * (4 / 50 : ℝ) ^ n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hexp_le : Real.exp (-((n : ℝ) + 4) ^ 2 / 2) ≤ (1 / 2000 : ℝ) * (1 / 50 : ℝ) ^ n := by
      have hsq : (16 : ℝ) + 8 * (n : ℝ) ≤ ((n : ℝ) + 4) ^ 2 := by nlinarith
      have hle : Real.exp (-((n : ℝ) + 4) ^ 2 / 2) ≤ Real.exp (-8) * Real.exp (-4) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        linarith
      exact hle.trans (mul_le_mul hexp_eight
        (pow_le_pow_left₀ (Real.exp_pos (-4)).le hexp_four n) (by positivity) (by norm_num))
    calc ((n : ℝ) + 4) ^ 6 * Real.exp (-((n : ℝ) + 4) ^ 2 / 2)
        ≤ (4096 * (4 : ℝ) ^ n) * ((1 / 2000 : ℝ) * (1 / 50 : ℝ) ^ n) :=
          mul_le_mul (hpoly n) hexp_le (by positivity) (by positivity)
      _ = (4096 / 2000 : ℝ) * ((4 : ℝ) ^ n * (1 / 50 : ℝ) ^ n) := by ring
      _ = (4096 / 2000 : ℝ) * (4 / 50 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hgeom : Summable fun n : ℕ ↦ (4096 / 2000 : ℝ) * (4 / 50 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumm_tail : Summable fun n : ℕ ↦
      ((n : ℝ) + 4) ^ 6 * Real.exp (-((n : ℝ) + 4) ^ 2 / 2) :=
    hgeom.of_nonneg_of_le (fun _ ↦ by positivity) hterm
  have htail : (∑' n : ℕ, ((n : ℝ) + 4) ^ 6 * Real.exp (-((n : ℝ) + 4) ^ 2 / 2)) ≤ 2.3 := by
    calc (∑' n : ℕ, ((n : ℝ) + 4) ^ 6 * Real.exp (-((n : ℝ) + 4) ^ 2 / 2))
        ≤ ∑' n : ℕ, (4096 / 2000 : ℝ) * (4 / 50 : ℝ) ^ n :=
          hsumm_tail.tsum_le_tsum hterm hgeom
      _ = (4096 / 2000 : ℝ) / (1 - 4 / 50) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      _ ≤ 2.3 := by norm_num
  have hf0 : f 0 = 0 := by simp [f]
  change ∑' n : ℤ, f n < 42
  rw [hsplit, hf0, zero_add, hpnat, ← hpeel, hshift, nsmul_eq_mul, Nat.cast_ofNat]
  nlinarith

private lemma cumulant_two_dgauss_one_gt :
    (2 / 5 : ℝ) < cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) := by
  have hZ_lt : Real.gaussianLatticeSum 0 1 < 3 := gaussianLatticeSum_zero_one_lt_three
  have hZ_pos : 0 < Real.gaussianLatticeSum 0 1 := Real.gaussianLatticeSum_pos 0 one_ne_zero
  have hsumm : Summable fun k : ℤ ↦
      (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2)) :=
    Real.summable_pow_mul_exp_neg_sub_sq 2 0 one_ne_zero
  have hsum_sub :
      ∑ k ∈ ({(-1 : ℤ), 1} : Finset ℤ),
          (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤
        ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2)) :=
    hsumm.sum_le_tsum ({(-1 : ℤ), 1} : Finset ℤ) (fun _ _ ↦ by positivity)
  have hexp_half : (3 / 5 : ℝ) < Real.exp (-1 / 2) := by
    have hsq : (3 / 5 : ℝ) ^ 2 < Real.exp (-1 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      exact (by norm_num : (9 / 25 : ℝ) < 0.36787944116).trans Real.exp_neg_one_gt_d9
    nlinarith [Real.exp_pos (-1 / 2)]
  have hpair : ∑ k ∈ ({(-1 : ℤ), 1} : Finset ℤ),
      (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2)) = 2 * Real.exp (-1 / 2) := by
    rw [Finset.sum_pair (by decide)]; norm_num; ring
  rw [cumulant_two_discreteGaussian zero_lt_one,
    integral_pow_intCast_discreteGaussianMeasure 0 zero_lt_one 2]
  exact (lt_div_iff₀ hZ_pos).mpr (by linarith)

private lemma cumulant_two_dgauss_one_lt :
    cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) < 42 := by
  have hZ_ge := gaussianLatticeSum_zero_ge_one 1 one_ne_zero
  have hmono : ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤
      ∑' k : ℤ, (k : ℝ) ^ 6 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2)) :=
    (Real.summable_pow_mul_exp_neg_sub_sq 2 0 one_ne_zero).tsum_le_tsum (fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := by
          have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
          have h4 := pow_le_pow_left₀ zero_le_one this 4
          have heq : |(k : ℝ)| ^ 4 = (k : ℝ) ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
          linarith
        calc (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2))
            ≤ ((k : ℝ) ^ 2 * (k : ℝ) ^ 4) *
                Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
              gcongr; nlinarith [sq_nonneg (k : ℝ)]
          _ = (k : ℝ) ^ 6 * Real.exp (-((k : ℝ) - 0) ^ 2 / (2 * (1 : ℝ) ^ 2)) := by ring)
      (Real.summable_pow_mul_exp_neg_sub_sq 6 0 one_ne_zero)
  rw [cumulant_two_discreteGaussian zero_lt_one,
    integral_pow_intCast_discreteGaussianMeasure 0 zero_lt_one 2]
  exact (div_le_self (tsum_nonneg fun _ ↦ by positivity) hZ_ge).trans_lt
    (hmono.trans_lt dgauss_one_sixth_raw_lt)

private lemma log_two_bounds : (0.69 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.7 :=
  ⟨(by norm_num : (0.69 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9,
    Real.log_two_lt_d9.trans (by norm_num)⟩

private lemma absMomentRatio_six_one_lt : absMomentRatio 6 1 < 660 := by
  have hZ_ge := gaussianLatticeSum_zero_ge_one 1 one_ne_zero
  have hnum_lt : (∫ k : ℤ, |(k : ℝ)| ^ 6 ∂discreteGaussianMeasure 0 1) < 42 := by
    have heq : (fun k : ℤ ↦ |(k : ℝ)| ^ 6) = fun k : ℤ ↦ (k : ℝ) ^ 6 := funext fun k ↦ by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [heq, integral_pow_intCast_discreteGaussianMeasure 0 zero_lt_one 6]
    exact (div_le_self (tsum_nonneg fun _ ↦ by positivity) hZ_ge).trans_lt
      dgauss_one_sixth_raw_lt
  have hκ := cumulant_two_dgauss_one_gt
  rw [absMomentRatio_apply, show ((6 : ℕ) : ℝ) / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hκ3 : (2 / 5 : ℝ) ^ 3 <
      cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) ^ 3 :=
    pow_lt_pow_left₀ hκ (by norm_num) (by decide)
  have hdiv : (∫ k : ℤ, |(k : ℝ)| ^ 6 ∂discreteGaussianMeasure 0 1) /
      cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) ^ 3 < 42 / (2 / 5 : ℝ) ^ 3 := by
    refine lt_of_lt_of_le (div_lt_div_of_pos_right hnum_lt (by positivity)) ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hκ3.le
  exact hdiv.trans (by norm_num)

private lemma absMomentRatio_four_one_lt : absMomentRatio 4 1 < 3.001 := by
  have hlam := fact_lambda_4.2.2.2.1
  rw [absMomentRatio_four_eq zero_lt_one]
  linarith [(abs_lt.mp hlam).2]

private lemma edgeworthUpperUm_two_one_neg_one_lt : edgeworthUpperUm 2 1 (-1) < 1 / 4 := by
  rw [edgeworthUpperUm_apply, Nat.cast_ofNat]
  obtain ⟨hlog_lo, hlog_hi⟩ := log_two_bounds
  have hlog_nn : 0 ≤ Real.log 2 := by linarith
  have hk4 := absMomentRatio_four_one_lt
  have hk4_nn := absMomentRatio_nonneg 4 1
  have hk6 := absMomentRatio_six_one_lt
  have hk6_nn := absMomentRatio_nonneg 6 1
  have h1 : (-1 : ℝ) ^ 2 * (Real.log 2 / (2 * (2 : ℝ))) < 0.7 / 4 := by linarith
  have h2 : (-1 : ℝ) ^ 4 * (absMomentRatio 4 1 / 24) * (Real.log 2 / 2) ^ 2 ≤
      (3.001 / 24) * (0.35 : ℝ) ^ 2 := by
    have hsq : (Real.log 2 / 2) ^ 2 ≤ (0.35 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul]
    exact mul_le_mul (by linarith) hsq (by positivity) (by positivity)
  have h3 : (-1 : ℝ) ^ 6 * (absMomentRatio 6 1 / 720) * (Real.log 2 / 2) ^ 3 ≤
      (660 / 720) * (0.35 : ℝ) ^ 3 := by
    have hcb : (Real.log 2 / 2) ^ 3 ≤ (0.35 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [show (-1 : ℝ) ^ 6 = 1 by norm_num, one_mul]
    exact mul_le_mul (by linarith) hcb (by positivity) (by positivity)
  linarith

/-- **Counterexample to unguarded `lemma: omega3` when $c < 0$**: for $m = 2$, $\sigma = 1$,
and $c = -1$, the condition $U^2(-1) < 1$ holds, yet the oriented integrals from $0$ to
$c\sqrt{\log 2}$ flip direction and make the right-hand side strictly smaller than
`edgeworthLambda3 2 1 (-1)`. -/
theorem erratum_neg_c_lemma_omega3 :
    ∃ (m : ℕ) (σ c : ℝ),
      1 ≤ m ∧ 0 < σ ∧ edgeworthUpperUm m σ c < 1 ∧
      (1 / (Real.pi * stdScale m σ)) *
          ∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log m)), Real.exp (-ζ ^ 2 / 2) *
            (edgeworthLambda5' m σ c ζ + edgeworthLambda6' m σ c ζ +
              edgeworthLambda7' m σ c ζ) <
        edgeworthLambda3 m σ c := by
  have hUm := edgeworthUpperUm_two_one_neg_one_lt
  refine ⟨2, 1, -1, by decide, zero_lt_one, hUm.trans (by norm_num), ?_⟩
  rw [Nat.cast_ofNat]
  have := isProbabilityMeasure_discreteGaussianMeasure 0 zero_lt_one
  let Z : ℝ := Real.sqrt (Real.log 2)
  have hlog_pos : (0.69 : ℝ) < Real.log 2 := log_two_bounds.1
  have hlog_lt : Real.log 2 < 0.7 := log_two_bounds.2
  have hZ_sq : Z ^ 2 = Real.log 2 := Real.sq_sqrt (by linarith [hlog_pos])
  have hZ_pos : 0 < Z := Real.sqrt_pos.mpr (by linarith [hlog_pos])
  let lhsFn : ℝ → ℝ := fun ζ ↦
    |Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 1 * ζ ^ 4 / (24 * (2 : ℝ))) -
      (discreteGaussianCharFun 1 ((ζ / stdScale 2 1 : ℝ) : ℂ) ^ 2).re|
  let rhsFn : ℝ → ℝ := fun ζ ↦
    Real.exp (-ζ ^ 2 / 2) *
      (edgeworthLambda5' 2 1 (-1) ζ + edgeworthLambda6' 2 1 (-1) ζ + edgeworthLambda7' 2 1 (-1) ζ)
  have hB : 0 < stdScale 2 1 := stdScale_pos (by decide) zero_lt_one
  have hB_sq : stdScale 2 1 ^ 2 =
      2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) := by
    rw [stdScale_apply, Real.sq_sqrt (mul_nonneg (by norm_num) (variance_nonneg _ _)),
      ← cumulant_two_eq_variance (by simp)]
    norm_num
  have hκ2_pos := cumulant_two_discreteGaussian_pos zero_lt_one
  have hk4_lt : absMomentRatio 4 1 < 3.001 := absMomentRatio_four_one_lt
  have hlam4 : 0 < cumulantRatio 4 1 ∧ cumulantRatio 4 1 < 1e-5 := by
    have hl := fact_lambda_4.2.2.2.1
    exact ⟨cumulantRatio_four_pos zero_lt_one, by linarith [(abs_lt.mp hl).2]⟩
  have hlam4_pos : 0 < cumulantRatio 4 1 := hlam4.1
  have hpt_lhs : ∀ ζ ∈ Icc (0 : ℝ) Z, lhsFn ζ ≤ 0.064 * ζ ^ 4 := by
    rintro ζ ⟨hζ0, hζZ⟩
    have hsq := pow_le_pow_left₀ hζ0 hζZ 2
    have hζ2 : ζ ^ 2 ≤ 0.7 := by linarith [hsq, hZ_sq, hlog_lt]
    have hb := discreteGaussianCharFun_re_even_pow_bounds zero_lt_one (ζ / stdScale 2 1)
    let r : ℝ := (discreteGaussianCharFun 1 ((ζ / stdScale 2 1 : ℝ) : ℂ)).re
    have ht2 : (ζ / stdScale 2 1) ^ 2 *
        cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) / 2 = ζ ^ 2 / 4 := by
      rw [div_pow, hB_sq]; field_simp [hκ2_pos.ne']; ring
    have hr_lo : 1 - ζ ^ 2 / 4 ≤ r := by linarith [hb.1, ht2]
    have hr_hi : r ≤ 1 - ζ ^ 2 / 4 + 0.032 * ζ ^ 4 := by
      have hk4_eq : (ζ / stdScale 2 1) ^ 4 *
          (∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 1) / 24 =
          absMomentRatio 4 1 * ζ ^ 4 / 96 := by
        rw [absMomentRatio_apply, show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num,
          Real.rpow_natCast, div_pow, show stdScale 2 1 ^ 4 = (stdScale 2 1 ^ 2) ^ 2 by ring,
          hB_sq, mul_pow]
        have h4 : (∫ k : ℤ, |(k : ℝ)| ^ 4 ∂discreteGaussianMeasure 0 1) =
            ∫ k : ℤ, (k : ℝ) ^ 4 ∂discreteGaussianMeasure 0 1 := by
          refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
          dsimp only; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rw [h4]; field_simp [hκ2_pos.ne']; ring
      have hkm : absMomentRatio 4 1 * ζ ^ 4 / 96 ≤ 0.032 * ζ ^ 4 := by
        have : absMomentRatio 4 1 / 96 ≤ 0.032 := by linarith [hk4_lt]
        calc absMomentRatio 4 1 * ζ ^ 4 / 96 = (absMomentRatio 4 1 / 96) * ζ ^ 4 := by ring
          _ ≤ 0.032 * ζ ^ 4 := by gcongr
      linarith [hb.2, ht2, hk4_eq, hkm]
    have h1z_nn : 0 ≤ 1 - ζ ^ 2 / 4 := by linarith [hζ2]
    have hr_sq_eq : (discreteGaussianCharFun 1 ((ζ / stdScale 2 1 : ℝ) : ℂ) ^ 2).re = r ^ 2 := by
      have him := discreteGaussianCharFun_im_eq_zero 1 (ζ / stdScale 2 1)
      have hcc : discreteGaussianCharFun 1 ((ζ / stdScale 2 1 : ℝ) : ℂ) = (r : ℂ) :=
        Complex.ext rfl him
      rw [hcc, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hr2_lo : 1 - ζ ^ 2 / 2 + 0.0625 * ζ ^ 4 ≤ r ^ 2 := by
      have hsq2 : (1 - ζ ^ 2 / 4) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h1z_nn hr_lo 2
      linarith [show (1 - ζ ^ 2 / 4) ^ 2 = 1 - ζ ^ 2 / 2 + 0.0625 * ζ ^ 4 by ring]
    have hr2_hi : r ^ 2 ≤ 1 - ζ ^ 2 / 2 + 0.128 * ζ ^ 4 := by
      have hr_nn : 0 ≤ r := h1z_nn.trans hr_lo
      have hsq2 : r ^ 2 ≤ (1 - ζ ^ 2 / 4 + 0.032 * ζ ^ 4) ^ 2 := pow_le_pow_left₀ hr_nn hr_hi 2
      have hexp_sq : (1 - ζ ^ 2 / 4 + 0.032 * ζ ^ 4) ^ 2 =
          1 - ζ ^ 2 / 2 +
            (0.0625 + 0.064 * (1 - ζ ^ 2 / 4) + 0.032 ^ 2 * ζ ^ 4) * ζ ^ 4 := by ring
      have hζ4 : ζ ^ 4 ≤ 0.49 := by
        calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
          _ ≤ 0.7 ^ 2 := pow_le_pow_left₀ (sq_nonneg ζ) hζ2 2
          _ = 0.49 := by norm_num
      have hcoeff : 0.0625 + 0.064 * (1 - ζ ^ 2 / 4) + 0.032 ^ 2 * ζ ^ 4 ≤ 0.128 := by
        linarith [sq_nonneg ζ, hζ4]
      have hmul : (0.0625 + 0.064 * (1 - ζ ^ 2 / 4) + 0.032 ^ 2 * ζ ^ 4) * ζ ^ 4 ≤ 0.128 * ζ ^ 4 :=
        mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hζ0 4)
      linarith [hsq2, hexp_sq, hmul]
    have hexp_b := exp_neg_taylor3_bounds (by positivity : 0 ≤ ζ ^ 2 / 2)
    have hexp_lo : 1 - ζ ^ 2 / 2 + 0.11 * ζ ^ 4 ≤ Real.exp (-ζ ^ 2 / 2) := by
      have hcube : (ζ ^ 2 / 2) ^ 3 / 6 ≤ 0.015 * ζ ^ 4 := by
        rw [show (ζ ^ 2 / 2) ^ 3 / 6 = (ζ ^ 2 / 48) * ζ ^ 4 by ring]
        have : ζ ^ 2 / 48 ≤ 0.015 := by linarith [hζ2]
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hζ0 4)
      rw [show -ζ ^ 2 / 2 = -(ζ ^ 2 / 2) by ring]
      linarith [hexp_b.1, show (ζ ^ 2 / 2) ^ 2 / 2 = 0.125 * ζ ^ 4 by ring]
    have hexp_hi : Real.exp (-ζ ^ 2 / 2) ≤ 1 - ζ ^ 2 / 2 + 0.125 * ζ ^ 4 := by
      rw [show -ζ ^ 2 / 2 = -(ζ ^ 2 / 2) by ring]
      linarith [hexp_b.2, show (ζ ^ 2 / 2) ^ 2 / 2 = 0.125 * ζ ^ 4 by ring]
    have hlam_term : 0 ≤ Real.exp (-ζ ^ 2 / 2) * (cumulantRatio 4 1 * ζ ^ 4 / (24 * 2)) ∧
        Real.exp (-ζ ^ 2 / 2) * (cumulantRatio 4 1 * ζ ^ 4 / (24 * 2)) ≤ 0.001 * ζ ^ 4 := by
      refine ⟨by positivity, ?_⟩
      have h1 : Real.exp (-ζ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ζ])
      have h2 : cumulantRatio 4 1 / (24 * 2) ≤ 0.001 := by linarith [hlam4.2]
      calc Real.exp (-ζ ^ 2 / 2) * (cumulantRatio 4 1 * ζ ^ 4 / (24 * 2))
          ≤ 1 * ((0.001 : ℝ) * ζ ^ 4) := by
            refine mul_le_mul h1 ?_ (by positivity) zero_le_one
            calc cumulantRatio 4 1 * ζ ^ 4 / (24 * 2) =
                  (cumulantRatio 4 1 / (24 * 2)) * ζ ^ 4 := by ring
              _ ≤ 0.001 * ζ ^ 4 := by gcongr
        _ = 0.001 * ζ ^ 4 := one_mul _
    dsimp only [lhsFn]
    rw [hr_sq_eq, abs_le]
    constructor <;> linarith [hr2_lo, hr2_hi, hexp_lo, hexp_hi, hlam_term.1, hlam_term.2]
  have hpt_rhs : ∀ ζ ∈ Icc (0 : ℝ) Z, 0.08 * ζ ^ 4 ≤ rhsFn ζ := by
    rintro ζ ⟨hζ0, hζZ⟩
    have hsq := pow_le_pow_left₀ hζ0 hζZ 2
    have hζ2 : ζ ^ 2 ≤ 0.7 := by linarith [hsq, hZ_sq, hlog_lt]
    have hexp_lo : (0.65 : ℝ) ≤ Real.exp (-ζ ^ 2 / 2) := by
      have := Real.add_one_le_exp (-ζ ^ 2 / 2); linarith [hζ2]
    have hden_gt : (1 : ℝ) < 1 / (1 - edgeworthUpperUm 2 1 (-1)) ^ 2 := by
      have hUm_pos : 0 < edgeworthUpperUm 2 1 (-1) := by
        rw [edgeworthUpperUm_apply, Nat.cast_ofNat]
        have hk4 := absMomentRatio_nonneg 4 1
        have hk6 := absMomentRatio_nonneg 6 1
        have h1 : 0 < (-1 : ℝ) ^ 2 * (Real.log 2 / (2 * 2)) := by
          have : 0 < Real.log 2 := by linarith [hlog_pos]
          positivity
        have h2 : 0 ≤ (-1 : ℝ) ^ 4 * (absMomentRatio 4 1 / 24) * (Real.log 2 / 2) ^ 2 := by
          positivity
        have h3 : 0 ≤ (-1 : ℝ) ^ 6 * (absMomentRatio 6 1 / 720) * (Real.log 2 / 2) ^ 3 := by
          positivity
        linarith [h1, h2, h3]
      have h1m : 0 < 1 - edgeworthUpperUm 2 1 (-1) := by linarith [hUm]
      have hsq2 : (1 - edgeworthUpperUm 2 1 (-1)) ^ 2 < 1 := by nlinarith [hUm_pos, h1m]
      exact (one_lt_div (sq_pos_of_pos h1m)).mpr hsq2
    have hk4 := absMomentRatio_nonneg 4 1
    have hk6 := absMomentRatio_nonneg 6 1
    have hk8 := absMomentRatio_nonneg 8 1
    have hk10 := absMomentRatio_nonneg 10 1
    have hk12 := absMomentRatio_nonneg 12 1
    have hUm_nn : 0 ≤ edgeworthUm 2 1 ζ := by rw [edgeworthUm_apply]; positivity
    have hlam5 : 0.125 * ζ ^ 4 ≤ edgeworthLambda5' 2 1 (-1) ζ := by
      rw [edgeworthLambda5'_apply]
      have htail : 0 ≤ absMomentRatio 6 1 * ζ ^ 6 / (720 * (2 : ℝ) ^ 2) +
          1 / (1 - edgeworthUpperUm 2 1 (-1)) ^ 2 * (absMomentRatio 6 1 * ζ ^ 6 / (48 * 2 ^ 2) +
            absMomentRatio 8 1 * ζ ^ 8 / (640 * 2 ^ 3) +
            absMomentRatio 10 1 * ζ ^ 10 / (17280 * 2 ^ 4) +
            absMomentRatio 12 1 * ζ ^ 12 / (1036800 * 2 ^ 5)) := by positivity
      have hmain : 0.125 * ζ ^ 4 ≤
          ζ ^ 4 / (8 * (2 : ℝ)) * (1 / (1 - edgeworthUpperUm 2 1 (-1)) ^ 2 + 1) := by
        calc (0.125 : ℝ) * ζ ^ 4 = (ζ ^ 4 / (8 * 2)) * 2 := by ring
          _ ≤ (ζ ^ 4 / (8 * 2)) * (1 / (1 - edgeworthUpperUm 2 1 (-1)) ^ 2 + 1) := by
              gcongr; linarith [hden_gt]
      linarith [hmain, htail]
    have hlam6 : 0 ≤ edgeworthLambda6' 2 1 (-1) ζ := by rw [edgeworthLambda6'_apply]; positivity
    have hlam7 : 0 ≤ edgeworthLambda7' 2 1 (-1) ζ := by rw [edgeworthLambda7'_apply]; positivity
    dsimp only [rhsFn]
    have h08 : 0.08 * ζ ^ 4 ≤ 0.65 * (0.125 * ζ ^ 4) := by
      calc (0.08 : ℝ) * ζ ^ 4 ≤ (0.65 * 0.125) * ζ ^ 4 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hζ0 4)
        _ = 0.65 * (0.125 * ζ ^ 4) := by ring
    exact h08.trans (mul_le_mul hexp_lo (by linarith [hlam5, hlam6, hlam7])
      (by positivity) (by positivity))
  have hcont_lhs : Continuous lhsFn := by
    dsimp only [lhsFn]
    exact ((by fun_prop : Continuous fun ζ : ℝ ↦
        Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 1 * ζ ^ 4 / (24 * (2 : ℝ)))).sub
      (Complex.continuous_re.comp
        (((differentiable_discreteGaussianCharFun zero_lt_one).continuous.comp
          (Complex.continuous_ofReal.comp (continuous_id.div_const _))).pow 2))).abs
  have hcont_rhs : Continuous rhsFn := by
    dsimp only [rhsFn]
    simp_rw [edgeworthLambda5'_apply, edgeworthLambda6'_apply, edgeworthLambda7'_apply,
      edgeworthUm_apply]
    fun_prop
  have hle1 : ∫ ζ in (0 : ℝ)..Z, lhsFn ζ ≤ 0.064 * ∫ ζ in (0 : ℝ)..Z, ζ ^ 4 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hZ_pos.le (hcont_lhs.intervalIntegrable 0 Z)
      ((by fun_prop : Continuous fun ζ : ℝ ↦ 0.064 * ζ ^ 4).intervalIntegrable 0 Z) hpt_lhs
  have hle2 : 0.08 * ∫ ζ in (0 : ℝ)..Z, ζ ^ 4 ≤ ∫ ζ in (0 : ℝ)..Z, rhsFn ζ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hZ_pos.le
      ((by fun_prop : Continuous fun ζ : ℝ ↦ 0.08 * ζ ^ 4).intervalIntegrable 0 Z)
      (hcont_rhs.intervalIntegrable 0 Z) hpt_rhs
  have hint_pos : 0 < ∫ ζ in (0 : ℝ)..Z, ζ ^ 4 := by
    have h4 : (0 : ℝ) < (Z / 2) * (Z / 2) ^ 4 := by positivity
    exact h4.trans_le (intervalIntegral_pow_four_ge hZ_pos.le)
  have hint_lt : ∫ ζ in (0 : ℝ)..Z, lhsFn ζ < ∫ ζ in (0 : ℝ)..Z, rhsFn ζ := by
    linarith [hle1, hle2, hint_pos]
  have hlhs_even : ∀ ζ : ℝ, lhsFn (-ζ) = lhsFn ζ := fun ζ ↦ by
    dsimp only [lhsFn]
    rw [neg_sq, show (-ζ) ^ 4 = ζ ^ 4 by ring,
      show ((-ζ) / stdScale 2 1 : ℝ) = -(ζ / stdScale 2 1) by ring,
      Complex.ofReal_neg, discreteGaussianCharFun_neg]
  have hrhs_even : ∀ ζ : ℝ, rhsFn (-ζ) = rhsFn ζ := fun ζ ↦ by
    dsimp only [rhsFn]
    simp_rw [edgeworthLambda5'_apply, edgeworthLambda6'_apply, edgeworthLambda7'_apply,
      edgeworthUm_apply, neg_sq,
      show (-ζ) ^ 4 = ζ ^ 4 by ring, show (-ζ) ^ 6 = ζ ^ 6 by ring,
      show (-ζ) ^ 8 = ζ ^ 8 by ring, show (-ζ) ^ 10 = ζ ^ 10 by ring,
      show (-ζ) ^ 12 = ζ ^ 12 by ring]
  have hneg_lhs : ∫ ζ in (0 : ℝ)..((-1 : ℝ) * Real.sqrt (Real.log 2)), lhsFn ζ =
      -∫ ζ in (0 : ℝ)..Z, lhsFn ζ := by
    rw [show (-1 : ℝ) * Real.sqrt (Real.log 2) = -Z by dsimp [Z]; ring,
      intervalIntegral.integral_symm]
    congr 1
    have hc := intervalIntegral.integral_comp_neg lhsFn (a := (0 : ℝ)) (b := Z)
    simp only [neg_zero] at hc
    rw [← hc]
    exact intervalIntegral.integral_congr fun ζ _ ↦ hlhs_even ζ
  have hneg_rhs : ∫ ζ in (0 : ℝ)..((-1 : ℝ) * Real.sqrt (Real.log 2)), rhsFn ζ =
      -∫ ζ in (0 : ℝ)..Z, rhsFn ζ := by
    rw [show (-1 : ℝ) * Real.sqrt (Real.log 2) = -Z by dsimp [Z]; ring,
      intervalIntegral.integral_symm]
    congr 1
    have hc := intervalIntegral.integral_comp_neg rhsFn (a := (0 : ℝ)) (b := Z)
    simp only [neg_zero] at hc
    rw [← hc]
    exact intervalIntegral.integral_congr fun ζ _ ↦ hrhs_even ζ
  have hneg_lt : ∫ ζ in (0 : ℝ)..((-1 : ℝ) * Real.sqrt (Real.log 2)), rhsFn ζ <
      ∫ ζ in (0 : ℝ)..((-1 : ℝ) * Real.sqrt (Real.log 2)), lhsFn ζ := by
    rw [hneg_lhs, hneg_rhs]
    exact neg_lt_neg hint_lt
  rw [edgeworthLambda3_apply, Nat.cast_ofNat]
  change (1 / (Real.pi * stdScale 2 1)) *
      ∫ ζ in (0 : ℝ)..((-1 : ℝ) * Real.sqrt (Real.log 2)), rhsFn ζ <
    (1 / (Real.pi * stdScale 2 1)) *
      ∫ ζ in (0 : ℝ)..((-1 : ℝ) * Real.sqrt (Real.log 2)), lhsFn ζ
  exact mul_lt_mul_of_pos_left hneg_lt (by positivity)

/-- **Counterexample to unguarded `thm:edgeworth` (`eqn:edgeworth_bound`) when $c < 0$**:
for $m = 2$, $\sigma = 1$, there exists $c \in (-10, -1)$ satisfying $U^2(c) < 1$ for which
the right-hand side `edgeworthBound 2 1 c` is strictly negative, hence strictly smaller than
`edgeworthRemainder 2 1 0` and $\sup_y R_2(y)$. -/
theorem erratum_neg_c_thm_edgeworth_bound :
    ∃ (m : ℕ) (σ c : ℝ),
      1 ≤ m ∧ 0 < σ ∧ edgeworthUpperUm m σ c < 1 ∧
      edgeworthBound m σ c < edgeworthRemainder m σ ((0 : ℤ) / stdScale m σ) ∧
      edgeworthBound m σ c < sSup (Set.range fun k : ℤ ↦
        edgeworthRemainder m σ ((k : ℝ) / stdScale m σ)) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 zero_lt_one
  have hUm_m1 : edgeworthUpperUm 2 1 (-1) < 1 / 4 := edgeworthUpperUm_two_one_neg_one_lt
  have hlog_gt : (0.69 : ℝ) < Real.log 2 := log_two_bounds.1
  have hlog_lt : Real.log 2 < 0.7 := log_two_bounds.2
  have hUm_m10 : 15 < edgeworthUpperUm 2 1 (-10) := by
    rw [edgeworthUpperUm_apply, Nat.cast_ofNat]
    have hk4 := absMomentRatio_nonneg 4 1
    have hk6 := absMomentRatio_nonneg 6 1
    have hterm1 : 15 < (-10 : ℝ) ^ 2 * (Real.log 2 / (2 * 2)) := by linarith [hlog_gt]
    have h2 : 0 ≤ (-10 : ℝ) ^ 4 * (absMomentRatio 4 1 / 24) * (Real.log 2 / 2) ^ 2 := by
      positivity
    have h3 : 0 ≤ (-10 : ℝ) ^ 6 * (absMomentRatio 6 1 / 720) * (Real.log 2 / 2) ^ 3 := by
      positivity
    linarith [hterm1, h2, h3]
  have hcont_Um : Continuous (edgeworthUpperUm 2 1) := by
    rw [edgeworthUpperUm_def]; fun_prop
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' (by norm_num : (-10 : ℝ) ≤ -1)
    hcont_Um.continuousOn (⟨by linarith [hUm_m1], by linarith [hUm_m10]⟩ :
      (9999 / 10000 : ℝ) ∈ Icc (edgeworthUpperUm 2 1 (-1)) (edgeworthUpperUm 2 1 (-10)))
  have hUm_lt : edgeworthUpperUm 2 1 c < 1 := by linarith [hc_eq]
  have hc_le : c ≤ -1 := hc_mem.2
  let B : ℝ := stdScale 2 1
  have hB_def : B = stdScale 2 1 := rfl
  have hB_pos : 0 < B := stdScale_pos (by decide) zero_lt_one
  have hκ2_gt := cumulant_two_dgauss_one_gt
  have hκ2_lt := cumulant_two_dgauss_one_lt
  have hκ2_pos : 0 < cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) :=
    lt_trans (by norm_num) hκ2_gt
  have hB_gt : 1 / 2 < B := by
    rw [show B = Real.sqrt (2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1)) by
      rw [hB_def, stdScale_apply, ← cumulant_two_eq_variance (by simp), Nat.cast_ofNat]]
    exact Real.lt_sqrt_of_sq_lt (by linarith [hκ2_gt])
  have hB_lt : B < 10 := by
    rw [show B = Real.sqrt (2 * cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1)) by
      rw [hB_def, stdScale_apply, ← cumulant_two_eq_variance (by simp), Nat.cast_ofNat]]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hκ2_lt])
  let pre : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (Real.pi *
    cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) ^ (1 / 2 : ℝ)))
  have hpre_eq : pre = 1 / (Real.pi * B) := by
    have hB_fac : B = (2 : ℝ) ^ (1 / 2 : ℝ) *
        cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) ^ (1 / 2 : ℝ) := by
      rw [hB_def, stdScale_apply, ← cumulant_two_eq_variance (by simp), Nat.cast_ofNat,
        Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have h2_ne : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have hκ_ne : cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hκ2_pos _).ne'
    dsimp [pre]
    rw [hB_fac, Real.rpow_neg zero_le_two]
    field_simp [Real.pi_ne_zero, h2_ne, hκ_ne]
  have hpre_gt : 1 / 40 < pre := by
    rw [hpre_eq]
    exact one_div_lt_one_div_of_lt (mul_pos Real.pi_pos hB_pos) (by nlinarith [Real.pi_lt_four])
  have hlam4 : 0 < cumulantRatio 4 1 ∧ cumulantRatio 4 1 < 1 := by
    have hl := fact_lambda_4.2.2.2.1
    exact ⟨cumulantRatio_four_pos zero_lt_one, by linarith [(abs_lt.mp hl).2]⟩
  let gTail : ℝ → ℝ := fun ζ ↦ Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 1 * ζ ^ 4 / (24 * 2))
  obtain ⟨hg_int, hg_val⟩ := edgeworth_tail_integral_eq (m := 2) (by decide) zero_lt_one
  rw [Nat.cast_ofNat] at hg_int hg_val
  have hg_nn : ∀ ζ : ℝ, 0 ≤ gTail ζ := fun ζ ↦ by
    dsimp [gTail]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg zero_le_one
      (div_nonneg (mul_nonneg hlam4.1.le (by positivity)) (by norm_num)))
  have hT1 : pre * ∫ ζ in Ioi (c * Real.sqrt (Real.log 2)), gTail ζ ≤ 16 := by
    have hpre_lt : pre < 1 := by
      rw [hpre_eq, div_lt_one (mul_pos Real.pi_pos hB_pos)]
      nlinarith [Real.pi_gt_three]
    have hset : ∫ ζ in Ioi (c * Real.sqrt (Real.log 2)), gTail ζ ≤ ∫ ζ : ℝ, gTail ζ :=
      setIntegral_le_integral hg_int (Eventually.of_forall hg_nn)
    have hsqrt2pi : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    have hg_le : ∫ ζ : ℝ, gTail ζ ≤ 16 := by
      have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ hsqrt2pi (by positivity)
      have h2 : 1 + cumulantRatio 4 1 / (24 * 2) * 3 ≤ 2 := by
        linarith [hlam4.2]
      have h3 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
      have h2pos : 0 ≤ 1 + cumulantRatio 4 1 / (24 * (2 : ℝ)) * 3 := by
        linarith [hlam4.1]
      rw [hg_val]
      calc 2 * Real.pi * ((1 / Real.sqrt (2 * Real.pi)) *
            (1 + cumulantRatio 4 1 / (24 * 2) * 3))
          ≤ 8 * (1 * 2) := by
            refine mul_le_mul h3 (mul_le_mul h1 h2 h2pos (by norm_num)) ?_ (by norm_num)
            exact mul_nonneg (by positivity) h2pos
        _ = 16 := by norm_num
    have hIoi_nn : 0 ≤ ∫ ζ in Ioi (c * Real.sqrt (Real.log 2)), gTail ζ :=
      setIntegral_nonneg measurableSet_Ioi fun ζ _ ↦ hg_nn ζ
    have hIoi_le : ∫ ζ in Ioi (c * Real.sqrt (Real.log 2)), gTail ζ ≤ 16 := hset.trans hg_le
    nlinarith [hpre_lt, hIoi_nn, hIoi_le]
  have hT3 : Real.exp (-c ^ 2 / 2 * Real.log 2 +
      ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * c ^ 3 *
        absMomentRatio 3 1 * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hB0 : 0 < (Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3) := by
      have h := shevtsovaB_theta0_pos
      rw [shevtsovaB_theta0] at h
      linarith [show (Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3) =
        ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / theta0 ^ 3) / 2 by ring]
    have h1 : -c ^ 2 / 2 * Real.log 2 ≤ 0 := by nlinarith [sq_nonneg c, hlog_gt]
    have hc3 : c ^ 3 ≤ 0 := by nlinarith [sq_nonneg c, hc_le]
    have hk3 : 0 ≤ absMomentRatio 3 1 := absMomentRatio_nonneg 3 1
    have hlog3 : 0 ≤ (Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (div_nonneg (pow_nonneg (by linarith [hlog_gt]) 3) zero_le_two) _
    have h2 : ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * c ^ 3 *
        absMomentRatio 3 1 * ((Real.log 2 ^ 3 / 2) ^ (1 / 2 : ℝ)) ≤ 0 := by
      have ha : ((Real.cos theta0 - 1 + theta0 ^ 2 / 2) / (2 * theta0 ^ 3)) * 8 * c ^ 3 ≤ 0 := by
        nlinarith [hB0, hc3]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ha hk3) hlog3
    linarith [h1, h2]
  let Z : ℝ := Real.sqrt (Real.log 2)
  let rhsFn : ℝ → ℝ := fun ζ ↦ Real.exp (-ζ ^ 2 / 2) *
    (edgeworthLambda5' 2 1 c ζ + edgeworthLambda6' 2 1 c ζ + edgeworthLambda7' 2 1 c ζ)
  have hZ_gt : (0.8 : ℝ) < Z := Real.lt_sqrt_of_sq_lt (by linarith [hlog_gt])
  have hZ_pos : 0 < Z := by linarith
  have hZ_sq : Z ^ 2 = Real.log 2 := Real.sq_sqrt (by linarith [hlog_gt])
  have hcont_rhs : Continuous rhsFn := by
    dsimp only [rhsFn]
    simp_rw [edgeworthLambda5'_apply, edgeworthLambda6'_apply, edgeworthLambda7'_apply,
      edgeworthUm_apply]
    fun_prop
  have hk4 := absMomentRatio_nonneg 4 1
  have hk6 := absMomentRatio_nonneg 6 1
  have hk8 := absMomentRatio_nonneg 8 1
  have hk10 := absMomentRatio_nonneg 10 1
  have hk12 := absMomentRatio_nonneg 12 1
  have hrhs_nn : ∀ ζ : ℝ, 0 ≤ rhsFn ζ := fun ζ ↦ by
    dsimp only [rhsFn]
    have hUm_nn : 0 ≤ edgeworthUm 2 1 ζ := by rw [edgeworthUm_apply]; positivity
    have hlam5_nn : 0 ≤ edgeworthLambda5' 2 1 c ζ := by
      rw [edgeworthLambda5'_apply]; positivity
    have hlam6_nn : 0 ≤ edgeworthLambda6' 2 1 c ζ := by rw [edgeworthLambda6'_apply]; positivity
    have hlam7_nn : 0 ≤ edgeworthLambda7' 2 1 c ζ := by
      rw [edgeworthLambda7'_apply]; positivity
    positivity
  have hpt_rhs : ∀ ζ ∈ Icc (0 : ℝ) Z, 3000000 * ζ ^ 4 ≤ rhsFn ζ := by
    rintro ζ ⟨hζ0, hζZ⟩
    have hsq := pow_le_pow_left₀ hζ0 hζZ 2
    have hζ2 : ζ ^ 2 ≤ 0.7 := by linarith [hsq, hZ_sq, hlog_lt]
    have hexp_lo : (0.65 : ℝ) ≤ Real.exp (-ζ ^ 2 / 2) := by
      have := Real.add_one_le_exp (-ζ ^ 2 / 2); linarith [hζ2]
    have h1m : 1 - edgeworthUpperUm 2 1 c = 1 / 10000 := by linarith [hc_eq]
    have hden : 1 / (1 - edgeworthUpperUm 2 1 c) ^ 2 = 100000000 := by rw [h1m]; norm_num
    have hUm_nn : 0 ≤ edgeworthUm 2 1 ζ := by rw [edgeworthUm_apply]; positivity
    have hlam5 : 6000000 * ζ ^ 4 ≤ edgeworthLambda5' 2 1 c ζ := by
      rw [edgeworthLambda5'_apply, hden]
      have htail : 0 ≤ absMomentRatio 6 1 * ζ ^ 6 / (720 * (2 : ℝ) ^ 2) +
          (100000000 : ℝ) * (absMomentRatio 6 1 * ζ ^ 6 / (48 * 2 ^ 2) +
            absMomentRatio 8 1 * ζ ^ 8 / (640 * 2 ^ 3) +
            absMomentRatio 10 1 * ζ ^ 10 / (17280 * 2 ^ 4) +
            absMomentRatio 12 1 * ζ ^ 12 / (1036800 * 2 ^ 5)) := by positivity
      have hmain : (6000000 : ℝ) * ζ ^ 4 ≤ ζ ^ 4 / (8 * (2 : ℝ)) * (100000000 + 1) := by
        calc (6000000 : ℝ) * ζ ^ 4 ≤ ((100000000 + 1) / (8 * 2)) * ζ ^ 4 :=
              mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hζ0 4)
          _ = ζ ^ 4 / (8 * (2 : ℝ)) * (100000000 + 1) := by ring
      linarith [hmain, htail]
    have hlam6_nn : 0 ≤ edgeworthLambda6' 2 1 c ζ := by rw [edgeworthLambda6'_apply]; positivity
    have hlam7_nn : 0 ≤ edgeworthLambda7' 2 1 c ζ := by rw [edgeworthLambda7'_apply]; positivity
    dsimp only [rhsFn]
    have h30 : 3000000 * ζ ^ 4 ≤ 0.65 * (6000000 * ζ ^ 4) := by
      calc (3000000 : ℝ) * ζ ^ 4 ≤ (0.65 * 6000000) * ζ ^ 4 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hζ0 4)
        _ = 0.65 * (6000000 * ζ ^ 4) := by ring
    exact h30.trans (mul_le_mul hexp_lo (by linarith [hlam5, hlam6_nn, hlam7_nn])
      (by positivity) (by positivity))
  have hint_Z : 30000 ≤ ∫ ζ in (0 : ℝ)..Z, rhsFn ζ := by
    have hle := intervalIntegral.integral_mono_on hZ_pos.le
      ((by fun_prop : Continuous fun ζ : ℝ ↦ 3000000 * ζ ^ 4).intervalIntegrable
        (μ := volume) 0 Z)
      (hcont_rhs.intervalIntegrable (μ := volume) 0 Z) hpt_rhs
    rw [intervalIntegral.integral_const_mul] at hle
    have h04 : (0.4 : ℝ) ≤ Z / 2 := by linarith [hZ_gt]
    have h4 : (0.01 : ℝ) ≤ ∫ ζ in (0 : ℝ)..Z, ζ ^ 4 :=
      (by norm_num : (0.01 : ℝ) ≤ (0.4 : ℝ) * (0.4 : ℝ) ^ 4).trans
        ((mul_le_mul h04 (pow_le_pow_left₀ (by norm_num) h04 4) (by norm_num)
          (by linarith [hZ_pos])).trans (intervalIntegral_pow_four_ge hZ_pos.le))
    have hmul : (30000 : ℝ) ≤ 3000000 * ∫ ζ in (0 : ℝ)..Z, ζ ^ 4 := by linarith [h4]
    exact hmul.trans hle
  have hint_cZ : ∫ ζ in (0 : ℝ)..(c * Z), rhsFn ζ ≤ -30000 := by
    have hmc : Z ≤ (-c) * Z := by
      have : (1 : ℝ) ≤ -c := by linarith [hc_le]
      calc Z = 1 * Z := (one_mul Z).symm
        _ ≤ (-c) * Z := mul_le_mul_of_nonneg_right this hZ_pos.le
    have hsub : ∫ ζ in (0 : ℝ)..Z, rhsFn ζ ≤ ∫ ζ in (0 : ℝ)..((-c) * Z), rhsFn ζ := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hcont_rhs.intervalIntegrable (μ := volume) 0 Z)
        (hcont_rhs.intervalIntegrable (μ := volume) Z ((-c) * Z))
      have hpos : 0 ≤ ∫ ζ in Z..((-c) * Z), rhsFn ζ :=
        intervalIntegral.integral_nonneg hmc fun ζ _ ↦ hrhs_nn ζ
      linarith [hsp, hpos]
    have hrhs_even : ∀ ζ : ℝ, rhsFn (-ζ) = rhsFn ζ := fun ζ ↦ by
      dsimp only [rhsFn]
      simp_rw [edgeworthLambda5'_apply, edgeworthLambda6'_apply, edgeworthLambda7'_apply,
        edgeworthUm_apply, neg_sq,
        show (-ζ) ^ 4 = ζ ^ 4 by ring, show (-ζ) ^ 6 = ζ ^ 6 by ring,
        show (-ζ) ^ 8 = ζ ^ 8 by ring, show (-ζ) ^ 10 = ζ ^ 10 by ring,
        show (-ζ) ^ 12 = ζ ^ 12 by ring]
    have hneg : ∫ ζ in (0 : ℝ)..(c * Z), rhsFn ζ = -∫ ζ in (0 : ℝ)..((-c) * Z), rhsFn ζ := by
      rw [show c * Z = -((-c) * Z) by ring, intervalIntegral.integral_symm]
      congr 1
      have hc := intervalIntegral.integral_comp_neg rhsFn (a := (0 : ℝ)) (b := (-c) * Z)
      simp only [neg_zero] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun ζ _ ↦ hrhs_even ζ
    linarith [hint_Z, hsub, hneg]
  have hT2 : pre * ∫ ζ in (0 : ℝ)..(c * Z), rhsFn ζ ≤ -750 := by
    calc pre * ∫ ζ in (0 : ℝ)..(c * Z), rhsFn ζ
        ≤ (1 / 40) * ∫ ζ in (0 : ℝ)..(c * Z), rhsFn ζ :=
          mul_le_mul_of_nonpos_right hpre_gt.le (hint_cZ.trans (by norm_num))
      _ ≤ (1 / 40) * (-30000) := mul_le_mul_of_nonneg_left hint_cZ (by norm_num)
      _ = -750 := by norm_num
  have hT1' : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (Real.pi *
      cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) ^ (1 / 2 : ℝ))) *
      ∫ ζ in Ioi (c * Real.sqrt (Real.log 2)),
        Real.exp (-ζ ^ 2 / 2) * (1 + cumulantRatio 4 1 * ζ ^ 4 / (24 * 2)) ≤ 16 := hT1
  have hT2' : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (Real.pi *
      cumulant (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 1) ^ (1 / 2 : ℝ))) *
      ∫ ζ in (0 : ℝ)..(c * Real.sqrt (Real.log 2)), Real.exp (-ζ ^ 2 / 2) *
        (edgeworthLambda5' 2 1 c ζ + edgeworthLambda6' 2 1 c ζ +
          edgeworthLambda7' 2 1 c ζ) ≤ -750 := hT2
  have hbound_neg : edgeworthBound 2 1 c < 0 := by
    rw [edgeworthBound_apply, Nat.cast_ofNat]
    exact lt_of_le_of_lt (add_le_add (add_le_add hT1' hT2') hT3) (by norm_num)
  have hrem_nn : 0 ≤ edgeworthRemainder 2 1 ((0 : ℤ) / stdScale 2 1) := by
    rw [edgeworthRemainder_apply]; exact abs_nonneg _
  refine ⟨2, 1, c, by decide, zero_lt_one, hUm_lt, hbound_neg.trans_le hrem_nn, ?_⟩
  exact (hbound_neg.trans_le hrem_nn).trans_le
    (le_csSup (edgeworthRemainder_bddAbove (by decide : 1 ≤ 2) zero_lt_one) ⟨0, rfl⟩)

end NegThresholdCounterexamples

end Papers.arxiv_2606_29835

end
