module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.BulkTaylorSetup

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2608_16144.FiniteOrderSummability
import Papers.arxiv_2608_16144.GaussianMoments
import Papers.arxiv_2608_16144.LaplaceEstimates
import Papers.arxiv_2608_16144.SublatticeConcentration

/-!
# Three-Zone Tail Auxiliary Bounds for the Finite-Order Rényi CLT

Formalizes the local quadratic-tilted MGF bound, lattice cardinality estimates, discrete Gaussian
tail summation bounds, and bulk-radius decay estimates needed for the three-zone tail split
(`I_1`, `I_2`, `I_3`) in Section 8.1 (`ssec:sufficiency`) of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16144.exists_local_tilted_mgf_gaussian_bound`: local quadratic bound
  `mgf id μ t * exp(-β t^2 / 2) ≤ exp(-(β - 1) t^2 / 4)` near `t = 0`.
* `Papers.arxiv_2608_16144.tendsto_rpow_mul_const_pow_zero`: polynomial-times-exponential decay
  `n^γ * r^n → 0` for `0 ≤ r < 1`.
* `Papers.arxiv_2608_16144.card_lattice_Ioo_le`: linear cardinality bound for lattice points in
  the moderate-deviation interval `[-x₀ √n, -x₁ √n)`.
* `Papers.arxiv_2608_16144.sum_neg_sq_div_le_integral_gaussian`,
  `Papers.arxiv_2608_16144.lower_tail_I3_bound`,
  `Papers.arxiv_2608_16144.exp_neg_bulkRadiusM_sub_le`: discrete Gaussian tail estimates for
  zone `I_3` on `-β r √n ≤ x_{n,k} < -M_n(η)`.

## Source correspondence

* Section 8.1 (`ssec:sufficiency`, `eq:I_1`, `eq:I_2`, `eq:I_3`, lines 1860--1920) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2608_16144

/-- Local quadratic-exponential bound on the tilted MGF ratio `mgf id μ t * exp(-β t^2 / 2)` near
`t = 0` for standardized `μ` (`mean 0`, `variance 1`, `1 < β`). -/
theorem exists_local_tilted_mgf_gaussian_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β : ℝ} (hβ1 : 1 < β) (hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    ∃ r > 0, ∀ t : ℝ, |t| ≤ r →
      mgf id μ t * Real.exp (-β * t ^ 2 / 2) ≤ Real.exp (-(β - 1) * t ^ 2 / 4) := by
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    simp [integrableExpSet_id_eq_univ hint]
  have hd0 : deriv (cgf id μ) 0 = 0 := by rw [deriv_cgf_id hint 0]; simp [hmean]
  have hd2_0 : iteratedDeriv 2 (cgf id μ) 0 = 1 := by
    rw [iteratedDeriv_two_cgf_eq_integral h0_mem, hd0]; simp [hvar]
  have hcont2 : Continuous (iteratedDeriv 2 (cgf id μ)) := by
    rw [iteratedDeriv_eq_iterate]
    exact continuousOn_univ.mp ((analyticOnNhd_cgf_id hint).iterated_deriv 2).continuousOn
  have hlt : iteratedDeriv 2 (cgf id μ) 0 < (β + 1) / 2 := by rw [hd2_0]; linarith
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp
    (hcont2.continuousAt.eventually (Iio_mem_nhds hlt))
  refine ⟨r / 2, half_pos hr_pos, fun t ht ↦ ?_⟩
  let R : ℝ := r / 2
  have hR_pos : 0 < R := half_pos hr_pos
  have hcgf_le : ∀ u ∈ Set.Icc (-R) R, cgf id μ u ≤ (β + 1) * u ^ 2 / 4 := by
    let g : ℝ → ℝ := fun u ↦ (β + 1) * u ^ 2 / 4 - cgf id μ u
    let g' : ℝ → ℝ := fun u ↦ (β + 1) * u / 2 - deriv (cgf id μ) u
    let g'' : ℝ → ℝ := fun u ↦ (β + 1) / 2 - iteratedDeriv 2 (cgf id μ) u
    have hg0 : g 0 = 0 := by simp [g]
    have hg'0 : g' 0 = 0 := by simp [g', hd0]
    have hderiv_g : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
      have hq : HasDerivAt (fun s : ℝ ↦ (β + 1) * s ^ 2 / 4) ((β + 1) * u / 2) u :=
        (((hasDerivAt_pow 2 u).const_mul (β + 1)).div_const 4).congr_deriv (by ring)
      exact hq.fun_sub (analyticOnNhd_cgf_id hint u (Set.mem_univ u)).differentiableAt.hasDerivAt
    have hderiv_g' : ∀ u : ℝ, HasDerivAt g' (g'' u) u := fun u ↦ by
      have hq : HasDerivAt (fun s : ℝ ↦ (β + 1) * s / 2) ((β + 1) / 2) u :=
        (((hasDerivAt_id u).const_mul (β + 1)).div_const 2).congr_deriv (by ring)
      have hc1 : DifferentiableAt ℝ (deriv (cgf id μ)) u := by
        simpa [Function.iterate_one] using
          ((analyticOnNhd_cgf_id hint).iterated_deriv 1 u (Set.mem_univ u)).differentiableAt
      exact (hq.fun_sub hc1.hasDerivAt).congr_deriv (by
        dsimp only [g'']; rw [iteratedDeriv_succ, iteratedDeriv_one])
    have hg''_nn : ∀ u ∈ Set.Icc (-R) R, 0 ≤ g'' u := fun u hu ↦ by
      have hdist : dist u 0 < r := by
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.mpr ⟨hu.1, hu.2⟩).trans_lt (by dsimp only [R]; linarith)
      exact sub_nonneg.mpr (hr_ball hdist).le
    have hg'_mono : MonotoneOn g' (Set.Icc (-R) R) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-R) R)
        (fun u _ ↦ (hderiv_g' u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hderiv_g' u).hasDerivWithinAt)
        (fun u hu ↦ hg''_nn u (interior_subset hu))
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
    intro u hu
    suffices 0 ≤ g u by dsimp only [g] at this; linarith
    rcases le_total 0 u with hu_nn | hu_np
    · have hmono : MonotoneOn g (Set.Icc 0 R) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 R)
          (fun s _ ↦ (hderiv_g s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hderiv_g s).hasDerivWithinAt)
          (fun s hs ↦ by
            have hs' := interior_subset hs
            rw [← hg'0]
            exact hg'_mono h0_Icc ⟨by linarith [hs'.1], hs'.2⟩ hs'.1)
      rw [← hg0]
      exact hmono ⟨le_rfl, by linarith⟩ ⟨hu_nn, hu.2⟩ hu_nn
    · have hanti : AntitoneOn g (Set.Icc (-R) 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-R) 0)
          (fun s _ ↦ (hderiv_g s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hderiv_g s).hasDerivWithinAt)
          (fun s hs ↦ by
            have hs' := interior_subset hs
            rw [← hg'0]
            exact hg'_mono ⟨hs'.1, by linarith [hs'.2]⟩ h0_Icc hs'.2)
      rw [← hg0]
      exact hanti ⟨hu.1, hu_np⟩ ⟨by linarith, le_rfl⟩ hu_np
  have hmgf_exp : mgf id μ t = Real.exp (cgf id μ t) := (exp_cgf (hint t)).symm
  rw [hmgf_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hc := hcgf_le t (abs_le.mp ht)
  linarith

/-- Standard Gaussian lower-tail integral bound
`∫ x in Set.Iic (-M), stdGaussianPDF x ≤ Real.exp (-(M ^ 2 / 2))` for `0 ≤ M`. -/
theorem setIntegral_Iic_neg_stdGaussianPDF_le {M : ℝ} (hM : 0 ≤ M) :
    ∫ x in Set.Iic (-M), stdGaussianPDF x ≤ Real.exp (-(M ^ 2 / 2)) := by
  have hint : Integrable stdGaussianPDF := by
    rw [show stdGaussianPDF = gaussianPDFReal 0 1 from funext stdGaussianPDF_def]
    exact integrable_gaussianPDFReal 0 1
  have hpt : ∀ x ∈ Set.Iic (-M),
      stdGaussianPDF x ≤ Real.exp (-(M ^ 2 / 2)) * stdGaussianPDF (x + M) := fun x hx ↦ by
    rw [stdGaussianPDF_eq, stdGaussianPDF_eq, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hy : x + M ≤ 0 := by linarith [Set.mem_Iic.mp hx]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hM hy]
  have hshift_int : Integrable (fun x : ℝ ↦ Real.exp (-(M ^ 2 / 2)) * stdGaussianPDF (x + M)) :=
    (hint.comp_add_right M).const_mul _
  calc ∫ x in Set.Iic (-M), stdGaussianPDF x
      ≤ ∫ x in Set.Iic (-M), Real.exp (-(M ^ 2 / 2)) * stdGaussianPDF (x + M) :=
        setIntegral_mono_on hint.integrableOn hshift_int.integrableOn measurableSet_Iic hpt
    _ ≤ ∫ x : ℝ, Real.exp (-(M ^ 2 / 2)) * stdGaussianPDF (x + M) :=
        setIntegral_le_integral hshift_int (ae_of_all _ fun x ↦
          mul_nonneg (Real.exp_pos _).le (stdGaussianPDF_nonneg _))
    _ = Real.exp (-(M ^ 2 / 2)) := by
        rw [integral_const_mul, integral_add_right_eq_self]
        have h1 : ∫ x : ℝ, stdGaussianPDF x = 1 := by
          simpa [stdGaussianPDF_def] using integral_gaussianPDFReal_eq_one 0 one_ne_zero
        rw [h1, mul_one]

/-- Polynomial times geometric decay `(n : ℝ) ^ γ * r ^ n → 0` for `0 ≤ r < 1`. -/
theorem tendsto_rpow_mul_const_pow_zero (γ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ * r ^ n) atTop (𝓝 0) := by
  have h0 := tendsto_pow_const_mul_const_pow_of_lt_one (Nat.ceil (max γ 0)) hr0 hr1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg hr0 _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_natCast (n : ℝ)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn1 ((le_max_left γ 0).trans (Nat.le_ceil _)))
    (pow_nonneg hr0 n)

/-- Cardinality bound for lattice indices in `-x₀ √n ≤ x_{n,k} < -x₁ √n`. -/
theorem card_lattice_Ioo_le (a h x₀ x₁ : ℝ) (hh : 0 < h) (hx : x₁ ≤ x₀) {n : ℕ}
    (hn : 1 ≤ n) :
    let S : Finset ℤ :=
      Finset.Icc ⌈(-x₀ * n - (n : ℝ) * a) / h⌉ ⌊(-x₁ * n - (n : ℝ) * a) / h⌋
    (∀ k : ℤ, (-x₀ * Real.sqrt n ≤ latticePoint a h n k ∧
        latticePoint a h n k < -x₁ * Real.sqrt n) → k ∈ S) ∧
      (S.card : ℝ) ≤ (x₀ - x₁) * (n : ℝ) / h + 1 := by
  intro S
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hn_eq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  refine ⟨fun k hk ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [Int.ceil_le, div_le_iff₀ hh]
    have h1 := hk.1
    rw [latticePoint_def, le_div_iff₀ hsqn] at h1
    have hmul : -x₀ * Real.sqrt n * Real.sqrt n = -x₀ * (n : ℝ) := by rw [mul_assoc, hn_eq]
    linarith
  · rw [Int.le_floor, le_div_iff₀ hh]
    have h2 := hk.2
    rw [latticePoint_def, div_lt_iff₀ hsqn] at h2
    have hmul : -x₁ * Real.sqrt n * Real.sqrt n = -x₁ * (n : ℝ) := by rw [mul_assoc, hn_eq]
    linarith
  · have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases hLU :
        ⌈(-x₀ * n - (n : ℝ) * a) / h⌉ ≤ ⌊(-x₁ * n - (n : ℝ) * a) / h⌋
    · have hnn : (0 : ℤ) ≤ ⌊(-x₁ * n - (n : ℝ) * a) / h⌋ + 1 -
          ⌈(-x₀ * n - (n : ℝ) * a) / h⌉ := by omega
      have hcard : (S.card : ℝ) = (⌊(-x₁ * n - (n : ℝ) * a) / h⌋ : ℝ) + 1 -
          (⌈(-x₀ * n - (n : ℝ) * a) / h⌉ : ℝ) := by
        dsimp only [S]; rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
        push_cast; ring
      have hU := Int.floor_le ((-x₁ * n - (n : ℝ) * a) / h)
      have hL := Int.le_ceil ((-x₀ * n - (n : ℝ) * a) / h)
      rw [hcard]; linarith [show (-x₁ * n - (n : ℝ) * a) / h + 1 -
        (-x₀ * n - (n : ℝ) * a) / h = (x₀ - x₁) * (n : ℝ) / h + 1 by ring]
    · dsimp only [S]
      rw [Finset.Icc_eq_empty hLU, Finset.card_empty, Nat.cast_zero]
      exact add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hx) hn_nn) hh.le) zero_le_one

/-- Discrete Gaussian lower-tail bound for `∑' k, 1_{x_{n,k} < -M} exp(-x_{n,k}^2 / (8 * β))`. -/
theorem sum_neg_sq_div_le_integral_gaussian {a h β M : ℝ} (hh : 0 < h) (hβ_pos : 0 < β)
    (hM : 0 ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℤ ↦ Real.exp (-(latticePoint a h n k) ^ 2 / (8 * β))) ∧
      ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -M}
        (fun k ↦ Real.exp (-(latticePoint a h n k) ^ 2 / (8 * β))) k ≤
        (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / latticeSpanN h n) *
          (1 + latticeSpanN h n / (2 * Real.sqrt β)) *
          Real.exp (-(max 0 (M - latticeSpanN h n)) ^ 2 / (8 * β)) := by
  let σ : ℝ := 2 * Real.sqrt β
  have hσ_pos : 0 < σ := by positivity
  let δ : ℝ := latticeSpanN h n
  have hδ_pos : 0 < δ := latticeSpanN_pos hh hn
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = 4 * β := by dsimp only [σ]; rw [mul_pow, Real.sq_sqrt hβ_pos.le]; ring
  have hg_eq : ∀ k : ℤ, Real.exp (-(latticePoint a h n k) ^ 2 / (8 * β)) =
      Real.sqrt (2 * Real.pi) * stdGaussianPDF (latticePoint (a / σ) (h / σ) n k) := fun k ↦ by
    rw [stdGaussianPDF_eq, ← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
    congr 1; rw [latticePoint_def, latticePoint_def, div_pow, div_pow]
    have hid : ((n : ℝ) * (a / σ) + (k : ℝ) * (h / σ)) ^ 2 / (Real.sqrt n) ^ 2 / 2 =
        ((n : ℝ) * a + (k : ℝ) * h) ^ 2 / (Real.sqrt n) ^ 2 / (2 * σ ^ 2) := by
      field_simp [hσ_pos.ne']
    rw [hid, hσ2]
    ring
  have hscal : ∀ k : ℤ, latticePoint (a / σ) (h / σ) n k = latticePoint a h n k / σ := fun k ↦ by
    rw [latticePoint_def, latticePoint_def]; field_simp [hσ_pos.ne']
  have hg_summ : Summable fun k : ℤ ↦ Real.exp (-(latticePoint a h n k) ^ 2 / (8 * β)) := by
    simp_rw [hg_eq]
    exact ((summable_stdGaussianPDF_pow_sub (a / σ) 0 (div_pos hh hσ_pos) hn (ℓ := 1)
      le_rfl).congr fun k ↦ by simp).mul_left _
  refine ⟨hg_summ, ?_⟩
  let M' : ℝ := max 0 (M - δ) / σ
  have hM'_nn : 0 ≤ M' := div_nonneg (le_max_left 0 _) hσ_pos.le
  let M'' : ℝ := M' + 1
  have hM''_pos : 0 < M'' := by dsimp only [M'']; linarith
  have hpt_le : ∀ k : ℤ,
      Set.indicator {k : ℤ | latticePoint a h n k < -M}
        (fun k ↦ Real.exp (-(latticePoint a h n k) ^ 2 / (8 * β))) k ≤
      (Real.sqrt (2 * Real.pi) / latticeSpanN (h / σ) n) *
        Set.indicator {k : ℤ | latticePoint (a / σ) (h / σ) n k ≤ -M'}
          (fun k ↦ |latticePoint (a / σ) (h / σ) n k| ^ 0 *
            quantizedGaussianWeight (a / σ) (h / σ) n k) k := fun k ↦ by
    have hδ'_pos : 0 < latticeSpanN (h / σ) n := latticeSpanN_pos (div_pos hh hσ_pos) hn
    by_cases hk : latticePoint a h n k < -M
    · have hk' : latticePoint (a / σ) (h / σ) n k ≤ -M' := by
        rw [hscal]; dsimp only [M']
        rw [show -(max 0 (M - δ) / σ) = (-max 0 (M - δ)) / σ by ring,
          div_le_div_iff_of_pos_right hσ_pos]
        exact le_trans hk.le (neg_le_neg (max_le hM (by linarith [hδ_pos])))
      rw [Set.indicator_of_mem (by simpa using hk), Set.indicator_of_mem (by simpa using hk'),
        pow_zero, one_mul, quantizedGaussianWeight_def, ← mul_assoc,
        div_mul_cancel₀ _ hδ'_pos.ne', hg_eq]
    · rw [Set.indicator_of_notMem (by simpa using hk)]
      exact mul_nonneg (div_nonneg h2pi_pos.le hδ'_pos.le) (Set.indicator_nonneg (fun j _ ↦
        mul_nonneg (pow_nonneg (abs_nonneg _) _)
          (quantizedGaussianWeight_nonneg (div_pos hh hσ_pos).le n j)) k)
  have hsumm_ind : Summable fun k : ℤ ↦
      (Real.sqrt (2 * Real.pi) / latticeSpanN (h / σ) n) *
        Set.indicator {k : ℤ | latticePoint (a / σ) (h / σ) n k ≤ -M'}
          (fun k ↦ |latticePoint (a / σ) (h / σ) n k| ^ 0 *
            quantizedGaussianWeight (a / σ) (h / σ) n k) k :=
    ((summable_abs_pow_mul_quantizedGaussianWeight (a / σ) (div_pos hh hσ_pos) hn 0).indicator
      _).mul_left _
  have htsum_le : ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint (a / σ) (h / σ) n k ≤ -M'}
        (fun k ↦ |latticePoint (a / σ) (h / σ) n k| ^ 0 *
          quantizedGaussianWeight (a / σ) (h / σ) n k) k ≤
      (1 + latticeSpanN (h / σ) n) * Real.exp (-(M' ^ 2 / 2)) := by
    by_cases hM'_pos : 0 < M'
    · have htail := abs_tsum_abs_pow_mul_quantizedGaussianWeight_lower_tail_le (a / σ)
        (div_pos hh hσ_pos) hn (ℓ := 0) (by simpa using hM'_pos)
      have hint_le : ∫ x in Set.Iic (-M'), |x| ^ 0 * stdGaussianPDF x ≤
          Real.exp (-(M' ^ 2 / 2)) := by
        simpa only [pow_zero, one_mul] using setIntegral_Iic_neg_stdGaussianPDF_le hM'_nn
      have hpdf_M' : stdGaussianPDF M' ≤ Real.exp (-(M' ^ 2 / 2)) := by
        rw [stdGaussianPDF_eq]
        refine mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ ?_)
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
      have hsub := (abs_le.mp htail).2
      have h1 : (∑' k : ℤ, Set.indicator {k : ℤ | latticePoint (a / σ) (h / σ) n k ≤ -M'}
            (fun k ↦ |latticePoint (a / σ) (h / σ) n k| ^ 0 *
              quantizedGaussianWeight (a / σ) (h / σ) n k) k) -
          ∫ x in Set.Iic (-M'), |x| ^ 0 * stdGaussianPDF x ≤
          latticeSpanN (h / σ) n * M' ^ 0 * stdGaussianPDF M' := hsub
      have h2 := mul_le_mul_of_nonneg_left hpdf_M'
        (latticeSpanN_pos (div_pos hh hσ_pos) hn).le
      simp only [pow_zero, one_mul, mul_one] at h1 hint_le ⊢
      linarith
    · have hM'_0 : M' = 0 := le_antisymm (not_lt.mp hM'_pos) hM'_nn
      rw [hM'_0, sq, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
      let f_full : ℤ → ℝ := fun k ↦ |latticePoint (a / σ) (h / σ) n k| ^ 0 *
        quantizedGaussianWeight (a / σ) (h / σ) n k
      have hs_full : Summable f_full :=
        summable_abs_pow_mul_quantizedGaussianWeight (a / σ) (div_pos hh hσ_pos) hn 0
      have hsum_full_eq : ∑' k : ℤ, f_full k =
          quantizedGaussianMassSum (a / σ) (h / σ) n := by
        rw [quantizedGaussianMassSum_def]
        exact tsum_congr fun k ↦ by simp [f_full]
      have hf_nn : ∀ j : ℤ, 0 ≤ f_full j := fun j ↦
        mul_nonneg (pow_nonneg (abs_nonneg _) _)
          (quantizedGaussianWeight_nonneg (div_pos hh hσ_pos).le n j)
      have hind_le : ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint (a / σ) (h / σ) n k ≤ -0}
          f_full k ≤ ∑' k : ℤ, f_full k :=
        (hs_full.indicator _).tsum_le_tsum
          (fun k ↦ by
            by_cases hk : latticePoint (a / σ) (h / σ) n k ≤ -0
            · rw [Set.indicator_of_mem hk]
            · rw [Set.indicator_of_notMem hk]; exact hf_nn k)
          hs_full
      have hδ'_pos : 0 < latticeSpanN (h / σ) n := latticeSpanN_pos (div_pos hh hσ_pos) hn
      have hsublat := tsum_stdGaussianPDF_mul_delta_le ((n : ℝ) * (a / σ) / Real.sqrt n) hδ'_pos
      have hrew_Q : quantizedGaussianMassSum (a / σ) (h / σ) n =
          latticeSpanN (h / σ) n * ∑' k : ℤ,
            stdGaussianPDF ((n : ℝ) * (a / σ) / Real.sqrt n +
              (k : ℝ) * latticeSpanN (h / σ) n) := by
        rw [quantizedGaussianMassSum_def, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by rw [quantizedGaussianWeight_def, latticePoint_eq_add]
      have h2pi_gt1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
      have hQ_bd : quantizedGaussianMassSum (a / σ) (h / σ) n ≤ 1 + latticeSpanN (h / σ) n := by
        rw [hrew_Q]
        calc latticeSpanN (h / σ) n *
              ∑' k : ℤ, stdGaussianPDF ((n : ℝ) * (a / σ) / Real.sqrt n +
                (k : ℝ) * latticeSpanN (h / σ) n)
            ≤ latticeSpanN (h / σ) n *
                (1 / Real.sqrt (2 * Real.pi) + 1 / latticeSpanN (h / σ) n) :=
              mul_le_mul_of_nonneg_left hsublat hδ'_pos.le
          _ = latticeSpanN (h / σ) n / Real.sqrt (2 * Real.pi) + 1 := by
              field_simp [hδ'_pos.ne']
          _ ≤ latticeSpanN (h / σ) n / 1 + 1 := by
              gcongr
          _ = 1 + latticeSpanN (h / σ) n := by ring
      have hle_eq : {k : ℤ | latticePoint (a / σ) (h / σ) n k ≤ (-0 : ℝ)} =
          {k : ℤ | latticePoint (a / σ) (h / σ) n k ≤ 0} := by
        ext k; simp
      rw [← hle_eq]
      exact hind_le.trans (hsum_full_eq ▸ hQ_bd)
  have hδ'_pos : 0 < latticeSpanN (h / σ) n := latticeSpanN_pos (div_pos hh hσ_pos) hn
  have hδ'_eq : latticeSpanN (h / σ) n = δ / σ := by
    dsimp only [δ]; rw [latticeSpanN_def, latticeSpanN_def]; ring
  have hM'_sq : -(M' ^ 2 / 2) = -(max 0 (M - δ)) ^ 2 / (8 * β) := by
    dsimp only [M']; rw [div_pow, hσ2]; ring
  calc ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -M}
          (fun k ↦ Real.exp (-(latticePoint a h n k) ^ 2 / (8 * β))) k
      ≤ ∑' k : ℤ, (Real.sqrt (2 * Real.pi) / latticeSpanN (h / σ) n) *
          Set.indicator {k : ℤ | latticePoint (a / σ) (h / σ) n k ≤ -M'}
            (fun k ↦ |latticePoint (a / σ) (h / σ) n k| ^ 0 *
              quantizedGaussianWeight (a / σ) (h / σ) n k) k :=
        (hg_summ.indicator _).tsum_le_tsum hpt_le hsumm_ind
    _ = (Real.sqrt (2 * Real.pi) / latticeSpanN (h / σ) n) *
          ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint (a / σ) (h / σ) n k ≤ -M'}
            (fun k ↦ |latticePoint (a / σ) (h / σ) n k| ^ 0 *
              quantizedGaussianWeight (a / σ) (h / σ) n k) k := tsum_mul_left
    _ ≤ (Real.sqrt (2 * Real.pi) / latticeSpanN (h / σ) n) *
          ((1 + latticeSpanN (h / σ) n) * Real.exp (-(M' ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left htsum_le (div_nonneg h2pi_pos.le hδ'_pos.le)
    _ ≤ (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / δ) *
          (1 + δ / (2 * Real.sqrt β)) * Real.exp (-(max 0 (M - δ)) ^ 2 / (8 * β)) := by
        rw [hδ'_eq, hM'_sq]
        have hdiv_eq : Real.sqrt (2 * Real.pi) / (δ / σ) = σ * Real.sqrt (2 * Real.pi) / δ := by
          field_simp [hδ_pos.ne', hσ_pos.ne']
        rw [hdiv_eq]
        dsimp only [σ]
        exact le_of_eq (by ring)

/-- Zone `I_3` Rényi lower-tail bound on `-β * r * √n ≤ x_{n,k} < -M`. -/
theorem lower_tail_I3_bound {a h α β r M : ℝ} (hα : 1 < α)
    (hβ : β = α / (α - 1)) (hh : 0 < h) (hM : 0 ≤ M) {n : ℕ} (hn : 1 ≤ n)
    {C : ℝ} (hC : 0 ≤ C) {p : ℤ → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    (hp_bd : ∀ k : ℤ, -β * r * Real.sqrt n ≤ latticePoint a h n k →
      latticePoint a h n k < -M →
      p k ≤ C * Real.exp (-(latticePoint a h n k) ^ 2 / (2 * β)) *
        Real.exp (-(β - 1) * (latticePoint a h n k / (β * Real.sqrt n)) ^ 2 / 4 *
          ((n : ℝ) / 2)))
    (hs : Summable fun k : ℤ ↦
      Set.indicator {k : ℤ | -β * r * Real.sqrt n ≤ latticePoint a h n k ∧
          latticePoint a h n k < -M}
        (fun k ↦ p k ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) k) :
    ∑' k : ℤ, Set.indicator {k : ℤ | -β * r * Real.sqrt n ≤ latticePoint a h n k ∧
        latticePoint a h n k < -M}
      (fun k ↦ p k ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) k ≤
      C ^ α * (Real.sqrt (2 * Real.pi) / h) ^ (α - 1) *
        (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / h) *
        (1 + h / (2 * Real.sqrt β)) * (n : ℝ) ^ (α / 2) *
        Real.exp (-(max 0 (M - latticeSpanN h n)) ^ 2 / (8 * β)) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 1 < β := by rw [hβ]; exact (one_lt_div hα1_pos).mpr (sub_lt_self α zero_lt_one)
  have hβ_pos : 0 < β := zero_lt_one.trans hβ1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδ_pos : 0 < latticeSpanN h n := latticeSpanN_pos hh hn
  obtain ⟨hg_summ, hg_tail⟩ := sum_neg_sq_div_le_integral_gaussian (a := a) hh hβ_pos hM hn
  let pref : ℝ := C ^ α * (Real.sqrt (2 * Real.pi) / latticeSpanN h n) ^ (α - 1)
  have hpref_nn : 0 ≤ pref := by positivity
  have hpt : ∀ k : ℤ,
      Set.indicator {k : ℤ | -β * r * Real.sqrt n ≤ latticePoint a h n k ∧
          latticePoint a h n k < -M}
        (fun k ↦ p k ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) k ≤
      pref * Set.indicator {k : ℤ | latticePoint a h n k < -M}
        (fun k ↦ Real.exp (-(latticePoint a h n k) ^ 2 / (8 * β))) k := fun k ↦ by
    by_cases hk : -β * r * Real.sqrt n ≤ latticePoint a h n k ∧ latticePoint a h n k < -M
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk.2]
      have hrat := ratio_rpow_le_of_sumMass_le hα hβ hh hn (hp_nn k) hC (Real.exp_pos _).le
        (hp_bd k hk.1 hk.2)
      refine hrat.trans (mul_le_mul_of_nonneg_left ?_ hpref_nn)
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.mpr (le_of_eq ?_)
      have hαβ : α * (β - 1) = β := by rw [hβ]; field_simp [hα_pos.ne', hα1_pos.ne']; ring
      have hsqn2 : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn_pos.le
      calc -(β - 1) * (latticePoint a h n k / (β * Real.sqrt n)) ^ 2 / 4 * ((n : ℝ) / 2) * α
          = -(α * (β - 1)) * (latticePoint a h n k) ^ 2 * (n : ℝ) /
              (8 * β ^ 2 * (Real.sqrt n) ^ 2) := by ring
        _ = -(latticePoint a h n k) ^ 2 / (8 * β) := by
            rw [hαβ, hsqn2]; field_simp [hβ_pos.ne', hn_pos.ne']
    · rw [Set.indicator_of_notMem hk]
      exact mul_nonneg hpref_nn (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) k)
  have hts1 : ∑' k : ℤ, Set.indicator {k : ℤ | -β * r * Real.sqrt n ≤ latticePoint a h n k ∧
        latticePoint a h n k < -M}
      (fun k ↦ p k ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) k ≤
      pref * ∑' k : ℤ, Set.indicator {k : ℤ | latticePoint a h n k < -M}
        (fun k ↦ Real.exp (-(latticePoint a h n k) ^ 2 / (8 * β))) k := by
    rw [← tsum_mul_left]
    exact hs.tsum_le_tsum hpt ((hg_summ.indicator _).mul_left _)
  have hδ_div : 1 + latticeSpanN h n / (2 * Real.sqrt β) ≤ 1 + h / (2 * Real.sqrt β) := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hδ_le_h : latticeSpanN h n ≤ h := by
      rw [latticeSpanN_def]; exact div_le_self hh.le hsq1
    gcongr
  have hpref_n : pref * (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / latticeSpanN h n) =
      C ^ α * (Real.sqrt (2 * Real.pi) / h) ^ (α - 1) *
        (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / h) * (n : ℝ) ^ (α / 2) := by
    dsimp only [pref]; rw [latticeSpanN_def, div_div_eq_mul_div,
      Real.div_rpow (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hh.le,
      Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.div_rpow (Real.sqrt_nonneg _) hh.le, Real.sqrt_eq_rpow (n : ℝ),
      ← Real.rpow_mul hn_pos.le]
    have hsqn_rpow : (Real.sqrt n) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
    calc C ^ α * (((Real.sqrt (2 * Real.pi)) ^ (α - 1) * (n : ℝ) ^ ((1 / 2 : ℝ) * (α - 1))) /
            h ^ (α - 1)) * (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / (h / (n : ℝ) ^ (1 / 2 : ℝ)))
        = C ^ α * ((Real.sqrt (2 * Real.pi)) ^ (α - 1) / h ^ (α - 1)) *
            (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / h) *
            ((n : ℝ) ^ ((1 / 2 : ℝ) * (α - 1)) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [div_div_eq_mul_div]; ring
      _ = _ := by
          rw [← Real.rpow_add hn_pos]
          congr 2; ring
  calc ∑' k : ℤ, Set.indicator {k : ℤ | -β * r * Real.sqrt n ≤ latticePoint a h n k ∧
          latticePoint a h n k < -M}
        (fun k ↦ p k ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) k
      ≤ pref * ((2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / latticeSpanN h n) *
          (1 + latticeSpanN h n / (2 * Real.sqrt β)) *
          Real.exp (-(max 0 (M - latticeSpanN h n)) ^ 2 / (8 * β))) :=
        hts1.trans (mul_le_mul_of_nonneg_left hg_tail hpref_nn)
    _ ≤ (pref * (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / latticeSpanN h n)) *
          (1 + h / (2 * Real.sqrt β)) *
          Real.exp (-(max 0 (M - latticeSpanN h n)) ^ 2 / (8 * β)) := by
        calc pref * ((2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / latticeSpanN h n) *
                (1 + latticeSpanN h n / (2 * Real.sqrt β)) *
                Real.exp (-(max 0 (M - latticeSpanN h n)) ^ 2 / (8 * β)))
            = (pref * (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / latticeSpanN h n)) *
                (1 + latticeSpanN h n / (2 * Real.sqrt β)) *
                Real.exp (-(max 0 (M - latticeSpanN h n)) ^ 2 / (8 * β)) := by ring
          _ ≤ (pref * (2 * Real.sqrt β * Real.sqrt (2 * Real.pi) / latticeSpanN h n)) *
                (1 + h / (2 * Real.sqrt β)) *
                Real.exp (-(max 0 (M - latticeSpanN h n)) ^ 2 / (8 * β)) := by gcongr
    _ = _ := by rw [hpref_n]; ring

/-- Exponential decay bound at the shifted bulk radius `max 0 (M_n(η) - δ_n)`. -/
theorem exp_neg_bulkRadiusM_sub_le {h β : ℝ} (hh : 0 < h) (hβ_pos : 0 < β)
    {η n : ℕ} (hη3 : 3 ≤ η) (hn : 1 ≤ n) :
    Real.exp (-(max 0 (bulkRadiusM η n - latticeSpanN h n)) ^ 2 / (8 * β)) ≤
      Real.exp (2 * ((η : ℝ) - 2) * h / (8 * β)) *
        (n : ℝ) ^ (-(((η : ℝ) - 2) / (8 * β))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hM_nn : 0 ≤ bulkRadiusM η n := bulkRadiusM_nonneg η n
  have hδ_nn : 0 ≤ latticeSpanN h n := (latticeSpanN_pos hh hn).le
  have hsq_ge : (bulkRadiusM η n) ^ 2 - 2 * bulkRadiusM η n * latticeSpanN h n ≤
      (max 0 (bulkRadiusM η n - latticeSpanN h n)) ^ 2 := by
    rcases le_total 0 (bulkRadiusM η n - latticeSpanN h n) with hpos | hneg
    · rw [max_eq_right hpos, sub_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [max_eq_left hneg, zero_pow two_ne_zero]
      have hbn : bulkRadiusM η n ≤ latticeSpanN h n := sub_nonpos.mp hneg
      have hmul_le : (bulkRadiusM η n) ^ 2 ≤ bulkRadiusM η n * latticeSpanN h n := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hbn hM_nn
      have hprod_nn : 0 ≤ bulkRadiusM η n * latticeSpanN h n := mul_nonneg hM_nn hδ_nn
      linarith only [hmul_le, hprod_nn]
  have hMn_le_sqn : bulkRadiusM η n ≤ ((η : ℝ) - 2) * Real.sqrt n := by
    have hM_sq : bulkRadiusM η n ^ 2 = ((η : ℝ) - 2) * Real.log (n : ℝ) :=
      bulkRadiusM_sq (by omega) hn
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (sub_le_self _ zero_le_one)
    have hη_ge2 : (1 : ℝ) ≤ (η : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη3
      linarith only [this]
    have hsq_le : bulkRadiusM η n ^ 2 ≤ (((η : ℝ) - 2) * Real.sqrt n) ^ 2 := by
      rw [hM_sq, mul_pow, Real.sq_sqrt hn_pos.le]
      have h1 : (η : ℝ) - 2 ≤ ((η : ℝ) - 2) ^ 2 := by nlinarith only [hη_ge2]
      exact mul_le_mul h1 hlog_le (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hcross : 2 * bulkRadiusM η n * latticeSpanN h n ≤ 2 * ((η : ℝ) - 2) * h := by
    rw [latticeSpanN_def]
    calc 2 * bulkRadiusM η n * (h / Real.sqrt n)
        ≤ 2 * (((η : ℝ) - 2) * Real.sqrt n) * (h / Real.sqrt n) := by gcongr
      _ = 2 * ((η : ℝ) - 2) * h := by field_simp [hsqn_pos.ne']
  have hpow_eq : Real.exp (-(((η : ℝ) - 2) * Real.log (n : ℝ)) / (8 * β)) =
      (n : ℝ) ^ (-(((η : ℝ) - 2) / (8 * β))) := by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  rw [← hpow_eq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [← bulkRadiusM_sq (by omega) hn, ← add_div, div_le_div_iff_of_pos_right (by positivity)]
  linarith only [hsq_ge, hcross]

end Papers.arxiv_2608_16144
