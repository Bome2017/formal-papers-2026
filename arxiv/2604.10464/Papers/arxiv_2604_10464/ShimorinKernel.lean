/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerang Li, Zipeng Wang, "On the converse of
   the Shimorin--Peláez--Rättyä--Wick theorem", arXiv:2604.10464,
   https://arxiv.org/abs/2604.10464, DOI: https://doi.org/10.4153/s0008439526102562. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_10464/README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.BergDuran

/-!
# Shimorin-Type Kernels, the Peláez–Rättyä–Wick Condition, and Berg–Durán Reciprocity

Formalizes the Shimorin-type kernel $S_\nu$, the Peláez–Rättyä–Wick divergence condition, and the
Berg–Durán reciprocal Hausdorff moment lemmas from Sections 1–2 of Yuerang Li and Zipeng Wang,
*On the converse of the Shimorin–Peláez–Rättyä–Wick theorem* (`arXiv:2604.10464`,
`2026-Shimorin_kernel-v7.tex`):

1. **Shimorin-type kernel** (`Papers.arxiv_2604_10464.shimorinKernel`): for a positive Borel
   measure $\nu$ on $[0, 1]$,
   $$S_\nu(z, w) = \frac{1}{1 - z \bar{w}} \int_0^1 \frac{1}{1 - r z \bar{w}} \,\mathrm{d}\nu(r),$$
   with conjugate symmetry, zero/origin/Dirac evaluations ($\delta_0$ giving the Szegő kernel and
   $\delta_1$ giving the classical Bergman kernel), integrability and Taylor series expansion on the
   open unit disc `Metric.ball (0 : ℂ) 1` with coefficients
   `HarmonicMoment.harmonicBernsteinTransform ν ((n : ℝ) + 1)`, and strict positivity on the
   diagonal for nonzero finite measures.
2. **Peláez–Rättyä–Wick condition** (`Papers.arxiv_2604_10464.IsPelaezRattyaWick`):
   $$\int_0^1 \frac{1}{1 - r} \,\mathrm{d}\nu(r) = \infty,$$
   proved equivalent for finite $\nu$ to divergence of the Taylor coefficients
   `HarmonicMoment.harmonicBernsteinTransform ν ((n : ℝ) + 1) → ∞` via monotone convergence,
   together with non-vanishing mass and Dirac/mixture witnesses.
3. **Section 2 Berg–Durán lemmas**: existence of the harmonic reciprocal Hausdorff moment measure
   with zero mass at $0$ and closed right-half-plane reciprocity identity
   (`harmonicHausdorffReciprocal_exists`, `exists_hausdorffMoment_reciprocal_of_represents`),
   Bernstein decomposition `harmonicBernsteinTransform_decomp`, multiplicative product convolution
   semigroup `harmonicProductSemigroup`, potential-kernel disintegration, and Mellin/moment
   representation `harmonicReciprocalMeasure_representation`.

## Main declarations

* `Papers.arxiv_2604_10464.shimorinKernel`, `Papers.arxiv_2604_10464.shimorinKernel_def`,
  `Papers.arxiv_2604_10464.shimorinKernel_conj_symm`,
  `Papers.arxiv_2604_10464.shimorinKernel_zero_measure`,
  `Papers.arxiv_2604_10464.shimorinKernel_zero_left`,
  `Papers.arxiv_2604_10464.shimorinKernel_zero_right`,
  `Papers.arxiv_2604_10464.shimorinKernel_dirac_zero`,
  `Papers.arxiv_2604_10464.shimorinKernel_dirac_one`,
  `Papers.arxiv_2604_10464.integrable_inv_one_sub_mul_of_mem_ball`,
  `Papers.arxiv_2604_10464.hasSum_shimorinKernel`,
  `Papers.arxiv_2604_10464.shimorinKernel_eq_tsum`,
  `Papers.arxiv_2604_10464.re_shimorinKernel_self_pos`.
* `Papers.arxiv_2604_10464.IsPelaezRattyaWick`,
  `Papers.arxiv_2604_10464.isPelaezRattyaWick_def`,
  `Papers.arxiv_2604_10464.isPelaezRattyaWick_iff`,
  `Papers.arxiv_2604_10464.isPelaezRattyaWick_iff_tendsto_harmonicBernsteinTransform`,
  `Papers.arxiv_2604_10464.IsPelaezRattyaWick.ne_zero`,
  `Papers.arxiv_2604_10464.IsPelaezRattyaWick.measure_univ_pos`,
  `Papers.arxiv_2604_10464.not_isPelaezRattyaWick_zero`,
  `Papers.arxiv_2604_10464.not_isPelaezRattyaWick_dirac_zero`,
  `Papers.arxiv_2604_10464.isPelaezRattyaWick_dirac_one`,
  `Papers.arxiv_2604_10464.isPelaezRattyaWick_dirac_zero_add_dirac_one`.
* `Papers.arxiv_2604_10464.sum_range_integral_pow_pos`,
  `Papers.arxiv_2604_10464.harmonicHausdorffReciprocal_exists`,
  `Papers.arxiv_2604_10464.exists_hausdorffMoment_reciprocal_of_represents`,
  `Papers.arxiv_2604_10464.harmonicBernsteinTransform_decomp`,
  `Papers.arxiv_2604_10464.harmonicProductSemigroup`,
  `Papers.arxiv_2604_10464.harmonicProductSemigroup_def`,
  `Papers.arxiv_2604_10464.harmonicProductSemigroup_zero`,
  `harmonicProductSemigroup_add`, `integral_rpow_harmonicProductSemigroup`,
  `lintegral_unitIntervalPotentialMeasure_eq_lintegral_harmonicProductSemigroup`,
  `harmonicReciprocalMeasure_representation`.

## Source correspondence

`2026-Shimorin_kernel-v7.tex` (`arXiv:2604.10464`):

* Section 1 (ll. 186–190, 218–221) and Section 2 (l. 347): `shimorinKernel`,
  `shimorinKernel_dirac_zero`, `hasSum_shimorinKernel`, `shimorinKernel_eq_tsum`.
* Section 1 (`\eqref{eq:prw}`, ll. 207–209, 233) and Section 2 (l. 279, ll. 362–365):
  `IsPelaezRattyaWick`, `isPelaezRattyaWick_iff_tendsto_harmonicBernsteinTransform`.
* Section 2, Lemma `\label{existence of harmonic Hausdorff moment sequence}` (ll. 293–307):
  `sum_range_integral_pow_pos`, `harmonicHausdorffReciprocal_exists`,
  `exists_hausdorffMoment_reciprocal_of_represents`.
* Section 2, Lemma `\label{representation of harmonic Hausdorff moment sequence}` (ll. 309–340):
  `harmonicBernsteinTransform_decomp`, `harmonicProductSemigroup`,
  `harmonicProductSemigroup_add`, `integral_rpow_harmonicProductSemigroup`,
  `lintegral_unitIntervalPotentialMeasure_eq_lintegral_harmonicProductSemigroup`,
  `harmonicReciprocalMeasure_representation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter HarmonicMoment MeasureTheory Metric Set Topology
open scoped ENNReal NNReal unitInterval ComplexConjugate

namespace Papers.arxiv_2604_10464

/-! ### 1. Shimorin-type kernel -/

section ShimorinKernel

/-- The Shimorin-type kernel associated to a positive Borel measure `ν` on `unitInterval`:
`shimorinKernel ν z w = (1 - z * star w)⁻¹ * ∫ r : unitInterval, (1 - (r : ℂ) * (z * star w))⁻¹ ∂ν`.
-/
def shimorinKernel (ν : Measure unitInterval) (z w : ℂ) : ℂ :=
  (1 - z * star w)⁻¹ * ∫ r : unitInterval, (1 - (r : ℂ) * (z * star w))⁻¹ ∂ν

/-- Definitional unfolding of `shimorinKernel`. -/
theorem shimorinKernel_def (ν : Measure unitInterval) (z w : ℂ) :
    shimorinKernel ν z w =
      (1 - z * star w)⁻¹ * ∫ r : unitInterval, (1 - (r : ℂ) * (z * star w))⁻¹ ∂ν := by
  rfl

/-- Conjugate symmetry of `shimorinKernel`: swapping arguments conjugates the kernel. -/
theorem shimorinKernel_conj_symm (ν : Measure unitInterval) (z w : ℂ) :
    shimorinKernel ν w z = star (shimorinKernel ν z w) := by
  rw [shimorinKernel_def, shimorinKernel_def, star_mul', star_inv₀, star_sub, star_one,
    star_mul', star_star, mul_comm w (star z), Complex.star_def, ← integral_conj]
  congr 2
  ext r
  simp only [map_inv₀, map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.star_def,
    star_star, mul_comm (star z) w]

/-- The Shimorin-type kernel of the zero measure vanishes identically. -/
@[simp, grind =]
theorem shimorinKernel_zero_measure (z w : ℂ) :
    shimorinKernel 0 z w = 0 := by
  simp [shimorinKernel_def]

/-- Evaluation of `shimorinKernel` at `z = 0` equals the total real mass of `ν`. -/
@[simp, grind =]
theorem shimorinKernel_zero_left (ν : Measure unitInterval) (w : ℂ) :
    shimorinKernel ν 0 w = (ν.real Set.univ : ℂ) := by
  simp [shimorinKernel_def]

/-- Evaluation of `shimorinKernel` at `w = 0` equals the total real mass of `ν`. -/
@[simp, grind =]
theorem shimorinKernel_zero_right (ν : Measure unitInterval) (z : ℂ) :
    shimorinKernel ν z 0 = (ν.real Set.univ : ℂ) := by
  simp [shimorinKernel_def]

/-- The Shimorin-type kernel of the Dirac mass at `0` is the Szegő kernel `(1 - z * star w)⁻¹`.
-/
@[simp, grind =]
theorem shimorinKernel_dirac_zero (z w : ℂ) :
    shimorinKernel (Measure.dirac (0 : unitInterval)) z w = (1 - z * star w)⁻¹ := by
  simp [shimorinKernel_def]

/-- The Shimorin-type kernel of the Dirac mass at `1` is the classical Bergman kernel
`(1 - z * star w) ^ (-2 : ℤ)`. -/
@[simp, grind =]
theorem shimorinKernel_dirac_one (z w : ℂ) :
    shimorinKernel (Measure.dirac (1 : unitInterval)) z w = (1 - z * star w) ^ (-2 : ℤ) := by
  rw [shimorinKernel_def, integral_dirac]
  simp [zpow_neg, sq]

private lemma norm_mul_star_lt_one_of_mem_ball {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) : ‖z * star w‖ < 1 := by
  rw [norm_mul, norm_star]
  calc
    ‖z‖ * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact (mem_ball_zero_iff.mp hz).le
    _ = ‖w‖ := one_mul _
    _ < 1 := mem_ball_zero_iff.mp hw

private lemma norm_coe_mul_lt_one_of_mem_ball {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (r : unitInterval) : ‖(r : ℂ) * (z * star w)‖ < 1 := by
  have hq : ‖z * star w‖ < 1 := norm_mul_star_lt_one_of_mem_ball hz hw
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) r.2.2).trans_lt hq

/-- For any finite Borel measure `ν` on `unitInterval` and `z, w ∈ Metric.ball (0 : ℂ) 1`, the
integrand `r ↦ (1 - (r : ℂ) * (z * star w))⁻¹` is `ν`-integrable. -/
theorem integrable_inv_one_sub_mul_of_mem_ball (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    Integrable (fun r : unitInterval ↦ (1 - (r : ℂ) * (z * star w))⁻¹) ν := by
  have hne : ∀ r : unitInterval, 1 - (r : ℂ) * (z * star w) ≠ 0 := fun r h0 ↦ by
    have hlt := norm_coe_mul_lt_one_of_mem_ball hz hw r
    have h1 : (r : ℂ) * (z * star w) = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hcont : Continuous (fun r : unitInterval ↦ (1 - (r : ℂ) * (z * star w))⁻¹) :=
    Continuous.inv₀
      (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
        continuous_const))
      hne
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Power-series expansion of `shimorinKernel`**: for any finite Borel measure `ν` on
`unitInterval` and `z, w ∈ Metric.ball (0 : ℂ) 1`,
`HasSum (fun n ↦ (harmonicBernsteinTransform ν ((n : ℝ) + 1) : ℂ) * (z * star w) ^ n)`
`(shimorinKernel ν z w)`. -/
theorem hasSum_shimorinKernel (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦ (harmonicBernsteinTransform ν ((n : ℝ) + 1) : ℂ) * (z * star w) ^ n)
      (shimorinKernel ν z w) := by
  let q : ℂ := z * star w
  have hq : ‖q‖ < 1 := norm_mul_star_lt_one_of_mem_ball hz hw
  let f : ℕ → ℂ := fun k ↦ q ^ k
  have hf_sum : HasSum f (1 - q)⁻¹ := hasSum_geometric_of_norm_lt_one hq
  have hf_norm : Summable (fun k : ℕ ↦ ‖f k‖) := by
    simp_rw [f, norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg q) hq
  let g : ℕ → ℂ := fun m ↦ (∫ r : unitInterval, (r : ℂ) ^ m ∂ν) * q ^ m
  have hmom_bd : ∀ m : ℕ, ‖∫ r : unitInterval, (r : ℂ) ^ m ∂ν‖ ≤ ν.real Set.univ := fun m ↦ by
    calc
      ‖∫ r : unitInterval, (r : ℂ) ^ m ∂ν‖
          ≤ ∫ r : unitInterval, ‖(r : ℂ) ^ m‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _r : unitInterval, (1 : ℝ) ∂ν := by
          refine integral_mono ?_ (integrable_const 1) fun r ↦ ?_
          · exact ((Complex.continuous_ofReal.comp continuous_subtype_val).pow m).norm
              |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg r.2.1]
            exact pow_le_one₀ r.2.1 r.2.2
      _ = ν.real Set.univ := by simp
  have hg_norm : Summable (fun m : ℕ ↦ ‖g m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (ν.real Set.univ))
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hmom_bd m) (pow_nonneg (norm_nonneg q) m)
  let F : ℕ → unitInterval → ℂ := fun m r ↦ (r : ℂ) ^ m * q ^ m
  have hF_int : ∀ m : ℕ, Integrable (F m) ν := fun m ↦
    (((Complex.continuous_ofReal.comp continuous_subtype_val).pow m).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_norm_sum : Summable (fun m : ℕ ↦ ∫ r : unitInterval, ‖F m r‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (ν.real Set.univ))
    calc
      ∫ r : unitInterval, ‖F m r‖ ∂ν
          ≤ ∫ _r : unitInterval, ‖q‖ ^ m ∂ν := by
          refine integral_mono (hF_int m).norm (integrable_const _) fun r ↦ ?_
          dsimp only [F]
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.2.1]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) m)
            (pow_le_one₀ r.2.1 r.2.2)
      _ = ν.real Set.univ * ‖q‖ ^ m := by simp
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hg_tsum : (∑' m : ℕ, g m) = ∫ r : unitInterval, (1 - (r : ℂ) * q)⁻¹ ∂ν := by
    have hterm : ∀ m : ℕ, g m = ∫ r : unitInterval, F m r ∂ν := fun m ↦ by
      dsimp only [g, F]
      rw [integral_mul_const]
    have hpt : ∀ r : unitInterval, (∑' m : ℕ, F m r) = (1 - (r : ℂ) * q)⁻¹ := fun r ↦ by
      have hrq : ‖(r : ℂ) * q‖ < 1 := norm_coe_mul_lt_one_of_mem_ball hz hw r
      exact ((hasSum_geometric_of_norm_lt_one hrq).congr_fun fun m ↦ by
        simp only [F, q, mul_pow]).tsum_eq
    simp_rw [hterm, hswap, hpt]
  have hprod := hasSum_sum_range_mul_of_summable_norm hg_norm hf_norm
  rw [hg_tsum, hf_sum.tsum_eq, mul_comm, ← shimorinKernel_def] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hcoeff : ∀ k ∈ Finset.range (n + 1),
      g k * f (n - k) = (∫ r : unitInterval, (r : ℂ) ^ k ∂ν) * q ^ n := fun k hk ↦ by
    dsimp only [g, f]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_mul]
  congr 1
  have hreal : ∀ k : ℕ,
      ∫ r : unitInterval, (r : ℂ) ^ k ∂ν = ((∫ r : unitInterval, (r : ℝ) ^ k ∂ν : ℝ) : ℂ) :=
    fun k ↦ by
      have hint : Integrable (fun r : unitInterval ↦ (r : ℝ) ^ k) ν :=
        (continuous_subtype_val.pow k).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have heq : (fun r : unitInterval ↦ (r : ℂ) ^ k) =
          fun r : unitInterval ↦ Complex.ofRealCLM ((r : ℝ) ^ k) := by
        ext r; simp
      rw [heq, Complex.ofRealCLM.integral_comp_comm hint]
      rfl
  simp_rw [hreal]
  rw [← Complex.ofReal_sum, harmonicBernsteinTransform_natCast_add_one ν n]

/-- Closed `tsum` form of `hasSum_shimorinKernel`. -/
theorem shimorinKernel_eq_tsum (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    shimorinKernel ν z w =
      ∑' n : ℕ, (harmonicBernsteinTransform ν ((n : ℝ) + 1) : ℂ) * (z * star w) ^ n :=
  (hasSum_shimorinKernel ν hz hw).tsum_eq.symm

/-- On the diagonal `z ∈ Metric.ball (0 : ℂ) 1`, the Shimorin-type kernel of any nonzero finite
measure `ν` on `unitInterval` has strictly positive real part. -/
theorem re_shimorinKernel_self_pos (ν : Measure unitInterval) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (shimorinKernel ν z z).re := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsq_lt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr hsq_lt
  have hr_pos : ∀ r : unitInterval, 0 < 1 - (r : ℝ) * ‖z‖ ^ 2 := fun r ↦ by
    have hle : (r : ℝ) * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg ‖z‖) r.2.2
    linarith
  have hint_real : Integrable (fun r : unitInterval ↦ (1 - (r : ℝ) * ‖z‖ ^ 2)⁻¹) ν := by
    have hcont : Continuous (fun r : unitInterval ↦ (1 - (r : ℝ) * ‖z‖ ^ 2)⁻¹) :=
      Continuous.inv₀ (continuous_const.sub (continuous_subtype_val.mul continuous_const))
        fun r ↦ (hr_pos r).ne'
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hker_real : shimorinKernel ν z z =
      (((1 - ‖z‖ ^ 2)⁻¹ * ∫ r : unitInterval, (1 - (r : ℝ) * ‖z‖ ^ 2)⁻¹ ∂ν : ℝ) : ℂ) := by
    rw [shimorinKernel_def, hzz]
    have heq : (fun r : unitInterval ↦ (1 - (r : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹) =
        fun r : unitInterval ↦ Complex.ofRealCLM ((1 - (r : ℝ) * ‖z‖ ^ 2)⁻¹) := by
      ext r
      simp [Complex.ofRealCLM_apply]
    rw [heq, Complex.ofRealCLM.integral_comp_comm hint_real]
    simp [Complex.ofRealCLM_apply]
  rw [hker_real, Complex.ofReal_re]
  have hge_one : (1 : ℝ) * ν.real Set.univ ≤
      ∫ r : unitInterval, (1 - (r : ℝ) * ‖z‖ ^ 2)⁻¹ ∂ν := by
    calc
      (1 : ℝ) * ν.real Set.univ
          = ∫ _r : unitInterval, (1 : ℝ) ∂ν := by simp [mul_comm]
      _ ≤ ∫ r : unitInterval, (1 - (r : ℝ) * ‖z‖ ^ 2)⁻¹ ∂ν := by
          refine integral_mono (integrable_const 1) hint_real fun r ↦ ?_
          rw [one_le_inv₀ (hr_pos r)]
          have hnn : 0 ≤ (r : ℝ) * ‖z‖ ^ 2 := mul_nonneg r.2.1 (sq_nonneg ‖z‖)
          linarith
  have hnu_pos : 0 < ν.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hν) (measure_ne_top ν Set.univ)
  exact mul_pos (inv_pos.mpr hden_pos) (lt_of_lt_of_le (by linarith) hge_one)

end ShimorinKernel

/-! ### 2. Peláez–Rättyä–Wick condition -/

section PelaezRattyaWick

/-- The **Peláez–Rättyä–Wick condition** on a Borel measure `ν` on `unitInterval`:
`∫⁻ r : unitInterval, (ENNReal.ofReal (1 - (r : ℝ)))⁻¹ ∂ν = ⊤`. -/
def IsPelaezRattyaWick (ν : Measure unitInterval) : Prop :=
  ∫⁻ r : unitInterval, (ENNReal.ofReal (1 - (r : ℝ)))⁻¹ ∂ν = ⊤

/-- Definitional unfolding of `IsPelaezRattyaWick`. -/
theorem isPelaezRattyaWick_def (ν : Measure unitInterval) :
    IsPelaezRattyaWick ν =
      (∫⁻ r : unitInterval, (ENNReal.ofReal (1 - (r : ℝ)))⁻¹ ∂ν = ⊤) := by
  rfl

/-- Characterization of `IsPelaezRattyaWick`. -/
@[simp, grind =]
theorem isPelaezRattyaWick_iff {ν : Measure unitInterval} :
    IsPelaezRattyaWick ν ↔
      ∫⁻ r : unitInterval, (ENNReal.ofReal (1 - (r : ℝ)))⁻¹ ∂ν = ⊤ := by
  rfl

/-- **Peláez–Rättyä–Wick coefficient divergence equivalence**: for any finite Borel measure `ν`
on `unitInterval`, `IsPelaezRattyaWick ν` holds if and only if
`HarmonicMoment.harmonicBernsteinTransform ν ((n : ℝ) + 1) → ∞` as `n → ∞`. -/
theorem isPelaezRattyaWick_iff_tendsto_harmonicBernsteinTransform
    (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    IsPelaezRattyaWick ν ↔
      Tendsto (fun n : ℕ ↦ harmonicBernsteinTransform ν ((n : ℝ) + 1)) atTop atTop := by
  let g : ℕ → unitInterval → ℝ≥0∞ := fun n r ↦
    ENNReal.ofReal (harmonicBernsteinKernel ((n : ℝ) + 1) (r : ℝ))
  let F : unitInterval → ℝ≥0∞ := fun r ↦ (ENNReal.ofReal (1 - (r : ℝ)))⁻¹
  have hg_meas : ∀ n : ℕ, AEMeasurable (g n) ν := fun n ↦
    (ENNReal.measurable_ofReal.comp
      ((measurable_harmonicBernsteinKernel ((n : ℝ) + 1)).comp
        measurable_subtype_coe)).aemeasurable
  have hg_mono : ∀ᵐ r ∂ν, Monotone (fun n : ℕ ↦ g n r) :=
    Eventually.of_forall fun r m n hmn ↦ ENNReal.ofReal_le_ofReal <|
      harmonicBernsteinKernel_monotoneOn r.2
        (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hg_tend : ∀ᵐ r ∂ν, Tendsto (fun n : ℕ ↦ g n r) atTop (𝓝 (F r)) := by
    refine Eventually.of_forall fun r ↦ ?_
    by_cases hr1 : (r : ℝ) = 1
    · have hF1 : F r = ⊤ := by simp [F, hr1]
      have hg1 : ∀ n : ℕ, g n r = ENNReal.ofReal ((n : ℝ) + 1) := fun n ↦ by
        simp [g, hr1, harmonicBernsteinKernel_one_right]
      simp_rw [hF1, hg1, ENNReal.tendsto_ofReal_nhds_top]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    · have hr_lt : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 hr1
      have h1r_pos : 0 < 1 - (r : ℝ) := sub_pos.mpr hr_lt
      have hF_eq : F r = ENNReal.ofReal (1 - (r : ℝ))⁻¹ := by
        dsimp only [F]
        exact (ENNReal.ofReal_inv_of_pos h1r_pos).symm
      rw [hF_eq]
      by_cases hr0 : (r : ℝ) = 0
      · have hg0 : ∀ n : ℕ, g n r = ENNReal.ofReal (1 - (r : ℝ))⁻¹ := fun n ↦ by
          simp [g, hr0]
        simp_rw [hg0]
        exact tendsto_const_nhds
      · have h_real : Tendsto (fun n : ℕ ↦
            harmonicBernsteinKernel ((n : ℝ) + 1) (r : ℝ))
            atTop (𝓝 (1 - (r : ℝ))⁻¹) := by
          have hpow : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one r.2.1 hr_lt).comp (tendsto_add_atTop_nat 1)
          have hdiv : Tendsto (fun n : ℕ ↦ (1 - (r : ℝ) ^ (n + 1)) / (1 - (r : ℝ)))
              atTop (𝓝 ((1 - 0) / (1 - (r : ℝ)))) :=
            (tendsto_const_nhds.sub hpow).div_const (1 - (r : ℝ))
          rw [sub_zero, one_div] at hdiv
          refine hdiv.congr fun n ↦ ?_
          rw [harmonicBernsteinKernel_of_ne _ hr0 hr1]
          have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
          rw [hcast, Real.rpow_natCast]
        exact (ENNReal.continuous_ofReal.tendsto (1 - (r : ℝ))⁻¹).comp h_real
  have hl := lintegral_tendsto_of_tendsto_of_monotone hg_meas hg_mono hg_tend
  have hlin_eq : ∀ n : ℕ,
      ∫⁻ r : unitInterval, g n r ∂ν =
        ENNReal.ofReal (harmonicBernsteinTransform ν ((n : ℝ) + 1)) := fun n ↦ by
    rw [harmonicBernsteinTransform_def]
    refine (ofReal_integral_eq_lintegral_ofReal
      (integrable_harmonicBernsteinKernel ν (by positivity))
      (Eventually.of_forall fun r ↦
        harmonicBernsteinKernel_nonneg (by positivity) r.2)).symm
  simp_rw [hlin_eq] at hl
  rw [isPelaezRattyaWick_iff]
  change (∫⁻ r : unitInterval, F r ∂ν = ⊤) ↔ _
  constructor
  · intro htop
    rw [htop] at hl
    exact ENNReal.tendsto_ofReal_nhds_top.mp hl
  · intro htop
    exact tendsto_nhds_unique hl (ENNReal.tendsto_ofReal_nhds_top.mpr htop)

/-- Any measure satisfying `IsPelaezRattyaWick` is nonzero. -/
theorem IsPelaezRattyaWick.ne_zero {ν : Measure unitInterval} (hν : IsPelaezRattyaWick ν) :
    ν ≠ 0 := by
  intro h0
  rw [isPelaezRattyaWick_iff, h0, lintegral_zero_measure] at hν
  exact ENNReal.zero_ne_top hν

/-- Any finite measure satisfying `IsPelaezRattyaWick` has strictly positive total real mass. -/
theorem IsPelaezRattyaWick.measure_univ_pos {ν : Measure unitInterval} [IsFiniteMeasure ν]
    (hν : IsPelaezRattyaWick ν) : 0 < ν.real Set.univ := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp hν.ne_zero)
    (measure_ne_top ν Set.univ)

/-- The zero measure does not satisfy `IsPelaezRattyaWick`. -/
theorem not_isPelaezRattyaWick_zero : ¬ IsPelaezRattyaWick 0 := fun h ↦
  h.ne_zero rfl

/-- The Dirac mass at `0` does not satisfy `IsPelaezRattyaWick`. -/
theorem not_isPelaezRattyaWick_dirac_zero :
    ¬ IsPelaezRattyaWick (Measure.dirac (0 : unitInterval)) := by
  rw [isPelaezRattyaWick_iff, lintegral_dirac' _ (by fun_prop)]
  simp

/-- The Dirac mass at `1` satisfies `IsPelaezRattyaWick`. -/
theorem isPelaezRattyaWick_dirac_one :
    IsPelaezRattyaWick (Measure.dirac (1 : unitInterval)) := by
  rw [isPelaezRattyaWick_iff, lintegral_dirac' _ (by fun_prop)]
  simp

/-- The mixture `Measure.dirac 0 + Measure.dirac 1` satisfies `IsPelaezRattyaWick`. -/
theorem isPelaezRattyaWick_dirac_zero_add_dirac_one :
    IsPelaezRattyaWick (Measure.dirac (0 : unitInterval) + Measure.dirac (1 : unitInterval)) := by
  rw [isPelaezRattyaWick_iff, lintegral_add_measure, lintegral_dirac' _ (by fun_prop),
    lintegral_dirac' _ (by fun_prop)]
  simp

end PelaezRattyaWick

/-! ### 3. Section 2 Berg–Durán Lemmas -/

section BergDuranLemmas

/-- For any nonzero finite Borel measure `ν` on `unitInterval` and `n : ℕ`, the `n`-th harmonic
partial sum `∑ k ∈ Finset.range (n + 1), ∫ t, (t : ℝ) ^ k ∂ν` is strictly positive. -/
theorem sum_range_integral_pow_pos (ν : Measure unitInterval) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (n : ℕ) :
    0 < ∑ k ∈ Finset.range (n + 1), ∫ t : unitInterval, (t : ℝ) ^ k ∂ν := by
  rw [← harmonicBernsteinTransform_natCast_add_one ν n]
  exact harmonicBernsteinTransform_pos ν hν (by positivity)

/-- **Existence of harmonic Hausdorff reciprocal measure**: for any nonzero finite Borel measure `ν`
on `unitInterval`, there exists a finite Borel measure `μ` on `unitInterval` representing
`n ↦ (∑ k ∈ Finset.range (n + 1), ∫ t, (t : ℝ) ^ k ∂ν)⁻¹` with `μ {0} = 0` and satisfying
`(harmonicMomentTransform ν z) * ∫ t, (t : ℂ) ^ z ∂μ = 1` for all `0 ≤ z.re`. -/
theorem harmonicHausdorffReciprocal_exists (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) :
    ∃ μ : Measure unitInterval,
      IsFiniteMeasure μ ∧
      TauCeti.RepresentsHausdorffMoment μ
        (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), ∫ t : unitInterval, (t : ℝ) ^ k ∂ν)⁻¹) ∧
      μ {(0 : unitInterval)} = 0 ∧
      ∀ z : ℂ, 0 ≤ z.re →
        harmonicMomentTransform ν z * ∫ t : unitInterval, ((t : ℝ) : ℂ) ^ z ∂μ = 1 :=
  ⟨harmonicReciprocalMeasure ν,
    isFiniteMeasure_harmonicReciprocalMeasure ν,
    representsHausdorffMoment_harmonicReciprocalMeasure ν hν,
    harmonicReciprocalMeasure_singleton_zero ν,
    fun _ hz ↦ harmonicMomentTransform_mul_integral_cpow_harmonicReciprocalMeasure ν hν hz⟩

/-- **Sequence form of the Berg–Durán existence lemma**: if `a : ℕ → ℝ` is the Hausdorff moment
sequence of a nonzero measure `ν` on `unitInterval`, then `n ↦ (∑ k ∈ Finset.range (n + 1), a k)⁻¹`
is a Hausdorff moment sequence whose representing measure `μ` satisfies `μ {0} = 0` and the
right-half-plane reciprocity identity. -/
theorem exists_hausdorffMoment_reciprocal_of_represents (ν : Measure unitInterval) (a : ℕ → ℝ)
    (hrep : TauCeti.RepresentsHausdorffMoment ν a) (hν : ν ≠ 0) :
    ∃ μ : Measure unitInterval,
      IsFiniteMeasure μ ∧
      TauCeti.RepresentsHausdorffMoment μ (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k)⁻¹) ∧
      μ {(0 : unitInterval)} = 0 ∧
      ∀ z : ℂ, 0 ≤ z.re →
        harmonicMomentTransform ν z * ∫ t : unitInterval, ((t : ℝ) : ℂ) ^ z ∂μ = 1 := by
  have _hfin : IsFiniteMeasure ν := hrep.isFiniteMeasure
  simpa only [hrep.integral_pow_eq] using harmonicHausdorffReciprocal_exists ν hν

/-- **Atom/interior decomposition of `harmonicBernsteinTransform`**: for any finite Borel measure
`ν` on `unitInterval` and `0 ≤ s`,
`harmonicBernsteinTransform ν s = ν.real {0} + ν.real {1} * s + ∫ t in (0, 1), kernel s t ∂ν`. -/
theorem harmonicBernsteinTransform_decomp (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) :
    harmonicBernsteinTransform ν s =
      ν.real {(0 : unitInterval)} + ν.real {(1 : unitInterval)} * s +
        ∫ t in {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1},
          harmonicBernsteinKernel s (t : ℝ) ∂ν := by
  let U : Set unitInterval := {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
  have hU_meas : MeasurableSet U :=
    (isOpen_lt continuous_const continuous_subtype_val).measurableSet.inter
      (isOpen_lt continuous_subtype_val continuous_const).measurableSet
  have hdisj01 : Disjoint ({(0 : unitInterval)} : Set unitInterval) {(1 : unitInterval)} := by
    simp
  have hdisj01U : Disjoint ({(0 : unitInterval), (1 : unitInterval)} : Set unitInterval) U := by
    rw [Set.disjoint_left]
    rintro t (rfl | rfl) htU
    · exact absurd htU.1 (by simp)
    · exact absurd htU.2 (by simp)
  have huniv : ({(0 : unitInterval), (1 : unitInterval)} ∪ U : Set unitInterval) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · exact Or.inl (Or.inl (Subtype.ext h0))
    · rcases eq_or_ne (t : ℝ) 1 with h1 | h1
      · exact Or.inl (Or.inr (Subtype.ext h1))
      · exact Or.inr ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩
  have hdecomp : ν = ν.restrict {0} + ν.restrict {1} + ν.restrict U := by
    have h01 : ν.restrict {(0 : unitInterval), 1} = ν.restrict {0} + ν.restrict {1} := by
      rw [← Set.singleton_union]
      exact Measure.restrict_union hdisj01 (measurableSet_singleton 1)
    have hfull : ν = ν.restrict {(0 : unitInterval), 1} + ν.restrict U := by
      conv_lhs => rw [← Measure.restrict_univ (μ := ν), ← huniv]
      exact Measure.restrict_union hdisj01U hU_meas
    rwa [h01] at hfull
  have hint := integrable_harmonicBernsteinKernel ν hs
  rw [harmonicBernsteinTransform_def]
  conv_lhs => rw [hdecomp]
  rw [integral_add_measure
    ((hint.mono_measure Measure.restrict_le_self).add_measure
      (hint.mono_measure Measure.restrict_le_self))
    (hint.mono_measure Measure.restrict_le_self),
    integral_add_measure
      (hint.mono_measure Measure.restrict_le_self)
      (hint.mono_measure Measure.restrict_le_self)]
  have hp0 : ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {0}) =
      ν.real {(0 : unitInterval)} := by
    have hcongr : ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {0}) =
        ∫ _ : unitInterval, (1 : ℝ) ∂(ν.restrict {0}) := by
      refine integral_congr_ae ((ae_restrict_mem (measurableSet_singleton 0)).mono fun t ht ↦ ?_)
      rw [Set.mem_singleton_iff.mp ht]; simp
    rw [hcongr, integral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← measureReal_def]
  have hp1 : ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {1}) =
      ν.real {(1 : unitInterval)} * s := by
    have hcongr : ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {1}) =
        ∫ _ : unitInterval, s ∂(ν.restrict {1}) := by
      refine integral_congr_ae ((ae_restrict_mem (measurableSet_singleton 1)).mono fun t ht ↦ ?_)
      rw [Set.mem_singleton_iff.mp ht]; simp
    rw [hcongr, integral_const, smul_eq_mul, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← measureReal_def]
  rw [hp0, hp1]

/-- Multiplicative product convolution semigroup on `unitInterval` associated to a Borel measure
`ν` on `unitInterval`, obtained by pushing forward `TauCeti.subordinatorMeasure` along
`t ↦ exp (-t)`. -/
def harmonicProductSemigroup (ν : Measure unitInterval) (t : ℝ≥0) : Measure unitInterval :=
  (TauCeti.subordinatorMeasure (harmonicBernsteinTransform ν) t).map expNegUnitInterval

/-- Definitional unfolding of `harmonicProductSemigroup`. -/
theorem harmonicProductSemigroup_def (ν : Measure unitInterval) (t : ℝ≥0) :
    harmonicProductSemigroup ν t =
      (TauCeti.subordinatorMeasure (harmonicBernsteinTransform ν) t).map expNegUnitInterval := by
  rfl

/-- Every measure in `harmonicProductSemigroup ν t` is finite. -/
instance isFiniteMeasure_harmonicProductSemigroup (ν : Measure unitInterval) (t : ℝ≥0) :
    IsFiniteMeasure (harmonicProductSemigroup ν t) := by
  rw [harmonicProductSemigroup_def]
  exact Measure.isFiniteMeasure_map _ _

/-- At `t = 0`, `harmonicProductSemigroup ν 0` is the Dirac mass at `1`. -/
@[simp, grind =]
theorem harmonicProductSemigroup_zero (ν : Measure unitInterval) :
    harmonicProductSemigroup ν 0 = Measure.dirac (1 : unitInterval) := by
  rw [harmonicProductSemigroup_def, TauCeti.subordinatorMeasure_zero,
    Measure.map_dirac' measurable_expNegUnitInterval]
  have h0 : expNegUnitInterval 0 = 1 := by
    ext; simp [coe_expNegUnitInterval]
  rw [h0]

/-- Multiplicative convolution semigroup property of `harmonicProductSemigroup`:
`harmonicProductSemigroup ν (s + t)` is the pushforward of the product measure
`(harmonicProductSemigroup ν s).prod (harmonicProductSemigroup ν t)` under multiplication on
`unitInterval`. -/
theorem harmonicProductSemigroup_add (ν : Measure unitInterval) [IsFiniteMeasure ν] (s t : ℝ≥0) :
    harmonicProductSemigroup ν (s + t) =
      ((harmonicProductSemigroup ν s).prod (harmonicProductSemigroup ν t)).map
        (fun p : unitInterval × unitInterval ↦ p.1 * p.2) := by
  let f : ℝ → ℝ := harmonicBernsteinTransform ν
  have hf : TauCeti.IsBernsteinFunction f :=
    isBernsteinFunction_harmonicBernsteinTransform ν
  let e : ℝ≥0 → unitInterval := expNegUnitInterval
  have he : Measurable e := measurable_expNegUnitInterval
  have hmul_meas : Measurable (fun p : unitInterval × unitInterval ↦ p.1 * p.2) := by fun_prop
  have hadd_meas : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) := by fun_prop
  rw [harmonicProductSemigroup_def, harmonicProductSemigroup_def, harmonicProductSemigroup_def,
    Measure.map_prod_map _ _ he he, Measure.map_map hmul_meas (he.prodMap he),
    hf.subordinatorMeasure_add s t, Measure.conv, Measure.map_map he hadd_meas]
  congr 1
  ext p
  simp only [Function.comp_def, Prod.map]
  change (e (p.1 + p.2) : ℝ) = (e p.1 : ℝ) * (e p.2 : ℝ)
  rw [coe_expNegUnitInterval, coe_expNegUnitInterval,
    coe_expNegUnitInterval, NNReal.coe_add, neg_add, Real.exp_add]

/-- Mellin moment identity for `harmonicProductSemigroup`: for `0 ≤ s`,
`∫ x : unitInterval, (x : ℝ) ^ s ∂(harmonicProductSemigroup ν t) =`
`Real.exp (-((t : ℝ) * harmonicBernsteinTransform ν s))`. -/
theorem integral_rpow_harmonicProductSemigroup (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x : unitInterval, (x : ℝ) ^ s ∂(harmonicProductSemigroup ν t) =
      Real.exp (-((t : ℝ) * harmonicBernsteinTransform ν s)) := by
  rw [harmonicProductSemigroup_def,
    integral_map measurable_expNegUnitInterval.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : unitInterval ↦ (x : ℝ) ^ s) _)]
  have heq : (fun u : ℝ≥0 ↦ (expNegUnitInterval u : ℝ) ^ s) =
      fun u : ℝ≥0 ↦ Real.exp (-(s * (u : ℝ))) := by
    ext u
    rw [coe_expNegUnitInterval, ← Real.exp_mul]
    congr 1; ring
  simp_rw [heq]
  rw [← TauCeti.laplaceTransform_apply,
    (isBernsteinFunction_harmonicBernsteinTransform ν).laplaceTransform_subordinatorMeasure
      t hs]

/-- Disintegration of `unitIntervalPotentialMeasure (harmonicBernsteinTransform ν)` against
`harmonicProductSemigroup ν` over `TauCeti.nnvolume`. -/
theorem lintegral_unitIntervalPotentialMeasure_eq_lintegral_harmonicProductSemigroup
    (ν : Measure unitInterval) [IsFiniteMeasure ν] {h : unitInterval → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x : unitInterval, h x
        ∂(unitIntervalPotentialMeasure (harmonicBernsteinTransform ν)) =
      ∫⁻ t : ℝ≥0, ∫⁻ x : unitInterval, h x ∂(harmonicProductSemigroup ν t) ∂TauCeti.nnvolume := by
  rw [unitIntervalPotentialMeasure_def,
    lintegral_map hh measurable_expNegUnitInterval,
    lintegral_bernsteinPotentialMeasure
      (isBernsteinFunction_harmonicBernsteinTransform ν)
      (by fun_prop : Measurable fun u : ℝ≥0 ↦ h (expNegUnitInterval u))]
  refine lintegral_congr fun t ↦ ?_
  rw [harmonicProductSemigroup_def, lintegral_map hh measurable_expNegUnitInterval]

/-- **Berg–Durán representation of the harmonic reciprocal measure**: for any nonzero finite Borel
measure `ν` on `unitInterval`, with
`κ := unitIntervalPotentialMeasure (harmonicBernsteinTransform ν)`,
`harmonicReciprocalMeasure ν` has density `(t : ℝ)` against `κ`, `κ` has Mellin moments
`(harmonicBernsteinTransform ν s)⁻¹` for `s > 0`, `harmonicReciprocalMeasure ν` has Mellin moments
`(harmonicBernsteinTransform ν (s + 1))⁻¹` for `s ≥ 0`, and the harmonic reciprocal sequence
`(∑ k ∈ Finset.range (n + 1), ∫ t, (t : ℝ) ^ k ∂ν)⁻¹` equals
`(harmonicBernsteinTransform ν ((n : ℝ) + 1))⁻¹`. -/
theorem harmonicReciprocalMeasure_representation (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) :
    let κ := unitIntervalPotentialMeasure (harmonicBernsteinTransform ν)
    harmonicReciprocalMeasure ν =
        κ.withDensity (fun t : unitInterval ↦ ENNReal.ofReal (t : ℝ)) ∧
      (∀ s : ℝ, 0 < s →
        ∫ t : unitInterval, (t : ℝ) ^ s ∂κ = (harmonicBernsteinTransform ν s)⁻¹) ∧
      (∀ s : ℝ, 0 ≤ s →
        ∫ t : unitInterval, (t : ℝ) ^ s ∂(harmonicReciprocalMeasure ν) =
          (harmonicBernsteinTransform ν (s + 1))⁻¹) ∧
      (∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), ∫ t : unitInterval, (t : ℝ) ^ k ∂ν)⁻¹ =
          (harmonicBernsteinTransform ν ((n : ℝ) + 1))⁻¹) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [harmonicReciprocalMeasure_def, ite_eq_right hν]
  · intro s hs
    exact integral_rpow_unitIntervalPotentialMeasure
      (isBernsteinFunction_harmonicBernsteinTransform ν)
      (fun _ hr ↦ harmonicBernsteinTransform_pos ν hν hr) hs
  · intro s hs
    exact integral_rpow_harmonicReciprocalMeasure ν hν hs
  · intro n
    rw [harmonicBernsteinTransform_natCast_add_one ν n]

end BergDuranLemmas

end Papers.arxiv_2604_10464

end
