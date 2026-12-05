module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.HyperbolicIntegrals
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Onsager's Single Logarithmic Integral and Chebyshev Finite Product Identities

Exact single-variable analytic identities underlying the free-energy evaluation for the
two-dimensional Ising model and its small-angle quaternion approximation (`arXiv:2607.16735v1`):

1. **Onsager's logarithmic integral**: for all `z : ℝ`,
   `(1 / π) * ∫ τ in 0..π, log (2 * cosh z - 2 * cos τ) = |z|`.
2. **Chebyshev / roots-of-unity hyperbolic product identities**: for `1 ≤ n` and all `z : ℝ`,
   - `∏ r : Fin n, (2 * cosh z - 2 * cos ((2 * r.val) * π / n)) = 4 * sinh (n * z / 2) ^ 2`,
   - `∏ r : Fin n, (2 * cosh z - 2 * cos ((2 * r.val + 1) * π / n)) = 4 * cosh (n * z / 2) ^ 2`.

## Main declarations

* `Papers.arxiv_2607_16735.two_mul_cosh_sub_two_mul_cos_pos`: strict positivity of
  `2 * cosh z - 2 * cos τ` for nonzero `z`.
* `Papers.arxiv_2607_16735.intervalIntegrable_log_two_mul_cosh_sub_two_mul_cos`,
  `Papers.arxiv_2607_16735.integral_zero_pi_log_two_mul_cosh_sub_two_mul_cos`,
  `Papers.arxiv_2607_16735.integral_log_two_mul_cosh_sub_two_mul_cos`: integrability and
  evaluation of Onsager's single logarithmic integral for all real arguments.
* `Papers.arxiv_2607_16735.prod_two_mul_cosh_sub_two_mul_cos_even`,
  `Papers.arxiv_2607_16735.prod_two_mul_cosh_sub_two_mul_cos_odd`: finite trigonometric-hyperbolic
  product identities over even and odd multiples of `π / n`.

## Source correspondence

* `manuscript_v6.0.tex` (`arXiv:2607.16735v1`):
  - Section III.B, lines 298–301 (`|z| = (1 / π) ∫₀^π dτ log[2 cosh(z) - 2 cos(τ)]`);
  - Appendix B, lines 493–496.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open Filter MeasureTheory Set Real
open scoped Interval Topology

/-! ### Part 1: Onsager's single logarithmic integral -/

private lemma two_sub_two_mul_cos_eq (τ : ℝ) :
    2 - 2 * cos τ = (2 * sin (τ / 2)) ^ 2 := by
  have h := cos_two_mul (τ / 2)
  rw [show 2 * (τ / 2) = τ by ring] at h
  nlinarith [sin_sq_add_cos_sq (τ / 2)]

private lemma two_sub_two_mul_cos_pos {τ : ℝ} (hτ : τ ∈ Ι (0 : ℝ) π) :
    0 < 2 - 2 * cos τ := by
  rw [uIoc_of_le pi_pos.le] at hτ
  rw [two_sub_two_mul_cos_eq]
  have hsin : 0 < sin (τ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2, pi_pos])
  positivity

private lemma log_two_sub_two_mul_cos_eq {τ : ℝ} (hτ : τ ∈ Ι (0 : ℝ) π) :
    log (2 - 2 * cos τ) = 2 * log 2 + 2 * log (sin (2⁻¹ * τ)) := by
  rw [uIoc_of_le pi_pos.le] at hτ
  have hsin : 0 < sin (τ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2, pi_pos])
  rw [two_sub_two_mul_cos_eq, log_pow, Nat.cast_ofNat, log_mul two_ne_zero hsin.ne',
    show τ / 2 = 2⁻¹ * τ by ring]
  ring

private lemma intervalIntegrable_log_two_sub_two_mul_cos :
    IntervalIntegrable (fun τ : ℝ ↦ log (2 - 2 * cos τ)) volume 0 π := by
  have hsin : IntervalIntegrable (fun τ : ℝ ↦ log (sin (2⁻¹ * τ))) volume 0 π := by
    simpa [div_eq_inv_mul] using
      (intervalIntegrable_log_sin (a := 0) (b := π / 2)).comp_mul_left (c := 2⁻¹)
  have hrhs : IntervalIntegrable (fun τ : ℝ ↦ 2 * log 2 + 2 * log (sin (2⁻¹ * τ))) volume 0 π :=
    intervalIntegrable_const.add (hsin.const_mul 2)
  exact hrhs.congr fun τ hτ ↦ (log_two_sub_two_mul_cos_eq hτ).symm

private lemma integral_zero_pi_log_two_sub_two_mul_cos :
    ∫ τ in (0 : ℝ)..π, log (2 - 2 * cos τ) = 0 := by
  have hsin : IntervalIntegrable (fun τ : ℝ ↦ log (sin (2⁻¹ * τ))) volume 0 π := by
    simpa [div_eq_inv_mul] using
      (intervalIntegrable_log_sin (a := 0) (b := π / 2)).comp_mul_left (c := 2⁻¹)
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦
      log_two_sub_two_mul_cos_eq hτ),
    intervalIntegral.integral_add intervalIntegrable_const (hsin.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun x ↦ log (sin x))
      (by norm_num : (2⁻¹ : ℝ) ≠ 0),
    mul_zero, show (2⁻¹ : ℝ) * π = π / 2 by ring, integral_log_sin_zero_pi_div_two]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Strict positivity of `2 * cosh z - 2 * cos τ` for every nonzero `z : ℝ` and all `τ : ℝ`. -/
theorem two_mul_cosh_sub_two_mul_cos_pos {z : ℝ} (hz : z ≠ 0) (τ : ℝ) :
    0 < 2 * cosh z - 2 * cos τ := by
  have hch : 1 < cosh z := one_lt_cosh.mpr hz
  linarith [cos_le_one τ]

/-- For every `z : ℝ`, `τ ↦ log (2 * cosh z - 2 * cos τ)` is interval integrable on `[0, π]`. -/
theorem intervalIntegrable_log_two_mul_cosh_sub_two_mul_cos (z : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ log (2 * cosh z - 2 * cos τ)) volume 0 π := by
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using intervalIntegrable_log_two_sub_two_mul_cos
  · exact ((continuous_const.sub (continuous_const.mul continuous_cos)).log
      fun τ ↦ (two_mul_cosh_sub_two_mul_cos_pos hz τ).ne').intervalIntegrable 0 π

private lemma hasDerivAt_integral_log_two_mul_cosh_sub_two_mul_cos {z₀ : ℝ} (hz₀ : 0 < z₀) :
    HasDerivAt (fun z : ℝ ↦ ∫ τ in (0 : ℝ)..π, log (2 * cosh z - 2 * cos τ)) π z₀ := by
  let F : ℝ → ℝ → ℝ := fun z τ ↦ log (2 * cosh z - 2 * cos τ)
  let F' : ℝ → ℝ → ℝ := fun z τ ↦ (2 * sinh z) / (2 * cosh z - 2 * cos τ)
  let s : Set ℝ := Icc (z₀ / 2) (z₀ + 1)
  have hs : s ∈ 𝓝 z₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hden_lb : 0 < 2 * cosh (z₀ / 2) - 2 := by
    have hch : 1 < cosh (z₀ / 2) := one_lt_cosh.mpr (by linarith)
    linarith
  let C : ℝ := (2 * sinh (z₀ + 1)) / (2 * cosh (z₀ / 2) - 2)
  have hF_meas : ∀ᶠ x in 𝓝 z₀, AEStronglyMeasurable (F x) (volume.restrict (Ι (0 : ℝ) π)) := by
    filter_upwards [hs] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact (((continuous_const.sub (continuous_const.mul continuous_cos)).log
      fun τ ↦ (two_mul_cosh_sub_two_mul_cos_pos hx0 τ).ne').aestronglyMeasurable)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι (0 : ℝ) π)) :=
    (continuous_const.div (continuous_const.sub (continuous_const.mul continuous_cos))
      fun τ ↦ (two_mul_cosh_sub_two_mul_cos_pos hz₀.ne' τ).ne').aestronglyMeasurable
  have h_bound : ∀ᵐ τ ∂volume, τ ∈ Ι (0 : ℝ) π → ∀ x ∈ s, ‖F' x τ‖ ≤ C := by
    refine Eventually.of_forall fun τ _ x hx ↦ ?_
    have hx_pos : 0 < x := by linarith [hx.1]
    have hnum_nonneg : 0 ≤ 2 * sinh x := by linarith [sinh_pos_iff.mpr hx_pos]
    have hnum_le : 2 * sinh x ≤ 2 * sinh (z₀ + 1) := by
      linarith [sinh_le_sinh.mpr hx.2]
    have hch_mono : cosh (z₀ / 2) ≤ cosh x :=
      cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith), abs_of_pos hx_pos]; exact hx.1)
    have hden_le : 2 * cosh (z₀ / 2) - 2 ≤ 2 * cosh x - 2 * cos τ := by
      linarith [cos_le_one τ]
    have hden_pos : 0 < 2 * cosh x - 2 * cos τ := lt_of_lt_of_le hden_lb hden_le
    rw [Real.norm_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
    exact div_le_div₀ (by linarith) hnum_le hden_lb hden_le
  have h_diff : ∀ᵐ τ ∂volume, τ ∈ Ι (0 : ℝ) π → ∀ x ∈ s,
      HasDerivAt (fun z ↦ F z τ) (F' x τ) x := by
    refine Eventually.of_forall fun τ _ x hx ↦ ?_
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hinner : HasDerivAt (fun z ↦ 2 * cosh z - 2 * cos τ) (2 * sinh x) x := by
      simpa using ((hasDerivAt_cosh x).const_mul 2).sub_const (2 * cos τ)
    exact hinner.log (two_mul_cosh_sub_two_mul_cos_pos hx0 τ).ne'
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas (intervalIntegrable_log_two_mul_cosh_sub_two_mul_cos z₀) hF'_meas
    h_bound intervalIntegrable_const h_diff).2
  refine hderiv.congr_deriv ?_
  have heq : (fun τ : ℝ ↦ F' z₀ τ) =
      fun τ ↦ (2 * sinh z₀) * (2 * cosh z₀ + (-2) * cos τ)⁻¹ := by
    ext τ; simp [F', div_eq_mul_inv, sub_eq_add_neg]
  have ha : 0 < 2 * cosh z₀ := by positivity
  have hab : |(-2 : ℝ)| < 2 * cosh z₀ := by
    rw [abs_neg, abs_of_pos two_pos]
    linarith [one_lt_cosh.mpr hz₀.ne']
  rw [heq, intervalIntegral.integral_const_mul, integral_inv_add_mul_cos_pi ha hab]
  have hsh : 0 < sinh z₀ := sinh_pos_iff.mpr hz₀
  have hsq : sqrt ((2 * cosh z₀) ^ 2 - (-2 : ℝ) ^ 2) = 2 * sinh z₀ := by
    rw [show (2 * cosh z₀) ^ 2 - (-2 : ℝ) ^ 2 = (2 * sinh z₀) ^ 2 by
      nlinarith [cosh_sq_sub_sinh_sq z₀], sqrt_sq (by positivity)]
  rw [hsq]
  field_simp [hsh.ne']

private lemma tendsto_integral_log_two_mul_cosh_nhdsGE_zero :
    Tendsto (fun z : ℝ ↦ ∫ τ in (0 : ℝ)..π, log (2 * cosh z - 2 * cos τ))
      (𝓝[≥] 0) (𝓝 (∫ τ in (0 : ℝ)..π, log (2 * cosh 0 - 2 * cos τ))) := by
  let bound : ℝ → ℝ := fun τ ↦ |log (2 - 2 * cos τ)| + |log (2 * cosh 1 + 2)|
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio 1, Iio_mem_nhds zero_lt_one, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  have hbound_int : IntervalIntegrable bound volume 0 π :=
    intervalIntegrable_log_two_sub_two_mul_cos.abs.add intervalIntegrable_const
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [hmem] with z _
    exact (intervalIntegrable_iff.mp
      (intervalIntegrable_log_two_mul_cosh_sub_two_mul_cos z)).aestronglyMeasurable
  · filter_upwards [hmem] with z hz
    refine Eventually.of_forall fun τ hτ ↦ ?_
    have hlow_pos : 0 < 2 - 2 * cos τ := two_sub_two_mul_cos_pos hτ
    have hch1 : 1 ≤ cosh z := one_le_cosh z
    have hch_le : cosh z ≤ cosh 1 :=
      cosh_le_cosh.mpr (by rw [abs_of_nonneg hz.1, abs_of_pos zero_lt_one]; exact hz.2)
    have hle1 : log (2 - 2 * cos τ) ≤ log (2 * cosh z - 2 * cos τ) :=
      log_le_log hlow_pos (by linarith)
    have hle2 : log (2 * cosh z - 2 * cos τ) ≤ log (2 * cosh 1 + 2) :=
      log_le_log (by linarith) (by linarith [neg_one_le_cos τ])
    dsimp only [bound]
    rw [Real.norm_eq_abs]
    rcases abs_cases (log (2 * cosh z - 2 * cos τ)) with ⟨hab, _⟩ | ⟨hab, _⟩
    · linarith [le_abs_self (log (2 * cosh 1 + 2)), abs_nonneg (log (2 - 2 * cos τ))]
    · linarith [neg_le_abs (log (2 - 2 * cos τ)), abs_nonneg (log (2 * cosh 1 + 2))]
  · refine Eventually.of_forall fun τ hτ ↦ ?_
    have hpos : 0 < 2 * cosh (0 : ℝ) - 2 * cos τ := by
      simpa using two_sub_two_mul_cos_pos hτ
    exact (((continuous_const.mul continuous_cosh).sub continuous_const).continuousAt.log
      hpos.ne').tendsto.mono_left nhdsWithin_le_nhds

/-- Unscaled form of Onsager's integral: for all `z : ℝ`,
`∫ τ in 0..π, log (2 * cosh z - 2 * cos τ) = π * |z|`. -/
theorem integral_zero_pi_log_two_mul_cosh_sub_two_mul_cos (z : ℝ) :
    ∫ τ in (0 : ℝ)..π, log (2 * cosh z - 2 * cos τ) = π * |z| := by
  let F : ℝ → ℝ := fun x ↦ ∫ τ in (0 : ℝ)..π, log (2 * cosh x - 2 * cos τ)
  have hnonneg : ∀ x : ℝ, 0 ≤ x → F x = π * x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simpa [F] using integral_zero_pi_log_two_sub_two_mul_cos
    · have hcont : ContinuousOn F (Icc 0 x) := by
        intro y hy
        rcases eq_or_lt_of_le hy.1 with rfl | hypos
        · exact tendsto_integral_log_two_mul_cosh_nhdsGE_zero.mono_left
            (nhdsWithin_mono 0 Icc_subset_Ici_self)
        · exact (hasDerivAt_integral_log_two_mul_cosh_sub_two_mul_cos
            hypos).continuousAt.continuousWithinAt
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ π) hxpos hcont
        fun y hy ↦ hasDerivAt_integral_log_two_mul_cosh_sub_two_mul_cos hy.1
      have hF0 : F 0 = 0 := by simpa [F] using integral_zero_pi_log_two_sub_two_mul_cos
      rw [hF0, sub_zero, sub_zero, eq_div_iff hxpos.ne'] at hslope
      exact hslope.symm
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact hnonneg z hz
  · have hneg : 0 ≤ -z := by linarith
    have heven : F z = F (-z) := by simp [F, cosh_neg]
    rw [abs_of_neg hz]
    exact heven.trans (hnonneg (-z) hneg)

/-- **Onsager's integral identity**: for all `z : ℝ`,
`(1 / π) * ∫ τ in 0..π, log (2 * cosh z - 2 * cos τ) = |z|`. -/
theorem integral_log_two_mul_cosh_sub_two_mul_cos (z : ℝ) :
    (1 / π) * ∫ τ in (0 : ℝ)..π, log (2 * cosh z - 2 * cos τ) = |z| := by
  rw [integral_zero_pi_log_two_mul_cosh_sub_two_mul_cos]
  field_simp [pi_ne_zero]

/-! ### Part 2: Chebyshev / roots-of-unity finite product identities -/

private lemma prod_fin_sub_pow_mul {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (x y : ℂ) :
    ∏ r : Fin n, (x - ζ ^ (r.val : ℕ) * y) = x ^ n - y ^ n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [hζ.pow_sub_pow_eq_prod_sub_mul x y hn]
  refine Finset.prod_nbij (fun r : Fin n ↦ ζ ^ r.val) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro r _
    rw [Polynomial.mem_nthRootsFinset hn (1 : ℂ), ← pow_mul, mul_comm, pow_mul,
      hζ.pow_eq_one, one_pow]
  · intro a _ b _ hab
    exact Fin.ext (hζ.pow_inj a.isLt b.isLt hab)
  · intro μ hμ
    obtain ⟨i, hi, rfl⟩ :=
      hζ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hn (1 : ℂ)).mp hμ)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

private lemma ofReal_two_mul_cosh_sub_two_mul_cos (z θ : ℝ) :
    ((2 * cosh z - 2 * cos θ : ℝ) : ℂ) =
      Complex.exp (-(z : ℂ)) * (Complex.exp (z : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)) *
        (Complex.exp (z : ℂ) - Complex.exp (-((θ : ℂ) * Complex.I))) := by
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cosh, Complex.ofReal_cos, Complex.cosh, Complex.cos]
  simp only [neg_mul, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  ring

/-- Finite trigonometric-hyperbolic product over even multiples of `π / n`: for `1 ≤ n` and
all `z : ℝ`,
`∏ r : Fin n, (2 * cosh z - 2 * cos ((2 * r.val) * π / n)) = 4 * sinh (n * z / 2) ^ 2`. -/
theorem prod_two_mul_cosh_sub_two_mul_cos_even {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    ∏ r : Fin n, (2 * cosh z - 2 * cos ((2 * (r.val : ℝ)) * π / (n : ℝ))) =
      4 * sinh ((n : ℝ) * z / 2) ^ 2 := by
  have hn0 : 0 < n := hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  let ζ : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hterm (r : Fin n) :
      ((2 * cosh z - 2 * cos ((2 * (r.val : ℝ)) * π / (n : ℝ)) : ℝ) : ℂ) =
        Complex.exp (-(z : ℂ)) * (Complex.exp (z : ℂ) - ζ ^ r.val * 1) *
          (Complex.exp (z : ℂ) - (ζ⁻¹) ^ r.val * 1) := by
    rw [ofReal_two_mul_cosh_sub_two_mul_cos]
    have hp : Complex.exp ((((2 * (r.val : ℝ)) * π / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        ζ ^ r.val := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hm : Complex.exp (-((((2 * (r.val : ℝ)) * π / (n : ℝ) : ℝ) : ℂ) * Complex.I)) =
        (ζ⁻¹) ^ r.val := by
      rw [Complex.exp_neg, hp, inv_pow]
    rw [hp, hm, mul_one, mul_one]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [prod_fin_sub_pow_mul hn0 hζ, prod_fin_sub_pow_mul hn0 hζ.inv, one_pow,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_sinh,
    Complex.sinh]
  push_cast
  have h1 : Complex.exp ((n : ℂ) * -(z : ℂ)) =
      Complex.exp (-((n : ℂ) * (z : ℂ) / 2)) * Complex.exp (-((n : ℂ) * (z : ℂ) / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-((n : ℂ) * (z : ℂ) / 2)) * Complex.exp ((n : ℂ) * (z : ℂ)) =
      Complex.exp ((n : ℂ) * (z : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc
    Complex.exp ((n : ℂ) * -(z : ℂ)) * (Complex.exp ((n : ℂ) * (z : ℂ)) - 1) *
        (Complex.exp ((n : ℂ) * (z : ℂ)) - 1)
      = (Complex.exp (-((n : ℂ) * (z : ℂ) / 2)) * Complex.exp ((n : ℂ) * (z : ℂ)) -
          Complex.exp (-((n : ℂ) * (z : ℂ) / 2))) ^ 2 := by
        rw [h1]; ring
    _ = 4 * ((Complex.exp ((n : ℂ) * (z : ℂ) / 2) -
          Complex.exp (-((n : ℂ) * (z : ℂ) / 2))) / 2) ^ 2 := by
        rw [h2]; ring

/-- Finite trigonometric-hyperbolic product over odd multiples of `π / n`: for `1 ≤ n` and
all `z : ℝ`,
`∏ r : Fin n, (2 * cosh z - 2 * cos ((2 * r.val + 1) * π / n)) = 4 * cosh (n * z / 2) ^ 2`. -/
theorem prod_two_mul_cosh_sub_two_mul_cos_odd {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    ∏ r : Fin n, (2 * cosh z - 2 * cos ((2 * (r.val : ℝ) + 1) * π / (n : ℝ))) =
      4 * cosh ((n : ℝ) * z / 2) ^ 2 := by
  have hn0 : 0 < n := hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  let ζ : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I / (n : ℂ))
  let ω : ℂ := Complex.exp ((π : ℂ) * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hωn : ω ^ n = -1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul, show (n : ℂ) * ((π : ℂ) * Complex.I / (n : ℂ)) =
        (π : ℂ) * Complex.I by field_simp [hne], Complex.exp_pi_mul_I]
  have hωinv_n : (ω⁻¹) ^ n = -1 := by rw [inv_pow, hωn, inv_neg, inv_one]
  have hterm (r : Fin n) :
      ((2 * cosh z - 2 * cos ((2 * (r.val : ℝ) + 1) * π / (n : ℝ)) : ℝ) : ℂ) =
        Complex.exp (-(z : ℂ)) * (Complex.exp (z : ℂ) - ζ ^ r.val * ω) *
          (Complex.exp (z : ℂ) - (ζ⁻¹) ^ r.val * ω⁻¹) := by
    rw [ofReal_two_mul_cosh_sub_two_mul_cos]
    have hp : Complex.exp ((((2 * (r.val : ℝ) + 1) * π / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        ζ ^ r.val * ω := by
      dsimp [ζ, ω]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hm : Complex.exp (-((((2 * (r.val : ℝ) + 1) * π / (n : ℝ) : ℝ) : ℂ) * Complex.I)) =
        (ζ⁻¹) ^ r.val * ω⁻¹ := by
      rw [Complex.exp_neg, hp, mul_inv_rev, mul_comm, inv_pow]
    rw [hp, hm]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [prod_fin_sub_pow_mul hn0 hζ, prod_fin_sub_pow_mul hn0 hζ.inv, hωn, hωinv_n,
    sub_neg_eq_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_cosh,
    Complex.cosh]
  push_cast
  have h1 : Complex.exp ((n : ℂ) * -(z : ℂ)) =
      Complex.exp (-((n : ℂ) * (z : ℂ) / 2)) * Complex.exp (-((n : ℂ) * (z : ℂ) / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-((n : ℂ) * (z : ℂ) / 2)) * Complex.exp ((n : ℂ) * (z : ℂ)) =
      Complex.exp ((n : ℂ) * (z : ℂ) / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc
    Complex.exp ((n : ℂ) * -(z : ℂ)) * (Complex.exp ((n : ℂ) * (z : ℂ)) + 1) *
        (Complex.exp ((n : ℂ) * (z : ℂ)) + 1)
      = (Complex.exp (-((n : ℂ) * (z : ℂ) / 2)) * Complex.exp ((n : ℂ) * (z : ℂ)) +
          Complex.exp (-((n : ℂ) * (z : ℂ) / 2))) ^ 2 := by
        rw [h1]; ring
    _ = 4 * ((Complex.exp ((n : ℂ) * (z : ℂ) / 2) +
          Complex.exp (-((n : ℂ) * (z : ℂ) / 2))) / 2) ^ 2 := by
        rw [h2]; ring

end Papers.arxiv_2607_16735
