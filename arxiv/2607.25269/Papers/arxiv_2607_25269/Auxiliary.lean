module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nabadwip Sarkar and Pradip Das, "Improved Bohr inequalities involving Fréchet derivatives
associated with Holomorphic mappings in Banach spaces", arXiv:2607.25269,
https://arxiv.org/abs/2607.25269. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2607_25269.Defs

import PaperLib.Analysis.BanachHolomorphic.CoefficientBounds

/-!
# Auxiliary Estimates for Banach-Space Bohr Inequalities

Establishes the slice-based homogeneous polynomial coefficient bound, tail summability, the
refined Banach-space Bohr tail inequality (`Lemma 2.4` in Sarkar--Das, `arXiv:2607.25269`) with
its Möbius equality witness, and the combined first- and second-order Fréchet derivative and
modulus upper bounds used in the main Bohr theorems.

## Main declarations

* `Papers.arxiv_2607_25269.norm_taylorHomogPoly_le_one_sub_sq`: sharp Wiener-type estimate
  `‖taylorHomogPoly F s z‖ ≤ (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ s` (`1 ≤ s`).
* `Papers.arxiv_2607_25269.summable_norm_taylorHomogPoly_add`,
  `Papers.arxiv_2607_25269.summable_norm_taylorHomogPoly_sq_add`: summability of the linear and
  quadratic Taylor homogeneous polynomial tails on `Metric.ball 0 1`.
* `Papers.arxiv_2607_25269.refinedBohrTail_le`,
  `Papers.arxiv_2607_25269.refinedBohrTail_extremalMapOne_eq`: the refined Banach-space Bohr
  tail inequality for a Banach Schwarz mapping `μ_k` of zero order `k ≥ 1`, and exact equality on
  `Papers.arxiv_2607_25269.extremalMapOne` with `Papers.arxiv_2607_25269.extremalSchwarzMap`.
* `Papers.arxiv_2607_25269.norm_apply_schwarz_le`,
  `Papers.arxiv_2607_25269.deriv_one_two_diag_le_of_mapsTo_ball`: combined Schwarz--Pick modulus
  and first- plus second-order Fréchet derivative upper bounds along a Banach Schwarz mapping `μ_m`
  of zero order `m ≥ 1`.

## Source correspondence

* `Banach_4_S_file_.tex` (v2):
  - §2 ($|P_s(z_0)| \le 1 - |a|^2$): `norm_taylorHomogPoly_le_one_sub_sq`.
  - Lemma 2.4: `refinedBohrTail_le`, `summable_norm_taylorHomogPoly_add`,
    `summable_norm_taylorHomogPoly_sq_add`, `refinedBohrTail_extremalMapOne_eq`.
  - §3 (Schwarz--Pick modulus and first/second Fréchet derivative estimates):
    `norm_apply_schwarz_le`, `deriv_one_two_diag_le_of_mapsTo_ball`.
-/

@[expose] public section

namespace Papers.arxiv_2607_25269

open Complex Filter Metric Set
open scoped BigOperators Topology

/-! ### 1. Homogeneous polynomial bounds and tail summability -/

section TaylorPolyBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma norm_inv_smul_eq_one {z : E} (hz0 : z ≠ 0) :
    ‖(‖z‖ : ℂ)⁻¹ • z‖ = 1 := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz_pos.le,
    inv_mul_cancel₀ hz_pos.ne']

private lemma norm_smul_inv_smul {z : E} (hz0 : z ≠ 0) :
    (‖z‖ : ℂ) • ((‖z‖ : ℂ)⁻¹ • z) = z := by
  have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

private lemma mapsTo_smul_ball_of_norm_eq_one {z₀ : E} (hz₀ : ‖z₀‖ = 1) :
    Set.MapsTo (fun ζ : ℂ ↦ ζ • z₀) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : E) 1) :=
  fun ζ hζ ↦ by
    rw [mem_ball_zero_iff, norm_smul, hz₀, mul_one]
    exact mem_ball_zero_iff.mp hζ

private lemma slice_differentiableOn {F : E → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1)) {z₀ : E} (hz₀ : ‖z₀‖ = 1) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦ F (ζ • z₀)) (Metric.ball (0 : ℂ) 1) :=
  hF_diff.comp (differentiable_id.smul_const z₀).differentiableOn
    (mapsTo_smul_ball_of_norm_eq_one hz₀)

private lemma slice_mapsTo {F : E → ℂ}
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {z₀ : E} (hz₀ : ‖z₀‖ = 1) :
    Set.MapsTo (fun ζ : ℂ ↦ F (ζ • z₀)) (Metric.ball (0 : ℂ) 1)
      (Metric.closedBall (0 : ℂ) 1) :=
  hF_maps.comp (mapsTo_smul_ball_of_norm_eq_one hz₀)

private lemma taylorHomogPoly_unit_eq_taylorCoeff {F : E → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1)) (z₀ : E) (s : ℕ) :
    taylorHomogPoly F s z₀ =
      iteratedDeriv s (fun ζ : ℂ ↦ F (ζ • z₀)) 0 / (s.factorial : ℂ) := by
  have hiter := hF_diff.iteratedDeriv_smul_eq_iteratedFDeriv z₀ (ζ := 0) (by simp) s
  rw [zero_smul] at hiter
  rw [taylorHomogPoly_apply, ← hiter, smul_eq_mul, div_eq_inv_mul]

private lemma norm_taylorHomogPoly_eq_slice {F : E → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1)) {w : E} (hw0 : w ≠ 0) (s : ℕ) :
    ‖taylorHomogPoly F s w‖ =
      ‖iteratedDeriv s (fun ζ : ℂ ↦ F (ζ • ((‖w‖ : ℂ)⁻¹ • w))) 0 / (s.factorial : ℂ)‖ *
        ‖w‖ ^ s := by
  let w₀ : E := (‖w‖ : ℂ)⁻¹ • w
  have hww₀ : (‖w‖ : ℂ) • w₀ = w := norm_smul_inv_smul hw0
  calc ‖taylorHomogPoly F s w‖
      = ‖taylorHomogPoly F s ((‖w‖ : ℂ) • w₀)‖ := by rw [hww₀]
    _ = ‖(‖w‖ : ℂ) ^ s • taylorHomogPoly F s w₀‖ := by rw [taylorHomogPoly_smul]
    _ = ‖w‖ ^ s * ‖taylorHomogPoly F s w₀‖ := by
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
    _ = ‖iteratedDeriv s (fun ζ : ℂ ↦ F (ζ • w₀)) 0 / (s.factorial : ℂ)‖ * ‖w‖ ^ s := by
        rw [taylorHomogPoly_unit_eq_taylorCoeff hF_diff w₀ s, mul_comm]

private lemma taylorHomogPoly_zero_of_pos {F : E → ℂ} {s : ℕ} (hs : 1 ≤ s) :
    taylorHomogPoly F s 0 = 0 := by
  have h0 := taylorHomogPoly_smul F s (0 : ℂ) (0 : E)
  rw [zero_smul, zero_pow (by omega : s ≠ 0), zero_smul] at h0
  exact h0

/-- **Wiener coefficient inequality for homogeneous Taylor polynomials**: for `F : E → ℂ`
holomorphic on `Metric.ball (0 : E) 1` with values in `Metric.closedBall (0 : ℂ) 1` and `1 ≤ s`,
`‖taylorHomogPoly F s z‖ ≤ (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ s`. -/
theorem norm_taylorHomogPoly_le_one_sub_sq
    {F : E → ℂ} (hf : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {s : ℕ} (hs : 1 ≤ s) (z : E) :
    ‖taylorHomogPoly F s z‖ ≤ (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ s := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [taylorHomogPoly_zero_of_pos hs, norm_zero, norm_zero, zero_pow (by omega : s ≠ 0),
      mul_zero]
  · let z₀ : E := (‖z‖ : ℂ)⁻¹ • z
    have hz₀ : ‖z₀‖ = 1 := norm_inv_smul_eq_one hz0
    have hf0 : F ((0 : ℂ) • z₀) = F 0 := by simp
    have h1d := norm_taylorCoeff_le_one_sub_sq (slice_differentiableOn hf hz₀)
      (slice_mapsTo hmaps hz₀) hs
    rw [hf0] at h1d
    rw [norm_taylorHomogPoly_eq_slice hf hz0 s]
    exact mul_le_mul_of_nonneg_right h1d (pow_nonneg (norm_nonneg z) s)

private lemma norm_taylorHomogPoly_le_pow {F : E → ℂ}
    (hf : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (n : ℕ) (z : E) :
    ‖taylorHomogPoly F n z‖ ≤ ‖z‖ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hF0 : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (Metric.mem_ball_self zero_lt_one))
    simpa [taylorHomogPoly_apply] using hF0
  · exact (norm_taylorHomogPoly_le_one_sub_sq hf hmaps hn z).trans
      (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (by nlinarith [sq_nonneg ‖F 0‖]))

/-- For `F : E → ℂ` holomorphic on `Metric.ball (0 : E) 1` with values in
`Metric.closedBall (0 : ℂ) 1` and `w ∈ Metric.ball (0 : E) 1`, the shifted Taylor polynomial
series `∑' j, ‖taylorHomogPoly F (j + N) w‖` is summable. -/
theorem summable_norm_taylorHomogPoly_add {F : E → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (N : ℕ) {w : E} (hw : w ∈ Metric.ball (0 : E) 1) :
    Summable fun j : ℕ ↦ ‖taylorHomogPoly F (j + N) w‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ norm_taylorHomogPoly_le_pow
    hF_diff hF_maps (j + N) w)
    ((summable_geometric_of_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)).comp_injective
      (add_left_injective N))

/-- For `F : E → ℂ` holomorphic on `Metric.ball (0 : E) 1` with values in
`Metric.closedBall (0 : ℂ) 1` and `w ∈ Metric.ball (0 : E) 1`, the shifted squared Taylor
polynomial series `∑' j, ‖taylorHomogPoly F (j + N) w‖ ^ 2` is summable. -/
theorem summable_norm_taylorHomogPoly_sq_add {F : E → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    (N : ℕ) {w : E} (hw : w ∈ Metric.ball (0 : E) 1) :
    Summable fun j : ℕ ↦ ‖taylorHomogPoly F (j + N) w‖ ^ 2 := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw2_lt : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (sq_nonneg ‖w‖) hw2_lt).comp_injective (add_left_injective N))
  calc ‖taylorHomogPoly F (j + N) w‖ ^ 2
      ≤ (‖w‖ ^ (j + N)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_taylorHomogPoly_le_pow hF_diff hF_maps (j + N) w) 2
    _ = (‖w‖ ^ 2) ^ (j + N) := by rw [← pow_mul, mul_comm, pow_mul]

end TaylorPolyBounds

/-! ### 2. Refined Banach-space Bohr tail inequality and Möbius equality witness -/

section RefinedBohrTail

/-- **Refined Banach-space Bohr tail inequality**: for a holomorphic map `F : E → ℂ` into
`Metric.closedBall (0 : ℂ) 1` on a complex Banach space `E` and a Banach Schwarz mapping
`μ_k : E → E` with a zero of order `k ≥ 1` at `0`, the degree-3 tail plus quadratic correction
terms at `μ_k z` is bounded by `(1 - ‖F 0‖ ^ 2) * ‖z‖ ^ (3 * k) / (1 - ‖z‖ ^ k)` for all
`z ∈ Metric.ball (0 : E) 1`. -/
theorem refinedBohrTail_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {μ_k : E → E} (hμ_k : IsBanachSchwarzMap μ_k) {k : ℕ} (hk : 1 ≤ k)
    (hord : HasZeroOrderAt μ_k k) {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) (μ_k z)‖) +
        ‖taylorHomogPoly F 1 (μ_k z)‖ ^ 2 * ‖z‖ ^ k / (1 - ‖z‖ ^ k) +
        (1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k)) *
          (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) (μ_k z)‖ ^ 2) ≤
      (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ (3 * k) / (1 - ‖z‖ ^ k) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr0 : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
  have hr1 : ‖z‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg z) hz_lt (by omega)
  have h1r_pos : 0 < 1 - ‖z‖ ^ k := sub_pos.mpr hr1
  have hF0_le : ‖F 0‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (hF_maps (Metric.mem_ball_self zero_lt_one))
  have hF0_sq : 0 ≤ 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0)]
  by_cases hw0 : μ_k z = 0
  · have hp3 : ∀ j : ℕ, taylorHomogPoly F (j + 3) 0 = 0 := fun j ↦
      taylorHomogPoly_zero_of_pos (by omega)
    have hp2 : ∀ j : ℕ, taylorHomogPoly F (j + 2) 0 = 0 := fun j ↦
      taylorHomogPoly_zero_of_pos (by omega)
    rw [hw0]
    simp only [hp3, hp2, taylorHomogPoly_zero_of_pos le_rfl, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, tsum_zero,
      mul_zero, add_zero]
    exact div_nonneg (mul_nonneg hF0_sq (pow_nonneg (norm_nonneg z) (3 * k))) h1r_pos.le
  · let w : E := μ_k z
    let w₀ : E := (‖w‖ : ℂ)⁻¹ • w
    have hw₀ : ‖w₀‖ = 1 := norm_inv_smul_eq_one hw0
    have hw_le : ‖w‖ ≤ ‖z‖ ^ k := hμ_k.norm_le_pow_of_hasZeroOrderAt hord hz
    let f : ℂ → ℂ := fun ζ ↦ F (ζ • w₀)
    have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
      slice_differentiableOn hF_diff hw₀
    have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
      slice_mapsTo hF_maps hw₀
    have hf0 : f 0 = F 0 := by simp [f]
    have htsum1 : (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) w‖) ≤
        ∑' j : ℕ, ‖iteratedDeriv (j + 3) f 0 / ((j + 3).factorial : ℂ)‖ *
          (‖z‖ ^ k) ^ (j + 3) := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_)
        (summable_norm_taylorHomogPoly_add hF_diff hF_maps 3 (hμ_k.mapsTo hz))
        ((summable_norm_taylorCoeff_mul_pow hf_diff hf_maps hr0 hr1).comp_injective
          (add_left_injective 3))
      rw [norm_taylorHomogPoly_eq_slice hF_diff hw0 (j + 3)]
      change ‖iteratedDeriv (j + 3) f 0 / ((j + 3).factorial : ℂ)‖ * ‖w‖ ^ (j + 3) ≤ _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le (j + 3))
        (norm_nonneg _)
    have hmid : ‖taylorHomogPoly F 1 w‖ ^ 2 * ‖z‖ ^ k / (1 - ‖z‖ ^ k) ≤
        ‖iteratedDeriv 1 f 0 / ((1 : ℕ).factorial : ℂ)‖ ^ 2 * ((‖z‖ ^ k) ^ 3 / (1 - ‖z‖ ^ k)) := by
      rw [norm_taylorHomogPoly_eq_slice hF_diff hw0 1, pow_one, mul_pow]
      change ‖iteratedDeriv 1 f 0 / ((1 : ℕ).factorial : ℂ)‖ ^ 2 * ‖w‖ ^ 2 *
          ‖z‖ ^ k / (1 - ‖z‖ ^ k) ≤ _
      have hw_sq : ‖w‖ ^ 2 ≤ (‖z‖ ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      have hmul : ‖iteratedDeriv 1 f 0 / ((1 : ℕ).factorial : ℂ)‖ ^ 2 * ‖w‖ ^ 2 * ‖z‖ ^ k ≤
          ‖iteratedDeriv 1 f 0 / ((1 : ℕ).factorial : ℂ)‖ ^ 2 * (‖z‖ ^ k) ^ 2 * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_sq (sq_nonneg _)) hr0
      refine (div_le_div_of_nonneg_right hmul h1r_pos.le).trans_eq ?_
      ring
    have htsum2 : (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) w‖ ^ 2) ≤
        ∑' j : ℕ, ‖iteratedDeriv (j + 2) f 0 / ((j + 2).factorial : ℂ)‖ ^ 2 *
          (‖z‖ ^ k) ^ (2 * (j + 2)) := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_)
        (summable_norm_taylorHomogPoly_sq_add hF_diff hF_maps 2 (hμ_k.mapsTo hz))
        ((summable_norm_taylorCoeff_sq_mul_pow hf_diff hf_maps hr0 hr1).comp_injective
          (add_left_injective 2))
      rw [norm_taylorHomogPoly_eq_slice hF_diff hw0 (j + 2), mul_pow, ← pow_mul, mul_comm (j + 2) 2]
      change ‖iteratedDeriv (j + 2) f 0 / ((j + 2).factorial : ℂ)‖ ^ 2 * ‖w‖ ^ (2 * (j + 2)) ≤ _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le _) (sq_nonneg _)
    have hcoeff_nn : 0 ≤ 1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k) := by positivity
    have hterm2 := mul_le_mul_of_nonneg_left htsum2 hcoeff_nn
    have hllp := tsum_norm_taylorCoeff_mul_pow_add_le hf_diff hf_maps (N := 3) (by decide) hr0 hr1
    rw [hf0] at hllp
    have hsimp : (3 - 1) / 2 = 1 := by decide
    have hpow3 : (‖z‖ ^ k) ^ 3 = ‖z‖ ^ (3 * k) := by rw [← pow_mul, mul_comm k 3]
    rw [hsimp, ite_eq_right one_ne_zero, one_mul, Finset.Icc_self, Finset.sum_singleton,
      ← mul_div_assoc (1 - ‖F 0‖ ^ 2)] at hllp
    have hllp' : (∑' n : ℕ, ‖iteratedDeriv (n + 3) f 0 / ((n + 3).factorial : ℂ)‖ *
          (‖z‖ ^ k) ^ (n + 3)) +
        ‖iteratedDeriv 1 f 0 / ((1 : ℕ).factorial : ℂ)‖ ^ 2 * ((‖z‖ ^ k) ^ 3 / (1 - ‖z‖ ^ k)) +
        (1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k)) *
          (∑' n : ℕ, ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ ^ 2 *
            (‖z‖ ^ k) ^ (2 * (n + 2))) ≤
        (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ (3 * k) / (1 - ‖z‖ ^ k) := by
      rw [← hpow3]
      exact hllp
    change (∑' j : ℕ, ‖taylorHomogPoly F (j + 3) w‖) +
        ‖taylorHomogPoly F 1 w‖ ^ 2 * ‖z‖ ^ k / (1 - ‖z‖ ^ k) +
        (1 / (1 + ‖F 0‖) + ‖z‖ ^ k / (1 - ‖z‖ ^ k)) *
          (∑' j : ℕ, ‖taylorHomogPoly F (j + 2) w‖ ^ 2) ≤
      (1 - ‖F 0‖ ^ 2) * ‖z‖ ^ (3 * k) / (1 - ‖z‖ ^ k)
    linarith

/-- **Sharpness witness for `Papers.arxiv_2607_25269.refinedBohrTail_le`**: for `0 ≤ b < 1`,
`0 ≤ r < 1`, `1 ≤ k`, `‖z₀‖ = 1`, and `ℓ z₀ = 1`, the pair
`Papers.arxiv_2607_25269.extremalMapOne b ℓ` and `Papers.arxiv_2607_25269.extremalSchwarzMap ℓ k`
attains equality in `Papers.arxiv_2607_25269.refinedBohrTail_le` at `z = (r : ℂ) • z₀`. -/
theorem refinedBohrTail_extremalMapOne_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b r : ℝ} {ℓ : E →L[ℂ] ℂ} {z₀ : E} {k : ℕ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hk : 1 ≤ k) (hz₀ : ‖z₀‖ = 1) (hℓz : ℓ z₀ = 1) :
    (∑' j : ℕ, ‖taylorHomogPoly (extremalMapOne b ℓ) (j + 3)
          (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖) +
        ‖taylorHomogPoly (extremalMapOne b ℓ) 1
            (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2 *
          ‖(r : ℂ) • z₀‖ ^ k / (1 - ‖(r : ℂ) • z₀‖ ^ k) +
        (1 / (1 + ‖extremalMapOne b ℓ 0‖) + ‖(r : ℂ) • z₀‖ ^ k / (1 - ‖(r : ℂ) • z₀‖ ^ k)) *
          (∑' j : ℕ, ‖taylorHomogPoly (extremalMapOne b ℓ) (j + 2)
            (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2) =
      (1 - ‖extremalMapOne b ℓ 0‖ ^ 2) * ‖(r : ℂ) • z₀‖ ^ (3 * k) /
        (1 - ‖(r : ℂ) • z₀‖ ^ k) := by
  have hrk0 : 0 ≤ r ^ k := pow_nonneg hr0 k
  have hrk1 : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega : k ≠ 0)
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hnorm_z : ‖(r : ℂ) • z₀‖ = r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0, hz₀, mul_one]
  have hF0 : ‖extremalMapOne b ℓ 0‖ = b := by
    rw [extremalMapOne_zero, Complex.norm_real, Real.norm_of_nonneg hb0]
  have hP_norm : ∀ s : ℕ, 1 ≤ s →
      ‖taylorHomogPoly (extremalMapOne b ℓ) s (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ =
        (1 - b ^ 2) * b ^ (s - 1) * r ^ (k * s) := fun s hs ↦ by
    rw [extremalSchwarzMap_smul hk hℓz r, taylorHomogPoly_extremalMapOne hs, map_smul, hℓz,
      smul_eq_mul, mul_one, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hb0, Complex.norm_real, Real.norm_of_nonneg hrk0,
      show 1 - (b : ℂ) ^ 2 = ((1 - b ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hb2, ← pow_mul]
  have htsum1 : (∑' j : ℕ, ‖taylorHomogPoly (extremalMapOne b ℓ) (j + 3)
        (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖) =
      (1 - b ^ 2) * b ^ 2 * r ^ (3 * k) / (1 - b * r ^ k) := by
    have hfun : (fun j : ℕ ↦ ‖taylorHomogPoly (extremalMapOne b ℓ) (j + 3)
          (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖) =
        fun j : ℕ ↦ ((1 - b ^ 2) * b ^ 2 * r ^ (3 * k)) * (b * r ^ k) ^ j := funext fun j ↦ by
      rw [hP_norm (j + 3) (by omega), show j + 3 - 1 = j + 2 by omega,
        show k * (j + 3) = 3 * k + k * j by ring, pow_add, pow_add, pow_mul, mul_pow]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hb0 hrk0) (by nlinarith),
      div_eq_mul_inv]
  have hP1 : ‖taylorHomogPoly (extremalMapOne b ℓ) 1
        (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2 * ‖(r : ℂ) • z₀‖ ^ k /
        (1 - ‖(r : ℂ) • z₀‖ ^ k) =
      (1 - b ^ 2) ^ 2 * r ^ (3 * k) / (1 - r ^ k) := by
    rw [hP_norm 1 le_rfl, hnorm_z]
    simp only [Nat.sub_self, pow_zero, mul_one]
    rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, show k * 2 + k = 3 * k by omega]
  have htsum2 : (∑' j : ℕ, ‖taylorHomogPoly (extremalMapOne b ℓ) (j + 2)
        (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2) =
      (1 - b ^ 2) ^ 2 * b ^ 2 * r ^ (4 * k) / (1 - b ^ 2 * r ^ (2 * k)) := by
    have hfun : (fun j : ℕ ↦ ‖taylorHomogPoly (extremalMapOne b ℓ) (j + 2)
          (extremalSchwarzMap ℓ k ((r : ℂ) • z₀))‖ ^ 2) =
        fun j : ℕ ↦ ((1 - b ^ 2) ^ 2 * b ^ 2 * r ^ (4 * k)) * (b ^ 2 * r ^ (2 * k)) ^ j :=
      funext fun j ↦ by
        rw [hP_norm (j + 2) (by omega), show j + 2 - 1 = j + 1 by omega, mul_pow, mul_pow,
          ← pow_mul b (j + 1) 2, ← pow_mul r (k * (j + 2)) 2,
          show (j + 1) * 2 = 2 * j + 2 by omega,
          show k * (j + 2) * 2 = 4 * k + 2 * k * j by ring, pow_add, pow_add,
          pow_mul b 2 j, pow_mul r (2 * k) j, ← mul_pow]
        ring
    have hr2k : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
    have hratio_lt : b ^ 2 * r ^ (2 * k) < 1 := by
      rw [hr2k]
      nlinarith [sq_nonneg b, sq_nonneg (r ^ k)]
    rw [hfun, tsum_mul_left,
      tsum_geometric_of_lt_one (mul_nonneg (sq_nonneg b) (pow_nonneg hr0 _)) hratio_lt,
      div_eq_mul_inv]
  rw [htsum1, hP1, htsum2, hF0, hnorm_z]
  have h1rk : 1 - r ^ k ≠ 0 := (sub_pos.mpr hrk1).ne'
  have h1b : 1 + b ≠ 0 := by linarith
  have h1brk : 1 - b * r ^ k ≠ 0 := by nlinarith
  have hr2k : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k]
  have h1b2r2k : 1 - b ^ 2 * r ^ (2 * k) ≠ 0 := by
    rw [hr2k]
    nlinarith [sq_nonneg b, sq_nonneg (r ^ k)]
  have hr4k : r ^ (4 * k) = r ^ (3 * k) * r ^ k := by
    rw [← pow_add, show 3 * k + k = 4 * k by omega]
  field_simp [h1rk, h1b, h1brk, h1b2r2k]
  rw [hr4k, hr2k]
  ring

end RefinedBohrTail

/-! ### 3. Combined Schwarz modulus and first/second Fréchet derivative bounds -/

section SharedDerivativeBounds

/-- **Combined Schwarz--Pick modulus bound along a Banach Schwarz mapping**: for `F : E → ℂ`
holomorphic on `Metric.ball (0 : E) 1` into `Metric.closedBall (0 : ℂ) 1` on a complex Banach
space `E` and `μ_m : E → E` a Banach Schwarz mapping with a zero of order `m` at `0`,
`‖F (μ_m z)‖ ≤ (‖F 0‖ + ‖z‖ ^ m) / (1 + ‖F 0‖ * ‖z‖ ^ m)` for `z ∈ Metric.ball (0 : E) 1`. -/
theorem norm_apply_schwarz_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {μ_m : E → E} (hμ_m : IsBanachSchwarzMap μ_m) {m : ℕ} (hord_m : HasZeroOrderAt μ_m m)
    {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖F (μ_m z)‖ ≤ (‖F 0‖ + ‖z‖ ^ m) / (1 + ‖F 0‖ * ‖z‖ ^ m) := by
  have hF0_le : ‖F 0‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (hF_maps (Metric.mem_ball_self zero_lt_one))
  exact (norm_le_add_norm_zero_div_one_add_mul hF_diff hF_maps (hμ_m.mapsTo hz)).trans
    (add_div_one_add_mul_le_of_le_right (norm_nonneg _) hF0_le (norm_nonneg _)
      (hμ_m.norm_le_pow_of_hasZeroOrderAt hord_m hz))

/-- **Combined first- and second-order Fréchet derivative upper bound along a Banach Schwarz
mapping**: for `F : E → ℂ` holomorphic on `Metric.ball (0 : E) 1` into
`Metric.closedBall (0 : ℂ) 1` on a complex Banach space `E` and `μ_m : E → E` a Banach Schwarz
mapping with a zero of order `m ≥ 1` at `0`,
`‖DF(μ_m z)(μ_m z)‖ + 2⁻¹ * ‖D^2 F(μ_m z)(μ_m z, μ_m z)‖` is bounded by
`(1 - ‖F (μ_m z)‖ ^ 2) * (‖z‖ ^ m / ((1 - ‖z‖ ^ m) ^ 2 * (1 + ‖z‖ ^ m)))`. -/
theorem deriv_one_two_diag_le_of_mapsTo_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : E → ℂ} (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : Set.MapsTo F (Metric.ball (0 : E) 1) (Metric.closedBall (0 : ℂ) 1))
    {μ_m : E → E} (hμ_m : IsBanachSchwarzMap μ_m) {m : ℕ} (hm : 1 ≤ m)
    (hord_m : HasZeroOrderAt μ_m m) {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    ‖fderiv ℂ F (μ_m z) (μ_m z)‖ +
        (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F (μ_m z) (fun _ ↦ μ_m z)‖ ≤
      (1 - ‖F (μ_m z)‖ ^ 2) *
        (‖z‖ ^ m / ((1 - ‖z‖ ^ m) ^ 2 * (1 + ‖z‖ ^ m))) := by
  let w : E := μ_m z
  let x : ℝ := ‖w‖
  let r : ℝ := ‖z‖ ^ m
  have hw_mem : w ∈ Metric.ball (0 : E) 1 := hμ_m.mapsTo hz
  have hx0 : 0 ≤ x := norm_nonneg w
  have hx1 : x < 1 := mem_ball_zero_iff.mp hw_mem
  have hr0 : 0 ≤ r := pow_nonneg (norm_nonneg z) m
  have hr1 : r < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  have hxr : x ≤ r := hμ_m.norm_le_pow_of_hasZeroOrderAt hord_m hz
  have hFw_le : ‖F w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hF_maps hw_mem)
  have hFw_sq : 0 ≤ 1 - ‖F w‖ ^ 2 := by nlinarith [norm_nonneg (F w)]
  have hd1 := norm_fderiv_diag_le_of_mapsTo_ball hF_diff hF_maps hw_mem
  have hd2 := norm_iteratedFDeriv_two_diag_le_of_mapsTo_ball hF_diff hF_maps hw_mem
  have hx_den1 : 0 < 1 - x ^ 2 := by nlinarith
  have hr_den1 : 0 < 1 - r ^ 2 := by nlinarith
  have ht2 : x / (1 - x ^ 2) ≤ r / (1 - r ^ 2) := by
    rw [div_le_div_iff₀ hx_den1 hr_den1]
    have hdiff : r * (1 - x ^ 2) - x * (1 - r ^ 2) = (r - x) * (1 + x * r) := by ring
    have hnn : 0 ≤ (r - x) * (1 + x * r) := mul_nonneg (sub_nonneg.mpr hxr) (by positivity)
    linarith
  have hr_den2 : 0 < (1 - r) ^ 2 * (1 + r) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have ht3_x : x ^ 2 * (1 + x) / (1 - x ^ 2) ^ 2 = x ^ 2 / ((1 - x) ^ 2 * (1 + x)) := by
    have h1x : 1 + x ≠ 0 := by linarith
    have h1x' : 1 - x ≠ 0 := by linarith
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, mul_pow]
    field_simp [h1x, h1x']
  have ht3 : x ^ 2 * (1 + x) / (1 - x ^ 2) ^ 2 ≤ r ^ 2 / ((1 - r) ^ 2 * (1 + r)) := by
    rw [ht3_x]
    have hnum : x ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hx0 hxr 2
    have hden : (1 - r) ^ 2 * (1 + r) ≤ (1 - x) ^ 2 * (1 + x) := by
      have h1 : (1 - r) * (1 - r ^ 2) ≤ (1 - x) * (1 - x ^ 2) :=
        mul_le_mul (by linarith) (by nlinarith) hr_den1.le (by linarith)
      linarith [show (1 - r) * (1 - r ^ 2) = (1 - r) ^ 2 * (1 + r) by ring,
        show (1 - x) * (1 - x ^ 2) = (1 - x) ^ 2 * (1 + x) by ring]
    exact div_le_div₀ (sq_nonneg r) hnum hr_den2 hden
  have h1 : ‖fderiv ℂ F w w‖ ≤ (1 - ‖F w‖ ^ 2) * (r / (1 - r ^ 2)) :=
    calc ‖fderiv ℂ F w w‖
        ≤ (1 - ‖F w‖ ^ 2) / (1 - x ^ 2) * x := hd1
      _ = (1 - ‖F w‖ ^ 2) * (x / (1 - x ^ 2)) := by ring
      _ ≤ (1 - ‖F w‖ ^ 2) * (r / (1 - r ^ 2)) := mul_le_mul_of_nonneg_left ht2 hFw_sq
  have h2 : (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F w (fun _ ↦ w)‖ ≤
      (1 - ‖F w‖ ^ 2) * (r ^ 2 / ((1 - r) ^ 2 * (1 + r))) :=
    calc (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F w (fun _ ↦ w)‖
        ≤ (2 : ℝ)⁻¹ * (2 * (1 - ‖F w‖ ^ 2) / (1 - x ^ 2) ^ 2 * (1 + x) * x ^ 2) :=
          mul_le_mul_of_nonneg_left hd2 (by norm_num)
      _ = (1 - ‖F w‖ ^ 2) * (x ^ 2 * (1 + x) / (1 - x ^ 2) ^ 2) := by ring
      _ ≤ (1 - ‖F w‖ ^ 2) * (r ^ 2 / ((1 - r) ^ 2 * (1 + r))) :=
          mul_le_mul_of_nonneg_left ht3 hFw_sq
  have halg : r / (1 - r ^ 2) + r ^ 2 / ((1 - r) ^ 2 * (1 + r)) =
      r / ((1 - r) ^ 2 * (1 + r)) := by
    have h1r : 1 - r ≠ 0 := by linarith
    have h1r' : 1 + r ≠ 0 := by linarith
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
    field_simp [h1r, h1r']
    ring
  calc ‖fderiv ℂ F w w‖ + (2 : ℝ)⁻¹ * ‖iteratedFDeriv ℂ 2 F w (fun _ ↦ w)‖
      ≤ (1 - ‖F w‖ ^ 2) * (r / (1 - r ^ 2)) +
          (1 - ‖F w‖ ^ 2) * (r ^ 2 / ((1 - r) ^ 2 * (1 + r))) := add_le_add h1 h2
    _ = (1 - ‖F w‖ ^ 2) * (r / (1 - r ^ 2) + r ^ 2 / ((1 - r) ^ 2 * (1 + r))) := by ring
    _ = (1 - ‖F w‖ ^ 2) * (r / ((1 - r) ^ 2 * (1 + r))) := by rw [halg]

end SharedDerivativeBounds

end Papers.arxiv_2607_25269
