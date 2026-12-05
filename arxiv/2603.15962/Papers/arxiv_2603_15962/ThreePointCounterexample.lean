module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15962.ThreePointInterp

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Counterexample to Three-Point Bilinear Lorentz Interpolation under Collinear Input Projections

Explicit Euclidean counterexample on `EuclideanSpace ℝ (Fin 2)` (`d = 2`, `s = 1 ∈ (0, d)`)
demonstrating why the three-point bilinear Lorentz interpolation theorem
(`\label{lem:convex-hull-surface}`, Grafakos *Modern Fourier Analysis* 7.2.2) requires
non-collinearity of the 2D reciprocal coordinate-pair projections
`(1 / p_k, 1 / q_k)`, `(1 / p_k, 1 / r_k)`, `(1 / q_k, 1 / r_k)` rather than merely
non-collinearity in `ℝ³`:

1. **Counterexample bilinear operator (`collinearCounterexampleOp`,
   `eCollinearCounterexampleOp`)**:
   On `E₂ := EuclideanSpace ℝ (Fin 2)`,
   `T(f, g)(x) = 1_{B(0, 1)}(x) * (∫_{B(0, 1)} ‖y‖^{-1} f(y) dy) * (∫_{B(0, 1)} g(z) dz)`.
   The radial profile `‖y‖^{-1}` belongs to weak `L^2` (`L^{2, ∞}`) on `B(0, 1) ⊆ ℝ²`, pairing
   boundedly against indicators (`L^{2, 1}`), so `T` is of restricted weak type `(2, 2, 1)`,
   `(2, 2, 1 / 2)`, and `(2, 4, 1)` and satisfies every domination/subadditivity hypothesis of
   `exists_eLorentzNorm_bilinear_of_nonneg_subadditive` while also extending to a genuine
   `ℝ`-bilinear map `(E₂ → ℝ) →ₗ[ℝ] (E₂ → ℝ) →ₗ[ℝ] (E₂ → ℝ)` agreeing with `T` on all bounded
   measurable inputs (including all simple functions and indicators).
2. **Endpoint geometry and failure of strong Lorentz interpolation
   (`exists_collinear_projection_counterexample_eucl2`)**:
   The three endpoint triples `(2, 2, 1)`, `(2, 2, 1 / 2)`, `(2, 4, 1)` are non-collinear in `ℝ³`
   both in direct exponents `(p_k, q_k, r_k)` and in reciprocal exponents
   `(1 / p_k, 1 / q_k, 1 / r_k)`, and their equal-weight barycenter `(1 / 2, 5 / 12, 4 / 3)` yields
   `(p, q, r) = (2, 12 / 5, 3 / 4)` with `1 ≤ p, q ≤ ∞` and `0 < r < ∞`. Because `p_k = 2` is
   constant across all three endpoints, the projection `(1 / p_k, 1 / q_k)` is collinear in `ℝ²`,
   and testing on truncated dyadic radial simple functions `f_N ∈ L^{2, ∞}` and
   `g₀ = 1_{B(0, 1)} ∈ L^{12/5, 1}` drives `‖T(f_N, g₀)‖_{L^{3/4, 1}} / (‖f_N‖_{L^{2, ∞}} ‖g₀‖) → ∞`
   at rate `O(N)`.

## Main declarations

* `Papers.arxiv_2603_15962.collinearCounterexampleOp`,
  `Papers.arxiv_2603_15962.collinearCounterexampleOp_def`,
  `Papers.arxiv_2603_15962.eCollinearCounterexampleOp`,
  `Papers.arxiv_2603_15962.eCollinearCounterexampleOp_def`.
* `Papers.arxiv_2603_15962.exists_collinear_projection_counterexample_eucl2`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 5.2, `\label{lem:convex-hull-surface}` and `\label{eq:rwk-3pts}` (source erratum
    counterexample): `collinearCounterexampleOp`, `eCollinearCounterexampleOp`,
    `exists_collinear_projection_counterexample_eucl2`.

## Formalization Notes

* Section 5.2, `\label{lem:convex-hull-surface}` (`arXiv:2603.15962v1`, lines 553–591) states only
  that the three endpoint triples `(p_k, q_k, r_k)` are non-collinear in `ℝ³`, omitting the
  hypothesis from Grafakos (*Modern Fourier Analysis*, 7.2.2) that all three 2D reciprocal
  coordinate-pair projections `(1 / p_k, 1 / q_k)`, `(1 / p_k, 1 / r_k)`, `(1 / q_k, 1 / r_k)` are
  non-collinear. `exists_collinear_projection_counterexample_eucl2` refutes the unprojected
  statement on `EuclideanSpace ℝ (Fin 2)`; see `README.md#formalization-notes` and
  `ThreePointInterp.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

section CollinearProjectionCounterexample

/-- **Rank-one radial bilinear operator on `EuclideanSpace ℝ (Fin 2)`:**
`collinearCounterexampleOp f g x = 1_{B(0, 1)}(x) * (∫_{B(0, 1)} ‖y‖^{-1} f(y) dy) *
(∫_{B(0, 1)} g(z) dz)`, used to witness failure of three-point Lorentz interpolation when the
input reciprocal projection `(1 / p_k, 1 / q_k)` is collinear. -/
def collinearCounterexampleOp
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖y‖ ^ (-1 : ℝ) * f y) *
    (∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g z)

@[simp, grind =]
theorem collinearCounterexampleOp_def
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    collinearCounterexampleOp f g x =
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x *
        (∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖y‖ ^ (-1 : ℝ) * f y) *
        (∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g z) := by rfl

/-- **Extended nonnegative radial bilinear operator on `EuclideanSpace ℝ (Fin 2)`:**
`eCollinearCounterexampleOp u v x = 1_{B(0, 1)}(x) * (∫⁻_{B(0, 1)} ‖y‖ₑ⁻¹ * u(y) dy) *
(∫⁻_{B(0, 1)} v(z) dz)`. -/
def eCollinearCounterexampleOp
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x *
    (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) * u y) *
    (∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, v z)

@[simp, grind =]
theorem eCollinearCounterexampleOp_def
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin 2)) :
    eCollinearCounterexampleOp u v x =
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x *
        (∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) * u y) *
        (∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, v z) := by rfl

/-- Volume of a ball of nonnegative radius in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma volume_real_ball_fin_two (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = π * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 2), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Integrability of `‖y‖^{-1}` on any ball around `0` in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma integrableOn_norm_inv_ball_fin_two (r : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-1 : ℝ)) (ball 0 r) volume := by
  refine TauCeti.integrableOn_norm_rpow_ball ?_
  rw [finrank_euclideanSpace_fin]; norm_num

/-- Exact integral `∫_{B(0, r)} ‖y‖^{-1} dy = 2 * π * r` on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma integral_norm_inv_ball_fin_two {r : ℝ} (hr : 0 ≤ r) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖y‖ ^ (-1 : ℝ) = 2 * π * r := by
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < (-1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [TauCeti.integral_norm_rpow_ball hs hr, finrank_euclideanSpace_fin,
    volume_real_ball_fin_two 0 zero_le_one]
  norm_num

/-- Key Lorentz/`L^{2,1}` rearrangement-Hardy estimate on `EuclideanSpace ℝ (Fin 2)`:
for every measurable finite-measure set `A`,
`|∫_{B(0, 1)} ‖y‖^{-1} * 1_A(y) dy| ≤ 3 * √π * |A|^{1/2}`. -/
private lemma integral_norm_inv_indicator_le_sqrt
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) (hA_fin : volume A < ∞) :
    |∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖y‖ ^ (-1 : ℝ) * (A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y)| ≤
      3 * √π * (volume.real A) ^ ((1 : ℝ) / 2) := by
  set B₁ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  set E : Set (EuclideanSpace ℝ (Fin 2)) := A ∩ B₁
  have hE_meas : MeasurableSet E := hA.inter measurableSet_ball
  have hE_fin : volume E < ∞ := (measure_mono inter_subset_left).trans_lt hA_fin
  have hint_B₁ := integrableOn_norm_inv_ball_fin_two 1
  have heq_int : (∫ y in B₁,
        ‖y‖ ^ (-1 : ℝ) * (A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y)) =
      ∫ y in E, ‖y‖ ^ (-1 : ℝ) := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator hE_meas]
    congr 1; ext y
    by_cases hyB : y ∈ B₁ <;> by_cases hyA : y ∈ A
    · have hyE : y ∈ E := ⟨hyA, hyB⟩
      rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hyA, Set.indicator_of_mem hyE,
        Pi.one_apply, mul_one]
    · have hyE : y ∉ E := fun h ↦ hyA h.1
      rw [Set.indicator_of_mem hyB, Set.indicator_of_notMem hyA, Set.indicator_of_notMem hyE,
        mul_zero]
    · have hyE : y ∉ E := fun h ↦ hyB h.2
      rw [Set.indicator_of_notMem hyB, Set.indicator_of_notMem hyE]
    · have hyE : y ∉ E := fun h ↦ hyB h.2
      rw [Set.indicator_of_notMem hyB, Set.indicator_of_notMem hyE]
  have hnn : 0 ≤ ∫ y in E, ‖y‖ ^ (-1 : ℝ) :=
    setIntegral_nonneg hE_meas fun y _ ↦ by positivity
  rw [heq_int, abs_of_nonneg hnn]
  set m : ℝ := volume.real E
  have hm_nn : 0 ≤ m := measureReal_nonneg
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have hE_null : volume E = 0 := (measureReal_eq_zero_iff hE_fin.ne).mp hm0.symm
    rw [Measure.restrict_eq_zero.mpr hE_null, integral_zero_measure]
    positivity
  · set r : ℝ := √(m / π)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hm_pos Real.pi_pos)
    have hint_E : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-1 : ℝ)) E volume :=
      hint_B₁.mono_set inter_subset_right
    have hsplit : E = (E ∩ ball 0 r) ∪ (E \ ball 0 r) := (inter_union_sdiff E (ball 0 r)).symm
    rw [hsplit, setIntegral_union disjoint_inf_sdiff (hE_meas.diff measurableSet_ball)
      (hint_E.mono_set inter_subset_left) (hint_E.mono_set sdiff_subset)]
    have hpart1 : ∫ y in E ∩ ball 0 r, ‖y‖ ^ (-1 : ℝ) ≤ 2 * π * r := by
      refine (setIntegral_mono_set (integrableOn_norm_inv_ball_fin_two r)
        (Eventually.of_forall fun y ↦ by positivity)
        (Eventually.of_forall fun _ hx ↦ mem_of_mem_inter_right hx)).trans ?_
      exact (integral_norm_inv_ball_fin_two hr_pos.le).le
    have hpart2 : ∫ y in E \ ball 0 r, ‖y‖ ^ (-1 : ℝ) ≤ r⁻¹ * m := by
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ r⁻¹)
          (E \ ball 0 r) volume :=
        integrableOn_const (hs := ((measure_mono sdiff_subset).trans_lt hE_fin).ne)
      refine (setIntegral_mono_on (hint_E.mono_set sdiff_subset) hconst_int
        (hE_meas.diff measurableSet_ball) fun y hy ↦ ?_).trans ?_
      · have hy_norm : r ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy.2
        rw [Real.rpow_neg_one]
        exact inv_anti₀ hr_pos hy_norm
      · rw [setIntegral_const, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (measureReal_mono sdiff_subset hE_fin.ne) (inv_nonneg.mpr hr_pos.le)
    have h2πr : 2 * π * r = 2 * √π * √m := by
      dsimp [r]
      rw [Real.sqrt_div hm_nn]
      have hpi : π = √π * √π := (Real.mul_self_sqrt Real.pi_pos.le).symm
      calc 2 * π * (√m / √π) = 2 * (√π * √π) * (√m / √π) := by rw [← hpi]
        _ = 2 * √π * √m := by
            have hsqrt_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            field_simp [hsqrt_ne]
    have hrinv_m : r⁻¹ * m = √π * √m := by
      dsimp [r]
      rw [Real.sqrt_div hm_nn, inv_div]
      calc (√π / √m) * m = (√π / √m) * (√m * √m) := by rw [Real.mul_self_sqrt hm_nn]
        _ = √π * √m := by field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
    have hm_le_A : √m ≤ (volume.real A) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (measureReal_mono inter_subset_left hA_fin.ne)
    calc (∫ y in E ∩ ball 0 r, ‖y‖ ^ (-1 : ℝ)) + (∫ y in E \ ball 0 r, ‖y‖ ^ (-1 : ℝ))
        ≤ 2 * π * r + r⁻¹ * m := add_le_add hpart1 hpart2
      _ = 3 * √π * √m := by rw [h2πr, hrinv_m]; ring
      _ ≤ 3 * √π * (volume.real A) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hm_le_A (by positivity)

/-- Bound on the second factor `|∫_{B(0, 1)} 1_B(z) dz| ≤ π^{1 - 1/q} * |B|^{1/q}` for
`1 ≤ q < ∞`. -/
private lemma integral_indicator_ball_le_rpow
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) (hB_fin : volume B < ∞)
    {q : ℝ} (hq : 1 ≤ q) :
    |∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z| ≤
      π ^ (1 - q⁻¹) * (volume.real B) ^ q⁻¹ := by
  set B₁ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  set F : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ B₁
  have hF_meas : MeasurableSet F := hB.inter measurableSet_ball
  have hB₁_fin : volume B₁ < ∞ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have heq_int : (∫ z in B₁, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z) =
      volume.real F := by
    rw [← integral_indicator measurableSet_ball,
      show B₁.indicator (B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) =
        F.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) by
        ext z; by_cases hzB : z ∈ B₁ <;> by_cases hz : z ∈ B <;> simp [F, hz, hzB],
      integral_indicator hF_meas]
    calc ∫ _ in F, (1 : ℝ) = volume.real F • (1 : ℝ) := setIntegral_const _
      _ = volume.real F := by simp [smul_eq_mul]
  rw [heq_int, abs_of_nonneg measureReal_nonneg]
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hqinv_nn : 0 ≤ q⁻¹ := inv_nonneg.mpr hq_pos.le
  have h1_sub_nn : 0 ≤ 1 - q⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq)
  have hF_le_B : volume.real F ≤ volume.real B :=
    measureReal_mono inter_subset_left hB_fin.ne
  have hF_le_π : volume.real F ≤ π := by
    refine (measureReal_mono inter_subset_right hB₁_fin.ne).trans ?_
    rw [volume_real_ball_fin_two 0 zero_le_one]; norm_num
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := F)) with hF0 | hF_pos
  · rw [← hF0]; positivity
  · calc volume.real F
        = (volume.real F) ^ (1 - q⁻¹ + q⁻¹) := by simp [Real.rpow_one]
      _ = (volume.real F) ^ (1 - q⁻¹) * (volume.real F) ^ q⁻¹ :=
          Real.rpow_add hF_pos _ _
      _ ≤ π ^ (1 - q⁻¹) * (volume.real B) ^ q⁻¹ :=
          mul_le_mul (Real.rpow_le_rpow hF_pos.le hF_le_π h1_sub_nn)
            (Real.rpow_le_rpow hF_pos.le hF_le_B hqinv_nn)
            (Real.rpow_nonneg hF_pos.le _) (Real.rpow_nonneg Real.pi_pos.le _)

/-- `collinearCounterexampleOp` is of restricted weak type `(2, q, r)` on `EuclideanSpace ℝ (Fin 2)`
whenever `1 ≤ q < ∞` and `0 < r < ∞`. -/
private lemma isBilinearRestrictedWeakType_collinearCounterexampleOp
    {q r : ℝ≥0∞} (hq1 : 1 ≤ q) (hqtop : q ≠ ∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞) :
    ∃ C : ℝ, IsBilinearRestrictedWeakType volume volume volume
      collinearCounterexampleOp 2 q r C := by
  have hq_real : 1 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hqtop hq1
  set C : ℝ := 3 * √π * π ^ (1 - (q.toReal)⁻¹) * π ^ (r⁻¹).toReal
  have hC_pos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.rpow_pos_of_pos Real.pi_pos _)
  refine ⟨C, ?_⟩
  rw [isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right volume volume volume _ hr0 hrtop]
  refine ⟨hC_pos, fun A B hA hA_fin hB hB_fin ↦ ?_⟩
  set B₁ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  set I_A : ℝ := ∫ y in B₁, ‖y‖ ^ (-1 : ℝ) * (A.indicator 1 y)
  set I_B : ℝ := ∫ z in B₁, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z
  have hfun_eq : collinearCounterexampleOp (A.indicator 1) (B.indicator 1) =
      (I_A * I_B) • B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    ext x; simp [collinearCounterexampleOp, B₁, I_A, I_B, Pi.smul_apply, smul_eq_mul]; ring
  have hvol_B₁ : volume B₁ = ENNReal.ofReal π := by
    rw [EuclideanSpace.volume_ball_fin_two]; simp
  rw [hfun_eq, eLorentzNorm_const_smul,
    show B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) = B₁.indicator (fun _ ↦ (1 : ℝ)) from rfl,
    eLorentzNorm_indicator_top_right B₁ (1 : ℝ) hr0 hrtop volume, eNorm_one, mul_one, hvol_B₁]
  have hIA : |I_A| ≤ 3 * √π * (volume.real A) ^ ((1 : ℝ) / 2) :=
    integral_norm_inv_indicator_le_sqrt hA hA_fin
  have hIB : |I_B| ≤ π ^ (1 - (q.toReal)⁻¹) * (volume.real B) ^ (q.toReal)⁻¹ :=
    integral_indicator_ball_le_rpow hB hB_fin hq_real
  have hprod_le : |I_A * I_B| ≤
      (3 * √π * π ^ (1 - (q.toReal)⁻¹)) *
        (volume.real A) ^ ((1 : ℝ) / 2) * (volume.real B) ^ (q.toReal)⁻¹ := by
    rw [abs_mul]
    calc |I_A| * |I_B|
        ≤ (3 * √π * (volume.real A) ^ ((1 : ℝ) / 2)) *
            (π ^ (1 - (q.toReal)⁻¹) * (volume.real B) ^ (q.toReal)⁻¹) :=
          mul_le_mul hIA hIB (abs_nonneg _) (by positivity)
      _ = (3 * √π * π ^ (1 - (q.toReal)⁻¹)) *
            (volume.real A) ^ ((1 : ℝ) / 2) * (volume.real B) ^ (q.toReal)⁻¹ := by ring
  have hen : ‖I_A * I_B‖ₑ = ENNReal.ofReal |I_A * I_B| := Real.eNorm_eq_ofReal_abs _
  have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = (1 : ℝ) / 2 := by
    rw [ENNReal.toReal_inv]; norm_num
  have hqinv : (q⁻¹).toReal = (q.toReal)⁻¹ := ENNReal.toReal_inv q
  have hμA : ENNReal.ofReal ((volume.real A) ^ ((1 : ℝ) / 2)) =
      volume A ^ ((2 : ℝ≥0∞)⁻¹).toReal := by
    rw [h2inv, ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
      measureReal_def, ENNReal.ofReal_toReal hA_fin.ne]
  have hμB : ENNReal.ofReal ((volume.real B) ^ (q.toReal)⁻¹) =
      volume B ^ (q⁻¹).toReal := by
    rw [hqinv, ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
      measureReal_def, ENNReal.ofReal_toReal hB_fin.ne]
  have hπr : ENNReal.ofReal π ^ (r⁻¹).toReal = ENNReal.ofReal (π ^ (r⁻¹).toReal) :=
    ENNReal.ofReal_rpow_of_pos Real.pi_pos
  rw [hen, hπr]
  calc ENNReal.ofReal |I_A * I_B| * ENNReal.ofReal (π ^ (r⁻¹).toReal)
      ≤ ENNReal.ofReal ((3 * √π * π ^ (1 - (q.toReal)⁻¹)) *
          (volume.real A) ^ ((1 : ℝ) / 2) * (volume.real B) ^ (q.toReal)⁻¹) *
          ENNReal.ofReal (π ^ (r⁻¹).toReal) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hprod_le) le_rfl
    _ = ENNReal.ofReal (C * (volume.real A) ^ ((1 : ℝ) / 2) *
          (volume.real B) ^ (q.toReal)⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [C]; ring
    _ = ENNReal.ofReal C * ENNReal.ofReal ((volume.real A) ^ ((1 : ℝ) / 2)) *
          ENNReal.ofReal ((volume.real B) ^ (q.toReal)⁻¹) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal C * volume A ^ ((2 : ℝ≥0∞)⁻¹).toReal * volume B ^ (q⁻¹).toReal := by
        rw [hμA, hμB]

/-- Subadditivity and domination properties of `(collinearCounterexampleOp,
eCollinearCounterexampleOp)` matching `exists_eLorentzNorm_bilinear_of_nonneg_subadditive`. -/
private lemma collinearCounterexampleOp_domination_props :
    (∀ f g y, ‖collinearCounterexampleOp f g y‖ₑ ≤
      eCollinearCounterexampleOp (fun x ↦ ‖f x‖ₑ) (fun z ↦ ‖g z‖ₑ) y) ∧
    (∀ {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞},
      u₁ =ᵐ[volume] u₂ → v₁ =ᵐ[volume] v₂ →
      eCollinearCounterexampleOp u₁ v₁ =ᵐ[volume] eCollinearCounterexampleOp u₂ v₂) ∧
    (∀ {u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞},
      (∀ x, u₁ x ≤ u₂ x) → (∀ z, v₁ z ≤ v₂ z) →
      ∀ y, eCollinearCounterexampleOp u₁ v₁ y ≤ eCollinearCounterexampleOp u₂ v₂ y) ∧
    (∀ v, eCollinearCounterexampleOp 0 v =ᵐ[volume] 0) ∧
    (∀ u, eCollinearCounterexampleOp u 0 =ᵐ[volume] 0) ∧
    (∀ {a b : ℝ≥0∞}, a ≠ ∞ → b ≠ ∞ →
      ∀ (A B : Set (EuclideanSpace ℝ (Fin 2))),
      MeasurableSet A → volume A < ∞ → MeasurableSet B → volume B < ∞ →
      eCollinearCounterexampleOp (fun x ↦ a * A.indicator 1 x)
        (fun z ↦ b * B.indicator 1 z) ≤ᵐ[volume]
        fun y ↦ a * b * ‖collinearCounterexampleOp (A.indicator 1) (B.indicator 1) y‖ₑ) ∧
    (∀ (u v : ℤ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞),
      (∀ j, Measurable (u j)) → (∀ m, Measurable (v m)) →
      eCollinearCounterexampleOp (fun x ↦ ∑' j, u j x) (fun z ↦ ∑' m, v m z) ≤ᵐ[volume]
        fun y ↦ ∑' j, ∑' m, eCollinearCounterexampleOp (u j) (v m) y) := by
  set B₁ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  have hB₁_fin : volume B₁ < ∞ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  refine ⟨fun f g x ↦ ?_, fun {u₁ u₂ v₁ v₂} hu hv ↦ ?_, fun {u₁ u₂ v₁ v₂} hu hv x ↦ ?_,
    fun v ↦ Eventually.of_forall fun x ↦ by simp [eCollinearCounterexampleOp],
    fun u ↦ Eventually.of_forall fun x ↦ by simp [eCollinearCounterexampleOp],
    fun {a b} ha hb A B hA _ hB _ ↦ Eventually.of_forall fun x ↦ ?_,
    fun u v hu hv ↦ Eventually.of_forall fun x ↦ ?_⟩
  · rw [collinearCounterexampleOp_def, eCollinearCounterexampleOp_def, eNorm_mul, eNorm_mul]
    have hind_eq : ‖B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ₑ =
        B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x := by
      by_cases hx : x ∈ B₁ <;> simp [hx]
    have h1 : ‖∫ y in B₁, ‖y‖ ^ (-1 : ℝ) * f y‖ₑ ≤
        ∫⁻ y in B₁, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) * ‖f y‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
      rw [eNorm_mul, Real.eNorm_eq_ofReal (by positivity)]
    have h2 : ‖∫ z in B₁, g z‖ₑ ≤ ∫⁻ z in B₁, ‖g z‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    rw [hind_eq]
    exact mul_le_mul' (mul_le_mul' le_rfl h1) h2
  · refine Eventually.of_forall fun x ↦ ?_
    dsimp [eCollinearCounterexampleOp]
    rw [lintegral_congr_ae (ae_restrict_of_ae (hu.mono fun y hy ↦ by rw [hy])),
      lintegral_congr_ae (ae_restrict_of_ae hv)]
  · dsimp [eCollinearCounterexampleOp]
    exact mul_le_mul' (mul_le_mul' le_rfl
      (lintegral_mono fun y ↦ mul_le_mul' le_rfl (hu y))) (lintegral_mono fun z ↦ hv z)
  · dsimp only
    rw [eCollinearCounterexampleOp_def, collinearCounterexampleOp_def]
    have hintA : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖y‖ ^ (-1 : ℝ) * A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y) B₁ volume := by
      refine (integrableOn_norm_inv_ball_fin_two 1).mono' ?_ ?_
      · exact ((measurable_norm.pow_const (-1 : ℝ)).mul
          (measurable_one.indicator hA)).aestronglyMeasurable
      · refine Eventually.of_forall fun y ↦ ?_
        by_cases hy : y ∈ A
        · simp [hy, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
        · simp [hy, Real.rpow_nonneg (norm_nonneg y) (-1 : ℝ)]
    have hintB : IntegrableOn (B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) B₁ volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := hB₁_fin.ne)).mono'
        (measurable_one.indicator hB).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B <;> simp [hz]
    have hnnA : 0 ≤ᵐ[volume.restrict B₁] fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖y‖ ^ (-1 : ℝ) * A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y :=
      Eventually.of_forall fun y ↦ mul_nonneg (by positivity)
        (by by_cases hy : y ∈ A <;> simp [hy])
    have hnnB : 0 ≤ᵐ[volume.restrict B₁] B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      Eventually.of_forall fun z ↦ by by_cases hz : z ∈ B <;> simp [hz]
    have hIA_eq : (∫⁻ y in B₁, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) *
        (a * A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) y)) =
        a * ‖∫ y in B₁, ‖y‖ ^ (-1 : ℝ) * A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ := by
      have hpull : (∫⁻ y in B₁, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) *
          (a * A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) y)) =
          a * ∫⁻ y in B₁, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ) *
            A.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y) := by
        rw [← lintegral_const_mul' _ _ ha]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ A
        · simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]; ring
        · simp [hy]
      rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hintA hnnA,
        Real.eNorm_eq_ofReal (integral_nonneg_of_ae hnnA)]
    have hIB_eq : (∫⁻ z in B₁, b * B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) z) =
        b * ‖∫ z in B₁, B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z‖ₑ := by
      have hpull : (∫⁻ z in B₁, b * B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) z) =
          b * ∫⁻ z in B₁, ENNReal.ofReal (B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z) := by
        rw [← lintegral_const_mul' _ _ hb]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ B <;> simp [hz]
      rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hintB hnnB,
        Real.eNorm_eq_ofReal (integral_nonneg_of_ae hnnB)]
    have hind_eq : ‖B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ₑ =
        B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x := by
      by_cases hx : x ∈ B₁ <;> simp [hx]
    rw [hIA_eq, hIB_eq, eNorm_mul, eNorm_mul, hind_eq]
    exact le_of_eq (by ring)
  · dsimp [eCollinearCounterexampleOp]
    have hK_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (‖y‖ ^ (-1 : ℝ))) :=
      (measurable_norm.pow_const (-1 : ℝ)).ennreal_ofReal
    have h1 : (∫⁻ y in B₁, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) * ∑' j : ℤ, u j y) =
        ∑' j : ℤ, ∫⁻ y in B₁, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) * u j y := by
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) * ∑' j : ℤ, u j y) =
          fun y ↦ ∑' j : ℤ, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) * u j y :=
        funext fun y ↦ ENNReal.tsum_mul_left.symm
      rw [hfun]
      exact lintegral_tsum fun j ↦ (hK_meas.mul (hu j)).aemeasurable
    have h2 : (∫⁻ z in B₁, ∑' m : ℤ, v m z) = ∑' m : ℤ, ∫⁻ z in B₁, v m z :=
      lintegral_tsum fun m ↦ (hv m).aemeasurable
    rw [h1, h2]
    refine le_of_eq ?_
    set I0 : ℝ≥0∞ := B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x
    set F : ℤ → ℝ≥0∞ := fun j ↦ ∫⁻ y in B₁, ENNReal.ofReal (‖y‖ ^ (-1 : ℝ)) * u j y
    set G : ℤ → ℝ≥0∞ := fun m ↦ ∫⁻ z in B₁, v m z
    calc I0 * (∑' j : ℤ, F j) * (∑' m : ℤ, G m)
        = (∑' j : ℤ, I0 * F j) * (∑' m : ℤ, G m) := by rw [ENNReal.tsum_mul_left]
      _ = ∑' j : ℤ, (I0 * F j) * (∑' m : ℤ, G m) := by rw [← ENNReal.tsum_mul_right]
      _ = ∑' j : ℤ, ∑' m : ℤ, I0 * F j * G m :=
          tsum_congr fun j ↦ ENNReal.tsum_mul_left.symm

/-- Existence of a genuine `ℝ`-bilinear map `(E₂ → ℝ) →ₗ[ℝ] (E₂ → ℝ) →ₗ[ℝ] (E₂ → ℝ)` agreeing
with `collinearCounterexampleOp` on all locally weighted-integrable inputs (including all simple
functions and all set indicators). -/
private lemma exists_bilinearMap_eq_collinearCounterexampleOp :
    ∃ T : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ),
      ∀ (f g : EuclideanSpace ℝ (Fin 2) → ℝ),
        IntegrableOn (fun y ↦ ‖y‖ ^ (-1 : ℝ) * f y) (ball 0 1) volume →
        IntegrableOn g (ball 0 1) volume →
        T f g = collinearCounterexampleOp f g := by
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
    { carrier := {f | IntegrableOn (fun y ↦ ‖y‖ ^ (-1 : ℝ) * f y) B₁ volume}
      add_mem' := fun {f₁ f₂} h₁ h₂ ↦ by
        refine IntegrableOn.congr_fun (h₁.add h₂) (fun y _ ↦ ?_) measurableSet_ball
        simp [mul_add]
      zero_mem' := by simp [IntegrableOn]
      smul_mem' := fun c {f} hf ↦ by
        refine IntegrableOn.congr_fun (hf.const_mul c) (fun y _ ↦ ?_) measurableSet_ball
        simp [smul_eq_mul]; ring }
  let W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
    { carrier := {g | IntegrableOn g B₁ volume}
      add_mem' := fun h₁ h₂ ↦ h₁.add h₂
      zero_mem' := integrableOn_zero
      smul_mem' := fun c _ hg ↦ hg.smul c }
  let φ₁_sub : W₁ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ y in B₁, ‖y‖ ^ (-1 : ℝ) * f.1 y
      map_add' := fun f₁ f₂ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add f₁.2 f₂.2
      map_smul' := fun c f ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-1 : ℝ) * (c * f.1 y)) =
            fun y ↦ c * (‖y‖ ^ (-1 : ℝ) * f.1 y) := by ext y; ring
        rw [h, integral_const_mul] }
  let φ₂_sub : W₂ →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ z in B₁, g.1 z
      map_add' := fun g₁ g₂ ↦ integral_add g₁.2 g₂.2
      map_smul' := fun c g ↦ integral_smul c g.1 }
  obtain ⟨Φ₁, hΦ₁⟩ := φ₁_sub.exists_extend
  obtain ⟨Φ₂, hΦ₂⟩ := φ₂_sub.exists_extend
  let ind_B₁ : EuclideanSpace ℝ (Fin 2) → ℝ := B₁.indicator 1
  refine ⟨{
    toFun := fun f ↦ {
      toFun := fun g ↦ (Φ₁ f * Φ₂ g) • ind_B₁
      map_add' := fun g₁ g₂ ↦ by
        ext x; simp [map_add, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun c g ↦ by
        ext x; simp [map_smul, Pi.smul_apply, smul_eq_mul]; ring }
    map_add' := fun f₁ f₂ ↦ by
      ext g x; simp [map_add, Pi.smul_apply, smul_eq_mul]; ring
    map_smul' := fun c f ↦ by
      ext g x; simp [map_smul, Pi.smul_apply, smul_eq_mul]; ring },
    fun f g hf hg ↦ ?_⟩
  have hf_eq : Φ₁ f = ∫ y in B₁, ‖y‖ ^ (-1 : ℝ) * f y := by
    have h := LinearMap.congr_fun hΦ₁ ⟨f, hf⟩
    simpa [φ₁_sub] using h
  have hg_eq : Φ₂ g = ∫ z in B₁, g z := by
    have h := LinearMap.congr_fun hΦ₂ ⟨g, hg⟩
    simpa [φ₂_sub] using h
  ext x
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, hf_eq, hg_eq,
    collinearCounterexampleOp_def, ind_B₁, B₁]
  ring

/-- Every simple function on `EuclideanSpace ℝ (Fin 2)` satisfies the integrability hypotheses for
`collinearCounterexampleOp` on `B(0, 1)`. -/
private lemma integrableOn_simpleFunc_unitBall (f : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ) :
    IntegrableOn (fun y ↦ ‖y‖ ^ (-1 : ℝ) * f y) (ball 0 1) volume ∧
      IntegrableOn (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ball 0 1) volume := by
  set B₁ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  have hB₁_fin : volume B₁ < ∞ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |f y| ≤ M := by
    refine ⟨∑ c ∈ f.range, |c|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun y ↦ ?_⟩
    exact Finset.single_le_sum (fun c _ ↦ abs_nonneg c) (SimpleFunc.mem_range_self f y)
  constructor
  · refine ((integrableOn_norm_inv_ball_fin_two 1).mul_const M).mono' ?_ ?_
    · exact ((measurable_norm.pow_const (-1 : ℝ)).mul f.measurable).aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      exact mul_le_mul_of_nonneg_left (hM.2 y) (by positivity)
  · refine (integrableOn_const (C := M) (hs := hB₁_fin.ne)).mono'
      f.measurable.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; exact hM.2 z

/-- Non-collinearity of three points in `ℝ × ℝ × ℝ` verified by linear independence of two
displacement vectors in coordinates. -/
private lemma not_collinear_fin3_prod3 (P : Fin 3 → ℝ × ℝ × ℝ)
    (hdet : ((P 1).1 - (P 0).1) * ((P 2).2.2 - (P 0).2.2) -
      ((P 2).1 - (P 0).1) * ((P 1).2.2 - (P 0).2.2) ≠ 0 ∨
      ((P 1).2.1 - (P 0).2.1) * ((P 2).2.2 - (P 0).2.2) -
      ((P 2).2.1 - (P 0).2.1) * ((P 1).2.2 - (P 0).2.2) ≠ 0) :
    ¬ Collinear ℝ ({P 0, P 1, P 2} : Set (ℝ × ℝ × ℝ)) := by
  rw [collinear_iff_of_mem (mem_insert (P 0) _)]
  rintro ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv (P 1) (mem_insert_of_mem _ (mem_insert (P 1) _))
  obtain ⟨r₂, hr₂⟩ := hv (P 2) (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton (P 2))))
  have h1x : (P 1).1 - (P 0).1 = r₁ * v.1 :=
    sub_eq_iff_eq_add.mpr (by simpa using congr_arg Prod.fst hr₁)
  have h1y : (P 1).2.1 - (P 0).2.1 = r₁ * v.2.1 :=
    sub_eq_iff_eq_add.mpr (by simpa using congr_arg (fun p ↦ p.2.1) hr₁)
  have h1z : (P 1).2.2 - (P 0).2.2 = r₁ * v.2.2 :=
    sub_eq_iff_eq_add.mpr (by simpa using congr_arg (fun p ↦ p.2.2) hr₁)
  have h2x : (P 2).1 - (P 0).1 = r₂ * v.1 :=
    sub_eq_iff_eq_add.mpr (by simpa using congr_arg Prod.fst hr₂)
  have h2y : (P 2).2.1 - (P 0).2.1 = r₂ * v.2.1 :=
    sub_eq_iff_eq_add.mpr (by simpa using congr_arg (fun p ↦ p.2.1) hr₂)
  have h2z : (P 2).2.2 - (P 0).2.2 = r₂ * v.2.2 :=
    sub_eq_iff_eq_add.mpr (by simpa using congr_arg (fun p ↦ p.2.2) hr₂)
  rcases hdet with hx | hy
  · exact hx (by rw [h1x, h1z, h2x, h2z]; ring)
  · exact hy (by rw [h1y, h1z, h2y, h2z]; ring)

/-- Dyadic radial annulus `A_n = B(0, 2^{-n}) \ B(0, 2^{-n-1})` in `EuclideanSpace ℝ (Fin 2)`. -/
private def dyadicShellEucl2 (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball 0 ((2 : ℝ) ^ (-(n : ℝ))) \ ball 0 ((2 : ℝ) ^ (-(n : ℝ) - 1))

private lemma measurableSet_dyadicShellEucl2 (n : ℕ) : MeasurableSet (dyadicShellEucl2 n) :=
  measurableSet_ball.diff measurableSet_ball

private lemma dyadicShellEucl2_subset_unitBall (n : ℕ) :
    dyadicShellEucl2 n ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  intro y hy
  have hle : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -(n : ℝ) ≤ 0)
  exact ball_subset_ball hle hy.1

private lemma disjoint_dyadicShellEucl2 :
    Pairwise (Function.onFun Disjoint dyadicShellEucl2) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro y hym hyn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (2 : ℝ) ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ (-(m : ℝ) - 1) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    exact hym.2 (ball_subset_ball hle hyn.1)
  · have hle : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ) - 1) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
    exact hyn.2 (ball_subset_ball hle hym.1)

/-- Truncated dyadic radial simple function `f_N = ∑_{n < N} 2^n • 1_{A_n}` on
`EuclideanSpace ℝ (Fin 2)`. -/
private def dyadicRadialSimpleFunc (N : ℕ) : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ :=
  ∑ n ∈ Finset.range N, (2 : ℝ) ^ n •
    SimpleFunc.piecewise (dyadicShellEucl2 n) (measurableSet_dyadicShellEucl2 n)
      (SimpleFunc.const _ 1) (SimpleFunc.const _ 0)

private lemma dyadicRadialSimpleFunc_apply (N : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    dyadicRadialSimpleFunc N y =
      ∑ n ∈ Finset.range N, (2 : ℝ) ^ n *
        (dyadicShellEucl2 n).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y := by
  have hsum : ∀ (S : Finset ℕ) (g : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ) x,
      (⇑(∑ n ∈ S, g n)) x = ∑ n ∈ S, g n x := fun S g x ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih]
  rw [dyadicRadialSimpleFunc, hsum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hy : y ∈ dyadicShellEucl2 n <;>
    simp [SimpleFunc.piecewise_apply, hy]

private lemma dyadicRadialSimpleFunc_nonneg (N : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ dyadicRadialSimpleFunc N y := by
  rw [dyadicRadialSimpleFunc_apply]
  refine Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) ?_
  by_cases hy : y ∈ dyadicShellEucl2 n <;> simp [hy]

private lemma support_dyadicRadialSimpleFunc_subset (N : ℕ) :
    Function.support (dyadicRadialSimpleFunc N : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
      ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  intro y hy
  rw [Function.mem_support, dyadicRadialSimpleFunc_apply] at hy
  by_contra hyB
  refine hy (Finset.sum_eq_zero fun n _ ↦ ?_)
  have hnot : y ∉ dyadicShellEucl2 n := fun h ↦ hyB (dyadicShellEucl2_subset_unitBall n h)
  simp [hnot]

/-- Uniform weak-`L^2` bound `eLorentzNorm (dyadicRadialSimpleFunc N) 2 ∞ volume ≤ ofReal √π`
independent of `N`. -/
private lemma eLorentzNorm_dyadicRadialSimpleFunc_le (N : ℕ) :
    eLorentzNorm (dyadicRadialSimpleFunc N : EuclideanSpace ℝ (Fin 2) → ℝ) 2 ∞ volume ≤
      ENNReal.ofReal √π := by
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ (by norm_num) (by simp) volume]
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = (1 : ℝ) / 2 := by
    rw [ENNReal.toReal_inv]; norm_num
  rw [h2inv]
  by_cases hex : ∃ n, n ∈ Finset.range N ∧ t < (2 : ℝ) ^ n
  · classical
    set k := Nat.find hex
    have hk_spec := Nat.find_spec hex
    have hk_min : ∀ m < k, ¬ (m ∈ Finset.range N ∧ t < (2 : ℝ) ^ m) := fun m hm ↦
      Nat.find_min hex hm
    have hsub : {y : EuclideanSpace ℝ (Fin 2) |
        ENNReal.ofReal t < ‖dyadicRadialSimpleFunc N y‖ₑ} ⊆
        ball (0 : EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) ^ (-(k : ℝ))) := by
      intro y hy
      simp only [mem_ofPred_eq, Real.eNorm_eq_ofReal (dyadicRadialSimpleFunc_nonneg N y),
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] at hy
      rw [dyadicRadialSimpleFunc_apply] at hy
      have hex_shell : ∃ n ∈ Finset.range N, y ∈ dyadicShellEucl2 n ∧ t < (2 : ℝ) ^ n := by
        by_contra hnone
        push Not at hnone
        have hle0 : ∑ n ∈ Finset.range N,
            (2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y ≤ t := by
          by_cases hy_any : ∃ n ∈ Finset.range N, y ∈ dyadicShellEucl2 n
          · obtain ⟨n₀, hn₀, hyn₀⟩ := hy_any
            rw [Finset.sum_eq_single n₀]
            · simp only [Set.indicator_of_mem hyn₀, Pi.one_apply, mul_one]
              exact hnone n₀ hn₀ hyn₀
            · intro m _ hmn₀
              have hnot : y ∉ dyadicShellEucl2 m :=
                Set.disjoint_left.mp (disjoint_dyadicShellEucl2 hmn₀.symm) hyn₀
              simp [hnot]
            · exact fun h ↦ absurd hn₀ h
          · push Not at hy_any
            have h0 : ∑ n ∈ Finset.range N,
                (2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y = 0 :=
              Finset.sum_eq_zero fun n hn ↦ by simp [hy_any n hn]
            rw [h0]; exact ht.le
        exact not_lt_of_ge hle0 hy
      obtain ⟨n₀, hn₀, hyn₀, htn₀⟩ := hex_shell
      have hk_le_n₀ : k ≤ n₀ := by
        by_contra hlt
        exact hk_min n₀ (not_le.mp hlt) ⟨hn₀, htn₀⟩
      have hrad : (2 : ℝ) ^ (-(n₀ : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : (k : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hk_le_n₀
        linarith
      exact ball_subset_ball hrad hyn₀.1
    have hvol_ball : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) ^ (-(k : ℝ)))) ^
        ((1 : ℝ) / 2) = ENNReal.ofReal (√π * (2 : ℝ) ^ (-(k : ℝ))) := by
      have hr_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) := by positivity
      rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hr_pos.le,
        ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le 2),
        ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hr_pos 2) Real.pi_pos)]
      congr 1
      rw [Real.mul_rpow (sq_nonneg _) Real.pi_pos.le, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hr_pos.le, mul_comm]
    calc ENNReal.ofReal t *
          volume {y | ENNReal.ofReal t < ‖dyadicRadialSimpleFunc N y‖ₑ} ^ ((1 : ℝ) / 2)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ k) *
            volume (ball (0 : EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) ^ (-(k : ℝ)))) ^ ((1 : ℝ) / 2) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hk_spec.2.le)
            (ENNReal.rpow_le_rpow (measure_mono hsub) (by positivity))
      _ = ENNReal.ofReal ((2 : ℝ) ^ k) * ENNReal.ofReal (√π * (2 : ℝ) ^ (-(k : ℝ))) := by
          rw [hvol_ball]
      _ = ENNReal.ofReal √π := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.rpow_natCast 2 k, mul_left_comm, ← Real.rpow_add two_pos]
          simp
  · push Not at hex
    have hempty : {y : EuclideanSpace ℝ (Fin 2) |
        ENNReal.ofReal t < ‖dyadicRadialSimpleFunc N y‖ₑ} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt,
        Real.eNorm_eq_ofReal (dyadicRadialSimpleFunc_nonneg N y)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dyadicRadialSimpleFunc_apply]
      by_cases hy_any : ∃ n ∈ Finset.range N, y ∈ dyadicShellEucl2 n
      · obtain ⟨n₀, hn₀, hyn₀⟩ := hy_any
        rw [Finset.sum_eq_single n₀]
        · simp only [Set.indicator_of_mem hyn₀, Pi.one_apply, mul_one]
          exact hex n₀ hn₀
        · intro m _ hmn₀
          have hnot : y ∉ dyadicShellEucl2 m :=
            Set.disjoint_left.mp (disjoint_dyadicShellEucl2 hmn₀.symm) hyn₀
          simp [hnot]
        · exact fun h ↦ absurd hn₀ h
      · push Not at hy_any
        have h0 : ∑ n ∈ Finset.range N,
            (2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by simp [hy_any n hn]
        rw [h0]; exact ht.le
    rw [hempty, measure_empty, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
    exact bot_le

/-- Divergence lower bound `π * N ≤ ∫_{B(0, 1)} ‖y‖^{-1} * dyadicRadialSimpleFunc N y dy`. -/
private lemma integral_norm_inv_dyadicRadialSimpleFunc_ge (N : ℕ) :
    π * (N : ℝ) ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖y‖ ^ (-1 : ℝ) * dyadicRadialSimpleFunc N y := by
  set B₁ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  have hint_B₁ := integrableOn_norm_inv_ball_fin_two 1
  have hterm_int : ∀ n ∈ Finset.range N, IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y)) B₁ volume := by
    intro n _
    refine (hint_B₁.const_mul ((2 : ℝ) ^ n)).mono' ?_ ?_
    · exact ((measurable_norm.pow_const (-1 : ℝ)).mul
        (measurable_const.mul (measurable_one.indicator
          (measurableSet_dyadicShellEucl2 n)))).aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
        abs_of_nonneg (pow_nonneg zero_le_two n)]
      by_cases hy : y ∈ dyadicShellEucl2 n
      · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_one, mul_one, mul_comm]
      · rw [Set.indicator_of_notMem hy, abs_zero, mul_zero, mul_zero]
        exact mul_nonneg (pow_nonneg zero_le_two n) (Real.rpow_nonneg (norm_nonneg y) _)
  have heq_sum : (∫ y in B₁, ‖y‖ ^ (-1 : ℝ) * dyadicRadialSimpleFunc N y) =
      ∑ n ∈ Finset.range N, ∫ y in B₁,
        ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y) := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖y‖ ^ (-1 : ℝ) * dyadicRadialSimpleFunc N y) =
        ∑ n ∈ Finset.range N, fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y) := by
      ext y; rw [dyadicRadialSimpleFunc_apply, Finset.mul_sum, Finset.sum_apply]
    rw [hfun]
    have hsum_int : ∀ (S : Finset ℕ), (∀ n ∈ S, Integrable
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y))
          (volume.restrict B₁)) →
        (∫ y in B₁, (∑ n ∈ S, fun y : EuclideanSpace ℝ (Fin 2) ↦
            ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y)) y) =
          ∑ n ∈ S, ∫ y in B₁,
            ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ha_int := hS a (Finset.mem_insert_self a s)
        have hs_int : ∀ n ∈ s, Integrable
            (fun y : EuclideanSpace ℝ (Fin 2) ↦
              ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y))
            (volume.restrict B₁) :=
          fun n hn ↦ hS n (Finset.mem_insert_of_mem hn)
        have hsum_s : Integrable
            (∑ n ∈ s, fun y : EuclideanSpace ℝ (Fin 2) ↦
              ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y))
            (volume.restrict B₁) := by
          clear ih ha_int ha hS
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b t hb ih_s =>
            rw [Finset.sum_insert hb]
            exact (hs_int b (Finset.mem_insert_self b t)).add
              (ih_s fun m hm ↦ hs_int m (Finset.mem_insert_of_mem hm))
        have hfun_insert : (fun y : EuclideanSpace ℝ (Fin 2) ↦
              (∑ n ∈ insert a s, fun y : EuclideanSpace ℝ (Fin 2) ↦
                ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y)) y) =
            fun y ↦ (‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ a * (dyadicShellEucl2 a).indicator 1 y)) +
              (∑ n ∈ s, fun y : EuclideanSpace ℝ (Fin 2) ↦
                ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y)) y := by
          ext y; simp [Finset.sum_insert ha]
        rw [hfun_insert, integral_add ha_int hsum_s, Finset.sum_insert ha, ih hs_int]
    exact hsum_int (Finset.range N) fun n hn ↦ (hterm_int n hn).integrable
  rw [heq_sum]
  have hshell_ge : ∀ n ∈ Finset.range N, π ≤ ∫ y in B₁,
      ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y) := by
    intro n _
    have hsub : dyadicShellEucl2 n ⊆ B₁ := dyadicShellEucl2_subset_unitBall n
    have heq_shell : (∫ y in B₁,
          ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y)) =
        (2 : ℝ) ^ n * ∫ y in dyadicShellEucl2 n, ‖y‖ ^ (-1 : ℝ) := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_ball,
        ← integral_indicator (measurableSet_dyadicShellEucl2 n)]
      congr 1; ext y
      simp only [Set.indicator]
      split_ifs with hyB hy hy'
      · simp; ring
      · simp
      · exact absurd (hsub hy') hyB
      · simp
    rw [heq_shell]
    set r₁ : ℝ := (2 : ℝ) ^ (-(n : ℝ))
    set r₂ : ℝ := (2 : ℝ) ^ (-(n : ℝ) - 1)
    have hr₂_le_r₁ : r₂ ≤ r₁ :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hint_r₁ := integrableOn_norm_inv_ball_fin_two r₁
    have hdisj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin 2)) r₂) (dyadicShellEucl2 n) :=
      disjoint_sdiff_self_right
    have hunion : ball (0 : EuclideanSpace ℝ (Fin 2)) r₂ ∪ dyadicShellEucl2 n = ball 0 r₁ :=
      union_sdiff_cancel (ball_subset_ball hr₂_le_r₁)
    have hsum_int : (∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) r₂, ‖y‖ ^ (-1 : ℝ)) +
        (∫ y in dyadicShellEucl2 n, ‖y‖ ^ (-1 : ℝ)) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, ‖y‖ ^ (-1 : ℝ) := by
      rw [← setIntegral_union hdisj (measurableSet_dyadicShellEucl2 n)
        (hint_r₁.mono_set (ball_subset_ball hr₂_le_r₁)) (hint_r₁.mono_set sdiff_subset), hunion]
    have hdiff_val : ∫ y in dyadicShellEucl2 n, ‖y‖ ^ (-1 : ℝ) = 2 * π * (r₁ - r₂) := by
      have h1 := integral_norm_inv_ball_fin_two (by positivity : 0 ≤ r₁)
      have h2 := integral_norm_inv_ball_fin_two (by positivity : 0 ≤ r₂)
      linarith
    rw [hdiff_val]
    have hr_alg : (2 : ℝ) ^ n * (2 * π * (r₁ - r₂)) = π := by
      dsimp [r₁, r₂]
      have h_two_r₂ : 2 * (2 : ℝ) ^ (-(n : ℝ) - 1) = (2 : ℝ) ^ (-(n : ℝ)) := by
        calc 2 * (2 : ℝ) ^ (-(n : ℝ) - 1)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) - 1) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ ((1 : ℝ) + (-(n : ℝ) - 1)) := (Real.rpow_add two_pos _ _).symm
          _ = (2 : ℝ) ^ (-(n : ℝ)) := by ring_nf
      have h_mul : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ)) = 1 := by
        rw [← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]; simp
      calc (2 : ℝ) ^ n * (2 * π * ((2 : ℝ) ^ (-(n : ℝ)) - (2 : ℝ) ^ (-(n : ℝ) - 1)))
          = π * ((2 : ℝ) ^ n * (2 * (2 : ℝ) ^ (-(n : ℝ)) - 2 * (2 : ℝ) ^ (-(n : ℝ) - 1))) := by
            ring
        _ = π * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ))) := by rw [h_two_r₂]; ring
        _ = π := by rw [h_mul, mul_one]
    exact hr_alg.ge
  calc π * (N : ℝ) = ∑ _n ∈ Finset.range N, π := by simp [mul_comm]
    _ ≤ ∑ n ∈ Finset.range N, ∫ y in B₁,
          ‖y‖ ^ (-1 : ℝ) * ((2 : ℝ) ^ n * (dyadicShellEucl2 n).indicator 1 y) :=
        Finset.sum_le_sum hshell_ge

/-- **Counterexample to unprojected three-point bilinear Lorentz interpolation on
`EuclideanSpace ℝ (Fin 2)` (`\label{lem:convex-hull-surface}`, `s = 1 < 2`):**
there exist endpoint triples `(p_k, q_k, r_k)` (`(2, 2, 1)`, `(2, 2, 1 / 2)`, `(2, 4, 1)`),
barycentric weights `θ_k = 1 / 3`, target exponents `(p, q, r) = (2, 12 / 5, 3 / 4)` and
`(α₁, α₂, α) = (∞, 1, 1)`, constants `C_k > 0`, and an `ℝ`-bilinear map
`T : (E₂ → ℝ) →ₗ[ℝ] (E₂ → ℝ) →ₗ[ℝ] (E₂ → ℝ)` agreeing with `collinearCounterexampleOp` on all
simple functions and set indicators such that:
1. All standing exponent and barycentric hypotheses of `\label{lem:convex-hull-surface}` hold, and
   both `(p_k, q_k, r_k)` and `(1 / p_k, 1 / q_k, 1 / r_k)` are non-collinear in `ℝ³`;
2. The 2D reciprocal input projection `(1 / p_k, 1 / q_k)` is collinear (`p_k = 2` for all `k`);
3. Both `collinearCounterexampleOp` (together with `eCollinearCounterexampleOp`, satisfying all
   nonnegative countably-subadditive domination hypotheses of
   `exists_eLorentzNorm_bilinear_of_nonneg_subadditive`) and `T` satisfy
   `IsBilinearRestrictedWeakType` at all three endpoints `(p_k, q_k, r_k)`;
4. Yet NO constant `M > 0` bounds `eLorentzNorm (collinearCounterexampleOp f g) r α volume` (or
   `eLorentzNorm (T f g) r α volume`) by `M * ‖f‖_{L^{p, α₁}} * ‖g‖_{L^{q, α₂}}`, already failing
   on finite-measure-supported simple functions (and hence on all a.e.-strongly measurable Lorentz
   inputs). -/
theorem exists_collinear_projection_counterexample_eucl2 :
    ∃ (T : (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ))
      (p_k q_k r_k : Fin 3 → ℝ≥0∞) (p q r : ℝ≥0∞) (θ C_k : Fin 3 → ℝ)
      (α₁ α₂ α : ℝ≥0∞),
      (∀ (f g : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ),
        T f g = collinearCounterexampleOp f g) ∧
      (∀ k, 1 ≤ p_k k ∧ 1 ≤ q_k k ∧ r_k k ≠ 0 ∧ r_k k ≠ ∞) ∧
      1 ≤ p ∧ 1 ≤ q ∧ r ≠ 0 ∧ r ≠ ∞ ∧
      (∀ k, 0 < θ k) ∧ θ 0 + θ 1 + θ 2 = 1 ∧
      (p⁻¹).toReal = ∑ k, θ k * ((p_k k)⁻¹).toReal ∧
      (q⁻¹).toReal = ∑ k, θ k * ((q_k k)⁻¹).toReal ∧
      (r⁻¹).toReal = ∑ k, θ k * ((r_k k)⁻¹).toReal ∧
      α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α ≠ 0 ∧ α⁻¹ = α₁⁻¹ + α₂⁻¹ ∧
      ¬ Collinear ℝ ({((p_k 0).toReal, (q_k 0).toReal, (r_k 0).toReal),
        ((p_k 1).toReal, (q_k 1).toReal, (r_k 1).toReal),
        ((p_k 2).toReal, (q_k 2).toReal, (r_k 2).toReal)} : Set (ℝ × ℝ × ℝ)) ∧
      ¬ Collinear ℝ ({(((p_k 0)⁻¹).toReal, ((q_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal),
        (((p_k 1)⁻¹).toReal, ((q_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal),
        (((p_k 2)⁻¹).toReal, ((q_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal)} : Set (ℝ × ℝ × ℝ)) ∧
      ¬ AreThreePointsNoncollinear2D
        (((p_k 0)⁻¹).toReal, ((q_k 0)⁻¹).toReal)
        (((p_k 1)⁻¹).toReal, ((q_k 1)⁻¹).toReal)
        (((p_k 2)⁻¹).toReal, ((q_k 2)⁻¹).toReal) ∧
      (∀ f g y, ‖collinearCounterexampleOp f g y‖ₑ ≤
        eCollinearCounterexampleOp (fun x ↦ ‖f x‖ₑ) (fun z ↦ ‖g z‖ₑ) y) ∧
      (∀ (u v : ℤ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞),
        (∀ j, Measurable (u j)) → (∀ m, Measurable (v m)) →
        eCollinearCounterexampleOp (fun x ↦ ∑' j, u j x) (fun z ↦ ∑' m, v m z) ≤ᵐ[volume]
          fun y ↦ ∑' j, ∑' m, eCollinearCounterexampleOp (u j) (v m) y) ∧
      (∀ k, IsBilinearRestrictedWeakType volume volume volume
        collinearCounterexampleOp (p_k k) (q_k k) (r_k k) (C_k k)) ∧
      (∀ k, IsBilinearRestrictedWeakType volume volume volume
        (fun f g ↦ T f g) (p_k k) (q_k k) (r_k k) (C_k k)) ∧
      (¬ ∃ M : ℝ, 0 < M ∧ ∀ (f g : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ),
        volume (Function.support (f : EuclideanSpace ℝ (Fin 2) → ℝ)) < ∞ →
        volume (Function.support (g : EuclideanSpace ℝ (Fin 2) → ℝ)) < ∞ →
        eLorentzNorm (T f g) r α volume ≤
          ENNReal.ofReal M * eLorentzNorm f p α₁ volume * eLorentzNorm g q α₂ volume) ∧
      (¬ ∃ M : ℝ, 0 < M ∧ ∀ (f g : EuclideanSpace ℝ (Fin 2) → ℝ),
        AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
        eLorentzNorm (collinearCounterexampleOp f g) r α volume ≤
          ENNReal.ofReal M * eLorentzNorm f p α₁ volume * eLorentzNorm g q α₂ volume) := by
  obtain ⟨T, hT_eq⟩ := exists_bilinearMap_eq_collinearCounterexampleOp
  set p_k : Fin 3 → ℝ≥0∞ := ![2, 2, 2]
  set q_k : Fin 3 → ℝ≥0∞ := ![2, 2, 4]
  set r_k : Fin 3 → ℝ≥0∞ := ![1, (1 : ℝ≥0∞) / 2, 1]
  set p : ℝ≥0∞ := 2
  set q : ℝ≥0∞ := 12 / 5
  set r : ℝ≥0∞ := 3 / 4
  set θ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  obtain ⟨C₀, hC₀⟩ := isBilinearRestrictedWeakType_collinearCounterexampleOp
    (q := 2) (r := 1) (by norm_num) (by simp) one_ne_zero ENNReal.one_ne_top
  obtain ⟨C₁, hC₁⟩ := isBilinearRestrictedWeakType_collinearCounterexampleOp
    (q := 2) (r := (1 : ℝ≥0∞) / 2) (by norm_num) (by simp) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂⟩ := isBilinearRestrictedWeakType_collinearCounterexampleOp
    (q := 4) (r := 1) (by norm_num) (by simp) one_ne_zero ENNReal.one_ne_top
  set C_k : Fin 3 → ℝ := ![C₀, C₁, C₂]
  have hT_sf : ∀ (f g : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ),
      T f g = collinearCounterexampleOp f g := fun f g ↦
    hT_eq f g (integrableOn_simpleFunc_unitBall f).1 (integrableOn_simpleFunc_unitBall g).2
  have hT_ind : ∀ (A B : Set (EuclideanSpace ℝ (Fin 2))),
      MeasurableSet A → MeasurableSet B →
      T (A.indicator 1) (B.indicator 1) =
        collinearCounterexampleOp (A.indicator 1) (B.indicator 1) :=
    fun A B hA hB ↦ by
      let sA : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ :=
        SimpleFunc.piecewise A hA (SimpleFunc.const _ 1) (SimpleFunc.const _ 0)
      let sB : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ :=
        SimpleFunc.piecewise B hB (SimpleFunc.const _ 1) (SimpleFunc.const _ 0)
      have hsA : (sA : EuclideanSpace ℝ (Fin 2) → ℝ) = A.indicator 1 := by
        ext x; by_cases hx : x ∈ A <;> simp [sA, SimpleFunc.piecewise_apply, hx]
      have hsB : (sB : EuclideanSpace ℝ (Fin 2) → ℝ) = B.indicator 1 := by
        ext z; by_cases hz : z ∈ B <;> simp [sB, SimpleFunc.piecewise_apply, hz]
      rw [← hsA, ← hsB]; exact hT_sf sA sB
  have hdom_all := collinearCounterexampleOp_domination_props
  have hCk_rwk : ∀ k, IsBilinearRestrictedWeakType volume volume volume
      collinearCounterexampleOp (p_k k) (q_k k) (r_k k) (C_k k) :=
    fin3_forall hC₀ hC₁ hC₂
  have hT_rwk : ∀ k, IsBilinearRestrictedWeakType volume volume volume
      (fun f g ↦ T f g) (p_k k) (q_k k) (r_k k) (C_k k) := fun k ↦ by
    have hk := hCk_rwk k
    rw [isBilinearRestrictedWeakType_iff] at hk ⊢
    refine ⟨hk.1, fun A B hA hAf hB hBf lam hlam ↦ ?_⟩
    rw [hT_ind A B hA hB]
    exact hk.2 A B hA hAf hB hBf lam hlam
  have hno_sf : ¬ ∃ M : ℝ, 0 < M ∧ ∀ (f g : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ),
      volume (Function.support (f : EuclideanSpace ℝ (Fin 2) → ℝ)) < ∞ →
      volume (Function.support (g : EuclideanSpace ℝ (Fin 2) → ℝ)) < ∞ →
      eLorentzNorm (T f g) r 1 volume ≤
        ENNReal.ofReal M * eLorentzNorm f p ∞ volume * eLorentzNorm g q 1 volume := by
    rintro ⟨M, hM_pos, hM_bd⟩
    set B₁ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    set g₀ : SimpleFunc (EuclideanSpace ℝ (Fin 2)) ℝ :=
      SimpleFunc.piecewise B₁ measurableSet_ball (SimpleFunc.const _ 1) (SimpleFunc.const _ 0)
    have hg₀_coe : (g₀ : EuclideanSpace ℝ (Fin 2) → ℝ) = B₁.indicator 1 := by
      ext z; by_cases hz : z ∈ B₁ <;> simp [g₀, SimpleFunc.piecewise_apply, hz]
    have hB₁_vol : volume B₁ = ENNReal.ofReal π := by
      rw [EuclideanSpace.volume_ball_fin_two]; simp
    have hB₁_fin : volume B₁ < ∞ := by rw [hB₁_vol]; exact ENNReal.ofReal_lt_top
    have hg₀_supp : volume (Function.support (g₀ : EuclideanSpace ℝ (Fin 2) → ℝ)) < ∞ := by
      rw [hg₀_coe]
      have hsub : Function.support (B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆ B₁ := by
        intro z hz
        rw [Function.mem_support] at hz
        by_contra hnot
        exact hz (Set.indicator_of_notMem hnot _)
      exact (measure_mono hsub).trans_lt hB₁_fin
    have hr_val : r.toReal = 3 / 4 := by
      dsimp [r]; rw [ENNReal.toReal_div]; norm_num
    have hq_val : q.toReal = 12 / 5 := by
      dsimp [q]; rw [ENNReal.toReal_div]; norm_num
    have hr0 : r ≠ 0 := by dsimp [r]; norm_num
    have hrtop : r ≠ ∞ := by
      dsimp [r]; exact ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hq0 : q ≠ 0 := by dsimp [q]; norm_num
    have hqtop : q ≠ ∞ := by
      dsimp [q]; exact ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hr_inv : (r⁻¹).toReal = 4 / 3 := by
      rw [ENNReal.toReal_inv, hr_val]; norm_num
    have hq_inv : (q⁻¹).toReal = 5 / 12 := by
      rw [ENNReal.toReal_inv, hq_val]; norm_num
    have hInd₁ : B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) =
        B₁.indicator (fun _ ↦ (1 : ℝ)) := rfl
    have hg₀_norm : eLorentzNorm g₀ q 1 volume =
        ENNReal.ofReal ((12 / 5 : ℝ) * π ^ ((5 : ℝ) / 12)) := by
      rw [hg₀_coe, hInd₁,
        eLorentzNorm_indicator B₁ (1 : ℝ) hq0 hqtop one_ne_zero ENNReal.one_ne_top volume,
        eNorm_one, mul_one, hB₁_vol, ENNReal.toReal_one, div_one, inv_one,
        ENNReal.toReal_one, ENNReal.rpow_one, hq_val, hq_inv,
        ENNReal.ofReal_rpow_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (by positivity)]
    have hIB₁ : ∫ z in B₁, (g₀ : EuclideanSpace ℝ (Fin 2) → ℝ) z = π := by
      rw [hg₀_coe]
      calc ∫ z in B₁, B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) z
          = ∫ z in B₁, (1 : ℝ) := setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
              simp [hz]
        _ = volume.real B₁ := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ = π := by rw [volume_real_ball_fin_two 0 zero_le_one]; norm_num
    set C_out : ℝ := (3 / 4 : ℝ) * π ^ ((4 : ℝ) / 3)
    have hC_out_pos : 0 < C_out := mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _)
    set G_val : ℝ := (12 / 5 : ℝ) * π ^ ((5 : ℝ) / 12)
    have hG_pos : 0 < G_val := mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _)
    obtain ⟨N, hN⟩ := exists_nat_gt (M * √π * G_val / (C_out * π ^ 2))
    have hN_pos_real : (N : ℝ) > M * √π * G_val / (C_out * π ^ 2) := hN
    set fN := dyadicRadialSimpleFunc N
    have hfN_supp : volume (Function.support (fN : EuclideanSpace ℝ (Fin 2) → ℝ)) < ∞ :=
      (measure_mono (support_dyadicRadialSimpleFunc_subset N)).trans_lt hB₁_fin
    have hbound := hM_bd fN g₀ hfN_supp hg₀_supp
    have hfN_norm := eLorentzNorm_dyadicRadialSimpleFunc_le N
    have hIN_ge := integral_norm_inv_dyadicRadialSimpleFunc_ge N
    set I_N : ℝ := ∫ y in B₁, ‖y‖ ^ (-1 : ℝ) * fN y
    have hIN_pos : 0 ≤ I_N := by
      have h0 : 0 ≤ π * (N : ℝ) := mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N)
      exact h0.trans hIN_ge
    have hTfN_eq : (T fN g₀ : EuclideanSpace ℝ (Fin 2) → ℝ) =
        (I_N * π) • B₁.indicator (fun _ ↦ (1 : ℝ)) := by
      rw [hT_sf fN g₀]
      ext x
      simp only [collinearCounterexampleOp_def, Pi.smul_apply, smul_eq_mul]
      change B₁.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x * I_N *
          (∫ z in B₁, (g₀ : EuclideanSpace ℝ (Fin 2) → ℝ) z) =
        (I_N * π) * B₁.indicator (fun _ ↦ (1 : ℝ)) x
      rw [hIB₁, hInd₁]; ring
    have hLHS_eq : eLorentzNorm (T fN g₀) r 1 volume =
        ENNReal.ofReal (I_N * π * C_out) := by
      rw [hTfN_eq, eLorentzNorm_const_smul,
        eLorentzNorm_indicator B₁ (1 : ℝ) hr0 hrtop one_ne_zero ENNReal.one_ne_top volume,
        eNorm_one, mul_one, hB₁_vol, ENNReal.toReal_one, div_one, inv_one,
        ENNReal.toReal_one, ENNReal.rpow_one, hr_val, hr_inv,
        ENNReal.ofReal_rpow_of_pos Real.pi_pos,
        Real.eNorm_eq_ofReal (mul_nonneg hIN_pos Real.pi_pos.le),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg hIN_pos Real.pi_pos.le)]
    have hRHS_le : ENNReal.ofReal M * eLorentzNorm fN p ∞ volume *
        eLorentzNorm g₀ q 1 volume ≤ ENNReal.ofReal (M * √π * G_val) := by
      rw [hg₀_norm]
      refine (mul_le_mul' (mul_le_mul' le_rfl hfN_norm) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_mul hM_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hM_pos.le (Real.sqrt_nonneg _))]
    have hle_real : I_N * π * C_out ≤ M * √π * G_val := by
      have hENN : ENNReal.ofReal (I_N * π * C_out) ≤ ENNReal.ofReal (M * √π * G_val) :=
        hLHS_eq ▸ hbound.trans hRHS_le
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hM_pos.le (Real.sqrt_nonneg _))
        hG_pos.le)).mp hENN
    have hπ2 : 0 < C_out * π ^ 2 := mul_pos hC_out_pos (pow_pos Real.pi_pos 2)
    have hlt : M * √π * G_val < (N : ℝ) * (C_out * π ^ 2) := (div_lt_iff₀ hπ2).mp hN_pos_real
    have hge_lhs : (N : ℝ) * (C_out * π ^ 2) ≤ I_N * π * C_out := by
      calc (N : ℝ) * (C_out * π ^ 2) = (π * (N : ℝ)) * π * C_out := by ring
        _ ≤ I_N * π * C_out :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hIN_ge Real.pi_pos.le)
              hC_out_pos.le
    linarith
  have hp_bary : (p⁻¹).toReal = ∑ k, θ k * ((p_k k)⁻¹).toReal := by
    dsimp [p, p_k, θ]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, ENNReal.toReal_inv]
    norm_num
  have hq_bary : (q⁻¹).toReal = ∑ k, θ k * ((q_k k)⁻¹).toReal := by
    dsimp [q, q_k, θ]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, ENNReal.toReal_inv, ENNReal.toReal_div]
    norm_num
  have hr_bary : (r⁻¹).toReal = ∑ k, θ k * ((r_k k)⁻¹).toReal := by
    dsimp [r, r_k, θ]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, ENNReal.toReal_inv, ENNReal.toReal_div]
    norm_num
  have hnc_3d : ¬ Collinear ℝ ({((p_k 0).toReal, (q_k 0).toReal, (r_k 0).toReal),
      ((p_k 1).toReal, (q_k 1).toReal, (r_k 1).toReal),
      ((p_k 2).toReal, (q_k 2).toReal, (r_k 2).toReal)} : Set (ℝ × ℝ × ℝ)) := by
    refine not_collinear_fin3_prod3 (fun k ↦ ((p_k k).toReal, (q_k k).toReal, (r_k k).toReal)) ?_
    right
    dsimp [q_k, r_k]
    norm_num [ENNReal.toReal_div]
  have hnc_inv_3d : ¬ Collinear ℝ
      ({(((p_k 0)⁻¹).toReal, ((q_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal),
        (((p_k 1)⁻¹).toReal, ((q_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal),
        (((p_k 2)⁻¹).toReal, ((q_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal)} : Set (ℝ × ℝ × ℝ)) := by
    refine not_collinear_fin3_prod3
      (fun k ↦ (((p_k k)⁻¹).toReal, ((q_k k)⁻¹).toReal, ((r_k k)⁻¹).toReal)) ?_
    right
    dsimp [q_k, r_k]
    norm_num [ENNReal.toReal_inv, ENNReal.toReal_div]
  have hcol_pq : ¬ AreThreePointsNoncollinear2D
      (((p_k 0)⁻¹).toReal, ((q_k 0)⁻¹).toReal)
      (((p_k 1)⁻¹).toReal, ((q_k 1)⁻¹).toReal)
      (((p_k 2)⁻¹).toReal, ((q_k 2)⁻¹).toReal) := by
    rw [areThreePointsNoncollinear2D_iff, not_not]
    dsimp [p_k, q_k]
    norm_num [ENNReal.toReal_inv]
  have hno_op : ¬ ∃ M : ℝ, 0 < M ∧ ∀ (f g : EuclideanSpace ℝ (Fin 2) → ℝ),
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (collinearCounterexampleOp f g) r 1 volume ≤
        ENNReal.ofReal M * eLorentzNorm f p ∞ volume * eLorentzNorm g q 1 volume := by
    rintro ⟨M, hM_pos, hM_op⟩
    exact hno_sf ⟨M, hM_pos, fun f g _ _ ↦ by
      rw [hT_sf f g]
      exact hM_op f g f.aestronglyMeasurable g.aestronglyMeasurable⟩
  have hk_bd : ∀ k, 1 ≤ p_k k ∧ 1 ≤ q_k k ∧ r_k k ≠ 0 ∧ r_k k ≠ ∞ := by
    intro k; fin_cases k <;> norm_num [p_k, q_k, r_k, ENNReal.div_ne_top]
  have hq_ge : 1 ≤ q := by
    dsimp [q]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  refine ⟨T, p_k, q_k, r_k, p, q, r, θ, C_k, ∞, 1, 1, hT_sf, hk_bd,
    by norm_num [p], hq_ge, by norm_num [r],
    by dsimp [r]; exact ENNReal.div_ne_top (by norm_num) (by norm_num),
    fun _ ↦ by norm_num [θ], by norm_num [θ], hp_bary, hq_bary, hr_bary,
    ENNReal.top_ne_zero, one_ne_zero, one_ne_zero, by simp,
    hnc_3d, hnc_inv_3d, hcol_pq, hdom_all.1, hdom_all.2.2.2.2.2.2, hCk_rwk, hT_rwk, hno_sf, hno_op⟩

end CollinearProjectionCounterexample

end Papers.arxiv_2603_15962
