module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Dell'Accio, F. Di Tommaso, R. Lammirato,
   F. Larosa, "Scattered data interpolation on the torus by compactly supported multinode
   Shepard operators", arXiv:2609.02259, https://arxiv.org/abs/2609.02259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_02259/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2609_02259.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric Structure, Local Equivalence, Coverage, and CSMS Reproduction

This module proves the metric, differential, coverage, and polynomial-reproduction results for
the global and compactly supported multinode Shepard (CSMS) operators on the embedded torus
$\mathcal{T}_{R,r} \subset \mathbb{R}^3$.

## Main declarations

* `Papers.arxiv_2609_02259.periodicDist_periodicQuot_eq_min`: minimum over integer shifts
  $(2\pi\mathbb{Z})^2$ realizing the flat periodic distance.
* `Papers.arxiv_2609_02259.norm_torusParamRaw_sub_sq`: exact toroidal chord-distance identity.
* `Papers.arxiv_2609_02259.contDiff_torusParamRaw`,
  `Papers.arxiv_2609_02259.norm_fderiv_torusParamRaw_bounds`,
  `Papers.arxiv_2609_02259.finrank_range_fderiv_torusParamRaw`: smoothness, two-sided Jacobian
  bounds, and rank-$2$ regularity of $\Phi_{\mathrm{raw}}$.
* `Papers.arxiv_2609_02259.exists_nhds_periodicDist_equiv_ambientDist`,
  `Papers.arxiv_2609_02259.shortcut_example_periodicDist_vs_ambientDist`: local equivalence of
  $d_{\mathrm{per}}$ and $d_E \circ \Phi$ and the global shortcut effect.
* `Papers.arxiv_2609_02259.globalShepardWeight_nonneg`,
  `Papers.arxiv_2609_02259.sum_globalShepardWeight_eq_one`,
  `Papers.arxiv_2609_02259.globalShepardOp_of_mem`,
  `Papers.arxiv_2609_02259.globalShepardOp_reproduce_poly`: nonnegativity, partition of unity,
  interpolation, and polynomial reproduction of the global multinode Shepard operator.
* `Papers.arxiv_2609_02259.csmsUnnormWeight_nonneg`,
  `Papers.arxiv_2609_02259.csmsUnnormWeight_pos_iff`,
  `Papers.arxiv_2609_02259.mem_interior_torusStencilSupport_of_forall_lt`,
  `Papers.arxiv_2609_02259.mem_interior_torusStencilSupport_iff_forall_lt`,
  `Papers.arxiv_2609_02259.ambientDist_lt_of_mem_torusActiveStencils`: positivity and interior
  support characterization for compact multinode weights.
* `Papers.arxiv_2609_02259.torusActiveStencils_nonempty_of_coverage`,
  `Papers.arxiv_2609_02259.csmsDenom_pos_of_coverage`,
  `Papers.arxiv_2609_02259.csmsWeight_nonneg`,
  `Papers.arxiv_2609_02259.sum_csmsWeight_active_eq_one`,
  `Papers.arxiv_2609_02259.sum_csmsWeight_univ_eq_one`,
  `Papers.arxiv_2609_02259.csmsOperator_reproduce_poly`,
  `Papers.arxiv_2609_02259.csmsOperator_reproduce_poly_of_coverage`: stencil coverage, positive
  weight denominator, partition of unity, and exact polynomial reproduction for the CSMS operator.

## Source correspondence

* `paper.tex` (`arXiv:2609.02259`):
  `\label{sec:multinode-framework}`, `\label{lem:coverage}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02259

open Set Function
open scoped BigOperators Topology

/-! ### 1. Flat Periodic Distance, Chord Trigonometry, Regularity, and Local Equivalence -/

/-- Representative shift realization for `periodicDist (periodicQuot u) (periodicQuot v)` with
each shifted coordinate bounded in absolute value by `π`. -/
theorem exists_periodicShift_norm_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ∃ k₀ : Fin 2 → ℤ,
      (∀ i : Fin 2, |(u i - v i) + (k₀ i : ℝ) * (2 * Real.pi)| ≤ Real.pi) ∧
      periodicDist (periodicQuot u) (periodicQuot v) =
        ‖u - v + WithLp.toLp 2 (fun i ↦ (k₀ i : ℝ) * (2 * Real.pi))‖ ∧
      ∀ k : Fin 2 → ℤ,
        periodicDist (periodicQuot u) (periodicQuot v) ≤
          ‖u - v + WithLp.toLp 2 (fun i ↦ (k i : ℝ) * (2 * Real.pi))‖ := by
  have h2π : 0 < 2 * Real.pi := Real.two_pi_pos
  let k₀ : Fin 2 → ℤ := fun i ↦ -round ((2 * Real.pi)⁻¹ * (u i - v i))
  have hshift (i : Fin 2) (m : ℤ) :
      (u i - v i) + (m : ℝ) * (2 * Real.pi) =
        (2 * Real.pi) * ((2 * Real.pi)⁻¹ * (u i - v i) - ((-m : ℤ) : ℝ)) := by
    simp only [Int.cast_neg]
    field_simp [h2π.ne']
    ring
  have hcoord_eq (i : Fin 2) :
      dist ((periodicQuot u) i) ((periodicQuot v) i) =
        |(u i - v i) + (k₀ i : ℝ) * (2 * Real.pi)| := by
    rw [periodicQuot_apply, periodicQuot_apply, dist_eq_norm, ← QuotientAddGroup.mk_sub,
      AddCircle.norm_eq]
    simp only [k₀, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  have hcoord_bound (i : Fin 2) :
      |(u i - v i) + (k₀ i : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
    have hmul : (u i - v i) + (k₀ i : ℝ) * (2 * Real.pi) =
        (2 * Real.pi) * ((2 * Real.pi)⁻¹ * (u i - v i) -
          (round ((2 * Real.pi)⁻¹ * (u i - v i)) : ℝ)) := by
      simpa [k₀, neg_neg] using hshift i (k₀ i)
    rw [hmul, abs_mul, abs_of_pos h2π]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round ((2 * Real.pi)⁻¹ * (u i - v i))) h2π.le]
  have hcoord_le (k : Fin 2 → ℤ) (i : Fin 2) :
      dist ((periodicQuot u) i) ((periodicQuot v) i) ≤
        |(u i - v i) + (k i : ℝ) * (2 * Real.pi)| := by
    rw [hcoord_eq]
    have hmul0 : (u i - v i) + (k₀ i : ℝ) * (2 * Real.pi) =
        (2 * Real.pi) * ((2 * Real.pi)⁻¹ * (u i - v i) -
          (round ((2 * Real.pi)⁻¹ * (u i - v i)) : ℝ)) := by
      simpa [k₀, neg_neg] using hshift i (k₀ i)
    calc |(u i - v i) + (k₀ i : ℝ) * (2 * Real.pi)|
        = (2 * Real.pi) * |(2 * Real.pi)⁻¹ * (u i - v i) -
            (round ((2 * Real.pi)⁻¹ * (u i - v i)) : ℝ)| := by
          rw [hmul0, abs_mul, abs_of_pos h2π]
      _ ≤ (2 * Real.pi) * |(2 * Real.pi)⁻¹ * (u i - v i) - ((-k i : ℤ) : ℝ)| :=
          mul_le_mul_of_nonneg_left (round_le ((2 * Real.pi)⁻¹ * (u i - v i)) (-k i)) h2π.le
      _ = |(u i - v i) + (k i : ℝ) * (2 * Real.pi)| := by
          rw [hshift i (k i), abs_mul, abs_of_pos h2π]
  refine ⟨k₀, hcoord_bound, ?_, fun k ↦ ?_⟩
  · rw [periodicDist_def, PiLp.dist_eq_of_L2, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoord_eq]
    simp [Real.norm_eq_abs, sq_abs]
  · rw [periodicDist_def, PiLp.dist_eq_of_L2, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hsq := pow_le_pow_left₀ dist_nonneg (hcoord_le k i) 2
    simpa [Real.norm_eq_abs, sq_abs] using hsq

/-- Representative minimum formula for the flat periodic distance `periodicDist` on
`PeriodicTorus`. -/
theorem periodicDist_periodicQuot_eq_min (u v : EuclideanSpace ℝ (Fin 2)) :
    ∃ k₀ : Fin 2 → ℤ,
      periodicDist (periodicQuot u) (periodicQuot v) =
        ‖u - v + WithLp.toLp 2 (fun i ↦ (k₀ i : ℝ) * (2 * Real.pi))‖ ∧
      ∀ k : Fin 2 → ℤ,
        periodicDist (periodicQuot u) (periodicQuot v) ≤
          ‖u - v + WithLp.toLp 2 (fun i ↦ (k i : ℝ) * (2 * Real.pi))‖ := by
  obtain ⟨k₀, -, heq, hmin⟩ := exists_periodicShift_norm_eq u v
  exact ⟨k₀, heq, hmin⟩

/-- Exact toroidal chord-distance identity expressing
`‖torusParamRaw R r u - torusParamRaw R r v‖ ^ 2` via half-angle sines. -/
theorem norm_torusParamRaw_sub_sq (R r : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖torusParamRaw R r u - torusParamRaw R r v‖ ^ 2 =
      4 * r ^ 2 * Real.sin ((u 0 - v 0) / 2) ^ 2 +
        4 * (R + r * Real.cos (u 0)) * (R + r * Real.cos (v 0)) *
          Real.sin ((u 1 - v 1) / 2) ^ 2 := by
  have hsin0 : 2 * Real.sin ((u 0 - v 0) / 2) ^ 2 = 1 - Real.cos (u 0 - v 0) := by
    have h := Real.sin_sq_eq_half_sub ((u 0 - v 0) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith
  have hsin1 : 2 * Real.sin ((u 1 - v 1) / 2) ^ 2 = 1 - Real.cos (u 1 - v 1) := by
    have h := Real.sin_sq_eq_half_sub ((u 1 - v 1) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith
  have hc0u : Real.cos (u 0) ^ 2 + Real.sin (u 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc0v : Real.cos (v 0) ^ 2 + Real.sin (v 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc1u : Real.cos (u 1) ^ 2 + Real.sin (u 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc1v : Real.cos (v 1) ^ 2 + Real.sin (v 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, torusParamRaw_apply_zero,
    torusParamRaw_apply_one, torusParamRaw_apply_two]
  rw [show 4 * r ^ 2 * Real.sin ((u 0 - v 0) / 2) ^ 2 =
      2 * r ^ 2 * (2 * Real.sin ((u 0 - v 0) / 2) ^ 2) by ring,
    show 4 * (R + r * Real.cos (u 0)) * (R + r * Real.cos (v 0)) *
        Real.sin ((u 1 - v 1) / 2) ^ 2 =
      2 * (R + r * Real.cos (u 0)) * (R + r * Real.cos (v 0)) *
        (2 * Real.sin ((u 1 - v 1) / 2) ^ 2) by ring,
    hsin0, hsin1, Real.cos_sub, Real.cos_sub]
  linear_combination
    (R + r * Real.cos (u 0)) ^ 2 * hc1u + (R + r * Real.cos (v 0)) ^ 2 * hc1v +
      r ^ 2 * hc0u + r ^ 2 * hc0v

private lemma torusParamRaw_eq_comp (R r : ℝ) :
    torusParamRaw R r =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap ∘
        fun u i ↦ match i with
          | 0 => (R + r * Real.cos (u 0)) * Real.cos (u 1)
          | 1 => (R + r * Real.cos (u 0)) * Real.sin (u 1)
          | 2 => r * Real.sin (u 0) := by
  ext u i
  fin_cases i <;>
    simp [torusParamRaw_apply_zero, torusParamRaw_apply_one, torusParamRaw_apply_two,
      PiLp.coe_symm_continuousLinearEquiv]

/-- Smoothness (`ContDiff ℝ ⊤`) of the raw toroidal parametrization `torusParamRaw R r`. -/
theorem contDiff_torusParamRaw (R r : ℝ) : ContDiff ℝ ⊤ (torusParamRaw R r) := by
  rw [torusParamRaw_eq_comp]
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  have h0 : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  fin_cases i
  · exact (contDiff_const.add (contDiff_const.mul h0.cos)).mul h1.cos
  · exact (contDiff_const.add (contDiff_const.mul h0.cos)).mul h1.sin
  · exact contDiff_const.mul h0.sin

private noncomputable def torusJacobian (R r : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      match i with
      | 0 =>
        (-r * Real.sin (ξ 0) * Real.cos (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (-(R + r * Real.cos (ξ 0)) * Real.sin (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1
      | 1 =>
        (-r * Real.sin (ξ 0) * Real.sin (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          ((R + r * Real.cos (ξ 0)) * Real.cos (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1
      | 2 => (r * Real.cos (ξ 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0)

private lemma hasFDerivAt_torusParamRaw (R r : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (torusParamRaw R r) (torusJacobian R r ξ) ξ := by
  rw [torusParamRaw_eq_comp]
  refine ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt).comp ξ ?_
  rw [hasFDerivAt_pi]
  intro i
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := ξ)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := ξ)
  have hrad : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ R + r * Real.cos (u 0))
      ((-r * Real.sin (ξ 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0) ξ :=
    ((hp0.cos.const_mul r).const_add R).congr_fderiv (by ext v; simp; ring)
  fin_cases i
  · exact (hrad.mul hp1.cos).congr_fderiv (by ext v; simp; ring)
  · exact (hrad.mul hp1.sin).congr_fderiv (by ext v; simp; ring)
  · exact (hp0.sin.const_mul r).congr_fderiv (by ext v; simp; ring)

/-- Explicit evaluation of `fderiv ℝ (torusParamRaw R r) ξ v`. -/
theorem fderiv_torusParamRaw_apply (R r : ℝ) (ξ v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (torusParamRaw R r) ξ v =
      WithLp.toLp 2
        ![(-r * Real.sin (ξ 0) * Real.cos (ξ 1)) * v 0 +
            (-(R + r * Real.cos (ξ 0)) * Real.sin (ξ 1)) * v 1,
          (-r * Real.sin (ξ 0) * Real.sin (ξ 1)) * v 0 +
            ((R + r * Real.cos (ξ 0)) * Real.cos (ξ 1)) * v 1,
          (r * Real.cos (ξ 0)) * v 0] := by
  rw [(hasFDerivAt_torusParamRaw R r ξ).fderiv]
  ext i
  fin_cases i <;> simp [torusJacobian]

/-- Orthogonality identity for `‖fderiv ℝ (torusParamRaw R r) ξ v‖ ^ 2`. -/
theorem norm_fderiv_torusParamRaw_sq (R r : ℝ) (ξ v : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (torusParamRaw R r) ξ v‖ ^ 2 =
      r ^ 2 * v 0 ^ 2 + (R + r * Real.cos (ξ 0)) ^ 2 * v 1 ^ 2 := by
  rw [fderiv_torusParamRaw_apply, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hc0 : Real.cos (ξ 0) ^ 2 + Real.sin (ξ 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc1 : Real.cos (ξ 1) ^ 2 + Real.sin (ξ 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  linear_combination
    (r ^ 2 * v 0 ^ 2 * Real.sin (ξ 0) ^ 2 +
      (R + r * Real.cos (ξ 0)) ^ 2 * v 1 ^ 2) * hc1 + r ^ 2 * v 0 ^ 2 * hc0

/-- Two-sided bounds on `fderiv ℝ (torusParamRaw R r) ξ` for `0 < r < R`. -/
theorem norm_fderiv_torusParamRaw_bounds {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (ξ v : EuclideanSpace ℝ (Fin 2)) :
    min r (R - r) * ‖v‖ ≤ ‖fderiv ℝ (torusParamRaw R r) ξ v‖ ∧
      ‖fderiv ℝ (torusParamRaw R r) ξ v‖ ≤ max r (R + r) * ‖v‖ := by
  have hrad_lo : R - r ≤ R + r * Real.cos (ξ 0) := by nlinarith [Real.neg_one_le_cos (ξ 0)]
  have hrad_hi : R + r * Real.cos (ξ 0) ≤ R + r := by nlinarith [Real.cos_le_one (ξ 0)]
  have hmin_pos : 0 < min r (R - r) := lt_min hr (sub_pos.mpr hRr)
  have hmax_pos : 0 < max r (R + r) := lt_max_of_lt_left hr
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq := norm_fderiv_torusParamRaw_sq R r ξ v
  have hmin_sq : min r (R - r) ^ 2 ≤ r ^ 2 ∧ min r (R - r) ^ 2 ≤ (R + r * Real.cos (ξ 0)) ^ 2 :=
    ⟨pow_le_pow_left₀ hmin_pos.le (min_le_left _ _) 2,
      pow_le_pow_left₀ hmin_pos.le ((min_le_right _ _).trans hrad_lo) 2⟩
  have hmax_sq : r ^ 2 ≤ max r (R + r) ^ 2 ∧ (R + r * Real.cos (ξ 0)) ^ 2 ≤ max r (R + r) ^ 2 :=
    ⟨pow_le_pow_left₀ hr.le (le_max_left _ _) 2,
      pow_le_pow_left₀ (by linarith) (hrad_hi.trans (le_max_right _ _)) 2⟩
  have hlo_sq : (min r (R - r) * ‖v‖) ^ 2 ≤ ‖fderiv ℝ (torusParamRaw R r) ξ v‖ ^ 2 := by
    rw [mul_pow, hv_sq, hsq]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hhi_sq : ‖fderiv ℝ (torusParamRaw R r) ξ v‖ ^ 2 ≤ (max r (R + r) * ‖v‖) ^ 2 := by
    rw [mul_pow, hv_sq, hsq]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact ⟨le_of_sq_le_sq hlo_sq (norm_nonneg _),
    le_of_sq_le_sq hhi_sq (mul_nonneg hmax_pos.le (norm_nonneg _))⟩

/-- Injectivity of `fderiv ℝ (torusParamRaw R r) ξ` for `0 < r < R`. -/
theorem injective_fderiv_torusParamRaw {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fderiv ℝ (torusParamRaw R r) ξ) := by
  intro v w hvw
  have hzero : fderiv ℝ (torusParamRaw R r) ξ (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  have hbd := (norm_fderiv_torusParamRaw_bounds hRr hr ξ (v - w)).1
  rw [hzero, norm_zero] at hbd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right hbd (lt_min hr (sub_pos.mpr hRr))))

/-- Full rank-2 regularity of `fderiv ℝ (torusParamRaw R r) ξ` for `0 < r < R`. -/
theorem finrank_range_fderiv_torusParamRaw {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (torusParamRaw R r) ξ).toLinearMap) = 2 := by
  rw [LinearMap.finrank_range_of_inj (injective_fderiv_torusParamRaw hRr hr ξ),
    finrank_euclideanSpace_fin]

private lemma norm_torusParamRaw_sub_equiv_of_abs_le {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (u v : EuclideanSpace ℝ (Fin 2)) (hb : ∀ i : Fin 2, |u i - v i| ≤ Real.pi) :
    (2 / Real.pi) * min r (R - r) * ‖u - v‖ ≤ ‖torusParamRaw R r u - torusParamRaw R r v‖ ∧
      ‖torusParamRaw R r u - torusParamRaw R r v‖ ≤ max r (R + r) * ‖u - v‖ := by
  have hhalf (i : Fin 2) : |(u i - v i) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hb i) two_pos.le
  have hsin_lo (i : Fin 2) :
      (2 / Real.pi) ^ 2 * ((u i - v i) / 2) ^ 2 ≤ Real.sin ((u i - v i) / 2) ^ 2 := by
    simpa [mul_pow, sq_abs] using
      pow_le_pow_left₀ (by positivity) (Real.mul_abs_le_abs_sin (hhalf i)) 2
  have hrad_u : R - r ≤ R + r * Real.cos (u 0) ∧ R + r * Real.cos (u 0) ≤ R + r :=
    ⟨by nlinarith [Real.neg_one_le_cos (u 0)], by nlinarith [Real.cos_le_one (u 0)]⟩
  have hrad_v : R - r ≤ R + r * Real.cos (v 0) ∧ R + r * Real.cos (v 0) ≤ R + r :=
    ⟨by nlinarith [Real.neg_one_le_cos (v 0)], by nlinarith [Real.cos_le_one (v 0)]⟩
  have hRr_pos : 0 < R - r := sub_pos.mpr hRr
  have hprod_lo : (R - r) ^ 2 ≤ (R + r * Real.cos (u 0)) * (R + r * Real.cos (v 0)) := by
    nlinarith [hrad_u.1, hrad_v.1]
  have hprod_hi : (R + r * Real.cos (u 0)) * (R + r * Real.cos (v 0)) ≤ (R + r) ^ 2 := by
    nlinarith [hrad_u.1, hrad_v.1, hrad_u.2, hrad_v.2]
  have huv_sq : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hmin_pos : 0 < min r (R - r) := lt_min hr hRr_pos
  have hmax_pos : 0 < max r (R + r) := lt_max_of_lt_left hr
  have hmin_sq : min r (R - r) ^ 2 ≤ r ^ 2 ∧ min r (R - r) ^ 2 ≤ (R - r) ^ 2 :=
    ⟨pow_le_pow_left₀ hmin_pos.le (min_le_left _ _) 2,
      pow_le_pow_left₀ hmin_pos.le (min_le_right _ _) 2⟩
  have hmax_sq : r ^ 2 ≤ max r (R + r) ^ 2 ∧ (R + r) ^ 2 ≤ max r (R + r) ^ 2 :=
    ⟨pow_le_pow_left₀ hr.le (le_max_left _ _) 2,
      pow_le_pow_left₀ (by linarith) (le_max_right _ _) 2⟩
  have hchord := norm_torusParamRaw_sub_sq R r u v
  have hlo_sq : ((2 / Real.pi) * min r (R - r) * ‖u - v‖) ^ 2 ≤
      ‖torusParamRaw R r u - torusParamRaw R r v‖ ^ 2 := by
    rw [hchord, mul_pow, mul_pow, huv_sq]
    have ht0 : (2 / Real.pi) ^ 2 * min r (R - r) ^ 2 * (u 0 - v 0) ^ 2 ≤
        4 * r ^ 2 * Real.sin ((u 0 - v 0) / 2) ^ 2 := by
      have h := mul_le_mul hmin_sq.1
        (mul_le_mul_of_nonneg_left (hsin_lo 0) (by norm_num : (0 : ℝ) ≤ 4))
        (by positivity) (by positivity)
      linarith
    have ht1 : (2 / Real.pi) ^ 2 * min r (R - r) ^ 2 * (u 1 - v 1) ^ 2 ≤
        4 * (R + r * Real.cos (u 0)) * (R + r * Real.cos (v 0)) *
          Real.sin ((u 1 - v 1) / 2) ^ 2 := by
      have h := mul_le_mul (hmin_sq.2.trans hprod_lo)
        (mul_le_mul_of_nonneg_left (hsin_lo 1) (by norm_num : (0 : ℝ) ≤ 4))
        (by positivity) (mul_nonneg (by linarith [hrad_u.1]) (by linarith [hrad_v.1]))
      linarith
    linarith
  have hhi_sq : ‖torusParamRaw R r u - torusParamRaw R r v‖ ^ 2 ≤
      (max r (R + r) * ‖u - v‖) ^ 2 := by
    rw [hchord, mul_pow, huv_sq]
    have h0 : 4 * r ^ 2 * Real.sin ((u 0 - v 0) / 2) ^ 2 ≤
        max r (R + r) ^ 2 * (u 0 - v 0) ^ 2 := by
      have hs := mul_le_mul_of_nonneg_left (Real.sin_sq_le_sq (x := (u 0 - v 0) / 2))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg r))
      have hm := mul_le_mul_of_nonneg_right hmax_sq.1 (sq_nonneg (u 0 - v 0))
      linarith
    have h1 : 4 * (R + r * Real.cos (u 0)) * (R + r * Real.cos (v 0)) *
          Real.sin ((u 1 - v 1) / 2) ^ 2 ≤
        max r (R + r) ^ 2 * (u 1 - v 1) ^ 2 := by
      have hrad_u_nn : 0 ≤ R + r * Real.cos (u 0) := by linarith [hrad_u.1]
      have hrad_v_nn : 0 ≤ R + r * Real.cos (v 0) := by linarith [hrad_v.1]
      have hs := mul_le_mul_of_nonneg_left (Real.sin_sq_le_sq (x := (u 1 - v 1) / 2))
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hrad_u_nn) hrad_v_nn)
      have hm := mul_le_mul_of_nonneg_right (hprod_hi.trans hmax_sq.2) (sq_nonneg (u 1 - v 1))
      linarith
    linarith
  exact ⟨le_of_sq_le_sq hlo_sq (norm_nonneg _),
    le_of_sq_le_sq hhi_sq (mul_nonneg hmax_pos.le (norm_nonneg _))⟩

/-- Global bi-Lipschitz equivalence between `periodicDist` and `ambientDist ∘ torusParam`. -/
theorem periodicDist_equiv_ambientDist_global {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (p q : PeriodicTorus) :
    (2 / Real.pi) * min r (R - r) * periodicDist p q ≤
      ambientDist (torusParam hRr.le hr.le p) (torusParam hRr.le hr.le q) ∧
    ambientDist (torusParam hRr.le hr.le p) (torusParam hRr.le hr.le q) ≤
      max r (R + r) * periodicDist p q := by
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), periodicQuot u = p := by
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (p 0)
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (p 1)
    exact ⟨WithLp.toLp 2 ![θ, φ], by ext i; fin_cases i <;> simpa [periodicQuot_apply]⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), periodicQuot v = q := by
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (q 0)
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (q 1)
    exact ⟨WithLp.toLp 2 ![θ, φ], by ext i; fin_cases i <;> simpa [periodicQuot_apply]⟩
  subst hu hv
  obtain ⟨k₀, hbound, hper, -⟩ := exists_periodicShift_norm_eq u v
  let u' : EuclideanSpace ℝ (Fin 2) := u + WithLp.toLp 2 (fun i ↦ (k₀ i : ℝ) * (2 * Real.pi))
  have hu'_quot : periodicQuot u' = periodicQuot u := by
    ext i
    simp only [periodicQuot_apply, PiLp.add_apply, u']
    rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mpr ⟨k₀ i, zsmul_eq_mul _ _⟩,
      add_zero]
  have hper' : periodicDist (periodicQuot u) (periodicQuot v) = ‖u' - v‖ := by
    rw [hper]
    congr 1
    ext i
    simp [u', add_sub_right_comm]
  have hamb : ambientDist (torusParam hRr.le hr.le (periodicQuot u))
      (torusParam hRr.le hr.le (periodicQuot v)) =
      ‖torusParamRaw R r u' - torusParamRaw R r v‖ := by
    rw [← hu'_quot, ambientDist_eq_norm_sub, coe_torusParam_periodicQuot,
      coe_torusParam_periodicQuot]
  have hb : ∀ i : Fin 2, |u' i - v i| ≤ Real.pi := fun i ↦ by
    simpa [u', add_sub_right_comm] using hbound i
  rw [hper', hamb]
  exact norm_torusParamRaw_sub_equiv_of_abs_le hRr hr u' v hb

/-- Local equivalence between `periodicDist` and `ambientDist ∘ torusParam` around every point of
`PeriodicTorus`. -/
theorem exists_nhds_periodicDist_equiv_ambientDist {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    (p : PeriodicTorus) :
    ∃ U : Set PeriodicTorus, IsOpen U ∧ p ∈ U ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ q ∈ U,
      c₁ * periodicDist p q ≤
        ambientDist (torusParam hRr.le hr.le p) (torusParam hRr.le hr.le q) ∧
      ambientDist (torusParam hRr.le hr.le p) (torusParam hRr.le hr.le q) ≤
        c₂ * periodicDist p q :=
  ⟨Metric.ball p 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
    (2 / Real.pi) * min r (R - r),
    mul_pos (div_pos two_pos Real.pi_pos) (lt_min hr (sub_pos.mpr hRr)),
    max r (R + r), lt_max_of_lt_left hr, fun q _ ↦
      periodicDist_equiv_ambientDist_global hRr hr p q⟩

/-- Shortcut effect witness: `periodicQuot 0` and `periodicQuot ![π, 0]` have periodic distance `π`
and ambient Euclidean distance `2 * r`. -/
theorem shortcut_example_periodicDist_vs_ambientDist {R r : ℝ} (hRr : r < R) (hr : 0 < r) :
    let p : PeriodicTorus := periodicQuot 0
    let q : PeriodicTorus := periodicQuot (WithLp.toLp 2 ![Real.pi, 0])
    periodicDist p q = Real.pi ∧
      ambientDist (torusParam hRr.le hr.le p) (torusParam hRr.le hr.le q) = 2 * r := by
  intro p q
  constructor
  · have h0 : dist (p 0) (q 0) = Real.pi := by
      have hp0 : p 0 = (0 : AddCircle (2 * Real.pi)) := by simp [p, periodicQuot_apply]
      have hq0 : q 0 = (Real.pi : AddCircle (2 * Real.pi)) := by simp [q, periodicQuot_apply]
      rw [hp0, hq0, dist_eq_norm, zero_sub, norm_neg,
        (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr]
      · exact abs_of_pos Real.pi_pos
      · rw [abs_of_pos Real.pi_pos, abs_of_pos Real.two_pi_pos]
        linarith
    have h1 : dist (p 1) (q 1) = 0 := by
      have hp1 : p 1 = (0 : AddCircle (2 * Real.pi)) := by simp [p, periodicQuot_apply]
      have hq1 : q 1 = (0 : AddCircle (2 * Real.pi)) := by simp [q, periodicQuot_apply]
      simp [hp1, hq1]
    rw [periodicDist_def, PiLp.dist_eq_of_L2, Fin.sum_univ_two, h0, h1]
    simp [Real.sqrt_sq Real.pi_pos.le]
  · rw [ambientDist_eq_norm_sub, coe_torusParam_periodicQuot, coe_torusParam_periodicQuot,
      EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, torusParamRaw_apply_zero, torusParamRaw_apply_one,
      torusParamRaw_apply_two, PiLp.zero_apply, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi, Real.sin_pi,
      mul_neg, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.norm_eq_abs, sq_abs]
    have hsq : ((R + r) - (R + -r)) ^ 2 = (2 * r) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (mul_pos two_pos hr).le]

/-! ### 2. Global Multinode Shepard Properties -/

/-- Nonnegativity of `globalShepardWeight` whenever distance values from `x` are nonnegative. -/
theorem globalShepardWeight_nonneg {R r : ℝ} {κ : Type*} [Fintype κ]
    {distFn : Torus R r → Torus R r → ℝ} {σ : κ → Finset (Torus R r)} {μ : ℝ} {j : κ}
    {x : Torus R r} (hdist : ∀ y, 0 ≤ distFn x y) :
    0 ≤ globalShepardWeight distFn σ μ j x := by
  rw [globalShepardWeight_def, multinodeDistProd_def]
  refine div_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun y _ ↦ hdist y) (-μ)) ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [multinodeDistProd_def]
  exact Real.rpow_nonneg (Finset.prod_nonneg fun y _ ↦ hdist y) (-μ)

/-- Partition-of-unity identity for `globalShepardWeight` off `X`. -/
theorem sum_globalShepardWeight_eq_one {R r : ℝ} {κ : Type*} [Fintype κ] [Nonempty κ]
    {distFn : Torus R r → Torus R r → ℝ} {X : Finset (Torus R r)} {σ : κ → Finset (Torus R r)}
    (μ : ℝ) (hdist : ∀ a b : Torus R r, a ≠ b → 0 < distFn a b)
    (hsub : ∀ j : κ, σ j ⊆ X) {x : Torus R r} (hx : x ∉ X) :
    ∑ j : κ, globalShepardWeight distFn σ μ j x = 1 := by
  have hterm_pos : ∀ k : κ, 0 < (multinodeDistProd distFn (σ k) x) ^ (-μ) := fun k ↦ by
    rw [multinodeDistProd_def]
    refine Real.rpow_pos_of_pos (Finset.prod_pos fun y hy ↦ hdist x y ?_) (-μ)
    exact (ne_of_mem_of_not_mem (hsub k hy) hx).symm
  have hden_pos : 0 < ∑ k : κ, (multinodeDistProd distFn (σ k) x) ^ (-μ) :=
    Finset.sum_pos (fun k _ ↦ hterm_pos k) Finset.univ_nonempty
  simp_rw [globalShepardWeight_def, ← Finset.sum_div]
  exact div_self hden_pos.ne'

/-- Nodal interpolation property of `globalShepardOp` at points `x ∈ X`. -/
theorem globalShepardOp_of_mem {R r : ℝ} {κ : Type*} [Fintype κ]
    (distFn : Torus R r → Torus R r → ℝ) (d : ℕ) {X : Finset (Torus R r)}
    (σ : κ → Finset (Torus R r)) (μ : ℝ) (f : Torus R r → ℝ) {x : Torus R r} (hx : x ∈ X) :
    globalShepardOp distFn d X σ μ f x = f x := by
  classical simp [globalShepardOp_def, hx]

/-- Exact polynomial reproduction of `torusPolySpace R r d` by `globalShepardOp`. -/
theorem globalShepardOp_reproduce_poly {R r : ℝ} {κ : Type*} [Fintype κ] [Nonempty κ]
    {distFn : Torus R r → Torus R r → ℝ} {d : ℕ} {X : Finset (Torus R r)}
    {σ : κ → Finset (Torus R r)} {μ : ℝ}
    (hdist : ∀ a b : Torus R r, a ≠ b → 0 < distFn a b)
    (hsub : ∀ j : κ, σ j ⊆ X) (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j))
    {p : Torus R r → ℝ} (hp : p ∈ torusPolySpace R r d) :
    globalShepardOp distFn d X σ μ p = p := by
  ext x
  by_cases hx : x ∈ X
  · exact globalShepardOp_of_mem distFn d σ μ p hx
  · classical
    simp only [globalShepardOp_def, hx, ↓reduceIte]
    have hloc (j : κ) : localTorusInterp R r d (σ j) p x = p x := by
      rw [localTorusInterp_eq_self_of_mem (huni j) hp]
    simp_rw [hloc, ← Finset.sum_mul, sum_globalShepardWeight_eq_one μ hdist hsub hx, one_mul]

/-! ### 3. Compactly Supported Multinode Weights and Support Interior -/

/-- Nonnegativity of `csmsUnnormWeight`. -/
theorem csmsUnnormWeight_nonneg {R r : ℝ} (σ : Finset (Torus R r)) (Rj μ : ℝ)
    (x : Torus R r) : 0 ≤ csmsUnnormWeight σ Rj μ x := by
  rw [csmsUnnormWeight_def]
  exact Finset.prod_nonneg fun y _ ↦ Real.rpow_nonneg (le_max_right _ _) μ

/-- Positivity characterization of `csmsUnnormWeight` off stencil nodes for `0 < Rj` and `0 < μ`. -/
theorem csmsUnnormWeight_pos_iff {R r : ℝ} {σ : Finset (Torus R r)} {Rj μ : ℝ}
    {x : Torus R r} (hx : x ∉ σ) (hR : 0 < Rj) (hμ : 0 < μ) :
    0 < csmsUnnormWeight σ Rj μ x ↔ ∀ y ∈ σ, ambientDist x y < Rj := by
  rw [csmsUnnormWeight_def]
  constructor
  · intro hpos y hy
    have hfac_pos : 0 < (max ((ambientDist x y)⁻¹ - Rj⁻¹) 0) ^ μ := by
      by_contra hle
      have h0 : (max ((ambientDist x y)⁻¹ - Rj⁻¹) 0) ^ μ = 0 :=
        le_antisymm (not_lt.mp hle) (Real.rpow_nonneg (le_max_right _ _) μ)
      linarith
        [Finset.prod_eq_zero (f := fun y ↦ (max ((ambientDist x y)⁻¹ - Rj⁻¹) 0) ^ μ) hy h0]
    have hmax_pos : 0 < max ((ambientDist x y)⁻¹ - Rj⁻¹) 0 := by
      by_contra hle
      have hmax0 : max ((ambientDist x y)⁻¹ - Rj⁻¹) 0 = 0 :=
        le_antisymm (not_lt.mp hle) (le_max_right _ _)
      rw [hmax0, Real.zero_rpow hμ.ne'] at hfac_pos
      exact lt_irrefl 0 hfac_pos
    have hsub_pos : 0 < (ambientDist x y)⁻¹ - Rj⁻¹ :=
      (lt_max_iff.mp hmax_pos).resolve_right (lt_irrefl 0)
    have hd_pos : 0 < ambientDist x y := by
      rw [ambientDist_eq_dist, dist_pos]
      exact (ne_of_mem_of_not_mem hy hx).symm
    exact (inv_lt_inv₀ hR hd_pos).mp (sub_pos.mp hsub_pos)
  · intro hlt
    refine Finset.prod_pos fun y hy ↦ Real.rpow_pos_of_pos ?_ μ
    have hd_pos : 0 < ambientDist x y := by
      rw [ambientDist_eq_dist, dist_pos]
      exact (ne_of_mem_of_not_mem hy hx).symm
    exact lt_max_of_lt_left (sub_pos.mpr ((inv_lt_inv₀ hR hd_pos).mpr (hlt y hy)))

/-- Surjectivity of `torusParamLift hRr.le hr.le` onto `Torus R r` for `0 < r < R`. -/
theorem torusParamLift_surjective {R r : ℝ} (hRr : r < R) (hr : 0 < r) :
    Function.Surjective (torusParamLift hRr.le hr.le) := by
  intro P
  let x : EuclideanSpace ℝ (Fin 3) := P
  have hx := mem_torusSet_iff.mp P.2
  set ρ : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  have hρ_sq : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_pos : 0 < ρ := by
    have h1 : (ρ - R) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (x 2)]
    have h2 : |ρ - R| ≤ r := by rw [← abs_of_pos hr]; exact sq_le_sq.mp h1
    linarith [(abs_le.mp h2).1]
  let zθ : ℂ := ⟨(ρ - R) / r, x 2 / r⟩
  have hzθ_normSq : Complex.normSq zθ = 1 := by
    simp only [Complex.normSq_apply, zθ]
    have hdiv : ((ρ - R) / r) * ((ρ - R) / r) + (x 2 / r) * (x 2 / r) =
        ((ρ - R) ^ 2 + x 2 ^ 2) / r ^ 2 := by ring
    rw [hdiv, hx, div_self (pow_ne_zero 2 hr.ne')]
  have hzθ_norm : ‖zθ‖ = 1 := by rw [Complex.norm_def, hzθ_normSq, Real.sqrt_one]
  have hcosθ : Real.cos zθ.arg = (ρ - R) / r := by
    simpa [hzθ_norm, zθ] using Complex.norm_mul_cos_arg zθ
  have hsinθ : Real.sin zθ.arg = x 2 / r := by
    simpa [hzθ_norm, zθ] using Complex.norm_mul_sin_arg zθ
  let zφ : ℂ := ⟨x 0, x 1⟩
  have hzφ_normSq : Complex.normSq zφ = ρ ^ 2 := by
    simp only [Complex.normSq_apply, zφ, hρ_sq]; ring
  have hzφ_norm : ‖zφ‖ = ρ := by rw [Complex.norm_def, hzφ_normSq, Real.sqrt_sq hρ_pos.le]
  have hcosφ : ρ * Real.cos zφ.arg = x 0 := by
    simpa [hzφ_norm, zφ] using Complex.norm_mul_cos_arg zφ
  have hsinφ : ρ * Real.sin zφ.arg = x 1 := by
    simpa [hzφ_norm, zφ] using Complex.norm_mul_sin_arg zφ
  refine ⟨WithLp.toLp 2 ![zθ.arg, zφ.arg], Subtype.ext ?_⟩
  ext i
  have hrad : R + r * Real.cos zθ.arg = ρ := by
    rw [hcosθ]; field_simp [hr.ne']; ring
  fin_cases i
  · simp [torusParamRaw_apply_zero, hrad, hcosφ, x]
  · simp [torusParamRaw_apply_one, hrad, hsinφ, x]
  · simp [torusParamRaw_apply_two, hsinθ, mul_div_cancel₀ _ hr.ne', x]

/-- Open-ball inclusion in `interior (torusStencilSupport σ Rj)`. -/
theorem mem_interior_torusStencilSupport_of_forall_lt {R r : ℝ}
    {σ : Finset (Torus R r)} {Rj : ℝ} {x : Torus R r}
    (h : ∀ y ∈ σ, ambientDist x y < Rj) :
    x ∈ interior (torusStencilSupport σ Rj) := by
  let U : Set (Torus R r) := ⋂ y ∈ σ, Metric.ball y Rj
  have hU_open : IsOpen U := σ.finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isOpen_ball
  have hxU : x ∈ U := by
    simp only [U, mem_iInter, Metric.mem_ball]
    intro y hy
    rw [← ambientDist_eq_dist]
    exact h y hy
  have hU_sub : U ⊆ torusStencilSupport σ Rj := fun ξ hξ ↦ by
    rw [mem_torusStencilSupport_iff]
    intro y hy
    simp only [U, mem_iInter, Metric.mem_ball] at hξ
    rw [ambientDist_eq_dist]
    exact (hξ y hy).le
  exact interior_maximal hU_sub hU_open hxU

private lemma exists_sin_sq_add_gt {t : ℝ} (ht : Real.sin t ^ 2 < 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, |δ| < δ₀ ∧ Real.sin t ^ 2 < Real.sin (t + δ) ^ 2 := by
  by_cases hz : Real.sin t = 0
  · let δ := min (δ₀ / 2) (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) Real.pi_div_two_pos
    have hδ_lt : δ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
    have hcos_sq : Real.cos t ^ 2 = 1 := by
      have h := Real.cos_sq_add_sin_sq t
      rw [hz, zero_pow two_ne_zero, add_zero] at h
      exact h
    refine ⟨δ, (by rw [abs_of_pos hδ_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ₀)), ?_⟩
    rw [hz, zero_pow two_ne_zero, Real.sin_add, hz, zero_mul, zero_add, mul_pow, hcos_sq, one_mul]
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt) 2
  · have hcos_ne : Real.cos t ≠ 0 := by
      intro hc
      have h := Real.cos_sq_add_sin_sq t
      rw [hc, zero_pow two_ne_zero, zero_add] at h
      linarith
    have hsin2_ne : Real.sin (2 * t) ≠ 0 := by
      rw [Real.sin_two_mul]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hz) hcos_ne
    let f : ℝ → ℝ := fun δ ↦ Real.sin (2 * t) * Real.cos δ + Real.cos (2 * t) * Real.sin δ
    have hf0 : f 0 = Real.sin (2 * t) := by simp [f]
    have hfc : Continuous f :=
      (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
    have hdiff (δ : ℝ) :
        Real.sin (t + δ) ^ 2 - Real.sin t ^ 2 = Real.sin δ * f δ := by
      simp only [f]
      rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
      linear_combination (Real.sin t ^ 2) * (Real.cos_sq_add_sin_sq δ) -
        (Real.sin δ ^ 2) * (Real.cos_sq_add_sin_sq t)
    rcases hsin2_ne.lt_or_gt with hneg | hpos2
    · obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
        (hfc.continuousAt.tendsto.eventually (Iio_mem_nhds (hf0.symm ▸ hneg)))
      let m := min (min (δ₀ / 2) (δ₁ / 2)) (Real.pi / 2)
      have hm_pos : 0 < m := lt_min (lt_min (half_pos hδ₀) (half_pos hδ₁_pos)) Real.pi_div_two_pos
      refine ⟨-m, ?_, ?_⟩
      · rw [abs_neg, abs_of_pos hm_pos]
        exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
      · have hfδ : f (-m) < 0 := hδ₁ (by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hm_pos]
          exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)))
        have hsinδ : Real.sin (-m) < 0 := by
          refine Real.sin_neg_of_neg_of_neg_pi_lt (neg_neg_of_pos hm_pos) ?_
          have hle : m ≤ Real.pi / 2 := min_le_right _ _
          linarith [Real.pi_pos]
        have hmul_pos : 0 < Real.sin (-m) * f (-m) := mul_pos_of_neg_of_neg hsinδ hfδ
        linarith [hdiff (-m)]
    · obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
        (hfc.continuousAt.tendsto.eventually (Ioi_mem_nhds (hf0.symm ▸ hpos2)))
      let m := min (min (δ₀ / 2) (δ₁ / 2)) (Real.pi / 2)
      have hm_pos : 0 < m := lt_min (lt_min (half_pos hδ₀) (half_pos hδ₁_pos)) Real.pi_div_two_pos
      refine ⟨m, ?_, ?_⟩
      · rw [abs_of_pos hm_pos]
        exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
      · have hfδ : 0 < f m := hδ₁ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hm_pos]
          exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)))
        have hsinδ : 0 < Real.sin m :=
          Real.sin_pos_of_pos_of_lt_pi hm_pos
            ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))
        have hmul_pos : 0 < Real.sin m * f m := mul_pos hsinδ hfδ
        linarith [hdiff m]

/-- Exact characterization of `interior (torusStencilSupport σ Rj)` when `0 < r < R` and
`0 < Rj < 2 * (R - r)`. -/
theorem mem_interior_torusStencilSupport_iff_forall_lt {R r : ℝ} (hRr : r < R) (hr : 0 < r)
    {σ : Finset (Torus R r)} {Rj : ℝ} (hpos : 0 < Rj) (hlt : Rj < 2 * (R - r))
    {x : Torus R r} :
    x ∈ interior (torusStencilSupport σ Rj) ↔ ∀ y ∈ σ, ambientDist x y < Rj := by
  refine ⟨fun hx y hy ↦ ?_, mem_interior_torusStencilSupport_of_forall_lt⟩
  have hle : ambientDist x y ≤ Rj := (mem_torusStencilSupport_iff.mp (interior_subset hx)) y hy
  rcases hle.lt_or_eq with hxy | hxy
  · exact hxy
  · exfalso
    obtain ⟨u, rfl⟩ := torusParamLift_surjective hRr hr x
    obtain ⟨v, rfl⟩ := torusParamLift_surjective hRr hr y
    have hRr_pos : 0 < R - r := sub_pos.mpr hRr
    have hrad_u : R - r ≤ R + r * Real.cos (u 0) := by nlinarith [Real.neg_one_le_cos (u 0)]
    have hrad_v : R - r ≤ R + r * Real.cos (v 0) := by nlinarith [Real.neg_one_le_cos (v 0)]
    have hprod_lo : 4 * (R - r) ^ 2 ≤
        4 * (R + r * Real.cos (u 0)) * (R + r * Real.cos (v 0)) := by nlinarith
    have hchord := norm_torusParamRaw_sub_sq R r u v
    have hsq_eq : ‖torusParamRaw R r u - torusParamRaw R r v‖ ^ 2 = Rj ^ 2 := by
      rw [← coe_torusParamLift hRr.le hr.le u, ← coe_torusParamLift hRr.le hr.le v,
        ← ambientDist_eq_norm_sub, hxy]
    have hRj_sq : Rj ^ 2 < 4 * (R - r) ^ 2 := by
      have h := pow_lt_pow_left₀ hlt hpos.le two_ne_zero
      linarith
    have hsin_lt : Real.sin ((u 1 - v 1) / 2) ^ 2 < 1 := by
      nlinarith [sq_nonneg r, sq_nonneg (Real.sin ((u 0 - v 0) / 2)),
        sq_nonneg (Real.sin ((u 1 - v 1) / 2))]
    have hcont : Continuous (fun δ : ℝ ↦
        torusParamLift hRr.le hr.le (WithLp.toLp 2 ![u 0, u 1 + 2 * δ])) := by
      simp_rw [torusParamLift_def]
      refine Continuous.subtype_mk ?_ _
      refine (contDiff_torusParamRaw R r).continuous.comp ?_
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_const
      · exact continuous_const.add (continuous_const.mul continuous_id)
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ),
        torusParamLift hRr.le hr.le (WithLp.toLp 2 ![u 0, u 1 + 2 * δ]) ∈
          torusStencilSupport σ Rj := by
      have hmem : torusStencilSupport σ Rj ∈
          𝓝 (torusParamLift hRr.le hr.le (WithLp.toLp 2 ![u 0, u 1 + 2 * (0 : ℝ)])) := by
        have h0 : WithLp.toLp 2 ![u 0, u 1 + 2 * (0 : ℝ)] = u := by
          ext i
          fin_cases i <;> simp
        rw [h0]
        exact mem_interior_iff_mem_nhds.mp hx
      exact hcont.continuousAt.eventually hmem
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨δ, hδ_lt, hsin_gt⟩ := exists_sin_sq_add_gt hsin_lt hδ₀_pos
    let uδ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u 0, u 1 + 2 * δ]
    have hmem_supp : torusParamLift hRr.le hr.le uδ ∈ torusStencilSupport σ Rj :=
      hδ₀ (by simpa [Real.dist_eq] using hδ_lt)
    have hle_Rj : ambientDist (torusParamLift hRr.le hr.le uδ) (torusParamLift hRr.le hr.le v) ≤
        Rj := (mem_torusStencilSupport_iff.mp hmem_supp) _ hy
    rw [ambientDist_eq_norm_sub, coe_torusParamLift, coe_torusParamLift] at hle_Rj
    have hsq_le : ‖torusParamRaw R r uδ - torusParamRaw R r v‖ ^ 2 ≤ Rj ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle_Rj 2
    have hchord_δ := norm_torusParamRaw_sub_sq R r uδ v
    have huδ0 : uδ 0 = u 0 := by simp [uδ]
    have huδ1 : uδ 1 = u 1 + 2 * δ := by simp [uδ]
    rw [huδ0, huδ1] at hchord_δ
    have hadd_eq : (u 1 + 2 * δ - v 1) / 2 = (u 1 - v 1) / 2 + δ := by ring
    rw [hadd_eq] at hchord_δ
    have hstrict : Rj ^ 2 < ‖torusParamRaw R r uδ - torusParamRaw R r v‖ ^ 2 := by
      rw [← hsq_eq, hchord, hchord_δ]
      have hcoeff_pos : 0 < 4 * (R + r * Real.cos (u 0)) * (R + r * Real.cos (v 0)) := by
        nlinarith
      linarith [mul_lt_mul_of_pos_left hsin_gt hcoeff_pos]
    linarith

/-- Every active stencil `j ∈ torusActiveStencils σ rad x` satisfies `ambientDist x y < rad j`
for all `y ∈ σ j` whenever `0 < rad j < 2 * (R - r)`. -/
theorem ambientDist_lt_of_mem_torusActiveStencils {R r : ℝ} {κ : Type*} [Fintype κ]
    (hRr : r < R) (hr : 0 < r) {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} {x : Torus R r}
    {j : κ} (hpos : 0 < rad j) (hlt : rad j < 2 * (R - r))
    (hj : j ∈ torusActiveStencils σ rad x) :
    ∀ y ∈ σ j, ambientDist x y < rad j :=
  (mem_interior_torusStencilSupport_iff_forall_lt hRr hr hpos hlt).mp
    (mem_torusActiveStencils_iff.mp hj)

/-! ### 4. Diameter, Fill Distance, Coverage, Partition of Unity, and CSMS Reproduction -/

/-- Nonnegativity of `torusStencilDiam σ`. -/
theorem torusStencilDiam_nonneg {R r : ℝ} (σ : Finset (Torus R r)) : 0 ≤ torusStencilDiam σ := by
  rw [torusStencilDiam_def]
  exact Metric.diam_nonneg

/-- Any two points in `σ` lie at ambient distance at most `torusStencilDiam σ`. -/
theorem ambientDist_le_torusStencilDiam {R r : ℝ} {σ : Finset (Torus R r)}
    {x y : Torus R r} (hx : x ∈ σ) (hy : y ∈ σ) :
    ambientDist x y ≤ torusStencilDiam σ := by
  rw [torusStencilDiam_def, ambientDist_eq_dist]
  exact Metric.dist_le_diam_of_mem σ.finite_toSet.isBounded hx hy

/-- Explicit maximum formula for `torusStencilDiam σ` over a nonempty stencil `σ`. -/
theorem torusStencilDiam_eq_sup' {R r : ℝ} {σ : Finset (Torus R r)} (hσ : σ.Nonempty) :
    torusStencilDiam σ = σ.sup' hσ fun x ↦ σ.sup' hσ fun y ↦ ambientDist x y := by
  refine le_antisymm ?_ ?_
  · rw [torusStencilDiam_def]
    refine Metric.diam_le_of_forall_dist_le_of_nonempty hσ fun x hx y hy ↦ ?_
    rw [← ambientDist_eq_dist]
    exact (Finset.le_sup' (fun z ↦ ambientDist x z) hy).trans
      (Finset.le_sup' (fun w ↦ σ.sup' hσ fun z ↦ ambientDist w z) hx)
  · refine Finset.sup'_le hσ _ fun x hx ↦ Finset.sup'_le hσ _ fun y hy ↦ ?_
    exact ambientDist_le_torusStencilDiam hx hy

/-- Nonnegativity of `torusFillDist X`. -/
theorem torusFillDist_nonneg {R r : ℝ} (X : Finset (Torus R r)) : 0 ≤ torusFillDist X := by
  rw [torusFillDist_def]
  exact Metric.fillDistance_nonneg _ _

private lemma isBounded_torusSet (R r : ℝ) : Bornology.IsBounded (torusSet R r) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|R| + 2 * |r|, fun p hp ↦ ?_⟩
  rw [mem_torusSet_iff] at hp
  set ρ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  have hρ_sq : ρ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (ρ - R) ^ 2 ≤ |r| ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (p 2)]
  have h2 : |ρ - R| ≤ |r| := sq_le_sq.mp (by simpa [sq_abs] using h1)
  have hρ_le : ρ ≤ |R| + |r| := by
    have h3 := (le_abs_self (ρ - R)).trans h2
    linarith [le_abs_self R]
  have hp2_le : |p 2| ≤ |r| := by
    have h4 : p 2 ^ 2 ≤ |r| ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (ρ - R)]
    exact sq_le_sq.mp (by simpa [sq_abs] using h4)
  have hsum : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ (|R| + 2 * |r|) ^ 2 := by
    have hp2_sq : p 2 ^ 2 ≤ |r| ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp2_le 2
    have hρ_sq_le : ρ ^ 2 ≤ (|R| + |r|) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ_le 2
    have hcross : 0 ≤ 2 * |R| * |r| + 2 * |r| ^ 2 := by positivity
    nlinarith [hρ_sq]
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hfin : (∑ i : Fin 3, ‖p i‖ ^ 2) = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [hfin]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

/-- Every point on `Torus R r` lies within `torusFillDist X` of some node `xi ∈ X` when
`X.Nonempty`. -/
theorem exists_mem_ambientDist_le_torusFillDist {R r : ℝ} {X : Finset (Torus R r)}
    (hX : X.Nonempty) (x : Torus R r) :
    ∃ xi ∈ X, ambientDist x xi ≤ torusFillDist X := by
  obtain ⟨xi, hxi, hmin⟩ := X.exists_min_image (fun y ↦ ambientDist x y) hX
  refine ⟨xi, hxi, ?_⟩
  have hinf : ambientDist x xi ≤ Metric.infDist x (X : Set (Torus R r)) := by
    refine (Metric.le_infDist hX).mpr fun y hy ↦ ?_
    rw [← ambientDist_eq_dist]
    exact hmin y hy
  have hbdd : Bornology.IsBounded (Set.univ : Set (Torus R r)) := by
    rw [Metric.isBounded_iff_subset_closedBall x]
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (isBounded_torusSet R r)
    refine ⟨‖(x : EuclideanSpace ℝ (Fin 3))‖ + C, fun p _ ↦ ?_⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
    have hp := Metric.mem_closedBall.mp (hC p.2)
    rw [dist_zero_right] at hp
    calc ‖(p : EuclideanSpace ℝ (Fin 3)) - x‖
        ≤ ‖(p : EuclideanSpace ℝ (Fin 3))‖ + ‖(x : EuclideanSpace ℝ (Fin 3))‖ := norm_sub_le _ _
      _ ≤ C + ‖(x : EuclideanSpace ℝ (Fin 3))‖ := by linarith
      _ = ‖(x : EuclideanSpace ℝ (Fin 3))‖ + C := add_comm _ _
  rw [torusFillDist_def]
  exact hinf.trans (Metric.le_fillDistance_of_mem hbdd (Set.mem_univ x))

/-- Strict positivity of `torusFillDist X` for any nonempty finite node set `X` when `0 < r < R`. -/
theorem torusFillDist_pos {R r : ℝ} (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)}
    (hX : X.Nonempty) : 0 < torusFillDist X := by
  have hinj : Function.Injective (fun t : Set.Ioo 0 Real.pi ↦
      torusParamLift hRr.le hr.le (WithLp.toLp 2 ![t.1, 0])) := by
    intro t₁ t₂ ht
    have h0 := congrFun (congrArg WithLp.ofLp (congrArg Subtype.val ht)) 0
    simp only [coe_torusParamLift, torusParamRaw_apply_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.cos_zero, mul_one, add_right_inj] at h0
    exact Subtype.ext (Real.injOn_cos (Set.Ioo_subset_Icc_self t₁.2)
      (Set.Ioo_subset_Icc_self t₂.2) (mul_left_cancel₀ hr.ne' h0))
  have hinf : Infinite (Torus R r) :=
    have : Infinite (Set.Ioo 0 Real.pi) :=
      Set.infinite_coe_iff.mpr (Set.Ioo_infinite Real.pi_pos)
    Infinite.of_injective _ hinj
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset X
  obtain ⟨xi, hxi, hmin⟩ := X.exists_min_image (fun y ↦ ambientDist x y) hX
  have hpos : 0 < ambientDist x xi := by
    rw [ambientDist_eq_dist, dist_pos]
    exact (ne_of_mem_of_not_mem hxi hx).symm
  have hinf_eq : ambientDist x xi ≤ Metric.infDist x (X : Set (Torus R r)) := by
    refine (Metric.le_infDist hX).mpr fun y hy ↦ ?_
    rw [← ambientDist_eq_dist]
    exact hmin y hy
  have : CompactSpace (Torus R r) := compactSpace_torus hRr hr
  rw [torusFillDist_def]
  exact hpos.trans_le (hinf_eq.trans
    (Metric.le_fillDistance_of_mem isCompact_univ.isBounded (Set.mem_univ x)))

private lemma exists_stencil_forall_lt_of_coverage {R r : ℝ} {κ : Type*}
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    {H : ℝ} (hH : torusFillDist X < H) (x : Torus R r) :
    ∃ j : κ, ∀ y ∈ σ j, ambientDist x y < torusSupportRadius H (σ j) := by
  have : CompactSpace (Torus R r) := compactSpace_torus hRr hr
  obtain ⟨xi, hxi, hmin⟩ := X.exists_min_image (fun y ↦ ambientDist x y) hX
  have hinf : ambientDist x xi ≤ Metric.infDist x (X : Set (Torus R r)) := by
    refine (Metric.le_infDist hX).mpr fun y hy ↦ ?_
    rw [← ambientDist_eq_dist]
    exact hmin y hy
  have hfill : Metric.infDist x (X : Set (Torus R r)) ≤ torusFillDist X := by
    rw [torusFillDist_def]
    exact Metric.le_fillDistance_of_mem isCompact_univ.isBounded (Set.mem_univ x)
  have hx_lt : ambientDist x xi < H := (hinf.trans hfill).trans_lt hH
  obtain ⟨j, hj⟩ := hcov xi hxi
  refine ⟨j, fun y hy ↦ ?_⟩
  have htri : ambientDist x y ≤ ambientDist x xi + ambientDist xi y := by
    rw [ambientDist_eq_dist, ambientDist_eq_dist, ambientDist_eq_dist]
    exact dist_triangle x xi y
  have hdiam : ambientDist xi y ≤ torusStencilDiam (σ j) := ambientDist_le_torusStencilDiam hj hy
  rw [torusSupportRadius_def]
  linarith

/-- Coverage: if `σ` covers `X` and `torusFillDist X < H`, then
`torusActiveStencils σ (fun j ↦ torusSupportRadius H (σ j)) x` is nonempty at every `x`. -/
theorem torusActiveStencils_nonempty_of_coverage {R r : ℝ} {κ : Type*} [Fintype κ]
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    {H : ℝ} (hH : torusFillDist X < H) (x : Torus R r) :
    (torusActiveStencils σ (fun j ↦ torusSupportRadius H (σ j)) x).Nonempty := by
  obtain ⟨j, hj_lt⟩ := exists_stencil_forall_lt_of_coverage hRr hr hX hcov hH x
  exact ⟨j, mem_torusActiveStencils_iff.mpr (mem_interior_torusStencilSupport_of_forall_lt hj_lt)⟩

/-- Strict positivity of the compactly supported weight denominator off `X` under stencil
coverage and `torusFillDist X < H`. -/
theorem csmsDenom_pos_of_coverage {R r : ℝ} {κ : Type*} [Fintype κ]
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    (hsub : ∀ j : κ, σ j ⊆ X) {H μ : ℝ} (hH : torusFillDist X < H) (hμ : 0 < μ)
    {x : Torus R r} (hx : x ∉ X) :
    0 < ∑ k ∈ torusActiveStencils σ (fun j ↦ torusSupportRadius H (σ j)) x,
      csmsUnnormWeight (σ k) (torusSupportRadius H (σ k)) μ x := by
  obtain ⟨j, hj_lt⟩ := exists_stencil_forall_lt_of_coverage hRr hr hX hcov hH x
  have hj_act : j ∈ torusActiveStencils σ (fun k ↦ torusSupportRadius H (σ k)) x :=
    mem_torusActiveStencils_iff.mpr (mem_interior_torusStencilSupport_of_forall_lt hj_lt)
  have hH_pos : 0 < H := (torusFillDist_nonneg X).trans_lt hH
  have hRj_pos : 0 < torusSupportRadius H (σ j) := by
    rw [torusSupportRadius_def]
    linarith [torusStencilDiam_nonneg (σ j)]
  have hw_pos : 0 < csmsUnnormWeight (σ j) (torusSupportRadius H (σ j)) μ x :=
    (csmsUnnormWeight_pos_iff (fun hmem ↦ hx (hsub j hmem)) hRj_pos hμ).mpr hj_lt
  exact hw_pos.trans_le (Finset.single_le_sum
    (fun k _ ↦ csmsUnnormWeight_nonneg (σ k) (torusSupportRadius H (σ k)) μ x) hj_act)

/-- Strict positivity of the compactly supported weight denominator off `X` when the active
stencil set is nonempty and all support radii lie in `(0, 2 * (R - r))`. -/
theorem csmsDenom_pos_of_active_nonempty {R r : ℝ} {κ : Type*} [Fintype κ]
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)}
    {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} {μ : ℝ} {x : Torus R r}
    (hact : (torusActiveStencils σ rad x).Nonempty) (hsub : ∀ j : κ, σ j ⊆ X)
    (hrad : ∀ j : κ, 0 < rad j ∧ rad j < 2 * (R - r)) (hμ : 0 < μ) (hx : x ∉ X) :
    0 < ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x := by
  obtain ⟨j, hj⟩ := hact
  have hj_lt := ambientDist_lt_of_mem_torusActiveStencils hRr hr (hrad j).1 (hrad j).2 hj
  have hw_pos : 0 < csmsUnnormWeight (σ j) (rad j) μ x :=
    (csmsUnnormWeight_pos_iff (fun hmem ↦ hx (hsub j hmem)) (hrad j).1 hμ).mpr hj_lt
  exact hw_pos.trans_le
    (Finset.single_le_sum (fun k _ ↦ csmsUnnormWeight_nonneg (σ k) (rad k) μ x) hj)

/-- Nonnegativity of `csmsWeight`. -/
theorem csmsWeight_nonneg {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ) (j : κ) (x : Torus R r) :
    0 ≤ csmsWeight σ rad μ j x := by
  classical
  by_cases hj : j ∈ torusActiveStencils σ rad x
  · rw [csmsWeight_of_mem_active μ hj]
    exact div_nonneg (csmsUnnormWeight_nonneg _ _ _ _)
      (Finset.sum_nonneg fun k _ ↦ csmsUnnormWeight_nonneg _ _ _ _)
  · rw [csmsWeight_of_not_mem_active μ hj]

/-- Partition of unity of `csmsWeight` summed over `torusActiveStencils σ rad x`. -/
theorem sum_csmsWeight_active_eq_one {R r : ℝ} {κ : Type*} [Fintype κ]
    {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} {μ : ℝ} {x : Torus R r}
    (hpos : 0 < ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x) :
    ∑ j ∈ torusActiveStencils σ rad x, csmsWeight σ rad μ j x = 1 := by
  have hcongr : ∑ j ∈ torusActiveStencils σ rad x, csmsWeight σ rad μ j x =
      ∑ j ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ j) (rad j) μ x /
        ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x :=
    Finset.sum_congr rfl fun j hj ↦ csmsWeight_of_mem_active μ hj
  rw [hcongr, ← Finset.sum_div, div_self hpos.ne']

/-- Partition of unity of `csmsWeight` summed over all stencil indices `κ`. -/
theorem sum_csmsWeight_univ_eq_one {R r : ℝ} {κ : Type*} [Fintype κ]
    {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} {μ : ℝ} {x : Torus R r}
    (hpos : 0 < ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x) :
    ∑ j : κ, csmsWeight σ rad μ j x = 1 := by
  have hsplit : ∑ j : κ, csmsWeight σ rad μ j x =
      ∑ j ∈ torusActiveStencils σ rad x, csmsWeight σ rad μ j x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    exact csmsWeight_of_not_mem_active μ hj
  rw [hsplit, sum_csmsWeight_active_eq_one hpos]

/-- Exact reproduction of `torusPolySpace R r d` by `csmsOperator`. -/
theorem csmsOperator_reproduce_poly {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    {X : Finset (Torus R r)} {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} {μ : ℝ}
    (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j))
    (hdenom : ∀ x : Torus R r, x ∉ X →
      0 < ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x)
    {p : Torus R r → ℝ} (hp : p ∈ torusPolySpace R r d) :
    csmsOperator d X σ rad μ p = p := by
  ext x
  by_cases hx : x ∈ X
  · exact csmsOperator_of_mem d σ rad μ p hx
  · rw [csmsOperator_of_not_mem d σ rad μ p hx]
    have hloc (j : κ) : localTorusInterp R r d (σ j) p x = p x := by
      rw [localTorusInterp_eq_self_of_mem (huni j) hp]
    simp_rw [hloc, ← Finset.sum_mul, sum_csmsWeight_active_eq_one (hdenom x hx), one_mul]

/-- Exact reproduction of `torusPolySpace R r d` by `csmsOperator` under stencil coverage and
`torusFillDist X < H`. -/
theorem csmsOperator_reproduce_poly_of_coverage {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    (hRr : r < R) (hr : 0 < r) {X : Finset (Torus R r)} (hX : X.Nonempty)
    {σ : κ → Finset (Torus R r)} (hcov : ∀ y ∈ X, ∃ j : κ, y ∈ σ j)
    (hsub : ∀ j : κ, σ j ⊆ X) (huni : ∀ j : κ, IsTorusUnisolvent R r d (σ j))
    {H μ : ℝ} (hH : torusFillDist X < H) (hμ : 0 < μ)
    {p : Torus R r → ℝ} (hp : p ∈ torusPolySpace R r d) :
    csmsOperator d X σ (fun j ↦ torusSupportRadius H (σ j)) μ p = p :=
  csmsOperator_reproduce_poly huni
    (fun _ hx ↦ csmsDenom_pos_of_coverage hRr hr hX hcov hsub hH hμ hx) hp

end Papers.arxiv_2609_02259
