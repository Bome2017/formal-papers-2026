

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Solmaz Kia (https://arxiv.org/abs/2610.04789v1); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2610_04789/README.md.
-/

public import PaperLib.Analysis.Calculus.CubicTaylor
public import Papers.arxiv_2610_04789.AdjointMethod
public import Papers.arxiv_2610_04789.CollocatedWave
public import Papers.arxiv_2610_04789.StaggeredWave
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!
# Gradient Verification: Finite-Difference, Taylor-Remainder, and Adjoint Tests
Formalization of Appendix A (`sec:gradient_verification`) and the
Section 6.3 gradient-verification discussion of Solmaz Kia, *From Inverse
Problems to Adjoint Gradients: A Discrete, Implementation-Oriented Tutorial on PDE-Constrained
Optimization* (`arXiv:2610.04789v1`, `Tutorial.tex`).
## Main declarations
* `DiscreteAdjoint.centralDiffQuot`, `DiscreteAdjoint.fdRelErr`,
  `DiscreteAdjoint.taylorRemainderAbs`: central finite-difference directional quotient
  `\eqref{eq:fd_directional}`, relative gradient error `\eqref{eq:fd_relerr}`, and first-order
  Taylor remainder `\eqref{eq:taylor_remainder}`.
* `DiscreteAdjoint.exists_silent_descent_of_wrong_grad`: silent objective decrease along
  `-g_bad` whenever an erroneous gradient `g_bad` maintains `g_bad ⬝ᵥ ∇J(p) > 0`.
* `DiscreteAdjoint.norm_taylorRemainder2_le_sixth_of_contDiffOn`,
  `DiscreteAdjoint.abs_centralDiffQuot_sub_dotProduct_le_of_contDiffOn`,
  `DiscreteAdjoint.abs_centralDiffQuot_sub_dotProduct_le_of_contDiffBounded`,
  `DiscreteAdjoint.exists_centralDiffQuot_quadratic_of_contDiffAt`,
  `DiscreteAdjoint.tendsto_fdRelErr_zero_of_correct`,
  `DiscreteAdjoint.abs_fdWithRoundoff_sub_le`,
  `DiscreteAdjoint.abs_fdWithRoundoff_optimal_tradeoff`,
  `DiscreteAdjoint.taylorRemainderAbs_le_of_contDiffOn`,
  `DiscreteAdjoint.exists_taylorRemainderAbs_quadratic_of_contDiffAt`,
  `DiscreteAdjoint.taylorRemainderAbs_halving_quadratic`,
  `DiscreteAdjoint.tendsto_taylorRemainderAbs_halving_of_contDiffAt`: quadratic $O(\varepsilon^2)$
  convergence of central differences and Taylor remainders for exact gradients (locally for general
  $C^3$ objectives and globally for $C^3_b$), truncation-plus-roundoff trade-off minimized at
  $\varepsilon \sim u^{1/3}$ with value $O(u^{2/3})$, and exact/asymptotic factor-4 halving.
* `DiscreteAdjoint.taylorRemainderAbs_incorrect_linear`,
  `DiscreteAdjoint.fdRelErr_incorrect_plateau_of_contDiffAt`: linear $\Theta(|\varepsilon|)$
  (slope-1) Taylor remainder and nonzero relative-error plateau when `(g - ∇J(p)) ⬝ᵥ δp ≠ 0`.
* `DiscreteAdjoint.dotProduct_adjoint_test`, `DiscreteAdjoint.collocatedSpatialOp_dotProduct_symm`,
  `DiscreteAdjoint.staggeredSpatialOp_dotProduct_symm`,
  `DiscreteAdjoint.collocatedStepMatrix_dotProduct_adjoint`,
  `DiscreteAdjoint.staggeredStepMatrix_dotProduct_adjoint`,
  `DiscreteAdjoint.collocatedFullJacX_dotProduct_adjoint`,
  `DiscreteAdjoint.staggeredFullJacX_dotProduct_adjoint`,
  `DiscreteAdjoint.collocatedParamJac_dotProduct_adjoint`,
  `DiscreteAdjoint.staggeredParamJac_dotProduct_adjoint`,
  `DiscreteAdjoint.consistent_wrong_pair_passes_dotProduct_fails_fd`: four-level adjoint
  dot-product protocol `\eqref{eq:dot_product_test}` (stencil symmetry, one-step operator, full
  space-time Jacobian, and parameter Jacobian) for both discretizations, plus complementarity of
  the dot-product and finite-difference checks.
* `DiscreteAdjoint.table1_sign_error_signature`,
  `DiscreteAdjoint.table1_omitted_transpose_signature`,
  `DiscreteAdjoint.table1_off_by_one_time_index_signature`,
  `DiscreteAdjoint.table1_boundary_mismatch_signature`,
  `DiscreteAdjoint.table1_omitted_reg_signature`,
  `DiscreteAdjoint.table1_staggered_wrong_order_signature`,
  `DiscreteAdjoint.table1_different_discretization_signature`,
  `DiscreteAdjoint.table1_initial_state_adjoint_signature`,
  `DiscreteAdjoint.table1_step_size_window_signature`: formal verification signatures for all nine
  rows of Table A.1 (`tab:verification_failures`).
* `DiscreteAdjoint.exists_collocated_verification_witness`,
  `DiscreteAdjoint.exists_staggered_verification_witness`: end-to-end `m = 5`, `N = 3` witnesses
  exercising the full verification protocol and failure signatures on both wave discretizations.

## Source correspondence

Corresponds to `Tutorial.tex`:
* Appendix A introduction, Appendix A.1 (`eq:fd_directional`, `eq:fd_relerr`,
  `eq:taylor_remainder`), & Section 6.3 (`sec:numerical-demonstration`):
  `exists_silent_descent_of_wrong_grad` and `centralDiffQuot` through
  `fdRelErr_incorrect_plateau_of_contDiffAt`.
* Appendix A.2 & Verification Protocol Steps 1–4 (`eq:dot_product_test`):
  `dotProduct_adjoint_test` through `consistent_wrong_pair_passes_dotProduct_fails_fd`.
* Table A.1 (`tab:verification_failures`): `table1_sign_error_signature`
  through `table1_step_size_window_signature`.
-/

@[expose] public section

namespace Papers.arxiv_2610_04789

namespace DiscreteAdjoint

open AdjointSensitivity Asymptotics Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Finite-Difference Directional Derivative, Relative Error, and Taylor Remainder -/

section FiniteDifferenceTests

variable {UIdx : Type*}

/-- Central finite-difference approximation `D_ε(p; δp) = (J(p + ε δp) - J(p - ε δp)) / (2ε)`
of the directional derivative `\eqref{eq:fd_directional}`. -/
noncomputable def centralDiffQuot (J : (UIdx → ℝ) → ℝ) (p dp : UIdx → ℝ) (ε : ℝ) : ℝ :=
  (J (p + ε • dp) - J (p - ε • dp)) / (2 * ε)

lemma centralDiffQuot_def (J : (UIdx → ℝ) → ℝ) (p dp : UIdx → ℝ) (ε : ℝ) :
    centralDiffQuot J p dp ε = (J (p + ε • dp) - J (p - ε • dp)) / (2 * ε) := rfl

@[simp, grind =] lemma centralDiffQuot_apply (J : (UIdx → ℝ) → ℝ) (p dp : UIdx → ℝ) (ε : ℝ) :
    centralDiffQuot J p dp ε = (J (p + ε • dp) - J (p - ε • dp)) / (2 * ε) := rfl

/-- Relative error `e(ε) = |D_ε(p; δp) - g ⬝ᵥ δp| / |g ⬝ᵥ δp|` `\eqref{eq:fd_relerr}`. -/
noncomputable def fdRelErr [Fintype UIdx] (J : (UIdx → ℝ) → ℝ) (g p dp : UIdx → ℝ)
    (ε : ℝ) : ℝ :=
  |centralDiffQuot J p dp ε - g ⬝ᵥ dp| / |g ⬝ᵥ dp|

lemma fdRelErr_def [Fintype UIdx] (J : (UIdx → ℝ) → ℝ) (g p dp : UIdx → ℝ) (ε : ℝ) :
    fdRelErr J g p dp ε = |centralDiffQuot J p dp ε - g ⬝ᵥ dp| / |g ⬝ᵥ dp| := rfl

@[simp, grind =] lemma fdRelErr_apply [Fintype UIdx] (J : (UIdx → ℝ) → ℝ) (g p dp : UIdx → ℝ)
    (ε : ℝ) :
    fdRelErr J g p dp ε = |centralDiffQuot J p dp ε - g ⬝ᵥ dp| / |g ⬝ᵥ dp| := rfl

/-- First-order Taylor remainder `r(ε) = |J(p + ε δp) - J(p) - ε (g ⬝ᵥ δp)|`
`\eqref{eq:taylor_remainder}`. -/
noncomputable def taylorRemainderAbs [Fintype UIdx] (J : (UIdx → ℝ) → ℝ) (g p dp : UIdx → ℝ)
    (ε : ℝ) : ℝ :=
  |J (p + ε • dp) - J p - ε * (g ⬝ᵥ dp)|

lemma taylorRemainderAbs_def [Fintype UIdx] (J : (UIdx → ℝ) → ℝ) (g p dp : UIdx → ℝ) (ε : ℝ) :
    taylorRemainderAbs J g p dp ε = |J (p + ε • dp) - J p - ε * (g ⬝ᵥ dp)| := rfl

@[simp, grind =] lemma taylorRemainderAbs_apply [Fintype UIdx] (J : (UIdx → ℝ) → ℝ)
    (g p dp : UIdx → ℝ) (ε : ℝ) :
    taylorRemainderAbs J g p dp ε = |J (p + ε • dp) - J p - ε * (g ⬝ᵥ dp)| := rfl

private lemma add_smul_mem_segment_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x h : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • h ∈ segment ℝ x (x + h) :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩

private lemma integral_one_sub_mul_id_self : ∫ t in (0 : ℝ)..1, (1 - t) * t = 1 / 6 := by
  rw [show (fun t : ℝ ↦ (1 - t) * t) = fun t : ℝ ↦ t - t ^ 2 by funext t; ring,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).intervalIntegrable 0 1)]
  simp only [integral_id, integral_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero]
  norm_num

/-- **Local cubic Taylor remainder bound on an open set `U`**: if `f : E → F` (`[CompleteSpace F]`)
is $C^3$ on open `U ⊇ segment ℝ x (x + h)` and `‖D³f(z)‖ ≤ M₃` on `segment ℝ x (x + h)`, then
`‖taylorRemainder2 f x h‖ ≤ (1 / 6) * M₃ * ‖h‖ ^ 3`. -/
theorem norm_taylorRemainder2_le_sixth_of_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U)
    {x h : E} (hseg : segment ℝ x (x + h) ⊆ U) {M₃ : ℝ}
    (hM₃ : ∀ z ∈ segment ℝ x (x + h), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M₃) :
    ‖ContDiff.taylorRemainder2 f x h‖ ≤ (1 / 6 : ℝ) * M₃ * ‖h‖ ^ 3 := by
  rw [ContDiff.taylorRemainder2_eq_integral_of_contDiffOn hU (hf.of_le (by norm_num)) hseg]
  have hdiff2 : ∀ z ∈ segment ℝ x (x + h), DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) z := by
    intro z hz
    have hcz := ((hf.contDiffAt (hU.mem_nhds (hseg hz))).fderiv_right (m := 2)
      (by norm_num)).fderiv_right (m := 1) (by norm_num)
    exact hcz.differentiableAt one_ne_zero
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h -
          fderiv ℝ (fderiv ℝ f) x h h)‖ ≤ (1 - t) * t * (M₃ * ‖h‖ ^ 3) := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [norm_smul, Real.norm_of_nonneg h1t]
    let D : E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ f) (x + t • h) - fderiv ℝ (fderiv ℝ f) x
    have hD : ‖D‖ ≤ M₃ * (t * ‖h‖) := by
      have hseg_t : segment ℝ x (x + t • h) ⊆ segment ℝ x (x + h) :=
        (convex_segment x (x + h)).segment_subset (left_mem_segment ℝ x (x + h))
          (add_smul_mem_segment_self ⟨ht.1.le, ht.2⟩)
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ hdiff2 z (hseg_t hz)) (fun z hz ↦ hM₃ z (hseg_t hz))
        (convex_segment x (x + t • h)) (left_mem_segment ℝ x (x + t • h))
        (right_mem_segment ℝ x (x + t • h))
      simpa only [D, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] using hmv
    have hDhh : ‖fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h‖ ≤
        t * (M₃ * ‖h‖ ^ 3) := by
      have heq : fderiv ℝ (fderiv ℝ f) (x + t • h) h h - fderiv ℝ (fderiv ℝ f) x h h = D h h := by
        simp [D]
      rw [heq]
      have h1 : ‖D h h‖ ≤ ‖D‖ * ‖h‖ ^ 2 := by
        calc ‖D h h‖ ≤ ‖D h‖ * ‖h‖ := (D h).le_opNorm h
          _ ≤ (‖D‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (D.le_opNorm h) (norm_nonneg h)
          _ = ‖D‖ * ‖h‖ ^ 2 := by ring
      calc ‖D h h‖ ≤ ‖D‖ * ‖h‖ ^ 2 := h1
        _ ≤ (M₃ * (t * ‖h‖)) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)
        _ = t * (M₃ * ‖h‖ ^ 3) := by ring
    exact (mul_le_mul_of_nonneg_left hDhh h1t).trans_eq (by ring)
  calc ‖∫ t in (0 : ℝ)..1, (1 - t) • (fderiv ℝ (fderiv ℝ f) (x + t • h) h h -
          fderiv ℝ (fderiv ℝ f) x h h)‖
      ≤ ∫ t in (0 : ℝ)..1, (1 - t) * t * (M₃ * ‖h‖ ^ 3) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hle)
          ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * t * (M₃ * ‖h‖ ^ 3)).intervalIntegrable
            0 1)
    _ = (1 / 6 : ℝ) * M₃ * ‖h‖ ^ 3 := by
        rw [intervalIntegral.integral_mul_const, integral_one_sub_mul_id_self]; ring

/-- Exact identity relating the central-difference error `D_ε(p; δp) - ∇J(p) ⬝ᵥ δp` to the
antisymmetric combination `(taylorRemainder2 J p (ε δp) - taylorRemainder2 J p (-ε δp)) / (2ε)`. -/
theorem centralDiffQuot_sub_dotProduct_eq_taylorRemainder2
    [Fintype UIdx] [DecidableEq UIdx]
    (J : (UIdx → ℝ) → ℝ) (p dp : UIdx → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp =
      (ContDiff.taylorRemainder2 J p (ε • dp) -
        ContDiff.taylorRemainder2 J p (-(ε • dp))) / (2 * ε) := by
  have hpos := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real J p (ε • dp)
  have hneg := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real J p (-(ε • dp))
  rw [← sub_eq_add_neg] at hneg
  have h1 : fderiv ℝ J p (ε • dp) = ε * (coordGrad J p ⬝ᵥ dp) := by
    rw [map_smul, smul_eq_mul, fderiv_eq_dotProduct_coordGrad]
  have h1_neg : fderiv ℝ J p (-(ε • dp)) = -(ε * (coordGrad J p ⬝ᵥ dp)) := by
    rw [map_neg, h1]
  have h2_neg : fderiv ℝ (fderiv ℝ J) p (-(ε • dp)) (-(ε • dp)) =
      fderiv ℝ (fderiv ℝ J) p (ε • dp) (ε • dp) := by
    simp [map_neg]
  rw [centralDiffQuot_apply, hpos, hneg, h1, h1_neg, h2_neg]
  field_simp [hε]
  ring

/-- **Local quadratic truncation error of the central finite difference** on an open set `U`
containing both perturbation segments `p ± ε δp`:
`|D_ε(p; δp) - ∇J(p) ⬝ᵥ δp| ≤ (1 / 6) M₃ ‖δp‖³ ε²`. -/
theorem abs_centralDiffQuot_sub_dotProduct_le_of_contDiffOn
    [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {U : Set (UIdx → ℝ)} (hU : IsOpen U) (hJ : ContDiffOn ℝ 3 J U)
    {p dp : UIdx → ℝ} {ε M₃ : ℝ} (hε : ε ≠ 0)
    (hsegPos : segment ℝ p (p + ε • dp) ⊆ U) (hsegNeg : segment ℝ p (p - ε • dp) ⊆ U)
    (hM₃Pos : ∀ z ∈ segment ℝ p (p + ε • dp), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ J)) z‖ ≤ M₃)
    (hM₃Neg : ∀ z ∈ segment ℝ p (p - ε • dp), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ J)) z‖ ≤ M₃) :
    |centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp| ≤
      (1 / 6 : ℝ) * M₃ * ‖dp‖ ^ 3 * ε ^ 2 := by
  have hM₃_nn : 0 ≤ M₃ :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ J)) p)).trans
      (hM₃Pos p (left_mem_segment ℝ p (p + ε • dp)))
  have hr1 : |ContDiff.taylorRemainder2 J p (ε • dp)| ≤
      (1 / 6 : ℝ) * M₃ * (|ε| * ‖dp‖) ^ 3 := by
    have h := norm_taylorRemainder2_le_sixth_of_contDiffOn hU hJ hsegPos hM₃Pos
    simpa only [Real.norm_eq_abs, norm_smul] using h
  have hr2 : |ContDiff.taylorRemainder2 J p (-(ε • dp))| ≤
      (1 / 6 : ℝ) * M₃ * (|ε| * ‖dp‖) ^ 3 := by
    have hsegNeg' : segment ℝ p (p + -(ε • dp)) ⊆ U := by simpa [sub_eq_add_neg] using hsegNeg
    have h := norm_taylorRemainder2_le_sixth_of_contDiffOn hU hJ hsegNeg'
      (fun z hz ↦ hM₃Neg z (by simpa [sub_eq_add_neg] using hz))
    simpa only [Real.norm_eq_abs, norm_neg, norm_smul] using h
  rw [centralDiffQuot_sub_dotProduct_eq_taylorRemainder2 J p dp hε, abs_div, abs_mul, abs_two]
  have hnum : |ContDiff.taylorRemainder2 J p (ε • dp) -
      ContDiff.taylorRemainder2 J p (-(ε • dp))| ≤
      2 * ((1 / 6 : ℝ) * M₃ * (|ε| * ‖dp‖) ^ 3) :=
    (abs_sub _ _).trans (by linarith)
  have hden : (0 : ℝ) < 2 * |ε| := by positivity
  calc |ContDiff.taylorRemainder2 J p (ε • dp) -
          ContDiff.taylorRemainder2 J p (-(ε • dp))| / (2 * |ε|)
      ≤ (2 * ((1 / 6 : ℝ) * M₃ * (|ε| * ‖dp‖) ^ 3)) / (2 * |ε|) := by gcongr
    _ = (1 / 6 : ℝ) * M₃ * ‖dp‖ ^ 3 * ε ^ 2 := by
        have hε_abs : |ε| ≠ 0 := abs_ne_zero.mpr hε
        rw [← sq_abs ε]
        field_simp [hε_abs]

/-- Global $C^3_b$ central-difference truncation bound via `ContDiff.IsContDiffBounded 3 J`
and `contDiffBoundedSeminorm 3 J`. -/
theorem abs_centralDiffQuot_sub_dotProduct_le_of_contDiffBounded
    [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} (hJ : ContDiff.IsContDiffBounded 3 J)
    (p dp : UIdx → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    |centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp| ≤
      (1 / 6 : ℝ) * ContDiff.contDiffBoundedSeminorm 3 J * ‖dp‖ ^ 3 * ε ^ 2 :=
  abs_centralDiffQuot_sub_dotProduct_le_of_contDiffOn isOpen_univ hJ.contDiff.contDiffOn hε
    (Set.subset_univ _) (Set.subset_univ _)
    (fun z _ ↦ ContDiff.norm_fderiv_three_le_contDiffBoundedSeminorm hJ le_rfl z)
    (fun z _ ↦ ContDiff.norm_fderiv_three_le_contDiffBoundedSeminorm hJ le_rfl z)

/-- **Local quadratic convergence $O(\varepsilon^2)$ for any $C^3$ objective at `p`** (applying
directly to smooth nonlinear PDE-constrained reduced objectives such as `collocatedForwardTraj`
and `staggeredForwardTraj`). -/
theorem exists_centralDiffQuot_quadratic_of_contDiffAt
    [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {p : UIdx → ℝ} (hJ : ContDiffAt ℝ 3 J p) (dp : UIdx → ℝ) :
    ∃ C ≥ 0, ∃ r > 0, ∀ ε : ℝ, |ε| ≤ r → ε ≠ 0 →
      |centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp| ≤ C * ε ^ 2 := by
  obtain ⟨U, hU_mem, hJU⟩ := hJ.contDiffOn (m := 3) (by simp) (by simp)
  obtain ⟨R, hR_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
  have hcpt : IsCompact (Metric.closedBall p (R / 2)) := isCompact_closedBall p (R / 2)
  have hcont3 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ J)) z‖)
      (Metric.closedBall p (R / 2)) := by
    intro z hz
    have hcz := (hJU.mono hball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (half_lt_self hR_pos) hz))
    have hc3 := ((hcz.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)
    exact hc3.continuousAt.norm.continuousWithinAt
  obtain ⟨M₃, hM₃⟩ := (hcpt.image_of_continuousOn hcont3).bddAbove
  let M₃' : ℝ := max M₃ 0
  let r : ℝ := (R / 2) / (‖dp‖ + 1)
  have hr_pos : 0 < r := div_pos (half_pos hR_pos) (by positivity)
  refine ⟨(1 / 6 : ℝ) * M₃' * ‖dp‖ ^ 3, by positivity, r, hr_pos, fun ε hε_le hε ↦ ?_⟩
  have hmem : ∀ s : ℝ, |s| ≤ r → p + s • dp ∈ Metric.closedBall p (R / 2) := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hmul : |s| * ‖dp‖ ≤ r * (‖dp‖ + 1) :=
      mul_le_mul hs (by linarith [norm_nonneg dp]) (norm_nonneg dp) hr_pos.le
    have hr_eq : r * (‖dp‖ + 1) = R / 2 := by
      dsimp [r]; field_simp [show (‖dp‖ + 1 : ℝ) ≠ 0 by positivity]
    linarith
  have hsegPos : segment ℝ p (p + ε • dp) ⊆ Metric.closedBall p (R / 2) :=
    (convex_closedBall p (R / 2)).segment_subset
      (Metric.mem_closedBall_self (half_pos hR_pos).le) (hmem ε hε_le)
  have hsegNeg : segment ℝ p (p - ε • dp) ⊆ Metric.closedBall p (R / 2) := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact (convex_closedBall p (R / 2)).segment_subset
      (Metric.mem_closedBall_self (half_pos hR_pos).le) (hmem (-ε) (by simpa using hε_le))
  have hM₃_c : ∀ z ∈ Metric.closedBall p (R / 2), ‖fderiv ℝ (fderiv ℝ (fderiv ℝ J)) z‖ ≤ M₃' :=
    fun z hz ↦ (hM₃ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  exact abs_centralDiffQuot_sub_dotProduct_le_of_contDiffOn Metric.isOpen_ball
    (hJU.mono hball) hε (hsegPos.trans (Metric.closedBall_subset_ball (half_lt_self hR_pos)))
    (hsegNeg.trans (Metric.closedBall_subset_ball (half_lt_self hR_pos)))
    (fun z hz ↦ hM₃_c z (hsegPos hz)) (fun z hz ↦ hM₃_c z (hsegNeg hz))

/-- **Silent objective decrease under an erroneous gradient** (Appendix A):
even when `g_bad ≠ ∇J(p)`, as long as `g_bad ⬝ᵥ ∇J(p) > 0`, stepping along `-g_bad` strictly
decreases a differentiable objective `J` for all sufficiently small step sizes `α > 0`. -/
theorem exists_silent_descent_of_wrong_grad [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {p g_bad : UIdx → ℝ} (hJ : DifferentiableAt ℝ J p)
    (halign : 0 < g_bad ⬝ᵥ coordGrad J p) :
    ∃ αBar > 0, ∀ α ∈ Set.Ioc (0 : ℝ) αBar, J (p + α • (-g_bad)) < J p := by
  have hneg : coordGrad J p ⬝ᵥ (-g_bad) < 0 := by
    rw [dotProduct_neg, dotProduct_comm]; exact neg_lt_zero.mpr halign
  exact exists_pos_forall_mem_Ioc_lt_of_coordGrad_dotProduct_neg hJ hneg

/-- Convergence of the central-difference relative error `e(ε) → 0` as `ε → 0` (`ε ≠ 0`) for any
$C^3$ objective at a point with nonzero directional derivative `∇J(p) ⬝ᵥ δp ≠ 0`. -/
theorem tendsto_fdRelErr_zero_of_correct [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {p dp : UIdx → ℝ} (hJ : ContDiffAt ℝ 3 J p)
    (hdir : coordGrad J p ⬝ᵥ dp ≠ 0) :
    Tendsto (fun ε ↦ fdRelErr J (coordGrad J p) p dp ε) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, _, r, hr, hbound⟩ := exists_centralDiffQuot_quadratic_of_contDiffAt hJ dp
  have hzero : Tendsto (fun ε : ℝ ↦ (C / |coordGrad J p ⬝ᵥ dp|) * ε ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ (C / |coordGrad J p ⬝ᵥ dp|) * ε ^ 2) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (hc.continuousAt (x := 0)).tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · exact Eventually.of_forall fun ε ↦ by rw [fdRelErr_apply]; positivity
  · filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr))
      self_mem_nhdsWithin] with ε hε
    have hε_le : |ε| ≤ r := by
      simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp hε.1).le
    rw [fdRelErr_apply, div_le_iff₀ (abs_pos.mpr hdir)]
    exact (hbound ε hε_le hε.2).trans_eq (by field_simp [abs_ne_zero.mpr hdir])

/-- Floating-point truncation-plus-roundoff bound (Appendix A.1): combining an
$O(\varepsilon^2)$ exact truncation bound with an $O(u / |\varepsilon|)$ evaluation roundoff
error yields total error at most `C ε² + u / |ε|`. -/
theorem abs_fdWithRoundoff_sub_le [Fintype UIdx] {J : (UIdx → ℝ) → ℝ}
    {g p dp : UIdx → ℝ} {ε Dhat C u : ℝ}
    (hround : |Dhat - centralDiffQuot J p dp ε| ≤ u / |ε|)
    (htrunc : |centralDiffQuot J p dp ε - g ⬝ᵥ dp| ≤ C * ε ^ 2) :
    |Dhat - g ⬝ᵥ dp| ≤ C * ε ^ 2 + u / |ε| := by
  have htri : |Dhat - g ⬝ᵥ dp| ≤
      |Dhat - centralDiffQuot J p dp ε| + |centralDiffQuot J p dp ε - g ⬝ᵥ dp| := by
    rw [show Dhat - g ⬝ᵥ dp = (Dhat - centralDiffQuot J p dp ε) +
      (centralDiffQuot J p dp ε - g ⬝ᵥ dp) by ring]
    exact abs_add_le _ _
  linarith

/-- **Optimal finite-difference step trade-off** (Appendix A.1): for truncation
coefficient `C > 0` and roundoff `u > 0`, the envelope `t ↦ C t² + u / t` (`t > 0`) achieves its
unique global minimum at `ε₀ > 0` satisfying `ε₀³ = u / (2 C)` (so `ε₀ ~ u^{1/3}`), where its
minimal value satisfies `(C ε₀² + u / ε₀)³ = (27 / 4) C u²` (scaling as `O(u^{2/3})`). -/
theorem abs_fdWithRoundoff_optimal_tradeoff {C u : ℝ} (hC : 0 < C) (hu : 0 < u) :
    let ε₀ : ℝ := (u / (2 * C)) ^ (1 / 3 : ℝ)
    0 < ε₀ ∧ ε₀ ^ 3 = u / (2 * C) ∧
      (∀ t : ℝ, 0 < t → C * ε₀ ^ 2 + u / ε₀ ≤ C * t ^ 2 + u / t) ∧
      (C * ε₀ ^ 2 + u / ε₀) ^ 3 = (27 / 4 : ℝ) * C * u ^ 2 := by
  intro ε₀
  have hε₀ : 0 < ε₀ := Real.rpow_pos_of_pos (div_pos hu (by positivity)) _
  have hcube : ε₀ ^ 3 = u / (2 * C) := by
    dsimp [ε₀]
    rw [← Real.rpow_natCast ((u / (2 * C)) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (div_pos hu (by positivity)).le]
    norm_num
  have hu_eq : u = 2 * C * ε₀ ^ 3 := by
    have h2C : (2 * C : ℝ) ≠ 0 := by positivity
    field_simp [h2C] at hcube ⊢
    linarith
  refine ⟨hε₀, hcube, fun t ht ↦ ?_, ?_⟩
  · rw [hu_eq]
    have hdiff : C * t ^ 2 + 2 * C * ε₀ ^ 3 / t - (C * ε₀ ^ 2 + 2 * C * ε₀ ^ 3 / ε₀) =
        C * (t - ε₀) ^ 2 * (t + 2 * ε₀) / t := by
      field_simp [ht.ne', hε₀.ne']; ring
    have hnn : 0 ≤ C * (t - ε₀) ^ 2 * (t + 2 * ε₀) / t := by positivity
    linarith
  · rw [hu_eq]
    have hval : C * ε₀ ^ 2 + 2 * C * ε₀ ^ 3 / ε₀ = 3 * C * ε₀ ^ 2 := by
      field_simp [hε₀.ne']; ring
    rw [hval]; ring

/-- **Second-order Taylor remainder bound** `\eqref{eq:taylor_remainder}` on open `U ⊇ segment`:
for a $C^2$ objective with `‖D²J(z)‖ ≤ M₂`, `taylorRemainderAbs J (coordGrad J p) p dp ε ≤
(M₂ / 2) ‖δp‖² ε²`. -/
theorem taylorRemainderAbs_le_of_contDiffOn [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {U : Set (UIdx → ℝ)} (hU : IsOpen U) (hJ : ContDiffOn ℝ 2 J U)
    {p dp : UIdx → ℝ} {ε M₂ : ℝ} (hseg : segment ℝ p (p + ε • dp) ⊆ U)
    (hM₂ : ∀ z ∈ segment ℝ p (p + ε • dp), ‖fderiv ℝ (fderiv ℝ J) z‖ ≤ M₂) :
    taylorRemainderAbs J (coordGrad J p) p dp ε ≤ (M₂ / 2) * ‖dp‖ ^ 2 * ε ^ 2 := by
  have heq : J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp) =
      Convex.taylorRemainder J (p + ε • dp) p := by
    rw [Convex.taylorRemainder_def, add_sub_cancel_left, map_smul, smul_eq_mul,
      fderiv_eq_dotProduct_coordGrad]
  rw [taylorRemainderAbs_apply, heq]
  have hle := Convex.norm_taylorRemainder_le_of_segment hU hJ hseg hM₂
  rw [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hle
  exact hle.trans_eq (by ring)

/-- Local $O(\varepsilon^2)$ Taylor-remainder convergence for any `ContDiffAt ℝ 2 J p`. -/
theorem exists_taylorRemainderAbs_quadratic_of_contDiffAt [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {p : UIdx → ℝ} (hJ : ContDiffAt ℝ 2 J p) (dp : UIdx → ℝ) :
    ∃ C ≥ 0, ∃ r > 0, ∀ ε : ℝ, |ε| ≤ r →
      taylorRemainderAbs J (coordGrad J p) p dp ε ≤ C * ε ^ 2 := by
  obtain ⟨U, hU_mem, hJU⟩ := hJ.contDiffOn (m := 2) (by simp) (by simp)
  obtain ⟨R, hR_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
  have hcpt : IsCompact (Metric.closedBall p (R / 2)) := isCompact_closedBall p (R / 2)
  have hcont2 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ J) z‖)
      (Metric.closedBall p (R / 2)) := by
    intro z hz
    have hcz := (hJU.mono hball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (half_lt_self hR_pos) hz))
    have hc2 := (hcz.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
    exact hc2.continuousAt.norm.continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := (hcpt.image_of_continuousOn hcont2).bddAbove
  let M₂' : ℝ := max M₂ 0
  let r : ℝ := (R / 2) / (‖dp‖ + 1)
  have hr_pos : 0 < r := div_pos (half_pos hR_pos) (by positivity)
  refine ⟨(M₂' / 2) * ‖dp‖ ^ 2, by positivity, r, hr_pos, fun ε hε_le ↦ ?_⟩
  have hmem : p + ε • dp ∈ Metric.closedBall p (R / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hmul : |ε| * ‖dp‖ ≤ r * (‖dp‖ + 1) :=
      mul_le_mul hε_le (by linarith [norm_nonneg dp]) (norm_nonneg dp) hr_pos.le
    have hr_eq : r * (‖dp‖ + 1) = R / 2 := by
      dsimp [r]; field_simp [show (‖dp‖ + 1 : ℝ) ≠ 0 by positivity]
    linarith
  have hsegC : segment ℝ p (p + ε • dp) ⊆ Metric.closedBall p (R / 2) :=
    (convex_closedBall p (R / 2)).segment_subset
      (Metric.mem_closedBall_self (half_pos hR_pos).le) hmem
  refine taylorRemainderAbs_le_of_contDiffOn Metric.isOpen_ball (hJU.mono hball)
    (hsegC.trans (Metric.closedBall_subset_ball (half_lt_self hR_pos))) ?_
  intro z hz
  exact (hM₂ ⟨z, hsegC hz, rfl⟩).trans (le_max_left _ _)

/-- Exact quadratic halving law (Appendix A.1): for any quadratic functional
`J(z) = q(z)` whose second difference along `dp` scales quadratically in `ε`, halving `ε`
reduces `taylorRemainderAbs` by an exact factor of `4`. -/
theorem taylorRemainderAbs_halving_quadratic [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {p dp : UIdx → ℝ} {a : ℝ}
    (hquad : ∀ t : ℝ, J (p + t • dp) = J p + t * (coordGrad J p ⬝ᵥ dp) + a * t ^ 2)
    (ε : ℝ) :
    taylorRemainderAbs J (coordGrad J p) p dp (ε / 2) =
      (1 / 4 : ℝ) * taylorRemainderAbs J (coordGrad J p) p dp ε := by
  rw [taylorRemainderAbs_apply, taylorRemainderAbs_apply, hquad (ε / 2), hquad ε]
  have heq : (ε / 2) ^ 2 = (1 / 4 : ℝ) * ε ^ 2 := by ring
  rw [show J p + ε / 2 * (coordGrad J p ⬝ᵥ dp) + a * (ε / 2) ^ 2 - J p -
      ε / 2 * (coordGrad J p ⬝ᵥ dp) = a * (ε / 2) ^ 2 by ring,
    show J p + ε * (coordGrad J p ⬝ᵥ dp) + a * ε ^ 2 - J p - ε * (coordGrad J p ⬝ᵥ dp) =
      a * ε ^ 2 by ring, heq, show a * ((1 / 4 : ℝ) * ε ^ 2) = (1 / 4 : ℝ) * (a * ε ^ 2) by ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]

/-- **Asymptotic factor-4 halving law for general $C^3$ objectives** (Appendix A.1):
whenever `J` is $C^3$ at `p` and the second directional derivative
`H := fderiv ℝ (fderiv ℝ J) p δp δp ≠ 0`, halving `ε` reduces `taylorRemainderAbs J (∇J(p)) p δp`
by an asymptotic factor `r(ε / 2) / r(ε) → 1 / 4` as `ε → 0`. -/
theorem tendsto_taylorRemainderAbs_halving_of_contDiffAt [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {p dp : UIdx → ℝ} (hJ : ContDiffAt ℝ 3 J p)
    (hH : fderiv ℝ (fderiv ℝ J) p dp dp ≠ 0) :
    Tendsto (fun ε ↦ taylorRemainderAbs J (coordGrad J p) p dp (ε / 2) /
      taylorRemainderAbs J (coordGrad J p) p dp ε) (𝓝[≠] 0) (𝓝 (1 / 4 : ℝ)) := by
  let H : ℝ := fderiv ℝ (fderiv ℝ J) p dp dp
  have hH_pos : 0 < |H| / 2 := by positivity
  obtain ⟨U, hU_mem, hJU⟩ := hJ.contDiffOn (m := 3) (by simp) (by simp)
  obtain ⟨R, hR_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_mem
  have hcpt : IsCompact (Metric.closedBall p (R / 2)) := isCompact_closedBall p (R / 2)
  have hcont3 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ J)) z‖)
      (Metric.closedBall p (R / 2)) := by
    intro z hz
    have hcz := (hJU.mono hball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (half_lt_self hR_pos) hz))
    have hc3 := ((hcz.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)
    exact hc3.continuousAt.norm.continuousWithinAt
  obtain ⟨M₃, hM₃⟩ := (hcpt.image_of_continuousOn hcont3).bddAbove
  let C₃ : ℝ := (1 / 6 : ℝ) * max M₃ 0 * ‖dp‖ ^ 3
  let r₀ : ℝ := (R / 2) / (‖dp‖ + 1)
  have hr₀ : 0 < r₀ := div_pos (half_pos hR_pos) (by positivity)
  have hrem_cubic : ∀ ε : ℝ, |ε| ≤ r₀ → ε ≠ 0 →
      |taylorRemainderAbs J (coordGrad J p) p dp ε / ε ^ 2 - |H| / 2| ≤ C₃ * |ε| := by
    intro ε hε_le hε0
    have hmem : p + ε • dp ∈ Metric.closedBall p (R / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hmul : |ε| * ‖dp‖ ≤ r₀ * (‖dp‖ + 1) :=
        mul_le_mul hε_le (by linarith [norm_nonneg dp]) (norm_nonneg dp) hr₀.le
      have hr_eq : r₀ * (‖dp‖ + 1) = R / 2 := by
        dsimp [r₀]; field_simp [show (‖dp‖ + 1 : ℝ) ≠ 0 by positivity]
      linarith
    have hsegC : segment ℝ p (p + ε • dp) ⊆ Metric.closedBall p (R / 2) :=
      (convex_closedBall p (R / 2)).segment_subset
        (Metric.mem_closedBall_self (half_pos hR_pos).le) hmem
    have hrem3 := norm_taylorRemainder2_le_sixth_of_contDiffOn Metric.isOpen_ball
      (hJU.mono hball) (hsegC.trans (Metric.closedBall_subset_ball (half_lt_self hR_pos)))
      (fun z hz ↦ (hM₃ ⟨z, hsegC hz, rfl⟩).trans (le_max_left M₃ 0))
    rw [Real.norm_eq_abs, norm_smul, Real.norm_eq_abs] at hrem3
    have hid := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real J p (ε • dp)
    have h1 : fderiv ℝ J p (ε • dp) = ε * (coordGrad J p ⬝ᵥ dp) := by
      rw [map_smul, smul_eq_mul, fderiv_eq_dotProduct_coordGrad]
    have h2 : fderiv ℝ (fderiv ℝ J) p (ε • dp) (ε • dp) = ε ^ 2 * H := by
      simp [H, map_smul, smul_eq_mul]; ring
    have hnum : J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp) =
        ε ^ 2 * (H / 2) + ContDiff.taylorRemainder2 J p (ε • dp) := by
      linarith
    rw [taylorRemainderAbs_apply, hnum]
    have hrev : abs (|ε ^ 2 * (H / 2) + ContDiff.taylorRemainder2 J p (ε • dp)| -
        |ε ^ 2 * (H / 2)|) ≤ |ContDiff.taylorRemainder2 J p (ε • dp)| :=
      (abs_abs_sub_abs_le_abs_sub (ε ^ 2 * (H / 2) + ContDiff.taylorRemainder2 J p (ε • dp))
        (ε ^ 2 * (H / 2))).trans_eq (by rw [add_sub_cancel_left])
    have hdiv : |ε ^ 2 * (H / 2)| / ε ^ 2 = |H| / 2 := by
      rw [abs_mul, abs_sq, abs_div, abs_two]
      field_simp [hε0]
    have hpos_sq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε0
    calc abs (|ε ^ 2 * (H / 2) + ContDiff.taylorRemainder2 J p (ε • dp)| / ε ^ 2 - |H| / 2)
        = abs (|ε ^ 2 * (H / 2) + ContDiff.taylorRemainder2 J p (ε • dp)| -
            |ε ^ 2 * (H / 2)|) / ε ^ 2 := by
          rw [← hdiv, ← sub_div, abs_div, abs_of_pos hpos_sq]
      _ ≤ |ContDiff.taylorRemainder2 J p (ε • dp)| / ε ^ 2 :=
          div_le_div_of_nonneg_right hrev hpos_sq.le
      _ ≤ ((1 / 6 : ℝ) * max M₃ 0 * (|ε| * ‖dp‖) ^ 3) / ε ^ 2 :=
          div_le_div_of_nonneg_right hrem3 hpos_sq.le
      _ = C₃ * |ε| := by
          dsimp [C₃]; rw [← sq_abs ε]; field_simp [abs_ne_zero.mpr hε0]
  have hscale : Tendsto (fun ε : ℝ ↦ taylorRemainderAbs J (coordGrad J p) p dp ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (|H| / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun ε : ℝ ↦ C₃ * |ε|) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ C₃ * |ε|) := by fun_prop
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (hc.continuousAt (x := 0)).tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr₀))
      self_mem_nhdsWithin] with ε hε
    simpa [Real.norm_eq_abs] using
      hrem_cubic ε (by simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp hε.1).le)
        hε.2
  have hhalf_tend : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ ↦ ε / 2) := by fun_prop
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (hc.continuousAt (x := 0)).tendsto)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
      exact div_ne_zero hε two_ne_zero
  have hscale_half := hscale.comp hhalf_tend
  have hratio : Tendsto (fun ε : ℝ ↦
      ((taylorRemainderAbs J (coordGrad J p) p dp (ε / 2) / (ε / 2) ^ 2) /
        (taylorRemainderAbs J (coordGrad J p) p dp ε / ε ^ 2)) * (1 / 4 : ℝ))
      (𝓝[≠] 0) (𝓝 (((|H| / 2) / (|H| / 2)) * (1 / 4 : ℝ))) :=
    (hscale_half.div hscale hH_pos.ne').mul_const (1 / 4 : ℝ)
  have hlim_eq : ((|H| / 2) / (|H| / 2)) * (1 / 4 : ℝ) = 1 / 4 := by
    rw [div_self hH_pos.ne', one_mul]
  rw [hlim_eq] at hratio
  refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  field_simp [hε]; ring

/-- **Incorrect-gradient slope-1 Taylor remainder signature** (Appendix A.1): whenever `J` is
$C^2$ at `p` and `(g - ∇J(p)) ⬝ᵥ δp ≠ 0`, `r(ε)` satisfies two-sided linear $\Theta(|\varepsilon|)$
bounds for sufficiently small `|ε| > 0`. -/
theorem taylorRemainderAbs_incorrect_linear [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {g p dp : UIdx → ℝ} (hJ : ContDiffAt ℝ 2 J p)
    (hΔ : (g - coordGrad J p) ⬝ᵥ dp ≠ 0) :
    ∃ r > 0, ∀ ε : ℝ, 0 < |ε| → |ε| ≤ r →
      (|(g - coordGrad J p) ⬝ᵥ dp| / 2) * |ε| ≤ taylorRemainderAbs J g p dp ε ∧
        taylorRemainderAbs J g p dp ε ≤ (3 * |(g - coordGrad J p) ⬝ᵥ dp| / 2) * |ε| := by
  obtain ⟨C₂, hC₂_nn, r₀, hr₀_pos, hquad⟩ := exists_taylorRemainderAbs_quadratic_of_contDiffAt hJ dp
  let Δ : ℝ := (g - coordGrad J p) ⬝ᵥ dp
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
  let r : ℝ := min r₀ (|Δ| / (2 * (C₂ + 1)))
  have hr_pos : 0 < r := lt_min hr₀_pos (div_pos hΔ_pos (by positivity))
  refine ⟨r, hr_pos, fun ε _ hε_le ↦ ?_⟩
  have hrem_true : |J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp)| ≤ C₂ * ε ^ 2 :=
    hquad ε (hε_le.trans (min_le_left _ _))
  have hC₂_bound : C₂ * |ε| ≤ |Δ| / 2 := by
    have hε_r2 : |ε| ≤ |Δ| / (2 * (C₂ + 1)) := hε_le.trans (min_le_right _ _)
    have h1 : C₂ * |ε| ≤ C₂ * (|Δ| / (2 * (C₂ + 1))) := mul_le_mul_of_nonneg_left hε_r2 hC₂_nn
    have h2 : C₂ * (|Δ| / (2 * (C₂ + 1))) ≤ |Δ| / 2 := by
      have hpos : (0 : ℝ) < 2 * (C₂ + 1) := by positivity
      rw [show C₂ * (|Δ| / (2 * (C₂ + 1))) = (C₂ / (C₂ + 1)) * (|Δ| / 2) by field_simp]
      exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    linarith
  have hrem_lin : |J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp)| ≤ (|Δ| / 2) * |ε| := by
    calc |J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp)| ≤ C₂ * ε ^ 2 := hrem_true
      _ = (C₂ * |ε|) * |ε| := by rw [← sq_abs ε]; ring
      _ ≤ (|Δ| / 2) * |ε| := mul_le_mul_of_nonneg_right hC₂_bound (abs_nonneg _)
  have hsplit : J (p + ε • dp) - J p - ε * (g ⬝ᵥ dp) =
      (J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp)) - ε * Δ := by
    dsimp [Δ]; rw [sub_dotProduct]; ring
  rw [taylorRemainderAbs_apply, hsplit]
  have hεΔ : |ε * Δ| = |Δ| * |ε| := by rw [abs_mul, mul_comm]
  constructor
  · have hrev := abs_sub_abs_le_abs_sub (ε * Δ)
      (J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp))
    have heq' : |ε * Δ - (J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp))| =
        |(J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp)) - ε * Δ| := abs_sub_comm _ _
    linarith [hrev, heq', hεΔ]
  · have htri := abs_sub (J (p + ε • dp) - J p - ε * (coordGrad J p ⬝ᵥ dp)) (ε * Δ)
    linarith [htri, hεΔ]

/-- **Incorrect-gradient nonzero plateau signature** (Appendix A.1): if `J` is $C^3$ at `p`,
`g ⬝ᵥ δp ≠ 0`, and `Δ := (g - ∇J(p)) ⬝ᵥ δp ≠ 0`, then `fdRelErr J g p δp ε` converges to the
nonzero plateau `|Δ| / |g ⬝ᵥ δp| > 0` as `ε → 0` and stays bounded below by `|Δ| / (2 |g ⬝ᵥ δp|)`
for all sufficiently small `ε ≠ 0`. -/
theorem fdRelErr_incorrect_plateau_of_contDiffAt [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {g p dp : UIdx → ℝ} (hJ : ContDiffAt ℝ 3 J p)
    (hg : g ⬝ᵥ dp ≠ 0) (hΔ : (g - coordGrad J p) ⬝ᵥ dp ≠ 0) :
    let plateau := |(g - coordGrad J p) ⬝ᵥ dp| / |g ⬝ᵥ dp|
    0 < plateau ∧
      Tendsto (fun ε ↦ fdRelErr J g p dp ε) (𝓝[≠] 0) (𝓝 plateau) ∧
      ∃ r > 0, ∀ ε : ℝ, 0 < |ε| → |ε| ≤ r → plateau / 2 ≤ fdRelErr J g p dp ε := by
  intro plateau
  have hg_pos : 0 < |g ⬝ᵥ dp| := abs_pos.mpr hg
  have hΔ_pos : 0 < |(g - coordGrad J p) ⬝ᵥ dp| := abs_pos.mpr hΔ
  have hp_pos : 0 < plateau := div_pos hΔ_pos hg_pos
  obtain ⟨C, hC_nn, r₀, hr₀_pos, hbound⟩ := exists_centralDiffQuot_quadratic_of_contDiffAt hJ dp
  have hlim_diff : Tendsto (fun ε ↦ centralDiffQuot J p dp ε - g ⬝ᵥ dp) (𝓝[≠] 0)
      (𝓝 (-((g - coordGrad J p) ⬝ᵥ dp))) := by
    have h0 : Tendsto (fun ε ↦ centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hc : Tendsto (fun ε : ℝ ↦ C * ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        simpa using (Continuous.continuousAt (by fun_prop : Continuous fun ε : ℝ ↦ C * ε ^ 2)
          (x := 0)).tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr₀_pos))
        self_mem_nhdsWithin] with ε hε
      simpa only [sub_zero, Real.norm_eq_abs] using hbound ε
        (by simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp hε.1).le) hε.2
    have heq : (fun ε ↦ centralDiffQuot J p dp ε - g ⬝ᵥ dp) =
        fun ε ↦ (centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp) -
          (g - coordGrad J p) ⬝ᵥ dp := by
      ext ε; rw [sub_dotProduct]; ring
    rw [heq]
    simpa only [zero_sub] using h0.sub tendsto_const_nhds
  have htend : Tendsto (fun ε ↦ fdRelErr J g p dp ε) (𝓝[≠] 0) (𝓝 plateau) := by
    simp only [fdRelErr_def]
    simpa only [plateau, abs_neg] using (hlim_diff.abs.div_const |g ⬝ᵥ dp|)
  let r : ℝ := min r₀ (Real.sqrt (|(g - coordGrad J p) ⬝ᵥ dp| / (2 * (C + 1))))
  have hr_pos : 0 < r := lt_min hr₀_pos (Real.sqrt_pos.mpr (div_pos hΔ_pos (by positivity)))
  refine ⟨hp_pos, htend, r, hr_pos, fun ε hε_pos hε_le ↦ ?_⟩
  have htrunc := hbound ε (hε_le.trans (min_le_left _ _)) (abs_pos.mp hε_pos)
  have hsq : C * ε ^ 2 ≤ |(g - coordGrad J p) ⬝ᵥ dp| / 2 := by
    have hε_sq : ε ^ 2 ≤ |(g - coordGrad J p) ⬝ᵥ dp| / (2 * (C + 1)) := by
      have hle_sqrt : |ε| ≤ Real.sqrt (|(g - coordGrad J p) ⬝ᵥ dp| / (2 * (C + 1))) :=
        hε_le.trans (min_le_right _ _)
      have hsq' := pow_le_pow_left₀ (abs_nonneg ε) hle_sqrt 2
      rw [sq_abs, Real.sq_sqrt (div_nonneg hΔ_pos.le (by positivity))] at hsq'
      exact hsq'
    have hmul := mul_le_mul_of_nonneg_left hε_sq hC_nn
    have hle1 : C * (|(g - coordGrad J p) ⬝ᵥ dp| / (2 * (C + 1))) ≤
        |(g - coordGrad J p) ⬝ᵥ dp| / 2 := by
      rw [show C * (|(g - coordGrad J p) ⬝ᵥ dp| / (2 * (C + 1))) =
        (C / (C + 1)) * (|(g - coordGrad J p) ⬝ᵥ dp| / 2) by field_simp]
      exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    linarith
  have hsplit : centralDiffQuot J p dp ε - g ⬝ᵥ dp =
      (centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp) - (g - coordGrad J p) ⬝ᵥ dp := by
    rw [sub_dotProduct]; ring
  have hlow : |(g - coordGrad J p) ⬝ᵥ dp| / 2 ≤ |centralDiffQuot J p dp ε - g ⬝ᵥ dp| := by
    rw [hsplit]
    have hrev := abs_sub_abs_le_abs_sub ((g - coordGrad J p) ⬝ᵥ dp)
      (centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp)
    have heq' : |(g - coordGrad J p) ⬝ᵥ dp - (centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp)| =
        |(centralDiffQuot J p dp ε - coordGrad J p ⬝ᵥ dp) - (g - coordGrad J p) ⬝ᵥ dp| :=
      abs_sub_comm _ _
    linarith [hrev, heq', htrunc, hsq]
  rw [fdRelErr_apply]
  dsimp [plateau]
  calc |(g - coordGrad J p) ⬝ᵥ dp| / |g ⬝ᵥ dp| / 2
      = (|(g - coordGrad J p) ⬝ᵥ dp| / 2) / |g ⬝ᵥ dp| := by ring
    _ ≤ |centralDiffQuot J p dp ε - g ⬝ᵥ dp| / |g ⬝ᵥ dp| := by gcongr

end FiniteDifferenceTests

/-! ### 2. Four-Level Adjoint (Dot-Product) Test Protocol -/

section DotProductProtocol

/-- General matrix adjoint (dot-product) identity `\eqref{eq:dot_product_test}`:
`⟨M v, w⟩ = ⟨v, Mᵀ w⟩`. -/
theorem dotProduct_adjoint_test {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℝ) (w : ι → ℝ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- **Protocol Step 1 (Collocated stencil symmetry)**:
`⟨L_coll v₁, v₂⟩ = ⟨v₁, L_coll v₂⟩`. -/
theorem collocatedSpatialOp_dotProduct_symm (m : ℕ) (dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (v₁ v₂ : Fin m → ℝ) :
    (collocatedSpatialOp m dz c0Sq cm1Sq p *ᵥ v₁) ⬝ᵥ v₂ =
      v₁ ⬝ᵥ (collocatedSpatialOp m dz c0Sq cm1Sq p *ᵥ v₂) := by
  rw [dotProduct_adjoint_test, (isSymm_collocatedSpatialOp m dz c0Sq cm1Sq p).eq]

/-- **Protocol Step 1 (Staggered stencil symmetry)**:
`⟨L_stag v₁, v₂⟩ = ⟨v₁, L_stag v₂⟩`. -/
theorem staggeredSpatialOp_dotProduct_symm (m : ℕ) (dz : ℝ) (p : Fin (m + 1) → ℝ)
    (v₁ v₂ : Fin m → ℝ) :
    (staggeredSpatialOp m dz p *ᵥ v₁) ⬝ᵥ v₂ =
      v₁ ⬝ᵥ (staggeredSpatialOp m dz p *ᵥ v₂) := by
  rw [dotProduct_adjoint_test, (isSymm_staggeredSpatialOp m dz p).eq]

/-- **Protocol Step 2 (Collocated one-step adjoint test)**:
`⟨A_coll v, w⟩ = ⟨v, A_collᵀ w⟩`. -/
theorem collocatedStepMatrix_dotProduct_adjoint (m : ℕ) (dt dz c0Sq cm1Sq : ℝ) (p : Fin m → ℝ)
    (v w : Fin m ⊕ Fin m → ℝ) :
    (collocatedStepMatrix m dt dz c0Sq cm1Sq p *ᵥ v) ⬝ᵥ w =
      v ⬝ᵥ ((collocatedStepMatrix m dt dz c0Sq cm1Sq p)ᵀ *ᵥ w) :=
  dotProduct_adjoint_test _ v w

/-- **Protocol Step 2 (Staggered one-step adjoint test)** in reverse-order substep form
`A_stagᵀ = A₁ᵀ * A₂ᵀ`: `⟨A_stag v, w⟩ = ⟨v, (A₁ᵀ * A₂ᵀ) w⟩`. -/
theorem staggeredStepMatrix_dotProduct_adjoint (m : ℕ) (dt dz : ℝ) (p : Fin (m + 1) → ℝ)
    (v w : Fin m ⊕ Fin m → ℝ) :
    (staggeredStepMatrix m dt dz p *ᵥ v) ⬝ᵥ w =
      v ⬝ᵥ (((staggeredVelStepMatrix m dt dz p)ᵀ * (staggeredDispStepMatrix m dt)ᵀ) *ᵥ w) := by
  rw [dotProduct_adjoint_test, staggeredStepMatrix_def, Matrix.transpose_mul]

/-- **Protocol Step 3 (Collocated full-trajectory adjoint test)**:
`⟨(∂F_coll/∂x) v, w⟩ = ⟨v, (∂F_coll/∂x)ᵀ w⟩`, plus exact duality `-∂J/∂x ⬝ᵥ v` along
`collocatedAdjointSweep`. -/
theorem collocatedFullJacX_dotProduct_adjoint (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ)
    (v w : Fin N × (Fin m ⊕ Fin m) → ℝ) :
    (partialJacX (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p *ᵥ v) ⬝ᵥ w =
      v ⬝ᵥ ((partialJacX (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p)ᵀ *ᵥ w) :=
  dotProduct_adjoint_test _ v w

/-- Full-trajectory duality with the collocated backward sweep `collocatedAdjointSweep`:
`⟨(∂F_coll/∂x) v, lam⟩ = -∂J/∂x ⬝ᵥ v`. -/
theorem collocatedForwardSweep_backwardSweep_duality (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (J : (Fin N × (Fin m ⊕ Fin m) → ℝ) → (Fin m → ℝ) → ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin m → ℝ)
    (v : Fin N × (Fin m ⊕ Fin m) → ℝ) :
    let lam := Function.uncurry (collocatedAdjointSweep N m dt dz c0Sq cm1Sq J x p)
    (partialJacX (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p *ᵥ v) ⬝ᵥ lam =
      -(partialGradX J x p ⬝ᵥ v) := by
  intro lam
  have hadj : IsFirstOrderAdjoint J (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p lam := by
    dsimp [lam]; rw [← firstOrderAdjoint_collocatedResidual_eq_sweep N m dt dz c0Sq cm1Sq J x0 x p]
    exact isFirstOrderAdjoint_firstOrderAdjoint
      (isUnit_partialJacX_collocatedResidual N m dt dz c0Sq cm1Sq x0 x p)
  rw [isFirstOrderAdjoint_iff] at hadj
  rw [collocatedFullJacX_dotProduct_adjoint, hadj, dotProduct_neg, dotProduct_comm]

/-- **Protocol Step 3 (Staggered full-trajectory adjoint test)**:
`⟨(∂F_stag/∂x) v, w⟩ = ⟨v, (∂F_stag/∂x)ᵀ w⟩`. -/
theorem staggeredFullJacX_dotProduct_adjoint (N m : ℕ) (dt dz : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p : Fin (m + 1) → ℝ)
    (v w : Fin N × (Fin m ⊕ Fin m) → ℝ) :
    (partialJacX (staggeredResidual N m dt dz x0) x p *ᵥ v) ⬝ᵥ w =
      v ⬝ᵥ ((partialJacX (staggeredResidual N m dt dz x0) x p)ᵀ *ᵥ w) :=
  dotProduct_adjoint_test _ v w

/-- **Protocol Step 4 (Collocated parameter-Jacobian adjoint test)**:
`⟨(∂F_coll/∂p) δp, w⟩ = ⟨δp, (∂F_coll/∂p)ᵀ w⟩`. -/
theorem collocatedParamJac_dotProduct_adjoint (N m : ℕ) (dt dz c0Sq cm1Sq : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p dp : Fin m → ℝ)
    (w : Fin N × (Fin m ⊕ Fin m) → ℝ) :
    (partialJacU (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p *ᵥ dp) ⬝ᵥ w =
      dp ⬝ᵥ ((partialJacU (collocatedResidual N m dt dz c0Sq cm1Sq x0) x p)ᵀ *ᵥ w) :=
  dotProduct_adjoint_test _ dp w

/-- **Protocol Step 4 (Staggered parameter-Jacobian adjoint test)**:
`⟨(∂F_stag/∂p) δp, w⟩ = ⟨δp, (∂F_stag/∂p)ᵀ w⟩`. -/
theorem staggeredParamJac_dotProduct_adjoint (N m : ℕ) (dt dz : ℝ)
    (x0 : Fin m ⊕ Fin m → ℝ) (x : Fin N × (Fin m ⊕ Fin m) → ℝ) (p dp : Fin (m + 1) → ℝ)
    (w : Fin N × (Fin m ⊕ Fin m) → ℝ) :
    (partialJacU (staggeredResidual N m dt dz x0) x p *ᵥ dp) ⬝ᵥ w =
      dp ⬝ᵥ ((partialJacU (staggeredResidual N m dt dz x0) x p)ᵀ *ᵥ w) :=
  dotProduct_adjoint_test _ dp w

/-- **Complementarity of the adjoint and finite-difference tests** (Appendix A.2):
any pair `(M', M'ᵀ)` of mutually consistent wrong operators passes the dot-product test identically,
yet any gradient mismatch `(g' - ∇J(p)) ⬝ᵥ δp ≠ 0` is caught as a nonzero plateau in the
finite-difference test. -/
theorem consistent_wrong_pair_passes_dotProduct_fails_fd
    {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M' : Matrix ι κ ℝ) {J : (UIdx → ℝ) → ℝ} {g' p dp : UIdx → ℝ}
    (hJ : ContDiffAt ℝ 3 J p) (hg' : g' ⬝ᵥ dp ≠ 0) (hΔ : (g' - coordGrad J p) ⬝ᵥ dp ≠ 0) :
    (∀ (v : κ → ℝ) (w : ι → ℝ), (M' *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (M'ᵀ *ᵥ w)) ∧
      Tendsto (fun ε ↦ fdRelErr J g' p dp ε) (𝓝[≠] 0)
        (𝓝 (|(g' - coordGrad J p) ⬝ᵥ dp| / |g' ⬝ᵥ dp|)) ∧
      0 < |(g' - coordGrad J p) ⬝ᵥ dp| / |g' ⬝ᵥ dp| := by
  obtain ⟨hp, htend, _⟩ := fdRelErr_incorrect_plateau_of_contDiffAt hJ hg' hΔ
  exact ⟨fun v w ↦ dotProduct_adjoint_test M' v w, htend, hp⟩

end DotProductProtocol

/-! ### 3. Table A.1 Common Implementation Errors and Signatures -/

section Table1FailureSignatures

/-- **Table A.1 Row 1 (Sign error in adjoint right-hand side)**: when `∂J/∂p = 0` (`β = 0`),
replacing
the adjoint `lam` by `-lam` leaves the forward and Jacobian operators `(∂F/∂x, ∂F/∂p)` uncorrupted
(so Steps 1–4 pass), negates the computed gradient `g_bad = -∇Ĵ(p)`, forces the finite-difference
relative error `e(ε) → 2` as `ε → 0`, and makes `taylorRemainderAbs` slope-1 (`Θ(|ε|)`). -/
theorem table1_sign_error_signature {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {J : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p dp : UIdx → ℝ} {lam : XIdx → ℝ}
    (hF_ev : ∀ᶠ p' in 𝓝 p, F (xMap p') p' = 0)
    (hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (xMap p, p))
    (hF_diff : DifferentiableAt ℝ (Function.uncurry F) (xMap p, p))
    (hx_diff : DifferentiableAt ℝ xMap p)
    (hJ_cd : ContDiffAt ℝ 3 (fun p' ↦ J (xMap p') p') p)
    (hlam : IsFirstOrderAdjoint J F (xMap p) p lam)
    (hgradU_zero : partialGradU J (xMap p) p = 0)
    (hdir : coordGrad (fun p' ↦ J (xMap p') p') p ⬝ᵥ dp ≠ 0) :
    let Jred : (UIdx → ℝ) → ℝ := fun p' ↦ J (xMap p') p'
    let g_bad : UIdx → ℝ := (partialJacU F (xMap p) p)ᵀ *ᵥ (-lam) + partialGradU J (xMap p) p
    (∀ v w, (partialJacX F (xMap p) p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ ((partialJacX F (xMap p) p)ᵀ *ᵥ w)) ∧
      (∀ v w, (partialJacU F (xMap p) p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ ((partialJacU F (xMap p) p)ᵀ *ᵥ w)) ∧
      g_bad = -(coordGrad Jred p) ∧
      Tendsto (fun ε ↦ fdRelErr Jred g_bad p dp ε) (𝓝[≠] 0) (𝓝 2) ∧
      (∃ r > 0, ∀ ε : ℝ, 0 < |ε| → |ε| ≤ r →
        |coordGrad Jred p ⬝ᵥ dp| * |ε| ≤ taylorRemainderAbs Jred g_bad p dp ε) := by
  intro Jred g_bad
  have htrue : coordGrad Jred p = (partialJacU F (xMap p) p)ᵀ *ᵥ lam := by
    have h := coordGrad_reducedObjective_eq_adjoint hF_ev hJ_diff hF_diff hx_diff hlam
    simpa [Jred, reducedObjective_def, hgradU_zero] using h
  have hg_bad_eq : g_bad = -(coordGrad Jred p) := by
    dsimp [g_bad]; rw [hgradU_zero, add_zero, Matrix.mulVec_neg, htrue]
  have hg_ne : g_bad ⬝ᵥ dp ≠ 0 := by
    rw [hg_bad_eq, neg_dotProduct, neg_ne_zero]; exact hdir
  have hΔ : (g_bad - coordGrad Jred p) ⬝ᵥ dp = -(2 * (coordGrad Jred p ⬝ᵥ dp)) := by
    rw [hg_bad_eq, sub_dotProduct, neg_dotProduct]; ring
  have hΔ_ne : (g_bad - coordGrad Jred p) ⬝ᵥ dp ≠ 0 := by
    rw [hΔ]; exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hdir)
  have hplat : |(g_bad - coordGrad Jred p) ⬝ᵥ dp| / |g_bad ⬝ᵥ dp| = 2 := by
    rw [hΔ, hg_bad_eq, neg_dotProduct, abs_neg, abs_neg, abs_mul, abs_two, mul_div_assoc,
      div_self (abs_ne_zero.mpr hdir), mul_one]
  obtain ⟨_, htend, _⟩ := fdRelErr_incorrect_plateau_of_contDiffAt hJ_cd hg_ne hΔ_ne
  rw [hplat] at htend
  obtain ⟨r, hr_pos, hlin⟩ :=
    taylorRemainderAbs_incorrect_linear (hJ_cd.of_le (by norm_num)) hΔ_ne
  refine ⟨fun v w ↦ dotProduct_adjoint_test _ v w, fun v w ↦ dotProduct_adjoint_test _ v w,
    hg_bad_eq, htend, r, hr_pos, fun ε hε0 hεr ↦ ?_⟩
  have hlow := (hlin ε hε0 hεr).1
  rw [hΔ, abs_neg, abs_mul, abs_two] at hlow
  linarith

/-- **Table A.1 Row 2 (Transpose omitted on a non-symmetric block)**: if `M ≠ Mᵀ`, omitting the
transpose fails the dot-product test (`∃ v w, ⟨M v, w⟩ ≠ ⟨v, M w⟩`); instantiated concretely for
`collocatedStepMatrix` whenever `0 < m`, `dt ≠ 0`, `dz ≠ 0`, `0 < c0Sq, cm1Sq, p`. -/
theorem table1_omitted_transpose_signature {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hns : M ≠ Mᵀ) :
    ∃ v w : ι → ℝ, (M *ᵥ v) ⬝ᵥ w ≠ v ⬝ᵥ (M *ᵥ w) := by
  classical
  have hne : ∃ i j : ι, M i j ≠ Mᵀ i j := by
    by_contra hall
    push Not at hall
    exact hns (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i, j, hij⟩ := hne
  refine ⟨Pi.single j 1, Pi.single i 1, ?_⟩
  rw [dotProduct_single, mul_one, single_dotProduct, one_mul]
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Matrix.transpose_apply M i j]
  exact fun h ↦ hij h

/-- Non-symmetry instantiation of Table A.1 Row 2 on `collocatedStepMatrix`: when `0 < m`, `dt ≠ 0`,
`dz ≠ 0`, and speeds are positive, `collocatedStepMatrix ≠ (collocatedStepMatrix)ᵀ`, so omitting the
transpose fails the Step 2 dot-product test. -/
theorem table1_omitted_transpose_collocated {m : ℕ} (hm : 0 < m) {dt dz c0Sq cm1Sq : ℝ}
    (hdt : dt ≠ 0) (hdz : dz ≠ 0) (hc0 : 0 < c0Sq) (hcm1 : 0 < cm1Sq) {p : Fin m → ℝ}
    (hp : ∀ j, 0 < p j) :
    let A := collocatedStepMatrix m dt dz c0Sq cm1Sq p
    A ≠ Aᵀ ∧ ∃ v w : Fin m ⊕ Fin m → ℝ, (A *ᵥ v) ⬝ᵥ w ≠ v ⬝ᵥ (A *ᵥ w) := by
  intro A
  let e0 : Fin m := ⟨0, hm⟩
  have hns : A ≠ Aᵀ := by
    intro hsym
    have h01 := congrFun (congrFun hsym (Sum.inl e0)) (Sum.inr e0)
    have hA01 : A (Sum.inl e0) (Sum.inr e0) = dt := by
      simp [A, collocatedStepMatrix_apply]
    have hA10 : Aᵀ (Sum.inl e0) (Sum.inr e0) =
        dt * collocatedSpatialOp m dz c0Sq cm1Sq p e0 e0 := by
      simp [A, Matrix.transpose_apply, collocatedStepMatrix_apply]
    rw [hA01, hA10] at h01
    have hL1 : collocatedSpatialOp m dz c0Sq cm1Sq p e0 e0 = 1 :=
      mul_left_cancel₀ hdt (by simpa [mul_one] using h01.symm)
    have hneg := (posDef_neg_collocatedSpatialOp m hdz hc0 hcm1 hp).diag_pos (i := e0)
    simp only [Matrix.neg_apply, neg_pos] at hneg
    linarith
  exact ⟨hns, table1_omitted_transpose_signature hns⟩

/-- **Table A.1 Row 3 (Off-by-one time index in the backward sweep)**: for `N = n + 2 ≥ 2` and a
nonzero one-step operator `A ≠ 0` (`B = fun _ ↦ 1`, `A_sub = fun _ ↦ -A`), Step 2 passes
(`⟨A v, w⟩ = ⟨v, Aᵀ w⟩`), whereas omitting the backward subdiagonal coupling `Aᵀ` (an off-by-one
index shift reading `lam` without propagating `lam_{k+1}` back) fails Step 3 whenever `Aᵀ *ᵥ r₁ ≠ 0`
and alters the computed gradient. -/
theorem table1_off_by_one_time_index_signature {n : ℕ} {SIdx : Type*} [Fintype SIdx]
    [DecidableEq SIdx] (A : Matrix SIdx SIdx ℝ) (r : Fin (n + 2) → SIdx → ℝ)
    (hfail : Aᵀ *ᵥ r 1 ≠ 0) :
    let B : Fin (n + 2) → Matrix SIdx SIdx ℝ := fun _ ↦ 1
    let Asub : Fin (n + 2) → Matrix SIdx SIdx ℝ := fun _ ↦ -A
    (∀ v w : SIdx → ℝ, (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w)) ∧
      ¬ IsBackwardAdjointSweep B Asub r r ∧
      (blockLowerBidiag B Asub)ᵀ *ᵥ Function.uncurry r ≠ Function.uncurry r := by
  intro B Asub
  have hnot_sweep : ¬ IsBackwardAdjointSweep B Asub r r := by
    intro hs
    have hlt : (0 : Fin (n + 2)).1 + 1 < n + 2 := Nat.succ_lt_succ (Nat.zero_lt_succ n)
    have h0 := ((isBackwardAdjointSweep_iff B Asub r r).mp hs).2 0 hlt
    dsimp [B, Asub] at h0
    simp only [Matrix.transpose_one, Matrix.one_mulVec, Matrix.neg_mulVec] at h0
    have hzero : -(Aᵀ *ᵥ r 1) = 0 := by linear_combination h0
    exact hfail (neg_eq_zero.mp hzero)
  have hnot_sys : (blockLowerBidiag B Asub)ᵀ *ᵥ Function.uncurry r ≠ Function.uncurry r := by
    rwa [ne_eq, transpose_blockLowerBidiag_mulVec_eq_iff_isBackwardAdjointSweep]
  exact ⟨fun v w ↦ dotProduct_adjoint_test A v w, hnot_sweep, hnot_sys⟩

/-- **Table A.1 Row 4 (Boundary node treated differently forward and backward)**: perturbing the
left boundary speed `c0Sq_adj ≠ c0Sq` in `collocatedSpatialOp` leaves interior entries untouched
while creating a nonzero discrepancy proportional to `c0Sq_adj - c0Sq` at boundary node `0` in the
adjoint residual and a `p`-dependent finite-difference plateau. -/
theorem table1_boundary_mismatch_signature {m : ℕ} (hm : 0 < m) (dt dz c0Sq c0Sq_adj cm1Sq : ℝ)
    (hdz : dz ≠ 0) (hdt : dt ≠ 0) (hc_ne : c0Sq_adj ≠ c0Sq) (p : Fin m → ℝ)
    (lamV : Fin m → ℝ) (hlam0 : lamV ⟨0, hm⟩ ≠ 0) :
    let A_fwd := collocatedStepMatrix m dt dz c0Sq cm1Sq p
    let A_adj := collocatedStepMatrix m dt dz c0Sq_adj cm1Sq p
    ((A_adjᵀ - A_fwdᵀ) *ᵥ Sum.elim 0 lamV) (Sum.inl ⟨0, hm⟩) =
      -((c0Sq_adj - c0Sq) * dt / (2 * dz ^ 2) * lamV ⟨0, hm⟩) ∧
      ((A_adjᵀ - A_fwdᵀ) *ᵥ Sum.elim 0 lamV) (Sum.inl ⟨0, hm⟩) ≠ 0 ∧
      (∀ i : Fin m, i.1 ≠ 0 →
        ((A_adjᵀ - A_fwdᵀ) *ᵥ Sum.elim 0 lamV) (Sum.inl i) = 0) := by
  intro A_fwd A_adj
  have hc_pos : ∀ k : Fin (m + 2), k ≠ 0 →
      collocatedExtendedSpeed c0Sq_adj cm1Sq p k = collocatedExtendedSpeed c0Sq cm1Sq p k := by
    refine Fin.cases (fun h ↦ absurd rfl h) (fun r _ ↦ ?_)
    simp [collocatedExtendedSpeed_apply]
  have hdiff_face : ∀ r : Fin (m + 1),
      collocatedFaceCoeff c0Sq_adj cm1Sq p r - collocatedFaceCoeff c0Sq cm1Sq p r =
        if r = 0 then (c0Sq_adj - c0Sq) / 2 else 0 := by
    intro r
    rw [collocatedFaceCoeff_apply, collocatedFaceCoeff_apply, hc_pos r.succ (Fin.succ_ne_zero r)]
    by_cases hr : r = 0
    · subst hr; simp only [Fin.castSucc_zero, ↓reduceIte, collocatedExtendedSpeed_zero]; ring
    · have hr0 : r.castSucc ≠ 0 := fun h ↦ hr (Fin.ext (by
        simpa [Fin.val_castSucc] using congrArg Fin.val h))
      rw [hc_pos r.castSucc hr0, sub_self]; simp [hr]
  have hdiff_L : ∀ i j : Fin m,
      (collocatedSpatialOp m dz c0Sq_adj cm1Sq p - collocatedSpatialOp m dz c0Sq cm1Sq p) i j =
        if i.1 = 0 ∧ j.1 = 0 then -(c0Sq_adj - c0Sq) / (2 * dz ^ 2) else 0 := by
    intro i j
    rw [Matrix.sub_apply, collocatedSpatialOp_def, collocatedSpatialOp_def]
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub]
    have hR : (Matrix.diffBidiagMatrix m *
          Matrix.diagonal (collocatedFaceCoeff c0Sq_adj cm1Sq p) *
          (Matrix.diffBidiagMatrix m)ᵀ -
        Matrix.diffBidiagMatrix m *
          Matrix.diagonal (collocatedFaceCoeff c0Sq cm1Sq p) *
          (Matrix.diffBidiagMatrix m)ᵀ) =
        Matrix.diffBidiagMatrix m *
          Matrix.diagonal (fun r ↦ collocatedFaceCoeff c0Sq_adj cm1Sq p r -
            collocatedFaceCoeff c0Sq cm1Sq p r) *
          (Matrix.diffBidiagMatrix m)ᵀ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    rw [← Matrix.sub_apply, hR, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hdiff_face, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hR0 : ∀ s : Fin m, Matrix.diffBidiagMatrix m s 0 = if s.1 = 0 then 1 else 0 := fun s ↦ by
      rw [Matrix.diffBidiagMatrix_apply]
      by_cases hs : s.1 = 0
      · simp [hs]
      · simp [hs]
    rw [hR0 i, hR0 j]
    by_cases h0i : i.1 = 0 <;> by_cases h0j : j.1 = 0
    · simp only [h0i, h0j, ↓reduceIte, and_self]; ring
    · simp [h0i, h0j]
    · simp [h0i, h0j]
    · simp [h0i, h0j]
  have hmul : ∀ i : Fin m, ((A_adjᵀ - A_fwdᵀ) *ᵥ Sum.elim 0 lamV) (Sum.inl i) =
      if i.1 = 0 then -((c0Sq_adj - c0Sq) * dt / (2 * dz ^ 2) * lamV ⟨0, hm⟩) else 0 := by
    intro i
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    have h1 := congrFun (collocatedStepMatrix_transpose_mulVec m dt dz c0Sq_adj cm1Sq p 0 lamV)
      (Sum.inl i)
    have h2 := congrFun (collocatedStepMatrix_transpose_mulVec m dt dz c0Sq cm1Sq p 0 lamV)
      (Sum.inl i)
    simp only [Sum.elim_inl, zero_add] at h1 h2
    rw [h1, h2, ← Pi.sub_apply, ← smul_sub, ← Matrix.sub_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    simp_rw [hdiff_L i]
    by_cases h0 : i.1 = 0
    · simp only [h0, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp; ring
      · intro j _ hj; simp [show j.1 ≠ 0 from fun hj0 ↦ hj (Fin.ext hj0)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [h0, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
  refine ⟨by simpa using hmul ⟨0, hm⟩, ?_, fun i hi ↦ ?_⟩
  · rw [hmul ⟨0, hm⟩]; simp only [↓reduceIte, neg_ne_zero]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hc_ne) hdt)
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hdz))) hlam0
  · rw [hmul i]; simp [hi]

/-- **Table A.1 Row 5 (`∂J/∂p` regularization term omitted)**: dropping `∂J/∂p = (β / 2) • ∇R(p)`
leaves all state and parameter Jacobians intact (Steps 1–4 pass), while `fdRelErr` converges to a
plateau proportional to `|β|` when `β ≠ 0` and vanishes identically when `β = 0`. -/
theorem table1_omitted_reg_signature {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {Jdata : (XIdx → ℝ) → ℝ} {R : (UIdx → ℝ) → ℝ} {F : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {p dp : UIdx → ℝ} {lam : XIdx → ℝ} (β : ℝ)
    (hF_ev : ∀ᶠ p' in 𝓝 p, F (xMap p') p' = 0)
    (hJdata_diff : DifferentiableAt ℝ Jdata (xMap p))
    (hR_diff : DifferentiableAt ℝ R p)
    (hF_diff : DifferentiableAt ℝ (Function.uncurry F) (xMap p, p))
    (hx_diff : DifferentiableAt ℝ xMap p)
    (hJ_cd : ContDiffAt ℝ 3 (fun p' ↦ Jdata (xMap p') + (β / 2) * R p') p)
    (hlam : IsFirstOrderAdjoint (fun x' p' ↦ Jdata x' + (β / 2) * R p') F (xMap p) p lam)
    (hg_adj_ne : ((partialJacU F (xMap p) p)ᵀ *ᵥ lam) ⬝ᵥ dp ≠ 0) :
    let Jfull : (UIdx → ℝ) → ℝ := fun p' ↦ Jdata (xMap p') + (β / 2) * R p'
    let g_adj : UIdx → ℝ := (partialJacU F (xMap p) p)ᵀ *ᵥ lam
    (∀ v w, (partialJacX F (xMap p) p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ ((partialJacX F (xMap p) p)ᵀ *ᵥ w)) ∧
      (∀ v w, (partialJacU F (xMap p) p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ ((partialJacU F (xMap p) p)ᵀ *ᵥ w)) ∧
      (coordGrad Jfull p - g_adj) ⬝ᵥ dp = (β / 2) * (coordGrad R p ⬝ᵥ dp) ∧
      Tendsto (fun ε ↦ fdRelErr Jfull g_adj p dp ε) (𝓝[≠] 0)
        (𝓝 ((|β| / 2) * |coordGrad R p ⬝ᵥ dp| / |g_adj ⬝ᵥ dp|)) ∧
      (β = 0 → Tendsto (fun ε ↦ fdRelErr Jfull g_adj p dp ε) (𝓝[≠] 0) (𝓝 0)) := by
  intro Jfull g_adj
  have hJ_diff : DifferentiableAt ℝ
      (Function.uncurry fun x' p' ↦ Jdata x' + (β / 2) * R p') (xMap p, p) :=
    (hJdata_diff.comp (xMap p, p) differentiableAt_fst).fun_add
      ((hR_diff.comp (xMap p, p) differentiableAt_snd).const_mul (β / 2))
  have hgrad_full : coordGrad Jfull p = (β / 2) • coordGrad R p + g_adj := by
    have h := coordGrad_reducedObjective_eq_adjoint hF_ev hJ_diff hF_diff hx_diff hlam
    have hU : partialGradU (fun x' p' ↦ Jdata x' + (β / 2) * R p') (xMap p) p =
        (β / 2) • coordGrad R p := by
      rw [partialGradU_add_reg Jdata (fun p' ↦ (β / 2) * R p') (xMap p) p,
        coordGrad_const_mul (β / 2) hR_diff]
    simpa [Jfull, g_adj, reducedObjective_def, hU, add_comm] using h
  have hdiff_dot : (coordGrad Jfull p - g_adj) ⬝ᵥ dp = (β / 2) * (coordGrad R p ⬝ᵥ dp) := by
    rw [hgrad_full, add_sub_cancel_right, smul_dotProduct, smul_eq_mul]
  have hΔ_abs : |(g_adj - coordGrad Jfull p) ⬝ᵥ dp| / |g_adj ⬝ᵥ dp| =
      (|β| / 2) * |coordGrad R p ⬝ᵥ dp| / |g_adj ⬝ᵥ dp| := by
    rw [show g_adj - coordGrad Jfull p = -(coordGrad Jfull p - g_adj) by abel, neg_dotProduct,
      abs_neg, hdiff_dot, abs_mul, abs_div, abs_two]
  have htend : Tendsto (fun ε ↦ fdRelErr Jfull g_adj p dp ε) (𝓝[≠] 0)
      (𝓝 ((|β| / 2) * |coordGrad R p ⬝ᵥ dp| / |g_adj ⬝ᵥ dp|)) := by
    by_cases hΔ : (g_adj - coordGrad Jfull p) ⬝ᵥ dp = 0
    · have h0 : (|β| / 2) * |coordGrad R p ⬝ᵥ dp| / |g_adj ⬝ᵥ dp| = 0 := by
        rw [← hΔ_abs, hΔ, abs_zero, zero_div]
      have hcoord : g_adj ⬝ᵥ dp = coordGrad Jfull p ⬝ᵥ dp := by
        rw [sub_dotProduct, sub_eq_zero] at hΔ; exact hΔ
      have hcoord_ne : coordGrad Jfull p ⬝ᵥ dp ≠ 0 := hcoord ▸ hg_adj_ne
      rw [h0]
      simpa only [fdRelErr_def, hcoord] using
        tendsto_fdRelErr_zero_of_correct hJ_cd hcoord_ne
    · rw [← hΔ_abs]
      exact (fdRelErr_incorrect_plateau_of_contDiffAt hJ_cd hg_adj_ne hΔ).2.1
  refine ⟨fun v w ↦ dotProduct_adjoint_test _ v w, fun v w ↦ dotProduct_adjoint_test _ v w,
    hdiff_dot, htend, fun hβ ↦ ?_⟩
  simpa [hβ] using htend

/-- **Table A.1 Row 6 (Staggered half-step updates applied in the wrong order)**: applying
`A₂ᵀ * A₁ᵀ` instead of `(A₂ * A₁)ᵀ = A₁ᵀ * A₂ᵀ` fails the Step 2 one-step dot-product test
whenever `0 < m`, `dt ≠ 0`, `dz ≠ 0`, and `p > 0`. -/
theorem table1_staggered_wrong_order_signature {m : ℕ} (hm : 0 < m) {dt dz : ℝ}
    (hdt : dt ≠ 0) (hdz : dz ≠ 0) {p : Fin (m + 1) → ℝ} (hp : ∀ j, 0 < p j) :
    let A := staggeredStepMatrix m dt dz p
    let A₁ := staggeredVelStepMatrix m dt dz p
    let A₂ := staggeredDispStepMatrix m dt
    Aᵀ ≠ A₂ᵀ * A₁ᵀ ∧ ∃ v w : Fin m ⊕ Fin m → ℝ, (A *ᵥ v) ⬝ᵥ w ≠ v ⬝ᵥ ((A₂ᵀ * A₁ᵀ) *ᵥ w) := by
  intro A A₁ A₂
  have hne_mul : A₁ * A₂ ≠ A₂ * A₁ :=
    staggeredVelStepMatrix_mul_staggeredDispStepMatrix_ne_of_pos hm hdt hdz hp
  have hne_tr : Aᵀ ≠ A₂ᵀ * A₁ᵀ := by
    intro heq
    apply hne_mul
    have htr := congrArg Matrix.transpose heq
    simpa [A, staggeredStepMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
      using htr.symm
  have hdiff : ∃ i j : Fin m ⊕ Fin m, Aᵀ i j ≠ (A₂ᵀ * A₁ᵀ) i j := by
    by_contra hall
    push Not at hall
    exact hne_tr (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i, j, hij⟩ := hdiff
  refine ⟨hne_tr, Pi.single i 1, Pi.single j 1, ?_⟩
  rw [dotProduct_adjoint_test A (Pi.single i 1) (Pi.single j 1), single_dotProduct, one_mul,
    single_dotProduct, one_mul]
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hij

/-- **Table A.1 Row 7 (Adjoint of a different discretization used)**: a gradient `g_other` computed
from another consistent discretization `(M', M'ᵀ)` passes its own dot-product test while its
finite-difference relative error against `J_eval` plateaus at a discrepancy bounded by
`‖dp‖ * ‖g_other - coordGrad J_eval p‖ / |g_other ⬝ᵥ dp|` (typically `O(Δt)` or `O(Δz)`). -/
theorem table1_different_discretization_signature
    {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M_other : Matrix ι κ ℝ) {J_eval : (UIdx → ℝ) → ℝ} {g_other p dp : UIdx → ℝ}
    (hJ : ContDiffAt ℝ 3 J_eval p) (hg : g_other ⬝ᵥ dp ≠ 0)
    (hΔ : (g_other - coordGrad J_eval p) ⬝ᵥ dp ≠ 0) :
    let plateau := |(g_other - coordGrad J_eval p) ⬝ᵥ dp| / |g_other ⬝ᵥ dp|
    (∀ (v : κ → ℝ) (w : ι → ℝ), (M_other *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (M_otherᵀ *ᵥ w)) ∧
      0 < plateau ∧
      Tendsto (fun ε ↦ fdRelErr J_eval g_other p dp ε) (𝓝[≠] 0) (𝓝 plateau) ∧
      plateau ≤ (Fintype.card UIdx : ℝ) * ‖dp‖ * ‖g_other - coordGrad J_eval p‖ /
        |g_other ⬝ᵥ dp| := by
  intro plateau
  obtain ⟨hp_pos, htend, _⟩ := fdRelErr_incorrect_plateau_of_contDiffAt hJ hg hΔ
  have hcs : |(g_other - coordGrad J_eval p) ⬝ᵥ dp| ≤
      (Fintype.card UIdx : ℝ) * ‖dp‖ * ‖g_other - coordGrad J_eval p‖ := by
    rw [dotProduct]
    calc |∑ j : UIdx, (g_other j - coordGrad J_eval p j) * dp j|
        ≤ ∑ j : UIdx, |(g_other j - coordGrad J_eval p j) * dp j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : UIdx, ‖dp‖ * ‖g_other - coordGrad J_eval p‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul (norm_le_pi_norm dp j) (norm_le_pi_norm (g_other - coordGrad J_eval p) j)
            (abs_nonneg _) (norm_nonneg dp)
      _ = (Fintype.card UIdx : ℝ) * ‖dp‖ * ‖g_other - coordGrad J_eval p‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨fun v w ↦ dotProduct_adjoint_test M_other v w, hp_pos, htend, ?_⟩
  dsimp [plateau]
  exact div_le_div_of_nonneg_right hcs (abs_nonneg _)

/-- **Table A.1 Row 8 (Initial state `x⁰` given a spurious adjoint term)**: adding a spurious
initial-state sensitivity `x0Sens` (`x0Sens ⬝ᵥ dp ≠ 0`) to `coordGrad Jred p` passes all Steps 1–4
on `(∂F/∂x, ∂F/∂p)` while producing a nonzero FD plateau `|x0Sens ⬝ᵥ dp| / |g_bad ⬝ᵥ dp|` and
slope-1 Taylor remainder. -/
theorem table1_initial_state_adjoint_signature
    {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx] [DecidableEq UIdx]
    {Jred : (UIdx → ℝ) → ℝ} {Jx : Matrix XIdx XIdx ℝ} {Ju : Matrix XIdx UIdx ℝ}
    {p dp x0Sens : UIdx → ℝ} (hJ : ContDiffAt ℝ 3 Jred p)
    (hx0 : x0Sens ⬝ᵥ dp ≠ 0) (hg_bad : (coordGrad Jred p + x0Sens) ⬝ᵥ dp ≠ 0) :
    let g_bad := coordGrad Jred p + x0Sens
    (∀ v w, (Jx *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Jxᵀ *ᵥ w)) ∧
      (∀ v w, (Ju *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Juᵀ *ᵥ w)) ∧
      Tendsto (fun ε ↦ fdRelErr Jred g_bad p dp ε) (𝓝[≠] 0)
        (𝓝 (|x0Sens ⬝ᵥ dp| / |g_bad ⬝ᵥ dp|)) ∧
      0 < |x0Sens ⬝ᵥ dp| / |g_bad ⬝ᵥ dp| ∧
      (∃ r > 0, ∀ ε : ℝ, 0 < |ε| → |ε| ≤ r →
        (|x0Sens ⬝ᵥ dp| / 2) * |ε| ≤ taylorRemainderAbs Jred g_bad p dp ε) := by
  intro g_bad
  have hΔ : (g_bad - coordGrad Jred p) ⬝ᵥ dp = x0Sens ⬝ᵥ dp := by simp [g_bad]
  have hΔ_ne : (g_bad - coordGrad Jred p) ⬝ᵥ dp ≠ 0 := by rw [hΔ]; exact hx0
  obtain ⟨hp, htend, _⟩ := fdRelErr_incorrect_plateau_of_contDiffAt hJ hg_bad hΔ_ne
  obtain ⟨r, hr_pos, hlin⟩ :=
    taylorRemainderAbs_incorrect_linear (hJ.of_le (by norm_num)) hΔ_ne
  rw [hΔ] at hp htend
  refine ⟨fun v w ↦ dotProduct_adjoint_test Jx v w, fun v w ↦ dotProduct_adjoint_test Ju v w,
    htend, hp, r, hr_pos, fun ε hε0 hεr ↦ ?_⟩
  have h1 := (hlin ε hε0 hεr).1
  rwa [hΔ] at h1

/-- **Table A.1 Row 9 (Correct gradient, step `ε` too large vs asymptotic window)**: for the exact
gradient `g = coordGrad J p` with `J` $C^3$ at `p` and `g ⬝ᵥ dp ≠ 0`, Steps 1–4 pass and
`fdRelErr → 0` quadratically (`O(ε²)`), so shrinking `ε` monotonically defeats any coarse-step
truncation error without hitting a nonzero plateau. -/
theorem table1_step_size_window_signature {UIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    {J : (UIdx → ℝ) → ℝ} {p dp : UIdx → ℝ} (hJ : ContDiffAt ℝ 3 J p)
    (hdir : coordGrad J p ⬝ᵥ dp ≠ 0) :
    Tendsto (fun ε ↦ fdRelErr J (coordGrad J p) p dp ε) (𝓝[≠] 0) (𝓝 0) ∧
      (∃ C ≥ 0, ∃ r₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| ≤ r₀ →
        fdRelErr J (coordGrad J p) p dp ε ≤ (C / |coordGrad J p ⬝ᵥ dp|) * ε ^ 2) ∧
      ∀ δ > 0, ∃ r > 0, ∀ ε : ℝ, 0 < |ε| → |ε| ≤ r →
        fdRelErr J (coordGrad J p) p dp ε < δ := by
  have htend := tendsto_fdRelErr_zero_of_correct hJ hdir
  obtain ⟨C, hC_nn, r₀, hr₀_pos, hbound⟩ := exists_centralDiffQuot_quadratic_of_contDiffAt hJ dp
  refine ⟨htend, ⟨C, hC_nn, r₀, hr₀_pos, fun ε hε_pos hε_le ↦ ?_⟩, fun δ hδ ↦ ?_⟩
  · rw [fdRelErr_apply, div_le_iff₀ (abs_pos.mpr hdir)]
    exact (hbound ε hε_le (abs_pos.mp hε_pos)).trans_eq (by field_simp [abs_ne_zero.mpr hdir])
  have hev := Metric.tendsto_nhdsWithin_nhds.mp htend δ hδ
  obtain ⟨r, hr_pos, hball⟩ := hev
  refine ⟨r / 2, half_pos hr_pos, fun ε hε_pos hε_le ↦ ?_⟩
  have hmem : ε ∈ ({0}ᶜ : Set ℝ) := abs_pos.mp hε_pos
  have hdist : dist ε 0 < r := by rw [Real.dist_eq, sub_zero]; linarith
  have hres := hball hmem hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [fdRelErr_apply]; positivity)] at hres
  exact hres

end Table1FailureSignatures

/-! ### 4. End-to-End `m = 5`, `N = 3` Verification Witnesses -/

section EndToEndWitnesses

private lemma contDiff_quadMisfitObj_comp {XIdx OIdx UIdx : Type*}
    [Fintype XIdx] [Fintype OIdx] [Fintype UIdx]
    (H : Matrix OIdx XIdx ℝ) (d : OIdx → ℝ) (β : ℝ) {R : (UIdx → ℝ) → ℝ}
    (hR : ContDiff ℝ ⊤ R) {xMap : (UIdx → ℝ) → (XIdx → ℝ)} (hx : ContDiff ℝ ⊤ xMap) :
    ContDiff ℝ ⊤ (fun p' ↦ quadMisfitObj H d β R (xMap p') p') := by
  rw [contDiff_iff_contDiffAt]
  intro p'
  have hquad := contDiffAt_quadMisfitObj H d β R (hR.contDiffAt (x := p')) (x := xMap p')
  exact hquad.comp₂ (hx.contDiffAt (x := p')) (contDiffAt_id (x := p'))

/-- **End-to-end collocated verification witness (`m = 5`, `N = 3`)**: verifies all 4 dot-product
protocol tests, quadratic $O(\varepsilon^2)$ convergence of `fdRelErr` on the smooth `ContDiff ℝ ⊤`
reduced wave objective (`coordGrad Jred p 0 = 7 / 8 ≠ 0`), Table A.1's sign-error (`e(ε) → 2` when
`β = 0` or general nonzero plateau for `β = 2`), and Table A.1's `β = 2` omitted-regularization
plateau (`0` when `β = 0`). -/
theorem exists_collocated_verification_witness :
    let x0 : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (pluckedInitialGrid 6 2 1 5) 0
    let p : Fin 5 → ℝ := fun _ ↦ 1
    let dp : Fin 5 → ℝ := Pi.single 0 1
    let S : Finset (Fin 5) := {1, 3}
    let H := sensorObsMatrix 3 5 S
    let d : Fin 3 × {i : Fin 5 // i ∈ S} → ℝ := fun _ ↦ 0
    let J := quadMisfitObj H d 2 (firstDiffSmoothness 1)
    let Jred : (Fin 5 → ℝ) → ℝ := fun p' ↦ J (collocatedForwardTraj 3 5 1 1 1 1 x0 p') p'
    let x := collocatedForwardTraj 3 5 1 1 1 1 x0 p
    let lam := collocatedAdjointSweep 3 5 1 1 1 1 J x p
    let g := coordGrad Jred p
    (∀ v₁ v₂, (collocatedSpatialOp 5 1 1 1 p *ᵥ v₁) ⬝ᵥ v₂ =
        v₁ ⬝ᵥ (collocatedSpatialOp 5 1 1 1 p *ᵥ v₂)) ∧
      (∀ v w, (collocatedStepMatrix 5 1 1 1 1 p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ ((collocatedStepMatrix 5 1 1 1 1 p)ᵀ *ᵥ w)) ∧
      (∀ v w, (partialJacX (collocatedResidual 3 5 1 1 1 1 x0) x p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ ((partialJacX (collocatedResidual 3 5 1 1 1 1 x0) x p)ᵀ *ᵥ w)) ∧
      (∀ v w, (partialJacU (collocatedResidual 3 5 1 1 1 1 x0) x p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ ((partialJacU (collocatedResidual 3 5 1 1 1 1 x0) x p)ᵀ *ᵥ w)) ∧
      (∀ v, (partialJacX (collocatedResidual 3 5 1 1 1 1 x0) x p *ᵥ v) ⬝ᵥ
        Function.uncurry lam = -(partialGradX J x p ⬝ᵥ v)) ∧
      g ⬝ᵥ dp = 7 / 8 ∧
      Tendsto (fun ε ↦ fdRelErr Jred g p dp ε) (𝓝[≠] 0) (𝓝 0) ∧
      (∃ C ≥ 0, ∃ r > 0, ∀ ε : ℝ, |ε| ≤ r → ε ≠ 0 →
        |centralDiffQuot Jred p dp ε - g ⬝ᵥ dp| ≤ C * ε ^ 2) ∧
      Tendsto (fun ε ↦ fdRelErr Jred (-g) p dp ε) (𝓝[≠] 0) (𝓝 2) := by
  intro x0 p dp S H d J Jred x lam g
  have hcd : ContDiffAt ℝ 3 Jred p := ((contDiff_quadMisfitObj_comp H d 2
    (contDiff_firstDiffSmoothness 1) (contDiff_collocatedForwardTraj 3 5 1 1 1 1 x0)).of_le
    (by simp)).contDiffAt
  have hgrad0 : g 0 = 7 / 8 := exists_collocatedWave_fin3_fin5_witness.2.2.2.2.2.2.1
  have hgdp : g ⬝ᵥ dp = 7 / 8 := by
    dsimp [dp]; rw [dotProduct_single, mul_one, hgrad0]
  have hneg_ne : (-g) ⬝ᵥ dp ≠ 0 := by rw [neg_dotProduct, hgdp]; norm_num
  have hΔ_ne : (-g - coordGrad Jred p) ⬝ᵥ dp ≠ 0 := by
    rw [sub_dotProduct, neg_dotProduct]
    change -(g ⬝ᵥ dp) - g ⬝ᵥ dp ≠ 0
    rw [hgdp]; norm_num
  have hplat2 : |(-g - coordGrad Jred p) ⬝ᵥ dp| / |(-g) ⬝ᵥ dp| = 2 := by
    rw [sub_dotProduct, neg_dotProduct]
    change |(-(g ⬝ᵥ dp) - g ⬝ᵥ dp)| / |-(g ⬝ᵥ dp)| = 2
    rw [hgdp]; norm_num
  refine ⟨collocatedSpatialOp_dotProduct_symm 5 1 1 1 p,
    collocatedStepMatrix_dotProduct_adjoint 5 1 1 1 1 p,
    collocatedFullJacX_dotProduct_adjoint 3 5 1 1 1 1 x0 x p,
    collocatedParamJac_dotProduct_adjoint 3 5 1 1 1 1 x0 x p,
    collocatedForwardSweep_backwardSweep_duality 3 5 1 1 1 1 J x0 x p,
    hgdp, tendsto_fdRelErr_zero_of_correct hcd (by rw [hgdp]; norm_num),
    exists_centralDiffQuot_quadratic_of_contDiffAt hcd dp, ?_⟩
  have hpl := (fdRelErr_incorrect_plateau_of_contDiffAt hcd hneg_ne hΔ_ne).2.1
  rwa [hplat2] at hpl

private lemma staggered_witness_forwardStates :
    let x0 : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (pluckedInitialGrid 6 2 2 5) 0
    let p : Fin 6 → ℝ := fun j ↦ (j.1 : ℝ) + 1
    (∀ u : Fin 5 → ℝ, staggeredSpatialOp 5 1 p *ᵥ u =
        ![-(3 * u 0) + 2 * u 1, 2 * u 0 - 5 * u 1 + 3 * u 2, 3 * u 1 - 7 * u 2 + 4 * u 3,
          4 * u 2 - 9 * u 3 + 5 * u 4, 5 * u 3 - 11 * u 4]) ∧
      staggeredForwardState 5 (1 / 4) 1 x0 p 0 = Sum.elim ![1, 2, 3 / 2, 1, 1 / 2] 0 ∧
      staggeredForwardState 5 (1 / 4) 1 x0 p 1 =
        Sum.elim ![17 / 16, 57 / 32, 47 / 32, 31 / 32, 15 / 32]
          ![1 / 4, -7 / 8, -1 / 8, -1 / 8, -1 / 8] ∧
      staggeredForwardState 5 (1 / 4) 1 x0 p 2 =
        Sum.elim ![147 / 128, 181 / 128, 351 / 256, 29 / 32, 107 / 256]
          ![11 / 32, -47 / 32, -25 / 64, -1 / 4, -13 / 64] ∧
      staggeredForwardState 5 (1 / 4) 1 x0 p 3 =
        Sum.elim ![2449 / 2048, 4119 / 4096, 4773 / 4096, 3307 / 4096, 1487 / 4096]
          ![97 / 512, -1673 / 1024, -843 / 1024, -405 / 1024, -225 / 1024] := by
  intro x0 p
  have hu0 : pluckedInitialGrid 6 2 2 5 = ![1, 2, 3 / 2, 1, 1 / 2] := by
    ext i; fin_cases i <;> simp only [pluckedInitialGrid_apply, pluckedInitialShape_def] <;>
      norm_num
  have hL_act : ∀ u : Fin 5 → ℝ, staggeredSpatialOp 5 1 p *ᵥ u =
      ![-(3 * u 0) + 2 * u 1, 2 * u 0 - 5 * u 1 + 3 * u 2, 3 * u 1 - 7 * u 2 + 4 * u 3,
        4 * u 2 - 9 * u 3 + 5 * u 4, 5 * u 3 - 11 * u 4] := fun u ↦ by
    ext i; rw [Matrix.mulVec, dotProduct, staggeredSpatialOp_five]
    fin_cases i <;> simp [Fin.sum_univ_five, p] <;> ring
  have hst0 : staggeredForwardState 5 (1 / 4) 1 x0 p 0 =
      Sum.elim ![1, 2, 3 / 2, 1, 1 / 2] 0 := by simp [x0, hu0]
  have hst1 : staggeredForwardState 5 (1 / 4) 1 x0 p 1 =
      Sum.elim ![17 / 16, 57 / 32, 47 / 32, 31 / 32, 15 / 32]
        ![1 / 4, -7 / 8, -1 / 8, -1 / 8, -1 / 8] := by
    ext s; rw [staggeredForwardState_succ, hst0, staggeredStepMatrix_mulVec, hL_act]
    cases s with | inl i => fin_cases i <;> simp <;> norm_num | inr i =>
      fin_cases i <;> simp <;> norm_num
  have hst2 : staggeredForwardState 5 (1 / 4) 1 x0 p 2 =
      Sum.elim ![147 / 128, 181 / 128, 351 / 256, 29 / 32, 107 / 256]
        ![11 / 32, -47 / 32, -25 / 64, -1 / 4, -13 / 64] := by
    ext s; rw [staggeredForwardState_succ, hst1, staggeredStepMatrix_mulVec, hL_act]
    cases s with | inl i => fin_cases i <;> simp <;> norm_num | inr i =>
      fin_cases i <;> simp <;> norm_num
  have hst3 : staggeredForwardState 5 (1 / 4) 1 x0 p 3 =
      Sum.elim ![2449 / 2048, 4119 / 4096, 4773 / 4096, 3307 / 4096, 1487 / 4096]
        ![97 / 512, -1673 / 1024, -843 / 1024, -405 / 1024, -225 / 1024] := by
    ext s; rw [staggeredForwardState_succ, hst2, staggeredStepMatrix_mulVec, hL_act]
    cases s with | inl i => fin_cases i <;> simp <;> norm_num | inr i =>
      fin_cases i <;> simp <;> norm_num
  exact ⟨hL_act, hst0, hst1, hst2, hst3⟩

/-- **End-to-end staggered verification witness (`m = 5`, `N = 3`)**: verifies all 4 dot-product
protocol tests (with reverse substep transpose `A₁ᵀ * A₂ᵀ`), quadratic $O(\varepsilon^2)$
`centralDiffQuot` convergence on the heterogeneous `p = ![1, 2, 3, 4, 5, 6]` staggered reduced
objective, and explicit Step 2 failure of the wrong-order substep adjoint `A₂ᵀ * A₁ᵀ`. -/
theorem exists_staggered_verification_witness :
    let x0 : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (pluckedInitialGrid 6 2 2 5) 0
    let p : Fin 6 → ℝ := fun j ↦ (j.1 : ℝ) + 1
    let dp : Fin 6 → ℝ := Pi.single 0 1
    let S : Finset (Fin 5) := {1, 3}
    let H := sensorObsMatrix 3 5 S
    let d : Fin 3 × {i : Fin 5 // i ∈ S} → ℝ := fun _ ↦ 0
    let J := quadMisfitObj H d 2 (firstDiffSmoothness 1)
    let Jred : (Fin 6 → ℝ) → ℝ := fun p' ↦ J (staggeredForwardTraj 3 5 (1 / 4) 1 x0 p') p'
    let x := staggeredForwardTraj 3 5 (1 / 4) 1 x0 p
    let g := coordGrad Jred p
    (∀ v₁ v₂, (staggeredSpatialOp 5 1 p *ᵥ v₁) ⬝ᵥ v₂ =
        v₁ ⬝ᵥ (staggeredSpatialOp 5 1 p *ᵥ v₂)) ∧
      (∀ v w, (staggeredStepMatrix 5 (1 / 4) 1 p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ (((staggeredVelStepMatrix 5 (1 / 4) 1 p)ᵀ *
          (staggeredDispStepMatrix 5 (1 / 4))ᵀ) *ᵥ w)) ∧
      (∀ v w, (partialJacX (staggeredResidual 3 5 (1 / 4) 1 x0) x p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ ((partialJacX (staggeredResidual 3 5 (1 / 4) 1 x0) x p)ᵀ *ᵥ w)) ∧
      (∀ v w, (partialJacU (staggeredResidual 3 5 (1 / 4) 1 x0) x p *ᵥ v) ⬝ᵥ w =
        v ⬝ᵥ ((partialJacU (staggeredResidual 3 5 (1 / 4) 1 x0) x p)ᵀ *ᵥ w)) ∧
      g ⬝ᵥ dp ≠ 0 ∧
      Tendsto (fun ε ↦ fdRelErr Jred g p dp ε) (𝓝[≠] 0) (𝓝 0) ∧
      (∃ C ≥ 0, ∃ r > 0, ∀ ε : ℝ, |ε| ≤ r → ε ≠ 0 →
        |centralDiffQuot Jred p dp ε - g ⬝ᵥ dp| ≤ C * ε ^ 2) ∧
      (∃ v w : Fin 5 ⊕ Fin 5 → ℝ,
        (staggeredStepMatrix 5 (1 / 4) 1 p *ᵥ v) ⬝ᵥ w ≠
          v ⬝ᵥ (((staggeredDispStepMatrix 5 (1 / 4))ᵀ *
            (staggeredVelStepMatrix 5 (1 / 4) 1 p)ᵀ) *ᵥ w)) := by
  intro x0 p dp S H d J Jred x g
  have hcd : ContDiffAt ℝ 3 Jred p := ((contDiff_quadMisfitObj_comp H d 2
    (contDiff_firstDiffSmoothness 1) (contDiff_staggeredForwardTraj 3 5 (1 / 4) 1 x0)).of_le
    (by simp)).contDiffAt
  have hp_pos : ∀ j : Fin 6, 0 < p j := fun j ↦ by dsimp [p]; positivity
  obtain ⟨hL_act, hst0, hst1, hst2, hst3⟩ := staggered_witness_forwardStates
  have hJ_diff : DifferentiableAt ℝ (Function.uncurry J) (x, p) :=
    differentiableAt_quadMisfitObj H d 2 (firstDiffSmoothness 1)
      ((differentiable_firstDiffSmoothness 1).differentiableAt)
  let lam := firstOrderAdjoint J (staggeredResidual 3 5 (1 / 4) 1 x0) x p
  have hlam : IsFirstOrderAdjoint J (staggeredResidual 3 5 (1 / 4) 1 x0) x p lam :=
    isFirstOrderAdjoint_firstOrderAdjoint
      (isUnit_partialJacX_staggeredResidual 3 5 (1 / 4) 1 x0 x p)
  have hcomp := (isFirstOrderAdjoint_staggeredResidual_iff_components (n := 2) (1 / 4) 1 J x0 x p
    lam).mp hlam
  have hgX : ∀ k : Fin 3, ∀ i : Fin 5,
      partialGradX J x p (k, Sum.inl i) = if i ∈ S then x (k, Sum.inl i) else 0 := fun k i ↦ by
    dsimp only [J, H]
    by_cases hi : i ∈ S
    · rw [partialGradX_quadMisfitObj_sensor_observed 3 5 S d 2 (firstDiffSmoothness 1) x p k hi]
      simp [hi, d]
    · rw [partialGradX_quadMisfitObj_sensor_unobserved 3 5 S d 2 (firstDiffSmoothness 1) x p k hi]
      simp [hi]
  have hgV : ∀ k : Fin 3, ∀ i : Fin 5, partialGradX J x p (k, Sum.inr i) = 0 := fun k i ↦
    partialGradX_quadMisfitObj_sensor_velocity 3 5 S d 2 (firstDiffSmoothness 1) x p k i
  have h2last : (2 : Fin 3) = Fin.last 2 := rfl
  have hlam2_v : (fun i ↦ lam (2, Sum.inr i)) = 0 := by
    ext i; have hv := congrFun hcomp.1.2 i
    change lam (Fin.last 2, Sum.inr i) = -partialGradX J x p (Fin.last 2, Sum.inr i) at hv
    rw [← h2last] at hv; rw [hv, hgV 2 i, neg_zero]; rfl
  have hlam2_u : (fun i ↦ lam (2, Sum.inl i)) = ![0, -4119 / 4096, 0, -3307 / 4096, 0] := by
    ext i; have hu := congrFun hcomp.1.1 i
    change lam (Fin.last 2, Sum.inl i) = -partialGradX J x p (Fin.last 2, Sum.inl i) at hu
    rw [← h2last] at hu; rw [hu, hgX 2 i]
    have hx2 : (fun j ↦ x (2, Sum.inl j)) =
        ![2449 / 2048, 4119 / 4096, 4773 / 4096, 3307 / 4096, 1487 / 4096] := by
      ext j; change staggeredForwardState 5 (1 / 4) 1 x0 p 3 (Sum.inl j) = _; rw [hst3]; rfl
    rw [congrFun hx2 i]
    fin_cases i <;> simp [S] <;> norm_num
  have hlam1_v : (fun i ↦ lam (1, Sum.inr i)) = ![0, -4119 / 16384, 0, -3307 / 16384, 0] := by
    ext i; have hv := congrFun (hcomp.2 1).2 i
    change lam (1, Sum.inr i) =
      (1 / 4 : ℝ) * lam (2, Sum.inl i) + lam (2, Sum.inr i) - partialGradX J x p (1, Sum.inr i)
      at hv
    rw [hv, hgV 1 i, congrFun hlam2_v i, congrFun hlam2_u i]
    fin_cases i <;> simp <;> norm_num
  have hlam1_u : (fun i ↦ lam (1, Sum.inl i)) =
      ![-4119 / 32768, -137981 / 65536, -25585 / 65536, -82541 / 65536, -16535 / 65536] := by
    ext i; have hu := congrFun (hcomp.2 1).1 i
    change lam (1, Sum.inl i) =
      ((1 + (1 / 4) ^ 2 • staggeredSpatialOp 5 1 p) *ᵥ (fun j ↦ lam (2, Sum.inl j))) i +
        (((1 / 4) • staggeredSpatialOp 5 1 p) *ᵥ (fun j ↦ lam (2, Sum.inr j))) i -
        partialGradX J x p (1, Sum.inl i) at hu
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hlam2_u, hlam2_v,
      Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero, hL_act, hgX 1 i] at hu
    have hx1 : (fun j ↦ x (1, Sum.inl j)) =
        ![147 / 128, 181 / 128, 351 / 256, 29 / 32, 107 / 256] := by
      ext j; change staggeredForwardState 5 (1 / 4) 1 x0 p 2 (Sum.inl j) = _; rw [hst2]; rfl
    rw [hu, congrFun hx1 i, congrFun hlam2_u i]
    fin_cases i <;> simp [S] <;> norm_num
  have hlam0_v : (fun i ↦ lam (0, Sum.inr i)) =
      ![-4119 / 131072, -203885 / 262144, -25585 / 262144,
        -135453 / 262144, -16535 / 262144] := by
    ext i; have hv := congrFun (hcomp.2 0).2 i
    change lam (0, Sum.inr i) =
      (1 / 4 : ℝ) * lam (1, Sum.inl i) + lam (1, Sum.inr i) - partialGradX J x p (0, Sum.inr i)
      at hv
    rw [hv, hgV 0 i, congrFun hlam1_v i, congrFun hlam1_u i]
    fin_cases i <;> simp <;> norm_num
  have hlam0_u : (fun i ↦ lam (0, Sum.inl i)) =
      ![-32179 / 65536, -1574639 / 524288, -345933 / 262144,
        -651201 / 524288, -189985 / 262144] := by
    ext i; have hu := congrFun (hcomp.2 0).1 i
    change lam (0, Sum.inl i) =
      ((1 + (1 / 4) ^ 2 • staggeredSpatialOp 5 1 p) *ᵥ (fun j ↦ lam (1, Sum.inl j))) i +
        (((1 / 4) • staggeredSpatialOp 5 1 p) *ᵥ (fun j ↦ lam (1, Sum.inr j))) i -
        partialGradX J x p (0, Sum.inl i) at hu
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hlam1_u, hlam1_v,
      hL_act, hL_act, hgX 0 i] at hu
    have hx0 : (fun j ↦ x (0, Sum.inl j)) =
        ![17 / 16, 57 / 32, 47 / 32, 31 / 32, 15 / 32] := by
      ext j; change staggeredForwardState 5 (1 / 4) 1 x0 p 1 (Sum.inl j) = _; rw [hst1]; rfl
    rw [hu, congrFun hx0 i, congrFun hlam1_u i]
    fin_cases i <;> simp [S] <;> norm_num
  have hgrad0 : g 0 = -17170575 / 8388608 := by
    dsimp only [g, Jred]
    rw [coordGrad_staggeredForwardTraj_firstOrderAdjoint (1 / 4) 1 x0 J hJ_diff 0]
    have hreg0 : partialGradU J x p 0 = -2 := by
      dsimp only [J]
      rw [partialGradU_quadMisfitObj H d 2 (firstDiffSmoothness 1) x
        ((differentiable_firstDiffSmoothness 1).differentiableAt), Pi.smul_apply,
        coordGrad_firstDiffSmoothness]
      simp [p]
    have hdL0 : ∀ u : Fin 5 → ℝ, staggeredSpatialOpDeriv 5 1 0 *ᵥ u = ![-u 0, 0, 0, 0, 0] := by
      intro u; ext i; rw [Matrix.mulVec, dotProduct, staggeredSpatialOpDeriv_eq_vecMulVec]
      fin_cases i <;> simp [Matrix.vecMulVec_apply, Matrix.diffBidiagMatrix_apply]
    have hprev0 : (fun i ↦ timeMarchPrevState x0 x 0 (Sum.inl i)) =
        ![1, 2, 3 / 2, 1, 1 / 2] := by
      ext i; rw [timeMarchPrevState_zero]; exact congrFun (congrArg (· ∘ Sum.inl) hst0) i
    have hprev1 : (fun i ↦ timeMarchPrevState x0 x 1 (Sum.inl i)) =
        ![17 / 16, 57 / 32, 47 / 32, 31 / 32, 15 / 32] := by
      ext i; rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, timeMarchPrevState_succ]
      change staggeredForwardState 5 (1 / 4) 1 x0 p 1 (Sum.inl i) = _
      rw [hst1]; rfl
    have hprev2 : (fun i ↦ timeMarchPrevState x0 x 2 (Sum.inl i)) =
        ![147 / 128, 181 / 128, 351 / 256, 29 / 32, 107 / 256] := by
      ext i; rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, timeMarchPrevState_succ]
      change staggeredForwardState 5 (1 / 4) 1 x0 p 2 (Sum.inl i) = _
      rw [hst2]; rfl
    rw [hreg0, Fin.sum_univ_three]
    change -2 - (1 / 4 : ℝ) * (((1 / 4 : ℝ) • (fun i ↦ lam (0, Sum.inl i)) +
        (fun i ↦ lam (0, Sum.inr i))) ⬝ᵥ
        (staggeredSpatialOpDeriv 5 1 0 *ᵥ fun i ↦ timeMarchPrevState x0 x 0 (Sum.inl i)) +
      ((1 / 4 : ℝ) • (fun i ↦ lam (1, Sum.inl i)) + (fun i ↦ lam (1, Sum.inr i))) ⬝ᵥ
        (staggeredSpatialOpDeriv 5 1 0 *ᵥ fun i ↦ timeMarchPrevState x0 x 1 (Sum.inl i)) +
      ((1 / 4 : ℝ) • (fun i ↦ lam (2, Sum.inl i)) + (fun i ↦ lam (2, Sum.inr i))) ⬝ᵥ
        (staggeredSpatialOpDeriv 5 1 0 *ᵥ fun i ↦ timeMarchPrevState x0 x 2 (Sum.inl i))) =
      -17170575 / 8388608
    rw [hdL0, hdL0, hdL0, congrFun hprev0 0, congrFun hprev1 0, congrFun hprev2 0,
      hlam0_u, hlam0_v, hlam1_u, hlam1_v, hlam2_u, hlam2_v]
    simp [dotProduct, Fin.sum_univ_five]; norm_num
  have hgdp_ne : g ⬝ᵥ dp ≠ 0 := by
    have hgdp : g ⬝ᵥ dp = -17170575 / 8388608 := by
      dsimp [dp]; rw [dotProduct_single, mul_one, hgrad0]
    rw [hgdp]; norm_num
  refine ⟨staggeredSpatialOp_dotProduct_symm 5 1 p,
    staggeredStepMatrix_dotProduct_adjoint 5 (1 / 4) 1 p,
    staggeredFullJacX_dotProduct_adjoint 3 5 (1 / 4) 1 x0 x p,
    staggeredParamJac_dotProduct_adjoint 3 5 (1 / 4) 1 x0 x p,
    hgdp_ne,
    tendsto_fdRelErr_zero_of_correct hcd hgdp_ne,
    exists_centralDiffQuot_quadratic_of_contDiffAt hcd dp,
    (table1_staggered_wrong_order_signature (m := 5) (by norm_num) (by norm_num)
      one_ne_zero hp_pos).2⟩

end EndToEndWitnesses

end DiscreteAdjoint

end Papers.arxiv_2610_04789
