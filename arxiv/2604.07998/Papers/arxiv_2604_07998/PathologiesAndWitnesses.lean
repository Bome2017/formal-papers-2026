module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Kei Hirose, "Consistency
   of the Bayesian Information Criterion for Model Selection in Exploratory Factor Analysis",
   arXiv:2604.07998, https://arxiv.org/abs/2604.07998. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07998.Defs
public import Papers.arxiv_2604_07998.CovarianceCompactness
public import Papers.arxiv_2604_07998.LikelihoodAndPopulation
public import Papers.arxiv_2604_07998.MainConsistency

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Sufficient Quadratic Margin, Pathologies, and Joint Non-Vacuity Witness

This module formalizes Remark `rem:M3auto` (sufficient local quadratic margin around `Σ_0` and
automatic satisfaction of `(M2)`–`(M3)` under correct specification), Remark `rem:pathologies`
(explicit counterexamples showing failure of `(M2)` in 1D and failure of `(M3)` in 2D even when
`(M2)` holds), and a concrete non-degenerate joint non-vacuity witness for `MisspecAssumptions`
and `PenaltyConditions` under BIC on `p = 2` from Nguyen and Hirose (`arXiv:2604.07998`).

## Main declarations

- `Papers.arxiv_2604_07998.exists_quadMargin_at_self`: local quadratic margin of `Q(Σ)` around
  `Σ_0 ∈ 𝕊_{++}^p` (Remark `rem:M3auto`).
- `Papers.arxiv_2604_07998.misspecAssumptions_of_correctSpec`: automatic satisfaction of
  `(M2)` and `(M3)` under `(M1)` and correct specification `Σ_0 ∈ ℱ_{k_0}` (Remark `rem:M3auto`).
- `Papers.arxiv_2604_07998.pathology_M2_failure_1d`,
  `Papers.arxiv_2604_07998.pathology_M2_failure_1d_unique`: 1D counterexample showing failure of
  `(M2)`, uniqueness of the partner variance `σ_+ > 1`, and exact `O(n^{1/2})` empirical contrast
  fluctuation when two singleton models share the maximal population criterion value (Remark
  `rem:pathologies`).
- `Papers.arxiv_2604_07998.pathology_M3_failure_2d`: 2D curved covariance family showing quartic
  decay `O(t^4)` of `Q(Σ^*) - Q(γ(t))` alongside linear distance `‖γ(t) - Σ^*‖_F ≥ (1 / 2) |t|`,
  so `(M3)` fails even when `(M2)` holds with `𝒢_* = {Σ^*}` (Remark `rem:pathologies`).
- `Papers.arxiv_2604_07998.exists_nondegenerate_misspec_bic_witness`: concrete `p = 2`, `m = 2`,
  `q_max = 1` Rademacher product-measure witness satisfying `MisspecAssumptions`,
  `PenaltyConditions` under BIC, and strong order consistency jointly.

## Source correspondence

- Section 2.5 (`rem:M3auto`): `exists_quadMargin_at_self`, `misspecAssumptions_of_correctSpec`.
- Section 2.5 (`rem:pathologies`): `pathology_M2_failure_1d`, `pathology_M2_failure_1d_unique`,
  `pathology_M3_failure_2d`.
- Section 2.5 & Section 3 (`ass:miss`, `thm:main`, `cor:dense`):
  `exists_nondegenerate_misspec_bic_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2604_07998

/-! ### 1. Local Quadratic Margin and Correct Specification (`rem:M3auto`) -/

section LocalQuadraticMargin

private lemma one_fourth_sq_le_logDetScalar {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    (1 / 4 : ℝ) * (x - 1) ^ 2 ≤ PaperLib.Matrix.logDetScalar x := by
  let g : ℝ → ℝ := fun t ↦ t - 1 - (1 / 4 : ℝ) * (t - 1) ^ 2 - Real.log t
  have hg_diff : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g (1 - (1 / 2 : ℝ) * (t - 1) - t⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun u : ℝ ↦ u - 1 - (1 / 4 : ℝ) * (u - 1) ^ 2)
        (1 - (1 / 2 : ℝ) * (t - 1)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hsq : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
        hlin.pow 2
      convert hlin.sub (hsq.const_mul (1 / 4 : ℝ)) using 1
      ring
    exact h1.sub (Real.hasDerivAt_log ht0)
  have hg1 : g 1 = 0 := by simp [g]
  rw [PaperLib.Matrix.logDetScalar_def]
  suffices hnonneg : 0 ≤ g x by
    dsimp only [g] at hnonneg
    linarith
  rcases le_or_gt x 1 with hx1 | hx1
  · have hanti : AntitoneOn g (Ioc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
      · exact ((continuous_id.sub continuous_const).sub
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn.sub
          (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht.1)
      · intro t ht
        rw [interior_Ioc] at ht
        exact (hg_diff t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        rw [(hg_diff t ht.1).deriv]
        have ht_pos : 0 < t := ht.1
        have ht_lt : t < 1 := ht.2
        have hnum : -(t - 1) * (t - 2) ≤ 0 := by nlinarith
        have hdiv : -(t - 1) * (t - 2) / (2 * t) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
        have hid : 1 - (1 / 2 : ℝ) * (t - 1) - t⁻¹ = -(t - 1) * (t - 2) / (2 * t) := by
          field_simp [ht_pos.ne']
          ring
        linarith
    rw [← hg1]
    exact hanti ⟨hx0, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  · have hmono : MonotoneOn g (Icc (1 : ℝ) 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2) ?_ ?_ ?_
      · exact ((continuous_id.sub continuous_const).sub
          (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn.sub
          (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_diff t (lt_trans zero_lt_one ht.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_diff t (lt_trans zero_lt_one ht.1)).deriv]
        have ht_gt : 1 < t := ht.1
        have ht_lt : t < 2 := ht.2
        have hnum : 0 ≤ -(t - 1) * (t - 2) := by nlinarith
        have hdiv : 0 ≤ -(t - 1) * (t - 2) / (2 * t) :=
          div_nonneg hnum (by positivity)
        have hid : 1 - (1 / 2 : ℝ) * (t - 1) - t⁻¹ = -(t - 1) * (t - 2) / (2 * t) := by
          field_simp [(lt_trans zero_lt_one ht_gt).ne']
          ring
        linarith
    rw [← hg1]
    exact hmono ⟨le_rfl, one_le_two⟩ ⟨hx1.le, hx2⟩ hx1.le

private lemma frobenius_norm_one_fin (p : ℕ) :
    ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ = Real.sqrt p := by
  have hsq : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 = (p : ℝ) := by
    have hnn : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖₊ = NNReal.sqrt p := by
      simpa using Matrix.frobenius_nnNorm_one (n := Fin p) (α := ℝ)
    calc
      ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2
          = ((‖(1 : Matrix (Fin p) (Fin p) ℝ)‖₊ : ℝ)) ^ 2 := rfl
      _ = ((NNReal.sqrt p : ℝ)) ^ 2 := by rw [hnn]
      _ = (p : ℝ) := by exact_mod_cast NNReal.sq_sqrt p
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma frobenius_norm_unitary_le (p : ℕ) (U : Matrix.unitaryGroup (Fin p) ℝ) :
    ‖(U : Matrix (Fin p) (Fin p) ℝ)‖ ≤ Real.sqrt p := by
  have hsq : ‖(U : Matrix (Fin p) (Fin p) ℝ)‖ ^ 2 = (p : ℝ) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
      have htr : ((star U : Matrix (Fin p) (Fin p) ℝ) * (U : Matrix (Fin p) (Fin p) ℝ)).trace =
          (p : ℝ) := by
        rw [Unitary.coe_star_mul_self U, Matrix.trace_one, Fintype.card_fin]
      rw [← htr, Matrix.trace]
      simp_rw [Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.star_apply, sq]
    · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma frobenius_norm_diagonal_sq {p : ℕ} (d : Fin p → ℝ) :
    ‖Matrix.diagonal d‖ ^ 2 = ∑ i : Fin p, d i ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity

/-- **Remark `rem:M3auto` (local quadratic margin around `Σ_0`)**: for every positive-definite
covariance matrix `Σ_0 ∈ 𝕊_{++}^p`, there exist constants `c > 0` and `η > 0` such that
`Q(Σ) ≤ Q(Σ_0) - c ‖Σ - Σ_0‖_F^2` for every `Σ ∈ 𝕊_{++}^p` with `‖Σ - Σ_0‖_F < η`. -/
theorem exists_quadMargin_at_self {p : ℕ} {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀.PosDef) :
    ∃ c > 0, ∃ η > 0, ∀ S : Matrix (Fin p) (Fin p) ℝ, S.PosDef → ‖S - S₀‖ < η →
      popCriterion S₀ S ≤ popCriterion S₀ S₀ - c * ‖S - S₀‖ ^ 2 := by
  cases p with
  | zero =>
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun S _ _ ↦ ?_⟩
    have hEq : S = S₀ := Subsingleton.elim _ _
    subst hEq
    simp
  | succ p' =>
    let n := p' + 1
    obtain ⟨P, -, hP, hPSP, -⟩ :=
      hS₀.exists_simultaneous_conjTranspose_congruence_diag hS₀.isHermitian
    have hPh : IsUnit Pᴴ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact hP.star
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hPhdet : IsUnit Pᴴ.det := (Matrix.isUnit_iff_isUnit_det Pᴴ).mp hPh
    let K₁ : ℝ := (‖Pᴴ‖ + 1) * (‖P‖ + 1)
    let K₂ : ℝ := (‖Pᴴ⁻¹‖ + 1) * (‖P⁻¹‖ + 1)
    have hK₁ : 0 < K₁ := by positivity
    have hK₂ : 0 < K₂ := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos p')
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    let B : ℝ := 2 * Real.sqrt n * (n : ℝ) * K₁
    have hB : 0 < B := by positivity
    let η : ℝ := min (1 / (2 * K₁)) (1 / B)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    let D : ℝ := 2 * (n : ℝ) * (Real.sqrt n + 1 / 2) * K₂
    have hD : 0 < D := by positivity
    let c : ℝ := 1 / (8 * D ^ 2)
    have hc : 0 < c := by positivity
    refine ⟨c, hc, η, hη, fun S hS hdist ↦ ?_⟩
    let M : Matrix (Fin n) (Fin n) ℝ := Pᴴ * S * P
    have hM : M.PosDef := by
      rw [show M = star P * S * P by rw [Matrix.star_eq_conjTranspose]]
      exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hP).mpr hS
    have hM_sub : M - 1 = Pᴴ * (S - S₀) * P := by
      dsimp only [M]
      rw [← hPSP, Matrix.mul_sub, Matrix.sub_mul]
    have hM_norm_le : ‖M - 1‖ ≤ K₁ * ‖S - S₀‖ := by
      rw [hM_sub]
      calc
        ‖Pᴴ * (S - S₀) * P‖ ≤ ‖Pᴴ * (S - S₀)‖ * ‖P‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖Pᴴ‖ * ‖S - S₀‖) * ‖P‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = (‖Pᴴ‖ * ‖P‖) * ‖S - S₀‖ := by ring
        _ ≤ K₁ * ‖S - S₀‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp only [K₁]
          nlinarith [norm_nonneg Pᴴ, norm_nonneg P]
    have hS_sub : S - S₀ = Pᴴ⁻¹ * (M - 1) * P⁻¹ := by
      calc
        S - S₀ = 1 * (S - S₀) * 1 := by simp
        _ = (Pᴴ⁻¹ * Pᴴ) * (S - S₀) * (P * P⁻¹) := by
          rw [Pᴴ.nonsing_inv_mul hPhdet, P.mul_nonsing_inv hPdet]
        _ = Pᴴ⁻¹ * (Pᴴ * (S - S₀) * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Pᴴ⁻¹ * (M - 1) * P⁻¹ := by rw [← hM_sub]
    have hS_norm_le : ‖S - S₀‖ ≤ K₂ * ‖M - 1‖ := by
      rw [hS_sub]
      calc
        ‖Pᴴ⁻¹ * (M - 1) * P⁻¹‖ ≤ ‖Pᴴ⁻¹ * (M - 1)‖ * ‖P⁻¹‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖Pᴴ⁻¹‖ * ‖M - 1‖) * ‖P⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = (‖Pᴴ⁻¹‖ * ‖P⁻¹‖) * ‖M - 1‖ := by ring
        _ ≤ K₂ * ‖M - 1‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp only [K₂]
          nlinarith [norm_nonneg Pᴴ⁻¹, norm_nonneg P⁻¹]
    have hM_half : ‖M - 1‖ ≤ 1 / 2 := by
      have h1 : ‖S - S₀‖ < 1 / (2 * K₁) := lt_of_lt_of_le hdist (min_le_left _ _)
      have h2 : K₁ * ‖S - S₀‖ ≤ 1 / 2 := by
        have hmul := mul_lt_mul_of_pos_left h1 hK₁
        have hcancel : K₁ * (1 / (2 * K₁)) = 1 / 2 := by field_simp [hK₁.ne']
        linarith
      exact hM_norm_le.trans h2
    have hM_norm_bound : ‖M‖ ≤ Real.sqrt n + 1 / 2 := by
      have h1 : M = 1 + (M - 1) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans (by rw [frobenius_norm_one_fin]; linarith)
    have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    have hMinv_id : M⁻¹ = 1 - M⁻¹ * (M - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul M hMdet]
      abel
    have hMinv_norm : ‖M⁻¹‖ ≤ 2 * Real.sqrt n := by
      have h1 : ‖M⁻¹‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖M⁻¹ * (M - 1)‖ := by
        conv_lhs => rw [hMinv_id]
        exact norm_sub_le _ _
      have h2 : ‖M⁻¹ * (M - 1)‖ ≤ ‖M⁻¹‖ * (1 / 2) :=
        (Matrix.frobenius_norm_mul _ _).trans
          (mul_le_mul_of_nonneg_left hM_half (norm_nonneg _))
      rw [frobenius_norm_one_fin] at h1
      linarith
    have hMinv_sub_norm : ‖M⁻¹ - 1‖ ≤ 2 * Real.sqrt n * ‖M - 1‖ := by
      have hid : M⁻¹ - 1 = -(M⁻¹ * (M - 1)) := by
        have h1 : M⁻¹ - 1 = (1 - M⁻¹ * (M - 1)) - 1 := congrArg (fun X ↦ X - 1) hMinv_id
        rw [h1]
        exact sub_sub_cancel_left 1 _
      rw [hid, norm_neg]
      exact (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right hMinv_norm (norm_nonneg _))
    have hM_sub_le_Minv : ‖M - 1‖ ≤ (Real.sqrt n + 1 / 2) * ‖M⁻¹ - 1‖ := by
      have hid : M - 1 = -(M * (M⁻¹ - 1)) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_nonsing_inv M hMdet]
        abel
      rw [hid, norm_neg]
      exact (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right hM_norm_bound (norm_nonneg _))
    let μ : Fin n → ℝ := hM.inv.isHermitian.eigenvalues
    let U : Matrix.unitaryGroup (Fin n) ℝ := hM.inv.isHermitian.eigenvectorUnitary
    have hU_le : ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ ≤ Real.sqrt n := frobenius_norm_unitary_le n U
    have hUstar_le : ‖(star U : Matrix (Fin n) (Fin n) ℝ)‖ ≤ Real.sqrt n :=
      frobenius_norm_unitary_le n (star U)
    have hspec : M⁻¹ = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal μ *
        (star U : Matrix (Fin n) (Fin n) ℝ) := by
      have hs := hM.inv.isHermitian.spectral_theorem
      simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hs
      exact hs
    have hspec_sub : M⁻¹ - 1 = (U : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ μ i - 1) * (star U : Matrix (Fin n) (Fin n) ℝ) := by
      have hdiag_sub : Matrix.diagonal (fun i ↦ μ i - 1) = Matrix.diagonal μ - 1 := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hspec]
      have hu1 : (U : Matrix (Fin n) (Fin n) ℝ) * (star U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        Unitary.coe_mul_star_self U
      rw [hu1]
    have hdiag_eq : Matrix.diagonal (fun i ↦ μ i - 1) =
        (star U : Matrix (Fin n) (Fin n) ℝ) * (M⁻¹ - 1) * (U : Matrix (Fin n) (Fin n) ℝ) := by
      have hu2 : (star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        Unitary.coe_star_mul_self U
      calc
        Matrix.diagonal (fun i ↦ μ i - 1)
            = 1 * Matrix.diagonal (fun i ↦ μ i - 1) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) *
              Matrix.diagonal (fun i ↦ μ i - 1) *
              ((star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) := by
            rw [hu2]
        _ = (star U : Matrix (Fin n) (Fin n) ℝ) *
              ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ μ i - 1) *
                (star U : Matrix (Fin n) (Fin n) ℝ)) *
              (U : Matrix (Fin n) (Fin n) ℝ) := by
            simp only [Matrix.mul_assoc]
        _ = (star U : Matrix (Fin n) (Fin n) ℝ) * (M⁻¹ - 1) * (U : Matrix (Fin n) (Fin n) ℝ) := by
            rw [← hspec_sub]
    have hMinv_sub_le_diag : ‖M⁻¹ - 1‖ ≤ (n : ℝ) * ‖Matrix.diagonal (fun i ↦ μ i - 1)‖ := by
      rw [hspec_sub]
      calc
        ‖(U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ μ i - 1) *
            (star U : Matrix (Fin n) (Fin n) ℝ)‖
            ≤ ‖(U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ μ i - 1)‖ *
                ‖(star U : Matrix (Fin n) (Fin n) ℝ)‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖(U : Matrix (Fin n) (Fin n) ℝ)‖ * ‖Matrix.diagonal (fun i ↦ μ i - 1)‖) *
              ‖(star U : Matrix (Fin n) (Fin n) ℝ)‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (Real.sqrt n * ‖Matrix.diagonal (fun i ↦ μ i - 1)‖) * Real.sqrt n :=
            mul_le_mul (mul_le_mul_of_nonneg_right hU_le (norm_nonneg _)) hUstar_le
              (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        _ = (Real.sqrt n * Real.sqrt n) * ‖Matrix.diagonal (fun i ↦ μ i - 1)‖ := by ring
        _ = (n : ℝ) * ‖Matrix.diagonal (fun i ↦ μ i - 1)‖ := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have hdiag_le_Minv_sub : ‖Matrix.diagonal (fun i ↦ μ i - 1)‖ ≤ (n : ℝ) * ‖M⁻¹ - 1‖ := by
      rw [hdiag_eq]
      calc
        ‖(star U : Matrix (Fin n) (Fin n) ℝ) * (M⁻¹ - 1) * (U : Matrix (Fin n) (Fin n) ℝ)‖
            ≤ ‖(star U : Matrix (Fin n) (Fin n) ℝ) * (M⁻¹ - 1)‖ *
                ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖(star U : Matrix (Fin n) (Fin n) ℝ)‖ * ‖M⁻¹ - 1‖) *
              ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (Real.sqrt n * ‖M⁻¹ - 1‖) * Real.sqrt n :=
            mul_le_mul (mul_le_mul_of_nonneg_right hUstar_le (norm_nonneg _)) hU_le
              (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        _ = (Real.sqrt n * Real.sqrt n) * ‖M⁻¹ - 1‖ := by ring
        _ = (n : ℝ) * ‖M⁻¹ - 1‖ := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
    have hμ_le_two : ∀ i : Fin n, μ i ≤ 2 := by
      intro i
      have hentry : |μ i - 1| ≤ ‖Matrix.diagonal (fun j ↦ μ j - 1)‖ := by
        simpa only [Real.norm_eq_abs, Matrix.diagonal_apply_eq] using
          Matrix.norm_apply_le_frobenius_norm (Matrix.diagonal (fun j ↦ μ j - 1)) i i
      have h1 : |μ i - 1| ≤ B * ‖S - S₀‖ := by
        calc
          |μ i - 1| ≤ ‖Matrix.diagonal (fun j ↦ μ j - 1)‖ := hentry
          _ ≤ (n : ℝ) * ‖M⁻¹ - 1‖ := hdiag_le_Minv_sub
          _ ≤ (n : ℝ) * (2 * Real.sqrt n * ‖M - 1‖) :=
            mul_le_mul_of_nonneg_left hMinv_sub_norm hn_pos.le
          _ ≤ (n : ℝ) * (2 * Real.sqrt n * (K₁ * ‖S - S₀‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hM_norm_le (by positivity)) hn_pos.le
          _ = B * ‖S - S₀‖ := by dsimp only [B]; ring
      have h2 : B * ‖S - S₀‖ ≤ 1 := by
        have hlt : ‖S - S₀‖ < 1 / B := lt_of_lt_of_le hdist (min_le_right _ _)
        have hmul := mul_lt_mul_of_pos_left hlt hB
        rw [mul_one_div_cancel hB.ne'] at hmul
        exact hmul.le
      linarith [(abs_le.mp (h1.trans h2)).2]
    have hdiv_eq :
        PaperLib.Matrix.logDetDiv S₀ S =
          ∑ i : Fin n, PaperLib.Matrix.logDetScalar (μ i) := by
      have hcongr :
          PaperLib.Matrix.logDetDiv (Pᴴ * S₀ * Pᴴᴴ) (Pᴴ * S * Pᴴᴴ) =
            PaperLib.Matrix.logDetDiv S₀ S :=
        PaperLib.Matrix.PosDef.logDetDiv_congr hS₀ hS hPh
      have hMeq : Pᴴ * S * Pᴴᴴ = M := by simp [M]
      have hS₀eq : Pᴴ * S₀ * Pᴴᴴ = 1 := by simpa using hPSP
      rw [hS₀eq, hMeq] at hcongr
      rw [← hcongr, ← PaperLib.Matrix.PosDef.logDetDiv_one_right hM.inv]
      have hinv := PaperLib.Matrix.PosDef.logDetDiv_inv hM Matrix.PosDef.one
      simpa only [inv_one] using hinv.symm
    have hdiv_ge :
        (1 / 4 : ℝ) * ∑ i : Fin n, (μ i - 1) ^ 2 ≤ PaperLib.Matrix.logDetDiv S₀ S := by
      rw [hdiv_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        one_fourth_sq_le_logDetScalar (hM.inv.eigenvalues_pos i) (hμ_le_two i)
    have hS_le_D_diag : ‖S - S₀‖ ≤ D * ‖Matrix.diagonal (fun i ↦ μ i - 1)‖ := by
      have hcoef : K₂ * ((Real.sqrt n + 1 / 2) * (n : ℝ)) ≤ D := by
        have hprod_nn : 0 ≤ (n : ℝ) * (Real.sqrt n + 1 / 2) * K₂ := by positivity
        calc
          K₂ * ((Real.sqrt n + 1 / 2) * (n : ℝ))
              = 1 * ((n : ℝ) * (Real.sqrt n + 1 / 2) * K₂) := by ring
          _ ≤ 2 * ((n : ℝ) * (Real.sqrt n + 1 / 2) * K₂) :=
                mul_le_mul_of_nonneg_right (by norm_num) hprod_nn
          _ = D := by dsimp only [D]; ring
      calc
        ‖S - S₀‖ ≤ K₂ * ‖M - 1‖ := hS_norm_le
        _ ≤ K₂ * ((Real.sqrt n + 1 / 2) * ‖M⁻¹ - 1‖) :=
          mul_le_mul_of_nonneg_left hM_sub_le_Minv hK₂.le
        _ ≤ K₂ * ((Real.sqrt n + 1 / 2) * ((n : ℝ) * ‖Matrix.diagonal (fun i ↦ μ i - 1)‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMinv_sub_le_diag (by positivity)) hK₂.le
        _ = (K₂ * ((Real.sqrt n + 1 / 2) * (n : ℝ))) * ‖Matrix.diagonal (fun i ↦ μ i - 1)‖ := by
          ring
        _ ≤ D * ‖Matrix.diagonal (fun i ↦ μ i - 1)‖ :=
          mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
    have hS_sq_le : ‖S - S₀‖ ^ 2 ≤ D ^ 2 * ∑ i : Fin n, (μ i - 1) ^ 2 := by
      rw [← frobenius_norm_diagonal_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hS_le_D_diag 2
    have hdiv_quad : 2 * c * ‖S - S₀‖ ^ 2 ≤ PaperLib.Matrix.logDetDiv S₀ S := by
      have h1 : 2 * c * (D ^ 2 * ∑ i : Fin n, (μ i - 1) ^ 2) =
          (1 / 4 : ℝ) * ∑ i : Fin n, (μ i - 1) ^ 2 := by
        dsimp only [c]
        field_simp [hD.ne']
        ring
      calc
        2 * c * ‖S - S₀‖ ^ 2 ≤ 2 * c * (D ^ 2 * ∑ i : Fin n, (μ i - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hS_sq_le (by positivity)
        _ = (1 / 4 : ℝ) * ∑ i : Fin n, (μ i - 1) ^ 2 := h1
        _ ≤ PaperLib.Matrix.logDetDiv S₀ S := hdiv_ge
    rw [popCriterion_eq_neg_half_logDetDiv hS₀ hS, popCriterion_eq_neg_half_logDetDiv hS₀ hS₀,
      PaperLib.Matrix.PosDef.logDetDiv_self hS₀]
    linarith

/-- **Remark `rem:M3auto` (automatic `(M2)` and `(M3)` under correct specification)**: if `(M1)`
holds and the true covariance matrix `Σ_0` belongs to at least one candidate covariance class
`ℱ_{k_0}`, then `MisspecAssumptions` holds with `𝒢_* = {Σ_0}`. -/
theorem misspecAssumptions_of_correctSpec {Ω : Type*} [MeasurableSpace Ω]
    {p q_max m : ℕ} [NeZero m]
    [MeasurableSpace (EuclideanSpace ℝ (Fin p))]
    [OpensMeasurableSpace (EuclideanSpace ℝ (Fin p))]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {μ₀ : EuclideanSpace ℝ (Fin p)} {S₀ : Matrix (Fin p) (Fin p) ℝ}
    {params : FactorClassParams} {models : Fin m → FactorModelSpec p q_max}
    (hmeas : ∀ t : ℕ, Measurable (X t))
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (X t) (X 0) P P)
    (h4 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 4) P)
    (hmean : ∫ ω, X 0 ω ∂P = μ₀)
    (hS₀ : S₀.PosDef)
    (hcov : ∀ i j : Fin p, ∫ ω, (X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j) ∂P = S₀ i j)
    {k₀ : Fin m} (hk₀ : S₀ ∈ covClass params (models k₀)) :
    MisspecAssumptions P X μ₀ S₀ params models {S₀} := by
  have hpos : ∀ S ∈ unionCovClass params models, S.PosDef :=
    unionCovClass_subset_posDef params models
  obtain ⟨c, hc, η, hη, hmargin⟩ := exists_quadMargin_at_self hS₀
  refine
    { isProb := inferInstance
      meas := hmeas
      indep := hindep
      ident := hident
      fourthMoment := h4
      meanEq := hmean
      covPosDef := hS₀
      covEq := hcov
      commonSet_nonempty := Set.singleton_nonempty S₀
      commonSet_compact := isCompact_singleton
      commonSet_subset :=
        Set.singleton_subset_iff.mpr (covClass_subset_unionCovClass params models k₀ hk₀)
      commonSet_eq := fun _ hk ↦
        pseudoTrueSet_eq_singleton_of_mem_covClass params models hS₀ hpos hk₀ hk
      quadMargin := fun k _ ↦ ?_ }
  refine ⟨c, hc, η, hη, fun S hS hdist ↦ ?_⟩
  rw [Metric.infDist_singleton, dist_eq_norm] at hdist ⊢
  rw [maxPseudoTrueValue_eq_of_mem_covClass params models hS₀ hpos hk₀]
  exact hmargin S (posDef_of_mem_covClass hS) hdist

end LocalQuadraticMargin

/-! ### 2. Pathology 1: Failure of `(M2)` in One Dimension (`rem:pathologies`) -/

section PathologyM2

private lemma posDef_diagonal_one {σ : ℝ} (hσ : 0 < σ) :
    (Matrix.diagonal fun _ : Fin 1 ↦ σ).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro _
  exact hσ

private lemma popCriterion_one_diagonal {σ : ℝ} (hσ : 0 < σ) :
    popCriterion (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal fun _ : Fin 1 ↦ σ) =
      -(1 / 2) * (Real.log σ + σ⁻¹) := by
  have hinv_diag : (Matrix.diagonal fun _ : Fin 1 ↦ σ)⁻¹ =
      Matrix.diagonal fun _ : Fin 1 ↦ σ⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ hσ.ne']
  rw [popCriterion_def, Matrix.det_diagonal, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, hinv_diag, Matrix.one_mul, Matrix.trace_diagonal]
  simp

private lemma profiledLogLik_one_diagonal {Ω : Type*}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ω : Ω) {σ : ℝ} (hσ : 0 < σ) :
    profiledLogLik X n ω (Matrix.diagonal fun _ : Fin 1 ↦ σ) =
      -((n : ℝ) / 2) * (Real.log σ + sampleCov X n ω 0 0 * σ⁻¹) := by
  have hinv_diag : (Matrix.diagonal fun _ : Fin 1 ↦ σ)⁻¹ =
      Matrix.diagonal fun _ : Fin 1 ↦ σ⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ hσ.ne']
  rw [profiledLogLik_def, Matrix.det_diagonal, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, hinv_diag]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]

private lemma exists_gt_one_log_add_inv_eq {σ_minus : ℝ} (h0 : 0 < σ_minus) (h1 : σ_minus < 1) :
    ∃ σ_plus : ℝ, 1 < σ_plus ∧
      Real.log σ_plus + σ_plus⁻¹ = Real.log σ_minus + σ_minus⁻¹ := by
  let g : ℝ → ℝ := fun x ↦ Real.log x + x⁻¹
  have hgt1 : 1 < g σ_minus := by
    have hinv_gt : 1 < σ_minus⁻¹ := (one_lt_inv₀ h0).mpr h1
    have hlog_lt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h0) hinv_gt.ne'
    rw [Real.log_inv] at hlog_lt
    dsimp only [g]
    linarith
  let B : ℝ := Real.exp (g σ_minus + 1)
  have hB_gt1 : 1 < B := by
    dsimp only [B]
    rw [Real.one_lt_exp_iff]
    linarith
  have hB_gt : g σ_minus < g B := by
    dsimp only [g, B]
    rw [Real.log_exp]
    have hexp_pos : 0 < (Real.exp (g σ_minus + 1))⁻¹ := by positivity
    linarith
  have hg_cont : ContinuousOn g (Set.Icc 1 B) := by
    refine (Real.continuousOn_log.mono ?_).add (continuousOn_inv₀.mono ?_)
    · intro x hx
      exact (lt_of_lt_of_le zero_lt_one hx.1).ne'
    · intro x hx
      exact (lt_of_lt_of_le zero_lt_one hx.1).ne'
  have hmem : g σ_minus ∈ Set.Icc (g 1) (g B) := by
    refine ⟨?_, hB_gt.le⟩
    dsimp only [g]
    simp only [Real.log_one, inv_one, zero_add]
    exact hgt1.le
  obtain ⟨σ_plus, hσ_mem, hσ_eq⟩ := intermediate_value_Icc hB_gt1.le hg_cont hmem
  have hσ_ne1 : σ_plus ≠ 1 := by
    rintro rfl
    dsimp only [g] at hσ_eq
    simp at hσ_eq
    linarith
  exact ⟨σ_plus, lt_of_le_of_ne hσ_mem.1 hσ_ne1.symm, hσ_eq⟩

/-- **Remark `rem:pathologies` (failure of `(M2)` in 1D)**: for `p = 1`, `Σ_0 = 1`, and any
`σ_- ∈ (0, 1)`, there exists a unique partner `σ_+ > 1` with `Q(σ_+) = Q(σ_-)`. For the two
singleton covariance classes `ℱ_1 = {σ_-}` and `ℱ_2 = {σ_+}`, both models attain the same
maximal population criterion (`K_* = {1, 2}`), their pseudo-true sets are disjoint (`(M2)` fails),
and `T_{1,n} - T_{2,n} = -(n / 2)(S_n - 1)(σ_-⁻¹ - σ_+⁻¹)` with `σ_-⁻¹ - σ_+⁻¹ ≠ 0`. -/
theorem pathology_M2_failure_1d {σ_minus : ℝ} (h0 : 0 < σ_minus) (h1 : σ_minus < 1) :
    ∃ σ_plus : ℝ, 1 < σ_plus ∧
      let S₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
      let S_minus : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ : Fin 1 ↦ σ_minus
      let S_plus : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ : Fin 1 ↦ σ_plus
      let F₁ : Set (Matrix (Fin 1) (Fin 1) ℝ) := {S_minus}
      let F₂ : Set (Matrix (Fin 1) (Fin 1) ℝ) := {S_plus}
      S_minus.PosDef ∧ S_plus.PosDef ∧
      sSup (popCriterion S₀ '' F₁) = sSup (popCriterion S₀ '' F₂) ∧
      {S ∈ F₁ | popCriterion S₀ S = sSup (popCriterion S₀ '' F₁)} ≠
        {S ∈ F₂ | popCriterion S₀ S = sSup (popCriterion S₀ '' F₂)} ∧
      σ_minus⁻¹ - σ_plus⁻¹ ≠ 0 ∧
      ∀ {Ω : Type*} (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (n : ℕ) (ω : Ω),
        sSup (profiledLogLik X n ω '' F₁) - sSup (profiledLogLik X n ω '' F₂) =
          -((n : ℝ) / 2) * (sampleCov X n ω 0 0 - 1) * (σ_minus⁻¹ - σ_plus⁻¹) := by
  obtain ⟨σ_plus, hplus_gt1, hlog_eq⟩ := exists_gt_one_log_add_inv_eq h0 h1
  have hplus_pos : 0 < σ_plus := zero_lt_one.trans hplus_gt1
  refine ⟨σ_plus, hplus_gt1, ?_⟩
  intro S₀ S_minus S_plus F₁ F₂
  have hQ_minus : popCriterion S₀ S_minus = -(1 / 2) * (Real.log σ_minus + σ_minus⁻¹) :=
    popCriterion_one_diagonal h0
  have hQ_plus : popCriterion S₀ S_plus = -(1 / 2) * (Real.log σ_plus + σ_plus⁻¹) :=
    popCriterion_one_diagonal hplus_pos
  have hV_eq : sSup (popCriterion S₀ '' F₁) = sSup (popCriterion S₀ '' F₂) := by
    simp only [F₁, F₂, Set.image_singleton, csSup_singleton, hQ_minus, hQ_plus, hlog_eq]
  have hS_ne : S_minus ≠ S_plus := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [S_minus, S_plus] at h00
    linarith
  have hG_ne : {S ∈ F₁ | popCriterion S₀ S = sSup (popCriterion S₀ '' F₁)} ≠
      {S ∈ F₂ | popCriterion S₀ S = sSup (popCriterion S₀ '' F₂)} := by
    have hG₁ : {S ∈ F₁ | popCriterion S₀ S = sSup (popCriterion S₀ '' F₁)} = {S_minus} := by
      ext S
      simp only [F₁, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.image_singleton, csSup_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    have hG₂ : {S ∈ F₂ | popCriterion S₀ S = sSup (popCriterion S₀ '' F₂)} = {S_plus} := by
      ext S
      simp only [F₂, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.image_singleton, csSup_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    rw [hG₁, hG₂]
    intro heq
    exact hS_ne (Set.singleton_eq_singleton_iff.mp heq)
  have hinv_ne : σ_minus⁻¹ - σ_plus⁻¹ ≠ 0 := by
    have hinv_plus_lt : σ_plus⁻¹ < 1 := inv_lt_one_of_one_lt₀ hplus_gt1
    have hinv_minus_gt : 1 < σ_minus⁻¹ := (one_lt_inv₀ h0).mpr h1
    linarith
  refine ⟨posDef_diagonal_one h0, posDef_diagonal_one hplus_pos, hV_eq, hG_ne, hinv_ne, ?_⟩
  intro Ω X n ω
  simp only [F₁, F₂, Set.image_singleton, csSup_singleton]
  rw [profiledLogLik_one_diagonal X n ω h0, profiledLogLik_one_diagonal X n ω hplus_pos]
  have hlog_diff : Real.log σ_minus - Real.log σ_plus = σ_plus⁻¹ - σ_minus⁻¹ := by linarith
  calc
    -((n : ℝ) / 2) * (Real.log σ_minus + sampleCov X n ω 0 0 * σ_minus⁻¹) -
        (-((n : ℝ) / 2) * (Real.log σ_plus + sampleCov X n ω 0 0 * σ_plus⁻¹))
        = -((n : ℝ) / 2) * ((Real.log σ_minus - Real.log σ_plus) +
            sampleCov X n ω 0 0 * (σ_minus⁻¹ - σ_plus⁻¹)) := by ring
    _ = -((n : ℝ) / 2) * ((σ_plus⁻¹ - σ_minus⁻¹) +
            sampleCov X n ω 0 0 * (σ_minus⁻¹ - σ_plus⁻¹)) := by rw [hlog_diff]
    _ = -((n : ℝ) / 2) * (sampleCov X n ω 0 0 - 1) * (σ_minus⁻¹ - σ_plus⁻¹) := by ring

private lemma strictMonoOn_log_add_inv_Ioi_one :
    StrictMonoOn (fun x : ℝ ↦ Real.log x + x⁻¹) (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) ?_ ?_
  · refine (Real.continuousOn_log.mono ?_).add (continuousOn_inv₀.mono ?_)
    · intro x hx
      exact (lt_trans zero_lt_one hx).ne'
    · intro x hx
      exact (lt_trans zero_lt_one hx).ne'
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log t + t⁻¹) (x⁻¹ + -(x ^ 2)⁻¹) x :=
      (Real.hasDerivAt_log hx0).add (hasDerivAt_inv hx0)
    rw [hderiv.deriv]
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hpos : 0 < (x - 1) / x ^ 2 := div_pos (sub_pos.mpr hx) (sq_pos_of_pos hx_pos)
    have hid : x⁻¹ + -(x ^ 2)⁻¹ = (x - 1) / x ^ 2 := by
      field_simp [hx0]
      ring
    linarith

/-- **Remark `rem:pathologies` (uniqueness of `σ_+ > 1`)**: the partner variance `σ_+ > 1`
satisfying `Q(σ_+) = Q(σ_-)` in `pathology_M2_failure_1d` is unique. -/
theorem pathology_M2_failure_1d_unique {σ_minus : ℝ} (h0 : 0 < σ_minus) (h1 : σ_minus < 1) :
    ∃! σ_plus : ℝ, 1 < σ_plus ∧
      popCriterion (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal fun _ : Fin 1 ↦ σ_plus) =
        popCriterion (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal fun _ : Fin 1 ↦ σ_minus) := by
  obtain ⟨σ_plus, hplus_gt1, hlog_eq⟩ := exists_gt_one_log_add_inv_eq h0 h1
  refine ⟨σ_plus, ⟨hplus_gt1, ?_⟩, ?_⟩
  · rw [popCriterion_one_diagonal (zero_lt_one.trans hplus_gt1),
      popCriterion_one_diagonal h0, hlog_eq]
  · rintro y ⟨hy1, hy_eq⟩
    rw [popCriterion_one_diagonal (zero_lt_one.trans hy1),
      popCriterion_one_diagonal h0] at hy_eq
    have hy_log : Real.log y + y⁻¹ = Real.log σ_minus + σ_minus⁻¹ := by linarith
    exact strictMonoOn_log_add_inv_Ioi_one.injOn hy1 hplus_gt1 (hy_log.trans hlog_eq.symm)

end PathologyM2

/-! ### 3. Pathology 2: Failure of `(M3)` Under Common `{Σ^*}` in Dimension `p ≥ 2` -/

section PathologyM3

private lemma exp_quartic_combo_bounds {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (1 / 8 : ℝ) * t ^ 4 ≤
      (-t ^ 2 - t ^ 3 / 3) - t +
        (1 / 2) * Real.exp (t ^ 2 + t ^ 3 / 3) + Real.exp t - 3 / 2 ∧
    (-t ^ 2 - t ^ 3 / 3) - t +
        (1 / 2) * Real.exp (t ^ 2 + t ^ 3 / 3) + Real.exp t - 3 / 2 ≤
      (1 / 2 : ℝ) * t ^ 4 := by
  have ht_bounds := abs_le.mp ht
  have ht_sq_le : t ^ 2 ≤ 1 / 4 := by nlinarith
  have ht_abs_cube : |t| ^ 3 ≤ (1 / 2) * t ^ 2 := by
    calc
      |t| ^ 3 = |t| * t ^ 2 := by rw [pow_succ', sq_abs]
      _ ≤ (1 / 2) * t ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  have ht_abs_fifth : |t| ^ 5 ≤ (1 / 2) * t ^ 4 := by
    calc
      |t| ^ 5 = |t| * t ^ 4 := by
        have h4 : |t| ^ 4 = t ^ 4 := by
          calc
            |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
            _ = (t ^ 2) ^ 2 := by rw [sq_abs]
            _ = t ^ 4 := by ring
        rw [pow_succ', h4]
      _ ≤ (1 / 2) * t ^ 4 := mul_le_mul_of_nonneg_right ht (by positivity)
  set x : ℝ := t ^ 2 + t ^ 3 / 3
  have hx_le_t2 : |x| ≤ 2 * t ^ 2 := by
    have h1 : |t ^ 3| = |t| ^ 3 := abs_pow t 3
    have hsq_nn : 0 ≤ t ^ 2 := sq_nonneg t
    calc
      |x| ≤ |t ^ 2| + |t ^ 3 / 3| := abs_add_le _ _
      _ = t ^ 2 + |t| ^ 3 / 3 := by
            rw [abs_of_nonneg hsq_nn, abs_div, h1, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ t ^ 2 + ((1 / 2) * t ^ 2) / 3 := by linarith
      _ ≤ 2 * t ^ 2 := by linarith
  have hx_abs : |x| ≤ 1 / 2 := by linarith
  have hx_fifth : |x| ^ 5 ≤ (1 / 2 : ℝ) * t ^ 4 := by
    calc
      |x| ^ 5 = |x| ^ 3 * |x| ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) ^ 3 * (2 * t ^ 2) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx_abs 3)
              (pow_le_pow_left₀ (abs_nonneg _) hx_le_t2 2) (sq_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * t ^ 4 := by ring
  have hb_t := Real.exp_bound (x := t) (n := 5) (le_trans ht (by norm_num))
  have hb_x := Real.exp_bound (x := x) (n := 5) (le_trans hx_abs (by norm_num))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb_t hb_x
  norm_num at hb_t hb_x
  have hb_t_abs := abs_le.mp hb_t
  have hb_x_abs := abs_le.mp hb_x
  have hx_le_76_t2 : |x| ≤ (7 / 6 : ℝ) * t ^ 2 := by
    have h1 : |t ^ 3| = |t| ^ 3 := abs_pow t 3
    have hsq_nn : 0 ≤ t ^ 2 := sq_nonneg t
    calc
      |x| ≤ |t ^ 2| + |t ^ 3 / 3| := abs_add_le _ _
      _ = t ^ 2 + |t| ^ 3 / 3 := by
            rw [abs_of_nonneg hsq_nn, abs_div, h1, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ t ^ 2 + ((1 / 2) * t ^ 2) / 3 := by linarith
      _ = (7 / 6 : ℝ) * t ^ 2 := by ring
  have hx3_bound : |x ^ 3| ≤ (1 / 2 : ℝ) * t ^ 4 := by
    have h1 : |x ^ 3| = |x| ^ 3 := abs_pow x 3
    calc
      |x ^ 3| = |x| ^ 3 := h1
      _ ≤ ((7 / 6 : ℝ) * t ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx_le_76_t2 3
      _ = (343 / 216 : ℝ) * t ^ 2 * t ^ 4 := by ring
      _ ≤ (343 / 216 : ℝ) * (1 / 4) * t ^ 4 := by nlinarith [sq_nonneg (t ^ 2)]
      _ ≤ (1 / 2 : ℝ) * t ^ 4 := by linarith [sq_nonneg (t ^ 2)]
  have hx4_bound : 0 ≤ x ^ 4 ∧ x ^ 4 ≤ t ^ 4 := by
    refine ⟨by positivity, ?_⟩
    have hx2_le : x ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    calc
      x ^ 4 = x ^ 2 * (|x| ^ 2) := by rw [sq_abs]; ring
      _ ≤ (1 / 4 : ℝ) * (2 * t ^ 2) ^ 2 :=
            mul_le_mul hx2_le (pow_le_pow_left₀ (abs_nonneg _) hx_le_t2 2)
              (sq_nonneg _) (by positivity)
      _ = t ^ 4 := by ring
  have hx3_abs := abs_le.mp hx3_bound
  have ht5_abs : -(1 / 2 : ℝ) * t ^ 4 ≤ t ^ 5 ∧ t ^ 5 ≤ (1 / 2 : ℝ) * t ^ 4 := by
    have h1 : |t ^ 5| ≤ (1 / 2 : ℝ) * t ^ 4 := by rwa [abs_pow]
    simpa [neg_mul] using abs_le.mp h1
  have ht6_bounds : 0 ≤ t ^ 6 ∧ t ^ 6 ≤ (1 / 4 : ℝ) * t ^ 4 := by
    refine ⟨by positivity, ?_⟩
    calc
      t ^ 6 = t ^ 2 * t ^ 4 := by ring
      _ ≤ (1 / 4) * t ^ 4 := mul_le_mul_of_nonneg_right ht_sq_le (by positivity)
  have ht5_rem : |t| ^ 5 * (1 / 100) ≤ (1 / 200 : ℝ) * t ^ 4 := by linarith
  have hx5_rem : (1 / 2 : ℝ) * (|x| ^ 5 * (1 / 100)) ≤ (1 / 400 : ℝ) * t ^ 4 := by linarith
  have hb_x_half :
      -(1 / 400 : ℝ) * t ^ 4 ≤
        (1 / 2 : ℝ) * Real.exp x -
          ((1 / 2 : ℝ) * (1 + x + x ^ 2 / 2) + (1 / 12 : ℝ) * x ^ 3 + (1 / 48 : ℝ) * x ^ 4) ∧
      (1 / 2 : ℝ) * Real.exp x -
          ((1 / 2 : ℝ) * (1 + x + x ^ 2 / 2) + (1 / 12 : ℝ) * x ^ 3 + (1 / 48 : ℝ) * x ^ 4) ≤
        (1 / 400 : ℝ) * t ^ 4 := by
    constructor <;> linarith [hb_x_abs.1, hb_x_abs.2]
  have hx3_term :
      -(1 / 24 : ℝ) * t ^ 4 ≤ (1 / 12 : ℝ) * x ^ 3 ∧
        (1 / 12 : ℝ) * x ^ 3 ≤ (1 / 24 : ℝ) * t ^ 4 :=
    ⟨by linarith [hx3_abs.1], by linarith [hx3_abs.2]⟩
  have hx4_term :
      0 ≤ (1 / 48 : ℝ) * x ^ 4 ∧ (1 / 48 : ℝ) * x ^ 4 ≤ (1 / 48 : ℝ) * t ^ 4 :=
    ⟨by linarith [hx4_bound.1], by linarith [hx4_bound.2]⟩
  have ht5_term :
      -(1 / 12 : ℝ) * t ^ 4 ≤ (1 / 6 : ℝ) * t ^ 5 ∧
        (1 / 6 : ℝ) * t ^ 5 ≤ (1 / 12 : ℝ) * t ^ 4 :=
    ⟨by linarith [ht5_abs.1], by linarith [ht5_abs.2]⟩
  have ht6_term :
      0 ≤ (1 / 36 : ℝ) * t ^ 6 ∧ (1 / 36 : ℝ) * t ^ 6 ≤ (1 / 144 : ℝ) * t ^ 4 :=
    ⟨by linarith [ht6_bounds.1], by linarith [ht6_bounds.2]⟩
  have hpoly :
      (-t ^ 2 - t ^ 3 / 3) - t +
        (1 / 2) * (1 + x + x ^ 2 / 2) + (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) - 3 / 2 =
      (7 / 24 : ℝ) * t ^ 4 + (1 / 6 : ℝ) * t ^ 5 + (1 / 36 : ℝ) * t ^ 6 := by
    dsimp only [x]
    ring
  constructor <;> linarith

private lemma half_abs_le_abs_exp_neg_sub_one {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (1 / 2 : ℝ) * |t| ≤ |Real.exp (-t) - 1| := by
  have hb := Real.exp_bound (x := -t) (n := 2) (by rw [abs_neg]; exact le_trans ht (by norm_num))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb
  norm_num at hb
  have htri : |(-t)| ≤ |Real.exp (-t) - 1| + |Real.exp (-t) - (1 + -t)| := by
    have heq : -t = (Real.exp (-t) - 1) - (Real.exp (-t) - (1 + -t)) := by ring
    conv_lhs => rw [heq]
    exact abs_sub _ _
  rw [abs_neg] at htri
  have hsq : t ^ 2 ≤ (1 / 2) * |t| := by
    calc
      t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      _ = |t| * |t| := sq _
      _ ≤ (1 / 2) * |t| := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
  have hsq34 : t ^ 2 * (3 / 4) ≤ (3 / 8) * |t| := by linarith
  linarith [abs_nonneg t]

/-- **Remark `rem:pathologies` (failure of `(M3)` under common `{Σ^*}` in dimension `p ≥ 2`)**:
for any dimension `p ≥ 2`, with `Σ_0 = I_p` and `Σ^* = diag(2, 1, …, 1)`, the smooth curve
`γ(t) = diag(2 exp(-t^2 - t^3 / 3), exp(-t), 1, …, 1)` (`t ∈ [-1/2, 1/2]`) generates a compact
positive-definite covariance family `ℱ = γ([-1/2, 1/2])` whose unique population maximizer is
`Σ^*` (`(M2)` holds with `𝒢_* = {Σ^*}`), yet `Q(Σ^*) - Q(γ(t)) = O(t^4)` while
`‖γ(t) - Σ^*‖_F ≥ (1 / 2) |t|`, violating the quadratic margin `(M3)`. -/
theorem pathology_M3_failure_2d {p : ℕ} (hp : 2 ≤ p) :
    let S₀ : Matrix (Fin p) (Fin p) ℝ := 1
    let Sstar : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.diagonal (fun i : Fin p ↦ if i.val = 0 then (2 : ℝ) else 1)
    let γ : ℝ → Matrix (Fin p) (Fin p) ℝ := fun t ↦
      Matrix.diagonal (fun i : Fin p ↦
        if i.val = 0 then 2 * Real.exp (-t ^ 2 - t ^ 3 / 3)
        else if i.val = 1 then Real.exp (-t)
        else 1)
    let F : Set (Matrix (Fin p) (Fin p) ℝ) := γ '' Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    S₀.PosDef ∧ Sstar.PosDef ∧ Sstar ≠ S₀ ∧
    IsCompact F ∧ (∀ S ∈ F, S.PosDef) ∧
    sSup (popCriterion S₀ '' F) = popCriterion S₀ Sstar ∧
    {S ∈ F | popCriterion S₀ S = popCriterion S₀ Sstar} = {Sstar} ∧
    ∀ c > 0, ∀ η > 0, ∃ S ∈ F,
      Metric.infDist S {Sstar} < η ∧
      popCriterion S₀ S > popCriterion S₀ Sstar - c * Metric.infDist S {Sstar} ^ 2 := by
  intro S₀ Sstar γ F
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  have hSstar : Sstar.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    split_ifs <;> norm_num
  have hSstar_ne : Sstar ≠ S₀ := by
    intro heq
    have h00 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
    simp [Sstar, S₀] at h00
  have hγ_pos : ∀ t : ℝ, (γ t).PosDef := by
    intro t
    rw [Matrix.posDef_diagonal_iff]
    intro i
    split_ifs <;> positivity
  have hγ0 : γ 0 = Sstar := by
    ext i j
    dsimp only [γ, Sstar]
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    dsimp only [γ]
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        fun_prop
      · simp only [hi0, ↓reduceIte]
        by_cases hi1 : i.val = 1
        · simp only [hi1, ↓reduceIte]
          fun_prop
        · simp only [hi1, ↓reduceIte]
          exact continuous_const
    · simp [hij, continuous_const]
  have hF_comp : IsCompact F := isCompact_Icc.image hγ_cont
  have hF_pos : ∀ S ∈ F, S.PosDef := by
    rintro _ ⟨t, _, rfl⟩
    exact hγ_pos t
  have hQ_diff : ∀ t : ℝ,
      popCriterion S₀ Sstar - popCriterion S₀ (γ t) =
        (1 / 2 : ℝ) *
          ((-t ^ 2 - t ^ 3 / 3) - t +
            (1 / 2) * Real.exp (t ^ 2 + t ^ 3 / 3) + Real.exp t - 3 / 2) := by
    intro t
    have hlogdet_γ : Real.log (γ t).det =
        Real.log 2 + (-t ^ 2 - t ^ 3 / 3) - t := by
      dsimp only [γ]
      rw [Matrix.det_diagonal]
      have hprod :
          (∏ i : Fin p,
            if i.val = 0 then 2 * Real.exp (-t ^ 2 - t ^ 3 / 3)
            else if i.val = 1 then Real.exp (-t)
            else 1) =
          (2 * Real.exp (-t ^ 2 - t ^ 3 / 3)) * Real.exp (-t) := by
        let i₀ : Fin p := ⟨0, by omega⟩
        let i₁ : Fin p := ⟨1, by omega⟩
        have hi₀₁ : i₀ ≠ i₁ := by
          intro h
          have := congrArg Fin.val h
          simp [i₀, i₁] at this
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0val : (if i₀.val = 0 then 2 * Real.exp (-t ^ 2 - t ^ 3 / 3)
            else if i₀.val = 1 then Real.exp (-t) else 1) =
            2 * Real.exp (-t ^ 2 - t ^ 3 / 3) := by simp [i₀]
        rw [h0val]
        congr 1
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) _
          (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
        have h1val : (if i₁.val = 0 then 2 * Real.exp (-t ^ 2 - t ^ 3 / 3)
            else if i₁.val = 1 then Real.exp (-t) else 1) = Real.exp (-t) := by simp [i₁]
        rw [h1val]
        have hrest :
            (∏ x ∈ (Finset.univ.erase i₀).erase i₁,
              if x.val = 0 then 2 * Real.exp (-t ^ 2 - t ^ 3 / 3)
              else if x.val = 1 then Real.exp (-t) else 1) = 1 := by
          refine Finset.prod_eq_one fun x hx ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          have hx0 : x.val ≠ 0 := fun h ↦ hx.2.1 (Fin.ext h)
          have hx1 : x.val ≠ 1 := fun h ↦ hx.1 (Fin.ext h)
          simp [hx0, hx1]
        rw [hrest, mul_one]
      rw [hprod, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_exp, Real.log_exp]
      ring
    have htr_γ : (S₀ * (γ t)⁻¹).trace =
        (1 / 2) * Real.exp (t ^ 2 + t ^ 3 / 3) + Real.exp t + ((p : ℝ) - 2) := by
      let diagFn : Fin p → ℝ := fun i ↦
        if i.val = 0 then 2 * Real.exp (-t ^ 2 - t ^ 3 / 3)
        else if i.val = 1 then Real.exp (-t)
        else 1
      have hinv_diag : (Matrix.diagonal diagFn)⁻¹ = Matrix.diagonal (fun i ↦ (diagFn i)⁻¹) := by
        apply Matrix.inv_eq_right_inv
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · have hne : diagFn i ≠ 0 := by
              dsimp only [diagFn]
              split_ifs <;> positivity
            simp [mul_inv_cancel₀ hne]
          · intro b _ hbi
            simp [hbi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [Finset.sum_eq_zero]
          · simp [hij]
          · intro b _
            by_cases hib : i = b
            · subst hib
              simp [hij]
            · simp [hib]
      change (S₀ * (Matrix.diagonal diagFn)⁻¹).trace = _
      dsimp only [S₀]
      rw [Matrix.one_mul, hinv_diag, Matrix.trace_diagonal]
      let i₀ : Fin p := ⟨0, by omega⟩
      let i₁ : Fin p := ⟨1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by
        intro h
        have := congrArg Fin.val h
        simp [i₀, i₁] at this
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0val : (diagFn i₀)⁻¹ = (1 / 2) * Real.exp (t ^ 2 + t ^ 3 / 3) := by
        dsimp only [diagFn]
        simp only [i₀, ↓reduceIte, mul_inv, ← Real.exp_neg]
        ring_nf
      rw [h0val]
      rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
      have h1val : (diagFn i₁)⁻¹ = Real.exp t := by
        dsimp only [diagFn]
        simp [i₁, ← Real.exp_neg]
      rw [h1val]
      have hrest : (∑ x ∈ (Finset.univ.erase i₀).erase i₁, (diagFn x)⁻¹) = (p : ℝ) - 2 := by
        have h1 : (∑ x ∈ (Finset.univ.erase i₀).erase i₁, (diagFn x)⁻¹) =
            ∑ _x ∈ (Finset.univ.erase i₀).erase i₁, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          have hx0 : x.val ≠ 0 := fun h ↦ hx.2.1 (Fin.ext h)
          have hx1 : x.val ≠ 1 := fun h ↦ hx.1 (Fin.ext h)
          dsimp only [diagFn]
          simp [hx0, hx1]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        rw [Nat.sub_sub, Nat.cast_sub (show 2 ≤ p by omega), Nat.cast_ofNat]
      rw [hrest]
      ring
    have hlogdet_0 : Real.log Sstar.det = Real.log 2 := by
      dsimp only [Sstar]
      rw [Matrix.det_diagonal]
      let i₀ : Fin p := ⟨0, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0val : (if i₀.val = 0 then (2 : ℝ) else 1) = 2 := by simp [i₀]
      have hrest : (∏ x ∈ Finset.univ.erase i₀, (if x.val = 0 then (2 : ℝ) else 1)) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        have hx0 : x.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hx) (Fin.ext h)
        simp [hx0]
      rw [h0val, hrest, mul_one]
    have htr_0 : (S₀ * Sstar⁻¹).trace = 3 / 2 + ((p : ℝ) - 2) := by
      let d0 : Fin p → ℝ := fun i ↦ if i.val = 0 then 2 else 1
      have hinv0 : (Matrix.diagonal d0)⁻¹ = Matrix.diagonal (fun i ↦ (d0 i)⁻¹) := by
        apply Matrix.inv_eq_right_inv
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · have hne : d0 i ≠ 0 := by dsimp only [d0]; split_ifs <;> norm_num
            simp [mul_inv_cancel₀ hne]
          · intro b _ hbi; simp [hbi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [Finset.sum_eq_zero]
          · simp [hij]
          · intro b _
            by_cases hib : i = b
            · subst hib; simp [hij]
            · simp [hib]
      change (S₀ * (Matrix.diagonal d0)⁻¹).trace = _
      dsimp only [S₀]
      rw [Matrix.one_mul, hinv0, Matrix.trace_diagonal]
      let i₀ : Fin p := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0val : (d0 i₀)⁻¹ = 1 / 2 := by dsimp only [d0]; simp [i₀]
      have hrest : (∑ x ∈ Finset.univ.erase i₀, (d0 x)⁻¹) = (p : ℝ) - 1 := by
        have h1 : (∑ x ∈ Finset.univ.erase i₀, (d0 x)⁻¹) =
            ∑ _x ∈ Finset.univ.erase i₀, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx0 : x.val ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hx) (Fin.ext h)
          dsimp only [d0]
          simp [hx0]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
      rw [h0val, hrest]
      ring
    rw [popCriterion_def, popCriterion_def, hlogdet_0, htr_0, hlogdet_γ, htr_γ]
    ring
  have hQ_le_star : ∀ S ∈ F, popCriterion S₀ S ≤ popCriterion S₀ Sstar := by
    rintro _ ⟨t, ht, rfl⟩
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht.1, ht.2⟩
    have h4_nn : 0 ≤ (1 / 8 : ℝ) * t ^ 4 := by positivity
    have hlow := (exp_quartic_combo_bounds ht_abs).1
    have hd := hQ_diff t
    linarith
  have hSstar_mem : Sstar ∈ F := ⟨0, ⟨by norm_num, by norm_num⟩, hγ0⟩
  have hsup_eq : sSup (popCriterion S₀ '' F) = popCriterion S₀ Sstar := by
    refine le_antisymm ?_ (le_csSup (hF_comp.bddAbove_image
      ((continuousOn_popCriterion S₀).mono hF_pos)) (Set.mem_image_of_mem _ hSstar_mem))
    refine csSup_le ⟨popCriterion S₀ Sstar, Sstar, hSstar_mem, rfl⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact hQ_le_star S hS
  have hmax_set : {S ∈ F | popCriterion S₀ S = popCriterion S₀ Sstar} = {Sstar} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, heq⟩
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht.1, ht.2⟩
      have hlow := (exp_quartic_combo_bounds ht_abs).1
      have hd := hQ_diff t
      have ht4_le : (1 / 8 : ℝ) * t ^ 4 ≤ 0 := by linarith
      have ht0 : t = 0 := by
        have ht4_zero : t ^ 4 = 0 := by
          have hnn : 0 ≤ t ^ 4 := by positivity
          linarith
        exact (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp ht4_zero
      rw [ht0, hγ0]
    · rintro rfl
      exact ⟨hSstar_mem, rfl⟩
  have hdist_lower : ∀ {t : ℝ}, |t| ≤ 1 / 2 → (1 / 2 : ℝ) * |t| ≤ ‖γ t - Sstar‖ := by
    intro t ht
    let i₁ : Fin p := ⟨1, by omega⟩
    have hentry : |(γ t - Sstar) i₁ i₁| ≤ ‖γ t - Sstar‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm (γ t - Sstar) i₁ i₁
    have hval : (γ t - Sstar) i₁ i₁ = Real.exp (-t) - 1 := by
      simp [γ, Sstar, i₁]
    rw [hval] at hentry
    exact (half_abs_le_abs_exp_neg_sub_one ht).trans hentry
  refine ⟨hS₀, hSstar, hSstar_ne, hF_comp, hF_pos, hsup_eq, hmax_set, ?_⟩
  intro c hc η hη
  have hM_pos : 0 < ‖γ 1 - Sstar‖ + 4 / c + 6 / η + 4 := by positivity
  let t : ℝ := 1 / (‖γ 1 - Sstar‖ + 4 / c + 6 / η + 4)
  have ht_pos : 0 < t := by positivity
  have ht_le_half : t ≤ 1 / 2 := by
    dsimp only [t]
    rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : 0 ≤ ‖γ 1 - Sstar‖ := norm_nonneg _
    have h2 : 0 ≤ 4 / c := by positivity
    have h3 : 0 ≤ 6 / η := by positivity
    linarith
  have ht_abs : |t| ≤ 1 / 2 := by rwa [abs_of_pos ht_pos]
  have ht_mem : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp ht_abs
  have hγt_mem : γ t ∈ F := ⟨t, ht_mem, rfl⟩
  have hdist_eq : Metric.infDist (γ t) {Sstar} = ‖γ t - Sstar‖ := by
    rw [Metric.infDist_singleton, dist_eq_norm]
  have hd_ge : (1 / 2 : ℝ) * t ≤ Metric.infDist (γ t) {Sstar} := by
    rw [hdist_eq]
    simpa [abs_of_pos ht_pos] using hdist_lower ht_abs
  have hQ_drop : popCriterion S₀ Sstar - popCriterion S₀ (γ t) ≤ (1 / 4 : ℝ) * t ^ 4 := by
    have hup := (exp_quartic_combo_bounds ht_abs).2
    have hd := hQ_diff t
    linarith
  have h3t_lt_eta : 3 * t < η := by
    dsimp only [t]
    have hmul : 3 * (1 / (‖γ 1 - Sstar‖ + 4 / c + 6 / η + 4)) =
        3 / (‖γ 1 - Sstar‖ + 4 / c + 6 / η + 4) := by ring
    rw [hmul, div_lt_iff₀ hM_pos]
    have h1 : 0 ≤ ‖γ 1 - Sstar‖ := norm_nonneg _
    have h2 : 0 ≤ 4 / c := by positivity
    have h3 : (6 / η) * η = 6 := div_mul_cancel₀ 6 hη.ne'
    nlinarith
  have ht_lt_c : t ^ 2 < c := by
    have ht_lt_one : t < 1 := lt_of_le_of_lt ht_le_half (by norm_num)
    have ht_lt_c' : t < c := by
      dsimp only [t]
      rw [div_lt_iff₀ hM_pos]
      have h1 : 0 ≤ ‖γ 1 - Sstar‖ := norm_nonneg _
      have h2 : (4 / c) * c = 4 := div_mul_cancel₀ 4 hc.ne'
      have h3 : 0 ≤ 6 / η := by positivity
      nlinarith
    nlinarith
  have hdist_lt_eta : Metric.infDist (γ t) {Sstar} < η := by
    rw [hdist_eq]
    have hentry_le : ‖γ t - Sstar‖ ≤ 3 * t := by
      have hsq : ‖γ t - Sstar‖ ^ 2 ≤ (3 * t) ^ 2 := by
        rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
        · simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
          let i₀ : Fin p := ⟨0, by omega⟩
          let i₁ : Fin p := ⟨1, by omega⟩
          have hi₀₁ : i₀ ≠ i₁ := by
            intro h
            have := congrArg Fin.val h
            simp [i₀, i₁] at this
          have hsum_eq :
              (∑ i : Fin p, ∑ j : Fin p, ((γ t - Sstar) i j) ^ 2) =
                ((γ t - Sstar) i₀ i₀) ^ 2 + ((γ t - Sstar) i₁ i₁) ^ 2 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
            have hrow0 : (∑ j : Fin p, ((γ t - Sstar) i₀ j) ^ 2) =
                ((γ t - Sstar) i₀ i₀) ^ 2 := by
              rw [Finset.sum_eq_single i₀]
              · intro j _ hj0
                simp [γ, Sstar, hj0.symm]
              · intro hi; exact absurd (Finset.mem_univ i₀) hi
            rw [hrow0]
            congr 1
            rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _
              (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
            have hrow1 : (∑ j : Fin p, ((γ t - Sstar) i₁ j) ^ 2) =
                ((γ t - Sstar) i₁ i₁) ^ 2 := by
              rw [Finset.sum_eq_single i₁]
              · intro j _ hj1
                simp [γ, Sstar, hj1.symm]
              · intro hi; exact absurd (Finset.mem_univ i₁) hi
            rw [hrow1]
            have hrest : (∑ i ∈ (Finset.univ.erase i₀).erase i₁,
                ∑ j : Fin p, ((γ t - Sstar) i j) ^ 2) = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
              rw [Finset.mem_erase, Finset.mem_erase] at hi
              have hi0 : i.val ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
              have hi1 : i.val ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
              by_cases hij : i = j
              · subst hij
                simp [γ, Sstar, hi0, hi1]
              · simp [γ, Sstar, hij]
            rw [hrest, add_zero]
          rw [hsum_eq]
          have ht2 : t ^ 2 ≤ (1 / 2) * t := by nlinarith
          have ht3 : t ^ 3 ≤ (1 / 4) * t := by nlinarith
          have he0 : |((γ t - Sstar) i₀ i₀)| ≤ (7 / 3) * t := by
            have hv : (γ t - Sstar) i₀ i₀ = 2 * (Real.exp (-t ^ 2 - t ^ 3 / 3) - 1) := by
              simp [γ, Sstar, i₀]; ring
            rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            set u : ℝ := -t ^ 2 - t ^ 3 / 3
            have hu_abs : |u| ≤ 1 / 2 := by
              have h1 : |t ^ 3| = |t| ^ 3 := abs_pow t 3
              calc
                |u| = |-(t ^ 2 + t ^ 3 / 3)| := by dsimp only [u]; ring_nf
                _ = |t ^ 2 + t ^ 3 / 3| := abs_neg _
                _ ≤ |t ^ 2| + |t ^ 3 / 3| := abs_add_le _ _
                _ = t ^ 2 + |t| ^ 3 / 3 := by
                      rw [abs_of_nonneg (sq_nonneg t), abs_div, h1,
                        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
                _ ≤ (1 / 2) ^ 2 + (1 / 2) ^ 3 / 3 := by gcongr
                _ ≤ 1 / 2 := by norm_num
            have hbu := Real.exp_bound (x := u) (n := 1) (le_trans hu_abs (by norm_num))
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
              Nat.cast_one, pow_zero, div_one, zero_add] at hbu
            norm_num at hbu
            have hu_le : |u| ≤ (7 / 12) * t := by
              have h1 : |t ^ 3| = |t| ^ 3 := abs_pow t 3
              have h2 : |u| ≤ t ^ 2 + |t| ^ 3 / 3 := by
                calc
                  |u| = |-(t ^ 2 + t ^ 3 / 3)| := by dsimp only [u]; ring_nf
                  _ = |t ^ 2 + t ^ 3 / 3| := abs_neg _
                  _ ≤ |t ^ 2| + |t ^ 3 / 3| := abs_add_le _ _
                  _ = t ^ 2 + |t| ^ 3 / 3 := by
                        rw [abs_of_nonneg (sq_nonneg t), abs_div, h1,
                          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
              rw [abs_of_pos ht_pos] at h2
              linarith
            have hexp_u : |Real.exp u - 1| ≤ |u| * 2 := by
              have h1 := abs_le.mp hbu
              rw [abs_le]
              constructor <;> linarith [abs_nonneg u, neg_abs_le u, le_abs_self u]
            linarith
          have he1 : |((γ t - Sstar) i₁ i₁)| ≤ (11 / 8) * t := by
            have hv : (γ t - Sstar) i₁ i₁ = Real.exp (-t) - 1 := by simp [γ, Sstar, i₁]
            rw [hv]
            have hb1 := Real.exp_bound (x := -t) (n := 2)
              (by rw [abs_neg]; exact le_trans ht_abs (by norm_num))
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
              Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add, abs_neg] at hb1
            norm_num at hb1
            have h1 := abs_le.mp hb1
            rw [abs_le]
            constructor <;> linarith
          have hs0 : ((γ t - Sstar) i₀ i₀) ^ 2 ≤ ((7 / 3) * t) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) he0 2
          have hs1 : ((γ t - Sstar) i₁ i₁) ^ 2 ≤ ((11 / 8) * t) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) he1 2
          nlinarith [sq_nonneg t]
        · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    exact hentry_le.trans_lt h3t_lt_eta
  refine ⟨γ t, hγt_mem, hdist_lt_eta, ?_⟩
  have hd_sq : (1 / 4 : ℝ) * t ^ 2 ≤ Metric.infDist (γ t) {Sstar} ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hd_ge 2
    linarith
  have hdrop_lt : popCriterion S₀ Sstar - popCriterion S₀ (γ t) <
      c * Metric.infDist (γ t) {Sstar} ^ 2 := by
    calc
      popCriterion S₀ Sstar - popCriterion S₀ (γ t)
          ≤ (1 / 4 : ℝ) * t ^ 4 := hQ_drop
      _ = t ^ 2 * ((1 / 4 : ℝ) * t ^ 2) := by ring
      _ < c * ((1 / 4 : ℝ) * t ^ 2) :=
            mul_lt_mul_of_pos_right ht_lt_c (by positivity)
      _ ≤ c * Metric.infDist (γ t) {Sstar} ^ 2 :=
            mul_le_mul_of_nonneg_left hd_sq hc.le
  linarith

end PathologyM3

/-! ### 4. Joint Non-Vacuity Witness (`ass:miss`, `thm:main`, `cor:dense`) -/

section NonVacuityWitness

/-- Local Borel measurable space instance on `ℝ^2` used for the joint witness. -/
local instance instMeasurableSpaceEuclidean2 :
    MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _

/-- Local `BorelSpace` instance accompanying `instMeasurableSpaceEuclidean2`. -/
local instance instBorelSpaceEuclidean2 :
    BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩

private lemma ae_abs_coord_eq_one_rademacher2 (j : Fin 2) :
    ∀ᵐ v : Fin 2 → ℝ
      ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure),
      |v j| = 1 := by
  let μ₂ : MeasureTheory.Measure (Fin 2 → ℝ) :=
    MeasureTheory.Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  have hev : MeasureTheory.MeasurePreserving (fun v : Fin 2 → ℝ ↦ v j) μ₂
      TauCeti.Probability.rademacherMeasure :=
    MeasureTheory.measurePreserving_eval _ j
  filter_upwards [hev.quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) MeasureTheory.Measure.map_id)]
    with v hv
  rcases hv with h | h <;> simp [show v j = _ from h]

/-- **Joint non-vacuity witness**: on the infinite product probability space
`(ℕ → (Fin 2 → ℝ), ⨂_{t ∈ ℕ} (μ_Rad ⊗ μ_Rad))` with non-degenerate `2`-dimensional observations
`X_t(ω) = (ω(t)(0), 2 ω(t)(1))ᵀ ∈ ℝ^2` (`μ_0 = 0`, `Σ_0 = diag(1, 4)`), and the dense
exploratory diagonal-uniqueness model family `q ∈ {0, 1}` (`m = 2`, `q_max = 1`),
`MisspecAssumptions`, `PenaltyConditions` under BIC, and strong order consistency
`q̂_n^{BIC} = q_*` eventually almost surely hold jointly on nontrivial spaces. -/
theorem exists_nondegenerate_misspec_bic_witness :
    ∃ (P : MeasureTheory.Measure (ℕ → (Fin 2 → ℝ)))
      (X : ℕ → (ℕ → (Fin 2 → ℝ)) → EuclideanSpace ℝ (Fin 2))
      (μ₀ : EuclideanSpace ℝ (Fin 2))
      (S₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (params : FactorClassParams)
      (models : Fin 2 → FactorModelSpec 2 1)
      (Gstar : Set (Matrix (Fin 2) (Fin 2) ℝ))
      (d : Fin 2 → ℝ),
      Nontrivial (ℕ → (Fin 2 → ℝ)) ∧ Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      MeasureTheory.IsProbabilityMeasure P ∧
      MisspecAssumptions P X μ₀ S₀ params models Gstar ∧
      PenaltyConditions params models S₀ (bicPenalty d) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
        selectedOrder params models X (bicPenalty d) n ω =
          pseudoTrueOrder params models S₀) := by
  let μ₂ : MeasureTheory.Measure (Fin 2 → ℝ) :=
    MeasureTheory.Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let P : MeasureTheory.Measure (ℕ → (Fin 2 → ℝ)) :=
    MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ μ₂
  let ψ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    WithLp.toLp 2 ![v 0, 2 * v 1]
  let X : ℕ → (ℕ → (Fin 2 → ℝ)) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ ψ (ω t)
  let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let params : FactorClassParams :=
    { psiMin := 1 / 2
      psiMax := 5
      loadingBound := 1
      hpsiMin := by norm_num
      hpsiLt := by norm_num
      hM := by norm_num }
  let models : Fin 2 → FactorModelSpec 2 1 := denseFactorModels 2 1 ErrorCovType.diag
  let d : Fin 2 → ℝ := fun k ↦ denseComplexity 2 (models k).q ErrorCovType.diag
  have hψ_cont : Continuous ψ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const.mul (continuous_apply 1)
  have hmeas : ∀ t : ℕ, Measurable (X t) := fun t ↦
    hψ_cont.measurable.comp (measurable_pi_apply t)
  have hindep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ μ₂)
      (X := fun _ (v : Fin 2 → ℝ) ↦ ψ v) fun _ ↦ hψ_cont.measurable
  have heval_mp : ∀ t : ℕ,
      MeasureTheory.MeasurePreserving (fun ω : ℕ → (Fin 2 → ℝ) ↦ ω t) P μ₂ := fun t ↦
    ⟨measurable_pi_apply t, MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₂) t⟩
  have hident : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (X t) (X 0) P P := fun t ↦
    ((heval_mp t).hasLaw.identDistrib (heval_mp 0).hasLaw).comp hψ_cont.measurable
  have hae_v0 : ∀ᵐ v ∂μ₂, |v 0| = 1 := ae_abs_coord_eq_one_rademacher2 0
  have hae_v1 : ∀ᵐ v ∂μ₂, |v 1| = 1 := ae_abs_coord_eq_one_rademacher2 1
  have hae_00 : ∀ᵐ ω ∂P, |(ω 0) 0| = 1 := (heval_mp 0).quasiMeasurePreserving.ae hae_v0
  have hae_01 : ∀ᵐ ω ∂P, |(ω 0) 1| = 1 := (heval_mp 0).quasiMeasurePreserving.ae hae_v1
  have hfourth : MeasureTheory.Integrable (fun ω ↦ ‖X 0 ω‖ ^ 4) P := by
    refine MeasureTheory.Integrable.of_bound
      ((hmeas 0).norm.pow_const 4).aestronglyMeasurable 25 ?_
    filter_upwards [hae_00, hae_01] with ω h0 h1
    have hsq : ‖X 0 ω‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [X, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h0sq : (ω 0 0) ^ 2 = 1 := by
        calc
          (ω 0 0) ^ 2 = |ω 0 0| ^ 2 := (sq_abs _).symm
          _ = 1 := by rw [h0]; norm_num
      have h1sq : (ω 0 1) ^ 2 = 1 := by
        calc
          (ω 0 1) ^ 2 = |ω 0 1| ^ 2 := (sq_abs _).symm
          _ = 1 := by rw [h1]; norm_num
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      ‖X 0 ω‖ ^ 4 = (‖X 0 ω‖ ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hsq]; norm_num
    norm_num
  have hint_v : ∀ j : Fin 2, ∫ v : Fin 2 → ℝ, v j ∂μ₂ = 0 := by
    intro j
    have hev_j : MeasureTheory.MeasurePreserving (fun v : Fin 2 → ℝ ↦ v j) μ₂
        TauCeti.Probability.rademacherMeasure :=
      MeasureTheory.measurePreserving_eval _ j
    have hint : ∫ v : Fin 2 → ℝ, v j ∂μ₂ =
        ∫ x : ℝ, x ∂μ₂.map (fun v : Fin 2 → ℝ ↦ v j) :=
      (MeasureTheory.integral_map hev_j.measurable.aemeasurable
        continuous_id.aestronglyMeasurable).symm
    rw [hint, hev_j.map_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hint_sq_v : ∀ j : Fin 2, ∫ v : Fin 2 → ℝ, (v j) ^ 2 ∂μ₂ = 1 := by
    intro j
    have hae_j : ∀ᵐ v ∂μ₂, |v j| = 1 := ae_abs_coord_eq_one_rademacher2 j
    have hae_sq : (fun v : Fin 2 → ℝ ↦ (v j) ^ 2) =ᵐ[μ₂] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae_j] with v hv
      calc
        (v j) ^ 2 = |v j| ^ 2 := (sq_abs _).symm
        _ = 1 := by rw [hv]; norm_num
    rw [MeasureTheory.integral_congr_ae hae_sq, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
  have hint_eval0 : ∀ j : Fin 2, ∫ ω : ℕ → (Fin 2 → ℝ), ω 0 j ∂P = 0 := by
    intro j
    have hint : ∫ ω : ℕ → (Fin 2 → ℝ), ω 0 j ∂P =
        ∫ v : Fin 2 → ℝ, v j ∂P.map (fun ω ↦ ω 0) :=
      (MeasureTheory.integral_map (heval_mp 0).measurable.aemeasurable
        (continuous_apply j).aestronglyMeasurable).symm
    rw [hint, (heval_mp 0).map_eq, hint_v j]
  have hint_sq_eval0 : ∀ j : Fin 2, ∫ ω : ℕ → (Fin 2 → ℝ), (ω 0 j) ^ 2 ∂P = 1 := by
    intro j
    have hint : ∫ ω : ℕ → (Fin 2 → ℝ), (ω 0 j) ^ 2 ∂P =
        ∫ v : Fin 2 → ℝ, (v j) ^ 2 ∂P.map (fun ω ↦ ω 0) :=
      (MeasureTheory.integral_map (heval_mp 0).measurable.aemeasurable
        ((continuous_apply j).pow 2).aestronglyMeasurable).symm
    rw [hint, (heval_mp 0).map_eq, hint_sq_v j]
  have hint_prod0 : ∫ ω : ℕ → (Fin 2 → ℝ), (ω 0 0) * (ω 0 1) ∂P = 0 := by
    have hint : ∫ ω : ℕ → (Fin 2 → ℝ), (ω 0 0) * (ω 0 1) ∂P =
        ∫ v : Fin 2 → ℝ, v 0 * v 1 ∂P.map (fun ω ↦ ω 0) :=
      (MeasureTheory.integral_map (heval_mp 0).measurable.aemeasurable
        ((continuous_apply 0).mul (continuous_apply 1)).aestronglyMeasurable).symm
    rw [hint, (heval_mp 0).map_eq]
    have hprod : ∫ v : Fin 2 → ℝ, v 0 * v 1 ∂μ₂ =
        ∏ j : Fin 2, ∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure := by
      have hfin : (fun v : Fin 2 → ℝ ↦ v 0 * v 1) = fun v : Fin 2 → ℝ ↦ ∏ j : Fin 2, v j := by
        ext v; exact (Fin.prod_univ_two v).symm
      rw [hfin]
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (fun _ (x : ℝ) ↦ x) (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
    rw [hprod, Fin.prod_univ_two, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]
  have hmean : ∫ ω, X 0 ω ∂P = μ₀ := by
    have hX0_int : MeasureTheory.Integrable (X 0) P := by
      refine (hfourth.add (MeasureTheory.integrable_const (1 : ℝ))).mono'
        (hmeas 0).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun ω ↦ ?_)
      rw [Pi.add_apply]
      rcases le_total ‖X 0 ω‖ 1 with hle | hge
      · have : 0 ≤ ‖X 0 ω‖ ^ 4 := by positivity
        linarith
      · have h1 : ‖X 0 ω‖ ≤ ‖X 0 ω‖ ^ 2 := by nlinarith
        have h2 : ‖X 0 ω‖ ^ 2 ≤ ‖X 0 ω‖ ^ 4 := by nlinarith [sq_nonneg (‖X 0 ω‖ ^ 2 - 1)]
        linarith
    ext i
    fin_cases i
    · have hproj0 :=
        ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) hX0_int
      change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (∫ ω, X 0 ω ∂P) =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) μ₀
      rw [← hproj0]
      simpa [X, ψ, μ₀] using hint_eval0 0
    · have hproj1 :=
        ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) hX0_int
      change (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (∫ ω, X 0 ω ∂P) =
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) μ₀
      rw [← hproj1]
      have heq : (fun ω : ℕ → (Fin 2 → ℝ) ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (X 0 ω)) =
          fun ω ↦ 2 * ω 0 1 := by
        ext ω
        simp [X, ψ]
      rw [heq, MeasureTheory.integral_const_mul, hint_eval0 1]
      simp [μ₀]
  have hS₀_pos : S₀.PosDef := by
    dsimp only [S₀]
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hcov : ∀ i j : Fin 2, ∫ ω, (X 0 ω i - μ₀ i) * (X 0 ω j - μ₀ j) ∂P = S₀ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have heq : (fun ω : ℕ → (Fin 2 → ℝ) ↦ (X 0 ω 0 - μ₀ 0) * (X 0 ω 0 - μ₀ 0)) =
          fun ω ↦ (ω 0 0) ^ 2 := by
        ext ω; simp [X, ψ, μ₀, sq]
      rw [heq, hint_sq_eval0 0]
      simp [S₀]
    · have heq : (fun ω : ℕ → (Fin 2 → ℝ) ↦ (X 0 ω 0 - μ₀ 0) * (X 0 ω 1 - μ₀ 1)) =
          fun ω ↦ 2 * ((ω 0 0) * (ω 0 1)) := by
        ext ω; simp [X, ψ, μ₀]; ring
      rw [heq, MeasureTheory.integral_const_mul, hint_prod0]
      simp [S₀]
    · have heq : (fun ω : ℕ → (Fin 2 → ℝ) ↦ (X 0 ω 1 - μ₀ 1) * (X 0 ω 0 - μ₀ 0)) =
          fun ω ↦ 2 * ((ω 0 0) * (ω 0 1)) := by
        ext ω; simp [X, ψ, μ₀]; ring
      rw [heq, MeasureTheory.integral_const_mul, hint_prod0]
      simp [S₀]
    · have heq : (fun ω : ℕ → (Fin 2 → ℝ) ↦ (X 0 ω 1 - μ₀ 1) * (X 0 ω 1 - μ₀ 1)) =
          fun ω ↦ 4 * (ω 0 1) ^ 2 := by
        ext ω; simp [X, ψ, μ₀]; ring
      rw [heq, MeasureTheory.integral_const_mul, hint_sq_eval0 1]
      simp [S₀]
  have hk₀ : S₀ ∈ covClass params (models 0) := by
    rw [mem_covClass_iff]
    refine ⟨0, zero_mem_loadingClass params (models 0), S₀, ?_, by simp⟩
    simp only [models, denseFactorModels_errType, mem_errorCovClass_diag_iff]
    refine ⟨![1, 4], fun j ↦ ?_, rfl⟩
    fin_cases j <;> dsimp only [params] <;> norm_num
  have hass : MisspecAssumptions P X μ₀ S₀ params models {S₀} :=
    misspecAssumptions_of_correctSpec hmeas hindep hident hfourth hmean hS₀_pos hcov hk₀
  have hd_pos : ∀ k : Fin 2, 0 < d k := fun k ↦
    denseComplexity_pos (by norm_num) ((models k).hq.trans (by norm_num)) ErrorCovType.diag
  have hsep : OrderSeparatingComplexity params models S₀ d :=
    orderSeparatingComplexity_denseFactorModels params (by norm_num) ErrorCovType.diag S₀
  have hpen : PenaltyConditions params models S₀ (bicPenalty d) :=
    penaltyConditions_bicPenalty params models S₀ hd_pos hsep
  have hcons : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      selectedOrder params models X (bicPenalty d) n ω = pseudoTrueOrder params models S₀ :=
    dense_bic_selectedOrder_eq_pseudoTrueOrder_ae_eventually params (by norm_num) (by norm_num)
      ErrorCovType.diag hass
  exact ⟨P, X, μ₀, S₀, params, models, {S₀}, d,
    inferInstance, inferInstance, inferInstance, hass, hpen, hcons⟩

end NonVacuityWitness

end Papers.arxiv_2604_07998
