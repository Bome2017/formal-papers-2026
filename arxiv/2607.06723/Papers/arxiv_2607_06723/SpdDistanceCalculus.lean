module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zavier Li, "Optimization Geometrodynamics:
   Variational Reduction and Interaction Curvature", arXiv:2607.06723,
   https://arxiv.org/abs/2607.06723. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06723.HadamardComparison
public import Papers.arxiv_2607_06723.SpdMetricGeometry
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# SPD Squared-Distance Geodesic Calculus

This module develops the real-analytic global chart of the determinant-one symmetric positive
definite slice $\mathscr{P}_k$, the exact first and spectral second derivatives of half-squared
affine-invariant Riemannian distance along SPD geodesics, and two-sided Hessian comparison bounds
in terms of $\psi(D / \sqrt{2})$ under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_06723.symSubspace`, `Papers.arxiv_2607_06723.slSymSubspace`,
  `Papers.arxiv_2607_06723.detOneExp`, `Papers.arxiv_2607_06723.detOneLog`,
  `Papers.arxiv_2607_06723.detOneExpEquiv`, `Papers.arxiv_2607_06723.contDiff_detOneExp`,
  `Papers.arxiv_2607_06723.contDiffOn_detOneLog`,
  `Papers.arxiv_2607_06723.whitenedExpFDerivEquiv`: symmetric and trace-free symmetric matrix
  subspaces, global real-analytic exponential-logarithm chart of `DetOneSPD`, and the whitened
  exponential differential isomorphism on trace-free symmetric matrices.
* `Papers.arxiv_2607_06723.spdGeodesicCurve`, `Papers.arxiv_2607_06723.halfDistSqCurve`,
  `Papers.arxiv_2607_06723.contDiff_halfDistSqCurve`,
  `Papers.arxiv_2607_06723.hasDerivAt_halfDistSqCurve_zero`,
  `Papers.arxiv_2607_06723.deriv2_halfDistSq_exp_zero`,
  `Papers.arxiv_2607_06723.deriv2_halfDistSqCurve_bounds`: real-analyticity, exact first
  derivative, exact spectral second derivative, and two-sided $\psi(D / \sqrt{2})$ Hessian bounds
  along SPD geodesics.

## Source correspondence

* `sections/06_spd_action_bundle.tex` &
  `appendix/b_action_bundle.tex`:
  : global real-analytic chart `detOneExp`, `detOneLog`, and
  `whitenedExpFDerivEquiv`.
* `sections/05_certified_solver.tex` &
  `appendix/f_solver_recovery_proofs.tex`:
  , ,
  : `hasDerivAt_halfDistSqCurve_zero`,
  `deriv2_halfDistSq_exp_zero`, `deriv2_halfDistSqCurve_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Metric Set Topology
open Matrix (PosDefMatrix)
open scoped ContDiff ENNReal Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2607_06723

open Matrix.PosDefMatrix (frobNorm)
open NormedSpace (exp)

/-! ### Internal matrix, spectral, and scalar-kernel helpers -/

section Helpers

private def matEntryCLM {ι : Type*} [Fintype ι] (i j : ι) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma matEntryCLM_apply {ι : Type*} [Fintype ι] (i j : ι)
    (M : Matrix ι ι ℝ) : matEntryCLM i j M = M i j := rfl

private lemma isHermitian_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.eq

private lemma isHermitian_of_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    M.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hM

private lemma isHermitian_smul_real {ι : Type*} {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ℝ) : (c • H).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]

private lemma isHermitian_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (cfc Real.log M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)

private lemma posDef_symm_conj_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S P : Matrix ι ι ℝ} (hS : S.IsHermitian) (hSu : IsUnit S) (hP : P.PosDef) :
    (S * P * S).PosDef := by
  have hS_tr : Sᴴ = S := hS.eq
  nth_rw 1 [← hS_tr]
  exact hP.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hSu)

private lemma eigenvectorUnitary_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hH.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hH.eigenvectorUnitary

private lemma eigenvectorUnitary_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℝ) * (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 :=
  mul_eq_one_comm.mp (eigenvectorUnitary_transpose_mul hH)

private lemma conj_eigenvectorUnitary_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * H * (hH.eigenvectorUnitary : Matrix ι ι ℝ) =
      diagonal (fun i ↦ hH.eigenvalues i) := by
  simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hH.conjStarAlgAut_star_eigenvectorUnitary

private lemma frobNorm_sq_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    frobNorm M ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [PosDefMatrix.frobNorm_sq, PosDefMatrix.frobNormSq_def]

private lemma eq_zero_of_frobNorm_eq_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (h : frobNorm M = 0) : M = 0 := by
  have hsum : ∑ i, ∑ j, M i j ^ 2 = 0 := by rw [← frobNorm_sq_eq_sum, h, sq, zero_mul]
  ext i j
  exact sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))
    j (Finset.mem_univ j)

private lemma frobNorm_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U * Uᵀ = 1) (M : Matrix ι ι ℝ) :
    frobNorm (Uᵀ * M * U) = frobNorm M := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNorm_def,
    PosDefMatrix.frobNormSq_eq_trace_transpose_mul, PosDefMatrix.frobNormSq_eq_trace_transpose_mul]
  congr 1
  calc ((Uᵀ * M * U)ᵀ * (Uᵀ * M * U)).trace = (Uᵀ * (Mᵀ * M) * U).trace := by
        congr 1; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᵀ, hU, Matrix.one_mul]
    _ = (Mᵀ * M).trace := by rw [trace_mul_cycle, hU, Matrix.one_mul]

open scoped InnerProductSpace RealInnerProductSpace in
private lemma abs_trace_transpose_mul_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    |(Aᵀ * B).trace| ≤ frobNorm A * frobNorm B := by
  let toE (M : Matrix ι ι ℝ) : EuclideanSpace ℝ (ι × ι) :=
    (WithLp.equiv 2 (ι × ι → ℝ)).symm fun p ↦ M p.1 p.2
  have hfrob (M : Matrix ι ι ℝ) : frobNorm M = ‖toE M‖ := by
    rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def,
      EuclideanSpace.norm_eq (toE M), Fintype.sum_prod_type]
    simp [toE, Real.norm_eq_abs, sq_abs]
  have htr : (Aᵀ * B).trace = inner ℝ (toE A) (toE B) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [toE, WithLp.equiv_symm_apply, Pi.star_apply, star_trivial, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [htr, hfrob A, hfrob B]; exact abs_real_inner_le_norm (toE A) (toE B)

private lemma exp_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hUtU : Uᵀ * U = 1) (hUU : U * Uᵀ = 1) (M : Matrix ι ι ℝ) :
    U * exp M * Uᵀ = exp (U * M * Uᵀ) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := TauCeti.normedAlgebraRatOfReal
  exact (NormedSpace.exp_units_conj ⟨U, Uᵀ, hUU, hUtU⟩ M).symm

private lemma exp_real_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    exp (diagonal d) = diagonal (fun i ↦ Real.exp (d i)) := by
  rw [Matrix.exp_diagonal]; ext i j; by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]

private lemma conj_eigenvectorUnitary_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ℝ) :
    (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * exp (c • H) *
        (hH.eigenvectorUnitary : Matrix ι ι ℝ) =
      diagonal (fun i ↦ Real.exp (c * hH.eigenvalues i)) := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  have hconj := exp_conj_orthogonal (U := Uᵀ)
    (by simpa [transpose_transpose] using eigenvectorUnitary_mul_transpose hH)
    (by simpa [transpose_transpose] using eigenvectorUnitary_transpose_mul hH) (c • H)
  rw [transpose_transpose] at hconj
  rw [hconj, Matrix.mul_smul, Matrix.smul_mul, conj_eigenvectorUnitary_eq_diagonal hH,
    show c • diagonal (fun i ↦ hH.eigenvalues i) = diagonal (fun i ↦ c * hH.eigenvalues i) by
      ext i j; simp [diagonal_apply], exp_real_diagonal]

private lemma expFDeriv_real_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (Y : Matrix ι ι ℝ) (i j : ι) :
    (TauCeti.expFDeriv ℝ (diagonal d) Y) i j = dslope Real.exp (d i) (d j) * Y i j := by
  simpa only [RCLike.ofReal_real_eq_id, id_eq, Matrix.of_apply] using
    congrArg (fun M : Matrix ι ι ℝ ↦ M i j) (Matrix.expFDeriv_diagonal (𝕜 := ℝ) d Y)

private lemma dslope_exp_symm (a b : ℝ) : dslope Real.exp a b = dslope Real.exp b a := by
  by_cases h : b = a
  · subst h; rfl
  · rw [dslope_of_ne Real.exp h, dslope_of_ne Real.exp (Ne.symm h), slope_def_field,
      slope_def_field]
    field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr (Ne.symm h)]; ring

private lemma dslope_exp_mul_psiMajorant (a b : ℝ) :
    dslope Real.exp a b * psiMajorant ((a - b) / 2) = (Real.exp a + Real.exp b) / 2 := by
  by_cases hab : a = b
  · subst hab; simp [dslope_same]
  · set u : ℝ := (a - b) / 2
    have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hsinh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
    rw [dslope_of_ne Real.exp (Ne.symm hab), slope_def_field, psiMajorant_of_ne_zero hu]
    set m : ℝ := (a + b) / 2
    have ha_eq : Real.exp a = Real.exp m * Real.exp u := by
      rw [← Real.exp_add]; congr 1; dsimp [m, u]; ring
    have hb_eq : Real.exp b = Real.exp m * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; dsimp [m, u]; ring
    field_simp [hba, hsinh]
    rw [Real.cosh_eq, Real.sinh_eq, ha_eq, hb_eq, show b - a = -2 * u by dsimp [u]; ring]; ring

private def secondOrderExpKernel (a b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    ((1 - x) * dslope Real.exp ((1 - x) * a) ((1 - x) * b) * Real.exp (x * a) +
      x * dslope Real.exp (x * b) (x * a) * Real.exp ((1 - x) * a))

private lemma secondOrderExpKernel_same (a : ℝ) : secondOrderExpKernel a a = Real.exp a := by
  unfold secondOrderExpKernel
  have hcongr : (fun x : ℝ ↦
      (1 - x) * dslope Real.exp ((1 - x) * a) ((1 - x) * a) * Real.exp (x * a) +
        x * dslope Real.exp (x * a) (x * a) * Real.exp ((1 - x) * a)) = fun _ ↦ Real.exp a := by
    funext x; simp only [dslope_same, Real.deriv_exp]
    calc (1 - x) * Real.exp ((1 - x) * a) * Real.exp (x * a) +
          x * Real.exp (x * a) * Real.exp ((1 - x) * a)
        = ((1 - x) + x) * (Real.exp ((1 - x) * a) * Real.exp (x * a)) := by ring
      _ = Real.exp a := by rw [sub_add_cancel, one_mul, ← Real.exp_add]; congr 1; ring
  rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]

private lemma secondOrderExpKernel_of_ne {a b : ℝ} (hab : b ≠ a) :
    secondOrderExpKernel a b = 2 * (dslope Real.exp a b - Real.exp a) / (b - a) := by
  unfold secondOrderExpKernel
  have hsub_ne : b - a ≠ 0 := sub_ne_zero.mpr hab
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      (1 - x) * dslope Real.exp ((1 - x) * a) ((1 - x) * b) * Real.exp (x * a) +
        x * dslope Real.exp (x * b) (x * a) * Real.exp ((1 - x) * a) =
      (Real.exp ((1 - x) * b + x * a) + Real.exp ((1 - x) * a + x * b) -
        2 * Real.exp a) / (b - a) := by
    have hfin : ({(0 : ℝ), 1} : Set ℝ)ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff]; exact Set.Finite.measure_zero (by simp) volume
    filter_upwards [hfin] with x hx _
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hx0 : x ≠ 0 := hx.1
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx.2)
    have h1 : (1 - x) * b ≠ (1 - x) * a := fun h ↦ hab (mul_left_cancel₀ hx1 h)
    have h2 : x * b ≠ x * a := fun h ↦ hab (mul_left_cancel₀ hx0 h)
    rw [dslope_exp_symm (x * b) (x * a), dslope_of_ne Real.exp h1, dslope_of_ne Real.exp h2,
      slope_def_field, slope_def_field,
      show (1 - x) * b - (1 - x) * a = (1 - x) * (b - a) by ring,
      show x * b - x * a = x * (b - a) by ring,
      show (1 - x) * ((Real.exp ((1 - x) * b) - Real.exp ((1 - x) * a)) / ((1 - x) * (b - a))) *
          Real.exp (x * a) =
        (Real.exp ((1 - x) * b) * Real.exp (x * a) - Real.exp ((1 - x) * a) * Real.exp (x * a)) /
          (b - a) by field_simp [hx1, hsub_ne],
      show x * ((Real.exp (x * b) - Real.exp (x * a)) / (x * (b - a))) *
          Real.exp ((1 - x) * a) =
        (Real.exp ((1 - x) * a) * Real.exp (x * b) - Real.exp ((1 - x) * a) * Real.exp (x * a)) /
          (b - a) by field_simp [hx0, hsub_ne]]
    simp only [← Real.exp_add]
    rw [show (1 - x) * a + x * a = a by ring]; ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_div]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ Real.exp ((1 - x) * b + x * a)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ Real.exp ((1 - x) * a + x * b)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint3 : IntervalIntegrable (fun _ : ℝ ↦ 2 * Real.exp a) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    ← Real.dslope_exp_eq_integral b a, ← Real.dslope_exp_eq_integral a b,
    dslope_exp_symm b a, intervalIntegral.integral_const, sub_zero, one_smul]; ring

private def secondOrderTerm (a b : ℝ) : ℝ :=
  psiMajorant ((a - b) / 2) ^ 2 +
    a * Real.exp (-a) *
      ((Real.exp a + Real.exp b) / 2 - secondOrderExpKernel a b * psiMajorant ((a - b) / 2) ^ 2)

private lemma secondOrderTerm_symm_avg (a b : ℝ) :
    (secondOrderTerm a b + secondOrderTerm b a) / 2 = psiMajorant ((a - b) / 2) := by
  by_cases hab : b = a
  · subst hab; simp [secondOrderTerm, secondOrderExpKernel_same]
  · set u : ℝ := (a - b) / 2
    have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) two_ne_zero
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hsinh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
    have hpsi_neg : psiMajorant ((b - a) / 2) = psiMajorant u := by
      rw [show (b - a) / 2 = -u by dsimp [u]; ring, psiMajorant_neg]
    unfold secondOrderTerm
    rw [show (a - b) / 2 = u from rfl, hpsi_neg, secondOrderExpKernel_of_ne hab,
      secondOrderExpKernel_of_ne (Ne.symm hab), dslope_of_ne Real.exp hab,
      dslope_of_ne Real.exp (Ne.symm hab), slope_def_field, slope_def_field,
      psiMajorant_of_ne_zero hu]
    set m : ℝ := (a + b) / 2
    have ha_val : a = m + u := by dsimp [m, u]; ring
    have hb_val : b = m - u := by dsimp [m, u]; ring
    have hexpm_ne : Real.exp m ≠ 0 := (Real.exp_pos m).ne'
    have hexpu_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hexpa : Real.exp a = Real.exp m * Real.exp u := by rw [ha_val, Real.exp_add]
    have hexpb : Real.exp b = Real.exp m * (Real.exp u)⁻¹ := by
      rw [hb_val, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    have hexpna : Real.exp (-a) = (Real.exp m)⁻¹ * (Real.exp u)⁻¹ := by
      rw [ha_val, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    have hexpnb : Real.exp (-b) = (Real.exp m)⁻¹ * Real.exp u := by
      rw [hb_val, neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, Real.exp_neg]
    field_simp [hu, hba, hab', hsinh]
    rw [hexpa, hexpb, hexpna, hexpnb, Real.cosh_eq, Real.sinh_eq, Real.exp_neg,
      show b - a = -2 * u by dsimp [u]; ring, show a - b = 2 * u by dsimp [u]; ring]
    nth_rw 1 [ha_val]; nth_rw 1 [hb_val]
    field_simp [hexpm_ne, hexpu_ne]; ring

private lemma hasDerivAt_exp_const_mul_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp ((c * u) • A)) (c • (exp ((c * s) • A) * A)) s := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := TauCeti.normedAlgebraRatOfReal
  have hlin0 : HasDerivAt (fun h : ℝ ↦ (c * h) • A) (c • A) 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).const_mul c).smul_const A
  have hf0 : HasFDerivAt (exp : Matrix ι ι ℝ → Matrix ι ι ℝ)
      (TauCeti.expFDeriv ℝ (0 : Matrix ι ι ℝ)) ((c * (0 : ℝ)) • A) := by
    simpa using TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (0 : Matrix ι ι ℝ)
  have hexp0 : HasDerivAt (fun h : ℝ ↦ exp ((c * h) • A)) (c • A) 0 := by
    have h := hf0.comp_hasDerivAt 0 hlin0
    rwa [TauCeti.expFDeriv_zero, one_apply_eq_self] at h
  have hmul : HasDerivAt (fun h : ℝ ↦ exp ((c * s) • A) * exp ((c * h) • A))
      (c • (exp ((c * s) • A) * A)) ((fun u : ℝ ↦ u - s) s) := by
    dsimp only; rw [sub_self]
    simpa [Matrix.mul_smul] using hexp0.const_mul (exp ((c * s) • A))
  have hsub : HasDerivAt (fun u : ℝ ↦ u - s) 1 s := (hasDerivAt_id s).sub_const s
  have hcomp := (HasDerivAt.scomp (h := fun u : ℝ ↦ u - s) s hmul hsub).congr_deriv (one_smul _ _)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [Function.comp_apply, ← NormedSpace.exp_add_smul]; congr 2; ring

private lemma deriv_integral_unit_zero {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    deriv (fun s ↦ ∫ x in (0 : ℝ)..1, F x s) 0 =
      ∫ x in (0 : ℝ)..1, deriv (fun s ↦ F x s) 0 := by
  let Ft : ℝ → ℝ → ℝ := fun x s ↦ fderiv ℝ (Function.uncurry F) (x, s) (0, 1)
  have hFd (x t : ℝ) : HasDerivAt (fun τ ↦ F x τ) (Ft x t) t := by
    have hf : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
      ((hF.of_le (m := 1) (by simp)).differentiable one_ne_zero (x, t)).hasFDerivAt
    exact hf.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hFt_cont : Continuous (Function.uncurry Ft) :=
    ((hF.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (F := F) (Ft := Ft) (s := fun _ ↦ 1) (A := 0) (B := 1) (δ := 1) (a := 0) (t₀ := 0)
    (s' := 0) zero_lt_one hF.continuous.continuousOn hFt_cont.continuousOn
    (fun x _ t _ ↦ hFd x t) ⟨le_rfl, zero_le_one⟩
    (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hasDerivAt_const 0 1)
  rw [hleib.deriv, mul_zero, zero_add]
  exact intervalIntegral.integral_congr fun x _ ↦ (hFd x 0).deriv.symm

private lemma deriv2_exp_curve_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ℝ → Matrix ι ι ℝ} {μ : ι → ℝ} (hX : ContDiff ℝ ∞ X) (hX0 : X 0 = diagonal μ)
    (hV_symm : ∀ i j, deriv X 0 j i = deriv X 0 i j) (i : ι) :
    deriv (fun s ↦ deriv (fun u ↦ exp (X u)) s i i) 0 =
      Real.exp (μ i) * deriv (deriv X) 0 i i +
        ∑ j, secondOrderExpKernel (μ i) (μ j) * (deriv X 0 i j) ^ 2 := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := TauCeti.normedAlgebraRatOfReal
  let Λ : Matrix ι ι ℝ := diagonal μ
  let V : Matrix ι ι ℝ := deriv X 0
  let W : Matrix ι ι ℝ := deriv (deriv X) 0
  have hX_diff : Differentiable ℝ X := (hX.of_le (m := 1) (by simp)).differentiable one_ne_zero
  have hX'_diff : Differentiable ℝ (deriv X) :=
    (hX.of_le (m := 2) (by simp)).differentiable_deriv_two
  let Φ : ℝ → ℝ → Matrix ι ι ℝ := fun x s ↦ exp ((1 - x) • X s) * deriv X s * exp (x • X s)
  let F : ℝ → ℝ → ℝ := fun x s ↦ (Φ x s) i i
  have hF_sm : ContDiff ℝ ∞ (Function.uncurry F) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ exp ((1 - p.1) • X p.2)) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ∞)).comp
        ((contDiff_const.sub contDiff_fst).smul (hX.comp contDiff_snd))
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv X p.2) := hX.deriv'.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ exp (p.1 • X p.2)) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ∞)).comp
        (contDiff_fst.smul (hX.comp contDiff_snd))
    exact (matEntryCLM i i).contDiff.comp ((h1.mul h2).mul h3)
  have h1_eq (s : ℝ) : deriv (fun u ↦ exp (X u)) s i i = ∫ x in (0 : ℝ)..1, F x s := by
    have hd_expXs : HasDerivAt (fun u ↦ exp (X u)) (TauCeti.expFDeriv ℝ (X s) (deriv X s)) s :=
      (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (X s)).comp_hasDerivAt s (hX_diff s).hasDerivAt
    rw [hd_expXs.deriv, TauCeti.expFDeriv_apply_eq_integral]
    have hint : IntervalIntegrable (fun x : ℝ ↦ Φ x s) volume 0 1 :=
      Continuous.intervalIntegrable (by
        dsimp only [Φ]
        exact (((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ∞)).continuous.comp
          ((continuous_const.sub continuous_id).smul continuous_const)).mul
          continuous_const).mul ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ∞)).continuous.comp
            (continuous_id.smul continuous_const))) 0 1
    exact ((matEntryCLM i i).intervalIntegral_comp_comm hint).symm
  rw [funext h1_eq, deriv_integral_unit_zero hF_sm]
  have hdF0 (x : ℝ) : deriv (fun s ↦ F x s) 0 = Real.exp (μ i) * W i i +
      ∑ j, ((1 - x) * dslope Real.exp ((1 - x) * μ i) ((1 - x) * μ j) * Real.exp (x * μ i) +
        x * dslope Real.exp (x * μ j) (x * μ i) * Real.exp ((1 - x) * μ i)) * (V i j) ^ 2 := by
    have hd1 : HasDerivAt (fun s ↦ exp ((1 - x) • X s))
        (TauCeti.expFDeriv ℝ ((1 - x) • Λ) ((1 - x) • V)) 0 := by
      have hf : HasFDerivAt (exp : Matrix ι ι ℝ → Matrix ι ι ℝ)
          (TauCeti.expFDeriv ℝ ((1 - x) • Λ)) ((1 - x) • X 0) := by
        rw [hX0]; exact TauCeti.hasFDerivAt_exp (𝕂 := ℝ) ((1 - x) • Λ)
      exact hf.comp_hasDerivAt 0 ((hX_diff 0).hasDerivAt.const_smul (1 - x))
    have hd3 : HasDerivAt (fun s ↦ exp (x • X s))
        (TauCeti.expFDeriv ℝ (x • Λ) (x • V)) 0 := by
      have hf : HasFDerivAt (exp : Matrix ι ι ℝ → Matrix ι ι ℝ)
          (TauCeti.expFDeriv ℝ (x • Λ)) (x • X 0) := by
        rw [hX0]; exact TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (x • Λ)
      exact hf.comp_hasDerivAt 0 ((hX_diff 0).hasDerivAt.const_smul x)
    have hdΦ : HasDerivAt (fun s ↦ Φ x s)
        ((TauCeti.expFDeriv ℝ ((1 - x) • Λ) ((1 - x) • V) * deriv X 0 +
            exp ((1 - x) • X 0) * W) * exp (x • X 0) +
          exp ((1 - x) • X 0) * deriv X 0 * TauCeti.expFDeriv ℝ (x • Λ) (x • V)) 0 :=
      (hd1.mul (hX'_diff 0).hasDerivAt).mul hd3
    have hdF : HasDerivAt (fun s ↦ F x s)
        (((TauCeti.expFDeriv ℝ ((1 - x) • Λ) ((1 - x) • V) * deriv X 0 +
            exp ((1 - x) • X 0) * W) * exp (x • X 0) +
          exp ((1 - x) • X 0) * deriv X 0 * TauCeti.expFDeriv ℝ (x • Λ) (x • V)) i i) 0 :=
      (matEntryCLM i i).hasFDerivAt.comp_hasDerivAt 0 hdΦ
    rw [hdF.deriv, hX0]
    have hexp_cΛ (c : ℝ) : exp (c • diagonal μ) = diagonal (fun k ↦ Real.exp (c * μ k)) := by
      rw [show c • diagonal μ = diagonal (fun k ↦ c * μ k) by ext a b; simp [diagonal_apply],
        exp_real_diagonal]
    have hfd_cΛ (c : ℝ) (a b : ι) : (TauCeti.expFDeriv ℝ (c • Λ) (c • V)) a b =
        dslope Real.exp (c * μ a) (c * μ b) * (c * V a b) := by
      rw [show c • Λ = diagonal (fun k ↦ c * μ k) by ext p q; simp [Λ, diagonal_apply],
        expFDeriv_real_diagonal_apply]; simp
    rw [Matrix.add_mul, hexp_cΛ (1 - x), hexp_cΛ x]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hfd_cΛ]
    have hw_term : Real.exp ((1 - x) * μ i) * W i i * Real.exp (x * μ i) =
        Real.exp (μ i) * W i i := by
      rw [show Real.exp ((1 - x) * μ i) * W i i * Real.exp (x * μ i) =
          (Real.exp ((1 - x) * μ i) * Real.exp (x * μ i)) * W i i by ring, ← Real.exp_add]
      congr 2; ring
    rw [hw_term, add_right_comm, Finset.sum_mul, ← Finset.sum_add_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hVsym : V j i = V i j := hV_symm i j
    change dslope Real.exp ((1 - x) * μ i) ((1 - x) * μ j) * ((1 - x) * V i j) * V j i *
          Real.exp (x * μ i) +
        Real.exp ((1 - x) * μ i) * V i j * (dslope Real.exp (x * μ j) (x * μ i) * (x * V j i)) =
      ((1 - x) * dslope Real.exp ((1 - x) * μ i) ((1 - x) * μ j) * Real.exp (x * μ i) +
        x * dslope Real.exp (x * μ j) (x * μ i) * Real.exp ((1 - x) * μ i)) * (V i j) ^ 2
    rw [hVsym]; ring
  simp_rw [hdF0]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (μ i) * W i i) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint_j (j : ι) : IntervalIntegrable (fun x : ℝ ↦
      ((1 - x) * dslope Real.exp ((1 - x) * μ i) ((1 - x) * μ j) * Real.exp (x * μ i) +
        x * dslope Real.exp (x * μ j) (x * μ i) * Real.exp ((1 - x) * μ i)) * (V i j) ^ 2)
      volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hc1 : Continuous (fun x : ℝ ↦ dslope Real.exp ((1 - x) * μ i) ((1 - x) * μ j)) :=
      (Real.contDiff_dslope_exp 0).continuous.comp
        (((continuous_const.sub continuous_id).mul continuous_const).prodMk
          ((continuous_const.sub continuous_id).mul continuous_const))
    have hc2 : Continuous (fun x : ℝ ↦ dslope Real.exp (x * μ j) (x * μ i)) :=
      (Real.contDiff_dslope_exp 0).continuous.comp
        ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const))
    exact ((((continuous_const.sub continuous_id).mul hc1).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).add
      ((continuous_id.mul hc2).mul (Real.continuous_exp.comp
        ((continuous_const.sub continuous_id).mul continuous_const)))).mul continuous_const
  have hint_sum : IntervalIntegrable (fun x : ℝ ↦
      ∑ j : ι, ((1 - x) * dslope Real.exp ((1 - x) * μ i) ((1 - x) * μ j) * Real.exp (x * μ i) +
        x * dslope Real.exp (x * μ j) (x * μ i) * Real.exp ((1 - x) * μ i)) * (V i j) ^ 2)
      volume 0 1 :=
    (IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_j j).congr fun x _ ↦
      Finset.sum_apply x Finset.univ _
  rw [intervalIntegral.integral_add hint_c hint_sum, intervalIntegral.integral_const,
    sub_zero, one_smul, intervalIntegral.integral_finsetSum fun j _ ↦ hint_j j]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_mul_const _ _

private lemma deriv2_sandwich_exp_diag_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : ∀ i j, B j i = B i j) (μ : ι → ℝ) (i : ι) :
    deriv (fun s ↦ deriv (fun u ↦ exp ((-(1 / 2 : ℝ) * u) • B) * exp (diagonal μ) *
      exp ((-(1 / 2 : ℝ) * u) • B)) s i i) 0 =
      ∑ j, ((Real.exp (μ i) + Real.exp (μ j)) / 2) * (B i j) ^ 2 := by
  let E : ℝ → Matrix ι ι ℝ := fun s ↦ exp ((-(1 / 2 : ℝ) * s) • B)
  let D : Matrix ι ι ℝ := exp (diagonal μ)
  have hdE (s : ℝ) : HasDerivAt E (-(1 / 2 : ℝ) • (E s * B)) s :=
    hasDerivAt_exp_const_mul_smul B (-(1 / 2 : ℝ)) s
  have hE0 : E 0 = 1 := by simp [E]
  have hdG (s : ℝ) : HasDerivAt (fun u ↦ E u * D * E u)
      ((-(1 / 2 : ℝ) • (E s * B)) * D * E s + E s * D * (-(1 / 2 : ℝ) • (E s * B))) s :=
    ((hdE s).mul_const D).mul (hdE s)
  let E1 : Matrix ι ι ℝ := -(1 / 2 : ℝ) • (E 0 * B)
  have hdE1 : HasDerivAt (fun s ↦ -(1 / 2 : ℝ) • (E s * B)) (-(1 / 2 : ℝ) • (E1 * B)) 0 :=
    ((hdE 0).mul_const B).const_smul (-(1 / 2 : ℝ))
  let G20 : Matrix ι ι ℝ :=
    ((-(1 / 2 : ℝ) • (E1 * B)) * D * E 0 + E1 * D * E1) +
      (E1 * D * E1 + E 0 * D * (-(1 / 2 : ℝ) • (E1 * B)))
  have hd2G : HasDerivAt (deriv (fun u ↦ E u * D * E u)) G20 0 := by
    rw [show deriv (fun u ↦ E u * D * E u) = fun s ↦
        (-(1 / 2 : ℝ) • (E s * B)) * D * E s + E s * D * (-(1 / 2 : ℝ) • (E s * B)) from
      funext fun s ↦ (hdG s).deriv]
    exact ((hdE1.mul_const D).mul (hdE 0)).add (((hdE 0).mul_const D).mul hdE1)
  have hd2G_ii : HasDerivAt (fun s ↦ deriv (fun u ↦ E u * D * E u) s i i) (G20 i i) 0 :=
    (matEntryCLM i i).hasFDerivAt.comp_hasDerivAt 0 hd2G
  rw [hd2G_ii.deriv]
  let d : ι → ℝ := fun k ↦ Real.exp (μ k)
  have hG20 : G20 = (1 / 4 : ℝ) •
      (((B * B) * diagonal d + (B * diagonal d) * B) +
        ((B * diagonal d) * B + diagonal d * (B * B))) := by
    dsimp only [G20]
    rw [hE0, show E1 = -(1 / 2 : ℝ) • B by dsimp only [E1]; rw [hE0, Matrix.one_mul],
      show D = diagonal d from exp_real_diagonal μ, Matrix.mul_one, Matrix.one_mul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]; norm_num
  have ht1 : ((B * B) * diagonal d) i i = ∑ j, d i * (B i j) ^ 2 := by
    rw [mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hB i j]; ring
  have ht2 : ((B * diagonal d) * B) i i = ∑ j, d j * (B i j) ^ 2 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_diagonal, hB i j]; ring
  have ht3 : (diagonal d * (B * B)) i i = ∑ j, d i * (B i j) ^ 2 := by
    rw [diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hB i j]; ring
  rw [hG20, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    ht1, ht2, ht3, smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [d]; ring

end Helpers

/-! ### 1. Symmetric and trace-free symmetric subspaces & global analytic chart of `DetOneSPD` -/

section DetOneChart

/-- The real vector subspace of symmetric $k \times k$ real matrices
$\{X \in \mathbb{R}^{k \times k} : X^\top = X\}$. -/
def symSubspace (k : ℕ) : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) where
  carrier := {X | X.IsHermitian}
  add_mem' ha hb := ha.add hb
  zero_mem' := isHermitian_zero
  smul_mem' c _ hx := isHermitian_smul_real hx c

/-- Definitional carrier equality for `symSubspace`. -/
theorem symSubspace_def (k : ℕ) :
    (symSubspace k : Set (Matrix (Fin k) (Fin k) ℝ)) = {X | X.IsHermitian} := by rfl

@[simp]
theorem mem_symSubspace {k : ℕ} {X : Matrix (Fin k) (Fin k) ℝ} :
    X ∈ symSubspace k ↔ X.IsHermitian := by rfl

/-- The real vector subspace of trace-free symmetric $k \times k$ real matrices
$\{X \in \mathbb{R}^{k \times k} : X^\top = X \wedge \mathrm{tr}\, X = 0\}$. -/
def slSymSubspace (k : ℕ) : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ) where
  carrier := {X | X.IsHermitian ∧ X.trace = 0}
  add_mem' ha hb := ⟨ha.1.add hb.1, by rw [Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨isHermitian_zero, Matrix.trace_zero (Fin k) ℝ⟩
  smul_mem' c _ hx := ⟨isHermitian_smul_real hx.1 c, by rw [Matrix.trace_smul, hx.2, smul_zero]⟩

/-- Definitional carrier equality for `slSymSubspace`. -/
theorem slSymSubspace_def (k : ℕ) :
    (slSymSubspace k : Set (Matrix (Fin k) (Fin k) ℝ)) =
      {X | X.IsHermitian ∧ X.trace = 0} := by rfl

@[simp]
theorem mem_slSymSubspace {k : ℕ} {X : Matrix (Fin k) (Fin k) ℝ} :
    X ∈ slSymSubspace k ↔ X.IsHermitian ∧ X.trace = 0 := by rfl

/-- Every element of `slSymSubspace k` is a symmetric (`IsHermitian`) matrix. -/
theorem isHermitian_coe_slSymSubspace {k : ℕ} (X : slSymSubspace k) :
    (X : Matrix (Fin k) (Fin k) ℝ).IsHermitian := X.prop.1

@[simp]
theorem trace_coe_slSymSubspace {k : ℕ} (X : slSymSubspace k) :
    (X : Matrix (Fin k) (Fin k) ℝ).trace = 0 := X.prop.2

/-- The matrix exponential map from trace-free symmetric matrices `slSymSubspace k` onto the
determinant-one positive definite slice `DetOneSPD k`. -/
def detOneExp {k : ℕ} (X : slSymSubspace k) : DetOneSPD k :=
  ⟨⟨exp (X : Matrix (Fin k) (Fin k) ℝ), X.prop.1.posDef_exp⟩, by
    rw [PosDefMatrix.coe_mk, det_exp_of_isHermitian X.prop.1, X.prop.2, Real.exp_zero]⟩

/-- Underlying matrix formula for `detOneExp`. -/
theorem detOneExp_def {k : ℕ} (X : slSymSubspace k) :
    ((detOneExp X : DetOneSPD k) : Matrix (Fin k) (Fin k) ℝ) =
      exp (X : Matrix (Fin k) (Fin k) ℝ) := by rfl

@[simp]
theorem coe_detOneExp {k : ℕ} (X : slSymSubspace k) :
    ((detOneExp X : DetOneSPD k) : Matrix (Fin k) (Fin k) ℝ) =
      exp (X : Matrix (Fin k) (Fin k) ℝ) := by rfl

@[simp]
theorem detOneExp_zero {k : ℕ} : detOneExp (0 : slSymSubspace k) = 1 := by
  apply DetOneSPD.ext; ext : 1; simp [coe_detOneExp]

/-- The matrix logarithm map from `DetOneSPD k` into `slSymSubspace k`. -/
def detOneLog {k : ℕ} (S : DetOneSPD k) : slSymSubspace k :=
  ⟨cfc Real.log (S : Matrix (Fin k) (Fin k) ℝ), isHermitian_cfc_log _,
    Real.exp_injective <| by
      rw [← det_exp_of_isHermitian (isHermitian_cfc_log _), S.toPosDef.prop.exp_cfc_log,
        S.det_eq_one, Real.exp_zero]⟩

/-- Underlying matrix formula for `detOneLog`. -/
theorem detOneLog_def {k : ℕ} (S : DetOneSPD k) :
    (detOneLog S : Matrix (Fin k) (Fin k) ℝ) =
      cfc Real.log (S : Matrix (Fin k) (Fin k) ℝ) := by rfl

@[simp]
theorem coe_detOneLog {k : ℕ} (S : DetOneSPD k) :
    (detOneLog S : Matrix (Fin k) (Fin k) ℝ) =
      cfc Real.log (S : Matrix (Fin k) (Fin k) ℝ) := by rfl

@[simp]
theorem detOneLog_detOneExp {k : ℕ} (X : slSymSubspace k) : detOneLog (detOneExp X) = X := by
  ext : 1; rw [coe_detOneLog, coe_detOneExp, (isHermitian_coe_slSymSubspace X).cfc_log_exp]

@[simp]
theorem detOneExp_detOneLog {k : ℕ} (S : DetOneSPD k) : detOneExp (detOneLog S) = S := by
  apply DetOneSPD.ext; ext : 1; rw [coe_detOneExp, coe_detOneLog, S.toPosDef.prop.exp_cfc_log]

@[simp]
theorem detOneLog_one {k : ℕ} : detOneLog (1 : DetOneSPD k) = 0 := by
  rw [← detOneExp_zero, detOneLog_detOneExp]

/-- Global bijection between `slSymSubspace k` and `DetOneSPD k` given by matrix exponential and
matrix logarithm. -/
def detOneExpEquiv {k : ℕ} : slSymSubspace k ≃ DetOneSPD k where
  toFun := detOneExp
  invFun := detOneLog
  left_inv := detOneLog_detOneExp
  right_inv := detOneExp_detOneLog

@[simp]
theorem detOneExpEquiv_apply {k : ℕ} (X : slSymSubspace k) :
    detOneExpEquiv X = detOneExp X := by rfl

@[simp]
theorem detOneExpEquiv_symm_apply {k : ℕ} (S : DetOneSPD k) :
    detOneExpEquiv.symm S = detOneLog S := by rfl

/-- The matrix-valued exponential chart `X ↦ detOneExp X` on `slSymSubspace k` is globally real
analytic (`ContDiff ℝ ω`). -/
theorem contDiff_detOneExp {k : ℕ} :
    ContDiff ℝ ω (fun X : slSymSubspace k ↦
      ((detOneExp X : DetOneSPD k) : Matrix (Fin k) (Fin k) ℝ)) := by
  rw [show (fun X : slSymSubspace k ↦ ((detOneExp X : DetOneSPD k) : Matrix (Fin k) (Fin k) ℝ)) =
      exp ∘ (slSymSubspace k).subtypeL from funext coe_detOneExp]
  exact (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).comp (slSymSubspace k).subtypeL.contDiff

/-- The matrix logarithm `P ↦ cfc Real.log P` is real analytic (`ContDiffOn ℝ ω`) on the open cone
of symmetric positive definite $k \times k$ matrices. -/
theorem contDiffOn_detOneLog {k : ℕ} :
    ContDiffOn ℝ ω (fun P : Matrix (Fin k) (Fin k) ℝ ↦ cfc Real.log P) {P | P.PosDef} :=
  Matrix.contDiffOn_cfc_log (k := ω)

private lemma whitened_expFDeriv_mem_slSymSubspace {k : ℕ} (X Y : slSymSubspace k) :
    let S : Matrix (Fin k) (Fin k) ℝ := (detOneExp X).toPosDef.invSqrt
    S * TauCeti.expFDeriv ℝ (X : Matrix (Fin k) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) * S ∈
      slSymSubspace k := by
  intro S
  have hX := isHermitian_coe_slSymSubspace X
  have hY := isHermitian_coe_slSymSubspace Y
  let U := hX.eigenvectorUnitary
  let Um : Matrix (Fin k) (Fin k) ℝ := U
  let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) (star U)
  have he_apply (M : Matrix (Fin k) (Fin k) ℝ) : e M = Umᵀ * M * Um := by
    change ((Unitary.conjStarAlgAut ℝ (Matrix (Fin k) (Fin k) ℝ) (star U)) M) = _
    simp only [Um, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have he_invSqrt : e S = diagonal (fun i ↦ Real.exp (-(1 / 2 : ℝ) * hX.eigenvalues i)) := by
    have hS_eq : S = (exp X.val) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [S]; rw [PosDefMatrix.coe_invSqrt, coe_detOneExp]
    rw [hS_eq, hX.posDef_exp.rpow_eq_exp_smul_cfc_log, hX.cfc_log_exp, he_apply]
    exact conj_eigenvectorUnitary_exp hX (-(1 / 2 : ℝ))
  let W := S * TauCeti.expFDeriv ℝ X.val Y.val * S
  have heW_entry (i j : Fin k) : (e W) i j =
      (dslope Real.exp (hX.eigenvalues i) (hX.eigenvalues j) *
        Real.exp (-(hX.eigenvalues i + hX.eigenvalues j) / 2)) * (e Y.val) i j := by
    rw [show e W = e S * e (TauCeti.expFDeriv ℝ X.val Y.val) * e S by simp [W, map_mul],
      he_invSqrt, hX.expFDeriv_eigenbasis]
    simp only [diagonal_mul, mul_diagonal, Matrix.of_apply, RCLike.ofReal_real_eq_id, id_eq]
    rw [show Real.exp (-(1 / 2 : ℝ) * hX.eigenvalues i) *
          (dslope Real.exp (hX.eigenvalues i) (hX.eigenvalues j) * e Y.val i j) *
          Real.exp (-(1 / 2 : ℝ) * hX.eigenvalues j) =
        (dslope Real.exp (hX.eigenvalues i) (hX.eigenvalues j) *
          (Real.exp (-(1 / 2 : ℝ) * hX.eigenvalues i) *
            Real.exp (-(1 / 2 : ℝ) * hX.eigenvalues j))) * e Y.val i j by ring,
      ← Real.exp_add, show -(1 / 2 : ℝ) * hX.eigenvalues i + -(1 / 2 : ℝ) * hX.eigenvalues j =
        -(hX.eigenvalues i + hX.eigenvalues j) / 2 by ring]
  have heY_symm : (e Y.val)ᵀ = e Y.val := by
    rw [he_apply, transpose_mul, transpose_mul, transpose_transpose, isHermitian_transpose_eq hY,
      Matrix.mul_assoc]
  have heW_symm : (e W)ᵀ = e W := by
    ext i j
    rw [transpose_apply, heW_entry j i, heW_entry i j,
      dslope_exp_symm (hX.eigenvalues j) (hX.eigenvalues i),
      show -(hX.eigenvalues j + hX.eigenvalues i) / 2 =
        -(hX.eigenvalues i + hX.eigenvalues j) / 2 by ring, ← transpose_apply (e Y.val), heY_symm]
  have hW_symm : Wᵀ = W := by
    have hUW : W = Um * e W * Umᵀ := by
      rw [he_apply]; simp only [Matrix.mul_assoc]
      rw [eigenvectorUnitary_mul_transpose hX, Matrix.mul_one, ← Matrix.mul_assoc Um Umᵀ,
        eigenvectorUnitary_mul_transpose hX, Matrix.one_mul]
    rw [hUW, transpose_mul, transpose_mul, transpose_transpose, heW_symm, Matrix.mul_assoc]
  have htr_e (M : Matrix (Fin k) (Fin k) ℝ) : (e M).trace = M.trace := by
    rw [he_apply, trace_mul_cycle, eigenvectorUnitary_mul_transpose hX, Matrix.one_mul]
  have hW_tr : W.trace = 0 := by
    rw [← htr_e W, Matrix.trace, show (∑ i : Fin k, Matrix.diag (e W) i) = (e Y.val).trace from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.diag_apply, heW_entry i i, dslope_same, Real.deriv_exp, ← Real.exp_add,
          show hX.eigenvalues i + -(hX.eigenvalues i + hX.eigenvalues i) / 2 = 0 by ring,
          Real.exp_zero, one_mul]; rfl, htr_e, trace_coe_slSymSubspace Y]
  exact mem_slSymSubspace.mpr ⟨isHermitian_of_transpose_eq hW_symm, hW_tr⟩

private def whitenedExpFDerivLM {k : ℕ} (X : slSymSubspace k) :
    slSymSubspace k →ₗ[ℝ] slSymSubspace k where
  toFun Y :=
    ⟨((detOneExp X).toPosDef.invSqrt : Matrix (Fin k) (Fin k) ℝ) *
        TauCeti.expFDeriv ℝ X.val Y.val *
        ((detOneExp X).toPosDef.invSqrt : Matrix (Fin k) (Fin k) ℝ),
      whitened_expFDeriv_mem_slSymSubspace X Y⟩
  map_add' _ _ := by ext : 1; simp only [Submodule.coe_add, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by
    ext : 1; simp only [SetLike.val_smul, map_smul, smul_mul_assoc, mul_smul_comm, RingHom.id_apply]

private lemma bijective_whitenedExpFDerivLM {k : ℕ} (X : slSymSubspace k) :
    Function.Bijective (whitenedExpFDerivLM X) := by
  have hinj : Function.Injective (whitenedExpFDerivLM X) := by
    let Sh : Matrix (Fin k) (Fin k) ℝ := (detOneExp X).toPosDef.sqrt
    intro Y₁ Y₂ h
    have hval := congrArg (fun M ↦ Sh * Subtype.val M * Sh) h
    dsimp only [whitenedExpFDerivLM, LinearMap.coe_mk, AddHom.coe_mk, Sh] at hval
    simp only [Matrix.mul_assoc, PosDefMatrix.invSqrt_mul_sqrt, Matrix.mul_one] at hval
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul,
      Matrix.one_mul] at hval
    exact Subtype.ext ((isHermitian_coe_slSymSubspace X).bijective_expFDeriv.1 hval)
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- For any $X \in \mathfrak{sl}_{\mathrm{sym}}(k)$ with $S = \exp X$, the whitened exponential
differential $Y \mapsto S^{-1/2} (\mathrm{d}\exp_X(Y)) S^{-1/2}$ restricts to a continuous linear
automorphism of `slSymSubspace k`. -/
def whitenedExpFDerivEquiv {k : ℕ} (X : slSymSubspace k) :
    slSymSubspace k ≃L[ℝ] slSymSubspace k :=
  (LinearEquiv.ofBijective (whitenedExpFDerivLM X) (bijective_whitenedExpFDerivLM X))
    |>.toContinuousLinearEquiv

@[simp]
theorem coe_whitenedExpFDerivEquiv_apply {k : ℕ} (X Y : slSymSubspace k) :
    (whitenedExpFDerivEquiv X Y : Matrix (Fin k) (Fin k) ℝ) =
      ((detOneExp X).toPosDef.invSqrt : Matrix (Fin k) (Fin k) ℝ) *
        TauCeti.expFDeriv ℝ (X : Matrix (Fin k) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) *
        ((detOneExp X).toPosDef.invSqrt : Matrix (Fin k) (Fin k) ℝ) := by rfl

end DetOneChart

/-! ### 2. Exact first and second derivatives of half-squared AIRM distance along SPD geodesics -/

section GeodesicDistanceCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The SPD geodesic ray $t \mapsto Q^{1/2} \exp(t Z) Q^{1/2}$ starting at $Q$ with whitened
symmetric velocity $Z$. -/
def spdGeodesicCurve (Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian)
    (t : ℝ) : PosDefMatrix ι :=
  ⟨(Q.sqrt : Matrix ι ι ℝ) * exp (t • Z) * (Q.sqrt : Matrix ι ι ℝ),
    posDef_symm_conj_isUnit Q.sqrt.prop.1 Q.sqrt.prop.isUnit
      (isHermitian_smul_real hZ t).posDef_exp⟩

/-- Definitional matrix formula for `spdGeodesicCurve`. -/
theorem spdGeodesicCurve_def (Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian)
    (t : ℝ) : (spdGeodesicCurve Q Z hZ t : Matrix ι ι ℝ) =
      (Q.sqrt : Matrix ι ι ℝ) * exp (t • Z) * (Q.sqrt : Matrix ι ι ℝ) := by rfl

@[simp]
theorem coe_spdGeodesicCurve (Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian)
    (t : ℝ) : (spdGeodesicCurve Q Z hZ t : Matrix ι ι ℝ) =
      (Q.sqrt : Matrix ι ι ℝ) * exp (t • Z) * (Q.sqrt : Matrix ι ι ℝ) := by rfl

@[simp]
theorem spdGeodesicCurve_zero (Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian) :
    spdGeodesicCurve Q Z hZ 0 = Q := by
  ext : 1
  rw [coe_spdGeodesicCurve, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Q.sqrt_mul_sqrt]

theorem coe_spdGeodesicCurve_one (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian) (t : ℝ) :
    (spdGeodesicCurve 1 Z hZ t : Matrix ι ι ℝ) = exp (t • Z) := by
  have h1sqrt : ((1 : PosDefMatrix ι).sqrt : Matrix ι ι ℝ) = 1 := by
    rw [PosDefMatrix.coe_sqrt, PosDefMatrix.coe_one,
      (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).rpow_eq_exp_smul_cfc_log,
      show (1 : Matrix ι ι ℝ) = exp (0 : Matrix ι ι ℝ) by simp,
      (isHermitian_zero : (0 : Matrix ι ι ℝ).IsHermitian).cfc_log_exp, smul_zero,
      NormedSpace.exp_zero]
  rw [coe_spdGeodesicCurve, h1sqrt, Matrix.one_mul, Matrix.mul_one]

/-- Half-squared affine-invariant distance $\frac{1}{2} d_{\mathrm{AI}}(R_0, \gamma(t))^2$ from a
reference point $R_0$ along the SPD geodesic $\gamma(t) = Q^{1/2} \exp(t Z) Q^{1/2}$. -/
def halfDistSqCurve (R₀ Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian)
    (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dist R₀ (spdGeodesicCurve Q Z hZ t) ^ 2

/-- Definitional equality for `halfDistSqCurve`. -/
theorem halfDistSqCurve_def (R₀ Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian) :
    halfDistSqCurve R₀ Q Z hZ =
      fun t ↦ (1 / 2 : ℝ) * dist R₀ (spdGeodesicCurve Q Z hZ t) ^ 2 := by rfl

@[simp]
theorem halfDistSqCurve_apply (R₀ Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian)
    (t : ℝ) :
    halfDistSqCurve R₀ Q Z hZ t = (1 / 2 : ℝ) * dist R₀ (spdGeodesicCurve Q Z hZ t) ^ 2 := by rfl

theorem halfDistSqCurve_zero (R₀ Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian) :
    halfDistSqCurve R₀ Q Z hZ 0 = (1 / 2 : ℝ) * dist R₀ Q ^ 2 := by simp

/-- Along any SPD geodesic, the half-squared AIRM distance function `halfDistSqCurve R₀ Q Z hZ` is
globally real analytic (`ContDiff ℝ ω`). -/
theorem contDiff_halfDistSqCurve (R₀ Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ)
    (hZ : Z.IsHermitian) : ContDiff ℝ ω (halfDistSqCurve R₀ Q Z hZ) := by
  let Rnh : Matrix ι ι ℝ := R₀.invSqrt
  let M : ℝ → Matrix ι ι ℝ := fun t ↦ Rnh * (spdGeodesicCurve Q Z hZ t : Matrix ι ι ℝ) * Rnh
  have hM_sm : ContDiff ℝ ω M := by
    rw [show M = fun t ↦ Rnh * (Q.sqrt.val * exp (t • Z) * Q.sqrt.val) * Rnh by funext t; simp [M]]
    exact (contDiff_const.mul ((contDiff_const.mul
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).comp
        (contDiff_id.smul contDiff_const))).mul contDiff_const)).mul contDiff_const
  have hL_sm : ContDiff ℝ ω (fun t ↦ cfc Real.log (M t)) :=
    contDiffOn_univ.mp ((Matrix.contDiffOn_cfc_log (k := ω)).comp hM_sm.contDiffOn fun t _ ↦
      posDef_symm_conj_isUnit R₀.invSqrt.prop.1 R₀.invSqrt.prop.isUnit
        (spdGeodesicCurve Q Z hZ t).prop)
  rw [show halfDistSqCurve R₀ Q Z hZ =
      fun t ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, (cfc Real.log (M t) i j) ^ 2 by
    funext t
    rw [halfDistSqCurve_apply, PosDefMatrix.dist_def, ← PosDefMatrix.coe_invSqrt R₀,
      frobNorm_sq_eq_sum]]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((matEntryCLM i j).contDiff.comp hL_sm).pow 2)

private lemma halfDistSqCurve_shift_eq (R₀ Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ)
    (hZ : Z.IsHermitian) (t : ℝ) :
    let Gt : Matrix ι ι ℝ := (Q.invSqrt : Matrix ι ι ℝ) * exp (-(t / 2) • Z)
    let hGt : IsUnit Gt := Q.invSqrt.prop.isUnit.mul (Matrix.isUnit_exp _)
    let Pt : PosDefMatrix ι := PosDefMatrix.congr Gt hGt R₀
    dist Pt 1 = dist R₀ (spdGeodesicCurve Q Z hZ t) ∧
      ∀ s : ℝ, halfDistSqCurve R₀ Q Z hZ (t + s) = halfDistSqCurve Pt 1 Z hZ s := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := TauCeti.normedAlgebraRatOfReal
  intro Gt hGt Pt
  have hcongr (s : ℝ) :
      PosDefMatrix.congr Gt hGt (spdGeodesicCurve Q Z hZ (t + s)) = spdGeodesicCurve 1 Z hZ s := by
    ext : 1
    have hGt_t : Gtᵀ = exp (-(t / 2) • Z) * (Q.invSqrt : Matrix ι ι ℝ) := by
      dsimp only [Gt]
      rw [transpose_mul,
        isHermitian_transpose_eq (isHermitian_smul_real hZ (-(t / 2))).posDef_exp.1,
        isHermitian_transpose_eq Q.invSqrt.prop.1]
    rw [PosDefMatrix.coe_congr, hGt_t, coe_spdGeodesicCurve, coe_spdGeodesicCurve_one]
    dsimp only [Gt]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q.invSqrt.val Q.sqrt.val, Q.invSqrt_mul_sqrt, Matrix.one_mul,
      ← Matrix.mul_assoc Q.sqrt.val Q.invSqrt.val, Q.sqrt_mul_invSqrt, Matrix.one_mul,
      ← Matrix.mul_assoc, ← NormedSpace.exp_add_smul, ← NormedSpace.exp_add_smul,
      show -(t / 2) + (t + s) + -(t / 2) = s by ring]
  refine ⟨?_, fun s ↦ ?_⟩
  · have h0 := hcongr 0; rw [add_zero, spdGeodesicCurve_zero] at h0
    rw [← h0]; exact PosDefMatrix.dist_congr Gt hGt R₀ (spdGeodesicCurve Q Z hZ t)
  · rw [halfDistSqCurve_apply, halfDistSqCurve_apply, ← hcongr s,
      PosDefMatrix.dist_congr Gt hGt R₀ (spdGeodesicCurve Q Z hZ (t + s))]

private def eigenbasisMatrixCurve (P : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (s : ℝ) :
    Matrix ι ι ℝ :=
  let U : Matrix ι ι ℝ := P.prop.1.eigenvectorUnitary
  let Λ : Matrix ι ι ℝ := diagonal (fun i ↦ Real.log (P.prop.1.eigenvalues i))
  let Zeig : Matrix ι ι ℝ := Uᵀ * Z * U
  exp ((-(1 / 2 : ℝ) * s) • Zeig) * exp Λ * exp ((-(1 / 2 : ℝ) * s) • Zeig)

private def eigenbasisLogCurve (P : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (s : ℝ) :
    Matrix ι ι ℝ :=
  cfc Real.log (eigenbasisMatrixCurve P Z s)

private lemma eigenbasisLogCurve_props (P : PosDefMatrix ι) (Z : Matrix ι ι ℝ)
    (hZ : Z.IsHermitian) :
    let U : Matrix ι ι ℝ := P.prop.1.eigenvectorUnitary
    let μ : ι → ℝ := fun i ↦ Real.log (P.prop.1.eigenvalues i)
    (Uᵀ * Z * U).IsHermitian ∧
      ContDiff ℝ ω (eigenbasisLogCurve P Z) ∧
      eigenbasisLogCurve P Z 0 = diagonal μ ∧
      (∀ s : ℝ, exp (eigenbasisLogCurve P Z s) = eigenbasisMatrixCurve P Z s) ∧
      (∀ s : ℝ, halfDistSqCurve P 1 Z hZ s =
        (1 / 2 : ℝ) * ∑ i, ∑ j, (eigenbasisLogCurve P Z s i j) ^ 2) := by
  intro U μ
  let Λ : Matrix ι ι ℝ := diagonal μ
  let Zeig : Matrix ι ι ℝ := Uᵀ * Z * U
  have hP_herm := P.prop.1
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul hP_herm
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose hP_herm
  have hZeig_herm : Zeig.IsHermitian := isHermitian_of_transpose_eq <| by
    dsimp only [Zeig]
    rw [transpose_mul, transpose_mul, transpose_transpose, isHermitian_transpose_eq hZ,
      Matrix.mul_assoc]
  have hexpΛ : exp Λ = Uᵀ * P.val * U := by
    rw [conj_eigenvectorUnitary_eq_diagonal hP_herm, show Λ = diagonal μ from rfl,
      exp_real_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [μ, Real.exp_log (P.prop.eigenvalues_pos i)]
    · simp [hij]
  have hG_pos (s : ℝ) : (eigenbasisMatrixCurve P Z s).PosDef :=
    posDef_symm_conj_isUnit (isHermitian_smul_real hZeig_herm (-(1 / 2 : ℝ) * s)).posDef_exp.1
      (Matrix.isUnit_exp _) (isHermitian_of_transpose_eq (by simp)).posDef_exp
  have hG_sm : ContDiff ℝ ω (eigenbasisMatrixCurve P Z) := by
    unfold eigenbasisMatrixCurve
    have hE_sm : ContDiff ℝ ω (fun s : ℝ ↦ exp ((-(1 / 2 : ℝ) * s) • Zeig)) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).comp
        ((contDiff_const.mul contDiff_id).smul contDiff_const)
    exact (hE_sm.mul contDiff_const).mul hE_sm
  have hX_sm : ContDiff ℝ ω (eigenbasisLogCurve P Z) :=
    contDiffOn_univ.mp ((Matrix.contDiffOn_cfc_log (k := ω)).comp hG_sm.contDiffOn
      fun s _ ↦ hG_pos s)
  have hX0 : eigenbasisLogCurve P Z 0 = Λ := by
    unfold eigenbasisLogCurve eigenbasisMatrixCurve; dsimp only
    rw [mul_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
    exact (isHermitian_of_transpose_eq (by simp)).cfc_log_exp
  refine ⟨hZeig_herm, hX_sm, hX0, fun s ↦ (hG_pos s).exp_cfc_log, fun s ↦ ?_⟩
  rw [halfDistSqCurve_apply, dist_comm, PosDefMatrix.dist_def, coe_spdGeodesicCurve_one,
    (isHermitian_smul_real hZ s).posDef_exp.rpow_eq_exp_smul_cfc_log,
    (isHermitian_smul_real hZ s).cfc_log_exp, smul_smul]
  have hG_conj : U * eigenbasisMatrixCurve P Z s * Uᵀ =
      exp ((-(1 / 2 : ℝ) * s) • Z) * P.val * exp ((-(1 / 2 : ℝ) * s) • Z) := by
    have hE_conj : U * exp ((-(1 / 2 : ℝ) * s) • Zeig) * Uᵀ = exp ((-(1 / 2 : ℝ) * s) • Z) := by
      rw [exp_conj_orthogonal hUtU hUUt]; congr 1; dsimp only [Zeig]
      rw [Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      rw [hUUt, Matrix.mul_one, ← Matrix.mul_assoc U Uᵀ, hUUt, Matrix.one_mul]
    have hP_conj : U * exp Λ * Uᵀ = P.val := by
      rw [hexpΛ]; simp only [Matrix.mul_assoc]
      rw [hUUt, Matrix.mul_one, ← Matrix.mul_assoc U Uᵀ, hUUt, Matrix.one_mul]
    change U * (exp ((-(1 / 2 : ℝ) * s) • Zeig) * exp Λ * exp ((-(1 / 2 : ℝ) * s) • Zeig)) *
      Uᵀ = _
    rw [← hE_conj, ← hP_conj]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, ← Matrix.mul_assoc Uᵀ U, hUtU,
      Matrix.one_mul]
  have hUX_herm : (U * eigenbasisLogCurve P Z s * Uᵀ).IsHermitian := by
    have hXt : (eigenbasisLogCurve P Z s)ᵀ = eigenbasisLogCurve P Z s :=
      isHermitian_transpose_eq (isHermitian_cfc_log _)
    apply isHermitian_of_transpose_eq
    rw [transpose_mul, transpose_mul, transpose_transpose, hXt, ← Matrix.mul_assoc]
  have hlog_eq : cfc Real.log
      (exp ((-(1 / 2 : ℝ) * s) • Z) * P.val * exp ((-(1 / 2 : ℝ) * s) • Z)) =
      U * eigenbasisLogCurve P Z s * Uᵀ := by
    rw [← hG_conj, ← (hG_pos s).exp_cfc_log,
      ← show eigenbasisLogCurve P Z s = cfc Real.log (eigenbasisMatrixCurve P Z s) from rfl,
      exp_conj_orthogonal hUtU hUUt (eigenbasisLogCurve P Z s), hUX_herm.cfc_log_exp]
  rw [hlog_eq, show frobNorm (U * eigenbasisLogCurve P Z s * Uᵀ) =
      frobNorm (eigenbasisLogCurve P Z s) by
    simpa [transpose_transpose] using frobNorm_conj_orthogonal (U := Uᵀ)
      (by simpa [transpose_transpose] using hUtU) (eigenbasisLogCurve P Z s),
    frobNorm_sq_eq_sum]

private lemma deriv_eigenbasisLogCurve_zero_apply (P : PosDefMatrix ι) (Z : Matrix ι ι ℝ)
    (hZ : Z.IsHermitian) (i j : ι) :
    let U : Matrix ι ι ℝ := P.prop.1.eigenvectorUnitary
    let μ : ι → ℝ := fun k ↦ Real.log (P.prop.1.eigenvalues k)
    deriv (eigenbasisLogCurve P Z) 0 i j =
      -psiMajorant ((μ i - μ j) / 2) * (Uᵀ * Z * U) i j := by
  intro U μ
  let Λ : Matrix ι ι ℝ := diagonal μ
  let Zeig : Matrix ι ι ℝ := Uᵀ * Z * U
  let E : ℝ → Matrix ι ι ℝ := fun s ↦ exp ((-(1 / 2 : ℝ) * s) • Zeig)
  obtain ⟨_, hX_sm, hX0, hexpX, _⟩ := eigenbasisLogCurve_props P Z hZ
  have hX_diff : Differentiable ℝ (eigenbasisLogCurve P Z) :=
    (hX_sm.of_le (m := 1) (by simp)).differentiable one_ne_zero
  have hd_expX0 : HasDerivAt (fun s ↦ exp (eigenbasisLogCurve P Z s))
      (TauCeti.expFDeriv ℝ Λ (deriv (eigenbasisLogCurve P Z) 0)) 0 := by
    have hf : HasFDerivAt (exp : Matrix ι ι ℝ → Matrix ι ι ℝ) (TauCeti.expFDeriv ℝ Λ)
        (eigenbasisLogCurve P Z 0) := by rw [hX0]; exact TauCeti.hasFDerivAt_exp (𝕂 := ℝ) Λ
    exact hf.comp_hasDerivAt 0 (hX_diff 0).hasDerivAt
  have hdE0 : HasDerivAt E (-(1 / 2 : ℝ) • (E 0 * Zeig)) 0 :=
    hasDerivAt_exp_const_mul_smul Zeig (-(1 / 2 : ℝ)) 0
  have hdG0 : HasDerivAt (eigenbasisMatrixCurve P Z)
      ((-(1 / 2 : ℝ) • (E 0 * Zeig)) * exp Λ * E 0 +
        E 0 * exp Λ * (-(1 / 2 : ℝ) • (E 0 * Zeig))) 0 :=
    (hdE0.mul_const (exp Λ)).mul hdE0
  have hE0 : E 0 = 1 := by simp [E]
  rw [hE0, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul] at hdG0
  rw [funext hexpX] at hd_expX0
  have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) (hd_expX0.unique hdG0)
  rw [expFDeriv_real_diagonal_apply μ _ i j,
    show exp Λ = diagonal (fun k ↦ Real.exp (μ k)) from exp_real_diagonal μ] at hij
  simp only [Matrix.add_apply, smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, mul_diagonal,
    diagonal_mul, smul_eq_mul] at hij
  apply mul_left_cancel₀ (Real.dslope_exp_pos (μ i) (μ j)).ne'
  calc dslope Real.exp (μ i) (μ j) * deriv (eigenbasisLogCurve P Z) 0 i j
      = -(1 / 2) * (Zeig i j * Real.exp (μ j)) + -(1 / 2) * (Real.exp (μ i) * Zeig i j) := hij
    _ = -((Real.exp (μ i) + Real.exp (μ j)) / 2) * Zeig i j := by ring
    _ = dslope Real.exp (μ i) (μ j) * (-psiMajorant ((μ i - μ j) / 2) * Zeig i j) := by
        rw [← dslope_exp_mul_psiMajorant (μ i) (μ j)]; ring

/-- **Exact first derivative of half-squared AIRM distance along SPD geodesics.** At $t = 0$, the
curve $t \mapsto \frac{1}{2} d_{\mathrm{AI}}(R_0, Q^{1/2} \exp(t Z) Q^{1/2})^2$ has derivative
$-\mathrm{tr}((\log(Q^{-1/2} R_0 Q^{-1/2}))^\top Z)$. -/
theorem hasDerivAt_halfDistSqCurve_zero (R₀ Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ)
    (hZ : Z.IsHermitian) :
    HasDerivAt (halfDistSqCurve R₀ Q Z hZ)
      (-((cfc Real.log
          ((Q.invSqrt : Matrix ι ι ℝ) * (R₀ : Matrix ι ι ℝ) * (Q.invSqrt : Matrix ι ι ℝ)))ᵀ *
        Z).trace) 0 := by
  have hshift := (halfDistSqCurve_shift_eq R₀ Q Z hZ 0).2
  let G0 : Matrix ι ι ℝ := Q.invSqrt.val * exp (-(0 / 2 : ℝ) • Z)
  let P : PosDefMatrix ι := PosDefMatrix.congr G0
    (Q.invSqrt.prop.isUnit.mul (Matrix.isUnit_exp _)) R₀
  have hP_coe : P.val = Q.invSqrt.val * R₀.val * Q.invSqrt.val := by
    rw [PosDefMatrix.coe_congr, show G0 = Q.invSqrt.val by simp [G0],
      isHermitian_transpose_eq Q.invSqrt.prop.1]
  rw [show halfDistSqCurve R₀ Q Z hZ = halfDistSqCurve P 1 Z hZ from
      funext fun s ↦ by simpa [P, G0] using hshift s, ← hP_coe]
  let U : Matrix ι ι ℝ := P.prop.1.eigenvectorUnitary
  let μ : ι → ℝ := fun i ↦ Real.log (P.prop.1.eigenvalues i)
  let Λ : Matrix ι ι ℝ := diagonal μ
  let Zeig : Matrix ι ι ℝ := Uᵀ * Z * U
  obtain ⟨_, hX_sm, hX0, _, hf_eq⟩ := eigenbasisLogCurve_props P Z hZ
  have hX_diff : Differentiable ℝ (eigenbasisLogCurve P Z) :=
    (hX_sm.of_le (m := 1) (by simp)).differentiable one_ne_zero
  have hd_entry (i j : ι) : HasDerivAt (fun s ↦ eigenbasisLogCurve P Z s i j)
      (deriv (eigenbasisLogCurve P Z) 0 i j) 0 :=
    (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt 0 (hX_diff 0).hasDerivAt
  have hsum : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∑ i, ∑ j, (eigenbasisLogCurve P Z s i j) ^ 2)
      ((1 / 2 : ℝ) * ∑ i, ∑ j,
        2 * eigenbasisLogCurve P Z 0 i j * deriv (eigenbasisLogCurve P Z) 0 i j) 0 :=
    (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hd_entry i j).pow 2).congr_deriv (by push_cast; ring)).const_mul (1 / 2 : ℝ)
  rw [funext hf_eq]; refine hsum.congr_deriv ?_
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul P.prop.1
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose P.prop.1
  have hlogP : cfc Real.log P.val = U * Λ * Uᵀ := by
    have hUΛ_herm : (U * Λ * Uᵀ).IsHermitian := isHermitian_of_transpose_eq <| by
      rw [transpose_mul, transpose_mul, transpose_transpose, show Λᵀ = Λ by simp [Λ],
        ← Matrix.mul_assoc]
    have hexp_UΛ : exp (U * Λ * Uᵀ) = P.val := by
      rw [← exp_conj_orthogonal hUtU hUUt Λ, show Λ = diagonal μ from rfl, exp_real_diagonal,
        show diagonal (fun i ↦ Real.exp (μ i)) = Uᵀ * P.val * U by
          rw [conj_eigenvectorUnitary_eq_diagonal P.prop.1]; ext a b
          by_cases hab : a = b
          · subst hab; simp [μ, Real.exp_log (P.prop.eigenvalues_pos a)]
          · simp [hab]]
      simp only [Matrix.mul_assoc]
      rw [hUUt, Matrix.mul_one, ← Matrix.mul_assoc U Uᵀ, hUUt, Matrix.one_mul]
    rw [← hexp_UΛ, hUΛ_herm.cfc_log_exp]
  have htr_eq : ((cfc Real.log P.val)ᵀ * Z).trace = ∑ i, μ i * Zeig i i := by
    calc ((cfc Real.log P.val)ᵀ * Z).trace
        = (U * (Λ * (Uᵀ * Z))).trace := by
          rw [isHermitian_transpose_eq (isHermitian_cfc_log _), hlogP]
          simp only [Matrix.mul_assoc]
      _ = ((Λ * (Uᵀ * Z)) * U).trace := Matrix.trace_mul_comm U _
      _ = (Λ * Zeig).trace := by simp only [Zeig, Matrix.mul_assoc]
      _ = ∑ i, μ i * Zeig i i := by
          rw [Matrix.trace]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Λ, Matrix.diag_apply, diagonal_mul]
  rw [hX0, htr_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [diagonal_apply_eq, deriv_eigenbasisLogCurve_zero_apply P Z hZ i i]
    simp only [Zeig, U, μ, sub_self, zero_div, psiMajorant_zero]; ring
  · intro j _ hji; simp [diagonal_apply_ne _ hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Exact spectral second derivative of half-squared AIRM distance at the identity.** For any
$P \in \mathrm{SPD}$ with orthonormal eigenbasis $U$, log-eigenvalues $\mu_i = \log \lambda_i(P)$,
and symmetric velocity $Z$ ($Z_{\mathrm{eig}} = U^\top Z U$),
$\left.\frac{\mathrm{d}^2}{\mathrm{d}s^2}\right|_{s=0} \frac{1}{2} d_{\mathrm{AI}}(P, \exp(sZ))^2
= \sum_{i, j} \psi\!\left(\frac{\mu_i - \mu_j}{2}\right) (Z_{\mathrm{eig}})_{ij}^2$. -/
theorem deriv2_halfDistSq_exp_zero (P : PosDefMatrix ι) (Z : Matrix ι ι ℝ) (hZ : Z.IsHermitian) :
    let U : Matrix ι ι ℝ := P.prop.1.eigenvectorUnitary
    let μ : ι → ℝ := fun i ↦ Real.log (P.prop.1.eigenvalues i)
    let Zeig : Matrix ι ι ℝ := Uᵀ * Z * U
    deriv (deriv (halfDistSqCurve P 1 Z hZ)) 0 =
      ∑ i, ∑ j, psiMajorant ((μ i - μ j) / 2) * (Zeig i j) ^ 2 := by
  intro U μ Zeig
  obtain ⟨hZeig_herm, hX_sm, hX0, hexpX, hf_eq⟩ := eigenbasisLogCurve_props P Z hZ
  have hX_inf : ContDiff ℝ ∞ (eigenbasisLogCurve P Z) := hX_sm.of_le le_top
  have hX_c2 : ContDiff ℝ 2 (eigenbasisLogCurve P Z) := hX_sm.of_le (by simp)
  have hX_diff : Differentiable ℝ (eigenbasisLogCurve P Z) := hX_c2.differentiable two_ne_zero
  have hX'_diff : Differentiable ℝ (deriv (eigenbasisLogCurve P Z)) :=
    hX_c2.differentiable_deriv_two
  let V : Matrix ι ι ℝ := deriv (eigenbasisLogCurve P Z) 0
  let W : Matrix ι ι ℝ := deriv (deriv (eigenbasisLogCurve P Z)) 0
  have hd_entry (i j : ι) (s : ℝ) : HasDerivAt (fun u ↦ eigenbasisLogCurve P Z u i j)
      (deriv (eigenbasisLogCurve P Z) s i j) s :=
    (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt s (hX_diff s).hasDerivAt
  have hd2_entry (i j : ι) : HasDerivAt (fun s ↦ deriv (eigenbasisLogCurve P Z) s i j) (W i j) 0 :=
    (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt 0 (hX'_diff 0).hasDerivAt
  have hdf1 (s : ℝ) : deriv (halfDistSqCurve P 1 Z hZ) s =
      ∑ i, ∑ j, eigenbasisLogCurve P Z s i j * deriv (eigenbasisLogCurve P Z) s i j := by
    rw [funext hf_eq]
    have hinner : HasDerivAt (fun u ↦ ∑ i, ∑ j, (eigenbasisLogCurve P Z u i j) ^ 2)
        (∑ i, ∑ j, 2 * eigenbasisLogCurve P Z s i j * deriv (eigenbasisLogCurve P Z) s i j) s :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((hd_entry i j s).pow 2).congr_deriv (by push_cast; ring)
    rw [(hinner.const_mul (1 / 2 : ℝ)).deriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdf2 : deriv (deriv (halfDistSqCurve P 1 Z hZ)) 0 =
      (∑ i, ∑ j, (V i j) ^ 2) + ∑ i, μ i * W i i := by
    rw [funext hdf1]
    have hsum : HasDerivAt
        (fun s ↦ ∑ i, ∑ j, eigenbasisLogCurve P Z s i j * deriv (eigenbasisLogCurve P Z) s i j)
        (∑ i, ∑ j, (V i j * V i j + eigenbasisLogCurve P Z 0 i j * W i j)) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (hd_entry i j 0).mul (hd2_entry i j)
    rw [hsum.deriv, hX0]; simp only [← sq, Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [diagonal_apply_eq]
    · intro j _ hji; simp [diagonal_apply_ne _ hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hV_psi (i j : ι) : V i j = -psiMajorant ((μ i - μ j) / 2) * Zeig i j :=
    deriv_eigenbasisLogCurve_zero_apply P Z hZ i j
  have hZeig_symm (i j : ι) : Zeig j i = Zeig i j := by
    rw [← transpose_apply Zeig, isHermitian_transpose_eq hZeig_herm]
  have hV_symm (i j : ι) : V j i = V i j := by
    rw [hV_psi j i, hV_psi i j, hZeig_symm i j,
      show (μ j - μ i) / 2 = -((μ i - μ j) / 2) by ring, psiMajorant_neg]
  have hWii (i : ι) : W i i = Real.exp (-μ i) *
      (∑ j, (((Real.exp (μ i) + Real.exp (μ j)) / 2 -
        secondOrderExpKernel (μ i) (μ j) * psiMajorant ((μ i - μ j) / 2) ^ 2) *
          (Zeig i j) ^ 2)) := by
    have hd_lhs := deriv2_exp_curve_diag_zero hX_inf hX0 hV_symm i
    rw [funext hexpX] at hd_lhs
    have heq := hd_lhs.symm.trans (deriv2_sandwich_exp_diag_zero hZeig_symm μ i)
    have hV2 (j : ι) : (V i j) ^ 2 = psiMajorant ((μ i - μ j) / 2) ^ 2 * (Zeig i j) ^ 2 := by
      rw [hV_psi i j]; ring
    dsimp only [V, W] at *; simp_rw [hV2] at heq
    have hexp_inv : Real.exp (-μ i) * Real.exp (μ i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc W i i = Real.exp (-μ i) * (Real.exp (μ i) * W i i) := by
          rw [← mul_assoc, hexp_inv, one_mul]
      _ = Real.exp (-μ i) * ((∑ j, ((Real.exp (μ i) + Real.exp (μ j)) / 2) * (Zeig i j) ^ 2) -
            ∑ j, secondOrderExpKernel (μ i) (μ j) *
              (psiMajorant ((μ i - μ j) / 2) ^ 2 * (Zeig i j) ^ 2)) := by congr 1; linarith
      _ = _ := by
          rw [← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdf2, show (∑ i, ∑ j, (V i j) ^ 2) + (∑ i, μ i * W i i) =
      ∑ i, ∑ j, secondOrderTerm (μ i) (μ j) * (Zeig i j) ^ 2 by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hWii i, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hV_psi i j]; unfold secondOrderTerm; ring]
  have hswap : (∑ i, ∑ j, secondOrderTerm (μ i) (μ j) * (Zeig i j) ^ 2) =
      ∑ i, ∑ j, secondOrderTerm (μ j) (μ i) * (Zeig i j) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hZeig_symm i j]
  calc (∑ i, ∑ j, secondOrderTerm (μ i) (μ j) * (Zeig i j) ^ 2)
      = ((∑ i, ∑ j, secondOrderTerm (μ i) (μ j) * (Zeig i j) ^ 2) +
          (∑ i, ∑ j, secondOrderTerm (μ j) (μ i) * (Zeig i j) ^ 2)) / 2 := by rw [← hswap]; ring
    _ = ∑ i, ∑ j, ((secondOrderTerm (μ i) (μ j) + secondOrderTerm (μ j) (μ i)) / 2) *
          (Zeig i j) ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ j, psiMajorant ((μ i - μ j) / 2) * (Zeig i j) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [secondOrderTerm_symm_avg]

/-- **Two-sided Hessian comparison bounds along any SPD geodesic.** For all
$R_0, Q \in \mathrm{SPD}$, symmetric $Z$, and $t \in \mathbb{R}$, writing
$\gamma(t) = Q^{1/2} \exp(t Z) Q^{1/2}$,
$\|Z\|_F^2 \le \frac{\mathrm{d}^2}{\mathrm{d}t^2}\!\left(\frac{1}{2}
d_{\mathrm{AI}}(R_0, \gamma(t))^2\right) \le
\psi\!\left(\frac{d_{\mathrm{AI}}(R_0, \gamma(t))}{\sqrt{2}}\right) \|Z\|_F^2$. -/
theorem deriv2_halfDistSqCurve_bounds (R₀ Q : PosDefMatrix ι) (Z : Matrix ι ι ℝ)
    (hZ : Z.IsHermitian) (t : ℝ) :
    frobNorm Z ^ 2 ≤ deriv (deriv (halfDistSqCurve R₀ Q Z hZ)) t ∧
      deriv (deriv (halfDistSqCurve R₀ Q Z hZ)) t ≤
        psiMajorant (dist R₀ (spdGeodesicCurve Q Z hZ t) / Real.sqrt 2) * frobNorm Z ^ 2 := by
  let Gt : Matrix ι ι ℝ := Q.invSqrt.val * exp (-(t / 2) • Z)
  let hGt : IsUnit Gt := Q.invSqrt.prop.isUnit.mul (Matrix.isUnit_exp _)
  let Pt : PosDefMatrix ι := PosDefMatrix.congr Gt hGt R₀
  obtain ⟨hdist_Pt, hshift⟩ := halfDistSqCurve_shift_eq R₀ Q Z hZ t
  have h_c2 : ContDiff ℝ 2 (halfDistSqCurve R₀ Q Z hZ) :=
    (contDiff_halfDistSqCurve R₀ Q Z hZ).of_le (by simp)
  have hd2_shift : deriv (deriv (halfDistSqCurve R₀ Q Z hZ)) t =
      deriv (deriv (halfDistSqCurve Pt 1 Z hZ)) 0 := by
    have hd1 : (fun s ↦ deriv (halfDistSqCurve R₀ Q Z hZ) (t + s)) =
        deriv (halfDistSqCurve Pt 1 Z hZ) := by
      funext s; rw [← funext hshift]
      have hc : HasDerivAt (fun u ↦ halfDistSqCurve R₀ Q Z hZ (t + u))
          (deriv (halfDistSqCurve R₀ Q Z hZ) (t + s)) s := by
        simpa [Function.comp_def, mul_one] using
          (h_c2.differentiable two_ne_zero (t + s)).hasDerivAt.comp s
            ((hasDerivAt_id s).const_add t)
      exact hc.deriv.symm
    have hc2 : HasDerivAt (fun s ↦ deriv (halfDistSqCurve R₀ Q Z hZ) (t + s))
        (deriv (deriv (halfDistSqCurve R₀ Q Z hZ)) t) 0 := by
      simpa [Function.comp_def, mul_one, add_zero] using
        (h_c2.differentiable_deriv_two (t + 0)).hasDerivAt.comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add t)
    rw [← hd1]; exact hc2.deriv.symm
  rw [hd2_shift, ← hdist_Pt, deriv2_halfDistSq_exp_zero Pt Z hZ]
  let U : Matrix ι ι ℝ := Pt.prop.1.eigenvectorUnitary
  let μ : ι → ℝ := fun i ↦ Real.log (Pt.prop.1.eigenvalues i)
  let Zeig : Matrix ι ι ℝ := Uᵀ * Z * U
  have hfrob_Z : (∑ i, ∑ j, (Zeig i j) ^ 2) = frobNorm Z ^ 2 := by
    rw [← frobNorm_sq_eq_sum Zeig,
      frobNorm_conj_orthogonal (eigenvectorUnitary_mul_transpose Pt.prop.1) Z]
  have hsum_μ : ∑ k, (μ k) ^ 2 = dist Pt 1 ^ 2 := by
    rw [PosDefMatrix.dist_one_right Pt, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]
  refine ⟨?_, ?_⟩
  · rw [← hfrob_Z]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_psiMajorant ((μ i - μ j) / 2)) (sq_nonneg _)
  · rw [← hfrob_Z, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have habs_le : |(μ i - μ j) / 2| ≤ dist Pt 1 / Real.sqrt 2 := by
      by_cases hij : i = j
      · subst hij; simp only [sub_self, zero_div, abs_zero]
        exact div_nonneg dist_nonneg (Real.sqrt_nonneg 2)
      · have hpair : (μ i) ^ 2 + (μ j) ^ 2 ≤ ∑ k, (μ k) ^ 2 := by
          simpa [Finset.sum_pair hij] using
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset ι))
              fun k _ _ ↦ sq_nonneg (μ k)
        have hsq : ((μ i - μ j) / 2) ^ 2 ≤ (dist Pt 1 / Real.sqrt 2) ^ 2 := by
          rw [div_pow (dist Pt 1), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hsum_μ]
          have hid : ((μ i - μ j) / 2) ^ 2 + ((μ i + μ j) / 2) ^ 2 =
              ((μ i) ^ 2 + (μ j) ^ 2) / 2 := by ring
          linarith [sq_nonneg ((μ i + μ j) / 2)]
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (div_nonneg dist_nonneg (Real.sqrt_nonneg 2)))
    rw [show psiMajorant ((μ i - μ j) / 2) = psiMajorant |(μ i - μ j) / 2| by
      rcases le_total 0 ((μ i - μ j) / 2) with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, psiMajorant_neg]]
    exact strictMonoOn_psiMajorant.monotoneOn (abs_nonneg _)
      (div_nonneg dist_nonneg (Real.sqrt_nonneg 2)) habs_le

end GeodesicDistanceCalculus

end Papers.arxiv_2607_06723
