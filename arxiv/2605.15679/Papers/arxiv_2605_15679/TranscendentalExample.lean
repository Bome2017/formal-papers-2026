module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Spectral separation of
   variables from equivalent Lagrangian systems", arXiv:2605.15679 (v1),
   https://arxiv.org/abs/2605.15679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_15679.Separation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Four-Dimensional Transcendental Potential Example

Formalization of Section 4.3 of Mattia Scomparin, *Spectral separation of variables from
equivalent Lagrangian systems* (`arXiv:2605.15679v1`), Eqs. (59)--(69) (lines 1347--1435): the
verbatim Eq. (60) potential and singular matrix `A_paper`, and the repaired additive potential with
invertible `diag(lam₁, lam₂, lam₁, lam₂)` and `weak_spectral_separation` witness.

See `README.md#formalization-notes` and `Papers/arxiv_2605_15679/Errata.lean`. All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_15679

open Matrix

private noncomputable def coord4 (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  EuclideanSpace.proj k
@[simp] private lemma coord4_apply (k : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) :
    coord4 k q = q.ofLp k := by rfl
private lemma hasFDerivAt_coord4 (k : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y.ofLp k) (coord4 k) q :=
  (coord4 k).hasFDerivAt
private lemma one_add_sq_ne_zero (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
private lemma hasFDerivAt_one_add_sq (k : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 + y.ofLp k ^ 2)
      ((2 * q.ofLp k) • coord4 k) q :=
  (((hasFDerivAt_coord4 k q).pow 2).const_add 1).congr_fderiv (by ext w; simp)
private lemma hasFDerivAt_log_one_add_sq (k : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.log (1 + y.ofLp k ^ 2))
      ((2 * q.ofLp k * (1 + q.ofLp k ^ 2)⁻¹) • coord4 k) q :=
  ((hasFDerivAt_one_add_sq k q).log (one_add_sq_ne_zero (q.ofLp k))).congr_fderiv
    (by ext w; simp; ring)
private lemma hasFDerivAt_inv_one_add_sq (k : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (1 + y.ofLp k ^ 2)⁻¹)
      ((-2 * q.ofLp k / (1 + q.ofLp k ^ 2) ^ 2) • coord4 k) q :=
  ((hasFDerivAt_inv (one_add_sq_ne_zero (q.ofLp k))).comp q
    (hasFDerivAt_one_add_sq k q)).congr_fderiv (by ext w; simp; ring)
private lemma hasFDerivAt_two_mul_div_one_add_sq (k : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ 2 * y.ofLp k * (1 + y.ofLp k ^ 2)⁻¹)
      ((2 * (1 - q.ofLp k ^ 2) / (1 + q.ofLp k ^ 2) ^ 2) • coord4 k) q := by
  refine (((hasFDerivAt_coord4 k q).const_mul 2).mul
    (hasFDerivAt_inv_one_add_sq k q)).congr_fderiv ?_
  ext w; simp only [add_apply, smul_apply, smul_eq_mul, coord4_apply]
  have hne := one_add_sq_ne_zero (q.ofLp k); field_simp [hne]; ring
private lemma hessianMatrix_eq_of_cols {U : EuclideanSpace ℝ (Fin 4) → ℝ} (hU : ContDiff ℝ 2 U)
    {M : Matrix (Fin 4) (Fin 4) ℝ} {q : EuclideanSpace ℝ (Fin 4)}
    {f : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    (hd : ∀ c, HasFDerivAt (partialDeriv U c) (f c) q)
    (hc : ∀ r c, f c (EuclideanSpace.single r 1) = M r c) : Optimization.hessianMatrix U q = M := by
  have hdiff := (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) q
  ext r c; rw [hessianMatrix_eq_fderiv_partialDeriv hdiff r c, (hd c).fderiv, hc r c]

/-! ### Orthogonal spectral matrix `Q` and the paper's singular rank-2 matrix `A` -/

section MatrixAndCoords

/-- The orthogonal matrix `Q ∈ O(4)` implementing the `(q₁, q₃)` and `(q₂, q₄)` rotations. -/
noncomputable def transcendentalQ : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / Real.sqrt 2) •
    Matrix.of ![![(1 : ℝ), 1, 0, 0], ![0, 0, 1, 1], ![1, -1, 0, 0], ![0, 0, 1, -1]]
theorem transcendentalQ_def : transcendentalQ = (1 / Real.sqrt 2) •
    Matrix.of ![![(1 : ℝ), 1, 0, 0], ![0, 0, 1, 1], ![1, -1, 0, 0], ![0, 0, 1, -1]] := by rfl
@[simp] theorem transcendentalQ_apply (i j : Fin 4) : transcendentalQ i j = (1 / Real.sqrt 2) *
    (![![(1 : ℝ), 1, 0, 0], ![0, 0, 1, 1], ![1, -1, 0, 0], ![0, 0, 1, -1]] i j) := by rfl

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]; norm_num

/-- `transcendentalQ` belongs to the orthogonal group `O(4)`. -/
theorem transcendentalQ_mem_orthogonalGroup :
    transcendentalQ ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; have hs := inv_sqrt_two_mul_self
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, transcendentalQ_apply, one_div, Fin.isValue] <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith [hs]

/-- Explicit formulas for `x = Qᵀ q` under `transcendentalQ`. -/
theorem spectralCoord_transcendentalQ (q : EuclideanSpace ℝ (Fin 4)) :
    (spectralCoord transcendentalQ q).ofLp 0 = (q.ofLp 0 + q.ofLp 2) / Real.sqrt 2 ∧
      (spectralCoord transcendentalQ q).ofLp 1 = (q.ofLp 0 - q.ofLp 2) / Real.sqrt 2 ∧
      (spectralCoord transcendentalQ q).ofLp 2 = (q.ofLp 1 + q.ofLp 3) / Real.sqrt 2 ∧
      (spectralCoord transcendentalQ q).ofLp 3 = (q.ofLp 1 - q.ofLp 3) / Real.sqrt 2 := by
  simp only [spectralCoord_apply_coord, Fin.sum_univ_four, transcendentalQ_apply, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Explicit inverse transformation `q = Q x` under `transcendentalQ`. -/
theorem mulVecCLM_transcendentalQ (x : EuclideanSpace ℝ (Fin 4)) :
    (mulVecCLM transcendentalQ x).ofLp 0 = (x.ofLp 0 + x.ofLp 1) / Real.sqrt 2 ∧
      (mulVecCLM transcendentalQ x).ofLp 1 = (x.ofLp 2 + x.ofLp 3) / Real.sqrt 2 ∧
      (mulVecCLM transcendentalQ x).ofLp 2 = (x.ofLp 0 - x.ofLp 1) / Real.sqrt 2 ∧
      (mulVecCLM transcendentalQ x).ofLp 3 = (x.ofLp 2 - x.ofLp 3) / Real.sqrt 2 := by
  simp only [mulVecCLM_apply_coord, Fin.sum_univ_four, transcendentalQ_apply, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- Singular rank-2 block kinetic matrix with eigenvalues `2, 0, 2, 0`. -/
def transcendentalPaperA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 : ℝ), 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]]
theorem transcendentalPaperA_def : transcendentalPaperA =
    Matrix.of ![![(1 : ℝ), 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]] := by rfl
@[simp] theorem transcendentalPaperA_apply (i j : Fin 4) : transcendentalPaperA i j =
    ![![(1 : ℝ), 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]] i j := by rfl

/-- `transcendentalPaperA` is symmetric. -/
theorem transcendentalPaperA_isSymm : transcendentalPaperA.IsSymm := by
  ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> rfl

/-- `Qᵀ A_paper Q = diag(2, 0, 2, 0)`. -/
theorem transcendentalQ_transpose_mul_paperA_mul_Q :
    transcendentalQᵀ * transcendentalPaperA * transcendentalQ =
      Matrix.diagonal ![(2 : ℝ), 0, 2, 0] := by
  have hs := inv_sqrt_two_mul_self; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, transcendentalQ_apply,
    transcendentalPaperA_apply, Matrix.diagonal_apply, one_div, Fin.isValue]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith [hs]

/-- The singular rank-2 matrix `transcendentalPaperA` has zero determinant. -/
theorem det_transcendentalPaperA : transcendentalPaperA.det = 0 := by
  have hQ1 : transcendentalQ * transcendentalQᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp transcendentalQ_mem_orthogonalGroup
  have hQdet : transcendentalQ.det * transcendentalQ.det = 1 := by
    have h1 := congrArg Matrix.det hQ1
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  have hdiag := congrArg Matrix.det transcendentalQ_transpose_mul_paperA_mul_Q
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Fin.prod_univ_four] at hdiag
  norm_num [Fin.isValue] at hdiag; rcases hdiag with (h | h) | h <;> nlinarith [hQdet]

/-- `transcendentalPaperA` is not invertible, violating the invertibility hypothesis. -/
theorem not_isUnit_det_transcendentalPaperA : ¬ IsUnit transcendentalPaperA.det := by
  rw [det_transcendentalPaperA]; exact not_isUnit_zero

end MatrixAndCoords

/-! ### Multiplicatively coupled transcendental potential and obstructions -/

section PaperPotential

/-- Transcendental potential on `ℝ^4` with multiplicative coupling `e^{q₁} sin(q₂)`. -/
noncomputable def transcendentalPaperPotential (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.exp (q.ofLp 0) * Real.sin (q.ofLp 1) + Real.arctan (q.ofLp 2) +
    Real.log (1 + q.ofLp 3 ^ 2) + q.ofLp 0 * q.ofLp 2 + q.ofLp 1 * q.ofLp 3
theorem transcendentalPaperPotential_def :
    transcendentalPaperPotential = fun q : EuclideanSpace ℝ (Fin 4) ↦
      Real.exp (q.ofLp 0) * Real.sin (q.ofLp 1) + Real.arctan (q.ofLp 2) +
        Real.log (1 + q.ofLp 3 ^ 2) + q.ofLp 0 * q.ofLp 2 + q.ofLp 1 * q.ofLp 3 := by rfl
@[simp] theorem transcendentalPaperPotential_apply (q : EuclideanSpace ℝ (Fin 4)) :
    transcendentalPaperPotential q = Real.exp (q.ofLp 0) * Real.sin (q.ofLp 1) +
      Real.arctan (q.ofLp 2) + Real.log (1 + q.ofLp 3 ^ 2) +
      q.ofLp 0 * q.ofLp 2 + q.ofLp 1 * q.ofLp 3 := by rfl

/-- `transcendentalPaperPotential` is `C^2` on `ℝ^4`. -/
theorem contDiff_transcendentalPaperPotential : ContDiff ℝ 2 transcendentalPaperPotential := by
  rw [transcendentalPaperPotential_def]
  have hlog : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 4) ↦ Real.log (1 + q.ofLp 3 ^ 2)) :=
    (contDiff_const.add ((coord4 3).contDiff.pow 2)).log fun q ↦ one_add_sq_ne_zero (q.ofLp 3)
  exact (((((coord4 0).contDiff.exp.mul (coord4 1).contDiff.sin).add
    (coord4 2).contDiff.arctan).add hlog).add ((coord4 0).contDiff.mul (coord4 2).contDiff)).add
      ((coord4 1).contDiff.mul (coord4 3).contDiff)

private lemma partialDeriv_transcendentalPaperPotential (q : EuclideanSpace ℝ (Fin 4)) :
    partialDeriv transcendentalPaperPotential 0 q =
        Real.exp (q.ofLp 0) * Real.sin (q.ofLp 1) + q.ofLp 2 ∧
      partialDeriv transcendentalPaperPotential 1 q =
        Real.exp (q.ofLp 0) * Real.cos (q.ofLp 1) + q.ofLp 3 ∧
      partialDeriv transcendentalPaperPotential 2 q = (1 + q.ofLp 2 ^ 2)⁻¹ + q.ofLp 0 ∧
      partialDeriv transcendentalPaperPotential 3 q =
        2 * q.ofLp 3 * (1 + q.ofLp 3 ^ 2)⁻¹ + q.ofLp 1 := by
  have hd : HasFDerivAt transcendentalPaperPotential
      ((Real.exp (q.ofLp 0) * Real.sin (q.ofLp 1) + q.ofLp 2) • coord4 0 +
        (Real.exp (q.ofLp 0) * Real.cos (q.ofLp 1) + q.ofLp 3) • coord4 1 +
        ((1 + q.ofLp 2 ^ 2)⁻¹ + q.ofLp 0) • coord4 2 +
        (2 * q.ofLp 3 * (1 + q.ofLp 3 ^ 2)⁻¹ + q.ofLp 1) • coord4 3) q := by
    rw [transcendentalPaperPotential_def]
    refine ((((((hasFDerivAt_coord4 0 q).exp.mul (hasFDerivAt_coord4 1 q).sin).add
      (hasFDerivAt_coord4 2 q).arctan).add (hasFDerivAt_log_one_add_sq 3 q)).add
        ((hasFDerivAt_coord4 0 q).mul (hasFDerivAt_coord4 2 q))).add
          ((hasFDerivAt_coord4 1 q).mul (hasFDerivAt_coord4 3 q))).congr_fderiv
      (by ext w; simp only [add_apply, smul_apply, smul_eq_mul, coord4_apply]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [partialDeriv_eq_fderiv, hd.fderiv]; simp

/-- Explicit Hessian matrix of `transcendentalPaperPotential` on `ℝ^4`. -/
theorem hessianMatrix_transcendentalPaperPotential (q : EuclideanSpace ℝ (Fin 4)) :
    Optimization.hessianMatrix transcendentalPaperPotential q = Matrix.of ![
      ![Real.exp (q.ofLp 0) * Real.sin (q.ofLp 1),
        Real.exp (q.ofLp 0) * Real.cos (q.ofLp 1), 1, 0],
      ![Real.exp (q.ofLp 0) * Real.cos (q.ofLp 1),
        -(Real.exp (q.ofLp 0) * Real.sin (q.ofLp 1)), 0, 1],
      ![1, 0, -2 * q.ofLp 2 / (1 + q.ofLp 2 ^ 2) ^ 2, 0],
      ![0, 1, 0, 2 * (1 - q.ofLp 3 ^ 2) / (1 + q.ofLp 3 ^ 2) ^ 2]] := by
  have hpd := partialDeriv_transcendentalPaperPotential
  refine hessianMatrix_eq_of_cols contDiff_transcendentalPaperPotential (f := ![
      Real.exp (q.ofLp 0) • Real.cos (q.ofLp 1) • coord4 1 +
        Real.sin (q.ofLp 1) • Real.exp (q.ofLp 0) • coord4 0 + coord4 2,
      Real.exp (q.ofLp 0) • -Real.sin (q.ofLp 1) • coord4 1 +
        Real.cos (q.ofLp 1) • Real.exp (q.ofLp 0) • coord4 0 + coord4 3,
      (-2 * q.ofLp 2 / (1 + q.ofLp 2 ^ 2) ^ 2) • coord4 2 + coord4 0,
      (2 * (1 - q.ofLp 3 ^ 2) / (1 + q.ofLp 3 ^ 2) ^ 2) • coord4 3 + coord4 1]) ?_ ?_
  · intro c; fin_cases c <;> dsimp
    · exact (((hasFDerivAt_coord4 0 q).exp.mul (hasFDerivAt_coord4 1 q).sin).add
        (hasFDerivAt_coord4 2 q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hpd y).1)
    · exact (((hasFDerivAt_coord4 0 q).exp.mul (hasFDerivAt_coord4 1 q).cos).add
        (hasFDerivAt_coord4 3 q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hpd y).2.1)
    · exact ((hasFDerivAt_inv_one_add_sq 2 q).add (hasFDerivAt_coord4 0 q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hpd y).2.2.1)
    · exact ((hasFDerivAt_two_mul_div_one_add_sq 3 q).add
        (hasFDerivAt_coord4 1 q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hpd y).2.2.2)
  · intro r c; fin_cases c <;> fin_cases r <;> simp <;> ring

/-- `[D²U_paper(0), A_paper] ≠ 0`: `A_paper` fails to commute with `D²U_paper(0)`. -/
theorem transcendentalPaper_hessian_not_comm_paperA :
    Optimization.hessianMatrix transcendentalPaperPotential 0 * transcendentalPaperA ≠
      transcendentalPaperA * Optimization.hessianMatrix transcendentalPaperPotential 0 := by
  intro hcomm; have h03 := congrFun (congrFun hcomm 0) 3
  rw [hessianMatrix_transcendentalPaperPotential] at h03
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, transcendentalPaperA_apply,
    WithLp.ofLp_zero, Pi.zero_apply, Real.exp_zero, Real.sin_zero, Real.cos_zero,
    Fin.isValue] at h03
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at h03

/-- The multiplicative transcendental potential `transcendentalPaperPotential` fails to separate
additively into `(x₁, x₂)` and `(x₃, x₄)` blocks under `transcendentalQ`. -/
theorem transcendentalPaperPotential_not_block_additive :
    ¬ ∃ H₁ H₂ : ℝ → ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin 4),
      spectralPotential transcendentalQ transcendentalPaperPotential x =
        H₁ (x.ofLp 0) (x.ofLp 1) + H₂ (x.ofLp 2) (x.ofLp 3) := by
  rintro ⟨H₁, H₂, hsep⟩; have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  let s : ℝ := Real.sqrt 2 / 2; let t : ℝ := Real.sqrt 2 * Real.pi / 4
  let z : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun a b ↦ WithLp.toLp 2 ![a, a, b, b]
  have eval : ∀ a b, spectralPotential transcendentalQ transcendentalPaperPotential (z a b) =
      Real.exp ((a + a) / Real.sqrt 2) * Real.sin ((b + b) / Real.sqrt 2) := fun a b ↦ by
    rcases mulVecCLM_transcendentalQ (z a b) with ⟨h0, h1, h2, h3⟩
    change _ = (a + a) / Real.sqrt 2 at h0; change _ = (b + b) / Real.sqrt 2 at h1
    change _ = (a - a) / Real.sqrt 2 at h2; change _ = (b - b) / Real.sqrt 2 at h3
    rw [sub_self, zero_div] at h2 h3
    simp [spectralPotential_apply, transcendentalPaperPotential_apply, h0, h1, h2, h3]
  have e00 := eval 0 0; have e10 := eval s 0; have e01 := eval 0 t; have e11 := eval s t
  rw [show (t + t) / Real.sqrt 2 = Real.pi / 2 by dsimp [t]; field_simp [hsq2]; ring,
    Real.sin_pi_div_two] at e01 e11
  rw [show (s + s) / Real.sqrt 2 = 1 by dsimp [s]; field_simp [hsq2]; ring] at e11
  simp only [add_zero, zero_div, Real.exp_zero, Real.sin_zero] at e00 e10 e01
  have h00 := hsep (z 0 0); have h10 := hsep (z s 0); have h01 := hsep (z 0 t)
  have h11 := hsep (z s t)
  change _ = H₁ 0 0 + H₂ 0 0 at h00; change _ = H₁ s s + H₂ 0 0 at h10
  change _ = H₁ 0 0 + H₂ t t at h01; change _ = H₁ s s + H₂ t t at h11
  linarith [Real.add_one_lt_exp one_ne_zero]

end PaperPotential

/-! ### Repaired additive transcendental potential and block potentials -/

section AdditivePotential

/-- Repaired additive transcendental potential on `ℝ^4` replacing `e^{q₁} sin(q₂)` with
`e^{q₁} + sin(q₂)`. -/
noncomputable def transcendentalAdditivePotential (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.exp (q.ofLp 0) + Real.sin (q.ofLp 1) + Real.arctan (q.ofLp 2) +
    Real.log (1 + q.ofLp 3 ^ 2) + q.ofLp 0 * q.ofLp 2 + q.ofLp 1 * q.ofLp 3
theorem transcendentalAdditivePotential_def :
    transcendentalAdditivePotential = fun q : EuclideanSpace ℝ (Fin 4) ↦
      Real.exp (q.ofLp 0) + Real.sin (q.ofLp 1) + Real.arctan (q.ofLp 2) +
        Real.log (1 + q.ofLp 3 ^ 2) + q.ofLp 0 * q.ofLp 2 + q.ofLp 1 * q.ofLp 3 := by rfl
@[simp] theorem transcendentalAdditivePotential_apply (q : EuclideanSpace ℝ (Fin 4)) :
    transcendentalAdditivePotential q = Real.exp (q.ofLp 0) + Real.sin (q.ofLp 1) +
      Real.arctan (q.ofLp 2) + Real.log (1 + q.ofLp 3 ^ 2) +
      q.ofLp 0 * q.ofLp 2 + q.ofLp 1 * q.ofLp 3 := by rfl

/-- Repaired equivalent potential `Ũ(q)` satisfying `∇Ũ = diag(lam₁, lam₂, lam₁, lam₂) ∇U_add`. -/
noncomputable def transcendentalAdditiveTildePotential (lam₁ lam₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  lam₁ * (Real.exp (q.ofLp 0) + Real.arctan (q.ofLp 2) + q.ofLp 0 * q.ofLp 2) +
    lam₂ * (Real.sin (q.ofLp 1) + Real.log (1 + q.ofLp 3 ^ 2) + q.ofLp 1 * q.ofLp 3)
theorem transcendentalAdditiveTildePotential_def (lam₁ lam₂ : ℝ) :
    transcendentalAdditiveTildePotential lam₁ lam₂ = fun q : EuclideanSpace ℝ (Fin 4) ↦
      lam₁ * (Real.exp (q.ofLp 0) + Real.arctan (q.ofLp 2) + q.ofLp 0 * q.ofLp 2) +
        lam₂ * (Real.sin (q.ofLp 1) + Real.log (1 + q.ofLp 3 ^ 2) + q.ofLp 1 * q.ofLp 3) := by
  rfl
@[simp] theorem transcendentalAdditiveTildePotential_apply (lam₁ lam₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) : transcendentalAdditiveTildePotential lam₁ lam₂ q =
      lam₁ * (Real.exp (q.ofLp 0) + Real.arctan (q.ofLp 2) + q.ofLp 0 * q.ofLp 2) +
        lam₂ * (Real.sin (q.ofLp 1) + Real.log (1 + q.ofLp 3 ^ 2) + q.ofLp 1 * q.ofLp 3) := by
  rfl

private lemma additive_eq_tilde :
    transcendentalAdditivePotential = transcendentalAdditiveTildePotential 1 1 := by
  funext q; simp [transcendentalAdditiveTildePotential_apply]; ring

/-- `transcendentalAdditiveTildePotential lam₁ lam₂` is `C^2` on `ℝ^4`. -/
theorem contDiff_transcendentalAdditiveTildePotential (lam₁ lam₂ : ℝ) :
    ContDiff ℝ 2 (transcendentalAdditiveTildePotential lam₁ lam₂) := by
  rw [transcendentalAdditiveTildePotential_def]
  have hlog : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 4) ↦ Real.log (1 + q.ofLp 3 ^ 2)) :=
    (contDiff_const.add ((coord4 3).contDiff.pow 2)).log fun q ↦ one_add_sq_ne_zero (q.ofLp 3)
  exact (contDiff_const.mul (((coord4 0).contDiff.exp.add (coord4 2).contDiff.arctan).add
      ((coord4 0).contDiff.mul (coord4 2).contDiff))).add
    (contDiff_const.mul (((coord4 1).contDiff.sin.add hlog).add
      ((coord4 1).contDiff.mul (coord4 3).contDiff)))

/-- `transcendentalAdditivePotential` is `C^2` on `ℝ^4`. -/
theorem contDiff_transcendentalAdditivePotential :
    ContDiff ℝ 2 transcendentalAdditivePotential := by
  rw [additive_eq_tilde]; exact contDiff_transcendentalAdditiveTildePotential 1 1

private lemma partialDeriv_transcendentalAdditiveTilde (lam₁ lam₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) :
    partialDeriv (transcendentalAdditiveTildePotential lam₁ lam₂) 0 q =
        lam₁ * (Real.exp (q.ofLp 0) + q.ofLp 2) ∧
      partialDeriv (transcendentalAdditiveTildePotential lam₁ lam₂) 1 q =
        lam₂ * (Real.cos (q.ofLp 1) + q.ofLp 3) ∧
      partialDeriv (transcendentalAdditiveTildePotential lam₁ lam₂) 2 q =
        lam₁ * ((1 + q.ofLp 2 ^ 2)⁻¹ + q.ofLp 0) ∧
      partialDeriv (transcendentalAdditiveTildePotential lam₁ lam₂) 3 q =
        lam₂ * (2 * q.ofLp 3 * (1 + q.ofLp 3 ^ 2)⁻¹ + q.ofLp 1) := by
  have hd : HasFDerivAt (transcendentalAdditiveTildePotential lam₁ lam₂)
      ((lam₁ * (Real.exp (q.ofLp 0) + q.ofLp 2)) • coord4 0 +
        (lam₂ * (Real.cos (q.ofLp 1) + q.ofLp 3)) • coord4 1 +
        (lam₁ * ((1 + q.ofLp 2 ^ 2)⁻¹ + q.ofLp 0)) • coord4 2 +
        (lam₂ * (2 * q.ofLp 3 * (1 + q.ofLp 3 ^ 2)⁻¹ + q.ofLp 1)) • coord4 3) q := by
    rw [transcendentalAdditiveTildePotential_def]
    exact (((((hasFDerivAt_coord4 0 q).exp.add (hasFDerivAt_coord4 2 q).arctan).add
      ((hasFDerivAt_coord4 0 q).mul (hasFDerivAt_coord4 2 q))).const_mul lam₁).add
        ((((hasFDerivAt_coord4 1 q).sin.add (hasFDerivAt_log_one_add_sq 3 q)).add
          ((hasFDerivAt_coord4 1 q).mul (hasFDerivAt_coord4 3 q))).const_mul lam₂)).congr_fderiv
      (by ext w; simp only [add_apply, smul_apply, smul_eq_mul, coord4_apply]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [partialDeriv_eq_fderiv, hd.fderiv]; simp

/-- Coordinate partial derivatives of `transcendentalAdditivePotential`. -/
theorem partialDeriv_transcendentalAdditivePotential (q : EuclideanSpace ℝ (Fin 4)) :
    partialDeriv transcendentalAdditivePotential 0 q = Real.exp (q.ofLp 0) + q.ofLp 2 ∧
      partialDeriv transcendentalAdditivePotential 1 q = Real.cos (q.ofLp 1) + q.ofLp 3 ∧
      partialDeriv transcendentalAdditivePotential 2 q = (1 + q.ofLp 2 ^ 2)⁻¹ + q.ofLp 0 ∧
      partialDeriv transcendentalAdditivePotential 3 q =
        2 * q.ofLp 3 * (1 + q.ofLp 3 ^ 2)⁻¹ + q.ofLp 1 := by
  rw [additive_eq_tilde]; simpa only [one_mul] using partialDeriv_transcendentalAdditiveTilde 1 1 q

/-- Explicit Hessian matrix of `transcendentalAdditivePotential` on `ℝ^4`. -/
theorem hessianMatrix_transcendentalAdditivePotential (q : EuclideanSpace ℝ (Fin 4)) :
    Optimization.hessianMatrix transcendentalAdditivePotential q = Matrix.of
      ![![Real.exp (q.ofLp 0), 0, 1, 0], ![0, -Real.sin (q.ofLp 1), 0, 1],
        ![1, 0, -2 * q.ofLp 2 / (1 + q.ofLp 2 ^ 2) ^ 2, 0],
        ![0, 1, 0, 2 * (1 - q.ofLp 3 ^ 2) / (1 + q.ofLp 3 ^ 2) ^ 2]] := by
  have hpd := partialDeriv_transcendentalAdditivePotential
  refine hessianMatrix_eq_of_cols contDiff_transcendentalAdditivePotential
    (f := ![Real.exp (q.ofLp 0) • coord4 0 + coord4 2,
      (-Real.sin (q.ofLp 1)) • coord4 1 + coord4 3,
      (-2 * q.ofLp 2 / (1 + q.ofLp 2 ^ 2) ^ 2) • coord4 2 + coord4 0,
      (2 * (1 - q.ofLp 3 ^ 2) / (1 + q.ofLp 3 ^ 2) ^ 2) • coord4 3 + coord4 1]) ?_ ?_
  · intro c; fin_cases c <;> dsimp
    · exact ((hasFDerivAt_coord4 0 q).exp.add (hasFDerivAt_coord4 2 q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hpd y).1)
    · exact ((hasFDerivAt_coord4 1 q).cos.add (hasFDerivAt_coord4 3 q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hpd y).2.1)
    · exact ((hasFDerivAt_inv_one_add_sq 2 q).add (hasFDerivAt_coord4 0 q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hpd y).2.2.1)
    · exact ((hasFDerivAt_two_mul_div_one_add_sq 3 q).add
        (hasFDerivAt_coord4 1 q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (hpd y).2.2.2)
  · intro r c; fin_cases c <;> fin_cases r <;> simp

/-- `transcendentalPaperA` also fails to commute with the Hessian of `U_add`. -/
theorem transcendentalAdditive_hessian_not_comm_paperA :
    Optimization.hessianMatrix transcendentalAdditivePotential 0 * transcendentalPaperA ≠
      transcendentalPaperA * Optimization.hessianMatrix transcendentalAdditivePotential 0 := by
  intro hcomm; have h02 := congrFun (congrFun hcomm 0) 2
  rw [hessianMatrix_transcendentalAdditivePotential] at h02
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, transcendentalPaperA_apply,
    WithLp.ofLp_zero, Pi.zero_apply, Real.exp_zero, Real.sin_zero, Fin.isValue] at h02
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at h02

/-- First block potential
`H₁(x₁, x₂) = exp((x₁ + x₂)/√2) + arctan((x₁ - x₂)/√2) + (x₁² - x₂²)/2`. -/
noncomputable def transcendentalH1 (x₁ x₂ : ℝ) : ℝ :=
  Real.exp ((x₁ + x₂) / Real.sqrt 2) + Real.arctan ((x₁ - x₂) / Real.sqrt 2) +
    (x₁ ^ 2 - x₂ ^ 2) / 2
theorem transcendentalH1_def : transcendentalH1 = fun x₁ x₂ ↦ Real.exp ((x₁ + x₂) / Real.sqrt 2) +
    Real.arctan ((x₁ - x₂) / Real.sqrt 2) + (x₁ ^ 2 - x₂ ^ 2) / 2 := by rfl
@[simp] theorem transcendentalH1_apply (x₁ x₂ : ℝ) : transcendentalH1 x₁ x₂ =
    Real.exp ((x₁ + x₂) / Real.sqrt 2) + Real.arctan ((x₁ - x₂) / Real.sqrt 2) +
      (x₁ ^ 2 - x₂ ^ 2) / 2 := by rfl

/-- Second block potential
`H₂(x₃, x₄) = sin((x₃ + x₄)/√2) + log(1 + ((x₃ - x₄)/√2)²) + (x₃² - x₄²)/2`. -/
noncomputable def transcendentalH2 (x₃ x₄ : ℝ) : ℝ :=
  Real.sin ((x₃ + x₄) / Real.sqrt 2) + Real.log (1 + ((x₃ - x₄) / Real.sqrt 2) ^ 2) +
    (x₃ ^ 2 - x₄ ^ 2) / 2
theorem transcendentalH2_def : transcendentalH2 = fun x₃ x₄ ↦ Real.sin ((x₃ + x₄) / Real.sqrt 2) +
    Real.log (1 + ((x₃ - x₄) / Real.sqrt 2) ^ 2) + (x₃ ^ 2 - x₄ ^ 2) / 2 := by rfl
@[simp] theorem transcendentalH2_apply (x₃ x₄ : ℝ) : transcendentalH2 x₃ x₄ =
    Real.sin ((x₃ + x₄) / Real.sqrt 2) + Real.log (1 + ((x₃ - x₄) / Real.sqrt 2) ^ 2) +
      (x₃ ^ 2 - x₄ ^ 2) / 2 := by rfl

private lemma spectralPotential_tilde (lam₁ lam₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    spectralPotential transcendentalQ (transcendentalAdditiveTildePotential lam₁ lam₂) x =
      lam₁ * transcendentalH1 (x.ofLp 0) (x.ofLp 1) +
        lam₂ * transcendentalH2 (x.ofLp 2) (x.ofLp 3) := by
  rcases mulVecCLM_transcendentalQ x with ⟨hq0, hq1, hq2, hq3⟩
  rw [spectralPotential_apply, transcendentalAdditiveTildePotential_apply, hq0, hq1, hq2, hq3]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show ((x.ofLp 0 + x.ofLp 1) / Real.sqrt 2) * ((x.ofLp 0 - x.ofLp 1) / Real.sqrt 2) =
      (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) / 2 by field_simp; rw [hsq]; ring,
    show ((x.ofLp 2 + x.ofLp 3) / Real.sqrt 2) * ((x.ofLp 2 - x.ofLp 3) / Real.sqrt 2) =
      (x.ofLp 2 ^ 2 - x.ofLp 3 ^ 2) / 2 by field_simp; rw [hsq]; ring,
    transcendentalH1_apply, transcendentalH2_apply]

/-- Exact spectral-coordinate separation `U_add(Q x) = H₁(x₁, x₂) + H₂(x₃, x₄)`. -/
theorem transcendentalAdditivePotential_spectral_eq (x : EuclideanSpace ℝ (Fin 4)) :
    spectralPotential transcendentalQ transcendentalAdditivePotential x =
      transcendentalH1 (x.ofLp 0) (x.ofLp 1) + transcendentalH2 (x.ofLp 2) (x.ofLp 3) := by
  rw [additive_eq_tilde, spectralPotential_tilde]; ring

end AdditivePotential

/-! ### Repaired kinetic matrix, `SpectralFramework`, and `weak_spectral_separation` witness -/

section RepairedSeparation

/-- Invertible block matrix `diag(lam₁, lam₂, lam₁, lam₂)` respecting `(q₁, q₃)` and `(q₂, q₄)`. -/
def transcendentalBlockMatrix (lam₁ lam₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![lam₁, lam₂, lam₁, lam₂]
theorem transcendentalBlockMatrix_def (lam₁ lam₂ : ℝ) :
    transcendentalBlockMatrix lam₁ lam₂ = Matrix.diagonal ![lam₁, lam₂, lam₁, lam₂] := by rfl
@[simp] theorem transcendentalBlockMatrix_apply (lam₁ lam₂ : ℝ) (i j : Fin 4) :
    transcendentalBlockMatrix lam₁ lam₂ i j =
      Matrix.diagonal ![lam₁, lam₂, lam₁, lam₂] i j := by rfl

/-- `transcendentalBlockMatrix lam₁ lam₂` is symmetric. -/
theorem transcendentalBlockMatrix_isSymm (lam₁ lam₂ : ℝ) :
    (transcendentalBlockMatrix lam₁ lam₂).IsSymm := by
  rw [transcendentalBlockMatrix_def]; exact Matrix.isSymm_diagonal _

/-- Determinant formula `det(diag(lam₁, lam₂, lam₁, lam₂)) = lam₁² lam₂²`. -/
theorem transcendentalBlockMatrix_det (lam₁ lam₂ : ℝ) :
    (transcendentalBlockMatrix lam₁ lam₂).det = lam₁ ^ 2 * lam₂ ^ 2 := by
  rw [transcendentalBlockMatrix_def, Matrix.det_diagonal, Fin.prod_univ_four]; simp; ring

/-- `transcendentalBlockMatrix lam₁ lam₂` is invertible whenever `lam₁ ≠ 0` and `lam₂ ≠ 0`. -/
theorem isUnit_det_transcendentalBlockMatrix {lam₁ lam₂ : ℝ} (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) :
    IsUnit (transcendentalBlockMatrix lam₁ lam₂).det := by
  rw [transcendentalBlockMatrix_det]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h₁) (pow_ne_zero 2 h₂))

/-- `transcendentalBlockMatrix lam₁ lam₂` commutes with `D²U_add(q)` everywhere on `ℝ^4`. -/
theorem hessianMatrix_transcendentalAdditivePotential_comm_blockMatrix (lam₁ lam₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) :
    Optimization.hessianMatrix transcendentalAdditivePotential q *
        transcendentalBlockMatrix lam₁ lam₂ =
      transcendentalBlockMatrix lam₁ lam₂ *
        Optimization.hessianMatrix transcendentalAdditivePotential q := by
  ext i j; rw [hessianMatrix_transcendentalAdditivePotential, transcendentalBlockMatrix_def,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `Qᵀ diag(lam₁, lam₂, lam₁, lam₂) Q = diag(lam₁, lam₁, lam₂, lam₂)` under
`Q = transcendentalQ`. -/
theorem transcendentalQ_transpose_mul_blockMatrix_mul_Q (lam₁ lam₂ : ℝ) :
    transcendentalQᵀ * transcendentalBlockMatrix lam₁ lam₂ * transcendentalQ =
      Matrix.diagonal ![lam₁, lam₁, lam₂, lam₂] := by
  have h1 : ∀ c : ℝ, (Real.sqrt 2)⁻¹ * c * (Real.sqrt 2)⁻¹ = c / 2 := fun c ↦ by
    rw [mul_right_comm, inv_sqrt_two_mul_self]; ring
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, transcendentalQ_apply,
    transcendentalBlockMatrix_apply, Matrix.diagonal_apply, one_div, Fin.isValue]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, h1]

/-- Explicit `SpectralFramework` for `transcendentalBlockMatrix lam₁ lam₂` (`lam₁ ≠ lam₂`) with
orthogonal matrix `transcendentalQ` and two 2-dimensional eigenspace blocks `![0, 0, 1, 1]`. -/
noncomputable def transcendentalSpectralFramework {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≠ lam₂) :
    SpectralFramework (transcendentalBlockMatrix lam₁ lam₂) where
  Q := transcendentalQ
  Q_mem_orthogonal := transcendentalQ_mem_orthogonalGroup
  numBlocks := 2
  eigval := ![lam₁, lam₂]
  eigval_injective := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab h₁₂ | exact absurd hab.symm h₁₂
  block := ![0, 0, 1, 1]
  diag_eq := by
    rw [transcendentalQ_transpose_mul_blockMatrix_mul_Q]; congr 1; funext i; fin_cases i <;> rfl

@[simp] theorem transcendentalSpectralFramework_Q {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≠ lam₂) :
    (transcendentalSpectralFramework h₁₂).Q = transcendentalQ := by rfl

@[simp] theorem transcendentalSpectralFramework_numBlocks {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≠ lam₂) :
    (transcendentalSpectralFramework h₁₂).numBlocks = 2 := by rfl

@[simp] theorem transcendentalSpectralFramework_block {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≠ lam₂) :
    (transcendentalSpectralFramework h₁₂).block = fun i ↦
      Fin.cast (transcendentalSpectralFramework_numBlocks h₁₂).symm
        (![(0 : Fin 2), 0, 1, 1] i) := by
  ext i; simp [transcendentalSpectralFramework]

/-- Both eigenspaces of `transcendentalSpectralFramework h₁₂` have dimension `2`. -/
theorem finrank_transcendentalSpectralFramework_eigenspace {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≠ lam₂)
    (k : Fin (transcendentalSpectralFramework h₁₂).numBlocks) :
    Module.finrank ℝ ((transcendentalSpectralFramework h₁₂).eigenspace k) = 2 := by
  rw [SpectralFramework.finrank_eigenspace]
  have heqv : ((transcendentalSpectralFramework h₁₂).BlockIdx k) ≃
      {i : Fin 4 // (![(0 : Fin 2), 0, 1, 1] i).val = k.val} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, by
        have h := congrArg Fin.val hi
        simpa [transcendentalSpectralFramework_block] using h⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, Fin.ext (by
        simpa [transcendentalSpectralFramework_block] using hi)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv]
  have hlt : k.val < 2 := by simpa [transcendentalSpectralFramework_numBlocks] using k.isLt
  have hk : k.val = 0 ∨ k.val = 1 := by omega
  rcases hk with hk0 | hk1
  · rw [hk0]; decide
  · rw [hk1]; decide

/-- Gradient compatibility `∇Ũ(q) = diag(lam₁, lam₂, lam₁, lam₂) ∇U_add(q)` on `ℝ^4`. -/
theorem grad_transcendentalAdditiveTildePotential (lam₁ lam₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) :
    (gradient (transcendentalAdditiveTildePotential lam₁ lam₂) q).ofLp =
      transcendentalBlockMatrix lam₁ lam₂ *ᵥ
        (gradient transcendentalAdditivePotential q).ofLp := by
  rcases partialDeriv_transcendentalAdditivePotential q with ⟨hp0, hp1, hp2, hp3⟩
  rcases partialDeriv_transcendentalAdditiveTilde lam₁ lam₂ q with ⟨hw0, hw1, hw2, hw3⟩
  ext i; rw [transcendentalBlockMatrix_def, Matrix.mulVec_diagonal, ← partialDeriv_apply,
    ← partialDeriv_apply]
  fin_cases i <;> dsimp
  · exact hw0.trans (congrArg (lam₁ * ·) hp0.symm)
  · exact hw1.trans (congrArg (lam₂ * ·) hp1.symm)
  · exact hw2.trans (congrArg (lam₁ * ·) hp2.symm)
  · exact hw3.trans (congrArg (lam₂ * ·) hp3.symm)

/-- Dynamical equivalence `SameEulerLagrangeEqs` for `lam₁ ≠ 0` and `lam₂ ≠ 0`. -/
theorem sameEulerLagrangeEqs_transcendentalAdditive {lam₁ lam₂ : ℝ} (h₁ : lam₁ ≠ 0)
    (h₂ : lam₂ ≠ 0) :
    SameEulerLagrangeEqs (transcendentalBlockMatrix lam₁ lam₂) transcendentalAdditivePotential
      (transcendentalAdditiveTildePotential lam₁ lam₂) :=
  (sameEulerLagrangeEqs_iff_grad_eq (isUnit_det_transcendentalBlockMatrix h₁ h₂) _ _).mpr
    (grad_transcendentalAdditiveTildePotential lam₁ lam₂)

/-- First conserved block energy `E₁(q, v) = (1/2)(ẋ₁² + ẋ₂²) + H₁(x₁, x₂)`. -/
noncomputable def transcendentalBlockEnergy1 (q v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let x := spectralCoord transcendentalQ q; let x' := spectralCoord transcendentalQ v
  (1 / 2 : ℝ) * (x'.ofLp 0 ^ 2 + x'.ofLp 1 ^ 2) + transcendentalH1 (x.ofLp 0) (x.ofLp 1)
theorem transcendentalBlockEnergy1_def : transcendentalBlockEnergy1 = fun q v ↦
    (1 / 2 : ℝ) * ((spectralCoord transcendentalQ v).ofLp 0 ^ 2 +
      (spectralCoord transcendentalQ v).ofLp 1 ^ 2) + transcendentalH1
        ((spectralCoord transcendentalQ q).ofLp 0)
        ((spectralCoord transcendentalQ q).ofLp 1) := by rfl
@[simp] theorem transcendentalBlockEnergy1_apply (q v : EuclideanSpace ℝ (Fin 4)) :
    transcendentalBlockEnergy1 q v = (1 / 2 : ℝ) * ((spectralCoord transcendentalQ v).ofLp 0 ^ 2 +
      (spectralCoord transcendentalQ v).ofLp 1 ^ 2) + transcendentalH1
        ((spectralCoord transcendentalQ q).ofLp 0)
        ((spectralCoord transcendentalQ q).ofLp 1) := by rfl

/-- Second conserved block energy `E₂(q, v) = (1/2)(ẋ₃² + ẋ₄²) + H₂(x₃, x₄)`. -/
noncomputable def transcendentalBlockEnergy2 (q v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let x := spectralCoord transcendentalQ q; let x' := spectralCoord transcendentalQ v
  (1 / 2 : ℝ) * (x'.ofLp 2 ^ 2 + x'.ofLp 3 ^ 2) + transcendentalH2 (x.ofLp 2) (x.ofLp 3)
theorem transcendentalBlockEnergy2_def : transcendentalBlockEnergy2 = fun q v ↦
    (1 / 2 : ℝ) * ((spectralCoord transcendentalQ v).ofLp 2 ^ 2 +
      (spectralCoord transcendentalQ v).ofLp 3 ^ 2) + transcendentalH2
        ((spectralCoord transcendentalQ q).ofLp 2)
        ((spectralCoord transcendentalQ q).ofLp 3) := by rfl
@[simp] theorem transcendentalBlockEnergy2_apply (q v : EuclideanSpace ℝ (Fin 4)) :
    transcendentalBlockEnergy2 q v = (1 / 2 : ℝ) * ((spectralCoord transcendentalQ v).ofLp 2 ^ 2 +
      (spectralCoord transcendentalQ v).ofLp 3 ^ 2) + transcendentalH2
        ((spectralCoord transcendentalQ q).ofLp 2)
        ((spectralCoord transcendentalQ q).ofLp 3) := by rfl

/-- The canonical energy splits additively as `E(q, v) = E₁(q, v) + E₂(q, v)`. -/
theorem canonicalEnergy_transcendentalAdditive_eq_sum (q v : EuclideanSpace ℝ (Fin 4)) :
    canonicalEnergy transcendentalAdditivePotential (q, v) =
      transcendentalBlockEnergy1 q v + transcendentalBlockEnergy2 q v := by
  rw [canonicalEnergy_spectral transcendentalQ_mem_orthogonalGroup,
    transcendentalAdditivePotential_spectral_eq, Fin.sum_univ_four,
    transcendentalBlockEnergy1_apply, transcendentalBlockEnergy2_apply]; ring

/-- The quadratic energy splits as `Ẽ(q, v) = lam₁ E₁(q, v) + lam₂ E₂(q, v)`. -/
theorem quadraticEnergy_transcendentalAdditive_eq_sum (lam₁ lam₂ : ℝ)
    (q v : EuclideanSpace ℝ (Fin 4)) :
    quadraticEnergy (transcendentalBlockMatrix lam₁ lam₂)
        (transcendentalAdditiveTildePotential lam₁ lam₂) (q, v) =
      lam₁ * transcendentalBlockEnergy1 q v + lam₂ * transcendentalBlockEnergy2 q v := by
  have hdiag := transcendentalQ_transpose_mul_blockMatrix_mul_Q lam₁ lam₂
  have hsp := spectralPotential_tilde lam₁ lam₂ (spectralCoord transcendentalQ q)
  rw [spectralPotential_apply,
    mulVecCLM_spectralCoord transcendentalQ_mem_orthogonalGroup] at hsp
  rw [quadraticEnergy_spectral transcendentalQ_mem_orthogonalGroup hdiag, Fin.sum_univ_four,
    spectralPotential_apply, mulVecCLM_spectralCoord transcendentalQ_mem_orthogonalGroup, hsp,
    transcendentalBlockEnergy1_apply, transcendentalBlockEnergy2_apply]
  simp [Fin.isValue]; ring

private def blk0 {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≠ lam₂) :
    Fin (transcendentalSpectralFramework h₁₂).numBlocks :=
  ⟨0, by rw [transcendentalSpectralFramework_numBlocks]; norm_num⟩
private def blk1 {lam₁ lam₂ : ℝ} (h₁₂ : lam₁ ≠ lam₂) :
    Fin (transcendentalSpectralFramework h₁₂).numBlocks :=
  ⟨1, by rw [transcendentalSpectralFramework_numBlocks]; norm_num⟩

private lemma norm_sq_block (h₁₂ : (1 : ℝ) ≠ 2)
    {k : Fin (transcendentalSpectralFramework h₁₂).numBlocks} {a b : Fin 4} (hab : a ≠ b)
    (hs : ∀ i : Fin 4, i ∈ ({a, b} : Finset (Fin 4)) ↔
      (transcendentalSpectralFramework h₁₂).block i = k)
    (v : EuclideanSpace ℝ (Fin 4)) :
    ‖(transcendentalSpectralFramework h₁₂).blockCoord k v‖ ^ 2 = v.ofLp a ^ 2 + v.ofLp b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, SpectralFramework.blockCoord_apply_coord]
  rw [← Finset.sum_subtype ({a, b} : Finset (Fin 4)) hs (fun i ↦ v.ofLp i ^ 2),
    Finset.sum_pair hab]

private lemma blockCoord_congr (h₁₂ : (1 : ℝ) ≠ 2)
    {k : Fin (transcendentalSpectralFramework h₁₂).numBlocks} {x y : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ i : Fin 4, (transcendentalSpectralFramework h₁₂).block i = k → x.ofLp i = y.ofLp i) :
    (transcendentalSpectralFramework h₁₂).blockCoord k x =
      (transcendentalSpectralFramework h₁₂).blockCoord k y := by
  ext ⟨i, hi⟩
  rw [SpectralFramework.blockCoord_apply_coord, SpectralFramework.blockCoord_apply_coord]
  exact h i hi

private lemma exists_eq_pt_additive :
    ∃ q₀ : EuclideanSpace ℝ (Fin 4),
      IsCanonicalEL transcendentalAdditivePotential (fun _ ↦ q₀) (fun _ ↦ 0) (fun _ ↦ 0) := by
  let f0 : ℝ → ℝ := fun r ↦ r + (1 + Real.exp r ^ 2)⁻¹
  have hc0 : ContinuousOn f0 (Set.Icc (-2) 0) := (continuous_id.add ((continuous_const.add
    (Real.continuous_exp.fun_pow 2)).inv₀ fun x ↦ one_add_sq_ne_zero _)).continuousOn
  have hlo0 : f0 (-2) ≤ 0 := by
    have : (1 + Real.exp (-2) ^ 2)⁻¹ ≤ (1 : ℝ) :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg (Real.exp (-2))])
    dsimp [f0]; linarith
  obtain ⟨r0, _, hr0⟩ := intermediate_value_Icc (by norm_num) hc0 ⟨hlo0, by dsimp [f0]; positivity⟩
  let f1 : ℝ → ℝ := fun r ↦ r - 2 * Real.cos r * (1 + Real.cos r ^ 2)⁻¹
  have hc1 : ContinuousOn f1 (Set.Icc (-1) 1) := (continuous_id.sub ((continuous_const.mul
    Real.continuous_cos).mul ((continuous_const.add (Real.continuous_cos.fun_pow 2)).inv₀
      fun x ↦ one_add_sq_ne_zero _))).continuousOn
  have hbd : ∀ c : ℝ, -1 ≤ 2 * c * (1 + c ^ 2)⁻¹ ∧ 2 * c * (1 + c ^ 2)⁻¹ ≤ 1 := fun c ↦ by
    have hp : 0 < (1 + c ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    have hi : (1 + c ^ 2) * (1 + c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (one_add_sq_ne_zero c)
    exact ⟨by nlinarith [sq_nonneg (c + 1)], by nlinarith [sq_nonneg (c - 1)]⟩
  obtain ⟨r1, _, hr1⟩ := intermediate_value_Icc (by norm_num) hc1
    (show (0 : ℝ) ∈ Set.Icc (f1 (-1)) (f1 1) from
      ⟨by have := (hbd (Real.cos (-1))).1; dsimp [f1]; linarith,
       by have := (hbd (Real.cos 1)).2; dsimp [f1]; linarith⟩)
  let q₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![r0, r1, -Real.exp r0, -Real.cos r1]
  refine ⟨q₀, (isCanonicalEL_iff _ _ _ _).mpr ⟨fun _ ↦ hasDerivAt_const _ _,
    fun _ ↦ hasDerivAt_const _ _, fun _ ↦ ?_⟩⟩
  have hg : gradient transcendentalAdditivePotential q₀ = 0 := by
    ext i; rw [← partialDeriv_apply]
    rcases partialDeriv_transcendentalAdditivePotential q₀ with ⟨hp0, hp1, hp2, hp3⟩
    dsimp [f0] at hr0; dsimp [f1] at hr1; fin_cases i <;> dsimp
    · rw [hp0]; simp [q₀]
    · rw [hp1]; simp [q₀]
    · rw [hp2]; simp [q₀]; linarith [hr0]
    · rw [hp3]; simp [q₀]; linarith [hr1]
  rw [hg, add_zero]

/-- Joint non-vacuity witness for `weak_spectral_separation` on the repaired 4-dimensional
transcendental system with `A = diag(1, 2, 1, 2)` and two 2-dimensional eigenspace blocks,
deriving the decoupled block Euler--Lagrange equations, conserved block energies `E₁, E₂` summing
to `E`, and an explicit equilibrium trajectory satisfying `IsCanonicalEL`. -/
theorem transcendentalAdditive_weak_separation_witness :
    let A := transcendentalBlockMatrix 1 2
    let F := transcendentalSpectralFramework (by norm_num : (1 : ℝ) ≠ 2)
    let U := transcendentalAdditivePotential
    let Utilde := transcendentalAdditiveTildePotential 1 2
    A.IsSymm ∧ IsUnit A.det ∧ A 0 0 ≠ A 1 1 ∧ F.numBlocks = 2 ∧
      (∀ k, Module.finrank ℝ (F.eigenspace k) = 2) ∧
      ContDiff ℝ 2 U ∧ ContDiff ℝ 2 Utilde ∧
      (∀ q, Optimization.hessianMatrix U q * A = A * Optimization.hessianMatrix U q) ∧
      SameEulerLagrangeEqs A U Utilde ∧
      (∃ H : (k : Fin F.numBlocks) → EuclideanSpace ℝ (F.BlockIdx k) → ℝ, ∃ C : ℝ,
        (∀ k, ContDiff ℝ 2 (H k)) ∧
        (∀ x, spectralPotential F.Q U x = ∑ k, H k (F.blockCoord k x)) ∧
        (∀ x, spectralPotential F.Q Utilde x = (∑ k, F.eigval k * H k (F.blockCoord k x)) + C) ∧
        (∀ q v a, IsCanonicalEL U q v a ↔ ∀ k,
          (∀ t, HasDerivAt (F.blockCoord k ∘ spectralCoord F.Q ∘ q)
            (F.blockCoord k (spectralCoord F.Q (v t))) t) ∧
          (∀ t, HasDerivAt (F.blockCoord k ∘ spectralCoord F.Q ∘ v)
            (F.blockCoord k (spectralCoord F.Q (a t))) t) ∧
          (∀ t, F.blockCoord k (spectralCoord F.Q (a t)) +
            gradient (H k) (F.blockCoord k (spectralCoord F.Q (q t))) = 0)) ∧
        (∀ q v a, IsCanonicalEL U q v a →
          (∀ s t, transcendentalBlockEnergy1 (q s) (v s) = transcendentalBlockEnergy1 (q t) (v t) ∧
            transcendentalBlockEnergy2 (q s) (v s) = transcendentalBlockEnergy2 (q t) (v t)) ∧
          (∀ q' v', canonicalEnergy U (q', v') =
            transcendentalBlockEnergy1 q' v' + transcendentalBlockEnergy2 q' v'))) ∧
      (∃ q₀ : EuclideanSpace ℝ (Fin 4),
        IsCanonicalEL U (fun _ ↦ q₀) (fun _ ↦ 0) (fun _ ↦ 0)) := by
  dsimp only; have h12 : (1 : ℝ) ≠ 2 := by norm_num
  rcases weak_spectral_separation_of_sameEulerLagrangeEqs (by omega : 1 ≤ 4)
      (transcendentalSpectralFramework h12) contDiff_transcendentalAdditivePotential
      (contDiff_transcendentalAdditiveTildePotential 1 2)
      (sameEulerLagrangeEqs_transcendentalAdditive one_ne_zero two_ne_zero) with
    ⟨H, C, hHC2, hVU, _, hVUt, _, hEL, _, _, _, hcons⟩
  have hQ : (transcendentalSpectralFramework h12).Q = transcendentalQ :=
    transcendentalSpectralFramework_Q h12
  have hs0 : ∀ i : Fin 4, i ∈ ({0, 1} : Finset (Fin 4)) ↔
      (transcendentalSpectralFramework h12).block i = blk0 h12 := fun i ↦ by
    rw [transcendentalSpectralFramework_block]
    simp only [Fin.ext_iff, Fin.val_cast, blk0]
    fin_cases i <;> decide
  have hs1 : ∀ i : Fin 4, i ∈ ({2, 3} : Finset (Fin 4)) ↔
      (transcendentalSpectralFramework h12).block i = blk1 h12 := fun i ↦ by
    rw [transcendentalSpectralFramework_block]
    simp only [Fin.ext_iff, Fin.val_cast, blk1]
    fin_cases i <;> decide
  have hsum : ∀ g : Fin (transcendentalSpectralFramework h12).numBlocks → ℝ,
      ∑ k, g k = g (blk0 h12) + g (blk1 h12) := fun g ↦ by
    refine Fintype.sum_eq_add (blk0 h12) (blk1 h12) (by simp [Fin.ext_iff, blk0, blk1]) ?_
    rintro c ⟨hc0, hc1⟩
    have hlt : c.val < 2 := by simpa [transcendentalSpectralFramework_numBlocks] using c.isLt
    have h0 : c.val ≠ 0 := fun h ↦ hc0 (Fin.ext h)
    have h1 : c.val ≠ 1 := fun h ↦ hc1 (Fin.ext h)
    exact absurd (by omega : False) False.elim
  have hH1 : ∀ x : EuclideanSpace ℝ (Fin 4),
      H (blk0 h12) ((transcendentalSpectralFramework h12).blockCoord (blk0 h12) x) =
        transcendentalH1 (x.ofLp 0) (x.ofLp 1) - H (blk1 h12) 0 := fun x ↦ by
    let z : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, 0, 0]
    have hV := hVU z
    rw [hQ, transcendentalAdditivePotential_spectral_eq, hsum,
      blockCoord_congr h12 (x := z) (y := x) fun i hi ↦ by
        have hv : (![(0 : Fin 2), 0, 1, 1] i).val = 0 := by
          simpa [transcendentalSpectralFramework_block, blk0] using congrArg Fin.val hi
        fin_cases i <;> first | rfl | exact absurd hv (by decide),
      blockCoord_congr h12 (x := z) (y := 0) fun i hi ↦ by
        have hv : (![(0 : Fin 2), 0, 1, 1] i).val = 1 := by
          simpa [transcendentalSpectralFramework_block, blk1] using congrArg Fin.val hi
        fin_cases i <;> first | rfl | exact absurd hv (by decide),
      map_zero] at hV
    have hz2 : transcendentalH2 (z.ofLp 2) (z.ofLp 3) = 0 := by simp [z, transcendentalH2_apply]
    change transcendentalH1 (x.ofLp 0) (x.ofLp 1) +
      transcendentalH2 (z.ofLp 2) (z.ofLp 3) = _ at hV
    linarith
  have hH2 : ∀ x : EuclideanSpace ℝ (Fin 4),
      H (blk1 h12) ((transcendentalSpectralFramework h12).blockCoord (blk1 h12) x) =
        transcendentalH2 (x.ofLp 2) (x.ofLp 3) + (1 - H (blk0 h12) 0) := fun x ↦ by
    let z : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, x.ofLp 2, x.ofLp 3]
    have hV := hVU z
    rw [hQ, transcendentalAdditivePotential_spectral_eq, hsum,
      blockCoord_congr h12 (x := z) (y := 0) fun i hi ↦ by
        have hv : (![(0 : Fin 2), 0, 1, 1] i).val = 0 := by
          simpa [transcendentalSpectralFramework_block, blk0] using congrArg Fin.val hi
        fin_cases i <;> first | rfl | exact absurd hv (by decide),
      map_zero,
      blockCoord_congr h12 (x := z) (y := x) fun i hi ↦ by
        have hv : (![(0 : Fin 2), 0, 1, 1] i).val = 1 := by
          simpa [transcendentalSpectralFramework_block, blk1] using congrArg Fin.val hi
        fin_cases i <;> first | rfl | exact absurd hv (by decide)] at hV
    have hz1 : transcendentalH1 (z.ofLp 0) (z.ofLp 1) = 1 := by simp [z, transcendentalH1_apply]
    change transcendentalH1 (z.ofLp 0) (z.ofLp 1) +
      transcendentalH2 (x.ofLp 2) (x.ofLp 3) = _ at hV
    linarith
  refine ⟨transcendentalBlockMatrix_isSymm 1 2,
    isUnit_det_transcendentalBlockMatrix one_ne_zero two_ne_zero,
    by simp [transcendentalBlockMatrix_apply],
    transcendentalSpectralFramework_numBlocks h12,
    finrank_transcendentalSpectralFramework_eigenspace h12,
    contDiff_transcendentalAdditivePotential, contDiff_transcendentalAdditiveTildePotential 1 2,
    hessianMatrix_transcendentalAdditivePotential_comm_blockMatrix 1 2,
    sameEulerLagrangeEqs_transcendentalAdditive one_ne_zero two_ne_zero,
    ⟨H, C, hHC2, hVU, hVUt, hEL, fun q v a hel ↦ ⟨fun s t ↦ ⟨?_, ?_⟩,
      canonicalEnergy_transcendentalAdditive_eq_sum⟩⟩,
    exists_eq_pt_additive⟩
  · have hc0 := (hcons q v a hel).1 (blk0 h12) s t
    rw [hQ, norm_sq_block h12 (by decide) hs0, norm_sq_block h12 (by decide) hs0, hH1, hH1] at hc0
    rw [transcendentalBlockEnergy1_apply, transcendentalBlockEnergy1_apply]; linarith
  · have hc1 := (hcons q v a hel).1 (blk1 h12) s t
    rw [hQ, norm_sq_block h12 (by decide) hs1, norm_sq_block h12 (by decide) hs1, hH2, hH2] at hc1
    rw [transcendentalBlockEnergy2_apply, transcendentalBlockEnergy2_apply]; linarith

end RepairedSeparation

end Papers.arxiv_2605_15679
