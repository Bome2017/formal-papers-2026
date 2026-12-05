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

public import Papers.arxiv_2607_06723.CanonicalController
public import Papers.arxiv_2607_06723.CanonicalFiberEngine

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Globally Certified Action Solver, Gradient Identity, and Radius-Majorant Attainment

This module formalizes Section 6.1 and Appendix F.1–F.2 of *Optimization Geometrodynamics:
Variational Reduction and Interaction Curvature* (`arXiv:2607.06723`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), establishing:

* sharpness of the dimension-uniform curvature-comparison majorant $\psi(D/\sqrt{2})$ and radial
  posterior sharpness on a $3 \times 1$ action fiber;
* the exact trace-metric negative gradient identity
  $-\mathrm{grad} f_B(\Sigma) = \Sigma^{1/2} W_B(\Sigma) \Sigma^{1/2}$;
* the certified geodesic update with sublevel invariance,
  exact linear value/distance/residual contraction rates, sharp posterior certificates, and
  explicit nonasymptotic complexity bounds.

## Main declarations

* `Papers.arxiv_2607_06723.sharpMajorantA`,
  `Papers.arxiv_2607_06723.sharpMajorantB`,
  `Papers.arxiv_2607_06723.sharpMajorantFrame`,
  `Papers.arxiv_2607_06723.sharp_action_majorant_witness`: concrete $d = 3, m = 1$ action-family
  attainment of $\psi(D/\sqrt{2})$ and radial posterior sharpness.
* `Papers.arxiv_2607_06723.actionNegGrad`,
  `Papers.arxiv_2607_06723.actionFiberObj_traceMetric_gradient`: exact trace-metric negative
  gradient identity for $f_B$.
* `Papers.arxiv_2607_06723.actionSolverD₀`, `Papers.arxiv_2607_06723.actionSolverL₀`,
  `Papers.arxiv_2607_06723.actionSolverQ₀`, `Papers.arxiv_2607_06723.actionSolverChi₀`,
  `Papers.arxiv_2607_06723.actionSolverSeq`, `Papers.arxiv_2607_06723.actionSolverPSeq`,
  `Papers.arxiv_2607_06723.certified_action_solver`: global certified action solver constants,
  update sequence, sublevel invariance, linear rates, posterior certificates, and complexity.

## Source correspondence

* `sections/05_certified_solver.tex` &
  `appendix/f_solver_recovery_proofs.tex`:
  , ,
  , ,
  , ,
  .

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open Matrix (PosDefMatrix)
open NormedSpace (exp)
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2607_06723

open Matrix.PosDefMatrix (frobNorm frobNormSq)

/-! ### Private spectral, block-diagonal, and 2×2 eigenbasis helpers -/

section Helpers

private lemma isHermitian_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

private lemma isHermitian_of_transpose_eq {ι : Type*} {M : Matrix ι ι ℝ} (hM : Mᵀ = M) :
    M.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hM

private lemma isHermitian_smul_real {ι : Type*} {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ℝ) : (c • H).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hH.eq]

private lemma isHermitian_cfc_log {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (cfc Real.log M).IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log M)

private lemma exp_real_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    exp (diagonal d) = diagonal (fun i ↦ Real.exp (d i)) := by
  rw [Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij, Real.exp_eq_exp_ℝ]

open scoped Matrix.Norms.L2Operator in
private lemma posDef_fromBlocks_diag {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  let : NormedAlgebra ℚ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  rw [← hA.exp_cfc_log, ← hD.exp_cfc_log, ← Matrix.exp_fromBlocks_diagonal]
  exact (Matrix.IsHermitian.fromBlocks (isHermitian_cfc_log A) (by simp)
    (isHermitian_cfc_log D)).posDef_exp

open scoped Matrix.Norms.L2Operator in
private lemma cfc_log_fromBlocks_diag {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    cfc Real.log (fromBlocks A 0 0 D) = fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D) := by
  let : NormedAlgebra ℚ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  have hh : (fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D)).IsHermitian :=
    Matrix.IsHermitian.fromBlocks (isHermitian_cfc_log A) (by simp) (isHermitian_cfc_log D)
  rw [← show exp (fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D)) = fromBlocks A 0 0 D by
    rw [Matrix.exp_fromBlocks_diagonal, hA.exp_cfc_log, hD.exp_cfc_log], hh.cfc_log_exp]

open scoped Matrix.Norms.L2Operator in
private lemma rpow_fromBlocks_diag {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hD : D.PosDef) (s : ℝ) :
    (fromBlocks A 0 0 D) ^ s = fromBlocks (A ^ s) 0 0 (D ^ s) := by
  let : NormedAlgebra ℚ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
    TauCeti.normedAlgebraRatOfReal
  rw [(posDef_fromBlocks_diag hA hD).rpow_eq_exp_smul_cfc_log, cfc_log_fromBlocks_diag hA hD,
    show s • fromBlocks (cfc Real.log A) 0 0 (cfc Real.log D) =
      fromBlocks (s • cfc Real.log A) 0 0 (s • cfc Real.log D) by ext (i | i) (j | j) <;> simp,
    Matrix.exp_fromBlocks_diagonal, ← hA.rpow_eq_exp_smul_cfc_log, ← hD.rpow_eq_exp_smul_cfc_log]

private lemma fin2_diagonal_eigenvectorUnitary_sum (P : PosDefMatrix (Fin 2))
    {d : Fin 2 → ℝ} (hP_val : (P : Matrix (Fin 2) (Fin 2) ℝ) = diagonal d)
    (hd_ne : d 0 ≠ d 1) {Z : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ00 : Z 0 0 = 0) (hZ11 : Z 1 1 = 0) (hZ_symm : Z 1 0 = Z 0 1) :
    let U : Matrix (Fin 2) (Fin 2) ℝ := P.prop.1.eigenvectorUnitary
    let μ : Fin 2 → ℝ := fun i ↦ Real.log (P.prop.1.eigenvalues i)
    let Zeig : Matrix (Fin 2) (Fin 2) ℝ := Uᵀ * Z * U
    ∑ i : Fin 2, ∑ j : Fin 2, psiMajorant ((μ i - μ j) / 2) * (Zeig i j) ^ 2 =
      2 * (Z 0 1) ^ 2 * psiMajorant ((Real.log (d 0) - Real.log (d 1)) / 2) := by
  intro U μ Zeig
  have hP_herm := P.prop.1
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hP_herm.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hdiag : Uᵀ * diagonal d * U = diagonal hP_herm.eigenvalues := by
    simpa [U, hP_val, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hP_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hcomm : diagonal d * U = U * diagonal hP_herm.eigenvalues := by
    calc diagonal d * U
        = (U * Uᵀ) * diagonal d * U := by rw [hUUt, Matrix.one_mul]
      _ = U * (Uᵀ * diagonal d * U) := by simp only [Matrix.mul_assoc]
      _ = U * diagonal hP_herm.eigenvalues := by rw [hdiag]
  have hcomm_entry (i j : Fin 2) : d i * U i j = U i j * hP_herm.eigenvalues j := by
    simpa [Matrix.mul_apply, diagonal_apply] using congrFun (congrFun hcomm i) j
  have h00 : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hUtU 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  have h11 : U 0 1 ^ 2 + U 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hUtU 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h
  have h01 : U 0 0 * U 0 1 + U 1 0 * U 1 1 = 0 := by
    have h := congrFun (congrFun hUtU 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hZeig_entry (i j : Fin 2) : Zeig i j = Z 0 1 * (U 0 i * U 1 j + U 1 i * U 0 j) := by
    dsimp only [Zeig]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hZ00, hZ11, hZ_symm]
    ring
  have heig_eq {i j : Fin 2} (hUij : U i j ≠ 0) : hP_herm.eigenvalues j = d i := by
    exact mul_left_cancel₀ hUij (by linear_combination -hcomm_entry i j)
  by_cases hU00 : U 0 0 = 0
  · have hU10_sq : U 1 0 ^ 2 = 1 := by rw [hU00] at h00; linarith
    have hU10 : U 1 0 ≠ 0 := fun h ↦ by simp [h] at hU10_sq
    have hlam0 : hP_herm.eigenvalues 0 = d 1 := heig_eq hU10
    have hU11 : U 1 1 = 0 := by
      rw [hU00, zero_mul, zero_add] at h01
      exact (mul_eq_zero.mp h01).resolve_left hU10
    have hU01_sq : U 0 1 ^ 2 = 1 := by rw [hU11] at h11; linarith
    have hU01 : U 0 1 ≠ 0 := fun h ↦ by simp [h] at hU01_sq
    have hlam1 : hP_herm.eigenvalues 1 = d 0 := heig_eq hU01
    have hZ00' : Zeig 0 0 = 0 := by rw [hZeig_entry, hU00]; ring
    have hZ11' : Zeig 1 1 = 0 := by rw [hZeig_entry, hU11]; ring
    have hZ01_sq : (Zeig 0 1) ^ 2 = (Z 0 1) ^ 2 := by
      rw [hZeig_entry, hU00, hU11]
      calc (Z 0 1 * (0 * 0 + U 1 0 * U 0 1)) ^ 2
          = Z 0 1 ^ 2 * (U 1 0 ^ 2 * U 0 1 ^ 2) := by ring
        _ = Z 0 1 ^ 2 := by rw [hU10_sq, hU01_sq]; ring
    have hZ10_sq : (Zeig 1 0) ^ 2 = (Z 0 1) ^ 2 := by
      rw [hZeig_entry, hU00, hU11]
      calc (Z 0 1 * (U 0 1 * U 1 0 + 0 * 0)) ^ 2
          = Z 0 1 ^ 2 * (U 1 0 ^ 2 * U 0 1 ^ 2) := by ring
        _ = Z 0 1 ^ 2 := by rw [hU10_sq, hU01_sq]; ring
    have hμ0 : μ 0 = Real.log (d 1) := by dsimp [μ]; rw [hlam0]
    have hμ1 : μ 1 = Real.log (d 0) := by dsimp [μ]; rw [hlam1]
    simp only [Fin.sum_univ_two, hZ00', hZ11', hZ01_sq, hZ10_sq, zero_pow two_ne_zero, mul_zero,
      zero_add, add_zero, hμ0, hμ1]
    rw [show (Real.log (d 1) - Real.log (d 0)) / 2 =
      -((Real.log (d 0) - Real.log (d 1)) / 2) by ring, psiMajorant_neg]
    ring
  · have hU10 : U 1 0 = 0 := by
      by_contra h10
      exact hd_ne ((heig_eq hU00).symm.trans (heig_eq h10))
    have hU00_sq : U 0 0 ^ 2 = 1 := by rw [hU10] at h00; linarith
    have hlam0 : hP_herm.eigenvalues 0 = d 0 := heig_eq hU00
    have hU01 : U 0 1 = 0 := by
      rw [hU10, zero_mul, add_zero] at h01
      exact (mul_eq_zero.mp h01).resolve_left hU00
    have hU11_sq : U 1 1 ^ 2 = 1 := by rw [hU01] at h11; linarith
    have hU11 : U 1 1 ≠ 0 := fun h ↦ by simp [h] at hU11_sq
    have hlam1 : hP_herm.eigenvalues 1 = d 1 := heig_eq hU11
    have hZ00' : Zeig 0 0 = 0 := by rw [hZeig_entry, hU10]; ring
    have hZ11' : Zeig 1 1 = 0 := by rw [hZeig_entry, hU01]; ring
    have hZ01_sq : (Zeig 0 1) ^ 2 = (Z 0 1) ^ 2 := by
      rw [hZeig_entry, hU10, hU01]
      calc (Z 0 1 * (U 0 0 * U 1 1 + 0 * 0)) ^ 2
          = Z 0 1 ^ 2 * (U 0 0 ^ 2 * U 1 1 ^ 2) := by ring
        _ = Z 0 1 ^ 2 := by rw [hU00_sq, hU11_sq]; ring
    have hZ10_sq : (Zeig 1 0) ^ 2 = (Z 0 1) ^ 2 := by
      rw [hZeig_entry, hU10, hU01]
      calc (Z 0 1 * (0 * 0 + U 1 1 * U 0 0)) ^ 2
          = Z 0 1 ^ 2 * (U 0 0 ^ 2 * U 1 1 ^ 2) := by ring
        _ = Z 0 1 ^ 2 := by rw [hU00_sq, hU11_sq]; ring
    have hμ0 : μ 0 = Real.log (d 0) := by dsimp [μ]; rw [hlam0]
    have hμ1 : μ 1 = Real.log (d 1) := by dsimp [μ]; rw [hlam1]
    simp only [Fin.sum_univ_two, hZ00', hZ11', hZ01_sq, hZ10_sq, zero_pow two_ne_zero, mul_zero,
      zero_add, add_zero, hμ0, hμ1]
    rw [show (Real.log (d 1) - Real.log (d 0)) / 2 =
      -((Real.log (d 0) - Real.log (d 1)) / 2) by ring, psiMajorant_neg]
    ring

end Helpers

/-! ### 1. Action-family attainment of the radius majorant -/

section SharpMajorantWitness

/-- Concrete $3 \times 1$ full-column-rank action matrix $A = e_1 \in \mathbb{R}^{3 \times 1}$
for the radius-majorant attainment witness. -/
def sharpMajorantA : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional equality for `sharpMajorantA`. -/
theorem sharpMajorantA_def :
    sharpMajorantA = Matrix.of fun i _ ↦ if i = (0 : Fin 3) then (1 : ℝ) else 0 := by
  rfl

/-- `sharpMajorantA` has injective linear action (`full column rank`). -/
theorem sharpMajorantA_mulVec_injective : Function.Injective sharpMajorantA.mulVec := by
  intro x y hxy
  ext i
  fin_cases i
  have h0 := congrFun hxy 0
  simpa [sharpMajorantA, Matrix.mulVec, dotProduct] using h0

/-- Gram positivity $A^\top A \in \mathrm{SPD}^1$ for `sharpMajorantA`. -/
theorem sharpMajorantAB_posDef : (sharpMajorantAᵀ * sharpMajorantA).PosDef := by
  have h1 : sharpMajorantAᵀ * sharpMajorantA = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [sharpMajorantA, Matrix.mul_apply]
  rw [h1]
  exact Matrix.PosDef.one

/-- Admissible base matrix $B = A = e_1 \in \mathcal{B}_A$ for the $3 \times 1$ action witness. -/
def sharpMajorantB : ActionBase sharpMajorantA :=
  ⟨sharpMajorantA, sharpMajorantAB_posDef⟩

/-- Definitional equality for `sharpMajorantB`. -/
theorem sharpMajorantB_def : sharpMajorantB = ⟨sharpMajorantA, sharpMajorantAB_posDef⟩ := by
  rfl

/-- Standard orthonormal action frame $(U = e_1, V = [e_2, e_3], C = I_1)$ for
`sharpMajorantA`. -/
def sharpMajorantFrame : ActionFrame (n := 2) sharpMajorantA where
  dim_add := rfl
  hn_pos := by norm_num
  U := sharpMajorantA
  V := !![0, 0; 1, 0; 0, 1]
  C := 1
  isUnit_C := isUnit_one
  fac_A := Matrix.mul_one sharpMajorantA
  orth_U := by
    ext i j; fin_cases i; fin_cases j
    simp [sharpMajorantA, Matrix.mul_apply]
  orth_V := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  orth_UV := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [sharpMajorantA, Matrix.mul_apply]
  proj_sum := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sharpMajorantA, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail, Function.swap_def]

/-- Definitional field characterization for `sharpMajorantFrame`. -/
theorem sharpMajorantFrame_def :
    sharpMajorantFrame.U = sharpMajorantA ∧
      sharpMajorantFrame.V = !![0, 0; 1, 0; 0, 1] ∧
      sharpMajorantFrame.C = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Diagonal trace-free $2 \times 2$ symmetric matrix $\mathrm{diag}(t, -t)$ in
`slSymSubspace 2`. -/
def sharpMajorantDiagSl (t : ℝ) : slSymSubspace 2 :=
  ⟨!![t, 0; 0, -t],
    mem_slSymSubspace.mpr
      ⟨isHermitian_of_transpose_eq (by ext i j; fin_cases i <;> fin_cases j <;> simp),
        by simp [Matrix.trace, Fin.sum_univ_two]⟩⟩

/-- Definitional matrix equality for `sharpMajorantDiagSl`. -/
theorem sharpMajorantDiagSl_def (t : ℝ) :
    (sharpMajorantDiagSl t : Matrix (Fin 2) (Fin 2) ℝ) = !![t, 0; 0, -t] := by
  rfl

/-- Unit-Frobenius off-diagonal symmetric trace-free tangent
$Z = \frac{1}{\sqrt{2}} \left(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right)$ in
$\mathbb{R}^{2 \times 2}$. -/
def sharpMajorantZ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / Real.sqrt 2; 1 / Real.sqrt 2, 0]

/-- Definitional equality for `sharpMajorantZ`. -/
theorem sharpMajorantZ_def :
    sharpMajorantZ = !![0, 1 / Real.sqrt 2; 1 / Real.sqrt 2, 0] := by
  rfl

/-- Symmetry of `sharpMajorantZ`. -/
theorem isHermitian_sharpMajorantZ : sharpMajorantZ.IsHermitian :=
  isHermitian_of_transpose_eq <| by ext i j; fin_cases i <;> fin_cases j <;> simp [sharpMajorantZ]

/-- Trace-freeness of `sharpMajorantZ`. -/
theorem trace_sharpMajorantZ : sharpMajorantZ.trace = 0 := by
  simp [sharpMajorantZ, Matrix.trace, Fin.sum_univ_two]

/-- Unit Frobenius norm $\|Z\|_F = 1$ of `sharpMajorantZ`. -/
theorem frobNorm_sharpMajorantZ : frobNorm sharpMajorantZ = 1 := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
  simp only [Fin.sum_univ_two, sharpMajorantZ, of_apply, cons_val_zero, cons_val_one,
    cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero,
    div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Embedded $3 \times 3$ unit-norm fiber tangent $\mathrm{diag}(0, Z)$ for `sharpMajorantZ`. -/
def sharpMajorantZ₃ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 1 / Real.sqrt 2; 0, 1 / Real.sqrt 2, 0]

/-- Definitional equality for `sharpMajorantZ₃`. -/
theorem sharpMajorantZ₃_def :
    sharpMajorantZ₃ = !![0, 0, 0; 0, 0, 1 / Real.sqrt 2; 0, 1 / Real.sqrt 2, 0] := by
  rfl

/-- Symmetry of `sharpMajorantZ₃`. -/
theorem isHermitian_sharpMajorantZ₃ : sharpMajorantZ₃.IsHermitian :=
  isHermitian_of_transpose_eq <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sharpMajorantZ₃]

/-- Trace-freeness of `sharpMajorantZ₃`. -/
theorem trace_sharpMajorantZ₃ : sharpMajorantZ₃.trace = 0 := by
  simp [sharpMajorantZ₃, Matrix.trace, Fin.sum_univ_three]

/-- Unit Frobenius norm $\|Z_3\|_F = 1$ of `sharpMajorantZ₃`. -/
theorem frobNorm_sharpMajorantZ₃ : frobNorm sharpMajorantZ₃ = 1 := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
  simp only [Fin.sum_univ_three, sharpMajorantZ₃, of_apply, cons_val_zero, cons_val_one,
    cons_val_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero]
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sharpMajorantFrame_coords :
    coordM sharpMajorantFrame sharpMajorantB = 1 ∧
      coordN sharpMajorantFrame sharpMajorantB = 0 ∧
      coordT sharpMajorantFrame sharpMajorantB = 0 ∧
      coordL sharpMajorantFrame sharpMajorantB = 1 ∧
      coordRho sharpMajorantFrame sharpMajorantB = 1 ∧
      coordR₀ sharpMajorantFrame sharpMajorantB = 1 := by
  have hM : coordM sharpMajorantFrame sharpMajorantB = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [coordM_def, PosDefMatrix.coe_congr, sharpMajorantFrame, sharpMajorantB, sharpMajorantA,
      Matrix.mul_apply]
  have hN : coordN sharpMajorantFrame sharpMajorantB = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordN_def, sharpMajorantFrame, sharpMajorantB, sharpMajorantA, Matrix.mul_apply]
  have hT : coordT sharpMajorantFrame sharpMajorantB = 0 := by
    rw [coordT_def, hN, Matrix.zero_mul]
  have hL : coordL sharpMajorantFrame sharpMajorantB = 1 := by
    rw [coordL_def, hT, Matrix.blockLowerShear_zero]
  have hrho : coordRho sharpMajorantFrame sharpMajorantB = 1 := by
    rw [coordRho_def, hM]
    simp
  have hR₀ : coordR₀ sharpMajorantFrame sharpMajorantB = 1 := by
    ext : 1
    rw [coe_coordR₀, hT, neg_zero, Matrix.blockLowerShear_zero, transpose_one, Matrix.mul_one,
      PosDefMatrix.coe_one]
  exact ⟨hM, hN, hT, hL, hrho, hR₀⟩

private lemma coe_actionBundleMap_sharpMajorant (S : DetOneSPD 2) :
    ((actionBundleMap sharpMajorantFrame sharpMajorantB S : DetOneSPD 3) :
        Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0;
         0, (S : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (S : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
         0, (S : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (S : Matrix (Fin 2) (Fin 2) ℝ) 1 1] := by
  obtain ⟨hM, _, _, hL, hrho, _⟩ := sharpMajorantFrame_coords
  simp only [coe_actionBundleMap, hL, transpose_one, Matrix.one_mul, Matrix.mul_one,
    coe_blockDiagSPD, hM, hrho, one_smul, PosDefMatrix.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ActionFrame.Q_apply_inl, ActionFrame.Q_apply_inr, sharpMajorantFrame, sharpMajorantA,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma coe_detOneExp_sharpMajorantDiagSl (t : ℝ) :
    ((detOneExp (sharpMajorantDiagSl t) : DetOneSPD 2) : Matrix (Fin 2) (Fin 2) ℝ) =
      diagonal ![Real.exp t, Real.exp (-t)] := by
  rw [coe_detOneExp, sharpMajorantDiagSl_def,
    show !![t, 0; 0, -t] = diagonal ![t, -t] by ext i j; fin_cases i <;> fin_cases j <;> simp,
    exp_real_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Action-family attainment of the radius majorant.** For $d = 3$, $m = 1$, and $A = B = e_1$:
1. The fiber $\mathcal{P}_A(B)$ consists precisely of $\mathrm{diag}(1, \Sigma)$ for
   $\Sigma \in \mathscr{P}_2$, and its canonical controller is $s_A(B) = I_3$.
2. For every $D > 0$, the point $P_0 = \mathrm{diag}(1, e^{D/\sqrt{2}}, e^{-D/\sqrt{2}}) \in
   \mathcal{P}_A(B)$ satisfies $d_{\mathrm{AI}}(I_3, P_0) = D$, and along the unit-speed fiber
   geodesic $P(t) = \mathrm{diag}(1, \Sigma_0^{1/2} \exp(t Z) \Sigma_0^{1/2})$,
   $\left.\frac{\mathrm{d}^2}{\mathrm{d}t^2}\right|_{t=0} \frac{1}{2} d_{\mathrm{AI}}(I_3, P(t))^2
   = \psi(D / \sqrt{2})$.
3. Along the radial geodesic $\Sigma_{\mathrm{rad}}(t) = \mathrm{diag}(e^t, e^{-t})$, both
   posterior certificates hold with exact equality for every $t \in \mathbb{R}$. -/
theorem sharp_action_majorant_witness :
    (∀ P : DetOneSPD 3,
      P ∈ ActionFiber sharpMajorantA (sharpMajorantB : Matrix (Fin 3) (Fin 1) ℝ) ↔
        ∃ S : DetOneSPD 2, (P : Matrix (Fin 3) (Fin 3) ℝ) =
          !![1, 0, 0;
             0, (S : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (S : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
             0, (S : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (S : Matrix (Fin 2) (Fin 2) ℝ) 1 1]) ∧
      canonicalController sharpMajorantA_mulVec_injective (by norm_num) sharpMajorantB = 1 ∧
      (∀ D : ℝ, 0 < D →
        let Sigma₀ : DetOneSPD 2 := detOneExp (sharpMajorantDiagSl (D / Real.sqrt 2))
        let P₀ : DetOneSPD 3 := actionBundleMap sharpMajorantFrame sharpMajorantB Sigma₀
        let P : ℝ → DetOneSPD 3 := fun t ↦
          detOneGeodesicStep P₀ sharpMajorantZ₃ isHermitian_sharpMajorantZ₃
            trace_sharpMajorantZ₃ t
        P₀ ∈ ActionFiber sharpMajorantA (sharpMajorantB : Matrix (Fin 3) (Fin 1) ℝ) ∧
          dist (1 : DetOneSPD 3) P₀ = D ∧
          (∀ t : ℝ, P t = actionBundleMap sharpMajorantFrame sharpMajorantB
              (detOneGeodesicStep Sigma₀ sharpMajorantZ isHermitian_sharpMajorantZ
                trace_sharpMajorantZ t) ∧
            P t ∈ ActionFiber sharpMajorantA (sharpMajorantB : Matrix (Fin 3) (Fin 1) ℝ)) ∧
          deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * dist (1 : DetOneSPD 3) (P t) ^ 2)) 0 =
            psiMajorant (D / Real.sqrt 2)) ∧
      (let S_rad : ℝ → DetOneSPD 2 := fun t ↦ detOneExp (sharpMajorantDiagSl t)
       ∀ t : ℝ,
         dist (S_rad t) 1 =
             frobNorm (actionWhitenedResidual sharpMajorantFrame sharpMajorantB (S_rad t)) ∧
           dist (actionBundleMap sharpMajorantFrame sharpMajorantB (S_rad t))
               (canonicalController sharpMajorantA_mulVec_injective (by norm_num) sharpMajorantB) =
             frobNorm (actionWhitenedResidual sharpMajorantFrame sharpMajorantB (S_rad t)) ∧
           actionFiberObj sharpMajorantFrame sharpMajorantB (S_rad t) -
               actionFiberObj sharpMajorantFrame sharpMajorantB 1 =
             (1 / 2 : ℝ) *
               frobNorm (actionWhitenedResidual sharpMajorantFrame sharpMajorantB
                 (S_rad t)) ^ 2) := by
  have hP_one : actionBundleMap sharpMajorantFrame sharpMajorantB (1 : DetOneSPD 2) = 1 := by
    apply DetOneSPD.ext; ext : 1
    rw [coe_actionBundleMap_sharpMajorant, DetOneSPD.coe_one, PosDefMatrix.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcan : canonicalController sharpMajorantA_mulVec_injective (by norm_num) sharpMajorantB =
      1 := by
    refine (eq_canonicalController_of_dist_le sharpMajorantA_mulVec_injective (by norm_num)
      sharpMajorantB ?_ fun Q _ ↦ ?_).symm
    · rw [mem_actionFiber_iff, actionMap_apply, DetOneSPD.coe_one, PosDefMatrix.coe_one,
        Matrix.one_mul]
      rfl
    · rw [dist_self]
      exact dist_nonneg
  have hfib : ∀ P : DetOneSPD 3,
      P ∈ ActionFiber sharpMajorantA (sharpMajorantB : Matrix (Fin 3) (Fin 1) ℝ) ↔
        ∃ S : DetOneSPD 2, (P : Matrix (Fin 3) (Fin 3) ℝ) =
          !![1, 0, 0;
             0, (S : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (S : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
             0, (S : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (S : Matrix (Fin 2) (Fin 2) ℝ) 1 1] := by
    intro P
    rw [actionFiber_mem_iff_exists sharpMajorantFrame sharpMajorantB P]
    constructor
    · rintro ⟨S, rfl⟩
      exact ⟨S, coe_actionBundleMap_sharpMajorant S⟩
    · rintro ⟨S, hP⟩
      refine ⟨S, ?_⟩
      apply DetOneSPD.ext; ext : 1
      rw [coe_actionBundleMap_sharpMajorant, hP]
  refine ⟨hfib, hcan, fun D hD ↦ ?_, ?_⟩
  · intro Sigma₀ P₀ P
    have hP₀_mem : P₀ ∈ ActionFiber sharpMajorantA (sharpMajorantB : Matrix (Fin 3) (Fin 1) ℝ) :=
      mem_actionFiber_iff.mpr (actionMap_actionBundleMap sharpMajorantFrame sharpMajorantB Sigma₀)
    have hdist_P₀ : dist (1 : DetOneSPD 3) P₀ = D := by
      rw [← hP_one, dist_actionBundleMap, dist_comm, DetOneSPD.dist_def, DetOneSPD.coe_one,
        PosDefMatrix.dist_one_right_eq_frobNorm]
      change frobNorm (cfc Real.log ((detOneExp (sharpMajorantDiagSl (D / Real.sqrt 2)) :
        DetOneSPD 2) : Matrix (Fin 2) (Fin 2) ℝ)) = D
      rw [coe_detOneExp,
        (isHermitian_coe_slSymSubspace (sharpMajorantDiagSl (D / Real.sqrt 2))).cfc_log_exp,
        sharpMajorantDiagSl_def, PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
      simp only [Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add, neg_sq,
        div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show D ^ 2 / 2 + D ^ 2 / 2 = D ^ 2 by ring, Real.sqrt_sq hD.le]
    have hP_eq (t : ℝ) :
        P t = actionBundleMap sharpMajorantFrame sharpMajorantB
          (detOneGeodesicStep Sigma₀ sharpMajorantZ isHermitian_sharpMajorantZ
            trace_sharpMajorantZ t) := by
      let : NormedAlgebra ℚ (Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) :=
        TauCeti.normedAlgebraRatOfReal
      obtain ⟨hM, _, _, hL, hrho, _⟩ := sharpMajorantFrame_coords
      have hQ_pos :
          (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Sigma₀.toPosDef.val).PosDef :=
        posDef_fromBlocks_diag Matrix.PosDef.one Sigma₀.toPosDef.prop
      have hP₀_mat : (P₀.toPosDef : Matrix (Fin 3) (Fin 3) ℝ) =
          sharpMajorantFrame.Q *
            fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Sigma₀.toPosDef.val *
            sharpMajorantFrame.Qᵀ := by
        change ((actionBundleMap sharpMajorantFrame sharpMajorantB Sigma₀ : DetOneSPD 3) :
          Matrix (Fin 3) (Fin 3) ℝ) = _
        simp only [coe_actionBundleMap, hL, transpose_one, Matrix.one_mul, Matrix.mul_one,
          coe_blockDiagSPD, hM, hrho, one_smul, PosDefMatrix.coe_one]
      have h1_rpow : (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ (1 / 2 : ℝ) = 1 := by
        open scoped Matrix.Norms.L2Operator in exact CFC.one_rpow
      have hP₀_sqrt : (P₀.toPosDef.sqrt : Matrix (Fin 3) (Fin 3) ℝ) =
          sharpMajorantFrame.Q *
            fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
              (Sigma₀.toPosDef.sqrt : Matrix (Fin 2) (Fin 2) ℝ) *
            sharpMajorantFrame.Qᵀ := by
        rw [PosDefMatrix.coe_sqrt, hP₀_mat, sharpMajorantFrame.rpow_conj_Q hQ_pos,
          rpow_fromBlocks_diag Matrix.PosDef.one Sigma₀.toPosDef.prop,
          ← PosDefMatrix.coe_sqrt Sigma₀.toPosDef, h1_rpow]
      have hZ₃_eq : sharpMajorantZ₃ =
          sharpMajorantFrame.Q *
            fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 sharpMajorantZ *
            sharpMajorantFrame.Qᵀ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [ActionFrame.Q_apply_inl, ActionFrame.Q_apply_inr, sharpMajorantFrame,
            sharpMajorantA, sharpMajorantZ, sharpMajorantZ₃, Matrix.mul_apply,
            Fintype.sum_sum_type, Fin.sum_univ_two]
      have hexp_Z₃ : exp (t • sharpMajorantZ₃) =
          sharpMajorantFrame.Q * fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
            (exp (t • sharpMajorantZ)) * sharpMajorantFrame.Qᵀ := by
        rw [hZ₃_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← sharpMajorantFrame.exp_conj_Q,
          show t • fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 sharpMajorantZ =
            fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (t • sharpMajorantZ) by
              ext (a | a) (b | b) <;> simp,
          Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_zero]
      apply DetOneSPD.ext; ext : 1
      change (detOneGeodesicStep P₀ sharpMajorantZ₃ isHermitian_sharpMajorantZ₃
        trace_sharpMajorantZ₃ t : Matrix (Fin 3) (Fin 3) ℝ) = _
      simp only [coe_detOneGeodesicStep, hP₀_sqrt, hexp_Z₃, coe_actionBundleMap, hL,
        transpose_one, Matrix.one_mul, Matrix.mul_one, coe_blockDiagSPD, hM, hrho, one_smul,
        PosDefMatrix.coe_one]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc sharpMajorantFrame.Qᵀ sharpMajorantFrame.Q,
        sharpMajorantFrame.transpose_Q_mul_Q, Matrix.one_mul,
        ← Matrix.mul_assoc sharpMajorantFrame.Qᵀ sharpMajorantFrame.Q,
        sharpMajorantFrame.transpose_Q_mul_Q, Matrix.one_mul]
      simp only [← Matrix.mul_assoc]
      congr 1
      rw [Matrix.mul_assoc sharpMajorantFrame.Q, Matrix.mul_assoc sharpMajorantFrame.Q]
      congr 1
      rw [fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    have hcurve_eq : (fun t : ℝ ↦ (1 / 2 : ℝ) * dist (1 : DetOneSPD 3) (P t) ^ 2) =
        halfDistSqCurve (Sigma₀⁻¹).toPosDef 1 sharpMajorantZ isHermitian_sharpMajorantZ := by
      funext t
      let Snh : Matrix (Fin 2) (Fin 2) ℝ := Sigma₀.toPosDef.invSqrt
      have hSnh : IsUnit Snh := Sigma₀.toPosDef.invSqrt.prop.isUnit
      have hcongr_one : PosDefMatrix.congr Snh hSnh 1 = (Sigma₀⁻¹).toPosDef := by
        ext : 1
        rw [PosDefMatrix.coe_congr, PosDefMatrix.coe_one, Matrix.mul_one,
          isHermitian_transpose_eq Sigma₀.toPosDef.invSqrt.prop.1, DetOneSPD.coe_inv,
          PosDefMatrix.coe_inv]
        refine (Matrix.inv_eq_left_inv ?_).symm
        calc (Snh * Snh) * (Sigma₀.toPosDef : Matrix (Fin 2) (Fin 2) ℝ)
            = Snh * (Snh * (Sigma₀.toPosDef.sqrt : Matrix (Fin 2) (Fin 2) ℝ)) *
                (Sigma₀.toPosDef.sqrt : Matrix (Fin 2) (Fin 2) ℝ) := by
              rw [← Sigma₀.toPosDef.sqrt_mul_sqrt]; simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Sigma₀.toPosDef.invSqrt_mul_sqrt, Matrix.mul_one,
                Sigma₀.toPosDef.invSqrt_mul_sqrt]
      have hcongr_step :
          PosDefMatrix.congr Snh hSnh
              (detOneGeodesicStep Sigma₀ sharpMajorantZ isHermitian_sharpMajorantZ
                trace_sharpMajorantZ t).toPosDef =
            spdGeodesicCurve 1 sharpMajorantZ isHermitian_sharpMajorantZ t := by
        ext : 1
        rw [PosDefMatrix.coe_congr, isHermitian_transpose_eq Sigma₀.toPosDef.invSqrt.prop.1,
          coe_spdGeodesicCurve_one]
        change Snh * ((detOneGeodesicStep Sigma₀ sharpMajorantZ isHermitian_sharpMajorantZ
          trace_sharpMajorantZ t : DetOneSPD 2) : Matrix (Fin 2) (Fin 2) ℝ) * Snh = _
        rw [coe_detOneGeodesicStep]
        dsimp only [Snh]
        simp only [← Matrix.mul_assoc]
        rw [Sigma₀.toPosDef.invSqrt_mul_sqrt, Matrix.one_mul, Matrix.mul_assoc,
          Sigma₀.toPosDef.sqrt_mul_invSqrt, Matrix.mul_one]
      rw [hP_eq t, ← hP_one, dist_actionBundleMap, DetOneSPD.dist_def, DetOneSPD.coe_one,
        ← PosDefMatrix.dist_congr Snh hSnh, hcongr_one, hcongr_step, halfDistSqCurve_apply]
    have hd2 : deriv (deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * dist (1 : DetOneSPD 3) (P t) ^ 2)) 0 =
        psiMajorant (D / Real.sqrt 2) := by
      rw [hcurve_eq, deriv2_halfDistSq_exp_zero (Sigma₀⁻¹).toPosDef sharpMajorantZ
        isHermitian_sharpMajorantZ]
      let u : ℝ := D / Real.sqrt 2
      let d : Fin 2 → ℝ := ![Real.exp (-u), Real.exp u]
      have hSigma_inv_val : ((Sigma₀⁻¹).toPosDef : Matrix (Fin 2) (Fin 2) ℝ) = diagonal d := by
        rw [DetOneSPD.coe_inv, PosDefMatrix.coe_inv]
        refine Matrix.inv_eq_right_inv ?_
        change (Sigma₀ : Matrix (Fin 2) (Fin 2) ℝ) * diagonal d = 1
        dsimp only [Sigma₀]
        rw [coe_detOneExp_sharpMajorantDiagSl]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [d, u, ← Real.exp_add]
      have hd_ne : d 0 ≠ d 1 := by
        dsimp only [d]
        exact Real.exp_injective.ne
          (by dsimp only [u]; linarith [div_pos hD (Real.sqrt_pos.mpr zero_lt_two)])
      rw [fin2_diagonal_eigenvectorUnitary_sum (Sigma₀⁻¹).toPosDef hSigma_inv_val hd_ne
        (by simp [sharpMajorantZ]) (by simp [sharpMajorantZ]) (by simp [sharpMajorantZ])]
      have hZ01_sq : (sharpMajorantZ 0 1) ^ 2 = 1 / 2 := by
        simp [sharpMajorantZ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hlog_diff : (Real.log (d 0) - Real.log (d 1)) / 2 = -u := by
        dsimp only [d]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.log_exp]
        ring
      rw [hZ01_sq, hlog_diff, psiMajorant_neg]
      norm_num
      rfl
    refine ⟨hP₀_mem, hdist_P₀, fun t ↦ ⟨hP_eq t, ?_⟩, hd2⟩
    rw [hP_eq t, mem_actionFiber_iff]
    exact actionMap_actionBundleMap sharpMajorantFrame sharpMajorantB _
  · intro S_rad t
    obtain ⟨hM, _, _, hL, hrho, hR₀⟩ := sharpMajorantFrame_coords
    have hW_eq : actionWhitenedResidual sharpMajorantFrame sharpMajorantB (S_rad t) =
        diagonal ![-t, t] := by
      have hQ_inv : ((blockDiagSPD (coordM sharpMajorantFrame sharpMajorantB)
          (coordRho sharpMajorantFrame sharpMajorantB)
          (coordRho_pos sharpMajorantFrame sharpMajorantB) (S_rad t)).invSqrt :
            Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) *
          (coordR₀ sharpMajorantFrame sharpMajorantB :
            Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) *
          ((blockDiagSPD (coordM sharpMajorantFrame sharpMajorantB)
            (coordRho sharpMajorantFrame sharpMajorantB)
            (coordRho_pos sharpMajorantFrame sharpMajorantB) (S_rad t)).invSqrt :
            Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) =
          exp (fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (diagonal ![-t, t])) := by
        let Q := blockDiagSPD (coordM sharpMajorantFrame sharpMajorantB)
          (coordRho sharpMajorantFrame sharpMajorantB)
          (coordRho_pos sharpMajorantFrame sharpMajorantB) (S_rad t)
        have hQ_val : (Q : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) =
            fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
              (diagonal ![Real.exp t, Real.exp (-t)]) := by
          dsimp only [Q]
          rw [coe_blockDiagSPD, hM, hrho, PosDefMatrix.coe_one, one_smul]
          congr 1
          exact coe_detOneExp_sharpMajorantDiagSl t
        have hQ_eq : (Q.invSqrt : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) *
            (coordR₀ sharpMajorantFrame sharpMajorantB :
              Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) *
            (Q.invSqrt : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) = (Q : Matrix _ _ ℝ)⁻¹ := by
          rw [hR₀, PosDefMatrix.coe_one, Matrix.mul_one, PosDefMatrix.coe_invSqrt]
          refine Matrix.inv_eq_left_inv ?_ |>.symm
          have h1 : (Q.invSqrt : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) *
              (Q.invSqrt : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) * (Q : Matrix _ _ ℝ) = 1 := by
            rw [← Q.sqrt_mul_sqrt]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Q.invSqrt.val Q.sqrt.val, Q.invSqrt_mul_sqrt, Matrix.one_mul,
              Q.invSqrt_mul_sqrt]
          simpa only [PosDefMatrix.coe_invSqrt] using h1
        rw [hQ_eq, hQ_val]
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_zero, exp_real_diagonal,
          fromBlocks_multiply]
        simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [← Real.exp_add]
      have hh : (fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (diagonal ![-t, t])).IsHermitian :=
        Matrix.IsHermitian.fromBlocks isHermitian_zero (by simp)
          (isHermitian_of_transpose_eq (by simp))
      rw [actionWhitenedResidual_def, blockWhitenedResidual_def]
      dsimp only
      rw [hQ_inv, hh.cfc_log_exp, toBlocks_fromBlocks₂₂,
        show (diagonal ![-t, t] : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 by
          simp [Matrix.trace, Fin.sum_univ_two],
        zero_div, zero_smul, sub_zero]
    have hfrob_W : frobNorm (actionWhitenedResidual sharpMajorantFrame sharpMajorantB (S_rad t)) =
        Real.sqrt (2 * t ^ 2) := by
      rw [hW_eq, PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
      congr 1
      simp [Fin.sum_univ_two, ← two_mul]
    have hdist_S : dist (S_rad t) 1 = Real.sqrt (2 * t ^ 2) := by
      rw [DetOneSPD.dist_def, DetOneSPD.coe_one, PosDefMatrix.dist_one_right_eq_frobNorm]
      change frobNorm (cfc Real.log ((detOneExp (sharpMajorantDiagSl t) : DetOneSPD 2) :
        Matrix (Fin 2) (Fin 2) ℝ)) = _
      rw [coe_detOneExp, (isHermitian_coe_slSymSubspace (sharpMajorantDiagSl t)).cfc_log_exp,
        sharpMajorantDiagSl_def, PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
      simp only [Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add, neg_sq]
      rw [two_mul]
    have hobj_eq (S : DetOneSPD 2) :
        actionFiberObj sharpMajorantFrame sharpMajorantB S = (1 / 2 : ℝ) * dist S 1 ^ 2 := by
      rw [actionFiberObj_eq_half_dist_sq, ← hP_one, dist_actionBundleMap, dist_comm]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdist_S, hfrob_W]
    · rw [hcan, ← hP_one, dist_actionBundleMap, hdist_S, hfrob_W]
    · rw [hobj_eq (S_rad t), hobj_eq 1, dist_self, zero_pow two_ne_zero, mul_zero, sub_zero,
        hdist_S, hfrob_W]

end SharpMajorantWitness

/-! ### 2. Exact whitened residual gradient identity -/

section ResidualGradientIdentity

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- The affine-invariant negative Riemannian gradient of `actionFiberObj F B` at
$S \in \mathscr{P}_n$, given by $-\mathrm{grad} f_B(\Sigma) = \Sigma^{1/2} W_B(\Sigma)
\Sigma^{1/2}$. -/
def actionNegGrad (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * actionWhitenedResidual F B S *
    (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional matrix formula for `actionNegGrad`. -/
theorem actionNegGrad_def (F : ActionFrame (n := n) A) (B : ActionBase A) (S : DetOneSPD n) :
    actionNegGrad F B S =
      (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * actionWhitenedResidual F B S *
        (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- **Whitened residual gradient identity.** For every
$S \in \mathscr{P}_n$:
1. `actionNegGrad F B S` lies in $T_S \mathscr{P}_n$ (it is symmetric and its whitened form
   $S^{-1/2} (-\mathrm{grad} f_B(S)) S^{-1/2}$ is trace-free);
2. its affine-invariant trace norm squared equals $\|W_B(S)\|_F^2$;
3. for every symmetric trace-free tangent $Z$, along $S(t) = S^{1/2} \exp(t Z) S^{1/2}$ with
   initial velocity $V = S^{1/2} Z S^{1/2}$, the directional derivative of `actionFiberObj F B`
   at $t = 0$ equals $\langle \mathrm{grad} f_B(S), V \rangle_S =
   -\langle \mathrm{actionNegGrad}, V \rangle_S$. -/
theorem actionFiberObj_traceMetric_gradient (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S : DetOneSPD n) :
    ((actionNegGrad F B S).IsHermitian ∧
      ((S.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ) * actionNegGrad F B S *
        (S.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ)).trace = 0) ∧
      PosDefMatrix.traceMetric S.toPosDef (actionNegGrad F B S) (actionNegGrad F B S) =
        frobNorm (actionWhitenedResidual F B S) ^ 2 ∧
      ∀ (Z : Matrix (Fin n) (Fin n) ℝ) (hZ : Z.IsHermitian) (htr : Z.trace = 0),
        let V : Matrix (Fin n) (Fin n) ℝ :=
          (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * Z *
            (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ)
        HasDerivAt (fun t ↦ actionFiberObj F B (detOneGeodesicStep S Z hZ htr t))
          (-PosDefMatrix.traceMetric S.toPosDef (actionNegGrad F B S) V) 0 := by
  let Sh : Matrix (Fin n) (Fin n) ℝ := S.toPosDef.sqrt
  let Snh : Matrix (Fin n) (Fin n) ℝ := S.toPosDef.invSqrt
  let W : Matrix (Fin n) (Fin n) ℝ := actionWhitenedResidual F B S
  have hW_herm : W.IsHermitian := isHermitian_actionWhitenedResidual F B S
  have hSh_t : Shᵀ = Sh := isHermitian_transpose_eq S.toPosDef.sqrt.prop.1
  have hW_t : Wᵀ = W := isHermitian_transpose_eq hW_herm
  have hS_inv : Snh * Snh = (S.toPosDef : Matrix (Fin n) (Fin n) ℝ)⁻¹ := by
    dsimp only [Snh]
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc ((S.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ) *
          (S.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ)) *
          (S.toPosDef : Matrix (Fin n) (Fin n) ℝ)
        = (S.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ) *
            ((S.toPosDef.invSqrt : Matrix (Fin n) (Fin n) ℝ) * Sh) * Sh := by
          dsimp only [Sh]
          rw [← S.toPosDef.sqrt_mul_sqrt]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          dsimp only [Sh]
          rw [S.toPosDef.invSqrt_mul_sqrt, Matrix.mul_one, S.toPosDef.invSqrt_mul_sqrt]
  have h_metric (M : Matrix (Fin n) (Fin n) ℝ) :
      PosDefMatrix.traceMetric S.toPosDef (actionNegGrad F B S) (Sh * M * Sh) =
        (Wᵀ * M).trace := by
    rw [PosDefMatrix.traceMetric_def, actionNegGrad_def, ← hS_inv]
    change ((Snh * Snh) * (Sh * W * Sh) * (Snh * Snh) * (Sh * M * Sh)).trace = (Wᵀ * M).trace
    have hmul : (Snh * Snh) * (Sh * W * Sh) * (Snh * Snh) * (Sh * M * Sh) =
        Snh * W * M * Sh := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Snh Sh, S.toPosDef.invSqrt_mul_sqrt, Matrix.one_mul,
        ← Matrix.mul_assoc Sh Snh, S.toPosDef.sqrt_mul_invSqrt, Matrix.one_mul,
        ← Matrix.mul_assoc Snh Sh, S.toPosDef.invSqrt_mul_sqrt, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      S.toPosDef.sqrt_mul_invSqrt, Matrix.one_mul, hW_t]
  refine ⟨⟨?_, ?_⟩, ?_, fun Z hZ htr ↦ ?_⟩
  · refine isHermitian_of_transpose_eq ?_
    rw [actionNegGrad_def, transpose_mul, transpose_mul, hSh_t, hW_t, Matrix.mul_assoc]
  · rw [actionNegGrad_def]
    have hcancel : Snh * (Sh * W * Sh) * Snh = W := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Snh Sh, S.toPosDef.invSqrt_mul_sqrt, Matrix.one_mul,
        S.toPosDef.sqrt_mul_invSqrt, Matrix.mul_one]
    change (Snh * (Sh * W * Sh) * Snh).trace = 0
    rw [hcancel]
    exact trace_actionWhitenedResidual F B S
  · rw [actionNegGrad_def]
    change PosDefMatrix.traceMetric S.toPosDef (actionNegGrad F B S) (Sh * W * Sh) = _
    rw [h_metric W, ← PosDefMatrix.frobNormSq_eq_trace_transpose_mul, ← PosDefMatrix.frobNorm_sq]
  · dsimp only
    rw [show (fun t ↦ actionFiberObj F B (detOneGeodesicStep S Z hZ htr t)) =
        fun t ↦ blockFiberObj (coordM F B) (coordRho F B) (coordRho_pos F B)
          (coordR₀ F B) (detOneGeodesicStep S Z hZ htr t) from
      funext fun t ↦ actionFiberObj_def F B _]
    have h_eq : -PosDefMatrix.traceMetric S.toPosDef (actionNegGrad F B S)
          ((S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ) * Z *
            (S.toPosDef.sqrt : Matrix (Fin n) (Fin n) ℝ)) =
        -((blockWhitenedResidual (coordM F B) (coordRho F B) (coordRho_pos F B)
          (coordR₀ F B) S)ᵀ * Z).trace := by
      change -PosDefMatrix.traceMetric S.toPosDef (actionNegGrad F B S) (Sh * Z * Sh) = _
      rw [h_metric Z]
      dsimp only [W]
      rw [actionWhitenedResidual_def]
    rw [h_eq]
    exact hasDerivAt_blockFiberObj_step _ _ _ _ S Z hZ htr

end ResidualGradientIdentity

/-! ### 3. Solver constants, iteration, and Theorem -/

section CertifiedActionSolver

variable {d m n : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}

/-- Initial block-diagonal AIRM radius $D_0 = d_{\mathrm{AI}}(R_0, \mathcal{Q}_{\Sigma_0})$. -/
def actionSolverD₀ (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) : ℝ :=
  dist (coordR₀ F B) (blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S₀)

/-- Definitional equality for `actionSolverD₀`. -/
theorem actionSolverD₀_def (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) :
    actionSolverD₀ F B S₀ =
      dist (coordR₀ F B) (blockDiagSPD (coordM F B) (coordRho F B) (coordRho_pos F B) S₀) := by
  rfl

/-- Nonnegativity $0 \le D_0$. -/
theorem actionSolverD₀_nonneg (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ : DetOneSPD n) : 0 ≤ actionSolverD₀ F B S₀ :=
  dist_nonneg

/-- Bundle distance formula $D_0 = d_{\mathrm{AI}}(I_d, \Phi_A(B, \Sigma_0))$. -/
theorem actionSolverD₀_eq_dist_bundle (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ : DetOneSPD n) :
    actionSolverD₀ F B S₀ = dist (1 : DetOneSPD d) (actionBundleMap F B S₀) := by
  have hsq : actionSolverD₀ F B S₀ ^ 2 = dist (1 : DetOneSPD d) (actionBundleMap F B S₀) ^ 2 := by
    have h := actionBundle_half_dist_sq_eq_blockFiberObj F B S₀
    rw [blockFiberObj_apply, ← actionSolverD₀_def] at h
    linarith
  exact (sq_eq_sq₀ (actionSolverD₀_nonneg F B S₀) dist_nonneg).mp hsq

/-- Objective formula $f_B(\Sigma_0) = D_0^2 / 2$. -/
theorem actionFiberObj_eq_half_sq_D₀ (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ : DetOneSPD n) :
    actionFiberObj F B S₀ = actionSolverD₀ F B S₀ ^ 2 / 2 := by
  rw [actionFiberObj_def, blockFiberObj_apply, ← actionSolverD₀_def]
  ring

/-- Curvature-comparison smoothness constant $L_0 = \psi(D_0 / \sqrt{2})$. -/
def actionSolverL₀ (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) : ℝ :=
  psiMajorant (actionSolverD₀ F B S₀ / Real.sqrt 2)

/-- Definitional equality for `actionSolverL₀`. -/
theorem actionSolverL₀_def (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) :
    actionSolverL₀ F B S₀ = psiMajorant (actionSolverD₀ F B S₀ / Real.sqrt 2) := by
  rfl

/-- Lower bound $1 \le L_0$. -/
theorem one_le_actionSolverL₀ (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ : DetOneSPD n) : 1 ≤ actionSolverL₀ F B S₀ :=
  one_le_psiMajorant _

/-- Positivity $0 < L_0$. -/
theorem actionSolverL₀_pos (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ : DetOneSPD n) : 0 < actionSolverL₀ F B S₀ :=
  zero_lt_one.trans_le (one_le_actionSolverL₀ F B S₀)

/-- Strict lower bound $1 < L_0$ whenever $D_0 > 0$. -/
theorem one_lt_actionSolverL₀ {F : ActionFrame (n := n) A} {B : ActionBase A} {S₀ : DetOneSPD n}
    (hD : 0 < actionSolverD₀ F B S₀) : 1 < actionSolverL₀ F B S₀ := by
  rw [actionSolverL₀_def, ← psiMajorant_zero]
  exact strictMonoOn_psiMajorant le_rfl (div_pos hD (Real.sqrt_pos.mpr zero_lt_two)).le
    (div_pos hD (Real.sqrt_pos.mpr zero_lt_two))

/-- Discrete contraction factor $q_0 = 1 - L_0^{-1}$. -/
def actionSolverQ₀ (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) : ℝ :=
  1 - (actionSolverL₀ F B S₀)⁻¹

/-- Definitional equality for `actionSolverQ₀`. -/
theorem actionSolverQ₀_def (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) :
    actionSolverQ₀ F B S₀ = 1 - (actionSolverL₀ F B S₀)⁻¹ := by
  rfl

/-- Nonnegativity $0 \le q_0$. -/
theorem actionSolverQ₀_nonneg (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ : DetOneSPD n) : 0 ≤ actionSolverQ₀ F B S₀ := by
  rw [actionSolverQ₀_def, sub_nonneg]
  exact inv_le_one_of_one_le₀ (one_le_actionSolverL₀ F B S₀)

/-- Strict upper bound $q_0 < 1$. -/
theorem actionSolverQ₀_lt_one (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ : DetOneSPD n) : actionSolverQ₀ F B S₀ < 1 := by
  rw [actionSolverQ₀_def, sub_lt_self_iff]
  exact inv_pos.mpr (actionSolverL₀_pos F B S₀)

/-- Strict positivity $0 < q_0$ whenever $D_0 > 0$. -/
theorem actionSolverQ₀_pos {F : ActionFrame (n := n) A} {B : ActionBase A} {S₀ : DetOneSPD n}
    (hD : 0 < actionSolverD₀ F B S₀) : 0 < actionSolverQ₀ F B S₀ := by
  rw [actionSolverQ₀_def, sub_pos]
  exact inv_lt_one_of_one_lt₀ (one_lt_actionSolverL₀ hD)

/-- Discrete exponential rate $\chi_0 = -\log q_0 = -\log(1 - L_0^{-1})$. -/
def actionSolverChi₀ (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) : ℝ :=
  -Real.log (actionSolverQ₀ F B S₀)

/-- Definitional equality for `actionSolverChi₀`. -/
theorem actionSolverChi₀_def (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) :
    actionSolverChi₀ F B S₀ = -Real.log (actionSolverQ₀ F B S₀) := by
  rfl

/-- Positivity $0 < \chi_0$ whenever $D_0 > 0$. -/
theorem actionSolverChi₀_pos {F : ActionFrame (n := n) A} {B : ActionBase A} {S₀ : DetOneSPD n}
    (hD : 0 < actionSolverD₀ F B S₀) : 0 < actionSolverChi₀ F B S₀ := by
  rw [actionSolverChi₀_def, neg_pos]
  exact Real.log_neg (actionSolverQ₀_pos hD) (actionSolverQ₀_lt_one F B S₀)

/-- Exponential identity $\exp(-\chi_0) = q_0$ whenever $D_0 > 0$. -/
theorem exp_neg_actionSolverChi₀ {F : ActionFrame (n := n) A} {B : ActionBase A}
    {S₀ : DetOneSPD n} (hD : 0 < actionSolverD₀ F B S₀) :
    Real.exp (-actionSolverChi₀ F B S₀) = actionSolverQ₀ F B S₀ := by
  rw [actionSolverChi₀_def, neg_neg, Real.exp_log (actionSolverQ₀_pos hD)]

/-- Comparison $1 / \chi_0 \le L_0$ relating the discrete exponent to the curvature-comparison
constant (`05_certified_solver.tex:161`). -/
theorem inv_actionSolverChi₀_le {F : ActionFrame (n := n) A} {B : ActionBase A}
    {S₀ : DetOneSPD n} (hD : 0 < actionSolverD₀ F B S₀) :
    1 / actionSolverChi₀ F B S₀ ≤ actionSolverL₀ F B S₀ := by
  have hq_pos := actionSolverQ₀_pos hD
  have hlog := Real.log_le_sub_one_of_pos hq_pos
  have hinv_le_chi : (actionSolverL₀ F B S₀)⁻¹ ≤ actionSolverChi₀ F B S₀ := by
    rw [actionSolverChi₀_def, actionSolverQ₀_def]
    rw [actionSolverQ₀_def] at hlog
    linarith
  rw [one_div]
  have hL_pos := actionSolverL₀_pos F B S₀
  simpa using inv_anti₀ (inv_pos.mpr hL_pos) hinv_le_chi

/-- Hidden-coordinate iterate $\Sigma_{k+1} = \Sigma_k^{1/2} \exp(L_0^{-1} W_B(\Sigma_k))
\Sigma_k^{1/2}$ of the certified action solver. -/
def actionSolverSeq (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) :
    ℕ → DetOneSPD n
  | 0 => S₀
  | k + 1 =>
    let Sk := actionSolverSeq F B S₀ k
    detOneGeodesicStep Sk (actionWhitenedResidual F B Sk)
      (isHermitian_actionWhitenedResidual F B Sk) (trace_actionWhitenedResidual F B Sk)
      (actionSolverL₀ F B S₀)⁻¹

/-- Definitional equality for `actionSolverSeq`. -/
theorem actionSolverSeq_def (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) :
    actionSolverSeq F B S₀ = fun k ↦ match k with
      | 0 => S₀
      | k + 1 =>
        let Sk := actionSolverSeq F B S₀ k
        detOneGeodesicStep Sk (actionWhitenedResidual F B Sk)
          (isHermitian_actionWhitenedResidual F B Sk) (trace_actionWhitenedResidual F B Sk)
          (actionSolverL₀ F B S₀)⁻¹ := by
  funext k; cases k <;> rfl

/-- Base step $\Sigma_0$ of `actionSolverSeq`. -/
@[simp]
theorem actionSolverSeq_zero (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n) :
    actionSolverSeq F B S₀ 0 = S₀ := by
  rfl

/-- Successor step of `actionSolverSeq`. -/
@[simp]
theorem actionSolverSeq_succ (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n)
    (k : ℕ) :
    actionSolverSeq F B S₀ (k + 1) =
      let Sk := actionSolverSeq F B S₀ k
      detOneGeodesicStep Sk (actionWhitenedResidual F B Sk)
        (isHermitian_actionWhitenedResidual F B Sk) (trace_actionWhitenedResidual F B Sk)
        (actionSolverL₀ F B S₀)⁻¹ := by
  rfl

/-- Ambient bundle controller sequence $P_k = \Phi_A(B, \Sigma_k) \in \mathcal{P}_A(B)$ generated by
`actionSolverSeq`. -/
def actionSolverPSeq (F : ActionFrame (n := n) A) (B : ActionBase A) (S₀ : DetOneSPD n)
    (k : ℕ) : DetOneSPD d :=
  actionBundleMap F B (actionSolverSeq F B S₀ k)

/-- Definitional equality for `actionSolverPSeq`. -/
theorem actionSolverPSeq_def (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ : DetOneSPD n) (k : ℕ) :
    actionSolverPSeq F B S₀ k = actionBundleMap F B (actionSolverSeq F B S₀ k) := by
  rfl

private lemma sq_le_mul_pow_imp_le_sqrt_rpow' {a b q : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (h : a ^ 2 ≤ b * q ^ k) :
    a ≤ Real.sqrt b * q ^ ((k : ℝ) / 2) := by
  have hsqrt := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq ha, Real.sqrt_mul hb, Real.sqrt_eq_rpow (q ^ k),
    ← Real.rpow_natCast, ← Real.rpow_mul hq] at hsqrt
  simpa [div_eq_mul_inv] using hsqrt

private lemma action_solver_descent_step (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ Sk : DetOneSPD n) (hsub : actionFiberObj F B Sk ≤ actionFiberObj F B S₀) :
    (∀ t ∈ Icc (0 : ℝ) (actionSolverL₀ F B S₀)⁻¹,
      actionFiberObj F B (detOneGeodesicStep Sk (actionWhitenedResidual F B Sk)
        (isHermitian_actionWhitenedResidual F B Sk) (trace_actionWhitenedResidual F B Sk) t) ≤
        actionFiberObj F B S₀) ∧
      actionFiberObj F B (detOneGeodesicStep Sk (actionWhitenedResidual F B Sk)
        (isHermitian_actionWhitenedResidual F B Sk) (trace_actionWhitenedResidual F B Sk)
        (actionSolverL₀ F B S₀)⁻¹) ≤
        actionFiberObj F B Sk -
          (1 / (2 * actionSolverL₀ F B S₀)) * frobNorm (actionWhitenedResidual F B Sk) ^ 2 := by
  let L₀ : ℝ := actionSolverL₀ F B S₀
  let D₀ : ℝ := actionSolverD₀ F B S₀
  let W : Matrix (Fin n) (Fin n) ℝ := actionWhitenedResidual F B Sk
  let hW_herm := isHermitian_actionWhitenedResidual F B Sk
  let hW_tr := trace_actionWhitenedResidual F B Sk
  let g : ℝ := frobNorm W
  let φ : ℝ → ℝ := fun t ↦ actionFiberObj F B (detOneGeodesicStep Sk W hW_herm hW_tr t)
  have hL₀ : 0 < L₀ := actionSolverL₀_pos F B S₀
  have hφ_eq : φ = fun t ↦ blockFiberObj (coordM F B) (coordRho F B) (coordRho_pos F B)
      (coordR₀ F B) (detOneGeodesicStep Sk W hW_herm hW_tr t) :=
    funext fun t ↦ actionFiberObj_def F B _
  have hφ_c2 : ContDiff ℝ 2 φ := by
    rw [hφ_eq]
    exact (contDiff_blockFiberObj_step _ _ _ _ Sk W hW_herm hW_tr).of_le (by simp)
  have hφ0 : φ 0 = actionFiberObj F B Sk := by dsimp [φ]; rw [detOneGeodesicStep_zero]
  have hd0 : deriv φ 0 ≤ -1 * g ^ 2 := by
    have hd_val : deriv φ 0 =
        -((blockWhitenedResidual (coordM F B) (coordRho F B) (coordRho_pos F B)
          (coordR₀ F B) Sk)ᵀ * W).trace := by
      rw [hφ_eq]
      exact (hasDerivAt_blockFiberObj_step (coordM F B) (coordRho F B) (coordRho_pos F B)
        (coordR₀ F B) Sk W hW_herm hW_tr).deriv
    dsimp [g]
    rw [hd_val, ← actionWhitenedResidual_def F B Sk]
    change -(Wᵀ * W).trace ≤ -1 * frobNorm W ^ 2
    rw [← PosDefMatrix.frobNormSq_eq_trace_transpose_mul, ← PosDefMatrix.frobNorm_sq]
    linarith
  have hd2 : ∀ u ∈ Icc (0 : ℝ) L₀⁻¹, φ u ≤ actionFiberObj F B S₀ →
      deriv (deriv φ) u ≤ L₀ * g ^ 2 := by
    intro u _ hu_sub
    rw [hφ_eq]
    have hbd := (deriv2_blockFiberObj_step_bounds (coordM F B) (coordRho F B) (coordRho_pos F B)
      (coordR₀ F B) Sk W hW_herm hW_tr u).2
    have hdist_le : dist (coordR₀ F B) (blockDiagSPD (coordM F B) (coordRho F B)
        (coordRho_pos F B) (detOneGeodesicStep Sk W hW_herm hW_tr u)) ≤ D₀ := by
      have hsq : dist (coordR₀ F B) (blockDiagSPD (coordM F B) (coordRho F B)
          (coordRho_pos F B) (detOneGeodesicStep Sk W hW_herm hW_tr u)) ^ 2 ≤ D₀ ^ 2 := by
        have h1 : (1 / 2 : ℝ) * dist (coordR₀ F B) (blockDiagSPD (coordM F B) (coordRho F B)
            (coordRho_pos F B) (detOneGeodesicStep Sk W hW_herm hW_tr u)) ^ 2 = φ u := by
          dsimp [φ]; rw [actionFiberObj_def, blockFiberObj_apply]
        have h2 : (1 / 2 : ℝ) * D₀ ^ 2 = actionFiberObj F B S₀ := by
          dsimp [D₀]; rw [actionFiberObj_eq_half_sq_D₀]; ring
        linarith
      exact (sq_le_sq₀ dist_nonneg (actionSolverD₀_nonneg F B S₀)).mp hsq
    have hpsi_le : psiMajorant (dist (coordR₀ F B) (blockDiagSPD (coordM F B) (coordRho F B)
        (coordRho_pos F B) (detOneGeodesicStep Sk W hW_herm hW_tr u)) / Real.sqrt 2) ≤ L₀ := by
      rw [show L₀ = psiMajorant (D₀ / Real.sqrt 2) by rfl]
      exact strictMonoOn_psiMajorant.monotoneOn
        (div_nonneg dist_nonneg (Real.sqrt_nonneg 2))
        (div_nonneg (actionSolverD₀_nonneg F B S₀) (Real.sqrt_nonneg 2))
        (div_le_div_of_nonneg_right hdist_le (Real.sqrt_nonneg 2))
    refine hbd.trans (mul_le_mul_of_nonneg_right hpsi_le (sq_nonneg _))
  have hdesc := firstReturnOneDimDescent (φ := φ) hφ_c2 (B₀ := actionFiberObj F B S₀)
    (α := 1) (M := L₀) (g := g) (η := L₀⁻¹) (by rw [hφ0]; exact hsub) zero_lt_one hL₀
    (PosDefMatrix.frobNorm_nonneg _) (inv_pos.mpr hL₀).le (mul_inv_cancel₀ hL₀.ne').le
    (fun hg0 t _ ↦ by
      have hW0 : W = 0 := (PosDefMatrix.frobNorm_eq_zero_iff W).mp hg0
      dsimp only [φ]
      have hstep_eq : detOneGeodesicStep Sk W hW_herm hW_tr t = Sk := by
        apply DetOneSPD.ext; ext : 1
        rw [coe_detOneGeodesicStep, hW0, smul_zero, NormedSpace.exp_zero, Matrix.mul_one,
          Sk.toPosDef.sqrt_mul_sqrt]
      rw [hstep_eq, detOneGeodesicStep_zero])
    hd0 hd2
  refine ⟨fun t ht ↦ (hdesc.1 t ht).trans (by rw [hφ0]; exact hsub), ?_⟩
  have htay := hdesc.2
  rw [show φ 0 - 1 * g ^ 2 * L₀⁻¹ + (L₀ * g ^ 2 / 2) * (L₀⁻¹) ^ 2 =
      actionFiberObj F B Sk - (1 / (2 * L₀)) * g ^ 2 by
    rw [hφ0]; field_simp [hL₀.ne']; ring] at htay
  exact htay

/-- **Global certified action solver.** Let $A$ have full
column rank, $B \in \mathcal{B}_A$, and let $\Sigma_\star = \mathrm{actionHiddenMinimizer}\, F\, B$
be the hidden coordinate of $s_A(B)$. From every $\Sigma_0 \in \mathscr{P}_n$, the geodesic
update `actionSolverSeq` preserves $\mathscr{P}_n$ and $\mathcal{P}_A(B)$, keeps every full
update segment in the initial objective sublevel, and satisfies:
1. Feasibility of $P_k = \Phi_A(B, \Sigma_k) \in \mathcal{P}_A(B)$ and unit determinant
   $\det \Sigma_k = 1$, $\det P_k = 1$;
2. Immediate optimality when $D_0 = 0$;
3. Sublevel invariance of every step segment $[0, L_0^{-1}]$;
4. Strict descent $f_B(\Sigma_{k+1}) \le f_B(\Sigma_k) - \frac{1}{2L_0} \|W_B(\Sigma_k)\|_F^2$;
5. Value, controller-distance, and residual linear convergence rates at factor $q_0 = 1 - L_0^{-1}$
   (–);
6. Sharp a posteriori controller-distance and objective-gap certificates;
7. Explicit nonasymptotic iteration complexity bounds in $\chi_0 = -\log q_0$ when $D_0 > 0$
   (–). -/
theorem certified_action_solver (F : ActionFrame (n := n) A) (B : ActionBase A)
    (S₀ : DetOneSPD n) :
    let S := actionSolverSeq F B S₀
    let P := actionSolverPSeq F B S₀
    let S_star := actionHiddenMinimizer F B
    let D₀ := actionSolverD₀ F B S₀
    let L₀ := actionSolverL₀ F B S₀
    let q₀ := actionSolverQ₀ F B S₀
    let χ₀ := actionSolverChi₀ F B S₀
    (∀ k : ℕ, P k ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) ∧
        ((S k : PosDefMatrix (Fin n)) : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧
        ((P k : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ).det = 1) ∧
      (D₀ = 0 → S₀ = S_star ∧ P 0 = canonicalController F.mulVec_injective F.dim_lt B) ∧
      (∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) L₀⁻¹,
        actionFiberObj F B (detOneGeodesicStep (S k) (actionWhitenedResidual F B (S k))
          (isHermitian_actionWhitenedResidual F B (S k))
          (trace_actionWhitenedResidual F B (S k)) t) ≤ actionFiberObj F B S₀) ∧
      (∀ k : ℕ, actionFiberObj F B (S (k + 1)) ≤
        actionFiberObj F B (S k) -
          (1 / (2 * L₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2) ∧
      (∀ k : ℕ, actionFiberObj F B (S k) - actionFiberObj F B S_star ≤ (D₀ ^ 2 / 2) * q₀ ^ k) ∧
      (∀ k : ℕ, dist (S k) S_star = dist (P k) (canonicalController F.mulVec_injective F.dim_lt B) ∧
        dist (P k) (canonicalController F.mulVec_injective F.dim_lt B) ≤ D₀ * q₀ ^ ((k : ℝ) / 2)) ∧
      (∀ k : ℕ, frobNorm (actionWhitenedResidual F B (S k)) ≤
        Real.sqrt L₀ * D₀ * q₀ ^ ((k : ℝ) / 2)) ∧
      (∀ k : ℕ,
        dist (P k) (canonicalController F.mulVec_injective F.dim_lt B) ≤
          frobNorm (actionWhitenedResidual F B (S k)) ∧
        0 ≤ actionFiberObj F B (S k) - actionFiberObj F B S_star ∧
        actionFiberObj F B (S k) - actionFiberObj F B S_star ≤
          (1 / 2 : ℝ) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2) ∧
      (0 < D₀ →
        (∀ k : ℕ, ∀ ε > 0, (k : ℝ) ≥ (1 / χ₀) * max 0 (Real.log (D₀ ^ 2 / (2 * ε))) →
          actionFiberObj F B (S k) - actionFiberObj F B S_star ≤ ε) ∧
        (∀ k : ℕ, ∀ ε > 0, (k : ℝ) ≥ (2 / χ₀) * max 0 (Real.log (D₀ / ε)) →
          dist (P k) (canonicalController F.mulVec_injective F.dim_lt B) ≤ ε) ∧
        (∀ k : ℕ, ∀ ε > 0, (k : ℝ) ≥ (2 / χ₀) * max 0 (Real.log (Real.sqrt L₀ * D₀ / ε)) →
          frobNorm (actionWhitenedResidual F B (S k)) ≤ ε)) := by
  intro S P S_star D₀ L₀ q₀ χ₀
  have hL₀ : 0 < L₀ := actionSolverL₀_pos F B S₀
  have hq₀_nonneg : 0 ≤ q₀ := actionSolverQ₀_nonneg F B S₀
  have hD₀_nonneg : 0 ≤ D₀ := actionSolverD₀_nonneg F B S₀
  have hfeas (k : ℕ) : P k ∈ ActionFiber A (B : Matrix (Fin d) (Fin m) ℝ) ∧
      ((S k : PosDefMatrix (Fin n)) : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧
      ((P k : PosDefMatrix (Fin d)) : Matrix (Fin d) (Fin d) ℝ).det = 1 :=
    ⟨mem_actionFiber_iff.mpr (actionMap_actionBundleMap F B (S k)),
      (S k).det_eq_one, (P k).det_eq_one⟩
  have hD₀_zero : D₀ = 0 →
      S₀ = S_star ∧ P 0 = canonicalController F.mulVec_injective F.dim_lt B := by
    intro h0
    have hf0 : actionFiberObj F B S₀ = 0 := by
      rw [actionFiberObj_eq_half_sq_D₀, show actionSolverD₀ F B S₀ = D₀ from rfl, h0]
      norm_num
    have hmin : ∀ S' : DetOneSPD n, actionFiberObj F B S₀ ≤ actionFiberObj F B S' := fun S' ↦ by
      rw [hf0, actionFiberObj_def, blockFiberObj_apply]
      positivity
    have hS_eq : S₀ = S_star := by
      simp only [actionFiberObj_def] at hmin
      dsimp only [S_star]
      rw [actionHiddenMinimizer_def]
      exact (eq_blockFiberMinimizer_iff _ _ _ _ S₀).mpr hmin
    refine ⟨hS_eq, ?_⟩
    dsimp only [P]
    rw [actionSolverPSeq_def, actionSolverSeq_zero, hS_eq, canonicalController_eq_actionBundleMap]
  have hIter : ∀ k : ℕ, actionFiberObj F B (S k) ≤ actionFiberObj F B S₀ ∧
      (∀ t ∈ Icc (0 : ℝ) L₀⁻¹,
        actionFiberObj F B (detOneGeodesicStep (S k) (actionWhitenedResidual F B (S k))
          (isHermitian_actionWhitenedResidual F B (S k))
          (trace_actionWhitenedResidual F B (S k)) t) ≤ actionFiberObj F B S₀) ∧
      actionFiberObj F B (S (k + 1)) ≤
        actionFiberObj F B (S k) -
          (1 / (2 * L₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2 := by
    intro k
    induction k with
    | zero =>
      have hs := action_solver_descent_step F B S₀ S₀ le_rfl
      exact ⟨le_rfl, hs.1, hs.2⟩
    | succ k ih =>
      have hk1_le : actionFiberObj F B (S (k + 1)) ≤ actionFiberObj F B S₀ := by
        have hnn : 0 ≤ (1 / (2 * L₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2 := by
          positivity
        linarith [ih.2.2, ih.1]
      have hs := action_solver_descent_step F B S₀ (S (k + 1)) hk1_le
      exact ⟨hk1_le, hs.1, hs.2⟩
  have hPost (k : ℕ) :
      dist (S k) S_star = dist (P k) (canonicalController F.mulVec_injective F.dim_lt B) ∧
      dist (P k) (canonicalController F.mulVec_injective F.dim_lt B) ≤
        frobNorm (actionWhitenedResidual F B (S k)) ∧
      0 ≤ actionFiberObj F B (S k) - actionFiberObj F B S_star ∧
      actionFiberObj F B (S k) - actionFiberObj F B S_star ≤
        (1 / 2 : ℝ) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2 := by
    obtain ⟨h1, h2⟩ := dist_bundle_canonicalController_le F B (S k)
    obtain ⟨h3, h4⟩ := actionFiberObj_sub_min_bounds F B (S k)
    exact ⟨h1, h2, h3, h4⟩
  have hGapRate (k : ℕ) :
      actionFiberObj F B (S k) - actionFiberObj F B S_star ≤ (D₀ ^ 2 / 2) * q₀ ^ k := by
    have hrec : ∀ m : ℕ, actionFiberObj F B (S m) - actionFiberObj F B S_star ≤
        q₀ ^ m * (actionFiberObj F B S₀ - actionFiberObj F B S_star) := by
      intro m
      induction m with
      | zero => simp [S]
      | succ m ih =>
        have hpl : 2 * (actionFiberObj F B (S m) - actionFiberObj F B S_star) ≤
            frobNorm (actionWhitenedResidual F B (S m)) ^ 2 := by
          linarith [(hPost m).2.2.2]
        have hstep : actionFiberObj F B (S (m + 1)) - actionFiberObj F B S_star ≤
            q₀ * (actionFiberObj F B (S m) - actionFiberObj F B S_star) := by
          have h1 := (hIter m).2.2
          have h2 : L₀⁻¹ * (actionFiberObj F B (S m) - actionFiberObj F B S_star) ≤
              (1 / (2 * L₀)) * frobNorm (actionWhitenedResidual F B (S m)) ^ 2 := by
            rw [show (1 / (2 * L₀)) * frobNorm (actionWhitenedResidual F B (S m)) ^ 2 =
                L₀⁻¹ * ((1 / 2 : ℝ) * frobNorm (actionWhitenedResidual F B (S m)) ^ 2) by
              field_simp [hL₀.ne']]
            exact mul_le_mul_of_nonneg_left (hPost m).2.2.2 (inv_pos.mpr hL₀).le
          dsimp only [q₀]
          rw [actionSolverQ₀_def]
          linarith
        calc actionFiberObj F B (S (m + 1)) - actionFiberObj F B S_star
            ≤ q₀ * (actionFiberObj F B (S m) - actionFiberObj F B S_star) := hstep
          _ ≤ q₀ * (q₀ ^ m * (actionFiberObj F B S₀ - actionFiberObj F B S_star)) :=
              mul_le_mul_of_nonneg_left ih hq₀_nonneg
          _ = q₀ ^ (m + 1) * (actionFiberObj F B S₀ - actionFiberObj F B S_star) := by
              rw [pow_succ']; ring
    have hΔ₀ : actionFiberObj F B S₀ - actionFiberObj F B S_star ≤ D₀ ^ 2 / 2 := by
      have hmin_nn : 0 ≤ actionFiberObj F B S_star := by
        rw [actionFiberObj_def, blockFiberObj_apply]; positivity
      rw [← actionFiberObj_eq_half_sq_D₀ F B S₀]
      linarith
    calc actionFiberObj F B (S k) - actionFiberObj F B S_star
        ≤ q₀ ^ k * (actionFiberObj F B S₀ - actionFiberObj F B S_star) := hrec k
      _ ≤ q₀ ^ k * (D₀ ^ 2 / 2) := mul_le_mul_of_nonneg_left hΔ₀ (pow_nonneg hq₀_nonneg k)
      _ = (D₀ ^ 2 / 2) * q₀ ^ k := mul_comm _ _
  have hDistRate (k : ℕ) :
      dist (S k) S_star = dist (P k) (canonicalController F.mulVec_injective F.dim_lt B) ∧
        dist (P k) (canonicalController F.mulVec_injective F.dim_lt B) ≤
          D₀ * q₀ ^ ((k : ℝ) / 2) := by
    have heq := (hPost k).1
    refine ⟨heq, ?_⟩
    rw [← heq]
    have hqg := half_dist_sq_le_blockFiberObj_sub_min (coordM F B) (coordRho F B)
      (coordRho_pos F B) (coordR₀ F B) (S k)
    have hsq : dist (S k) S_star ^ 2 ≤ D₀ ^ 2 * q₀ ^ k := by
      dsimp only [S_star] at hGapRate ⊢
      rw [← actionHiddenMinimizer_def F B, ← actionFiberObj_def F B (S k),
        ← actionFiberObj_def F B (actionHiddenMinimizer F B)] at hqg
      linarith [hGapRate k]
    have hrt := sq_le_mul_pow_imp_le_sqrt_rpow' dist_nonneg (sq_nonneg D₀) hq₀_nonneg hsq
    rwa [Real.sqrt_sq hD₀_nonneg] at hrt
  have hResRate (k : ℕ) :
      frobNorm (actionWhitenedResidual F B (S k)) ≤ Real.sqrt L₀ * D₀ * q₀ ^ ((k : ℝ) / 2) := by
    have hdesc := (hIter k).2.2
    have hnext_ge : actionFiberObj F B S_star ≤ actionFiberObj F B (S (k + 1)) := by
      dsimp only [S_star]
      rw [actionFiberObj_def, actionFiberObj_def, actionHiddenMinimizer_def]
      exact blockFiberObj_minimizer_le _ _ _ _ (S (k + 1))
    have h1 : (1 / (2 * L₀)) * frobNorm (actionWhitenedResidual F B (S k)) ^ 2 ≤
        actionFiberObj F B (S k) - actionFiberObj F B S_star := by
      linarith
    have hsq : frobNorm (actionWhitenedResidual F B (S k)) ^ 2 ≤ (L₀ * D₀ ^ 2) * q₀ ^ k := by
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (hGapRate k)) (by positivity : 0 ≤ 2 * L₀)
      rw [← mul_assoc, mul_one_div_cancel (by positivity : (2 * L₀) ≠ 0), one_mul] at h2
      linarith only [h2]
    have hrt := sq_le_mul_pow_imp_le_sqrt_rpow' (PosDefMatrix.frobNorm_nonneg _)
      (mul_nonneg hL₀.le (sq_nonneg D₀)) hq₀_nonneg hsq
    rwa [Real.sqrt_mul hL₀.le, Real.sqrt_sq hD₀_nonneg] at hrt
  have hComp : 0 < D₀ →
      (∀ k : ℕ, ∀ ε > 0, (k : ℝ) ≥ (1 / χ₀) * max 0 (Real.log (D₀ ^ 2 / (2 * ε))) →
        actionFiberObj F B (S k) - actionFiberObj F B S_star ≤ ε) ∧
      (∀ k : ℕ, ∀ ε > 0, (k : ℝ) ≥ (2 / χ₀) * max 0 (Real.log (D₀ / ε)) →
        dist (P k) (canonicalController F.mulVec_injective F.dim_lt B) ≤ ε) ∧
      (∀ k : ℕ, ∀ ε > 0, (k : ℝ) ≥ (2 / χ₀) * max 0 (Real.log (Real.sqrt L₀ * D₀ / ε)) →
        frobNorm (actionWhitenedResidual F B (S k)) ≤ ε) := by
    intro hD
    have hχ₀ : 0 < χ₀ := actionSolverChi₀_pos hD
    have hexp : Real.exp (-χ₀) = q₀ := exp_neg_actionSolverChi₀ hD
    have hq_pow (k : ℕ) : q₀ ^ k = Real.exp (-((k : ℝ) * χ₀)) := by
      rw [← hexp, ← Real.exp_nat_mul]; congr 1; ring
    have hq_rpow (k : ℕ) : q₀ ^ ((k : ℝ) / 2) = Real.exp (-(((k : ℝ) / 2) * χ₀)) := by
      rw [← hexp, Real.rpow_def_of_pos (Real.exp_pos (-χ₀)), Real.log_exp]
      congr 1; ring
    refine ⟨fun k ε hε hk ↦ ?_, fun k ε hε hk ↦ ?_, fun k ε hε hk ↦ ?_⟩
    · have hkχ : Real.log (D₀ ^ 2 / (2 * ε)) ≤ (k : ℝ) * χ₀ := by
        have h1 := mul_le_mul_of_nonneg_right hk hχ₀.le
        rw [show (1 / χ₀) * max 0 (Real.log (D₀ ^ 2 / (2 * ε))) * χ₀ =
            max 0 (Real.log (D₀ ^ 2 / (2 * ε))) by field_simp [hχ₀.ne']] at h1
        exact (le_max_right 0 _).trans h1
      have hexp_le : q₀ ^ k ≤ (2 * ε) / D₀ ^ 2 := by
        rw [hq_pow, ← inv_div (D₀ ^ 2) (2 * ε),
          ← Real.exp_log (div_pos (sq_pos_of_pos hD) (by positivity)), ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (neg_le_neg hkχ)
      calc actionFiberObj F B (S k) - actionFiberObj F B S_star
          ≤ (D₀ ^ 2 / 2) * q₀ ^ k := hGapRate k
        _ ≤ (D₀ ^ 2 / 2) * ((2 * ε) / D₀ ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = ε := by field_simp [hD.ne']
    · have hkχ : Real.log (D₀ / ε) ≤ ((k : ℝ) / 2) * χ₀ := by
        have h1 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ χ₀ / 2)
        have hlhs : (2 / χ₀) * max 0 (Real.log (D₀ / ε)) * (χ₀ / 2) =
            max 0 (Real.log (D₀ / ε)) := by
          field_simp [hχ₀.ne']
        have hrhs : (k : ℝ) * (χ₀ / 2) = ((k : ℝ) / 2) * χ₀ := by ring
        rw [hlhs, hrhs] at h1
        exact (le_max_right 0 _).trans h1
      have hexp_le : q₀ ^ ((k : ℝ) / 2) ≤ ε / D₀ := by
        rw [hq_rpow, ← inv_div D₀ ε, ← Real.exp_log (div_pos hD hε), ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (neg_le_neg hkχ)
      calc dist (P k) (canonicalController F.mulVec_injective F.dim_lt B)
          ≤ D₀ * q₀ ^ ((k : ℝ) / 2) := (hDistRate k).2
        _ ≤ D₀ * (ε / D₀) := mul_le_mul_of_nonneg_left hexp_le hD.le
        _ = ε := mul_div_cancel₀ ε hD.ne'
    · have hrtL_D : 0 < Real.sqrt L₀ * D₀ := mul_pos (Real.sqrt_pos.mpr hL₀) hD
      have hkχ : Real.log (Real.sqrt L₀ * D₀ / ε) ≤ ((k : ℝ) / 2) * χ₀ := by
        have h1 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ χ₀ / 2)
        have hlhs : (2 / χ₀) * max 0 (Real.log (Real.sqrt L₀ * D₀ / ε)) * (χ₀ / 2) =
            max 0 (Real.log (Real.sqrt L₀ * D₀ / ε)) := by
          field_simp [hχ₀.ne']
        have hrhs : (k : ℝ) * (χ₀ / 2) = ((k : ℝ) / 2) * χ₀ := by ring
        rw [hlhs, hrhs] at h1
        exact (le_max_right 0 _).trans h1
      have hexp_le : q₀ ^ ((k : ℝ) / 2) ≤ ε / (Real.sqrt L₀ * D₀) := by
        rw [hq_rpow, ← inv_div (Real.sqrt L₀ * D₀) ε, ← Real.exp_log (div_pos hrtL_D hε),
          ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (neg_le_neg hkχ)
      calc frobNorm (actionWhitenedResidual F B (S k))
          ≤ Real.sqrt L₀ * D₀ * q₀ ^ ((k : ℝ) / 2) := hResRate k
        _ ≤ Real.sqrt L₀ * D₀ * (ε / (Real.sqrt L₀ * D₀)) :=
            mul_le_mul_of_nonneg_left hexp_le hrtL_D.le
        _ = ε := mul_div_cancel₀ ε hrtL_D.ne'
  refine ⟨hfeas, hD₀_zero, fun k ↦ (hIter k).2.1, fun k ↦ (hIter k).2.2, hGapRate, hDistRate,
    hResRate, fun k ↦ (hPost k).2, hComp⟩

end CertifiedActionSolver

end Papers.arxiv_2607_06723
