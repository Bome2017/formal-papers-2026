module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternSobolev
public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_30049.VariationalFormulation
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Sparse Cholesky Approximation and Reordered Optimal Recovery (Section 4)

Formalization of Section 4 (`\label{sec:sparse-solver}`, `GP_VAR_0923.tex:1001-1536`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Half-integer Matérn kernels, symmetry, unit diagonal, positivity, closed forms (`m = 0, 1, 2`),
   exact match with `Real.maternCorrelation`, and the Sobolev equivalence.
2. Precision Cholesky factor `U` (`SigmaMat⁻¹ = U * Uᵀ`) and Gaussian conditional covariance
   identities (`Eq. (4.1)`).
3. Maximin ordering `P`, lengthscales `l_j`, positivity, and `5×5` / `3×3` grids (`Example 4.1`).
4. Sparsity pattern `S_ρ`, closed-form `sparseCholeskyFactor`, and unique KL optimality.
5. Reordered representer (`Eqs. (4.6)–(4.7)`), sparse ansatz (`Eq. (4.8)`), Algorithms 2–3
   (`Eq. (4.9)`), and repaired `Theorem 4.1` (`thm:kernel-H`).
-/

public section

namespace Papers.arxiv_2609_30049

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Topology

noncomputable section

/-! ## 1. Half-Integer Matérn Kernels and Sobolev Equivalence -/

section HalfIntegerMatern

variable {E : Type*} [NormedAddCommGroup E]

/-- Half-integer Matérn kernel `K_α(x, y)` with `α = m + 1/2` (`GP_VAR_0923.tex:1077-1080`). -/
def halfIntegerMaternKernel (m : ℕ) (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-Real.sqrt (2 * m + 1) / σ * ‖x - y‖) *
    ((m.factorial : ℝ) / ((2 * m).factorial : ℝ)) *
    ∑ k ∈ Finset.range (m + 1),
      (((m + k).factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) *
        (2 * Real.sqrt (2 * m + 1) / σ * ‖x - y‖) ^ (m - k)

theorem halfIntegerMaternKernel_def (m : ℕ) (σ : ℝ) (x y : E) :
    halfIntegerMaternKernel m σ x y =
      Real.exp (-Real.sqrt (2 * m + 1) / σ * ‖x - y‖) *
        ((m.factorial : ℝ) / ((2 * m).factorial : ℝ)) *
        ∑ k ∈ Finset.range (m + 1),
          (((m + k).factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) *
            (2 * Real.sqrt (2 * m + 1) / σ * ‖x - y‖) ^ (m - k) := by
  unfold halfIntegerMaternKernel; rfl

theorem halfIntegerMaternKernel_symm (m : ℕ) (σ : ℝ) (x y : E) :
    halfIntegerMaternKernel m σ x y = halfIntegerMaternKernel m σ y x := by
  simp only [halfIntegerMaternKernel_def, norm_sub_rev]

@[simp]
theorem halfIntegerMaternKernel_self (m : ℕ) (σ : ℝ) (x : E) :
    halfIntegerMaternKernel m σ x x = 1 := by
  simp only [halfIntegerMaternKernel_def, sub_self, norm_zero, mul_zero, Real.exp_zero, one_mul]
  rw [Finset.sum_eq_single m]
  · simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      show m + m = 2 * m by ring]
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m : ((2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    field_simp [hm, h2m]
  · intro k hk hkm
    rw [zero_pow (Nat.sub_ne_zero_iff_lt.mpr
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkm)), mul_zero]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

theorem halfIntegerMaternKernel_pos (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (x y : E) :
    0 < halfIntegerMaternKernel m σ x y := by
  rw [halfIntegerMaternKernel_def]
  have h1 : 0 < Real.exp (-Real.sqrt (2 * m + 1) / σ * ‖x - y‖) := Real.exp_pos _
  have h2 : 0 < (m.factorial : ℝ) / ((2 * m).factorial : ℝ) := by positivity
  have hsum : 0 < ∑ k ∈ Finset.range (m + 1),
      (((m + k).factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ))) *
        (2 * Real.sqrt (2 * m + 1) / σ * ‖x - y‖) ^ (m - k) :=
    Finset.sum_pos' (fun k _ ↦ by positivity)
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), by
        simp only [tsub_self, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]; positivity⟩
  positivity

theorem halfIntegerMaternKernel_zero (σ : ℝ) (x y : E) :
    halfIntegerMaternKernel 0 σ x y = Real.exp (-‖x - y‖ / σ) := by
  simp only [halfIntegerMaternKernel_def, Nat.cast_zero, mul_zero, zero_add, Real.sqrt_one,
    Nat.factorial_zero, Nat.cast_one, div_one, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, pow_zero, mul_one]
  ring_nf

theorem halfIntegerMaternKernel_one (σ : ℝ) (x y : E) :
    halfIntegerMaternKernel 1 σ x y =
      (1 + Real.sqrt 3 * ‖x - y‖ / σ) * Real.exp (-Real.sqrt 3 * ‖x - y‖ / σ) := by
  simp only [halfIntegerMaternKernel_def, Nat.cast_one, Nat.factorial_one, Nat.factorial_two,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.factorial_zero, Nat.cast_one, Nat.cast_ofNat, pow_one, Nat.sub_self, pow_zero, mul_one]
  norm_num; ring_nf

theorem halfIntegerMaternKernel_two (σ : ℝ) (x y : E) :
    halfIntegerMaternKernel 2 σ x y =
      (1 + Real.sqrt 5 * ‖x - y‖ / σ + 5 * ‖x - y‖ ^ 2 / (3 * σ ^ 2)) *
        Real.exp (-Real.sqrt 5 * ‖x - y‖ / σ) := by
  simp only [halfIntegerMaternKernel_def, Nat.cast_ofNat, show (2 : ℝ) * 2 + 1 = 5 by norm_num,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  norm_num [Nat.factorial]
  rw [show (-Real.sqrt 5 / σ * ‖x - y‖) = -Real.sqrt 5 * ‖x - y‖ / σ by ring]
  ring_nf; rw [hsq]; ring

theorem halfIntegerMaternKernel_zero_eq_maternCorrelation {σ : ℝ} (hσ : 0 < σ) (x y : E) :
    halfIntegerMaternKernel 0 σ x y = Real.maternCorrelation (1 / 2) (1 / σ) (x - y) := by
  rw [halfIntegerMaternKernel_zero, Real.maternCorrelation_one_half (one_div_pos.mpr hσ)]; ring_nf

theorem halfIntegerMaternKernel_one_eq_maternCorrelation {σ : ℝ} (hσ : 0 < σ) (x y : E) :
    halfIntegerMaternKernel 1 σ x y =
      Real.maternCorrelation (3 / 2) (Real.sqrt 3 / σ) (x - y) := by
  rw [halfIntegerMaternKernel_one,
    Real.maternCorrelation_three_halves (div_pos (Real.sqrt_pos.mpr (by norm_num)) hσ)]; ring_nf

/-- Canonical Sobolev norm equivalence for the half-integer Matérn RKHS (`α = m + 1/2`). -/
def halfIntegerMaternRKHSToSobolevCLE {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (m : ℕ) {a : ℝ} (ha : 0 < a) :=
  Real.maternRKHSToSobolevCLE (E := F) (show (0 : ℝ) < (m : ℝ) + 1 / 2 by positivity) ha

end HalfIntegerMatern

/-! ## 2. Precision Cholesky Factor and Gaussian Conditional Covariance (`Eq. (4.1)`) -/

section PrecisionCholesky

private lemma isHermitian_transpose_eq {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Aᵀ = A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq

private lemma isUpperTriangular_transpose_iff {ι : Type*} [LT ι] {M : Matrix ι ι ℝ} :
    Mᵀ.IsUpperTriangular ↔ M.IsLowerTriangular :=
  ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h hij⟩

private lemma mul_transpose_inv_transpose_eq_inv {ι : Type*} [Fintype ι] [LinearOrder ι]
    {SigmaMat L : Matrix ι ι ℝ} (hSigma : SigmaMat.PosDef) (hL : L.IsPosDiagLowerTriangular)
    (hLL : L * Lᵀ = SigmaMat) :
    SigmaMat⁻¹ = (L⁻¹)ᵀ * ((L⁻¹)ᵀ)ᵀ := by
  have hdetL := hL.isUnit_det
  have hdetS : IsUnit SigmaMat.det := (Matrix.isUnit_iff_isUnit_det SigmaMat).mp hSigma.isUnit
  have hmul : SigmaMat * ((L⁻¹)ᵀ * ((L⁻¹)ᵀ)ᵀ) = 1 := by
    calc SigmaMat * ((L⁻¹)ᵀ * ((L⁻¹)ᵀ)ᵀ)
        = (L * Lᵀ) * ((L⁻¹)ᵀ * L⁻¹) := by rw [← hLL, Matrix.transpose_transpose]
      _ = L * ((L⁻¹ * L)ᵀ * L⁻¹) := by simp only [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = L * (1 * L⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdetL, Matrix.transpose_one]
      _ = 1 := by rw [Matrix.one_mul, Matrix.mul_nonsing_inv _ hdetL]
  calc SigmaMat⁻¹ = SigmaMat⁻¹ * (SigmaMat * ((L⁻¹)ᵀ * ((L⁻¹)ᵀ)ᵀ)) := by rw [hmul, Matrix.mul_one]
    _ = (L⁻¹)ᵀ * ((L⁻¹)ᵀ)ᵀ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetS, Matrix.one_mul]

private lemma upperTriangular_pos_diag_mul_transpose_unique {ι : Type*} [Fintype ι] [LinearOrder ι]
    {U₁ U₂ : Matrix ι ι ℝ} (hU₁ : U₁.IsUpperTriangular) (hU₂ : U₂.IsUpperTriangular)
    (h1pos : ∀ i, 0 < U₁ i i) (h2pos : ∀ i, 0 < U₂ i i) (heq : U₁ * U₁ᵀ = U₂ * U₂ᵀ) :
    U₁ = U₂ := by
  have mkMin {U : Matrix ι ι ℝ} (hU : U.IsUpperTriangular) (hpos : ∀ i, 0 < U i i) :
      (U.submatrix (OrderDual.ofDual : ιᵒᵈ → ι) OrderDual.ofDual).IsMinimalLowerTriangular :=
    ⟨⟨fun _ _ hij ↦ hU (OrderDual.toDual_lt_toDual.mp hij), fun _ ↦ (hpos _).le⟩,
      fun _ hi ↦ absurd hi (hpos _).ne'⟩
  let rev : ιᵒᵈ ≃ ι := ⟨OrderDual.ofDual, OrderDual.toDual, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hgram : U₁.submatrix OrderDual.ofDual OrderDual.ofDual *
        (U₁.submatrix OrderDual.ofDual OrderDual.ofDual)ᵀ =
      U₂.submatrix OrderDual.ofDual OrderDual.ofDual *
        (U₂.submatrix OrderDual.ofDual OrderDual.ofDual)ᵀ := by
    ext i j
    have hij := congr_fun (congr_fun heq (OrderDual.ofDual i)) (OrderDual.ofDual j)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact (rev.sum_comp fun k ↦ U₁ (OrderDual.ofDual i) k * U₁ (OrderDual.ofDual j) k).trans
      (hij.trans (rev.sum_comp
        fun k ↦ U₂ (OrderDual.ofDual i) k * U₂ (OrderDual.ofDual j) k).symm)
  have hsub := (mkMin hU₁ h1pos).eq_of_mul_transpose_eq (mkMin hU₂ h2pos) hgram
  ext i j; exact congr_fun (congr_fun hsub (OrderDual.toDual i)) (OrderDual.toDual j)

/-- Existence and uniqueness of the upper-triangular precision Cholesky factor `U` (`0 < U j j`,
`SigmaMat⁻¹ = U * Uᵀ`). -/
theorem existsUnique_upperCholesky_inv {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) :
    ∃! U : Matrix (Fin M) (Fin M) ℝ,
      U.IsUpperTriangular ∧ (∀ j, 0 < U j j) ∧ SigmaMat⁻¹ = U * Uᵀ := by
  let L := hSigma.posSemidef.minimalCholesky
  have hL := Matrix.PosSemidef.minimalCholesky_isPosDiag_of_posDef hSigma
  have hLinv := hL.inv
  have hU_tri := isUpperTriangular_transpose_iff.mpr hLinv.isLowerTriangular
  have hU_pos : ∀ j, 0 < ((L⁻¹)ᵀ) j j := fun j ↦ by
    simpa [Matrix.transpose_apply] using hLinv.diag_pos j
  have hU_eq := mul_transpose_inv_transpose_eq_inv hSigma hL
    hSigma.posSemidef.minimalCholesky_mul_transpose
  exact ⟨(L⁻¹)ᵀ, ⟨hU_tri, hU_pos, hU_eq⟩, fun V ⟨hVt, hVp, hVe⟩ ↦
    upperTriangular_pos_diag_mul_transpose_unique hVt hU_tri hVp hU_pos (hVe.symm.trans hU_eq)⟩

/-- Canonical upper-triangular Cholesky factor `U` of `SigmaMat⁻¹` (`SigmaMat⁻¹ = U * Uᵀ`). -/
def upperCholeskyOfInv {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ} (hSigma : SigmaMat.PosDef) :
    Matrix (Fin M) (Fin M) ℝ := (existsUnique_upperCholesky_inv hSigma).choose
theorem upperCholeskyOfInv_def {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) :
    upperCholeskyOfInv hSigma = (existsUnique_upperCholesky_inv hSigma).choose := by
  unfold upperCholeskyOfInv; rfl
theorem upperCholeskyOfInv_isUpperTriangular {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) : (upperCholeskyOfInv hSigma).IsUpperTriangular :=
  (existsUnique_upperCholesky_inv hSigma).choose_spec.1.1
theorem upperCholeskyOfInv_diag_pos {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) (j : Fin M) : 0 < upperCholeskyOfInv hSigma j j :=
  (existsUnique_upperCholesky_inv hSigma).choose_spec.1.2.1 j
theorem upperCholeskyOfInv_mul_transpose {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) :
    SigmaMat⁻¹ = upperCholeskyOfInv hSigma * (upperCholeskyOfInv hSigma)ᵀ :=
  (existsUnique_upperCholesky_inv hSigma).choose_spec.1.2.2
theorem eq_upperCholeskyOfInv {M : ℕ} {SigmaMat U : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) (hU_tri : U.IsUpperTriangular) (hU_pos : ∀ j, 0 < U j j)
    (hU_eq : SigmaMat⁻¹ = U * Uᵀ) : U = upperCholeskyOfInv hSigma :=
  (existsUnique_upperCholesky_inv hSigma).choose_spec.2 U ⟨hU_tri, hU_pos, hU_eq⟩

theorem upperCholeskyOfInv_eq_tauCeti_cholesky_inv_transpose {M : ℕ}
    (SigmaMat : TauCeti.PosDefMatrix M) :
    upperCholeskyOfInv SigmaMat.2 = (((TauCeti.cholesky SigmaMat).1)⁻¹)ᵀ := by
  have hL := Matrix.isPosDiagLowerTriangular_of_tauCeti (TauCeti.cholesky SigmaMat)
  have hLinv := hL.inv
  exact (eq_upperCholeskyOfInv SigmaMat.2
    (isUpperTriangular_transpose_iff.mpr hLinv.isLowerTriangular)
    (fun j ↦ by simpa [Matrix.transpose_apply] using hLinv.diag_pos j)
    (mul_transpose_inv_transpose_eq_inv SigmaMat.2 hL
      (TauCeti.cholesky_mul_transpose SigmaMat))).symm

private theorem prefix_cov_mulVec_upperCholesky_col {M : ℕ}
    {SigmaMat U : Matrix (Fin M) (Fin M) ℝ} (hSigma : SigmaMat.PosDef)
    (hU_tri : U.IsUpperTriangular) (hU_pos : ∀ i, 0 < U i i)
    (hU_eq : SigmaMat⁻¹ = U * Uᵀ) (j : Fin M) :
    let e : Fin (j.1 + 1) → Fin M := Fin.castLE (Nat.succ_le_of_lt j.isLt)
    let jLast : Fin (j.1 + 1) := ⟨j.1, Nat.lt_succ_self j.1⟩
    (SigmaMat.submatrix e e) *ᵥ (fun a ↦ U (e a) j) = Pi.single jLast (U j j)⁻¹ := by
  intro e jLast
  have hdetSigma : IsUnit SigmaMat.det := (Matrix.isUnit_iff_isUnit_det SigmaMat).mp hSigma.isUnit
  have hSigma_inv_mul : SigmaMat * (U * Uᵀ) = 1 := by
    rw [← hU_eq, Matrix.mul_nonsing_inv _ hdetSigma]
  have hU_det : IsUnit U.det := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hU_pos i).ne')
  have hdetUt : IsUnit (Uᵀ).det := by simpa [Matrix.det_transpose] using hU_det
  have hSigmaU : SigmaMat * U = (Uᵀ)⁻¹ := by
    calc SigmaMat * U = SigmaMat * (U * Uᵀ) * (Uᵀ)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetUt, Matrix.mul_one]
      _ = (Uᵀ)⁻¹ := by rw [hSigma_inv_mul, Matrix.one_mul]
  have hUt_lower : (Uᵀ).IsLowerTriangular := isUpperTriangular_transpose_iff.mpr hU_tri
  let _ : Invertible (Uᵀ) := Matrix.invertibleOfIsUnitDet _ hdetUt
  have hUt_inv_lower : ((Uᵀ)⁻¹).IsLowerTriangular :=
    Matrix.blockTriangular_inv_of_blockTriangular hUt_lower
  have hUt_inv_diag : ((Uᵀ)⁻¹) j j = (U j j)⁻¹ := by
    have hd := Matrix.mul_apply_diag_of_isLowerTriangular hUt_inv_lower hUt_lower j
    rw [show ((Uᵀ)⁻¹ * Uᵀ) j j = 1 from by
      rw [Matrix.nonsing_inv_mul _ hdetUt, Matrix.one_apply_eq], Matrix.transpose_apply] at hd
    exact eq_inv_of_mul_eq_one_left hd.symm
  ext a
  have hentry := congr_fun (congr_fun hSigmaU (e a)) j
  rw [Matrix.mul_apply] at hentry
  have hlhs : (SigmaMat.submatrix e e *ᵥ fun b ↦ U (e b) j) a =
      ∑ c : Fin M, SigmaMat (e a) c * U c j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    symm
    refine (Fintype.sum_subtype_add_sum_subtype (fun c : Fin M ↦ c.1 < j.1 + 1)
      (fun c ↦ SigmaMat (e a) c * U c j)).symm.trans ?_
    have hzero : (∑ c : {c : Fin M // ¬ c.1 < j.1 + 1}, SigmaMat (e a) c.1 * U c.1 j) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        rw [hU_tri (Fin.lt_def.mpr (by omega : j.1 < c.1.1)), mul_zero]
    rw [hzero, add_zero]
    exact Fintype.sum_equiv
      ⟨fun c ↦ ⟨c.1.1, c.2⟩, fun c ↦ ⟨e c, c.isLt⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩ _ _
      fun ⟨_, _⟩ ↦ rfl
  rw [hlhs, hentry]
  by_cases ha : a = jLast
  · subst ha; rw [show e jLast = j from rfl, hUt_inv_diag, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne ha]
    have hlt : e a < j := Fin.lt_def.mpr
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) fun h ↦ ha (Fin.ext h))
    exact hUt_inv_lower (OrderDual.toDual_lt_toDual.mpr hlt)

/-- **Precision Cholesky vs Gaussian Conditional Variance (`Eq. (4.1)` diagonal part)**:
`(U j j)⁻¹ ^ 2` equals the conditional variance `Var(g_j | g_0, ..., g_{j-1})`. -/
theorem upperCholeskyOfInv_diag_inv_sq_eq_gaussianCondCov {M : ℕ}
    {SigmaMat U : Matrix (Fin M) (Fin M) ℝ} (hSigma : SigmaMat.PosDef)
    (hU_tri : U.IsUpperTriangular) (hU_pos : ∀ i, 0 < U i i)
    (hU_eq : SigmaMat⁻¹ = U * Uᵀ) (j : Fin M) :
    let prefixSplit : Unit ⊕ Fin j.1 → Fin M :=
      Sum.elim (fun _ ↦ j) (fun i ↦ ⟨i.1, Nat.lt_trans i.isLt j.isLt⟩)
    let S : Matrix (Unit ⊕ Fin j.1) (Unit ⊕ Fin j.1) ℝ :=
      SigmaMat.submatrix prefixSplit prefixSplit
    (U j j)⁻¹ ^ 2 = S.gaussianCondCov () () := by
  intro prefixSplit S
  let e : Fin (j.1 + 1) → Fin M := Fin.castLE (Nat.succ_le_of_lt j.isLt)
  let jLast : Fin (j.1 + 1) := ⟨j.1, Nat.lt_succ_self j.1⟩
  have hsplit_inj : Function.Injective prefixSplit := by
    rintro (⟨⟩ | a) (⟨⟩ | b) h
    · rfl
    · exact absurd (by simpa [prefixSplit] using congrArg Fin.val h) (Nat.ne_of_gt b.isLt)
    · exact absurd (by simpa [prefixSplit] using congrArg Fin.val h) (Nat.ne_of_lt a.isLt)
    · exact congrArg Sum.inr (Fin.ext (by simpa [prefixSplit] using congrArg Fin.val h))
  have hS_pd : S.PosDef := hSigma.submatrix hsplit_inj
  have hS22_pd : (S.submatrix Sum.inr Sum.inr).PosDef := hS_pd.submatrix Sum.inr_injective
  have hpd_e : (SigmaMat.submatrix e e).PosDef := hSigma.submatrix (Fin.castLE_injective _)
  have hdet_e : IsUnit (SigmaMat.submatrix e e).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd_e.isUnit
  have hS_inv_col :
      ((SigmaMat.submatrix e e)⁻¹ *ᵥ Pi.single jLast (U j j)⁻¹) = fun a ↦ U (e a) j := by
    rw [← prefix_cov_mulVec_upperCholesky_col hSigma hU_tri hU_pos hU_eq j, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet_e, Matrix.one_mulVec]
  have hlast_eq : (SigmaMat.submatrix e e)⁻¹ jLast jLast * (U j j)⁻¹ = U j j := by
    simpa [Matrix.mulVec, dotProduct_single, jLast, e] using congr_fun hS_inv_col jLast
  have hU_sq : ((SigmaMat.submatrix e e)⁻¹ jLast jLast)⁻¹ = ((U j j)⁻¹) ^ 2 := by
    have hU_ne : U j j ≠ 0 := (hU_pos j).ne'
    have hlast_pos : 0 < (SigmaMat.submatrix e e)⁻¹ jLast jLast := hpd_e.inv.diag_pos
    field_simp [hU_ne, hlast_pos.ne'] at hlast_eq ⊢; nlinarith
  let heqv : {a : Fin (j.1 + 1) // a ≠ jLast} ≃ Fin j.1 :=
    ⟨fun a ↦ ⟨a.1.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp a.1.isLt) fun h ↦ a.2 (Fin.ext h)⟩,
     fun i ↦ ⟨⟨i.1, Nat.lt_succ_of_lt i.isLt⟩, fun h ↦ i.isLt.ne (congrArg Fin.val h)⟩,
     fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  have hblock : S.submatrix Sum.inr Sum.inr = Matrix.reindex heqv heqv
      ((SigmaMat.submatrix e e).submatrix Subtype.val Subtype.val) := by
    ext ⟨_, _⟩ ⟨_, _⟩; rfl
  have hinv_reindex : (S.submatrix Sum.inr Sum.inr)⁻¹ = Matrix.reindex heqv heqv
      (((SigmaMat.submatrix e e).submatrix (Subtype.val : {a : Fin (j.1 + 1) // a ≠ jLast} → _)
        Subtype.val)⁻¹) := by rw [hblock, Matrix.inv_reindex]
  rw [Matrix.gaussianCondCov_of_posDef hS22_pd]
  change (U j j)⁻¹ ^ 2 = S (Sum.inl ()) (Sum.inl ()) -
    (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
      S.submatrix Sum.inr Sum.inl) () ()
  have hquad_eq : (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
        S.submatrix Sum.inr Sum.inl) () () =
      (fun a : {a : Fin (j.1 + 1) // a ≠ jLast} ↦ SigmaMat.submatrix e e jLast a) ⬝ᵥ
        (((SigmaMat.submatrix e e).submatrix (Subtype.val : {a : Fin (j.1 + 1) // a ≠ jLast} → _)
          Subtype.val)⁻¹ *ᵥ
          fun b : {b : Fin (j.1 + 1) // b ≠ jLast} ↦ SigmaMat.submatrix e e b jLast) := by
    rw [hinv_reindex]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.reindex_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← heqv.symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← heqv.symm.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [S, prefixSplit, e, jLast, heqv]; ring
  rw [hquad_eq]
  have hS00 : S (Sum.inl ()) (Sum.inl ()) = (SigmaMat.submatrix e e) jLast jLast := rfl
  rw [hS00, ← hpd_e.inv_inv_apply_self_eq_sub jLast, hU_sq]

/-- **Sharp signed regression and `Eq. (4.1)` conditional covariance identity (`eqn:link-U-cov`)**:
for `i < j`, `-U i j / U j j = condCov2 0 1 / condCov2 0 0` and
`|U i j / U j j| = |condCov2 0 1| / condCov2 0 0`. -/
theorem upperCholeskyOfInv_col_ratio_eq_condCov_div_condVar {M : ℕ}
    {SigmaMat U : Matrix (Fin M) (Fin M) ℝ} (hSigma : SigmaMat.PosDef)
    (hU_tri : U.IsUpperTriangular) (hU_pos : ∀ k, 0 < U k k)
    (hU_eq : SigmaMat⁻¹ = U * Uᵀ) {i j : Fin M} (hij : i < j) :
    let eLt : Fin j.1 → Fin M := fun k ↦ ⟨k.1, Nat.lt_trans k.isLt j.isLt⟩
    let iLt : Fin j.1 := ⟨i.1, hij⟩
    let restEquiv : Fin 2 ⊕ {k : Fin j.1 // k ≠ iLt} → Fin M :=
      Sum.elim ![i, j] (fun k ↦ eLt k.1)
    let condCov2 : Matrix (Fin 2) (Fin 2) ℝ :=
      (SigmaMat.submatrix restEquiv restEquiv).gaussianCondCov
    ((SigmaMat.submatrix eLt eLt)⁻¹ *ᵥ (fun k ↦ SigmaMat (eLt k) j) =
        fun k ↦ -U (eLt k) j / U j j) ∧
      (-U i j / U j j = condCov2 0 1 / condCov2 0 0) ∧
      (|U i j / U j j| = |condCov2 0 1| / condCov2 0 0) := by
  intro eLt iLt restEquiv condCov2
  have hcol := prefix_cov_mulVec_upperCholesky_col hSigma hU_tri hU_pos hU_eq j
  have hLt_inj : Function.Injective eLt :=
    fun _ _ h ↦ Fin.ext (by simpa [eLt] using congrArg Fin.val h)
  have hSigma_lt_pd : (SigmaMat.submatrix eLt eLt).PosDef := hSigma.submatrix hLt_inj
  have hdet_lt : IsUnit (SigmaMat.submatrix eLt eLt).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSigma_lt_pd.isUnit
  have hU_ne : U j j ≠ 0 := (hU_pos j).ne'
  have hmul_reg : (SigmaMat.submatrix eLt eLt) *ᵥ (fun a ↦ U (eLt a) j) =
      (-U j j) • (fun k ↦ SigmaMat (eLt k) j) := by
    ext k
    have hk := congr_fun hcol ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
    rw [Pi.single_eq_of_ne (fun h ↦ k.isLt.ne (congrArg Fin.val h))] at hk
    have hrow : (SigmaMat.submatrix eLt eLt *ᵥ (fun a ↦ U (eLt a) j)) k +
        SigmaMat (eLt k) j * U j j = 0 := by
      rw [← hk]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fin.sum_univ_castSucc]; rfl
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  have hreg : (SigmaMat.submatrix eLt eLt)⁻¹ *ᵥ (fun k ↦ SigmaMat (eLt k) j) =
      fun k ↦ -U (eLt k) j / U j j := by
    have h1 := congrArg ((SigmaMat.submatrix eLt eLt)⁻¹ *ᵥ ·) hmul_reg
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_lt, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    ext k; have hk := congr_fun h1 k
    simp only [Pi.smul_apply, smul_eq_mul] at hk; field_simp [hU_ne]; linarith
  have hrest_inj : Function.Injective restEquiv := by
    rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) h
    · fin_cases a <;> fin_cases b
      · rfl
      · exact absurd (by simpa [restEquiv] using h) hij.ne
      · exact absurd (by simpa [restEquiv] using h) hij.ne'
      · rfl
    · fin_cases a
      · exact absurd (Fin.ext (by simpa [restEquiv, eLt, iLt] using (congrArg Fin.val h).symm)) hb
      · exact absurd (by simpa [restEquiv, eLt] using congrArg Fin.val h) (Nat.ne_of_gt b.isLt)
    · fin_cases b
      · exact absurd (Fin.ext (by simpa [restEquiv, eLt, iLt] using congrArg Fin.val h)) ha
      · exact absurd (by simpa [restEquiv, eLt] using congrArg Fin.val h) (Nat.ne_of_lt a.isLt)
    · exact congrArg Sum.inr
        (Subtype.ext (Fin.ext (by simpa [restEquiv, eLt] using congrArg Fin.val h)))
  have hS_pd : (SigmaMat.submatrix restEquiv restEquiv).PosDef := hSigma.submatrix hrest_inj
  have hS22_pd : ((SigmaMat.submatrix restEquiv restEquiv).submatrix Sum.inr Sum.inr).PosDef :=
    hS_pd.submatrix Sum.inr_injective
  have hcond_00_pos : 0 < condCov2 0 0 := hS_pd.gaussianCondCov.diag_pos
  let w : Fin j.1 → ℝ := fun k ↦ -U (eLt k) j / U j j
  have hSw : SigmaMat.submatrix eLt eLt *ᵥ w = fun k ↦ SigmaMat (eLt k) j := by
    rw [show w = (SigmaMat.submatrix eLt eLt)⁻¹ *ᵥ (fun k ↦ SigmaMat (eLt k) j) from hreg.symm,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_lt, Matrix.one_mulVec]
  let S22 := (SigmaMat.submatrix restEquiv restEquiv).submatrix Sum.inr Sum.inr
  have hS22_unit : IsUnit S22.det := (Matrix.isUnit_iff_isUnit_det _).mp hS22_pd.isUnit
  have hsplit (r : Fin j.1) : (∑ x : Fin j.1, SigmaMat (eLt r) (eLt x) * w x) =
      SigmaMat (eLt r) i * w iLt +
        ∑ x : {k : Fin j.1 // k ≠ iLt}, SigmaMat (eLt r) (eLt x.1) * w x.1 := by
    rw [← (Equiv.sumCompl (· = iLt)).sum_comp, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton]; rfl
  have hw_rest : (fun r : {k : Fin j.1 // k ≠ iLt} ↦ w r.1) =
      S22⁻¹ *ᵥ (fun r : {k : Fin j.1 // k ≠ iLt} ↦
        SigmaMat (eLt r.1) j - w iLt * SigmaMat (eLt r.1) i) := by
    have hmul : S22 *ᵥ (fun r : {k : Fin j.1 // k ≠ iLt} ↦ w r.1) =
        fun r ↦ SigmaMat (eLt r.1) j - w iLt * SigmaMat (eLt r.1) i := by
      ext r; have hr := congr_fun hSw r.1
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] at hr
      rw [hsplit r.1] at hr
      simp only [Matrix.mulVec, dotProduct, S22, Matrix.submatrix_apply, restEquiv, Sum.elim_inr]
      linarith [hr]
    have h1 := congrArg (S22⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS22_unit, Matrix.one_mulVec] at h1
  have hcond_formula := Matrix.gaussianCondCov_of_posDef hS22_pd
  have hc_entry (b c : Fin 2) : condCov2 b c =
      SigmaMat (restEquiv (Sum.inl b)) (restEquiv (Sum.inl c)) -
        (fun r : {k : Fin j.1 // k ≠ iLt} ↦ SigmaMat (restEquiv (Sum.inl b)) (eLt r.1)) ⬝ᵥ
          (S22⁻¹ *ᵥ fun r : {k : Fin j.1 // k ≠ iLt} ↦
            SigmaMat (eLt r.1) (restEquiv (Sum.inl c))) := by
    rw [show condCov2 = (SigmaMat.submatrix restEquiv restEquiv).gaussianCondCov from rfl,
      hcond_formula]
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, restEquiv, Sum.elim_inl, Sum.elim_inr,
      Matrix.mul_apply, dotProduct, Matrix.mulVec, S22, Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc00 := hc_entry 0 0
  have hc01 := hc_entry 0 1
  simp only [restEquiv, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one] at hc00 hc01
  have hsum_i := congr_fun hSw iLt
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] at hsum_i
  rw [hsplit iLt, show eLt iLt = i from rfl] at hsum_i
  have hsub_dot : (fun r : {k : Fin j.1 // k ≠ iLt} ↦ SigmaMat i (eLt r.1)) ⬝ᵥ
      (fun r ↦ w r.1) =
      (fun r : {k : Fin j.1 // k ≠ iLt} ↦ SigmaMat i (eLt r.1)) ⬝ᵥ
        (S22⁻¹ *ᵥ fun r ↦ SigmaMat (eLt r.1) j) -
      w iLt * ((fun r : {k : Fin j.1 // k ≠ iLt} ↦ SigmaMat i (eLt r.1)) ⬝ᵥ
        (S22⁻¹ *ᵥ fun r ↦ SigmaMat (eLt r.1) i)) := by
    rw [hw_rest, show (fun r : {k : Fin j.1 // k ≠ iLt} ↦
        SigmaMat (eLt r.1) j - w iLt * SigmaMat (eLt r.1) i) =
      (fun r ↦ SigmaMat (eLt r.1) j) - w iLt • (fun r ↦ SigmaMat (eLt r.1) i) from rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hrow_i : condCov2 0 0 * w iLt = condCov2 0 1 := by
    have hsi : SigmaMat i i * w iLt +
        (fun r : {k : Fin j.1 // k ≠ iLt} ↦ SigmaMat i (eLt r.1)) ⬝ᵥ (fun r ↦ w r.1) =
        SigmaMat i j := hsum_i
    rw [hsub_dot] at hsi; rw [hc00, hc01]; linarith
  have hsigned : -U i j / U j j = condCov2 0 1 / condCov2 0 0 := by
    rw [show -U i j / U j j = w iLt by simp [w, eLt, iLt], eq_div_iff hcond_00_pos.ne']
    linarith [hrow_i]
  refine ⟨hreg, hsigned, ?_⟩
  rw [show |U i j / U j j| = |-U i j / U j j| by rw [neg_div, abs_neg], hsigned,
    abs_div, abs_of_pos hcond_00_pos]

end PrecisionCholesky

/-! ## 3. Maximin Ordering `P`, Lengthscales `l_j`, and `5×5` / `3×3` Grid Example -/

section MaximinOrdering

/-- Unconditional maximin ordering (`Eq. (4.2)`, `eqn:maximum-ordering`). -/
def IsMaximinOrdering {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin M → E) (P : Equiv.Perm (Fin M)) : Prop :=
  ∀ j : Fin M, 0 < j.1 →
    ∀ k : Fin M, (∀ i : Fin M, i < j → P i ≠ k) →
      ∃ i₀ : Fin M, i₀ < j ∧
        ∀ i : Fin M, i < j → dist (x k) (x (P i₀)) ≤ dist (x (P j)) (x (P i))

theorem isMaximinOrdering_def {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin M → E) (P : Equiv.Perm (Fin M)) :
    IsMaximinOrdering x P ↔
      ∀ j : Fin M, 0 < j.1 → ∀ k : Fin M, (∀ i : Fin M, i < j → P i ≠ k) →
        ∃ i₀ : Fin M, i₀ < j ∧
          ∀ i : Fin M, i < j → dist (x k) (x (P i₀)) ≤ dist (x (P j)) (x (P i)) := by
  unfold IsMaximinOrdering; rfl

/-- Maximin lengthscale `l_j` at rank `j : Fin M` (`Eq. (4.3)`, `eqn:lengths`). -/
def maximinLength {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin M → E) (P : Equiv.Perm (Fin M)) (j : Fin M) : ℝ≥0∞ :=
  if j.1 = 0 then ⊤ else ⨅ i : {i : Fin M // i < j}, ENNReal.ofReal (dist (x (P j)) (x (P i.1)))
theorem maximinLength_def {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin M → E) (P : Equiv.Perm (Fin M)) (j : Fin M) :
    maximinLength x P j = if j.1 = 0 then ⊤
      else ⨅ i : {i : Fin M // i < j}, ENNReal.ofReal (dist (x (P j)) (x (P i.1))) := by
  unfold maximinLength; rfl
@[simp] theorem maximinLength_zero {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin (M + 1) → E) (P : Equiv.Perm (Fin (M + 1))) :
    maximinLength x P 0 = ⊤ := by simp [maximinLength_def]
theorem maximinLength_of_pos {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin M → E) (P : Equiv.Perm (Fin M)) {j : Fin M} (hj : 0 < j.1) :
    maximinLength x P j =
      ⨅ i : {i : Fin M // i < j}, ENNReal.ofReal (dist (x (P j)) (x (P i.1))) := by
  simp [maximinLength_def, hj.ne']

theorem maximinLength_pos {E : Type*} [MetricSpace E] {M : ℕ}
    {x : Fin M → E} (hx : Function.Injective x) (P : Equiv.Perm (Fin M)) (j : Fin M) :
    0 < maximinLength x P j := by
  by_cases hj : j.1 = 0
  · simp [maximinLength_def, hj]
  · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj
    rw [maximinLength_of_pos x P hj_pos]
    have : Nonempty {i : Fin M // i < j} := ⟨⟨⟨0, Nat.lt_trans hj_pos j.isLt⟩, hj_pos⟩⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i : {i : Fin M // i < j} ↦
      ENNReal.ofReal (dist (x (P j)) (x (P i.1)))
    have hpos : 0 < ENNReal.ofReal (dist (x (P j)) (x (P i₀.1))) := by
      rw [ENNReal.ofReal_pos, dist_pos]
      exact fun h ↦ i₀.2.ne (P.injective (hx h)).symm
    exact lt_of_lt_of_le hpos (le_iInf hi₀)

theorem maximinLength_ne_top {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin M → E) (P : Equiv.Perm (Fin M)) {j : Fin M} (hj : 0 < j.1) :
    maximinLength x P j ≠ ⊤ := by
  rw [maximinLength_of_pos x P hj]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ ⟨⟨0, Nat.lt_trans hj j.isLt⟩, hj⟩)

private lemma isMaximinOrdering_of_sq_norm {M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin 2))
    (P : Equiv.Perm (Fin M))
    (hsq : ∀ j : Fin M, 0 < j.1 → ∀ k : Fin M, (∀ i : Fin M, i < j → P i ≠ k) →
      ∃ i₀ : Fin M, i₀ < j ∧ ∀ i : Fin M, i < j →
        (x k 0 - x (P i₀) 0) ^ 2 + (x k 1 - x (P i₀) 1) ^ 2 ≤
          (x (P j) 0 - x (P i) 0) ^ 2 + (x (P j) 1 - x (P i) 1) ^ 2) :
    IsMaximinOrdering x P := by
  intro j hj k hk
  obtain ⟨i₀, hi₀_lt, hi₀_le⟩ := hsq j hj k hk
  refine ⟨i₀, hi₀_lt, fun i hi ↦ ?_⟩
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  exact Real.sqrt_le_sqrt (by simpa [Fin.sum_univ_two, Real.dist_eq, sq_abs] using hi₀_le i hi)

/-- 0-based coordinates on the `5 × 5` uniform grid on `[0, 1]^2` (`Example 4.1`, `fig:grid`). -/
def grid5x5Node (idx : Fin 25) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((idx.1 % 5 : ℕ) : ℝ) / 4, ((idx.1 / 5 : ℕ) : ℝ) / 4]

/-- Maximin ordering `P` on `Fin 25` (`fig:grid`, left). -/
def grid5x5OrderVec : Fin 25 → Fin 25 :=
  ![0, 24, 4, 20, 12, 2, 10, 14, 22, 6, 8, 16, 18, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23]

/-- 0-based coordinates on the `3 × 3` interior grid on `{1/4, 1/2, 3/4}^2` (`fig:grid`). -/
def grid3x3Node (idx : Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(((idx.1 % 3 : ℕ) + 1 : ℕ) : ℝ) / 4, (((idx.1 / 3 : ℕ) + 1 : ℕ) : ℝ) / 4]

/-- Maximin ordering `Q` on `Fin 9` (`fig:grid`, right). -/
def grid3x3OrderVec : Fin 9 → Fin 9 := ![0, 8, 2, 6, 4, 1, 3, 5, 7]

/-- Maximin permutation on `Fin 25` realizing `grid5x5OrderVec` (`fig:grid`, left). -/
def grid5x5MaximinPerm : Equiv.Perm (Fin 25) :=
  ⟨grid5x5OrderVec,
   ![0, 13, 5, 14, 2, 15, 9, 16, 10, 17, 6, 18, 4, 19, 7, 20, 11, 21, 12, 22, 3, 23, 8, 24, 1],
   by decide, by decide⟩

/-- Maximin permutation on `Fin 9` realizing `grid3x3OrderVec` (`fig:grid`, right). -/
def grid3x3MaximinPerm : Equiv.Perm (Fin 9) :=
  ⟨grid3x3OrderVec, ![0, 5, 2, 6, 4, 7, 3, 8, 1], by decide, by decide⟩

private def grid5x5Int (idx : Fin 25) : ℤ × ℤ := ((idx.1 % 5 : ℕ), (idx.1 / 5 : ℕ))
private def grid3x3Int (idx : Fin 9) : ℤ × ℤ := ((idx.1 % 3 : ℕ) + 1, (idx.1 / 3 : ℕ) + 1)

theorem grid5x5_isMaximinOrdering : IsMaximinOrdering grid5x5Node grid5x5MaximinPerm := by
  refine isMaximinOrdering_of_sq_norm grid5x5Node grid5x5MaximinPerm fun j hj k hk ↦ ?_
  have hdec : ∀ j : Fin 25, 0 < j.1 → ∀ k : Fin 25,
      (∀ i : Fin 25, i < j → grid5x5OrderVec i ≠ k) →
      ∃ i₀ : Fin 25, i₀ < j ∧ ∀ i : Fin 25, i < j →
        ((grid5x5Int k).1 - (grid5x5Int (grid5x5OrderVec i₀)).1) ^ 2 +
          ((grid5x5Int k).2 - (grid5x5Int (grid5x5OrderVec i₀)).2) ^ 2 ≤
        ((grid5x5Int (grid5x5OrderVec j)).1 - (grid5x5Int (grid5x5OrderVec i)).1) ^ 2 +
          ((grid5x5Int (grid5x5OrderVec j)).2 -
            (grid5x5Int (grid5x5OrderVec i)).2) ^ 2 := by decide
  obtain ⟨i₀, hi₀, hle⟩ := hdec j hj k hk
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  have hsq (a b : Fin 25) :
      (grid5x5Node a 0 - grid5x5Node b 0) ^ 2 + (grid5x5Node a 1 - grid5x5Node b 1) ^ 2 =
        ((((grid5x5Int a).1 - (grid5x5Int b).1) ^ 2 +
          ((grid5x5Int a).2 - (grid5x5Int b).2) ^ 2 : ℤ) : ℝ) / 16 := by
    have ha0 : grid5x5Node a 0 = ((a.1 % 5 : ℕ) : ℝ) / 4 := rfl
    have ha1 : grid5x5Node a 1 = ((a.1 / 5 : ℕ) : ℝ) / 4 := rfl
    have hb0 : grid5x5Node b 0 = ((b.1 % 5 : ℕ) : ℝ) / 4 := rfl
    have hb1 : grid5x5Node b 1 = ((b.1 / 5 : ℕ) : ℝ) / 4 := rfl
    simp only [ha0, ha1, hb0, hb1, grid5x5Int, Int.cast_add, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast]; ring
  rw [hsq, hsq]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hle i hi)) (by norm_num)

theorem grid3x3_isMaximinOrdering : IsMaximinOrdering grid3x3Node grid3x3MaximinPerm := by
  refine isMaximinOrdering_of_sq_norm grid3x3Node grid3x3MaximinPerm fun j hj k hk ↦ ?_
  have hdec : ∀ j : Fin 9, 0 < j.1 → ∀ k : Fin 9,
      (∀ i : Fin 9, i < j → grid3x3OrderVec i ≠ k) →
      ∃ i₀ : Fin 9, i₀ < j ∧ ∀ i : Fin 9, i < j →
        ((grid3x3Int k).1 - (grid3x3Int (grid3x3OrderVec i₀)).1) ^ 2 +
          ((grid3x3Int k).2 - (grid3x3Int (grid3x3OrderVec i₀)).2) ^ 2 ≤
        ((grid3x3Int (grid3x3OrderVec j)).1 - (grid3x3Int (grid3x3OrderVec i)).1) ^ 2 +
          ((grid3x3Int (grid3x3OrderVec j)).2 -
            (grid3x3Int (grid3x3OrderVec i)).2) ^ 2 := by decide
  obtain ⟨i₀, hi₀, hle⟩ := hdec j hj k hk
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  have hsq (a b : Fin 9) :
      (grid3x3Node a 0 - grid3x3Node b 0) ^ 2 + (grid3x3Node a 1 - grid3x3Node b 1) ^ 2 =
        ((((grid3x3Int a).1 - (grid3x3Int b).1) ^ 2 +
          ((grid3x3Int a).2 - (grid3x3Int b).2) ^ 2 : ℤ) : ℝ) / 16 := by
    have ha0 : grid3x3Node a 0 = (((a.1 % 3 : ℕ) + 1 : ℕ) : ℝ) / 4 := rfl
    have ha1 : grid3x3Node a 1 = (((a.1 / 3 : ℕ) + 1 : ℕ) : ℝ) / 4 := rfl
    have hb0 : grid3x3Node b 0 = (((b.1 % 3 : ℕ) + 1 : ℕ) : ℝ) / 4 := rfl
    have hb1 : grid3x3Node b 1 = (((b.1 / 3 : ℕ) + 1 : ℕ) : ℝ) / 4 := rfl
    simp only [ha0, ha1, hb0, hb1, grid3x3Int, Int.cast_add, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]; ring
  rw [hsq, hsq]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hle i hi)) (by norm_num)

end MaximinOrdering

/-! ## 4. Sparsity Pattern `S_ρ` and KL-Optimal Sparse Cholesky Factor (`Eqs. (4.4)–(4.5)`) -/

section SparseCholeskyKL

/-- Sparsity pattern `S_ρ = {(i, j) | i ≤ j ∧ dist(x_{P(i)}, x_{P(j)}) ≤ ρ * l_j}` (`Eq. (4.4)`). -/
def sparsityPattern {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin M → E) (P : Equiv.Perm (Fin M)) (ρ : ℝ) : Set (Fin M × Fin M) :=
  {p | p.1 ≤ p.2 ∧
    ENNReal.ofReal (dist (x (P p.1)) (x (P p.2))) ≤ ENNReal.ofReal ρ * maximinLength x P p.2}

theorem mem_sparsityPattern_iff {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin M → E) (P : Equiv.Perm (Fin M)) (ρ : ℝ) {i j : Fin M} :
    (i, j) ∈ sparsityPattern x P ρ ↔
      i ≤ j ∧
        ENNReal.ofReal (dist (x (P i)) (x (P j))) ≤ ENNReal.ofReal ρ * maximinLength x P j := by
  unfold sparsityPattern; rfl

theorem diag_mem_sparsityPattern {E : Type*} [PseudoMetricSpace E] {M : ℕ}
    (x : Fin M → E) (P : Equiv.Perm (Fin M)) (ρ : ℝ) (j : Fin M) :
    (j, j) ∈ sparsityPattern x P ρ := by simp [sparsityPattern]

/-- Set `SparseUpperTriangular S` of upper-triangular matrices vanishing outside `S`. -/
def SparseUpperTriangular {M : ℕ} (S : Set (Fin M × Fin M)) : Set (Matrix (Fin M) (Fin M) ℝ) :=
  {U | U.IsUpperTriangular ∧ ∀ i j, (i, j) ∉ S → U i j = 0}

theorem mem_sparseUpperTriangular_iff {M : ℕ} {S : Set (Fin M × Fin M)}
    {U : Matrix (Fin M) (Fin M) ℝ} :
    U ∈ SparseUpperTriangular S ↔ U.IsUpperTriangular ∧ ∀ i j, (i, j) ∉ S → U i j = 0 := by
  unfold SparseUpperTriangular; rfl

/-- Active row-index finset `ℐ_j = {i : Fin M | i ≤ j ∧ (i, j) ∈ S}` for column `j`. -/
def activeColFinset {M : ℕ} (S : Set (Fin M × Fin M)) (j : Fin M) : Finset (Fin M) :=
  @Finset.filter (Fin M) (fun i ↦ i ≤ j ∧ (i, j) ∈ S) (Classical.decPred _) Finset.univ

theorem mem_activeColFinset_iff {M : ℕ} {S : Set (Fin M × Fin M)} {j i : Fin M} :
    i ∈ activeColFinset S j ↔ i ≤ j ∧ (i, j) ∈ S := by simp [activeColFinset]

theorem self_mem_activeColFinset {M : ℕ} {S : Set (Fin M × Fin M)}
    (hdiag : ∀ j, (j, j) ∈ S) (j : Fin M) : j ∈ activeColFinset S j :=
  mem_activeColFinset_iff.mpr ⟨le_rfl, hdiag j⟩

/-- Closed-form sparse Cholesky factor `U_ρ` (`Eq. (4.5)`, `GP_VAR_0923.tex:1193-1199`). -/
def sparseCholeskyFactor {M : ℕ} (SigmaMat : Matrix (Fin M) (Fin M) ℝ)
    (S : Set (Fin M × Fin M)) (hdiag : ∀ j, (j, j) ∈ S) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if hi : i ∈ activeColFinset S j then
      let Ij := activeColFinset S j
      let SigmaJ : Matrix {a // a ∈ Ij} {a // a ∈ Ij} ℝ :=
        SigmaMat.submatrix Subtype.val Subtype.val
      let jTop : {a // a ∈ Ij} := ⟨j, self_mem_activeColFinset hdiag j⟩
      let v : {a // a ∈ Ij} → ℝ := SigmaJ⁻¹ *ᵥ Pi.single jTop 1
      v ⟨i, hi⟩ / Real.sqrt (Pi.single jTop 1 ⬝ᵥ v)
    else 0

theorem sparseCholeskyFactor_apply_of_notMem {M : ℕ} (SigmaMat : Matrix (Fin M) (Fin M) ℝ)
    (S : Set (Fin M × Fin M)) (hdiag : ∀ j, (j, j) ∈ S) {i j : Fin M}
    (hi : i ∉ activeColFinset S j) :
    sparseCholeskyFactor SigmaMat S hdiag i j = 0 := by simp [sparseCholeskyFactor, hi]

theorem sparseCholeskyFactor_apply_of_mem {M : ℕ} (SigmaMat : Matrix (Fin M) (Fin M) ℝ)
    (S : Set (Fin M × Fin M)) (hdiag : ∀ j, (j, j) ∈ S) {i j : Fin M}
    (hi : i ∈ activeColFinset S j) :
    let Ij := activeColFinset S j
    let SigmaJ : Matrix {a // a ∈ Ij} {a // a ∈ Ij} ℝ := SigmaMat.submatrix Subtype.val Subtype.val
    let jTop : {a // a ∈ Ij} := ⟨j, self_mem_activeColFinset hdiag j⟩
    let v : {a // a ∈ Ij} → ℝ := SigmaJ⁻¹ *ᵥ Pi.single jTop 1
    sparseCholeskyFactor SigmaMat S hdiag i j = v ⟨i, hi⟩ / Real.sqrt (Pi.single jTop 1 ⬝ᵥ v) := by
  simp [sparseCholeskyFactor, hi]

theorem sparseCholeskyFactor_mem_sparseUpperTriangular {M : ℕ}
    (SigmaMat : Matrix (Fin M) (Fin M) ℝ) (S : Set (Fin M × Fin M)) (hdiag : ∀ j, (j, j) ∈ S) :
    sparseCholeskyFactor SigmaMat S hdiag ∈ SparseUpperTriangular S := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · exact sparseCholeskyFactor_apply_of_notMem SigmaMat S hdiag
      fun hm ↦ not_le_of_gt (show j < i from hij) (mem_activeColFinset_iff.mp hm).1
  · exact sparseCholeskyFactor_apply_of_notMem SigmaMat S hdiag
      fun hm ↦ hij (mem_activeColFinset_iff.mp hm).2

theorem sparseCholeskyFactor_diag_pos {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) (S : Set (Fin M × Fin M)) (hdiag : ∀ j, (j, j) ∈ S) (j : Fin M) :
    0 < sparseCholeskyFactor SigmaMat S hdiag j j := by
  have hj := self_mem_activeColFinset hdiag j
  rw [sparseCholeskyFactor_apply_of_mem SigmaMat S hdiag hj]
  let Ij := activeColFinset S j
  let SigmaJ : Matrix {a // a ∈ Ij} {a // a ∈ Ij} ℝ := SigmaMat.submatrix Subtype.val Subtype.val
  let jTop : {a // a ∈ Ij} := ⟨j, hj⟩
  have hSigmaJ : SigmaJ.PosDef := hSigma.submatrix Subtype.val_injective
  have hv_pos : 0 < (SigmaJ⁻¹ *ᵥ Pi.single jTop 1) jTop := by
    rw [Matrix.mulVec_single_one]; exact hSigmaJ.inv.diag_pos
  have hdot : Pi.single jTop (1 : ℝ) ⬝ᵥ (SigmaJ⁻¹ *ᵥ Pi.single jTop 1) =
      (SigmaJ⁻¹ *ᵥ Pi.single jTop 1) jTop := by rw [single_dotProduct, one_mul]
  rw [hdot]; exact div_pos hv_pos (Real.sqrt_pos.mpr hv_pos)

private lemma sparseCholeskyFactor_col_dotProduct {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) (S : Set (Fin M × Fin M)) (hdiag : ∀ j, (j, j) ∈ S)
    (j : Fin M) {u : Fin M → ℝ} (hu : ∀ i, i ∉ activeColFinset S j → u i = 0) :
    u ⬝ᵥ (SigmaMat *ᵥ (fun i ↦ sparseCholeskyFactor SigmaMat S hdiag i j)) =
      u j / sparseCholeskyFactor SigmaMat S hdiag j j := by
  let Ij := activeColFinset S j
  let SigmaJ : Matrix {a // a ∈ Ij} {a // a ∈ Ij} ℝ := SigmaMat.submatrix Subtype.val Subtype.val
  let jTop : {a // a ∈ Ij} := ⟨j, self_mem_activeColFinset hdiag j⟩
  let v : {a // a ∈ Ij} → ℝ := SigmaJ⁻¹ *ᵥ Pi.single jTop 1
  have hSigmaJ : SigmaJ.PosDef := hSigma.submatrix Subtype.val_injective
  have hdet_j : IsUnit SigmaJ.det := (Matrix.isUnit_iff_isUnit_det _).mp hSigmaJ.isUnit
  have hv_pos : 0 < v jTop := by
    have heq : v jTop = SigmaJ⁻¹ jTop jTop := by simp [v]
    rw [heq]; exact hSigmaJ.inv.diag_pos
  have hdot_v : Pi.single jTop (1 : ℝ) ⬝ᵥ v = v jTop := by rw [single_dotProduct, one_mul]
  have hU_jj : sparseCholeskyFactor SigmaMat S hdiag j j = Real.sqrt (v jTop) := by
    rw [sparseCholeskyFactor_apply_of_mem SigmaMat S hdiag (self_mem_activeColFinset hdiag j),
      hdot_v]
    have hsq := Real.mul_self_sqrt hv_pos.le
    have hne : Real.sqrt (v jTop) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    field_simp [hne]; linarith
  have hSigmaJ_v : SigmaJ *ᵥ v = Pi.single jTop 1 := by
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_j, Matrix.one_mulVec]
  have hcollapse : u ⬝ᵥ (SigmaMat *ᵥ (fun i ↦ sparseCholeskyFactor SigmaMat S hdiag i j)) =
      (fun a : {a // a ∈ Ij} ↦ u a.1) ⬝ᵥ
        (SigmaJ *ᵥ (fun b : {b // b ∈ Ij} ↦ sparseCholeskyFactor SigmaMat S hdiag b.1 j)) := by
    simp only [dotProduct, Matrix.mulVec, SigmaJ, Matrix.submatrix_apply]
    rw [← Finset.sum_sdiff (Finset.subset_univ Ij)]
    have h0 : (∑ i ∈ Finset.univ \ Ij,
        u i * ∑ k : Fin M, SigmaMat i k * sparseCholeskyFactor SigmaMat S hdiag k j) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hu i (Finset.mem_sdiff.mp hi).2, zero_mul]
    rw [h0, zero_add]
    change ∑ i ∈ Ij, _ = ∑ a ∈ Ij.attach, u a.1 * ∑ b ∈ Ij.attach, _
    rw [← Finset.sum_attach Ij]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (u i.1 * ·) ?_
    rw [← Finset.sum_sdiff (Finset.subset_univ Ij)]
    have h1 : (∑ k ∈ Finset.univ \ Ij,
        SigmaMat i.1 k * sparseCholeskyFactor SigmaMat S hdiag k j) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [sparseCholeskyFactor_apply_of_notMem SigmaMat S hdiag (Finset.mem_sdiff.mp hk).2,
          mul_zero]
    rw [h1, zero_add, ← Finset.sum_attach Ij]
  rw [hcollapse, show (fun b : {b // b ∈ Ij} ↦ sparseCholeskyFactor SigmaMat S hdiag b.1 j) =
      (Real.sqrt (v jTop))⁻¹ • v from funext fun b ↦ by
      rw [sparseCholeskyFactor_apply_of_mem SigmaMat S hdiag b.2, hdot_v, Pi.smul_apply,
        smul_eq_mul, inv_mul_eq_div],
    Matrix.mulVec_smul, hSigmaJ_v, dotProduct_smul, smul_eq_mul, ← hU_jj,
    dotProduct_single, mul_one, inv_mul_eq_div]

private lemma trace_sparseUpperTriangular_decomp {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) (S : Set (Fin M × Fin M)) (hdiag : ∀ j, (j, j) ∈ S)
    {U : Matrix (Fin M) (Fin M) ℝ} (hU : U ∈ SparseUpperTriangular S) :
    let Ustar := sparseCholeskyFactor SigmaMat S hdiag
    (SigmaMat * (U * Uᵀ)).trace =
      ∑ j : Fin M, ((U j j / Ustar j j) ^ 2 +
        (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j) ⬝ᵥ
          (SigmaMat *ᵥ (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j))) := by
  intro Ustar
  have hsymm : SigmaMatᵀ = SigmaMat := isHermitian_transpose_eq hSigma.isHermitian
  have htr : (SigmaMat * (U * Uᵀ)).trace =
      ∑ j : Fin M, (fun i ↦ U i j) ⬝ᵥ (SigmaMat *ᵥ (fun i ↦ U i j)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [htr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let c := U j j / Ustar j j
  let u : Fin M → ℝ := fun i ↦ U i j
  let ustar : Fin M → ℝ := fun i ↦ Ustar i j
  have hsupp_u : ∀ i, i ∉ activeColFinset S j → u i = 0 := fun i hi ↦ by
    rw [mem_activeColFinset_iff, not_and_or] at hi
    rcases hi with hij | hiS
    · exact hU.1 (lt_of_not_ge hij)
    · exact hU.2 i j hiS
  have hdot_u : u ⬝ᵥ (SigmaMat *ᵥ ustar) = c :=
    sparseCholeskyFactor_col_dotProduct hSigma S hdiag j hsupp_u
  have hdot_star : ustar ⬝ᵥ (SigmaMat *ᵥ ustar) = 1 := by
    rw [sparseCholeskyFactor_col_dotProduct hSigma S hdiag j
      (fun i hi ↦ sparseCholeskyFactor_apply_of_notMem SigmaMat S hdiag hi),
      div_self (sparseCholeskyFactor_diag_pos hSigma S hdiag j).ne']
  have hcross : ustar ⬝ᵥ (SigmaMat *ᵥ u) = u ⬝ᵥ (SigmaMat *ᵥ ustar) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, dotProduct_comm]
  have hexpand : (fun i ↦ u i - c * ustar i) ⬝ᵥ (SigmaMat *ᵥ fun i ↦ u i - c * ustar i) =
      u ⬝ᵥ (SigmaMat *ᵥ u) - 2 * c * (u ⬝ᵥ (SigmaMat *ᵥ ustar)) +
        c ^ 2 * (ustar ⬝ᵥ (SigmaMat *ᵥ ustar)) := by
    rw [show (fun i ↦ u i - c * ustar i) = u - c • ustar from rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]; ring
  rw [hexpand, hdot_u, hdot_star]
  change u ⬝ᵥ (SigmaMat *ᵥ u) = c ^ 2 + (u ⬝ᵥ (SigmaMat *ᵥ u) - 2 * c * c + c ^ 2 * 1); ring

/-- **KL Divergence Optimality of the Sparse Cholesky Factor (`Eqs. (4.4)–(4.5)`)**. -/
theorem sparseCholeskyFactor_klDiv_le_and_eq_iff {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) (S : Set (Fin M × Fin M)) (hdiag : ∀ j, (j, j) ∈ S)
    {U : Matrix (Fin M) (Fin M) ℝ} (hU_mem : U ∈ SparseUpperTriangular S)
    (hU_pos : ∀ j, 0 < U j j) :
    let Ustar := sparseCholeskyFactor SigmaMat S hdiag
    InformationTheory.klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) SigmaMat)
        (multivariateGaussian 0 (Ustar * Ustarᵀ)⁻¹) ≤
      InformationTheory.klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) SigmaMat)
        (multivariateGaussian 0 (U * Uᵀ)⁻¹) ∧
    (InformationTheory.klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) SigmaMat)
        (multivariateGaussian 0 (Ustar * Ustarᵀ)⁻¹) =
      InformationTheory.klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) SigmaMat)
        (multivariateGaussian 0 (U * Uᵀ)⁻¹) ↔ U = Ustar) := by
  intro Ustar
  have hPD (W : Matrix (Fin M) (Fin M) ℝ) (hWt : W.IsUpperTriangular) (hWp : ∀ j, 0 < W j j) :
      (W * Wᵀ)⁻¹.PosDef ∧ (W * Wᵀ).det = (∏ j, W j j) ^ 2 := by
    have hdetW : W.det = ∏ j, W j j := Matrix.det_of_isUpperTriangular hWt
    have hW_unit : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr
      (isUnit_iff_ne_zero.mpr (hdetW ▸ Finset.prod_pos fun j _ ↦ hWp j).ne')
    have hWW : (W * Wᵀ).PosDef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.mul_conjTranspose_self W (Matrix.vecMul_injective_iff_isUnit.mpr hW_unit)
    exact ⟨hWW.inv, by rw [Matrix.det_mul, Matrix.det_transpose, hdetW, sq]⟩
  have hS_pos := sparseCholeskyFactor_diag_pos hSigma S hdiag
  obtain ⟨hP_star, hdet_star⟩ :=
    hPD Ustar (sparseCholeskyFactor_mem_sparseUpperTriangular SigmaMat S hdiag).1 hS_pos
  obtain ⟨hP_U, hdet_U⟩ := hPD U hU_mem.1 hU_pos
  have hP_star_inv : ((Ustar * Ustarᵀ)⁻¹)⁻¹ = Ustar * Ustarᵀ :=
    Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.posDef_inv_iff.mp hP_star).isUnit)
  have hP_U_inv : ((U * Uᵀ)⁻¹)⁻¹ = U * Uᵀ :=
    Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.posDef_inv_iff.mp hP_U).isUnit)
  have hKL_star : InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) SigmaMat)
        (multivariateGaussian 0 (Ustar * Ustarᵀ)⁻¹) =
      ENNReal.ofReal (2⁻¹ * (Real.log ((Ustar * Ustarᵀ)⁻¹.det / SigmaMat.det) - (M : ℝ) +
        ((Ustar * Ustarᵀ) * SigmaMat).trace)) := by
    rw [InformationTheory.klDiv_multivariateGaussian_same_mean 0 hSigma hP_star, hP_star_inv,
      Fintype.card_fin]
  have hKL_U : InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) SigmaMat)
        (multivariateGaussian 0 (U * Uᵀ)⁻¹) =
      ENNReal.ofReal (2⁻¹ * (Real.log ((U * Uᵀ)⁻¹.det / SigmaMat.det) - (M : ℝ) +
        ((U * Uᵀ) * SigmaMat).trace)) := by
    rw [InformationTheory.klDiv_multivariateGaussian_same_mean 0 hSigma hP_U, hP_U_inv,
      Fintype.card_fin]
  have hstar_tr : ((Ustar * Ustarᵀ) * SigmaMat).trace = M := by
    rw [Matrix.trace_mul_comm, trace_sparseUpperTriangular_decomp hSigma S hdiag
      (sparseCholeskyFactor_mem_sparseUpperTriangular SigmaMat S hdiag)]
    simp [fun j : Fin M ↦ div_self (hS_pos j).ne']
  have hU_tr : ((U * Uᵀ) * SigmaMat).trace =
      ∑ j : Fin M, ((U j j / Ustar j j) ^ 2 +
        (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j) ⬝ᵥ
          (SigmaMat *ᵥ (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j))) := by
    rw [Matrix.trace_mul_comm]; exact trace_sparseUpperTriangular_decomp hSigma S hdiag hU_mem
  have hlog_diff : Real.log ((U * Uᵀ)⁻¹.det / SigmaMat.det) -
      Real.log ((Ustar * Ustarᵀ)⁻¹.det / SigmaMat.det) =
      - ∑ j : Fin M, Real.log ((U j j / Ustar j j) ^ 2) := by
    have hlog_prod (W : Matrix (Fin M) (Fin M) ℝ) (hW : ∀ j, 0 < W j j) :
        Real.log ((∏ j : Fin M, W j j) ^ 2) = ∑ j : Fin M, Real.log ((W j j) ^ 2) := by
      rw [Real.log_pow, Nat.cast_ofNat, Real.log_prod fun j _ ↦ (hW j).ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.log_pow, Nat.cast_ofNat]
    have hdet_inv (W : Matrix (Fin M) (Fin M) ℝ) (hW : (W * Wᵀ)⁻¹.PosDef) :
        (W * Wᵀ)⁻¹.det = ((W * Wᵀ).det)⁻¹ := by
      have hWW := Matrix.posDef_inv_iff.mp hW
      exact eq_inv_of_mul_eq_one_left (by
        rw [← Matrix.det_mul,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hWW.isUnit),
          Matrix.det_one])
    rw [hdet_inv U hP_U, hdet_inv Ustar hP_star,
      Real.log_div (inv_pos.mpr (Matrix.posDef_inv_iff.mp hP_U).det_pos).ne' hSigma.det_pos.ne',
      Real.log_div (inv_pos.mpr (Matrix.posDef_inv_iff.mp hP_star).det_pos).ne' hSigma.det_pos.ne',
      Real.log_inv, Real.log_inv, hdet_U, hdet_star, hlog_prod U hU_pos, hlog_prod Ustar hS_pos,
      sub_sub_sub_cancel_right, neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [div_pow, Real.log_div (sq_pos_of_pos (hU_pos j)).ne' (sq_pos_of_pos (hS_pos j)).ne']; ring
  let g_term (j : Fin M) : ℝ :=
    ((U j j / Ustar j j) ^ 2 - 1 - Real.log ((U j j / Ustar j j) ^ 2)) +
      (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j) ⬝ᵥ
        (SigmaMat *ᵥ (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j))
  have hg_nonneg (j : Fin M) : 0 ≤ g_term j := by
    have hlog := Real.log_le_sub_one_of_pos (sq_pos_of_pos (div_pos (hU_pos j) (hS_pos j)))
    have hquad : 0 ≤ (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j) ⬝ᵥ
        (SigmaMat *ᵥ (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j)) := by
      simpa [star_trivial] using hSigma.posSemidef.dotProduct_mulVec_nonneg _
    dsimp only [g_term]; linarith
  have hdiff_real :
      2⁻¹ * (Real.log ((U * Uᵀ)⁻¹.det / SigmaMat.det) - (M : ℝ) + ((U * Uᵀ) * SigmaMat).trace) -
        2⁻¹ * (Real.log ((Ustar * Ustarᵀ)⁻¹.det / SigmaMat.det) - (M : ℝ) +
          ((Ustar * Ustarᵀ) * SigmaMat).trace) =
      2⁻¹ * ∑ j : Fin M, g_term j := by
    rw [hstar_tr, hU_tr, ← mul_sub]; congr 1
    have hM_sum : (M : ℝ) = ∑ _j : Fin M, (1 : ℝ) := by simp
    have hrew : Real.log ((U * Uᵀ)⁻¹.det / SigmaMat.det) - (M : ℝ) +
          ∑ j : Fin M, ((U j j / Ustar j j) ^ 2 +
            (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j) ⬝ᵥ
              (SigmaMat *ᵥ (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j))) -
          (Real.log ((Ustar * Ustarᵀ)⁻¹.det / SigmaMat.det) - (M : ℝ) + (M : ℝ)) =
        (Real.log ((U * Uᵀ)⁻¹.det / SigmaMat.det) -
            Real.log ((Ustar * Ustarᵀ)⁻¹.det / SigmaMat.det)) +
          ((∑ j : Fin M, ((U j j / Ustar j j) ^ 2 +
            (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j) ⬝ᵥ
              (SigmaMat *ᵥ (fun i ↦ U i j - (U j j / Ustar j j) * Ustar i j)))) - (M : ℝ)) := by
      ring
    rw [hrew, hlog_diff, hM_sum, ← Finset.sum_sub_distrib, add_comm, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g_term]; ring
  have hstar_nonneg : 0 ≤ 2⁻¹ * (Real.log ((Ustar * Ustarᵀ)⁻¹.det / SigmaMat.det) - (M : ℝ) +
      ((Ustar * Ustarᵀ) * SigmaMat).trace) := by
    have htr := InformationTheory.toReal_klDiv_multivariateGaussian_same_mean
      (0 : EuclideanSpace ℝ (Fin M)) hSigma hP_star
    rw [hP_star_inv, Fintype.card_fin] at htr; rw [← htr]; exact ENNReal.toReal_nonneg
  have hle_real : 2⁻¹ * (Real.log ((Ustar * Ustarᵀ)⁻¹.det / SigmaMat.det) - (M : ℝ) +
        ((Ustar * Ustarᵀ) * SigmaMat).trace) ≤
      2⁻¹ * (Real.log ((U * Uᵀ)⁻¹.det / SigmaMat.det) - (M : ℝ) +
        ((U * Uᵀ) * SigmaMat).trace) := by
    linarith [hdiff_real, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hg_nonneg j)]
  rw [hKL_star, hKL_U]
  refine ⟨ENNReal.ofReal_le_ofReal hle_real, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  have heq_r := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal hstar_nonneg,
    ENNReal.toReal_ofReal (le_trans hstar_nonneg hle_real)] at heq_r
  have hsum0 : ∑ j : Fin M, g_term j = 0 := by linarith [hdiff_real]
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hg_nonneg k).mp hsum0
  ext i j
  have hg := hj0 j (Finset.mem_univ j)
  dsimp only [g_term] at hg
  have hr : 0 < (U j j / Ustar j j) ^ 2 := sq_pos_of_pos (div_pos (hU_pos j) (hS_pos j))
  have h1_nn : 0 ≤ (U j j / Ustar j j) ^ 2 - 1 - Real.log ((U j j / Ustar j j) ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos hr]
  have h2_nn : 0 ≤ (fun a ↦ U a j - (U j j / Ustar j j) * Ustar a j) ⬝ᵥ
      (SigmaMat *ᵥ (fun a ↦ U a j - (U j j / Ustar j j) * Ustar a j)) := by
    simpa [star_trivial] using hSigma.posSemidef.dotProduct_mulVec_nonneg _
  have hsq1 : (U j j / Ustar j j) ^ 2 = 1 := by
    by_contra hne; linarith [Real.log_lt_sub_one_of_pos hr hne]
  have hratio : U j j / Ustar j j = 1 :=
    (sq_eq_one_iff.mp hsq1).resolve_right (by have h := div_pos (hU_pos j) (hS_pos j); linarith)
  have hdiff0 : (fun a ↦ U a j - (U j j / Ustar j j) * Ustar a j) = 0 := by
    by_contra hne
    have hpos : 0 < (fun a ↦ U a j - (U j j / Ustar j j) * Ustar a j) ⬝ᵥ
        (SigmaMat *ᵥ (fun a ↦ U a j - (U j j / Ustar j j) * Ustar a j)) := by
      simpa [star_trivial] using hSigma.dotProduct_mulVec_pos hne
    linarith
  have hi := congr_fun hdiff0 i
  simp only [Pi.zero_apply, hratio, one_mul] at hi
  exact sub_eq_zero.mp hi

end SparseCholeskyKL

/-! ## 5. Reordered Representer, Sparse Solver, and Repaired `Theorem 4.1` (`Eqs. (4.6)–(4.9)`) -/

section SparseSolverAndKernelH

/-- Permutation-matrix reordering identity (`Eq. (4.6)`, `eqn:u-phi`). -/
theorem optimalRecoveryRepresenter_comp_perm {U ι : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype ι] [DecidableEq ι]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φ : ι → StrongDual ℝ U)
    (P : Equiv.Perm ι) (z : ι → ℝ) :
    optimalRecoveryRepresenter KOp (φ ∘ P) (z ∘ P) = optimalRecoveryRepresenter KOp φ z := by
  let e : ι ≃ ι := P
  have hG : obsGramMatrix KOp (φ ∘ P) = (obsGramMatrix KOp φ).submatrix e e := by
    ext i j; simp [obsGramMatrix_apply, e]
  have hinv : (obsGramMatrix KOp (φ ∘ P))⁻¹ = (obsGramMatrix KOp φ)⁻¹.submatrix e e := by
    rw [hG]; exact Matrix.inv_submatrix_equiv (obsGramMatrix KOp φ) e e
  have hvec : (obsGramMatrix KOp (φ ∘ P))⁻¹ *ᵥ (z ∘ P) = ((obsGramMatrix KOp φ)⁻¹ *ᵥ z) ∘ P := by
    ext i; rw [hinv]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, e]
    exact e.sum_comp fun j ↦ (obsGramMatrix KOp φ)⁻¹ (P i) j * z j
  rw [optimalRecoveryRepresenter_def, optimalRecoveryRepresenter_def, hvec]
  exact e.sum_comp fun j ↦ ((obsGramMatrix KOp φ)⁻¹ *ᵥ z) j • KOp (φ j)

theorem eval_optimalRecoveryRepresenter_comp_perm {U ι : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype ι] [DecidableEq ι]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φ : ι → StrongDual ℝ U)
    (P : Equiv.Perm ι) (z : ι → ℝ) (u_eval : StrongDual ℝ U) :
    obsEvalVec KOp (φ ∘ P) u_eval ⬝ᵥ ((obsGramMatrix KOp (φ ∘ P))⁻¹ *ᵥ (z ∘ P)) =
      u_eval (optimalRecoveryRepresenter KOp φ z) := by
  rw [← eval_optimalRecoveryRepresenter, optimalRecoveryRepresenter_comp_perm]

theorem variationalRecoveryAnsatz_comp_perm {U : Type*} {MΩ Mb : ℕ}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φΩ : Fin MΩ → StrongDual ℝ U)
    (φb : Fin Mb → StrongDual ℝ U) (P : Equiv.Perm (Fin MΩ ⊕ Fin Mb)) (z : Fin MΩ → ℝ) :
    optimalRecoveryRepresenter KOp ((Sum.elim φΩ φb) ∘ P) ((Sum.elim z 0) ∘ P) =
      variationalRecoveryAnsatz KOp φΩ φb z := by
  rw [variationalRecoveryAnsatz_apply]
  exact optimalRecoveryRepresenter_comp_perm KOp (Sum.elim φΩ φb) P (Sum.elim z 0)

/-- Sensitivity gradients under permutation reordering (`Eq. (4.7)`, `eqn:u-grad-phi`). -/
theorem sensitivity_grad_comp_perm {d MΩ Mb : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CoeFun U fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ]
    (hadd : ∀ u v : U, ∀ x, (u + v) x = u x + v x)
    (hsmul : ∀ (c : ℝ) (u : U) x, (c • u) x = c * u x)
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φΩ : Fin MΩ → StrongDual ℝ U)
    (φb : Fin Mb → StrongDual ℝ U) (P : Equiv.Perm (Fin MΩ ⊕ Fin Mb))
    {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ cardinalBasis KOp φΩ φb k y) x)
    (z : Fin MΩ → ℝ) (k : Fin MΩ) (j : Fin d) :
    let uReord : (Fin MΩ → ℝ) → U := fun w ↦
      optimalRecoveryRepresenter KOp ((Sum.elim φΩ φb) ∘ P) ((Sum.elim w 0) ∘ P)
    fderiv ℝ (fun w ↦ uReord w x) z (Pi.single k 1) = uReord (Pi.single k 1) x ∧
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ uReord w y) x (EuclideanSpace.single j 1)) z
          (Pi.single k 1) =
        fderiv ℝ (fun y ↦ uReord (Pi.single k 1) y) x (EuclideanSpace.single j 1) := by
  intro uReord
  have hreord : ∀ w, uReord w = variationalRecoveryAnsatz KOp φΩ φb w :=
    fun w ↦ variationalRecoveryAnsatz_comp_perm KOp φΩ φb P w
  simpa only [hreord] using
    ⟨(hasFDerivAt_variationalRecoveryAnsatz_eval hadd hsmul KOp φΩ φb x z).2.2 k,
     (hasFDerivAt_fderiv_variationalRecoveryAnsatz_eval hadd hsmul KOp φΩ φb hdiff j z).2.2 k⟩

/-- Sparse optimal recovery ansatz `u_{M,ρ}^z` (`Eq. (4.8)`, `eqn:u_approx`). -/
def sparseVariationalRecoveryAnsatz {U : Type*} {MΩ Mb : ℕ}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φΩ : Fin MΩ → StrongDual ℝ U)
    (φb : Fin Mb → StrongDual ℝ U) (P : Equiv.Perm (Fin (MΩ + Mb)))
    (UMat : Matrix (Fin (MΩ + Mb)) (Fin (MΩ + Mb)) ℝ) (z : Fin MΩ → ℝ) : U :=
  let φ : Fin (MΩ + Mb) → StrongDual ℝ U := (Sum.elim φΩ φb) ∘ finSumFinEquiv.symm
  let y : Fin (MΩ + Mb) → ℝ := (Sum.elim z 0) ∘ finSumFinEquiv.symm
  ∑ j, ((UMat * UMatᵀ) *ᵥ (y ∘ P)) j • KOp (φ (P j))

theorem sparseVariationalRecoveryAnsatz_def {U : Type*} {MΩ Mb : ℕ}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φΩ : Fin MΩ → StrongDual ℝ U)
    (φb : Fin Mb → StrongDual ℝ U) (P : Equiv.Perm (Fin (MΩ + Mb)))
    (UMat : Matrix (Fin (MΩ + Mb)) (Fin (MΩ + Mb)) ℝ) (z : Fin MΩ → ℝ) :
    sparseVariationalRecoveryAnsatz KOp φΩ φb P UMat z =
      let φ := (Sum.elim φΩ φb) ∘ finSumFinEquiv.symm
      let y := (Sum.elim z 0) ∘ finSumFinEquiv.symm
      ∑ j, ((UMat * UMatᵀ) *ᵥ (y ∘ P)) j • KOp (φ (P j)) := by
  unfold sparseVariationalRecoveryAnsatz; rfl

/-- Sparse reduced variational objective `I_{M,ρ}(z) := J(u_{M,ρ}^z)` (`Algorithm 2`). -/
def sparseReducedVariationalObj {U : Type*} {MΩ Mb : ℕ}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φΩ : Fin MΩ → StrongDual ℝ U)
    (φb : Fin Mb → StrongDual ℝ U) (P : Equiv.Perm (Fin (MΩ + Mb)))
    (UMat : Matrix (Fin (MΩ + Mb)) (Fin (MΩ + Mb)) ℝ) (J : U → ℝ) (z : Fin MΩ → ℝ) : ℝ :=
  J (sparseVariationalRecoveryAnsatz KOp φΩ φb P UMat z)

theorem sparseCholeskyFactor_full_mul_transpose {M : ℕ} {SigmaMat : Matrix (Fin M) (Fin M) ℝ}
    (hSigma : SigmaMat.PosDef) :
    let S : Set (Fin M × Fin M) := {p | p.1 ≤ p.2}
    let Ustar := sparseCholeskyFactor SigmaMat S (fun j ↦ show (j, j).1 ≤ (j, j).2 from le_rfl)
    Ustar * Ustarᵀ = SigmaMat⁻¹ := by
  intro S Ustar
  let Uexact := upperCholeskyOfInv hSigma
  have hex_mem : Uexact ∈ SparseUpperTriangular S :=
    ⟨upperCholeskyOfInv_isUpperTriangular hSigma, fun _ _ hij ↦
      (upperCholeskyOfInv_isUpperTriangular hSigma) (lt_of_not_ge hij)⟩
  have hopt := sparseCholeskyFactor_klDiv_le_and_eq_iff hSigma S
    (fun j ↦ show (j, j).1 ≤ (j, j).2 from le_rfl) hex_mem (upperCholeskyOfInv_diag_pos hSigma)
  have hex_inv : (Uexact * Uexactᵀ)⁻¹ = SigmaMat := by
    rw [← upperCholeskyOfInv_mul_transpose hSigma]
    exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSigma.isUnit)
  have hkl0 : InformationTheory.klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) SigmaMat)
      (multivariateGaussian 0 (Uexact * Uexactᵀ)⁻¹) = 0 := by
    rw [hex_inv, InformationTheory.klDiv_self]
  have h1 := hopt.1; rw [hkl0, le_zero_iff] at h1
  have heqU : Uexact = Ustar := hopt.2.mp (h1.trans hkl0.symm)
  rw [← heqU, ← upperCholeskyOfInv_mul_transpose hSigma]

theorem sparseVariationalRecoveryAnsatz_eq_variationalRecoveryAnsatz_of_full {U : Type*}
    {MΩ Mb : ℕ} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (KOp : StrongDual ℝ U ≃ₗ[ℝ] U) (φΩ : Fin MΩ → StrongDual ℝ U)
    (φb : Fin Mb → StrongDual ℝ U) (P : Equiv.Perm (Fin (MΩ + Mb)))
    (hG : (obsGramMatrix KOp (((Sum.elim φΩ φb) ∘ finSumFinEquiv.symm) ∘ P)).PosDef)
    (z : Fin MΩ → ℝ) :
    let SigmaP := obsGramMatrix KOp (((Sum.elim φΩ φb) ∘ finSumFinEquiv.symm) ∘ P)
    let Ufull := sparseCholeskyFactor SigmaP {p | p.1 ≤ p.2}
      (fun j ↦ show (j, j).1 ≤ (j, j).2 from le_rfl)
    sparseVariationalRecoveryAnsatz KOp φΩ φb P Ufull z =
      variationalRecoveryAnsatz KOp φΩ φb z := by
  intro SigmaP Ufull
  have hUU := sparseCholeskyFactor_full_mul_transpose hG
  rw [sparseVariationalRecoveryAnsatz_def, hUU]
  trans optimalRecoveryRepresenter KOp
    (((Sum.elim φΩ φb) ∘ finSumFinEquiv.symm) ∘ P)
    (((Sum.elim z 0) ∘ finSumFinEquiv.symm) ∘ P)
  · symm; exact optimalRecoveryRepresenter_def _ _ _
  rw [optimalRecoveryRepresenter_comp_perm KOp ((Sum.elim φΩ φb) ∘ finSumFinEquiv.symm) P]
  let φ0 := Sum.elim φΩ φb
  let y0 := Sum.elim z (0 : Fin Mb → ℝ)
  have hG0 : obsGramMatrix KOp (φ0 ∘ finSumFinEquiv.symm) =
      (obsGramMatrix KOp φ0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j; simp [obsGramMatrix_apply]
  have hinv0 : (obsGramMatrix KOp (φ0 ∘ finSumFinEquiv.symm))⁻¹ =
      (obsGramMatrix KOp φ0)⁻¹.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [hG0]; exact Matrix.inv_submatrix_equiv (obsGramMatrix KOp φ0) _ _
  have hvec0 :
      (obsGramMatrix KOp (φ0 ∘ finSumFinEquiv.symm))⁻¹ *ᵥ (y0 ∘ finSumFinEquiv.symm) =
        ((obsGramMatrix KOp φ0)⁻¹ *ᵥ y0) ∘ finSumFinEquiv.symm := by
    ext i; rw [hinv0]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact finSumFinEquiv.symm.sum_comp fun j ↦
      (obsGramMatrix KOp φ0)⁻¹ (finSumFinEquiv.symm i) j * y0 j
  rw [optimalRecoveryRepresenter_def, hvec0, variationalRecoveryAnsatz_apply,
    optimalRecoveryRepresenter_def]
  exact finSumFinEquiv.symm.sum_comp fun j ↦ ((obsGramMatrix KOp φ0)⁻¹ *ᵥ y0) j • KOp (φ0 j)

/-- One step of the sparse optimal recovery Newton solver (`Algorithm 2`). -/
def sparseNewtonStep {MΩ : ℕ} (gradIρ : (Fin MΩ → ℝ) → (Fin MΩ → ℝ))
    (hessIρ : (Fin MΩ → ℝ) → Matrix (Fin MΩ) (Fin MΩ) ℝ) (z : Fin MΩ → ℝ) : Fin MΩ → ℝ :=
  newtonStep gradIρ hessIρ z
theorem sparseNewtonStep_def {MΩ : ℕ} (gradIρ : (Fin MΩ → ℝ) → (Fin MΩ → ℝ))
    (hessIρ : (Fin MΩ → ℝ) → Matrix (Fin MΩ) (Fin MΩ) ℝ) (z : Fin MΩ → ℝ) :
    sparseNewtonStep gradIρ hessIρ z = z - (hessIρ z)⁻¹ *ᵥ gradIρ z := by
  rw [sparseNewtonStep, newtonStep_apply]
/-- One reordered Gauss–Newton step (`Eq. (4.9)`, `Algorithm 3`). -/
def precondNewtonStep {MΩ : ℕ} (Q : Equiv.Perm (Fin MΩ))
    (gradI : (Fin MΩ → ℝ) → (Fin MΩ → ℝ))
    (hessI : (Fin MΩ → ℝ) → Matrix (Fin MΩ) (Fin MΩ) ℝ) (z : Fin MΩ → ℝ) : Fin MΩ → ℝ :=
  z - (((hessI z).submatrix Q Q)⁻¹ *ᵥ ((gradI z) ∘ Q)) ∘ Q.symm
theorem precondNewtonStep_def {MΩ : ℕ} (Q : Equiv.Perm (Fin MΩ))
    (gradI : (Fin MΩ → ℝ) → (Fin MΩ → ℝ))
    (hessI : (Fin MΩ → ℝ) → Matrix (Fin MΩ) (Fin MΩ) ℝ) (z : Fin MΩ → ℝ) :
    precondNewtonStep Q gradI hessI z =
      z - (((hessI z).submatrix Q Q)⁻¹ *ᵥ ((gradI z) ∘ Q)) ∘ Q.symm := by
  unfold precondNewtonStep; rfl

theorem precondNewtonStep_eq_newtonStep {MΩ : ℕ} (Q : Equiv.Perm (Fin MΩ))
    (gradI : (Fin MΩ → ℝ) → (Fin MΩ → ℝ))
    (hessI : (Fin MΩ → ℝ) → Matrix (Fin MΩ) (Fin MΩ) ℝ) (z : Fin MΩ → ℝ) :
    precondNewtonStep Q gradI hessI z = newtonStep gradI hessI z := by
  simp only [precondNewtonStep_def, newtonStep_apply]; congr 1
  have hinv : ((hessI z).submatrix Q Q)⁻¹ = (hessI z)⁻¹.submatrix Q Q :=
    Matrix.inv_submatrix_equiv (hessI z) Q Q
  ext i; rw [Function.comp_apply, hinv]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
    Equiv.apply_symm_apply]
  exact Equiv.sum_comp (Q : Fin MΩ ≃ Fin MΩ) fun j ↦ (hessI z)⁻¹ i j * gradI z j

/-- Explicit integral Hessian matrix `H_{ij}(z) = ∂²_{z_i, z_j} I_M(z)` (`Eq. (3.6)`). -/
def reducedVariationalHessian {d MΩ : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (d2G : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) →
      ℝ × (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) →L[ℝ] ℝ)
    (ψ : Fin MΩ → EuclideanSpace ℝ (Fin d) → ℝ) (z : Fin MΩ → ℝ) :
    Matrix (Fin MΩ) (Fin MΩ) ℝ :=
  let uz := fun x ↦ ∑ k, z k * ψ k x
  let ξz := fun x j ↦ ∑ k, z k * fderiv ℝ (ψ k) x (EuclideanSpace.single j 1)
  Matrix.of fun i j ↦
    ∫ x in Ω, d2G x (uz x) (ξz x)
      (ψ i x, fun k ↦ fderiv ℝ (ψ i) x (EuclideanSpace.single k 1))
      (ψ j x, fun k ↦ fderiv ℝ (ψ j) x (EuclideanSpace.single k 1))

private lemma strongConvexOn_hessian_lower_bound {d : ℕ} {f : ℝ × (Fin d → ℝ) → ℝ}
    {df : ℝ × (Fin d → ℝ) → (ℝ × (Fin d → ℝ) →L[ℝ] ℝ)}
    {d2f : ℝ × (Fin d → ℝ) → (ℝ × (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) →L[ℝ] ℝ)}
    {m : ℝ} (hconv : StrongConvexOn Set.univ m f)
    (hdf : ∀ p, HasFDerivAt f (df p) p) (hd2f : ∀ p, HasFDerivAt df (d2f p) p)
    (p q : ℝ × (Fin d → ℝ)) :
    m * ‖q‖ ^ 2 ≤ d2f p q q := by
  let g : ℝ → ℝ := fun t ↦ f (p + t • q) - f p - t * df p q - (m / 2) * t ^ 2 * ‖q‖ ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hconv_add (t : ℝ) : 0 ≤ g t := by
    have hfirst := hconv.add_add_le_of_hasFDerivWithinAt
      (Set.mem_univ p) (Set.mem_univ (p + t • q)) (hdf p).hasFDerivWithinAt
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hfirst
    dsimp only [g]; linarith
  let g' : ℝ → ℝ := fun t ↦ df (p + t • q) q - df p q - m * t * ‖q‖ ^ 2
  have hg'_diff (t : ℝ) : HasDerivAt g (g' t) t := by
    have hpath : HasDerivAt (fun s : ℝ ↦ p + s • q) q t := by
      simpa using ((hasDerivAt_id t).smul_const q).const_add p
    have hf_t := ((hdf (p + t • q)).comp_hasDerivAt t hpath).sub_const (f p)
    have hlin_t : HasDerivAt (fun s : ℝ ↦ s * df p q) (df p q) t := by
      simpa using (hasDerivAt_id t).mul_const (df p q)
    have hq_t : HasDerivAt (fun s : ℝ ↦ (m / 2) * s ^ 2 * ‖q‖ ^ 2)
        ((m / 2) * (2 * t) * ‖q‖ ^ 2) t := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (m / 2)).mul_const (‖q‖ ^ 2)
    exact ((hf_t.sub hlin_t).sub hq_t).congr_deriv (by dsimp only [g']; ring)
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg''0 : HasDerivAt g' (d2f p q q - m * ‖q‖ ^ 2) 0 := by
    have hpath : HasDerivAt (fun s : ℝ ↦ p + s • q) q (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
    have hd_ev : HasDerivAt (fun s : ℝ ↦ df (p + s • q) q) (d2f p q q) 0 := by
      have hd2f0 : HasFDerivAt df (d2f p) (p + (0 : ℝ) • q) := by simpa using hd2f p
      have hclm := (hd2f0.comp_hasDerivAt (0 : ℝ) hpath).clm_apply (hasDerivAt_const (0 : ℝ) q)
      simpa using hclm
    have hlin : HasDerivAt (fun s : ℝ ↦ m * s * ‖q‖ ^ 2) (m * 1 * ‖q‖ ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul m).mul_const (‖q‖ ^ 2)
    exact ((hd_ev.sub_const _).sub hlin).congr_deriv (by ring)
  by_contra hlt; push Not at hlt
  have hgt_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), g' s < 0 := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hg''0).mono_left
      (nhdsWithin_mono 0 fun _ (h : _ ∈ Ioi (0 : ℝ)) ↦ (Set.mem_Ioi.mp h).ne')
    filter_upwards [hslope (Iio_mem_nhds (sub_neg.mpr hlt)), self_mem_nhdsWithin] with s hs hs_pos
    rw [mem_preimage, slope, hg'0, sub_zero, vsub_eq_sub, sub_zero, smul_eq_mul,
      mem_Iio, inv_mul_eq_div, div_lt_iff₀ hs_pos, zero_mul] at hs
    exact hs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hgt_neg)
  have hg_cont : ContinuousOn g (Icc 0 (δ / 2)) :=
    fun t _ ↦ (hg'_diff t).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (0 : ℝ) < δ / 2)
    hg_cont fun t _ ↦ hg'_diff t
  have hc_lt : g' c < 0 := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]; linarith [hc_mem.2]) hc_mem.1
  have hdiv_nonneg : 0 ≤ (g (δ / 2) - g 0) / (δ / 2 - 0) :=
    div_nonneg (by rw [hg0, sub_zero]; exact hconv_add (δ / 2)) (by linarith)
  linarith

theorem injective_interiorNodes_of_obsGramMatrix_posDef {d MΩ Mb : ℕ}
    {HSpace : Type*} [NormedAddCommGroup HSpace] [InnerProductSpace ℝ HSpace] [CompleteSpace HSpace]
    [RKHS ℝ HSpace (EuclideanSpace ℝ (Fin d)) ℝ]
    {xΩ : Fin MΩ → EuclideanSpace ℝ (Fin d)} {xb : Fin Mb → EuclideanSpace ℝ (Fin d)}
    (hG : (obsGramMatrix (rieszDualityOp HSpace)
      (fun k ↦ RKHS.eval HSpace (Sum.elim xΩ xb k))).PosDef) :
    Function.Injective xΩ := by
  intro i₁ i₂ heq; by_contra hne
  let v : Fin MΩ ⊕ Fin Mb → ℝ := Sum.elim (Pi.single i₁ 1 - Pi.single i₂ 1) 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h1 := congr_fun h0 (Sum.inl i₁); simp [v, hne] at h1
  have hmul : obsGramMatrix (rieszDualityOp HSpace)
      (fun k ↦ RKHS.eval HSpace (Sum.elim xΩ xb k)) *ᵥ v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr,
      mul_zero, Finset.sum_const_zero, add_zero, Pi.sub_apply, Pi.zero_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hps (j : Fin MΩ) : (∑ x : Fin MΩ, obsGramMatrix (rieszDualityOp HSpace)
        (fun k ↦ RKHS.eval HSpace ((xΩ ⊕ᵥ xb) k)) r (Sum.inl x) *
          Pi.single (M := fun _ ↦ ℝ) j 1 x) =
        obsGramMatrix (rieszDualityOp HSpace)
          (fun k ↦ RKHS.eval HSpace ((xΩ ⊕ᵥ xb) k)) r (Sum.inl j) := by
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hps i₁, hps i₂]; simp [obsGramMatrix_apply, heq]
  exact (hG.dotProduct_mulVec_pos hv_ne).ne' (by rw [hmul, dotProduct_zero])

theorem omega_measure_ne_zero_of_isOpen_nodes {d MΩ : ℕ} (hm : 0 < MΩ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {xΩ : Fin MΩ → EuclideanSpace ℝ (Fin d)} (hxΩ : ∀ i, xΩ i ∈ Ω) :
    volume.restrict Ω Set.univ ≠ 0 := by
  simpa [Measure.restrict_apply MeasurableSet.univ] using
    (hΩ_open.measure_pos volume ⟨xΩ ⟨0, hm⟩, hxΩ ⟨0, hm⟩⟩).ne'

/-- **Repaired Theorem 4.1 (`thm:kernel-H`, `GP_VAR_0923.tex:1351-1423`)**. -/
theorem reducedVariationalHessian_posDef_and_kernel {d MΩ Mb : ℕ}
    {HSpace : Type*} [NormedAddCommGroup HSpace] [InnerProductSpace ℝ HSpace] [CompleteSpace HSpace]
    [RKHS ℝ HSpace (EuclideanSpace ℝ (Fin d)) ℝ]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {G : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) → ℝ}
    {dG : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) → ℝ × (Fin d → ℝ) →L[ℝ] ℝ}
    {d2G : EuclideanSpace ℝ (Fin d) → ℝ → (Fin d → ℝ) →
      ℝ × (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) →L[ℝ] ℝ}
    {m : ℝ} (hm : 0 < m)
    (hconv : ∀ x ∈ Ω, StrongConvexOn Set.univ m (fun p : ℝ × (Fin d → ℝ) ↦ G x p.1 p.2))
    (hdG : ∀ x ∈ Ω, ∀ p, HasFDerivAt (fun q : ℝ × (Fin d → ℝ) ↦ G x q.1 q.2) (dG x p.1 p.2) p)
    (hd2G : ∀ x ∈ Ω, ∀ p, HasFDerivAt (fun q : ℝ × (Fin d → ℝ) ↦ dG x q.1 q.2) (d2G x p.1 p.2) p)
    (hd2G_symm : ∀ x ∈ Ω, ∀ (p : ℝ × (Fin d → ℝ)) q₁ q₂,
      d2G x p.1 p.2 q₁ q₂ = d2G x p.1 p.2 q₂ q₁)
    {xΩ : Fin MΩ → EuclideanSpace ℝ (Fin d)} {xb : Fin Mb → EuclideanSpace ℝ (Fin d)}
    (hxΩ : ∀ i, xΩ i ∈ Ω)
    (hG : (obsGramMatrix (rieszDualityOp HSpace)
      (fun k ↦ RKHS.eval HSpace (Sum.elim xΩ xb k))).PosDef)
    (hK_diff : ∀ k (x : EuclideanSpace ℝ (Fin d)),
      DifferentiableAt ℝ (fun y ↦ RKHS.kernel HSpace y (Sum.elim xΩ xb k) 1) x)
    (z : Fin MΩ → ℝ)
    (hint : ∀ i j : Fin MΩ, Integrable (fun x ↦
      let ψ := fun r y ↦ cardinalBasis (rieszDualityOp HSpace)
        (fun s ↦ RKHS.eval HSpace (xΩ s)) (fun s ↦ RKHS.eval HSpace (xb s)) r y
      let uz := fun y ↦ ∑ k, z k * ψ k y
      let ξz := fun y (r : Fin d) ↦ ∑ k, z k * fderiv ℝ (ψ k) y (EuclideanSpace.single r 1)
      d2G x (uz x) (ξz x)
        (ψ i x, fun r ↦ fderiv ℝ (ψ i) x (EuclideanSpace.single r 1))
        (ψ j x, fun r ↦ fderiv ℝ (ψ j) x (EuclideanSpace.single r 1)))
      (volume.restrict Ω)) :
    let ψ : Fin MΩ → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      cardinalBasis (rieszDualityOp HSpace)
        (fun r ↦ RKHS.eval HSpace (xΩ r)) (fun s ↦ RKHS.eval HSpace (xb s)) i x
    let HMat := reducedVariationalHessian Ω d2G ψ z
    HMat.PosDef ∧
      (Function.Injective z →
        let HFun : Set.range z → Set.range z → ℝ := fun a b ↦
          HMat (Classical.choose a.2) (Classical.choose b.2)
        (∀ a b, HFun a b = HFun b a) ∧ (Matrix.of HFun).PosDef) := by
  intro ψ HMat
  let φΩ := fun r : Fin MΩ ↦ RKHS.eval HSpace (xΩ r)
  let φb := fun s : Fin Mb ↦ RKHS.eval HSpace (xb s)
  have hψ_cont : ∀ i : Fin MΩ, Continuous (ψ i) := fun i ↦
    Differentiable.continuous (𝕜 := ℝ) fun x ↦ by
      rw [show ψ i = fun y ↦ variationalRecoveryAnsatz (rieszDualityOp HSpace) φΩ φb
          (Pi.single i 1) y from funext fun y ↦
            congrArg (fun v : HSpace ↦ v y) (cardinalBasis_apply _ _ _ i)]
      simp_rw [variationalRecoveryAnsatz_apply, optimalRecoveryRepresenter_def]
      have hfn : (fun y ↦ (∑ k : Fin MΩ ⊕ Fin Mb,
          ((obsGramMatrix (rieszDualityOp HSpace) (Sum.elim φΩ φb))⁻¹ *ᵥ
            Sum.elim (Pi.single i 1) 0) k •
          rieszDualityOp HSpace (Sum.elim φΩ φb k)) y) =
          ∑ k : Fin MΩ ⊕ Fin Mb,
            ((obsGramMatrix (rieszDualityOp HSpace) (Sum.elim φΩ φb))⁻¹ *ᵥ
              Sum.elim (Pi.single i 1) 0) k •
            (fun y ↦ RKHS.kernel HSpace y (Sum.elim xΩ xb k) 1) := by
        ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hksym (a b : EuclideanSpace ℝ (Fin d)) :
            RKHS.kernel HSpace a b 1 = RKHS.kernel HSpace b a 1 := by
          have hk (p q : EuclideanSpace ℝ (Fin d)) :
              ⟪RKHS.kerFun HSpace p 1, RKHS.kerFun HSpace q 1⟫_ℝ = RKHS.kernel HSpace p q 1 := by
            rw [RKHS.kerFun_inner, ← RKHS.kerFun_apply]; simp
          rw [← hk a b, ← hk b a, real_inner_comm]
        rw [← RKHS.eval_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, rkhs_eval_rieszDualityOp]
        cases k <;> dsimp only [φΩ, φb, Sum.elim_inl, Sum.elim_inr] <;>
          rw [RKHS.eval_apply, RKHS.kerFun_apply, hksym]
      rw [hfn]; exact DifferentiableAt.sum fun k _ ↦ (hK_diff k x).const_smul _
  have hH_symm : HMat.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, HMat, reducedVariationalHessian,
      Matrix.of_apply]
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hΩ_open.measurableSet] with x hx
    exact hd2G_symm x hx
      (∑ k, z k * ψ k x, fun r ↦ ∑ k, z k * fderiv ℝ (ψ k) x (EuclideanSpace.single r 1)) _ _
  have hH_pos : HMat.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_symm fun y hy ↦ ?_
    let uz := fun x ↦ ∑ k, z k * ψ k x
    let ξz := fun x j ↦ ∑ k, z k * fderiv ℝ (ψ k) x (EuclideanSpace.single j 1)
    let q (x : EuclideanSpace ℝ (Fin d)) : ℝ × (Fin d → ℝ) :=
      (∑ i, y i * ψ i x, fun r ↦ ∑ i, y i * fderiv ℝ (ψ i) x (EuclideanSpace.single r 1))
    have heq_sum : (fun x ↦ d2G x (uz x) (ξz x) (q x) (q x)) =
        fun x ↦ ∑ i, ∑ j, (y i * y j) * d2G x (uz x) (ξz x)
          (ψ i x, fun r ↦ fderiv ℝ (ψ i) x (EuclideanSpace.single r 1))
          (ψ j x, fun r ↦ fderiv ℝ (ψ j) x (EuclideanSpace.single r 1)) := by
      ext x
      let p_i (i : Fin MΩ) : ℝ × (Fin d → ℝ) :=
        (ψ i x, fun r ↦ fderiv ℝ (ψ i) x (EuclideanSpace.single r 1))
      have hq_sum : q x = ∑ i : Fin MΩ, y i • p_i i :=
        Prod.ext (by dsimp only [q, p_i]; rw [Prod.fst_sum]; rfl)
          (by ext r; dsimp only [q, p_i]; rw [Prod.snd_sum, Finset.sum_apply]; rfl)
      rw [hq_sum, map_sum]
      trans ∑ j, ∑ i, (y i * y j) * d2G x (uz x) (ξz x) (p_i i) (p_i j)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
      · exact Finset.sum_comm
    have hint_comb : Integrable (fun x ↦ d2G x (uz x) (ξz x) (q x) (q x)) (volume.restrict Ω) := by
      rw [heq_sum]
      exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul (y i * y j)
    have hquad_eq : star y ⬝ᵥ (HMat *ᵥ y) = ∫ x in Ω, d2G x (uz x) (ξz x) (q x) (q x) := by
      rw [heq_sum, MeasureTheory.integral_finsetSum _ fun i _ ↦
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul (y i * y j)]
      simp only [dotProduct, Matrix.mulVec, HMat, reducedVariationalHessian, Matrix.of_apply,
        star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint i j).const_mul (y i * y j)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
    rw [hquad_eq]
    have hq_lb : ∀ x ∈ Ω, m * ‖q x‖ ^ 2 ≤ d2G x (uz x) (ξz x) (q x) (q x) := fun x hx ↦
      strongConvexOn_hessian_lower_bound (hconv x hx) (hdG x hx) (hd2G x hx) (uz x, ξz x) (q x)
    have hnonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ d2G x (uz x) (ξz x) (q x) (q x) := by
      filter_upwards [MeasureTheory.ae_restrict_mem hΩ_open.measurableSet] with x hx
      exact le_trans (mul_nonneg hm.le (sq_nonneg _)) (hq_lb x hx)
    by_contra hle0; push Not at hle0
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint_comb).mp
      (le_antisymm hle0 (integral_nonneg_of_ae hnonneg))
    have hnorm_ae0 : (fun x ↦ (q x).1) =ᵐ[volume.restrict Ω] 0 := by
      filter_upwards [hae0, MeasureTheory.ae_restrict_mem hΩ_open.measurableSet] with x hx0 hxΩ_mem
      have hm_le0 : m * ‖q x‖ ^ 2 ≤ 0 := by
        simpa only [Pi.zero_apply] using (hq_lb x hxΩ_mem).trans_eq hx0
      have hq0 : q x = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hm_le0 hm)
          (sq_nonneg _)))
      exact congrArg Prod.fst hq0
    have hcont_q1 : Continuous (fun x ↦ (q x).1) := by
      dsimp only [q]
      suffices ∀ s : Finset (Fin MΩ), Continuous (fun x ↦ ∑ i ∈ s, y i * ψ i x) from this _
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert k s hk ih =>
          rw [show (fun x ↦ ∑ i ∈ insert k s, y i * ψ i x) =
            fun x ↦ y k * ψ k x + ∑ i ∈ s, y i * ψ i x from funext fun _ ↦ Finset.sum_insert hk]
          exact (continuous_const.mul (hψ_cont k)).add ih
    have hEq_Ω : EqOn (fun x ↦ (q x).1) 0 Ω :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hnorm_ae0 hΩ_open hcont_q1.continuousOn
        continuousOn_const
    have hy0 : y = 0 := by
      ext i; have hxi := hEq_Ω (hxΩ i)
      simp only [q, Pi.zero_apply] at hxi
      have hval (k : Fin MΩ) : ψ k (xΩ i) = if k = i then 1 else 0 := by
        simp only [ψ, cardinalBasis_apply, variationalRecoveryAnsatz_apply]
        rw [← RKHS.eval_apply]
        have hc := optimalRecoveryRepresenter_constraint hG (Sum.elim (Pi.single k 1) 0) (Sum.inl i)
        have hφ : (fun m ↦ RKHS.eval HSpace ((xΩ ⊕ᵥ xb) m)) = φΩ ⊕ᵥ φb := by
          ext (a | b) <;> rfl
        rw [hφ] at hc; simpa [φΩ, Pi.single_apply, eq_comm] using hc
      simp only [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        at hxi
      exact hxi
    exact hy hy0
  refine ⟨hH_pos, fun _ ↦ ⟨fun a b ↦ ?_, ?_⟩⟩
  · simpa [Matrix.conjTranspose_apply, star_trivial] using
      congr_fun (congr_fun hH_pos.isHermitian (Classical.choose b.2)) (Classical.choose a.2)
  · exact hH_pos.submatrix fun a b hab ↦ Subtype.ext ((Classical.choose_spec a.2).symm.trans
      ((congrArg z hab).trans (Classical.choose_spec b.2)))

end SparseSolverAndKernelH

end

end Papers.arxiv_2609_30049
