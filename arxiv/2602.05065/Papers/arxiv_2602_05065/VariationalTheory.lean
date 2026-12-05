module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05065.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Variational Theory of Weighted Layer Trace Sums for Deep Linear Networks

This module formalizes the matrix-analytic and variational foundations for the sharpness and
fluctuation analysis in Xu, Beneventano, Chuang, and Ziyin, *Does SGD Seek Flatness or
Sharpness? An Exactly Solvable Model* (`arXiv:2602.05065v1`), under standard Lean axioms:

- SVD and PSD matrix square root bridges (`nuclearNorm_of_svd_right`, `sqrt_mul_transpose_of_svd`).
- The Frobenius–nuclear norm inequality `‖A B‖_* ≤ ‖A‖_F ‖B‖_F` and its exact equality
  characterization (`nuclearNorm_mul_le_frobenius_mul`, `frobenius_mul_eq_nuclearNorm_iff`).
- A unified variational lower bound, exact equality characterization, and explicit achieving
  construction for the weighted layer trace sum (`weightedTraceSum_ge`, `weightedTraceSum_eq_iff`,
  `balancedWeights_achieves_min`).
- Boundary transformation identities connecting `weightedTraceSum` to `linearNetSharpness` and
  `linearNetFluctuation`, together with positive-definite square-root inverse lemmas
  (`posDef_sqrt_mul_inv`, `posDef_sqrt_inv_mul`, `posDef_sqrt_inv_mul_sqrt_inv`).

## Source correspondence

- `main.tex` (arXiv:2602.05065v1):
  variational ingredients for Lemma 3 (`main.tex:673-762`), Lemma 4 (`main.tex:829-844`),
  and Theorem 1 (`main.tex:623-670`).
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix
open scoped MatrixOrder

/-! ### Section 1: Frobenius trace, PSD square root, and SVD bridges -/

lemma trace_transpose_mul_self_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).trace = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

lemma trace_transpose_mul_self_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ (Aᵀ * A).trace := by
  rw [trace_transpose_mul_self_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma trace_transpose_mul_self_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).trace = 0 ↔ A = 0 := by
  rw [trace_transpose_mul_self_eq_sum]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
    (Finset.mem_univ j))

private lemma trace_mul_transpose_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).trace = (Aᵀ * A).trace := Matrix.trace_mul_comm A Aᵀ

private lemma posSemidef_mul_transpose_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (M * Mᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose M

private lemma trace_proj_residual {m p r : ℕ} {L : Matrix (Fin m) (Fin r) ℝ} (hL : Lᵀ * L = 1)
    (A : Matrix (Fin m) (Fin p) ℝ) :
    ((A - L * (Lᵀ * A))ᵀ * (A - L * (Lᵀ * A))).trace =
      (Aᵀ * A).trace - ((Lᵀ * A)ᵀ * (Lᵀ * A)).trace := by
  have hmul : (A - L * (Lᵀ * A))ᵀ * (A - L * (Lᵀ * A)) = Aᵀ * A - (Lᵀ * A)ᵀ * (Lᵀ * A) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have h1 : Aᵀ * (L * (Lᵀ * (L * (Lᵀ * A)))) = Aᵀ * (L * (Lᵀ * A)) := by
      rw [← Matrix.mul_assoc Lᵀ L, hL, Matrix.one_mul]
    rw [h1]; abel
  rw [hmul, Matrix.trace_sub]

private lemma trace_transpose_mul_le_of_orthonormal_left {m p r : ℕ}
    {L : Matrix (Fin m) (Fin r) ℝ} (hL : Lᵀ * L = 1) (A : Matrix (Fin m) (Fin p) ℝ) :
    ((Lᵀ * A)ᵀ * (Lᵀ * A)).trace ≤ (Aᵀ * A).trace := by
  linarith [trace_transpose_mul_self_nonneg (A - L * (Lᵀ * A)), trace_proj_residual hL A]

private lemma trace_transpose_mul_eq_iff_of_orthonormal_left {m p r : ℕ}
    {L : Matrix (Fin m) (Fin r) ℝ} (hL : Lᵀ * L = 1) (A : Matrix (Fin m) (Fin p) ℝ) :
    ((Lᵀ * A)ᵀ * (Lᵀ * A)).trace = (Aᵀ * A).trace ↔ A = L * (Lᵀ * A) := by
  have hE := trace_proj_residual hL A
  constructor
  · intro h
    exact sub_eq_zero.mp ((trace_transpose_mul_self_eq_zero_iff _).mp (by linarith))
  · intro h
    have h0 : ((A - L * (Lᵀ * A))ᵀ * (A - L * (Lᵀ * A))).trace = 0 := by
      rw [sub_eq_zero.mpr h]; simp
    linarith

private lemma trace_mul_transpose_le_of_orthonormal_right {p n r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (hR : R * Rᵀ = 1) (B : Matrix (Fin p) (Fin n) ℝ) :
    ((B * Rᵀ)ᵀ * (B * Rᵀ)).trace ≤ (Bᵀ * B).trace := by
  have h := trace_transpose_mul_le_of_orthonormal_left (by simpa using hR : (Rᵀ)ᵀ * Rᵀ = 1) Bᵀ
  rw [Matrix.trace_mul_comm]
  simpa [Matrix.transpose_mul, trace_mul_transpose_self] using h

private lemma trace_mul_transpose_eq_iff_of_orthonormal_right {p n r : ℕ}
    {R : Matrix (Fin r) (Fin n) ℝ} (hR : R * Rᵀ = 1) (B : Matrix (Fin p) (Fin n) ℝ) :
    ((B * Rᵀ)ᵀ * (B * Rᵀ)).trace = (Bᵀ * B).trace ↔ B = B * Rᵀ * R := by
  have h := trace_transpose_mul_eq_iff_of_orthonormal_left (by simpa using hR : (Rᵀ)ᵀ * Rᵀ = 1) Bᵀ
  rw [show (((Rᵀ)ᵀ * Bᵀ)ᵀ * ((Rᵀ)ᵀ * Bᵀ)).trace = ((B * Rᵀ)ᵀ * (B * Rᵀ)).trace by
      rw [show (Rᵀ)ᵀ * Bᵀ = (B * Rᵀ)ᵀ by simp [Matrix.transpose_mul], Matrix.transpose_transpose,
        trace_mul_transpose_self],
    show ((Bᵀ)ᵀ * Bᵀ).trace = (Bᵀ * B).trace by
      rw [Matrix.transpose_transpose, trace_mul_transpose_self]] at h
  rw [h]
  constructor <;>
    (intro hB; simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg transpose hB)

private lemma trace_cs_expand {p r : ℕ} (X Y : Matrix (Fin p) (Fin r) ℝ) :
    let a := Real.sqrt (Xᵀ * X).trace
    let b := Real.sqrt (Yᵀ * Y).trace
    ((b • X - a • Y)ᵀ * (b • X - a • Y)).trace = 2 * a * b * (a * b - (Xᵀ * Y).trace) := by
  intro a b
  have ha2 : a ^ 2 = (Xᵀ * X).trace := Real.sq_sqrt (trace_transpose_mul_self_nonneg X)
  have hb2 : b ^ 2 = (Yᵀ * Y).trace := Real.sq_sqrt (trace_transpose_mul_self_nonneg Y)
  have hsym : (Yᵀ * X).trace = (Xᵀ * Y).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    hsym, ← ha2, ← hb2]; ring

private lemma trace_transpose_mul_le_sqrt_mul_sqrt {p r : ℕ} (X Y : Matrix (Fin p) (Fin r) ℝ) :
    (Xᵀ * Y).trace ≤ Real.sqrt (Xᵀ * X).trace * Real.sqrt (Yᵀ * Y).trace := by
  set a := Real.sqrt (Xᵀ * X).trace; set b := Real.sqrt (Yᵀ * Y).trace
  by_cases ha0 : a = 0
  · have hX : X = 0 := (trace_transpose_mul_self_eq_zero_iff X).mp
      (by nlinarith [Real.sq_sqrt (trace_transpose_mul_self_nonneg X)])
    subst hX
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · by_cases hb0 : b = 0
    · have hY : Y = 0 := (trace_transpose_mul_self_eq_zero_iff Y).mp
        (by nlinarith [Real.sq_sqrt (trace_transpose_mul_self_nonneg Y)])
      subst hY
      simp only [Matrix.mul_zero, Matrix.trace_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hap : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
      have hnn := trace_transpose_mul_self_nonneg (b • X - a • Y)
      rw [trace_cs_expand X Y] at hnn; nlinarith [mul_pos hap hbp]

private lemma trace_transpose_mul_eq_sqrt_mul_sqrt_imp {p r : ℕ}
    {X Y : Matrix (Fin p) (Fin r) ℝ} (hpos : 0 < (Xᵀ * Y).trace)
    (heq : (Xᵀ * Y).trace = Real.sqrt (Xᵀ * X).trace * Real.sqrt (Yᵀ * Y).trace) :
    ∃ c : ℝ, 0 < c ∧ Y = c • X := by
  set a := Real.sqrt (Xᵀ * X).trace; set b := Real.sqrt (Yᵀ * Y).trace
  have hap : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) fun h ↦ by
    rw [← h, zero_mul] at heq; linarith
  have hbp : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) fun h ↦ by
    rw [← h, mul_zero] at heq; linarith
  have htr : ((b • X - a • Y)ᵀ * (b • X - a • Y)).trace = 0 := by
    rw [trace_cs_expand X Y, heq, sub_self, mul_zero]
  have hba : a • Y = b • X :=
    (sub_eq_zero.mp ((trace_transpose_mul_self_eq_zero_iff _).mp htr)).symm
  refine ⟨b / a, div_pos hbp hap, ?_⟩
  have hinv := congrArg (fun M ↦ a⁻¹ • M) hba
  simp only [smul_smul, inv_mul_cancel₀ hap.ne', one_smul] at hinv
  rw [hinv, div_eq_inv_mul]

private lemma diagonal_sqrt_mul_self {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) =
      Matrix.diagonal σ := by
  rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hσ i)

lemma trace_svd_left_factor {m p r : ℕ} {L : Matrix (Fin m) (Fin r) ℝ}
    {U : Matrix (Fin p) (Fin r) ℝ} {σ : Fin r → ℝ} {c : ℝ} (hc : 0 < c)
    (hL : Lᵀ * L = 1) (hU : Uᵀ * U = 1) (hσ : ∀ i, 0 ≤ σ i) :
    ((c ^ (-(1 / 2 : ℝ)) • (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ))ᵀ *
      (c ^ (-(1 / 2 : ℝ)) • (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ))).trace =
      c⁻¹ * ∑ i : Fin r, σ i := by
  have hpow : c ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) = c⁻¹ := by
    rw [← Real.rpow_add hc]; norm_num [Real.rpow_neg_one]
  have hmat : (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ)ᵀ *
      (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ) = U * Matrix.diagonal σ * Uᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᵀ L, hL, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      diagonal_sqrt_mul_self hσ]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpow,
    Matrix.trace_smul, smul_eq_mul, hmat]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.trace_diagonal]

lemma trace_svd_right_factor {p n r : ℕ} {U : Matrix (Fin p) (Fin r) ℝ}
    {R : Matrix (Fin r) (Fin n) ℝ} {σ : Fin r → ℝ} {c : ℝ} (hc : 0 < c)
    (hU : Uᵀ * U = 1) (hR : R * Rᵀ = 1) (hσ : ∀ i, 0 ≤ σ i) :
    ((c ^ (1 / 2 : ℝ) • (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R))ᵀ *
      (c ^ (1 / 2 : ℝ) • (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R))).trace =
      c * ∑ i : Fin r, σ i := by
  have hpow : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by rw [← Real.rpow_add hc]; norm_num
  have hmat : (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R)ᵀ *
      (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R) = Rᵀ * Matrix.diagonal σ * R := by
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      diagonal_sqrt_mul_self hσ]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpow,
    Matrix.trace_smul, smul_eq_mul, hmat]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul, Matrix.trace_diagonal]

private lemma rpow_triple_mul {s cL cR : ℝ} (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    (s ^ a₁ * cL ^ b₁ * cR ^ c₁) * (s ^ a₂ * cL ^ b₂ * cR ^ c₂) =
      s ^ (a₁ + a₂) * cL ^ (b₁ + b₂) * cR ^ (c₁ + c₂) := by
  rw [Real.rpow_add hs, Real.rpow_add hcL, Real.rpow_add hcR]; ring

private lemma rpow_triple_rpow {s cL cR : ℝ} (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR)
    (a b c p : ℝ) :
    (s ^ a * cL ^ b * cR ^ c) ^ p = s ^ (a * p) * cL ^ (b * p) * cR ^ (c * p) := by
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hcL.le, ← Real.rpow_mul hcR.le]

/-- The nuclear norm of a matrix with compact SVD `M = L diag(σ) R` (`Lᵀ L = 1`, `R Rᵀ = 1`,
`σ ≥ 0`) equals `∑ i, σ i`. -/
theorem nuclearNorm_of_svd_right {m n r : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin n) ℝ}
    (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = L * Matrix.diagonal σ * R) :
    Matrix.nuclearNorm M = ∑ i : Fin r, σ i := by
  rw [hM, show L * Matrix.diagonal σ * R = L * Matrix.diagonal σ * (Rᵀ)ᵀ by simp]
  exact Matrix.nuclearNorm_of_svd hL (by simpa using hR) hσ

/-- For any compact SVD `M = L diag(σ) R` (`Lᵀ L = 1`, `R Rᵀ = 1`, `σ ≥ 0`), the positive
semidefinite matrix square root of `M Mᵀ` equals `L diag(σ) Lᵀ`. -/
theorem sqrt_mul_transpose_of_svd {m n r : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin n) ℝ}
    (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = L * Matrix.diagonal σ * R) :
    CFC.sqrt (M * Mᵀ) = L * Matrix.diagonal σ * Lᵀ := by
  have hB_eq : L * Matrix.diagonal σ * Lᵀ =
      (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i))) *
        (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)))ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _), diagonal_sqrt_mul_self hσ]
  rw [CFC.sqrt_eq_iff (M * Mᵀ) (L * Matrix.diagonal σ * Lᵀ)
    (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_mul_transpose_self M))
    (Matrix.nonneg_iff_posSemidef.mpr (hB_eq ▸ posSemidef_mul_transpose_self _))]
  calc (L * Matrix.diagonal σ * Lᵀ) * (L * Matrix.diagonal σ * Lᵀ)
      = L * Matrix.diagonal σ * (Lᵀ * L) * Matrix.diagonal σ * Lᵀ := by
          simp only [Matrix.mul_assoc]
    _ = L * Matrix.diagonal σ * (R * Rᵀ) * Matrix.diagonal σ * Lᵀ := by rw [hL, hR]
    _ = M * Mᵀ := by
          rw [hM]; simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-! ### Section 2: Frobenius–nuclear inequality and exact equality characterization -/

/-- Frobenius–nuclear norm inequality `‖A B‖_* ≤ ‖A‖_F ‖B‖_F` (eq. 707 of `main.tex`). -/
theorem nuclearNorm_mul_le_frobenius_mul {m p n : ℕ}
    (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    Matrix.nuclearNorm (A * B) ≤ Real.sqrt (Aᵀ * A).trace * Real.sqrt (Bᵀ * B).trace := by
  obtain ⟨L, R', σ, hL, hR', hσ, hAB⟩ := Matrix.exists_compactSVD_pos (A * B)
  have hR : R'ᵀ * (R'ᵀ)ᵀ = 1 := by simpa using hR'
  rw [nuclearNorm_of_svd_right hL hR (fun i ↦ (hσ i).le) hAB]
  have hsum : ∑ i, σ i = ((Aᵀ * L)ᵀ * (B * R')).trace := by
    rw [show (Aᵀ * L)ᵀ * (B * R') = Lᵀ * (A * B) * R' by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
      ← Matrix.trace_diagonal σ]
    congr 1
    calc Matrix.diagonal σ = (Lᵀ * L) * Matrix.diagonal σ * (R'ᵀ * R') := by
          rw [hL, hR', Matrix.one_mul, Matrix.mul_one]
      _ = Lᵀ * (L * Matrix.diagonal σ * R'ᵀ) * R' := by simp only [Matrix.mul_assoc]
      _ = Lᵀ * (A * B) * R' := (congrArg (fun M ↦ Lᵀ * M * R') hAB).symm
  rw [hsum]
  have hA : ((Aᵀ * L)ᵀ * (Aᵀ * L)).trace ≤ (Aᵀ * A).trace := by
    rw [show ((Aᵀ * L)ᵀ * (Aᵀ * L)).trace = ((Lᵀ * A)ᵀ * (Lᵀ * A)).trace by
      rw [Matrix.trace_mul_comm]; simp [Matrix.transpose_mul]]
    exact trace_transpose_mul_le_of_orthonormal_left hL A
  have hB : ((B * R')ᵀ * (B * R')).trace ≤ (Bᵀ * B).trace := by
    simpa using trace_mul_transpose_le_of_orthonormal_right hR B
  exact le_trans (trace_transpose_mul_le_sqrt_mul_sqrt (Aᵀ * L) (B * R'))
    (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Exact equality characterization for the Frobenius–nuclear inequality `‖A‖_F ‖B‖_F = ‖A B‖_*`. -/
theorem frobenius_mul_eq_nuclearNorm_iff {m p n r : ℕ} [Nonempty (Fin r)]
    {A : Matrix (Fin m) (Fin p) ℝ} {B : Matrix (Fin p) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin n) ℝ}
    (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1) (hσ : ∀ i, 0 < σ i)
    (hAB : A * B = L * Matrix.diagonal σ * R) :
    Real.sqrt (Aᵀ * A).trace * Real.sqrt (Bᵀ * B).trace = ∑ i : Fin r, σ i ↔
      ∃ c : ℝ, 0 < c ∧ ∃ U : Matrix (Fin p) (Fin r) ℝ, Uᵀ * U = 1 ∧
        A = c ^ (-(1 / 2 : ℝ)) • (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ) ∧
        B = c ^ ((1 / 2 : ℝ)) • (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R) := by
  have hs_pos : 0 < ∑ i : Fin r, σ i := Finset.sum_pos (fun i _ ↦ hσ i) Finset.univ_nonempty
  constructor
  · intro heq
    set X := Aᵀ * L; set Y := B * Rᵀ
    have hXY_mat : Xᵀ * Y = Matrix.diagonal σ := by
      calc Xᵀ * Y = Lᵀ * (A * B) * Rᵀ := by
            simp only [X, Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (Lᵀ * L) * Matrix.diagonal σ * (R * Rᵀ) := by rw [hAB]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal σ := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
    have hXY_tr : (Xᵀ * Y).trace = ∑ i : Fin r, σ i := by rw [hXY_mat, Matrix.trace_diagonal]
    have hX_tr_eq : (Xᵀ * X).trace = ((Lᵀ * A)ᵀ * (Lᵀ * A)).trace := by
      rw [Matrix.trace_mul_comm]; simp [X, Matrix.transpose_mul]
    have hA_le : (Xᵀ * X).trace ≤ (Aᵀ * A).trace := by
      rw [hX_tr_eq]; exact trace_transpose_mul_le_of_orthonormal_left hL A
    have hB_le : (Yᵀ * Y).trace ≤ (Bᵀ * B).trace :=
      trace_mul_transpose_le_of_orthonormal_right hR B
    have hcs := trace_transpose_mul_le_sqrt_mul_sqrt X Y
    have hprod_le := mul_le_mul (Real.sqrt_le_sqrt hA_le) (Real.sqrt_le_sqrt hB_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hcs_eq : (Xᵀ * Y).trace = Real.sqrt (Xᵀ * X).trace * Real.sqrt (Yᵀ * Y).trace := by
      linarith
    have hprod_eq : Real.sqrt (Xᵀ * X).trace * Real.sqrt (Yᵀ * Y).trace =
        Real.sqrt (Aᵀ * A).trace * Real.sqrt (Bᵀ * B).trace := by linarith
    have hsqX_pos : 0 < Real.sqrt (Xᵀ * X).trace := lt_of_le_of_ne (Real.sqrt_nonneg _)
      (fun h ↦ by rw [← h, zero_mul] at hcs_eq; linarith)
    have hsqY_pos : 0 < Real.sqrt (Yᵀ * Y).trace := lt_of_le_of_ne (Real.sqrt_nonneg _)
      (fun h ↦ by rw [← h, mul_zero] at hcs_eq; linarith)
    have hA_proj : A = L * (Lᵀ * A) := by
      apply (trace_transpose_mul_eq_iff_of_orthonormal_left hL A).mp; rw [← hX_tr_eq]
      have hsq : Real.sqrt (Xᵀ * X).trace = Real.sqrt (Aᵀ * A).trace := by
        nlinarith [Real.sqrt_le_sqrt hA_le, Real.sqrt_le_sqrt hB_le]
      have := congrArg (· ^ 2) hsq
      rwa [Real.sq_sqrt (trace_transpose_mul_self_nonneg X),
        Real.sq_sqrt (trace_transpose_mul_self_nonneg A)] at this
    have hB_proj : B = Y * R := by
      apply (trace_mul_transpose_eq_iff_of_orthonormal_right hR B).mp
      have hsq : Real.sqrt (Yᵀ * Y).trace = Real.sqrt (Bᵀ * B).trace := by
        nlinarith [Real.sqrt_le_sqrt hA_le, Real.sqrt_le_sqrt hB_le]
      have := congrArg (· ^ 2) hsq
      rwa [Real.sq_sqrt (trace_transpose_mul_self_nonneg Y),
        Real.sq_sqrt (trace_transpose_mul_self_nonneg B)] at this
    obtain ⟨c, hc, hYX⟩ := trace_transpose_mul_eq_sqrt_mul_sqrt_imp (by linarith) hcs_eq
    have hXX : c • (Xᵀ * X) = Matrix.diagonal σ := by rw [← Matrix.mul_smul, ← hYX, hXY_mat]
    let Dinv := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
    let Dsq := Matrix.diagonal (fun i ↦ Real.sqrt (σ i))
    let U : Matrix (Fin p) (Fin r) ℝ := (c ^ (1 / 2 : ℝ)) • (X * Dinv)
    have hU : Uᵀ * U = 1 := by
      have hpow : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by rw [← Real.rpow_add hc]; norm_num
      calc Uᵀ * U = (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) • (Dinv * (Xᵀ * X) * Dinv) := by
            simp only [U, Dinv, Matrix.transpose_smul, Matrix.transpose_mul,
              Matrix.diagonal_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              Matrix.mul_assoc]
        _ = Dinv * Matrix.diagonal σ * Dinv := by
            rw [hpow, ← Matrix.smul_mul, ← Matrix.mul_smul, hXX]
        _ = 1 := by
            simp only [Dinv, Matrix.diagonal_mul_diagonal]
            ext i j; by_cases hij : i = j
            · subst hij; have hsp := Real.sqrt_pos.mpr (hσ i)
              have hsq := Real.mul_self_sqrt (hσ i).le
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              field_simp [hsp.ne']; linarith
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hDinv_Dsq : Dinv * Dsq = 1 := by
      simp only [Dinv, Dsq, Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hσ i)).ne']
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hX_eq : X = c ^ (-(1 / 2 : ℝ)) • (U * Dsq) := by
      have hmul : c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hc]; norm_num
      simp only [U, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, hmul, hDinv_Dsq,
        Matrix.mul_one, one_smul]
    have hY_eq : Y = c ^ (1 / 2 : ℝ) • (U * Dsq) := by
      have hmul : c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 / 2 : ℝ) := by
        calc c * c ^ (-(1 / 2 : ℝ)) = c ^ (1 : ℝ) * c ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = c ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hc _ _).symm
          _ = c ^ (1 / 2 : ℝ) := by norm_num
      rw [hYX, hX_eq, smul_smul, hmul]
    refine ⟨c, hc, U, hU, ?_, ?_⟩
    · rw [hA_proj, show Lᵀ * A = Xᵀ by simp [X, Matrix.transpose_mul], hX_eq]
      simp only [Dsq, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.mul_smul, Matrix.mul_assoc]
    · rw [hB_proj, hY_eq, Matrix.smul_mul]
  · rintro ⟨c, hc, U, hU, rfl, rfl⟩
    rw [trace_svd_left_factor hc hL hU (fun i ↦ (hσ i).le),
      trace_svd_right_factor hc hU hR (fun i ↦ (hσ i).le),
      ← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hc.le) hs_pos.le)]
    have hsimp : c⁻¹ * (∑ i : Fin r, σ i) * (c * ∑ i : Fin r, σ i) =
        (∑ i : Fin r, σ i) * (∑ i : Fin r, σ i) := by field_simp [hc.ne']
    rw [hsimp, Real.sqrt_mul_self hs_pos.le]

/-! ### Section 3: Unified variational theorem for the weighted layer trace sum -/

/-- Individual layer `k` summand of the weighted trace functional with boundary weights `cL, cR`. -/
def weightedTraceTerm {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (cL cR : ℝ)
    (k : Fin D) : ℝ :=
  (if k.val + 1 = D then cL else ((suffixProd W k)ᵀ * suffixProd W k).trace) *
  (if k.val = 0 then cR else ((prefixProd W k)ᵀ * prefixProd W k).trace)

lemma weightedTraceTerm_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (cL cR : ℝ)
    (k : Fin D) :
    weightedTraceTerm W cL cR k =
      (if k.val + 1 = D then cL else ((suffixProd W k)ᵀ * suffixProd W k).trace) *
      (if k.val = 0 then cR else ((prefixProd W k)ᵀ * prefixProd W k).trace) := by rfl

/-- Unified weighted layer trace sum specializing to both `linearNetSharpness` and
`linearNetFluctuation`. -/
def weightedTraceSum {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (cL cR : ℝ) : ℝ :=
  ∑ k : Fin D, weightedTraceTerm W cL cR k

lemma weightedTraceSum_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (cL cR : ℝ) :
    weightedTraceSum W cL cR = ∑ k : Fin D, weightedTraceTerm W cL cR k := by rfl

/-- Closed-form cut-balance ratio `c_m = s^{(2m - D)/D} cL^{-m/D} cR^{(D - m)/D}` at interior
layer boundary `m` (`1 ≤ m < D`). -/
noncomputable def balancedScale (D : ℕ) (s cL cR : ℝ) (m : ℕ) : ℝ :=
  s ^ ((2 * (m : ℝ) - (D : ℝ)) / (D : ℝ)) *
    cL ^ (-(m : ℝ) / (D : ℝ)) *
    cR ^ (((D : ℝ) - (m : ℝ)) / (D : ℝ))

lemma balancedScale_def (D : ℕ) (s cL cR : ℝ) (m : ℕ) :
    balancedScale D s cL cR m =
      s ^ ((2 * (m : ℝ) - (D : ℝ)) / (D : ℝ)) *
        cL ^ (-(m : ℝ) / (D : ℝ)) *
        cR ^ (((D : ℝ) - (m : ℝ)) / (D : ℝ)) := by rfl

lemma balancedScale_pos (D : ℕ) {s cL cR : ℝ} (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR)
    (m : ℕ) : 0 < balancedScale D s cL cR m := by rw [balancedScale_def]; positivity

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma finset_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hle a (Finset.mem_insert_self a t)))

private lemma finset_prod_eq_imp_forall_eq {ι : Type*} {s : Finset ι}
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (heq : ∏ i ∈ s, f i = ∏ i ∈ s, g i) : ∀ i ∈ s, f i = g i := by
  classical
  intro i hi; by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i hi) hne
  have hrest_pos : 0 < ∏ j ∈ s.erase i, f j :=
    Finset.prod_pos fun j hj ↦ hf j (Finset.mem_of_mem_erase hj)
  have hrest_le : ∏ j ∈ s.erase i, f j ≤ ∏ j ∈ s.erase i, g j := finset_prod_le_prod_nonneg
    (fun j hj ↦ (hf j (Finset.mem_of_mem_erase hj)).le)
    (fun j hj ↦ hle j (Finset.mem_of_mem_erase hj))
  have hprod_lt : ∏ j ∈ s, f j < ∏ j ∈ s, g j := by
    rw [← Finset.mul_prod_erase s f hi, ← Finset.mul_prod_erase s g hi]
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hlt hrest_le hrest_pos
      (le_trans (hf i hi).le hlt.le)
  linarith

private lemma prefixProdAux_trace_congr {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    {a b : ℕ} (ha : a ≤ D) (hb : b ≤ D) (h : a = b) :
    ((prefixProdAux W a ha)ᵀ * prefixProdAux W a ha).trace =
      ((prefixProdAux W b hb)ᵀ * prefixProdAux W b hb).trace := by subst h; rfl

private lemma suffixProdAux_trace_congr {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    {a b : ℕ} (ha : a ≤ D) (hb : b ≤ D) (h : a = b) :
    ((suffixProdAux W a ha)ᵀ * suffixProdAux W a ha).trace =
      ((suffixProdAux W b hb)ᵀ * suffixProdAux W b hb).trace := by subst h; rfl

private lemma prod_weightedTraceTerm {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (W : WeightTuple D dims) (cL cR : ℝ) :
    ∏ k : Fin D, weightedTraceTerm W cL cR k =
      (cL * cR) * ∏ j : Fin (D - 1),
        (((suffixProdAux W (j.val + 1) (by omega))ᵀ *
            suffixProdAux W (j.val + 1) (by omega)).trace *
          ((prefixProdAux W (j.val + 1) (by omega))ᵀ *
            prefixProdAux W (j.val + 1) (by omega)).trace) := by
  simp only [weightedTraceTerm_def, Finset.prod_mul_distrib]
  have hA :
      (∏ k : Fin D, if k.val + 1 = D then cL else ((suffixProd W k)ᵀ * suffixProd W k).trace) =
        cL * ∏ j : Fin (D - 1), ((suffixProdAux W (j.val + 1) (by omega))ᵀ *
            suffixProdAux W (j.val + 1) (by omega)).trace := by
    let last : Fin D := ⟨D - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
      ite_eq_left_iff.mpr fun h ↦ absurd (show last.val + 1 = D by simp [last]; omega) h]
    congr 1
    refine Finset.prod_bij (fun k hk ↦ (⟨k.val, by
        have : k.val ≠ D - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h); omega⟩ :
        Fin (D - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; simp [last] at this; omega, Finset.mem_univ _⟩, rfl⟩)
      (fun k hk ↦ by
        have hval : k.val + 1 ≠ D := fun h ↦
          (Finset.mem_erase.mp hk).1 (Fin.ext (by simp [last]; omega))
        simp [hval, suffixProd_def])
  have hB :
      (∏ k : Fin D, if k.val = 0 then cR else ((prefixProd W k)ᵀ * prefixProd W k).trace) =
        cR * ∏ j : Fin (D - 1), ((prefixProdAux W (j.val + 1) (by omega))ᵀ *
            prefixProdAux W (j.val + 1) (by omega)).trace := by
    let first : Fin D := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ first),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    congr 1
    refine Finset.prod_bij (fun k hk ↦ (⟨k.val - 1, by
        have : k.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h); omega⟩ : Fin (D - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 : k₁.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk₁).1 (Fin.ext h0)
        have h2 : k₂.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk₂).1 (Fin.ext h0)
        have hv : k₁.val - 1 = k₂.val - 1 := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; simp [first] at this, Finset.mem_univ _⟩, by ext; simp⟩)
      (fun k hk ↦ by
        have hval : k.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)
        simp only [hval, ↓reduceIte, prefixProd_def]
        exact prefixProdAux_trace_congr W (Nat.le_of_lt k.isLt) (by omega) (by omega))
  rw [hA, hB]; ring

private lemma weightedTraceTerm_nonneg {D : ℕ} {dims : ℕ → ℕ}
    (W : WeightTuple D dims) {cL cR : ℝ} (hcL : 0 ≤ cL) (hcR : 0 ≤ cR) (k : Fin D) :
    0 ≤ weightedTraceTerm W cL cR k := by
  rw [weightedTraceTerm_def]
  apply mul_nonneg <;> split_ifs <;> first | assumption | exact trace_transpose_mul_self_nonneg _

private lemma cut_pair_ge_nuclearNorm_sq {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (m : ℕ) (hm : m ≤ D) :
    (Matrix.nuclearNorm (networkMap W)) ^ 2 ≤
      ((suffixProdAux W m hm)ᵀ * suffixProdAux W m hm).trace *
        ((prefixProdAux W m hm)ᵀ * prefixProdAux W m hm).trace := by
  have hmul := nuclearNorm_mul_le_frobenius_mul (suffixProdAux W m hm) (prefixProdAux W m hm)
  rw [suffixProdAux_mul_prefixProdAux] at hmul
  have hsq : (Matrix.nuclearNorm (networkMap W)) ^ 2 ≤
      (Real.sqrt ((suffixProdAux W m hm)ᵀ * suffixProdAux W m hm).trace *
        Real.sqrt ((prefixProdAux W m hm)ᵀ * prefixProdAux W m hm).trace) ^ 2 := by
    simpa [sq] using mul_self_le_mul_self (Matrix.nuclearNorm_nonneg _) hmul
  rwa [mul_pow, Real.sq_sqrt (trace_transpose_mul_self_nonneg _),
    Real.sq_sqrt (trace_transpose_mul_self_nonneg _)] at hsq

private lemma weightedTraceSum_amgm_chain {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (W : WeightTuple D dims) {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) :
    ((cL * cR) * ((Matrix.nuclearNorm (networkMap W)) ^ 2) ^ (D - 1) ≤
        ∏ k : Fin D, weightedTraceTerm W cL cR k) ∧
      ((cL * cR) * ((Matrix.nuclearNorm (networkMap W)) ^ 2) ^ (D - 1)) ^ ((1 : ℝ) / (D : ℝ)) =
        (Matrix.nuclearNorm (networkMap W)) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) ∧
      (∏ k : Fin D, weightedTraceTerm W cL cR k) ^ ((1 : ℝ) / (D : ℝ)) ≤
        weightedTraceSum W cL cR / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hprod_ge : (cL * cR) * ((Matrix.nuclearNorm (networkMap W)) ^ 2) ^ (D - 1) ≤
      ∏ k : Fin D, weightedTraceTerm W cL cR k := by
    rw [prod_weightedTraceTerm hD W cL cR]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hcL hcR).le
    calc ((Matrix.nuclearNorm (networkMap W)) ^ 2) ^ (D - 1)
        = ∏ _j : Fin (D - 1), (Matrix.nuclearNorm (networkMap W)) ^ 2 := by simp
      _ ≤ _ := finset_prod_le_prod_nonneg (fun _ _ ↦ sq_nonneg _)
          (fun j _ ↦ cut_pair_ge_nuclearNorm_sq W (j.val + 1) (by omega))
  have hrpow :
      ((cL * cR) * ((Matrix.nuclearNorm (networkMap W)) ^ 2) ^ (D - 1)) ^ ((1 : ℝ) / (D : ℝ)) =
        (Matrix.nuclearNorm (networkMap W)) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) := by
    rw [Real.mul_rpow (mul_pos hcL hcR).le (by positivity), ← pow_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul (Matrix.nuclearNorm_nonneg _), mul_comm]; congr 2
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ D)]; norm_num; ring
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin D ↦ (1 : ℝ) / (D : ℝ)) (fun k : Fin D ↦ weightedTraceTerm W cL cR k)
    (fun _ _ ↦ by positivity) (by simp [hDpos.ne'])
    (fun k _ ↦ weightedTraceTerm_nonneg W hcL.le hcR.le k)
  rw [← finset_prod_rpow_nonneg _ _ (fun k _ ↦ weightedTraceTerm_nonneg W hcL.le hcR.le k),
    ← Finset.mul_sum, ← weightedTraceSum_def, one_div, ← div_eq_inv_mul] at hamgm
  exact ⟨hprod_ge, hrpow, by simpa [one_div] using hamgm⟩

/-- Unified AM-GM + Frobenius–nuclear lower bound for the weighted trace sum (`D ≥ 2`). -/
theorem weightedTraceSum_ge {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (W : WeightTuple D dims) {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) :
    (D : ℝ) * (Matrix.nuclearNorm (networkMap W)) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
        (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) ≤
      weightedTraceSum W cL cR := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  obtain ⟨hprod_ge, hrpow, hamgm⟩ := weightedTraceSum_amgm_chain hD W hcL hcR
  have hle : (Matrix.nuclearNorm (networkMap W)) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
      (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) ≤ weightedTraceSum W cL cR / (D : ℝ) :=
    le_trans (hrpow ▸ Real.rpow_le_rpow (by positivity) hprod_ge (by positivity)) hamgm
  rw [le_div_iff₀ hDpos] at hle; linarith

lemma balancedScale_inv_mul_cR {D : ℕ} (hD : 2 ≤ D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    (balancedScale D s cL cR 1)⁻¹ * s * cR =
      s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) * (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  rw [balancedScale_def, Real.mul_rpow hcL.le hcR.le]
  simp only [Nat.cast_one, mul_one, mul_inv, ← Real.rpow_neg hs.le, ← Real.rpow_neg hcL.le,
    ← Real.rpow_neg hcR.le]
  have h1 := rpow_triple_mul hs hcL hcR (-((2 - (D : ℝ)) / (D : ℝ))) (-(-(1 : ℝ) / (D : ℝ)))
    (-(((D : ℝ) - 1) / (D : ℝ))) 1 0 1
  simp only [Real.rpow_one, Real.rpow_zero, mul_one] at h1
  have h2 : s ^ (-((2 - (D : ℝ)) / (D : ℝ)) + 1) * cL ^ (-(-(1 : ℝ) / (D : ℝ)) + 0) *
      cR ^ (-(((D : ℝ) - 1) / (D : ℝ)) + 1) =
      s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) * cL ^ ((1 : ℝ) / (D : ℝ)) * cR ^ ((1 : ℝ) / (D : ℝ)) := by
    congr 1; · congr 1 <;> (congr 1; field_simp [hD0]; ring)
    · congr 1; field_simp [hD0]; ring
  linarith

lemma balancedScale_step {D : ℕ} (hD : 2 ≤ D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    (balancedScale D s cL cR (m + 1))⁻¹ * balancedScale D s cL cR m * s ^ 2 =
      s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) * (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  rw [balancedScale_def, balancedScale_def, Real.mul_rpow hcL.le hcR.le]
  simp only [Nat.cast_add, Nat.cast_one, mul_inv, ← Real.rpow_neg hs.le,
    ← Real.rpow_neg hcL.le, ← Real.rpow_neg hcR.le]
  rw [rpow_triple_mul hs hcL hcR]
  have h1 := rpow_triple_mul hs hcL hcR
    (-((2 * ((m : ℝ) + 1) - (D : ℝ)) / (D : ℝ)) + (2 * (m : ℝ) - (D : ℝ)) / (D : ℝ))
    (-(-((m : ℝ) + 1) / (D : ℝ)) + -(m : ℝ) / (D : ℝ))
    (-(((D : ℝ) - ((m : ℝ) + 1)) / (D : ℝ)) + ((D : ℝ) - (m : ℝ)) / (D : ℝ)) 2 0 0
  simp only [Real.rpow_zero, mul_one, show s ^ (2 : ℝ) = s ^ (2 : ℕ) by norm_cast] at h1
  have h2 :
      s ^ (-((2 * ((m : ℝ) + 1) - (D : ℝ)) / (D : ℝ)) + (2 * (m : ℝ) - (D : ℝ)) / (D : ℝ) + 2) *
        cL ^ (-(-((m : ℝ) + 1) / (D : ℝ)) + -(m : ℝ) / (D : ℝ) + 0) *
        cR ^ (-(((D : ℝ) - ((m : ℝ) + 1)) / (D : ℝ)) + ((D : ℝ) - (m : ℝ)) / (D : ℝ) + 0) =
      s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) * cL ^ ((1 : ℝ) / (D : ℝ)) * cR ^ ((1 : ℝ) / (D : ℝ)) := by
    congr 1; · congr 1 <;> (congr 1; field_simp [hD0]; ring)
    · congr 1; field_simp [hD0]; ring
  linarith

lemma balancedScale_last_mul_cL {D : ℕ} (hD : 2 ≤ D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    cL * (balancedScale D s cL cR (D - 1) * s) =
      s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) * (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hD1 : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  rw [balancedScale_def, hD1, Real.mul_rpow hcL.le hcR.le]
  have h1 := rpow_triple_mul hs hcL hcR ((2 * ((D : ℝ) - 1) - (D : ℝ)) / (D : ℝ))
    (-((D : ℝ) - 1) / (D : ℝ)) (((D : ℝ) - ((D : ℝ) - 1)) / (D : ℝ)) 1 1 0
  simp only [Real.rpow_one, Real.rpow_zero, mul_one] at h1
  have h2 : s ^ ((2 * ((D : ℝ) - 1) - (D : ℝ)) / (D : ℝ) + 1) *
      cL ^ (-((D : ℝ) - 1) / (D : ℝ) + 1) * cR ^ (((D : ℝ) - ((D : ℝ) - 1)) / (D : ℝ) + 0) =
      s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) * cL ^ ((1 : ℝ) / (D : ℝ)) * cR ^ ((1 : ℝ) / (D : ℝ)) := by
    congr 1; · congr 1 <;> (congr 1; field_simp [hD0]; ring)
    · congr 1; field_simp [hD0]; ring
  linarith

/-- Exact equality characterization for the weighted trace sum lower bound (`D ≥ 2`). -/
theorem weightedTraceSum_eq_iff {D r : ℕ} (hD : 2 ≤ D) [Nonempty (Fin r)] {dims : ℕ → ℕ}
    {W : WeightTuple D dims} {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    {L : Matrix (Fin (dims D)) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin (dims 0)) ℝ}
    (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1) (hσ : ∀ i, 0 < σ i)
    (hW : networkMap W = L * Matrix.diagonal σ * R) :
    weightedTraceSum W cL cR =
        (D : ℝ) * (∑ i : Fin r, σ i) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) ↔
      ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmD : m < D),
        ∃ U : Matrix (Fin (dims m)) (Fin r) ℝ, Uᵀ * U = 1 ∧
          suffixProdAux W m (Nat.le_of_lt hmD) =
            (balancedScale D (∑ i : Fin r, σ i) cL cR m) ^ (-(1 / 2 : ℝ)) •
              (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ) ∧
          prefixProdAux W m (Nat.le_of_lt hmD) =
            (balancedScale D (∑ i : Fin r, σ i) cL cR m) ^ ((1 / 2 : ℝ)) •
              (U * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R) := by
  set s : ℝ := ∑ i : Fin r, σ i
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hσ i) Finset.univ_nonempty
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hnn : Matrix.nuclearNorm (networkMap W) = s :=
    nuclearNorm_of_svd_right hL hR (fun i ↦ (hσ i).le) hW
  set T₀ : ℝ := s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) * (cL * cR) ^ ((1 : ℝ) / (D : ℝ))
  constructor
  · intro heq
    obtain ⟨hprod_ge, hrpow, hamgm⟩ := weightedTraceSum_amgm_chain hD W hcL hcR
    rw [hnn] at hprod_ge hrpow
    have hsum_T₀ : weightedTraceSum W cL cR / (D : ℝ) = T₀ := by
      rw [heq]; dsimp only [T₀]; field_simp [hDpos.ne']
    have hmid_eq : (∏ k : Fin D, weightedTraceTerm W cL cR k) ^ ((1 : ℝ) / (D : ℝ)) = T₀ :=
      le_antisymm (hsum_T₀ ▸ hamgm)
        (by
          dsimp only [T₀]; rw [← hrpow]
          exact Real.rpow_le_rpow (by positivity) hprod_ge (by positivity))
    have hall_term_eq : ∀ k : Fin D, weightedTraceTerm W cL cR k = T₀ := by
      have hamgm_eq :
          ∏ k : Fin D, (weightedTraceTerm W cL cR k) ^ ((1 : ℝ) / (D : ℝ)) =
            ∑ k : Fin D, (1 : ℝ) / (D : ℝ) * weightedTraceTerm W cL cR k := by
        rw [← finset_prod_rpow_nonneg _ _ (fun k _ ↦ weightedTraceTerm_nonneg W hcL.le hcR.le k),
          ← Finset.mul_sum, ← weightedTraceSum_def, one_div, ← div_eq_inv_mul]
        simpa [one_div, hsum_T₀] using hmid_eq
      have hconst := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
        (fun _ : Fin D ↦ (1 : ℝ) / (D : ℝ)) (fun k : Fin D ↦ weightedTraceTerm W cL cR k)
        (fun _ _ ↦ by positivity) (by simp [hDpos.ne'])
        (fun k _ ↦ weightedTraceTerm_nonneg W hcL.le hcR.le k)).mp hamgm_eq
      intro k
      have hsum_k : weightedTraceSum W cL cR = (D : ℝ) * weightedTraceTerm W cL cR k := by
        rw [weightedTraceSum_def, Finset.sum_congr rfl fun j _ ↦
          hconst j (Finset.mem_univ j) k (Finset.mem_univ k)]; simp
      exact mul_left_cancel₀ hDpos.ne' (by rw [← hsum_k, heq]; dsimp only [T₀]; ring)
    have hprod_eq : ∏ k : Fin D, weightedTraceTerm W cL cR k = (cL * cR) * (s ^ 2) ^ (D - 1) := by
      have h1 := congrArg (fun t ↦ t ^ (D : ℝ)) (hmid_eq.trans hrpow.symm)
      rw [← Real.rpow_mul (Finset.prod_nonneg fun k _ ↦ weightedTraceTerm_nonneg W hcL.le hcR.le k),
        ← Real.rpow_mul (by positivity)] at h1
      have hinv : (1 : ℝ) / (D : ℝ) * (D : ℝ) = 1 := by field_simp [hDpos.ne']
      rwa [hinv, Real.rpow_one, Real.rpow_one] at h1
    have hpair_eq : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
        ((suffixProdAux W m (Nat.le_of_lt hmD))ᵀ * suffixProdAux W m (Nat.le_of_lt hmD)).trace *
          ((prefixProdAux W m (Nat.le_of_lt hmD))ᵀ *
            prefixProdAux W m (Nat.le_of_lt hmD)).trace = s ^ 2 := by
      rw [prod_weightedTraceTerm hD W cL cR] at hprod_eq
      have hprod_cancel :
          ∏ j : Fin (D - 1), (((suffixProdAux W (j.val + 1) (by omega))ᵀ *
              suffixProdAux W (j.val + 1) (by omega)).trace *
            ((prefixProdAux W (j.val + 1) (by omega))ᵀ *
              prefixProdAux W (j.val + 1) (by omega)).trace) = ∏ _j : Fin (D - 1), s ^ 2 := by
        simpa using mul_left_cancel₀ (mul_pos hcL hcR).ne' hprod_eq
      have hfeq := finset_prod_eq_imp_forall_eq (s := Finset.univ)
        (f := fun _ : Fin (D - 1) ↦ s ^ 2)
        (g := fun j : Fin (D - 1) ↦
          ((suffixProdAux W (j.val + 1) (by omega))ᵀ *
              suffixProdAux W (j.val + 1) (by omega)).trace *
            ((prefixProdAux W (j.val + 1) (by omega))ᵀ *
              prefixProdAux W (j.val + 1) (by omega)).trace)
        (fun _ _ ↦ sq_pos_of_pos hs_pos)
        (fun j _ ↦ by rw [← hnn]; exact cut_pair_ge_nuclearNorm_sq W (j.val + 1) (by omega))
        hprod_cancel.symm
      intro m hm1 hmD
      have hjm := (hfeq ⟨m - 1, by omega⟩ (Finset.mem_univ _)).symm
      rwa [suffixProdAux_trace_congr W (by omega) (Nat.le_of_lt hmD) (by dsimp; omega),
        prefixProdAux_trace_congr W (by omega) (Nat.le_of_lt hmD) (by dsimp; omega)] at hjm
    have htrace_exact : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
        ((suffixProdAux W m (Nat.le_of_lt hmD))ᵀ * suffixProdAux W m (Nat.le_of_lt hmD)).trace =
          (balancedScale D s cL cR m)⁻¹ * s := by
      intro m hm1 hmD
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          have ht0 := hall_term_eq ⟨0, by omega⟩; rw [weightedTraceTerm_def] at ht0
          have h0D : 0 + 1 ≠ D := by omega
          simp only [h0D, ↓reduceIte, suffixProd_def] at ht0
          exact mul_right_cancel₀ hcR.ne' (by linarith [balancedScale_inv_mul_cR hD hs_pos hcL hcR])
        · have hck_pos := balancedScale_pos D hs_pos hcL hcR k
          have hp_k : ((prefixProdAux W k (by omega))ᵀ * prefixProdAux W k (by omega)).trace =
              balancedScale D s cL cR k * s := by
            have hpk := hpair_eq k (by omega) (by omega); rw [ih (by omega) (by omega)] at hpk
            apply mul_left_cancel₀ (mul_pos (inv_pos.mpr hck_pos) hs_pos).ne'
            rw [hpk]; field_simp [hck_pos.ne']
          have htk := hall_term_eq ⟨k, by omega⟩; rw [weightedTraceTerm_def] at htk
          have hkD' : k + 1 ≠ D := by omega
          simp only [hkD', hk0, ↓reduceIte, suffixProd_def, prefixProd_def] at htk
          rw [hp_k] at htk
          exact mul_right_cancel₀ (mul_pos hck_pos hs_pos).ne'
            (by rw [htk]; linarith [balancedScale_step hD hs_pos hcL hcR k])
    intro m hm1 hmD
    have hAB : suffixProdAux W m (Nat.le_of_lt hmD) * prefixProdAux W m (Nat.le_of_lt hmD) =
        L * Matrix.diagonal σ * R := by rw [suffixProdAux_mul_prefixProdAux, hW]
    have hsq_eq : Real.sqrt ((suffixProdAux W m (Nat.le_of_lt hmD))ᵀ *
          suffixProdAux W m (Nat.le_of_lt hmD)).trace *
        Real.sqrt ((prefixProdAux W m (Nat.le_of_lt hmD))ᵀ *
          prefixProdAux W m (Nat.le_of_lt hmD)).trace = s := by
      rw [← Real.sqrt_mul (trace_transpose_mul_self_nonneg _), hpair_eq m hm1 hmD,
        Real.sqrt_sq hs_pos.le]
    obtain ⟨c, hc, U, hU, hA_form, hB_form⟩ :=
      (frobenius_mul_eq_nuclearNorm_iff hL hR hσ hAB).mp hsq_eq
    have hc_eq : c = balancedScale D s cL cR m := by
      have hAtr : ((suffixProdAux W m (Nat.le_of_lt hmD))ᵀ *
          suffixProdAux W m (Nat.le_of_lt hmD)).trace = c⁻¹ * s := by
        rw [hA_form]; exact trace_svd_left_factor hc hL hU (fun i ↦ (hσ i).le)
      exact inv_injective (mul_right_cancel₀ hs_pos.ne' (hAtr.symm.trans (htrace_exact m hm1 hmD)))
    rw [hc_eq] at hA_form hB_form; exact ⟨U, hU, hA_form, hB_form⟩
  · intro hcut
    have hA_tr : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
        ((suffixProdAux W m (Nat.le_of_lt hmD))ᵀ * suffixProdAux W m (Nat.le_of_lt hmD)).trace =
          (balancedScale D s cL cR m)⁻¹ * s := fun m hm1 hmD ↦ by
      obtain ⟨U, hU, hA_form, _⟩ := hcut m hm1 hmD; rw [hA_form]
      exact trace_svd_left_factor (balancedScale_pos D hs_pos hcL hcR m) hL hU (fun i ↦ (hσ i).le)
    have hB_tr : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
        ((prefixProdAux W m (Nat.le_of_lt hmD))ᵀ * prefixProdAux W m (Nat.le_of_lt hmD)).trace =
          balancedScale D s cL cR m * s := fun m hm1 hmD ↦ by
      obtain ⟨U, hU, _, hB_form⟩ := hcut m hm1 hmD; rw [hB_form]
      exact trace_svd_right_factor (balancedScale_pos D hs_pos hcL hcR m) hU hR (fun i ↦ (hσ i).le)
    rw [weightedTraceSum_def]
    have hterm : ∀ k : Fin D, weightedTraceTerm W cL cR k = T₀ := by
      intro k; rw [weightedTraceTerm_def]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte, suffixProd_def]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          suffixProdAux_trace_congr W k.isLt (by omega) (by omega : k.val + 1 = 1),
          hA_tr 1 le_rfl (by omega)]
        exact balancedScale_inv_mul_cR hD hs_pos hcL hcR
      · by_cases hkD : k.val + 1 = D
        · simp only [hk0, hkD, ↓reduceIte, prefixProd_def]
          rw [prefixProdAux_trace_congr W (Nat.le_of_lt k.isLt) (by omega)
              (by omega : k.val = D - 1),
            hB_tr (D - 1) (by omega) (by omega)]
          exact balancedScale_last_mul_cL hD hs_pos hcL hcR
        · simp only [hk0, hkD, ↓reduceIte, suffixProd_def, prefixProd_def]
          rw [hA_tr (k.val + 1) (by omega) (by omega), hB_tr k.val (by omega) (by omega)]
          linarith [balancedScale_step hD hs_pos hcL hcR k.val]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp [T₀]; ring

/-! ### Section 3b: Balanced weights construction and boundary transformations -/

lemma prefixProdAux_last {D : ℕ} (hD : 1 ≤ D) {dims : ℕ → ℕ} (W : WeightTuple D dims) :
    networkMap W =
      castRows (congrArg dims (Nat.sub_add_cancel hD)) (W ⟨D - 1, by omega⟩) *
        prefixProdAux W (D - 1) (by omega) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  simp [networkMap_def, castRows_rfl]

lemma suffixProdAux_last_pred {D : ℕ} (hD : 1 ≤ D) {dims : ℕ → ℕ}
    (W : WeightTuple D dims) :
    suffixProdAux W (D - 1) (by omega) =
      castRows (congrArg dims (Nat.sub_add_cancel hD)) (W ⟨D - 1, by omega⟩) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  simp [suffixProdAux_lt W (Nat.lt_succ_self n), castRows_rfl]

lemma balancedScale_rpow_half_one {D : ℕ} {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    (balancedScale D s cL cR 1) ^ (1 / 2 : ℝ) =
      s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (-(1 : ℝ) / (2 * (D : ℝ))) *
        cR ^ (((D : ℝ) - 1) / (2 * (D : ℝ))) := by
  rw [balancedScale_def, rpow_triple_rpow hs hcL hcR]; simp only [Nat.cast_one, mul_one]
  congr 1; · congr 1 <;> (congr 1; ring)
  · congr 1; ring

lemma balancedScale_rpow_neg_half_last {D : ℕ} (hD : 2 ≤ D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) :
    (balancedScale D s cL cR (D - 1)) ^ (-(1 / 2 : ℝ)) =
      s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (((D : ℝ) - 1) / (2 * (D : ℝ))) *
        cR ^ (-(1 : ℝ) / (2 * (D : ℝ))) := by
  have hD1 : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  rw [balancedScale_def, hD1, rpow_triple_rpow hs hcL hcR]
  congr 1; · congr 1 <;> (congr 1; ring)
  · congr 1; ring

lemma balancedScale_cMid_mul_half {D : ℕ} (hD : 2 ≤ D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    (s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) *
        (balancedScale D s cL cR m) ^ (1 / 2 : ℝ) =
      (balancedScale D s cL cR (m + 1)) ^ (1 / 2 : ℝ) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  rw [balancedScale_def, balancedScale_def, Real.mul_rpow hcL.le hcR.le,
    rpow_triple_rpow hs hcL hcR, rpow_triple_rpow hs hcL hcR,
    ← mul_assoc (s ^ ((1 : ℝ) / (D : ℝ))), rpow_triple_mul hs hcL hcR]
  simp only [Nat.cast_add, Nat.cast_one]
  congr 1; · congr 1 <;> (congr 1; field_simp [hD0]; ring)
  · congr 1; field_simp [hD0]; ring

lemma balancedScale_neg_half_mul_cMid {D : ℕ} (hD : 2 ≤ D) {s cL cR : ℝ}
    (hs : 0 < s) (hcL : 0 < cL) (hcR : 0 < cR) (m : ℕ) :
    (balancedScale D s cL cR (m + 1)) ^ (-(1 / 2 : ℝ)) *
        (s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) =
      (balancedScale D s cL cR m) ^ (-(1 / 2 : ℝ)) := by
  have h0 : (balancedScale D s cL cR m) ^ (1 / 2 : ℝ) *
      (balancedScale D s cL cR m) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add (balancedScale_pos D hs hcL hcR m)]; norm_num
  have h1 : (balancedScale D s cL cR (m + 1)) ^ (-(1 / 2 : ℝ)) *
      (balancedScale D s cL cR (m + 1)) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (balancedScale_pos D hs hcL hcR (m + 1))]; norm_num
  calc (balancedScale D s cL cR (m + 1)) ^ (-(1 / 2 : ℝ)) *
        (s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ))))
      = (balancedScale D s cL cR (m + 1)) ^ (-(1 / 2 : ℝ)) *
          ((s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) *
            (balancedScale D s cL cR m) ^ (1 / 2 : ℝ)) *
          (balancedScale D s cL cR m) ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, mul_assoc, h0, mul_one]
    _ = (balancedScale D s cL cR m) ^ (-(1 / 2 : ℝ)) := by
          rw [balancedScale_cMid_mul_half hD hs hcL hcR m, h1, one_mul]

/-- The explicit `balancedWeights` construction achieves the target matrix `L diag(σ) R` and
attains the exact variational minimum of `weightedTraceSum`. -/
theorem balancedWeights_achieves_min {D r : ℕ} (hD : 2 ≤ D) [Nonempty (Fin r)] {dims : ℕ → ℕ}
    {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    {L : Matrix (Fin (dims D)) (Fin r) ℝ} {σ : Fin r → ℝ} {R : Matrix (Fin r) (Fin (dims 0)) ℝ}
    {U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ}
    (hL : Lᵀ * L = 1) (hR : R * Rᵀ = 1) (hσ : ∀ i, 0 < σ i)
    (hU : ∀ m, 1 ≤ m → m < D → (U m)ᵀ * U m = 1) :
    networkMap (balancedWeights hD cL cR L σ R U) = L * Matrix.diagonal σ * R ∧
      weightedTraceSum (balancedWeights hD cL cR L σ R U) cL cR =
        (D : ℝ) * (∑ i : Fin r, σ i) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (cL * cR) ^ ((1 : ℝ) / (D : ℝ)) := by
  set s := ∑ i : Fin r, σ i
  have hs : 0 < s := Finset.sum_pos (fun i _ ↦ hσ i) Finset.univ_nonempty
  have hpref : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
      prefixProdAux (balancedWeights hD cL cR L σ R U) m (Nat.le_of_lt hmD) =
        (balancedScale D s cL cR m) ^ (1 / 2 : ℝ) •
          (U m * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R) := by
    intro m hm1 hmD
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [prefixProdAux_succ, prefixProdAux_zero, Matrix.mul_one, balancedWeights_zero,
          balancedScale_rpow_half_one hs hcL hcR]
      · rw [prefixProdAux_succ, ih (by omega) (by omega),
          balancedWeights_mid hD cL cR L σ R U k (by omega) hmD,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [show (∑ i : Fin r, σ i) = s from rfl, balancedScale_cMid_mul_half hD hs hcL hcR k]
        congr 1; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U k)ᵀ (U k), hU k (by omega) (by omega), Matrix.one_mul]
  have hsuff : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D),
      suffixProdAux (balancedWeights hD cL cR L σ R U) m (Nat.le_of_lt hmD) =
        (balancedScale D s cL cR m) ^ (-(1 / 2 : ℝ)) •
          (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (U m)ᵀ) := by
    intro m hm1 hmD
    induction hd : D - m generalizing m with
    | zero => omega
    | succ t ih =>
      by_cases ht : t = 0
      · have hm_eq : m = D - 1 := by omega
        subst hm_eq
        rw [suffixProdAux_last_pred (by omega : 1 ≤ D), balancedWeights_last,
          balancedScale_rpow_neg_half_last hD hs hcL hcR]
      · rw [suffixProdAux_lt _ hmD, ih (m + 1) (by omega) (by omega) (by omega),
          balancedWeights_mid hD cL cR L σ R U m hm1 (by omega),
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [show (∑ i : Fin r, σ i) = s from rfl, balancedScale_neg_half_mul_cMid hD hs hcL hcR m]
        congr 1; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U (m + 1))ᵀ (U (m + 1)), hU (m + 1) (by omega) (by omega),
          Matrix.one_mul]
  have hnet : networkMap (balancedWeights hD cL cR L σ R U) = L * Matrix.diagonal σ * R := by
    rw [prefixProdAux_last (by omega : 1 ≤ D), balancedWeights_last,
      ← balancedScale_rpow_neg_half_last hD hs hcL hcR, hpref (D - 1) (by omega) (by omega)]
    have h1 : (balancedScale D s cL cR (D - 1)) ^ (1 / 2 : ℝ) *
        (balancedScale D s cL cR (D - 1)) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add (balancedScale_pos D hs hcL hcR (D - 1))]; norm_num
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, one_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U (D - 1))ᵀ (U (D - 1)), hU (D - 1) (by omega) (by omega),
      Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      diagonal_sqrt_mul_self (fun i ↦ (hσ i).le)]
  exact ⟨hnet, (weightedTraceSum_eq_iff hD hcL hcR hL hR hσ hnet).mpr fun m hm1 hmD ↦
    ⟨U m, hU m hm1 hmD, hsuff m hm1 hmD, hpref m hm1 hmD⟩⟩

lemma prefixProdAux_transformBoundaryWeights {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D) :
    prefixProdAux (transformBoundaryWeights hD P Q W) m (Nat.le_of_lt hmD) =
      prefixProdAux W m (Nat.le_of_lt hmD) * Q := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [prefixProdAux_succ, prefixProdAux_zero, transformBoundaryWeights_zero]
    · rw [prefixProdAux_succ, prefixProdAux_succ,
        transformBoundaryWeights_mid hD P Q W k (by omega) hmD, ih (by omega) (by omega),
        Matrix.mul_assoc]

lemma suffixProdAux_transformBoundaryWeights {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) (m : ℕ) (hm1 : 1 ≤ m) (hmD : m < D) :
    suffixProdAux (transformBoundaryWeights hD P Q W) m (Nat.le_of_lt hmD) =
      P * suffixProdAux W m (Nat.le_of_lt hmD) := by
  induction hd : D - m generalizing m with
  | zero => omega
  | succ t ih =>
    by_cases ht : t = 0
    · have hm_eq : m = D - 1 := by omega
      subst hm_eq
      rw [suffixProdAux_last_pred (by omega : 1 ≤ D), suffixProdAux_last_pred (by omega : 1 ≤ D),
        transformBoundaryWeights_last]
    · rw [suffixProdAux_lt _ hmD, suffixProdAux_lt _ hmD,
        ih (m + 1) (by omega) (by omega) (by omega),
        transformBoundaryWeights_mid hD P Q W m hm1 (by omega), Matrix.mul_assoc]

lemma networkMap_transformBoundaryWeights {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) :
    networkMap (transformBoundaryWeights hD P Q W) = P * networkMap W * Q := by
  rw [prefixProdAux_last (by omega : 1 ≤ D), prefixProdAux_last (by omega : 1 ≤ D),
    transformBoundaryWeights_last,
    prefixProdAux_transformBoundaryWeights hD P Q W (D - 1) (by omega) (by omega)]
  simp only [Matrix.mul_assoc]

lemma castRows_injective {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    {X Y : Matrix (Fin m₁) (Fin n) ℝ} (hXY : castRows h X = castRows h Y) : X = Y := by
  subst h; simpa [castRows_rfl] using hXY

lemma transformBoundaryWeights_inv_cancel {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    {P P' : Matrix (Fin (dims D)) (Fin (dims D)) ℝ}
    {Q Q' : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    (hP : P * P' = 1) (hQ : Q' * Q = 1) (W : WeightTuple D dims) :
    transformBoundaryWeights hD P Q (transformBoundaryWeights hD P' Q' W) = W := by
  funext k
  by_cases hk0 : k.val = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, transformBoundaryWeights_zero,
      transformBoundaryWeights_zero, Matrix.mul_assoc, hQ, Matrix.mul_one]
  · by_cases hkD : k.val + 1 = D
    · rw [show k = ⟨D - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      apply castRows_injective (congrArg dims (Nat.sub_add_cancel (by omega : 1 ≤ D)))
      rw [transformBoundaryWeights_last, transformBoundaryWeights_last, ← Matrix.mul_assoc,
        hP, Matrix.one_mul]
    · rw [show k = ⟨k.val, k.isLt⟩ from rfl,
        transformBoundaryWeights_mid hD _ _ _ k.val (by omega) (by omega),
        transformBoundaryWeights_mid hD _ _ _ k.val (by omega) (by omega)]

lemma suffixProd_last_trace {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) {k : Fin D} (hkD : k.val + 1 = D) :
    ((suffixProd W k)ᵀ * Seps * suffixProd W k).trace = Seps.trace := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  rw [show k = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext (by dsimp; omega), suffixProd_last]; simp

lemma weightedTraceSum_transformBoundaryWeights_fluctuation {D : ℕ} (hD : 2 ≤ D)
    {dims : ℕ → ℕ} (W : WeightTuple D dims)
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ}
    (hSx : Sx.PosSemidef) (hSeps : Seps.PosSemidef) :
    weightedTraceSum (transformBoundaryWeights hD (CFC.sqrt Seps) (CFC.sqrt Sx) W)
      Seps.trace Sx.trace = linearNetFluctuation W Sx Seps := by
  have hSeps_mul : (CFC.sqrt Seps)ᵀ * CFC.sqrt Seps = Seps := by
    have hH : (CFC.sqrt Seps).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Seps)
    have hT : (CFC.sqrt Seps)ᵀ = CFC.sqrt Seps := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
    rw [hT]; exact CFC.sqrt_mul_sqrt_self Seps (Matrix.nonneg_iff_posSemidef.mpr hSeps)
  rw [weightedTraceSum_def, linearNetFluctuation_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weightedTraceTerm_def]
  congr 1
  · split_ifs with hkD
    · exact (suffixProd_last_trace W Seps hkD).symm
    · rw [suffixProd_def, suffixProdAux_transformBoundaryWeights hD _ _ W (k.val + 1) (by omega)
        (by omega), ← suffixProd_def]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt Seps)ᵀ (CFC.sqrt Seps), hSeps_mul]
  · split_ifs with hk0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, prefixProd_zero]; simp
    · rw [prefixProd_def, prefixProdAux_transformBoundaryWeights hD _ _ W k.val (by omega) k.isLt,
        ← prefixProd_def, ← trace_mul_transpose_self]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt Sx) (CFC.sqrt Sx)ᵀ, hSx.sqrt_mul_transpose_sqrt]

lemma weightedTraceSum_transformBoundaryWeights_sharpness {D : ℕ} (hD : 2 ≤ D)
    {dims : ℕ → ℕ} (W : WeightTuple D dims)
    {Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ} (hSx : Sx.PosSemidef) :
    weightedTraceSum (transformBoundaryWeights hD 1 (CFC.sqrt Sx) W)
      (dims D : ℝ) Sx.trace = linearNetSharpness W Sx := by
  have h1_psd : (1 : Matrix (Fin (dims D)) (Fin (dims D)) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) = 1 :=
    (CFC.sqrt_eq_iff 1 1 (Matrix.nonneg_iff_posSemidef.mpr h1_psd)
      (Matrix.nonneg_iff_posSemidef.mpr h1_psd)).mpr (Matrix.mul_one 1)
  have h := weightedTraceSum_transformBoundaryWeights_fluctuation hD W hSx h1_psd
  rw [hsqrt1, Matrix.trace_one, Fintype.card_fin] at h
  rw [h, linearNetFluctuation_def, linearNetSharpness_def]; simp

lemma posDef_trace_pos {n : ℕ} (hn : 0 < n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : 0 < S.trace := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htr : S.trace = ∑ i : Fin n, hS.isHermitian.eigenvalues i := by
    simpa using hS.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]; exact Finset.sum_pos (fun i _ ↦ hS.eigenvalues_pos i) Finset.univ_nonempty

lemma posDef_sqrt_isUnit_det {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det := by
  have hsq : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef)]
  exact isUnit_iff_ne_zero.mpr fun h ↦ by rw [h, zero_mul] at hsq; linarith [hS.det_pos]

lemma posDef_sqrt_mul_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (posDef_sqrt_isUnit_det hS)

lemma posDef_sqrt_inv_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 := Matrix.nonsing_inv_mul _ (posDef_sqrt_isUnit_det hS)

lemma sqrt_inv_transpose {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  have hH : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hT : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
  rw [Matrix.transpose_nonsing_inv, hT]

lemma posDef_sqrt_inv_mul_sqrt_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hmul : S * ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹) = 1 := by
    conv_lhs =>
      arg 1; rw [← CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef)]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt S) (CFC.sqrt S)⁻¹, posDef_sqrt_mul_inv hS,
      Matrix.one_mul, posDef_sqrt_mul_inv hS]
  calc (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹
      = (S⁻¹ * S) * ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹) := by
          rw [Matrix.nonsing_inv_mul S hSu, Matrix.one_mul]
    _ = S⁻¹ := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]

lemma pos_of_orthonormal_cols {m r : ℕ} [Nonempty (Fin r)]
    {L : Matrix (Fin m) (Fin r) ℝ} (hL : Lᵀ * L = 1) : 0 < m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  obtain ⟨i₀⟩ := ‹Nonempty (Fin r)›
  have h1 := congrArg (fun M ↦ M i₀ i₀) hL; simp [Matrix.mul_apply] at h1

lemma pos_of_orthonormal_rows {n r : ℕ} [Nonempty (Fin r)]
    {R : Matrix (Fin r) (Fin n) ℝ} (hR : R * Rᵀ = 1) : 0 < n :=
  pos_of_orthonormal_cols (by simpa using hR : (Rᵀ)ᵀ * Rᵀ = 1)

end Papers.arxiv_2602_05065

end
