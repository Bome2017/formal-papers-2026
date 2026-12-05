module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2609_08066.BlockGlobalDefs
public import TauCeti.Analysis.InnerProductSpace.CourantFischer

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Gram Commutator, Inter-Block Overlap Recurrence, and Additional Ritz Values

Formalizes the Gram commutator `ℰ = T G - G T`, the inter-block overlap recurrence with an
earlier physical Ritz subspace, Theorem `\label{thm:additional-ritz-values}` (via Courant–Fischer
applied to `(T - c I)^2`), and orthogonal basis equivariance of `W_Z` from `arXiv:2609.08066`
under standard Lean axioms.

## Main declarations
- `ritzResidualMat`, `ritzGram`, `ritzGramCommutator`, `ritzGramCommutator_eq_residual`,
  `block_overlap_recurrence_step`, `block_overlap_recurrence_init`, `block_overlap_recurrence`.
- `ritzOverlapResZ`, `ritzOverlapKZ`, `ritzOverlapWZ`, `ritzOverlapRadius`,
  `additional_ritz_identity`, `transpose_mul_QW_eq_zero`, `fromCols_isOrthonormalCols_of_orth`,
  `ritzOverlapRadius_eq_spectralNorm_fromCols`, `ritzOverlapRadius_mono_le`,
  `exists_leading_singular_triplets`, `additional_ritz_values_interval`,
  `additional_ritz_values_physical_overlap`, `additional_ritz_values`.
- `ritzOverlapWZ_mul_orth`, `range_ritzOverlapWZ_mul_orth`, `rank_ritzOverlapWZ_mul_orth`,
  `singularValue_ritzOverlapWZ_mul_orth`, `spectralNorm_ritzOverlapWZ_mul_orth`,
  `ritzOverlapWZ_mul_transpose_mul_orth`, `IsThresholdedLeftSingularSubspace`,
  `isThresholdedLeftSingularSubspace_unique_of_mul_transpose_eq`,
  `thresholdedLeftSingularSubspace`, `thresholdedLeftSingularSubspace_spec`,
  `thresholdedLeftSingularSubspace_ritzOverlapWZ_mul_orth`.

## Source correspondence
- `main.tex` (`arXiv:2609.08066`), Section 6.3
  (`\label{eq:ritz-gram-commutator}`, `\label{eq:ritz-commutator-residual}`,
  `\label{eq:block-overlap-recurrence}`, `\label{thm:additional-ritz-values}`,
  `\label{eq:additional-ritz-definitions}`–`\label{eq:additional-ritz-physical-overlap}`, and
  orthogonal basis invariance `W_{ZO} = W_Z O`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2609_08066

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section PrivateLinHelpers
private lemma mul_toEuclideanLin_eq {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix l m ℝ) (N : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp M N).symm

private lemma inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Mᵀ = Mᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial M).symm
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma one_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
end PrivateLinHelpers

/-! ### Gram Commutator and Inter-Block Overlap Recurrence -/

section GramCommutatorAndOverlap

/-- Residual matrix `ℛ = A V - V T` (`\label{eq:ritz-gram-commutator}`). -/
def ritzResidualMat {ν ι : Type*} [Fintype ν] [Fintype ι]
    (A : Matrix ν ν ℝ) (V : Matrix ν ι ℝ) (T : Matrix ι ι ℝ) : Matrix ν ι ℝ := A * V - V * T

theorem ritzResidualMat_def {ν ι : Type*} [Fintype ν] [Fintype ι]
    (A : Matrix ν ν ℝ) (V : Matrix ν ι ℝ) (T : Matrix ι ι ℝ) :
    ritzResidualMat A V T = A * V - V * T := by rfl

/-- Gram matrix `G = Vᵀ V` (`\label{eq:ritz-gram-commutator}`). -/
def ritzGram {ν ι : Type*} [Fintype ν] (V : Matrix ν ι ℝ) : Matrix ι ι ℝ := Vᵀ * V

theorem ritzGram_def {ν ι : Type*} [Fintype ν] (V : Matrix ν ι ℝ) :
    ritzGram V = Vᵀ * V := by rfl

theorem ritzGram_isSymm {ν ι : Type*} [Fintype ν] (V : Matrix ν ι ℝ) :
    (ritzGram V).IsSymm := by
  rw [ritzGram_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Gram commutator `ℰ = T G - G T` where `G = Vᵀ V` (`\label{eq:ritz-gram-commutator}`). -/
def ritzGramCommutator {ν ι : Type*} [Fintype ν] [Fintype ι]
    (V : Matrix ν ι ℝ) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ := T * ritzGram V - ritzGram V * T

theorem ritzGramCommutator_def {ν ι : Type*} [Fintype ν] [Fintype ι]
    (V : Matrix ν ι ℝ) (T : Matrix ι ι ℝ) :
    ritzGramCommutator V T = T * ritzGram V - ritzGram V * T := by rfl

/-- Commutator-residual identity (`\label{eq:ritz-commutator-residual}`):
for symmetric `A` and `T`, `T (Vᵀ V) - (Vᵀ V) T = Vᵀ ℛ - ℛᵀ V`. -/
theorem ritzGramCommutator_eq_residual {ν ι : Type*} [Fintype ν] [Fintype ι]
    {A : Matrix ν ν ℝ} (hA : A.IsSymm) {T : Matrix ι ι ℝ} (hT : T.IsSymm)
    (V : Matrix ν ι ℝ) :
    ritzGramCommutator V T = Vᵀ * ritzResidualMat A V T - (ritzResidualMat A V T)ᵀ * V := by
  rw [ritzGramCommutator_def, ritzGram_def, ritzResidualMat_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub, Matrix.transpose_mul, hA.eq,
    hT.eq, Matrix.mul_assoc]
  abel

/-- Single-step inter-block overlap recurrence (`\label{eq:block-overlap-recurrence}`):
given `A Y0 = Y0 Θ0 + R_Y0` with `A` and `Θ0` symmetric and a normalized block step
`A V_i = V_{i-1} B_iᵀ + V_i A_i + V_{i+1} B_{i+1} + F_i`, the overlap blocks `C_j = Y0ᵀ V_j`
satisfy `C_{i+1} B_{i+1} = Θ0 C_i - C_i A_i - C_{i-1} B_iᵀ + R_Y0ᵀ V_i - Y0ᵀ F_i`. -/
theorem block_overlap_recurrence_step {n d0 rPrev rCur rNext : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Y0 : Matrix (Fin n) (Fin d0) ℝ} {Theta0 : Matrix (Fin d0) (Fin d0) ℝ}
    (hTheta0 : Theta0.IsSymm) {RY0 : Matrix (Fin n) (Fin d0) ℝ}
    (hY0 : A * Y0 = Y0 * Theta0 + RY0)
    {VPrev : Matrix (Fin n) (Fin rPrev) ℝ} {VCur : Matrix (Fin n) (Fin rCur) ℝ}
    {VNext : Matrix (Fin n) (Fin rNext) ℝ}
    {BCur : Matrix (Fin rCur) (Fin rPrev) ℝ} {ACur : Matrix (Fin rCur) (Fin rCur) ℝ}
    {BNext : Matrix (Fin rNext) (Fin rCur) ℝ} {FCur : Matrix (Fin n) (Fin rCur) ℝ}
    (hRec : A * VCur = VPrev * BCurᵀ + VCur * ACur + VNext * BNext + FCur) :
    (Y0ᵀ * VNext) * BNext = Theta0 * (Y0ᵀ * VCur) - (Y0ᵀ * VCur) * ACur -
      (Y0ᵀ * VPrev) * BCurᵀ + RY0ᵀ * VCur - Y0ᵀ * FCur := by
  have hY0T : Y0ᵀ * A = Theta0 * Y0ᵀ + RY0ᵀ := by
    have htr := congrArg Matrix.transpose hY0
    rwa [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul, hA.eq, hTheta0.eq]
      at htr
  have hmul : Theta0 * (Y0ᵀ * VCur) + RY0ᵀ * VCur =
      (Y0ᵀ * VPrev) * BCurᵀ + (Y0ᵀ * VCur) * ACur + (Y0ᵀ * VNext) * BNext + Y0ᵀ * FCur := by
    calc Theta0 * (Y0ᵀ * VCur) + RY0ᵀ * VCur
        = (Theta0 * Y0ᵀ + RY0ᵀ) * VCur := by simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = Y0ᵀ * (A * VCur) := by rw [← hY0T, Matrix.mul_assoc]
      _ = _ := by rw [hRec]; simp only [Matrix.mul_add, Matrix.mul_assoc]
  ext a b
  have h := congrFun (congrFun hmul a) b
  simp only [Matrix.add_apply, Matrix.sub_apply] at h ⊢
  linarith

/-- Initial step of the inter-block overlap recurrence (`\label{eq:block-overlap-recurrence}`):
when `V_0 = 0` (`C_0 = 0`), we have `C_0 B_1ᵀ = 0` and
`C_2 B_2 = Θ0 C_1 - C_1 A_1 + R_Y0ᵀ V_1 - Y0ᵀ F_1`. -/
theorem block_overlap_recurrence_init {n d0 r0 r1 r2 : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Y0 : Matrix (Fin n) (Fin d0) ℝ} {Theta0 : Matrix (Fin d0) (Fin d0) ℝ}
    (hTheta0 : Theta0.IsSymm) {RY0 : Matrix (Fin n) (Fin d0) ℝ}
    (hY0 : A * Y0 = Y0 * Theta0 + RY0)
    {V1 : Matrix (Fin n) (Fin r1) ℝ} {V2 : Matrix (Fin n) (Fin r2) ℝ}
    (B1 : Matrix (Fin r1) (Fin r0) ℝ) {A1 : Matrix (Fin r1) (Fin r1) ℝ}
    {B2 : Matrix (Fin r2) (Fin r1) ℝ} {F1 : Matrix (Fin n) (Fin r1) ℝ}
    (hRec : A * V1 = V1 * A1 + V2 * B2 + F1) :
    (Y0ᵀ * (0 : Matrix (Fin n) (Fin r0) ℝ)) * B1ᵀ = 0 ∧
      (Y0ᵀ * V2) * B2 = Theta0 * (Y0ᵀ * V1) - (Y0ᵀ * V1) * A1 + RY0ᵀ * V1 - Y0ᵀ * F1 := by
  refine ⟨by simp, ?_⟩
  have hstep := block_overlap_recurrence_step hA hTheta0 hY0
    (VPrev := (0 : Matrix (Fin n) (Fin r0) ℝ)) (BCur := B1)
    (by simpa only [Matrix.zero_mul, zero_add] using hRec)
  simpa only [Matrix.mul_zero, Matrix.zero_mul, sub_zero] using hstep

private lemma global_block_column_recurrence {n k s : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} {T : Matrix (BlockIdx r) (BlockIdx r) ℝ}
    (hT : T.IsSymm) (hTri : IsBlockTridiag T)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    {i : Fin k} (hi : (i : ℕ) + 1 < k) :
    let Vb : ∀ l : Fin k, Matrix (Fin n) (Fin (r l)) ℝ := fun l ↦ V * blockInj r l
    A * Vb i =
      (if _ : 0 < (i : ℕ) then
        Vb ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ *
          (blockSubmatrix T i ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)ᵀ
      else 0) +
      Vb i * blockSubmatrix T i i +
      Vb ⟨(i : ℕ) + 1, hi⟩ * blockSubmatrix T ⟨(i : ℕ) + 1, hi⟩ i +
      F * blockInj r i := by
  intro Vb
  have hine : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) ≠ i := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hmul := congrArg (· * blockInj r i) hRec
  have hEk : (W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ) * blockInj r i = 0 := by
    rw [Matrix.mul_assoc, blockInj_transpose_mul_ne hine, Matrix.mul_zero]
  have hVT : (V * T) * blockInj r i = ∑ l : Fin k, Vb l * blockSubmatrix T l i := by
    calc (V * T) * blockInj r i
        = V * ((∑ l : Fin k, blockInj r l * (blockInj r l)ᵀ) * T * blockInj r i) := by
          rw [sum_blockInj_mul_transpose, Matrix.one_mul, Matrix.mul_assoc]
      _ = ∑ l : Fin k, Vb l * blockSubmatrix T l i := by
          rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [blockSubmatrix_def]; simp only [Vb, Matrix.mul_assoc]
  let ip : Fin k := ⟨(i : ℕ) + 1, hi⟩
  let im (h0 : 0 < (i : ℕ)) : Fin k := ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
  have h_ip_ne_i : ip ≠ i := fun h ↦ by
    have := congrArg Fin.val h; dsimp [ip] at this; omega
  have h_im_ne_ip : ∀ h0 : 0 < (i : ℕ), im h0 ≠ ip := fun h0 h ↦ by
    have := congrArg Fin.val h; dsimp [ip, im] at this; omega
  have h_im_ne_i : ∀ h0 : 0 < (i : ℕ), im h0 ≠ i := fun h0 h ↦ by
    have := congrArg Fin.val h; dsimp [im] at this; omega
  have hsplit : ∀ l : Fin k, Vb l * blockSubmatrix T l i =
      (if l = ip then Vb ip * blockSubmatrix T ip i else 0) +
      (if l = i then Vb i * blockSubmatrix T i i else 0) +
      (if h0 : 0 < (i : ℕ) then
        if l = im h0 then Vb (im h0) * (blockSubmatrix T i (im h0))ᵀ else 0 else 0) := fun l ↦ by
    rcases eq_or_ne l ip with rfl | hl1
    · simp [h_ip_ne_i, fun h0 ↦ (h_im_ne_ip h0).symm]
    · rcases eq_or_ne l i with rfl | hli
      · simp [hl1, fun h0 ↦ (h_im_ne_i h0).symm]
      · by_cases h0 : 0 < (i : ℕ)
        · rcases eq_or_ne l (im h0) with rfl | hlp
          · have hsub_tr : blockSubmatrix T (im h0) i = (blockSubmatrix T i (im h0))ᵀ := by
              rw [← blockSubmatrix_transpose, hT.eq]
            simp [hl1, hli, h0, hsub_tr]
          · have htr : (l : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (l : ℕ) := by
              have h1 : (l : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hl1 (Fin.ext h)
              have h2 : (l : ℕ) ≠ (i : ℕ) := fun h ↦ hli (Fin.ext h)
              have h3 : (l : ℕ) ≠ (i : ℕ) - 1 := fun h ↦ hlp (Fin.ext h)
              omega
            simp [hl1, hli, h0, hlp, hTri.blockSubmatrix_eq_zero htr]
        · have htr : (l : ℕ) + 1 < (i : ℕ) ∨ (i : ℕ) + 1 < (l : ℕ) := by
            have h1 : (l : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hl1 (Fin.ext h)
            have h2 : (l : ℕ) ≠ (i : ℕ) := fun h ↦ hli (Fin.ext h)
            omega
          simp [hl1, hli, h0, hTri.blockSubmatrix_eq_zero htr]
  have hsum : (∑ l : Fin k, Vb l * blockSubmatrix T l i) =
      (if h0 : 0 < (i : ℕ) then Vb (im h0) * (blockSubmatrix T i (im h0))ᵀ else 0) +
      Vb i * blockSubmatrix T i i + Vb ip * blockSubmatrix T ip i := by
    rw [Finset.sum_congr rfl fun l _ ↦ hsplit l, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs with h0
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; abel
    · simp; abel
  rw [Matrix.add_mul, Matrix.add_mul, hEk, add_zero, hVT, hsum, Matrix.mul_assoc] at hmul
  exact hmul

/-- Global multi-block inter-block overlap recurrence (`\label{eq:block-overlap-recurrence}`)
derived from `A V = V T + W H E_kᵀ + F`, including `C_0 B_1ᵀ = 0` at `i = 0`. -/
theorem block_overlap_recurrence {n k s d0 : ℕ} {r : Fin k → ℕ} (hk : 0 < k)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {T : Matrix (BlockIdx r) (BlockIdx r) ℝ} (hT : T.IsSymm) (hTri : IsBlockTridiag T)
    {V : Matrix (Fin n) (BlockIdx r) ℝ} {W : Matrix (Fin n) (Fin s) ℝ}
    {H : Matrix (Fin s) (Fin (r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) ℝ}
    {F : Matrix (Fin n) (BlockIdx r) ℝ}
    (hRec : A * V = V * T + W * H * (blockInj r ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)ᵀ + F)
    {Y0 : Matrix (Fin n) (Fin d0) ℝ} {Theta0 : Matrix (Fin d0) (Fin d0) ℝ}
    (hTheta0 : Theta0.IsSymm) {RY0 : Matrix (Fin n) (Fin d0) ℝ}
    (hY0 : A * Y0 = Y0 * Theta0 + RY0) {i : Fin k} (hi : (i : ℕ) + 1 < k) :
    let C : ∀ l : Fin k, Matrix (Fin d0) (Fin (r l)) ℝ := fun l ↦ Y0ᵀ * (V * blockInj r l)
    let ip : Fin k := ⟨(i : ℕ) + 1, hi⟩
    C ip * blockSubmatrix T ip i = Theta0 * C i - C i * blockSubmatrix T i i -
      (if _ : 0 < (i : ℕ) then
        C ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ *
          (blockSubmatrix T i ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)ᵀ
      else 0) + RY0ᵀ * (V * blockInj r i) - Y0ᵀ * (F * blockInj r i) := by
  intro C ip
  have hcol := global_block_column_recurrence hk hT hTri hRec hi
  by_cases h0 : 0 < (i : ℕ)
  · simp only [h0, ↓reduceDIte] at hcol ⊢
    exact block_overlap_recurrence_step hA hTheta0 hY0 hcol
  · simp only [h0, ↓reduceDIte, zero_add] at hcol ⊢
    simpa only [sub_zero] using
      (block_overlap_recurrence_init hA hTheta0 hY0 (0 : Matrix (Fin (r i)) (Fin 0) ℝ) hcol).2

end GramCommutatorAndOverlap

/-! ### Theorem `thm:additional-ritz-values` -/

section AdditionalRitzValues

/-- Projected-subspace residual `R_Z = (T - c I) Z` (`\label{eq:additional-ritz-definitions}`). -/
def ritzOverlapResZ {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : Matrix ι ι ℝ) (c : ℝ) (Z : Matrix ι (Fin d) ℝ) : Matrix ι (Fin d) ℝ :=
  (T - c • 1) * Z

theorem ritzOverlapResZ_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : Matrix ι ι ℝ) (c : ℝ) (Z : Matrix ι (Fin d) ℝ) :
    ritzOverlapResZ T c Z = (T - c • 1) * Z := by rfl

/-- Restricted Gram matrix `K_Z = Zᵀ G Z` (`\label{eq:additional-ritz-definitions}`). -/
def ritzOverlapKZ {ι : Type*} [Fintype ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := Zᵀ * G * Z

theorem ritzOverlapKZ_def {ι : Type*} [Fintype ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) : ritzOverlapKZ G Z = Zᵀ * G * Z := by rfl

/-- Orthogonal overlap matrix `W_Z = (I - Z Zᵀ) G Z` (`\label{eq:additional-ritz-definitions}`). -/
def ritzOverlapWZ {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) : Matrix ι (Fin d) ℝ := (1 - Z * Zᵀ) * G * Z

theorem ritzOverlapWZ_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) :
    ritzOverlapWZ G Z = (1 - Z * Zᵀ) * G * Z := by rfl

theorem ritzOverlapWZ_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) :
    ritzOverlapWZ G Z = G * Z - Z * ritzOverlapKZ G Z := by
  rw [ritzOverlapWZ_def, ritzOverlapKZ_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

theorem mul_eq_mul_ritzOverlapKZ_add_ritzOverlapWZ {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) :
    G * Z = Z * ritzOverlapKZ G Z + ritzOverlapWZ G Z := by
  rw [ritzOverlapWZ_eq_sub]; abel

theorem transpose_mul_ritzOverlapWZ {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) {Z : Matrix ι (Fin d) ℝ} (hZ : Z.IsOrthonormalCols) :
    Zᵀ * ritzOverlapWZ G Z = 0 := by
  rw [ritzOverlapWZ_eq_sub, ritzOverlapKZ_def, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc Zᵀ Z, Matrix.isOrthonormalCols_iff.mp hZ, Matrix.one_mul, sub_self]

/-- Algebraic overlap residual identity (`\label{eq:additional-ritz-identity}`):
`(T - c I) W_Z = (T G - G T) Z + G R_Z - R_Z K_Z`. -/
theorem additional_ritz_identity {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T G : Matrix ι ι ℝ) (c : ℝ) (Z : Matrix ι (Fin d) ℝ) :
    (T - c • 1) * ritzOverlapWZ G Z = (T * G - G * T) * Z +
      G * ritzOverlapResZ T c Z - ritzOverlapResZ T c Z * ritzOverlapKZ G Z := by
  rw [ritzOverlapWZ_eq_sub, ritzOverlapResZ_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc]
  abel

/-- Gram-commutator form of `\label{eq:additional-ritz-identity}` for `G = ritzGram V`. -/
theorem additional_ritz_identity_gram {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (T : Matrix ι ι ℝ) (V : Matrix ν ι ℝ) (c : ℝ) (Z : Matrix ι (Fin d) ℝ) :
    (T - c • 1) * ritzOverlapWZ (ritzGram V) Z = ritzGramCommutator V T * Z +
      ritzGram V * ritzOverlapResZ T c Z - ritzOverlapResZ T c Z * ritzOverlapKZ (ritzGram V) Z :=
  additional_ritz_identity T (ritzGram V) c Z

/-- Subspace residual radius `ε_Z` from `\label{eq:additional-ritz-radius}`. -/
noncomputable def ritzOverlapRadius {ι : Type*} [Fintype ι] [DecidableEq ι] {d t : ℕ}
    (T G : Matrix ι ι ℝ) (c : ℝ) (Z : Matrix ι (Fin d) ℝ)
    (PW : Matrix (Fin d) (Fin t) ℝ) (SigmaW : Matrix (Fin t) (Fin t) ℝ) : ℝ :=
  let RZ := ritzOverlapResZ T c Z
  let KZ := ritzOverlapKZ G Z
  let E := T * G - G * T
  Matrix.spectralNorm (Matrix.fromCols RZ ((E * Z + G * RZ - RZ * KZ) * PW * SigmaW⁻¹))

theorem ritzOverlapRadius_def {ι : Type*} [Fintype ι] [DecidableEq ι] {d t : ℕ}
    (T G : Matrix ι ι ℝ) (c : ℝ) (Z : Matrix ι (Fin d) ℝ)
    (PW : Matrix (Fin d) (Fin t) ℝ) (SigmaW : Matrix (Fin t) (Fin t) ℝ) :
    ritzOverlapRadius T G c Z PW SigmaW =
      Matrix.spectralNorm (Matrix.fromCols (ritzOverlapResZ T c Z)
        (((T * G - G * T) * Z + G * ritzOverlapResZ T c Z -
          ritzOverlapResZ T c Z * ritzOverlapKZ G Z) * PW * SigmaW⁻¹)) := by rfl

private lemma isDiag_mul_inv_self {t : ℕ} {SigmaW : Matrix (Fin t) (Fin t) ℝ}
    (hDiag : SigmaW.IsDiag) (hPos : ∀ i : Fin t, 0 < SigmaW i i) : SigmaW * SigmaW⁻¹ = 1 := by
  have hR : SigmaW * Matrix.diagonal (fun i ↦ (SigmaW i i)⁻¹) = 1 := by
    rw [← hDiag.diagonal_diag, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]
    exact mul_inv_cancel₀ (hPos i).ne'
  rwa [Matrix.inv_eq_right_inv hR]

private lemma QW_eq_WZ_mul_PW_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {d t : ℕ}
    {G : Matrix ι ι ℝ} {Z : Matrix ι (Fin d) ℝ} {PW : Matrix (Fin d) (Fin t) ℝ}
    {QW : Matrix ι (Fin t) ℝ} {SigmaW : Matrix (Fin t) (Fin t) ℝ}
    (hWZP : ritzOverlapWZ G Z * PW = QW * SigmaW)
    (hSigma_diag : SigmaW.IsDiag) (hSigma_pos : ∀ i : Fin t, 0 < SigmaW i i) :
    QW = ritzOverlapWZ G Z * PW * SigmaW⁻¹ := by
  calc QW = QW * (SigmaW * SigmaW⁻¹) := by
          rw [isDiag_mul_inv_self hSigma_diag hSigma_pos, Matrix.mul_one]
    _ = ritzOverlapWZ G Z * PW * SigmaW⁻¹ := by rw [← Matrix.mul_assoc, ← hWZP]

/-- Orthogonality of `Z` and the leading left singular vectors `Q_W` (`Zᵀ Q_W = 0`). -/
theorem transpose_mul_QW_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d t : ℕ}
    (G : Matrix ι ι ℝ) {Z : Matrix ι (Fin d) ℝ} (hZ : Z.IsOrthonormalCols)
    {PW : Matrix (Fin d) (Fin t) ℝ} {QW : Matrix ι (Fin t) ℝ}
    {SigmaW : Matrix (Fin t) (Fin t) ℝ}
    (hWZP : ritzOverlapWZ G Z * PW = QW * SigmaW)
    (hSigma_diag : SigmaW.IsDiag) (hSigma_pos : ∀ i : Fin t, 0 < SigmaW i i) :
    Zᵀ * QW = 0 := by
  rw [QW_eq_WZ_mul_PW_mul_inv hWZP hSigma_diag hSigma_pos, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, transpose_mul_ritzOverlapWZ G hZ, Matrix.zero_mul, Matrix.zero_mul]

/-- If `Z` and `Q_W` have orthonormal columns and `Zᵀ Q_W = 0`, then `[Z Q_W]` has orthonormal
columns. -/
theorem fromCols_isOrthonormalCols_of_orth {ι α β : Type*} [Fintype ι] [DecidableEq α]
    [DecidableEq β] {Z : Matrix ι α ℝ} {QW : Matrix ι β ℝ}
    (hZ : Z.IsOrthonormalCols) (hQW : QW.IsOrthonormalCols) (horth : Zᵀ * QW = 0) :
    (Matrix.fromCols Z QW).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
    Matrix.isOrthonormalCols_iff.mp hZ, Matrix.isOrthonormalCols_iff.mp hQW, horth]
  have horthT : QWᵀ * Z = 0 := by
    have htr := congrArg Matrix.transpose horth
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using htr
  rw [horthT, Matrix.fromBlocks_one]

/-- Direct residual evaluation of the radius (`main.tex:3828`):
`ε_Z = ‖(T - c I) [Z Q_W]‖_2`. -/
theorem ritzOverlapRadius_eq_spectralNorm_fromCols {ι : Type*} [Fintype ι] [DecidableEq ι] {d t : ℕ}
    (T G : Matrix ι ι ℝ) (c : ℝ) (Z : Matrix ι (Fin d) ℝ)
    {PW : Matrix (Fin d) (Fin t) ℝ} {QW : Matrix ι (Fin t) ℝ}
    {SigmaW : Matrix (Fin t) (Fin t) ℝ}
    (hWZP : ritzOverlapWZ G Z * PW = QW * SigmaW)
    (hSigma_diag : SigmaW.IsDiag) (hSigma_pos : ∀ i : Fin t, 0 < SigmaW i i) :
    ritzOverlapRadius T G c Z PW SigmaW =
      Matrix.spectralNorm ((T - c • 1) * Matrix.fromCols Z QW) := by
  have hQW := QW_eq_WZ_mul_PW_mul_inv hWZP hSigma_diag hSigma_pos
  have hTQW : (T - c • 1) * QW =
      ((T * G - G * T) * Z + G * ritzOverlapResZ T c Z -
        ritzOverlapResZ T c Z * ritzOverlapKZ G Z) * PW * SigmaW⁻¹ := by
    rw [hQW, ← Matrix.mul_assoc _ _ SigmaW⁻¹, ← Matrix.mul_assoc _ _ PW,
      additional_ritz_identity]
  rw [ritzOverlapRadius_def, Matrix.mul_fromCols, ← ritzOverlapResZ_def, hTQW]

/-- Monotonicity of `ε_Z` in the number of retained leading singular triplets `t₁ ≤ t₂`
(`main.tex:3831-3832`). -/
theorem ritzOverlapRadius_mono_le {ι : Type*} [Fintype ι] [DecidableEq ι] {d t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (T G : Matrix ι ι ℝ) (c : ℝ) (Z : Matrix ι (Fin d) ℝ)
    {PW₁ : Matrix (Fin d) (Fin t₁) ℝ} {QW₁ : Matrix ι (Fin t₁) ℝ}
    {SigmaW₁ : Matrix (Fin t₁) (Fin t₁) ℝ}
    (hWZP₁ : ritzOverlapWZ G Z * PW₁ = QW₁ * SigmaW₁)
    (hS₁_diag : SigmaW₁.IsDiag) (hS₁_pos : ∀ i : Fin t₁, 0 < SigmaW₁ i i)
    {PW₂ : Matrix (Fin d) (Fin t₂) ℝ} {QW₂ : Matrix ι (Fin t₂) ℝ}
    {SigmaW₂ : Matrix (Fin t₂) (Fin t₂) ℝ}
    (hWZP₂ : ritzOverlapWZ G Z * PW₂ = QW₂ * SigmaW₂)
    (hS₂_diag : SigmaW₂.IsDiag) (hS₂_pos : ∀ i : Fin t₂, 0 < SigmaW₂ i i)
    (hSub : QW₁ = QW₂ *
      Matrix.of fun (i : Fin t₂) (j : Fin t₁) ↦ if i.1 = j.1 then (1 : ℝ) else 0) :
    ritzOverlapRadius T G c Z PW₁ SigmaW₁ ≤ ritzOverlapRadius T G c Z PW₂ SigmaW₂ := by
  rw [ritzOverlapRadius_eq_spectralNorm_fromCols T G c Z hWZP₁ hS₁_diag hS₁_pos,
    ritzOverlapRadius_eq_spectralNorm_fromCols T G c Z hWZP₂ hS₂_diag hS₂_pos]
  let J : Matrix (Fin t₂) (Fin t₁) ℝ :=
    Matrix.of fun (i : Fin t₂) (j : Fin t₁) ↦ if i.1 = j.1 then 1 else 0
  have hJ : J.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Fin.castLE ht a)]
    · simp [J, Fin.ext_iff]
    · intro x _ hx; simp [J, show x.1 ≠ a.1 from fun h ↦ hx (Fin.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  let B : Matrix (Fin d ⊕ Fin t₂) (Fin d ⊕ Fin t₁) ℝ := Matrix.fromBlocks 1 0 0 J
  have hB : B.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.isOrthonormalCols_iff.mp hJ,
      Matrix.fromBlocks_one]
  have hcols : Matrix.fromCols Z QW₁ = Matrix.fromCols Z QW₂ * B := by
    rw [hSub]
    ext a (b | b)
    · simp [B, Matrix.mul_apply, Matrix.one_apply]
    · simp [B, J, Matrix.mul_apply]
  rw [hcols, ← Matrix.mul_assoc]
  exact (Matrix.spectralNorm_mul_le _ _).trans
    (mul_le_of_le_one_right (Matrix.spectralNorm_nonneg _) hB.spectralNorm_le_one)

/-- Existence of `t ≤ W.rank` leading singular triplets `W P_W = Q_W Σ_W` and
`Wᵀ Q_W = P_W Σ_W` with `P_W`, `Q_W` having orthonormal columns and `Σ_W` diagonal positive. -/
theorem exists_leading_singular_triplets {ι : Type*} [Fintype ι] {d t : ℕ}
    (W : Matrix ι (Fin d) ℝ) (ht : t ≤ W.rank) :
    ∃ (PW : Matrix (Fin d) (Fin t) ℝ) (QW : Matrix ι (Fin t) ℝ) (SigmaW : Matrix (Fin t) (Fin t) ℝ),
      W * PW = QW * SigmaW ∧ Wᵀ * QW = PW * SigmaW ∧
        PW.IsOrthonormalCols ∧ QW.IsOrthonormalCols ∧ SigmaW.IsDiag ∧
        (∀ i : Fin t, SigmaW i i = W.singularValue i.1) ∧ (∀ i : Fin t, 0 < SigmaW i i) := by
  classical
  let L := W.toEuclideanLin
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hrank_le : W.rank ≤ d := by simpa using W.rank_le_card_width
  let idx : Fin t → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 ((ht.trans hrank_le).trans_eq hdim.symm)⟩
  let PW : Matrix (Fin d) (Fin t) ℝ :=
    Matrix.of fun row j ↦ (L.rightSingularBasis (idx j)).ofLp row
  let QW : Matrix ι (Fin t) ℝ :=
    Matrix.of fun row j ↦ (L.leftSingularVector (idx j)).ofLp row
  let SigmaW : Matrix (Fin t) (Fin t) ℝ := Matrix.diagonal fun j ↦ W.singularValue j.1
  have hSV_pos : ∀ j : Fin t, 0 < W.singularValue j.1 := fun j ↦
    Matrix.singularValue_pos_of_lt_rank (lt_of_lt_of_le j.2 ht)
  have hPW : PW.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j
    have hin : (PWᵀ * PW) i j = ⟪L.rightSingularBasis (idx i), L.rightSingularBasis (idx j)⟫_ℝ := by
      simp only [PW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply', conj_trivial]
    rw [Matrix.one_apply, hin, orthonormal_iff_ite.mp L.rightSingularBasis.orthonormal]
    simp [idx, Fin.ext_iff]
  have hQW : QW.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j
    have hin : (QWᵀ * QW) i j = ⟪L.leftSingularVector (idx i), L.leftSingularVector (idx j)⟫_ℝ := by
      simp only [QW, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply', conj_trivial]
    rw [Matrix.one_apply, hin, L.inner_leftSingularVector]
    have hne : L.singularValues (idx i).1 ≠ 0 := (hSV_pos i).ne'
    simp [idx, hne, Fin.ext_iff]
  have hWZP : W * PW = QW * SigmaW := by
    ext row j
    have hcol : (W * PW) row j = (L (L.rightSingularBasis (idx j))).ofLp row := by
      simp only [Matrix.mul_apply, PW, Matrix.of_apply]; rfl
    rw [hcol, L.apply_rightSingularBasis (idx j), PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Finset.sum_eq_single j
        (fun x _ hx ↦ by simp only [SigmaW, Matrix.diagonal_apply_ne _ hx, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp only [QW, SigmaW, Matrix.of_apply, Matrix.diagonal_apply_eq, Matrix.singularValue_def,
      idx, L, RCLike.ofReal_alg, smul_eq_mul, mul_one]
    rw [mul_comm]
  have hWZTQ : Wᵀ * QW = PW * SigmaW := by
    have hLadj : Wᵀ.toEuclideanLin = L.adjoint := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial W,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext row j
    have hcol : (Wᵀ * QW) row j = (L.adjoint (L.leftSingularVector (idx j))).ofLp row := by
      rw [← hLadj]; simp only [Matrix.mul_apply, QW, Matrix.of_apply]; rfl
    rw [hcol, L.adjoint_leftSingularVector (idx j), PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Finset.sum_eq_single j
        (fun x _ hx ↦ by simp only [SigmaW, Matrix.diagonal_apply_ne _ hx, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp only [PW, SigmaW, Matrix.of_apply, Matrix.diagonal_apply_eq, Matrix.singularValue_def,
      idx, L, RCLike.ofReal_alg, smul_eq_mul, mul_one]
    rw [mul_comm]
  exact ⟨PW, QW, SigmaW, hWZP, hWZTQ, hPW, hQW, Matrix.isDiag_diagonal _,
    fun i ↦ by simp only [SigmaW, Matrix.diagonal_apply_eq],
    fun i ↦ by simp only [SigmaW, Matrix.diagonal_apply_eq]; exact hSV_pos i⟩

private lemma symmetric_matrix_sq_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x : EuclideanSpace ℝ ι) :
    ⟪(-(B * B)).toEuclideanLin x, x⟫_ℝ = -(‖B.toEuclideanLin x‖ ^ 2) := by
  rw [map_neg Matrix.toEuclideanLin, LinearMap.neg_apply, inner_neg_left,
    mul_toEuclideanLin_eq, inner_toEuclideanLin_transpose, hB.eq, real_inner_self_eq_norm_sq]

/-- Eigenvalue-count bound (`\label{eq:additional-ritz-interval}`) of Theorem
`\label{thm:additional-ritz-values}` via Courant–Fischer on `(T - c I)^2`. -/
theorem additional_ritz_values_interval {ι : Type*} [Fintype ι] [DecidableEq ι] {d t : ℕ}
    {T : Matrix ι ι ℝ} (hT : T.IsSymm) (G : Matrix ι ι ℝ) {Z : Matrix ι (Fin d) ℝ}
    (hZ : Z.IsOrthonormalCols) (c : ℝ)
    {PW : Matrix (Fin d) (Fin t) ℝ} {QW : Matrix ι (Fin t) ℝ}
    {SigmaW : Matrix (Fin t) (Fin t) ℝ} (hdt : 1 ≤ d + t)
    (hWZP : ritzOverlapWZ G Z * PW = QW * SigmaW) (hQW : QW.IsOrthonormalCols)
    (hSigma_diag : SigmaW.IsDiag) (hSigma_pos : ∀ i : Fin t, 0 < SigmaW i i) :
    let hTHerm : T.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hT
    let epsZ := ritzOverlapRadius T G c Z PW SigmaW
    d + t ≤ {j : ι | hTHerm.eigenvalues j ∈ Set.Icc (c - epsZ) (c + epsZ)}.ncard ∧
      d + t ≤ {k : Fin (Fintype.card ι) |
        hTHerm.eigenvalues₀ k ∈ Set.Icc (c - epsZ) (c + epsZ)}.ncard := by
  classical
  intro hTHerm epsZ
  let Q : Matrix ι (Fin d ⊕ Fin t) ℝ := Matrix.fromCols Z QW
  have horth := transpose_mul_QW_eq_zero G hZ hWZP hSigma_diag hSigma_pos
  have hQ := fromCols_isOrthonormalCols_of_orth hZ hQW horth
  have heps : epsZ = Matrix.spectralNorm ((T - c • 1) * Q) :=
    ritzOverlapRadius_eq_spectralNorm_fromCols T G c Z hWZP hSigma_diag hSigma_pos
  let V : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range Q.toEuclideanLin
  have hVdim : Module.finrank ℝ V = d + t := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hQ.rank_eq_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  have hVle : d + t ≤ Fintype.card ι := by
    simpa [hVdim, finrank_euclideanSpace] using Submodule.finrank_le V
  let m := Fintype.card ι; let B : Matrix ι ι ℝ := T - c • 1
  have hB : B.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hT.eq]
  let Smat : Matrix ι ι ℝ := -(B * B)
  have hSmat : Smat.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_mul, hB.eq]
  have hS : Smat.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hSmat
  let k0 : Fin m := ⟨d + t - 1, by omega⟩
  obtain ⟨x, hxV, hx1, hxle⟩ :=
    hS.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank finrank_euclideanSpace k0 V
      (by dsimp only [k0]; omega)
  have hxray : -(epsZ ^ 2) ≤ RCLike.re ⟪Smat.toEuclideanLin x, x⟫_ℝ := by
    obtain ⟨u, rfl⟩ := hxV
    have hu1 : ‖u‖ = 1 := by rwa [hQ.norm_toEuclideanLin] at hx1
    have hBx : ‖B.toEuclideanLin (Q.toEuclideanLin u)‖ ≤ epsZ := by
      rw [← mul_toEuclideanLin_eq]
      simpa only [hu1, mul_one, ← heps, B] using
        Matrix.norm_toEuclideanLin_le_spectralNorm (B * Q) u
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hBx 2
    rw [RCLike.re_to_real, symmetric_matrix_sq_toEuclideanLin hB]; linarith
  have heig_ge : -(epsZ ^ 2) ≤ hS.eigenvalues finrank_euclideanSpace k0 := hxray.trans hxle
  let e0 : Fin m ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin m)
  let f : Fin m → ℝ := fun k ↦ -(hTHerm.eigenvalues (e0 k) - c) ^ 2
  let w : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ ι) :=
    hTHerm.eigenvectorBasis.reindex ((Tuple.sortDesc f).trans e0).symm
  have hw : ∀ k : Fin m, Smat.toEuclideanLin (w k) = (f (Tuple.sortDesc f k)) • w k := fun k ↦ by
    have hwk : w k = hTHerm.eigenvectorBasis (e0 (Tuple.sortDesc f k)) := by simp [w]
    have hTk : T.toEuclideanLin (w k) = hTHerm.eigenvalues (e0 (Tuple.sortDesc f k)) • w k := by
      rw [hwk]; ext a
      exact congrArg (fun v : ι → ℝ ↦ v a)
        (hTHerm.mulVec_eigenvectorBasis (e0 (Tuple.sortDesc f k)))
    have hBk : B.toEuclideanLin (w k) =
        (hTHerm.eigenvalues (e0 (Tuple.sortDesc f k)) - c) • w k := by
      dsimp only [B]
      rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, hTk,
        map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, one_toEuclideanLin_apply, sub_smul]
    have hBBk : (B * B).toEuclideanLin (w k) =
        ((hTHerm.eigenvalues (e0 (Tuple.sortDesc f k)) - c) ^ 2) • w k := by
      rw [mul_toEuclideanLin_eq, hBk, map_smul, hBk, smul_smul, sq]
    rw [map_neg Matrix.toEuclideanLin, LinearMap.neg_apply, hBBk, ← neg_smul]
  rw [hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w (Tuple.antitone_sortDesc f) hw]
    at heig_ge
  have hcard : d + t ≤
      (Finset.univ.filter fun k : Fin m ↦ -(epsZ ^ 2) ≤ (f ∘ Tuple.sortDesc f) k).card := by
    have hlt := (Tuple.lt_card_ge_iff_apply_ge_of_antitone
      (Tuple.antitone_sortDesc f) (j := k0) (a := -(epsZ ^ 2))).mpr heig_ge
    dsimp only [k0] at hlt; omega
  have heps_nn : 0 ≤ epsZ := Matrix.spectralNorm_nonneg _
  have hiff : ∀ x : ℝ, -(epsZ ^ 2) ≤ -(x - c) ^ 2 ↔ x ∈ Set.Icc (c - epsZ) (c + epsZ) := fun x ↦ by
    rw [neg_le_neg_iff, ← Real.sqrt_le_sqrt_iff (sq_nonneg _), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq heps_nn, abs_sub_le_iff, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcard₀ :
      d + t ≤ {k : Fin m | hTHerm.eigenvalues₀ k ∈ Set.Icc (c - epsZ) (c + epsZ)}.ncard := by
    have hbij : (Finset.univ.filter fun k : Fin m ↦ -(epsZ ^ 2) ≤ (f ∘ Tuple.sortDesc f) k).card =
        (Finset.univ.filter fun k : Fin m ↦
          hTHerm.eigenvalues₀ k ∈ Set.Icc (c - epsZ) (c + epsZ)).card :=
      Finset.card_bij (fun k _ ↦ Tuple.sortDesc f k)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, f] at hk ⊢
          rw [← hTHerm.eigenvalues_apply_equivOfCardEq]; exact (hiff _).mp hk)
        (fun _ _ _ _ h ↦ (Tuple.sortDesc f).injective h)
        (fun k hk ↦ ⟨(Tuple.sortDesc f).symm k, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, f,
            Equiv.apply_symm_apply] at hk ⊢
          rw [← hTHerm.eigenvalues_apply_equivOfCardEq] at hk; exact (hiff _).mpr hk,
          (Tuple.sortDesc f).apply_symm_apply k⟩)
    rw [hbij, ← Set.ncard_coe_finset, Finset.coe_filter_univ] at hcard; exact hcard
  have hcard_ι : d + t ≤ {j : ι | hTHerm.eigenvalues j ∈ Set.Icc (c - epsZ) (c + epsZ)}.ncard := by
    have hset : {j : ι | hTHerm.eigenvalues j ∈ Set.Icc (c - epsZ) (c + epsZ)} =
        e0 '' {k : Fin m | hTHerm.eigenvalues₀ k ∈ Set.Icc (c - epsZ) (c + epsZ)} := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hj ↦ ⟨e0.symm j, by rwa [← hTHerm.eigenvalues_apply_equivOfCardEq,
          Equiv.apply_symm_apply], e0.apply_symm_apply j⟩,
        fun ⟨k, hk, h⟩ ↦ h ▸ by rwa [hTHerm.eigenvalues_apply_equivOfCardEq]⟩
    rwa [hset, Set.ncard_image_of_injective _ e0.injective]
  exact ⟨hcard_ι, hcard₀⟩

/-- Physical overlap identity (`\label{eq:additional-ritz-physical-overlap}`):
`(V Z)ᵀ (V Q_W) = P_W Σ_W` for singular triplets `(Q_W, Σ_W, P_W)` of `W_Z`. -/
theorem additional_ritz_values_physical_overlap {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ι] {d t : ℕ} (V : Matrix ν ι ℝ) {Z : Matrix ι (Fin d) ℝ}
    (hZ : Z.IsOrthonormalCols) {PW : Matrix (Fin d) (Fin t) ℝ} {QW : Matrix ι (Fin t) ℝ}
    {SigmaW : Matrix (Fin t) (Fin t) ℝ}
    (hWZP : ritzOverlapWZ (ritzGram V) Z * PW = QW * SigmaW)
    (hWZTQ : (ritzOverlapWZ (ritzGram V) Z)ᵀ * QW = PW * SigmaW)
    (hSigma_diag : SigmaW.IsDiag) (hSigma_pos : ∀ i : Fin t, 0 < SigmaW i i) :
    (V * Z)ᵀ * (V * QW) = PW * SigmaW := by
  have horth := transpose_mul_QW_eq_zero (ritzGram V) hZ hWZP hSigma_diag hSigma_pos
  calc (V * Z)ᵀ * (V * QW)
      = Zᵀ * ritzGram V * QW := by
        rw [ritzGram_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = ((ritzGram V * Z)ᵀ) * QW := by rw [Matrix.transpose_mul, (ritzGram_isSymm V).eq]
    _ = ((Z * ritzOverlapKZ (ritzGram V) Z + ritzOverlapWZ (ritzGram V) Z)ᵀ) * QW := by
        rw [← mul_eq_mul_ritzOverlapKZ_add_ritzOverlapWZ]
    _ = (ritzOverlapKZ (ritzGram V) Z)ᵀ * (Zᵀ * QW) + (ritzOverlapWZ (ritzGram V) Z)ᵀ * QW := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_assoc]
    _ = PW * SigmaW := by rw [horth, Matrix.mul_zero, zero_add, hWZTQ]

/-- **Theorem `\label{thm:additional-ritz-values}`** (`main.tex:3751-3798`). -/
theorem additional_ritz_values {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ι] {d t : ℕ}
    {T : Matrix ι ι ℝ} (hT : T.IsSymm) (V : Matrix ν ι ℝ) {Z : Matrix ι (Fin d) ℝ}
    (hZ : Z.IsOrthonormalCols) (c : ℝ) (ht : 1 ≤ t)
    (ht_rank : t ≤ (ritzOverlapWZ (ritzGram V) Z).rank) :
    let G := ritzGram V; let RZ := ritzOverlapResZ T c Z; let KZ := ritzOverlapKZ G Z
    let WZ := ritzOverlapWZ G Z; let E := ritzGramCommutator V T
    let hTHerm : T.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hT
    (T - c • 1) * WZ = E * Z + G * RZ - RZ * KZ ∧
      ∃ (PW : Matrix (Fin d) (Fin t) ℝ) (QW : Matrix ι (Fin t) ℝ)
        (SigmaW : Matrix (Fin t) (Fin t) ℝ),
        WZ * PW = QW * SigmaW ∧ WZᵀ * QW = PW * SigmaW ∧
        PW.IsOrthonormalCols ∧ QW.IsOrthonormalCols ∧ SigmaW.IsDiag ∧
        (∀ i : Fin t, SigmaW i i = WZ.singularValue i.1) ∧ (∀ i : Fin t, 0 < SigmaW i i) ∧
        Zᵀ * QW = 0 ∧ (Matrix.fromCols Z QW).IsOrthonormalCols ∧
        ritzOverlapRadius T G c Z PW SigmaW =
          Matrix.spectralNorm ((T - c • 1) * Matrix.fromCols Z QW) ∧
        d + t ≤ {j : ι | hTHerm.eigenvalues j ∈
          Set.Icc (c - ritzOverlapRadius T G c Z PW SigmaW)
            (c + ritzOverlapRadius T G c Z PW SigmaW)}.ncard ∧
        d + t ≤ {k : Fin (Fintype.card ι) | hTHerm.eigenvalues₀ k ∈
          Set.Icc (c - ritzOverlapRadius T G c Z PW SigmaW)
            (c + ritzOverlapRadius T G c Z PW SigmaW)}.ncard ∧
        (V * Z)ᵀ * (V * QW) = PW * SigmaW := by
  intro G RZ KZ WZ E hTHerm
  obtain ⟨PW, QW, SigmaW, hWZP, hWZTQ, hPW, hQW, hDiag, hSV, hPos⟩ :=
    exists_leading_singular_triplets WZ ht_rank
  have horth := transpose_mul_QW_eq_zero G hZ hWZP hDiag hPos
  obtain ⟨hι, h0⟩ := additional_ritz_values_interval hT G hZ c
    (ht.trans (Nat.le_add_left t d)) hWZP hQW hDiag hPos
  exact ⟨additional_ritz_identity_gram T V c Z, PW, QW, SigmaW, hWZP, hWZTQ, hPW, hQW, hDiag, hSV,
    hPos, horth, fromCols_isOrthonormalCols_of_orth hZ hQW horth,
    ritzOverlapRadius_eq_spectralNorm_fromCols T G c Z hWZP hDiag hPos, hι, h0,
    additional_ritz_values_physical_overlap V hZ hWZP hWZTQ hDiag hPos⟩

end AdditionalRitzValues

/-! ### Orthogonal Basis Equivariance of `W_Z` -/

section OrthogonalBasisInvariance

/-- Equivariance `W_{Z O} = W_Z O` under right orthogonal change of basis `O` (`main.tex:3836`). -/
theorem ritzOverlapWZ_mul_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) {O : Matrix (Fin d) (Fin d) ℝ}
    (hO_right : O * Oᵀ = 1) : ritzOverlapWZ G (Z * O) = ritzOverlapWZ G Z * O := by
  rw [ritzOverlapWZ_def, ritzOverlapWZ_def, Matrix.transpose_mul, Matrix.mul_assoc Z O,
    ← Matrix.mul_assoc O Oᵀ, hO_right, Matrix.one_mul, ← Matrix.mul_assoc]

/-- Range invariance of `W_Z` under orthogonal basis change `Z ↦ Z O`. -/
theorem range_ritzOverlapWZ_mul_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) {O : Matrix (Fin d) (Fin d) ℝ}
    (hO_right : O * Oᵀ = 1) :
    LinearMap.range (ritzOverlapWZ G (Z * O)).toEuclideanLin =
      LinearMap.range (ritzOverlapWZ G Z).toEuclideanLin := by
  rw [ritzOverlapWZ_mul_orth G Z hO_right]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; exact ⟨O.toEuclideanLin x, (mul_toEuclideanLin_eq _ O x).symm⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨Oᵀ.toEuclideanLin x, ?_⟩
    rw [← mul_toEuclideanLin_eq, Matrix.mul_assoc, hO_right, Matrix.mul_one]

/-- Rank invariance of `W_Z` under orthogonal basis change `Z ↦ Z O`. -/
theorem rank_ritzOverlapWZ_mul_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) {O : Matrix (Fin d) (Fin d) ℝ}
    (hO_right : O * Oᵀ = 1) : (ritzOverlapWZ G (Z * O)).rank = (ritzOverlapWZ G Z).rank := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, range_ritzOverlapWZ_mul_orth G Z hO_right,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- Singular-value invariance of `W_Z` under orthogonal basis change `Z ↦ Z O`. -/
theorem singularValue_ritzOverlapWZ_mul_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) {O : Matrix (Fin d) (Fin d) ℝ}
    (hO_right : O * Oᵀ = 1) (k : ℕ) :
    (ritzOverlapWZ G (Z * O)).singularValue k = (ritzOverlapWZ G Z).singularValue k := by
  have hOT : Oᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr (by simpa using hO_right)
  rw [ritzOverlapWZ_mul_orth G Z hO_right, ← Matrix.transpose_transpose O]
  exact hOT.singularValue_mul_transpose_right _ k

/-- Spectral-norm invariance of `W_Z` under orthogonal basis change `Z ↦ Z O`. -/
theorem spectralNorm_ritzOverlapWZ_mul_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) {O : Matrix (Fin d) (Fin d) ℝ}
    (hO_right : O * Oᵀ = 1) :
    Matrix.spectralNorm (ritzOverlapWZ G (Z * O)) = Matrix.spectralNorm (ritzOverlapWZ G Z) := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm, ← Matrix.singularValue_zero_eq_spectralNorm,
    singularValue_ritzOverlapWZ_mul_orth G Z hO_right 0]

/-- Invariance of `W_Z W_Zᵀ` under orthogonal basis change `Z ↦ Z O`. -/
theorem ritzOverlapWZ_mul_transpose_mul_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) {O : Matrix (Fin d) (Fin d) ℝ}
    (hO_right : O * Oᵀ = 1) :
    ritzOverlapWZ G (Z * O) * (ritzOverlapWZ G (Z * O))ᵀ =
      ritzOverlapWZ G Z * (ritzOverlapWZ G Z)ᵀ := by
  rw [ritzOverlapWZ_mul_orth G Z hO_right, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc O Oᵀ, hO_right, Matrix.one_mul]

/-- Predicate characterizing the thresholded left singular subspace retaining all singular
values of `M` strictly above `τ` (`0 ≤ τ`). -/
def IsThresholdedLeftSingularSubspace {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (M : Matrix ι (Fin d) ℝ) (τ : ℝ) (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Prop :=
  (∀ x ∈ S, (M * Mᵀ).toEuclideanLin x ∈ S) ∧
  (∀ x ∈ S, x ≠ 0 → τ * ‖x‖ < ‖Mᵀ.toEuclideanLin x‖) ∧
  (∀ y ∈ Sᗮ, ‖Mᵀ.toEuclideanLin y‖ ≤ τ * ‖y‖)

private lemma mem_orthogonal_of_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) {S : Submodule ℝ E}
    (hS : ∀ x ∈ S, B x ∈ S) {z : E} (hz : z ∈ Sᗮ) : B z ∈ Sᗮ := fun x hx ↦ by
  rw [← hB x z]; exact hz (B x) (hS x hx)

private lemma norm_transpose_toEuclideanLin_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (M : Matrix ι (Fin d) ℝ) (x : EuclideanSpace ℝ ι) :
    ‖Mᵀ.toEuclideanLin x‖ ^ 2 = ⟪(M * Mᵀ).toEuclideanLin x, x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose,
    Matrix.transpose_transpose, ← mul_toEuclideanLin_eq, real_inner_comm]

/-- Uniqueness of the thresholded left singular subspace (`main.tex:3839-3840`):
two matrices sharing `M₁ * M₁ᵀ = M₂ * M₂ᵀ` have identical thresholded left singular subspaces
for every `τ ≥ 0`. -/
theorem isThresholdedLeftSingularSubspace_unique_of_mul_transpose_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d₁ d₂ : ℕ}
    {M₁ : Matrix ι (Fin d₁) ℝ} {M₂ : Matrix ι (Fin d₂) ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hMM : M₁ * M₁ᵀ = M₂ * M₂ᵀ) {S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hS₁ : IsThresholdedLeftSingularSubspace M₁ τ S₁)
    (hS₂ : IsThresholdedLeftSingularSubspace M₂ τ S₂) : S₁ = S₂ := by
  have hB_sym : (M₁ * M₁ᵀ).toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]))
  have hnorm_eq : ∀ x, ‖M₂ᵀ.toEuclideanLin x‖ = ‖M₁ᵀ.toEuclideanLin x‖ := fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_transpose_toEuclideanLin_sq, norm_transpose_toEuclideanLin_sq, hMM]
  have hle : ∀ {A B : Submodule ℝ (EuclideanSpace ℝ ι)},
      IsThresholdedLeftSingularSubspace M₁ τ A → IsThresholdedLeftSingularSubspace M₁ τ B →
        A ≤ B := fun {A B} hA hB_sub ↦ by
    let Bop : A →ₗ[ℝ] A := (M₁ * M₁ᵀ).toEuclideanLin.restrict hA.1
    have hBop_sym : Bop.IsSymmetric := fun ⟨u, _⟩ ⟨v, _⟩ ↦ hB_sym u v
    let eA : OrthonormalBasis (Fin (Module.finrank ℝ A)) ℝ A := hBop_sym.eigenvectorBasis rfl
    have hsub_mem : ∀ j, ((eA j : A) : EuclideanSpace ℝ ι) ∈ B := fun j ↦ by
      set v : EuclideanSpace ℝ ι := ((eA j : A) : EuclideanSpace ℝ ι)
      set μ : ℝ := hBop_sym.eigenvalues rfl j
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have := eA.norm_eq_one j; rw [show eA j = 0 from Subtype.ext h0, norm_zero] at this
        exact zero_ne_one this
      have hBv : (M₁ * M₁ᵀ).toEuclideanLin v = μ • v :=
        congrArg Subtype.val (hBop_sym.apply_eigenvectorBasis rfl j)
      have hμ_gt : τ ^ 2 < μ := by
        have hsq : τ ^ 2 * ‖v‖ ^ 2 < ‖M₁ᵀ.toEuclideanLin v‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_lt_pow_left₀ (hA.2.1 v (eA j).2 hv_ne) (by positivity) two_ne_zero
        rw [norm_transpose_toEuclideanLin_sq, hBv, inner_smul_left, real_inner_self_eq_norm_sq,
          show ‖v‖ = 1 from eA.norm_eq_one j, conj_trivial] at hsq
        nlinarith
      let y := B.starProjection v; let z := Bᗮ.starProjection v
      have hyz : v = y + z := (Submodule.starProjection_add_starProjection_orthogonal v).symm
      have hsum_eq : ((M₁ * M₁ᵀ).toEuclideanLin y - μ • y) +
          ((M₁ * M₁ᵀ).toEuclideanLin z - μ • z) = 0 := by
        have hBv' := hBv; rw [hyz, map_add, smul_add] at hBv'
        calc ((M₁ * M₁ᵀ).toEuclideanLin y - μ • y) + ((M₁ * M₁ᵀ).toEuclideanLin z - μ • z)
            = ((M₁ * M₁ᵀ).toEuclideanLin y + (M₁ * M₁ᵀ).toEuclideanLin z) -
                (μ • y + μ • z) := by abel
          _ = 0 := sub_eq_zero.mpr hBv'
      have hz_mem_B : (M₁ * M₁ᵀ).toEuclideanLin z - μ • z ∈ B := by
        rw [eq_neg_of_add_eq_zero_right hsum_eq]
        exact B.neg_mem (B.sub_mem (hB_sub.1 y (B.starProjection_apply_mem v))
          (B.smul_mem μ (B.starProjection_apply_mem v)))
      have hz_mem_Bp : (M₁ * M₁ᵀ).toEuclideanLin z - μ • z ∈ Bᗮ :=
        Bᗮ.sub_mem (mem_orthogonal_of_invariant hB_sym hB_sub.1 (Bᗮ.starProjection_apply_mem v))
          (Bᗮ.smul_mem μ (Bᗮ.starProjection_apply_mem v))
      have hz_bot : (M₁ * M₁ᵀ).toEuclideanLin z - μ • z ∈
          (⊥ : Submodule ℝ (EuclideanSpace ℝ ι)) :=
        B.inf_orthogonal_eq_bot ▸ Submodule.mem_inf.mpr ⟨hz_mem_B, hz_mem_Bp⟩
      have hz_eig : (M₁ * M₁ᵀ).toEuclideanLin z = μ • z :=
        sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hz_bot)
      have hle1 := pow_le_pow_left₀ (norm_nonneg _) (hB_sub.2.2 z (Bᗮ.starProjection_apply_mem v)) 2
      rw [norm_transpose_toEuclideanLin_sq, hz_eig, inner_smul_left,
        real_inner_self_eq_norm_sq, mul_pow, conj_trivial] at hle1
      have hnz : ‖z‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr hμ_gt)
      have hz0 : z = 0 :=
        norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg z]) (norm_nonneg z))
      exact (show v = y by rw [hyz, hz0, add_zero]) ▸ B.starProjection_apply_mem v
    intro x hx
    have hx_eq : (⟨x, hx⟩ : A) = ∑ j, ⟪eA j, (⟨x, hx⟩ : A)⟫_ℝ • eA j :=
      (eA.sum_repr' ⟨x, hx⟩).symm
    have hx_val := congrArg Subtype.val hx_eq
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hx_val
    rw [hx_val]; exact B.sum_mem fun j _ ↦ B.smul_mem _ (hsub_mem j)
  exact le_antisymm (hle hS₁ ⟨fun x hx ↦ by rw [hMM]; exact hS₂.1 x hx,
      fun x hx hx0 ↦ by rw [← hnorm_eq x]; exact hS₂.2.1 x hx hx0,
      fun y hy ↦ by rw [← hnorm_eq y]; exact hS₂.2.2 y hy⟩)
    (hle ⟨fun x hx ↦ by rw [hMM]; exact hS₂.1 x hx,
      fun x hx hx0 ↦ by rw [← hnorm_eq x]; exact hS₂.2.1 x hx hx0,
      fun y hy ↦ by rw [← hnorm_eq y]; exact hS₂.2.2 y hy⟩ hS₁)

/-- Canonical thresholded left singular subspace spanned by all left singular vectors of `M`
with singular value strictly above `τ`. -/
noncomputable def thresholdedLeftSingularSubspace {ι : Type*} [Fintype ι] {d : ℕ}
    (M : Matrix ι (Fin d) ℝ) (τ : ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ {u : EuclideanSpace ℝ ι |
    ∃ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
      τ < M.singularValue i.1 ∧ u = M.toEuclideanLin.leftSingularVector i}

/-- For `0 ≤ τ`, `thresholdedLeftSingularSubspace M τ` satisfies
`IsThresholdedLeftSingularSubspace M τ`. -/
theorem thresholdedLeftSingularSubspace_spec {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (M : Matrix ι (Fin d) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsThresholdedLeftSingularSubspace M τ (thresholdedLeftSingularSubspace M τ) := by
  classical
  let L := M.toEuclideanLin
  have hLadj : Mᵀ.toEuclideanLin = L.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hMM : (M * Mᵀ).toEuclideanLin = L ∘ₗ L.adjoint := by
    rw [← hLadj]; exact LinearMap.ext fun x ↦ mul_toEuclideanLin_eq M Mᵀ x
  have hinv : ∀ x ∈ thresholdedLeftSingularSubspace M τ, (M * Mᵀ).toEuclideanLin x ∈
      thresholdedLeftSingularSubspace M τ := fun x hx ↦ by
    change x ∈ Submodule.span ℝ _ at hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, hi, rfl⟩ := hu
      rw [hMM, L.self_comp_adjoint_leftSingularVector i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  let idxSet := Finset.univ.filter fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ↦
    τ < M.singularValue i.1
  have hτ_lt : ∀ i : idxSet, τ < M.singularValue i.1.1 := fun i ↦ by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, idxSet] using i.2
  have hgen_eq : thresholdedLeftSingularSubspace M τ =
      Submodule.span ℝ (Set.range fun i : idxSet ↦ L.leftSingularVector i.1) := by
    apply congrArg (Submodule.span ℝ); ext u
    simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, Finset.mem_filter,
      Finset.mem_univ, true_and, idxSet]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ ↦ ⟨i, hi, h.symm⟩⟩
  have horth_idx : Orthonormal ℝ (fun i : idxSet ↦ L.leftSingularVector i.1) :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      rw [L.inner_leftSingularVector]
      have hne : L.singularValues i.1 ≠ 0 := (lt_of_le_of_lt hτ (hτ_lt i)).ne'
      by_cases hij : i = j
      · subst hij; simp [hne]
      · have hne' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp [hij, hne']
  have hlow : ∀ x ∈ thresholdedLeftSingularSubspace M τ, x ≠ 0 →
      τ * ‖x‖ < ‖Mᵀ.toEuclideanLin x‖ := fun x hx hx0 ↦ by
    rw [hgen_eq] at hx
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx
    have hnorm_sq : ‖∑ i ∈ c.support, c i • L.leftSingularVector i.1‖ ^ 2 =
        ∑ i ∈ c.support, (c i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, horth_idx.1 i]
        simp only [conj_trivial]; ring
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp horth_idx i j,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, mul_zero, mul_zero]
      · intro hi; simp [Finsupp.notMem_support_iff.mp hi]
    have hAdj_sq : ‖Mᵀ.toEuclideanLin (∑ i ∈ c.support, c i • L.leftSingularVector i.1)‖ ^ 2 =
        ∑ i ∈ c.support, (M.singularValue i.1.1) ^ 2 * (c i) ^ 2 := by
      rw [hLadj, map_sum]
      simp_rw [map_smul, L.adjoint_leftSingularVector, ← smul_assoc, smul_eq_mul]
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
          L.rightSingularBasis.orthonormal.1 i.1, Matrix.singularValue_def]
        simp only [conj_trivial, L, RCLike.ofReal_alg, smul_eq_mul, mul_one]; ring
      · intro j _ hji
        have hij : (i.1 : Fin _) ≠ j.1 := fun h ↦ hji (Subtype.ext h).symm
        rw [inner_smul_left, inner_smul_right,
          orthonormal_iff_ite.mp L.rightSingularBasis.orthonormal i.1 j.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero, mul_zero]
      · intro hi; rw [Finsupp.notMem_support_iff.mp hi]; simp only [zero_mul, zero_smul,
          inner_zero_left]
    have hc_ne : c.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hx0 (by simp [Finsupp.support_eq_empty.mp h])
    obtain ⟨i0, hi0⟩ := hc_ne
    have hstrict : ∑ i ∈ c.support, τ ^ 2 * (c i) ^ 2 <
        ∑ i ∈ c.support, (M.singularValue i.1.1) ^ 2 * (c i) ^ 2 :=
      Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ (hτ_lt i).le 2) (sq_nonneg _))
        ⟨i0, hi0, mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hτ_lt i0) hτ two_ne_zero)
          (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi0))⟩
    rw [← Finset.mul_sum, ← hnorm_sq, ← hAdj_sq, ← mul_pow] at hstrict
    exact (sq_lt_sq₀ (mul_nonneg hτ (norm_nonneg _)) (norm_nonneg _)).mp hstrict
  have hup : ∀ y ∈ (thresholdedLeftSingularSubspace M τ)ᗮ,
      ‖Mᵀ.toEuclideanLin y‖ ≤ τ * ‖y‖ := fun y hy ↦ by
    have hy_orth : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
        τ < M.singularValue i.1 → ⟪L.leftSingularVector i, y⟫_ℝ = 0 := fun i hi ↦
      hy (L.leftSingularVector i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hsum_adj : Mᵀ.toEuclideanLin y = ∑ i,
        ⟪L.leftSingularVector i, y⟫_ℝ • M.singularValue i.1 • L.rightSingularBasis i := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [hLadj, L.adjoint_inner_left, L.apply_eq_sum_singularValues_smul, inner_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_left,
        Matrix.singularValue_def, real_inner_comm v, real_inner_comm y]
      simp only [conj_trivial, L, RCLike.ofReal_alg, smul_eq_mul, mul_one]; ring
    have hAdj_sq : ‖Mᵀ.toEuclideanLin y‖ ^ 2 ≤ τ ^ 2 * ‖y‖ ^ 2 := by
      rw [hsum_adj, ← real_inner_self_eq_norm_sq, sum_inner]
      have hterm : ∀ i, ⟪⟪L.leftSingularVector i, y⟫_ℝ • M.singularValue i.1 •
          L.rightSingularBasis i, ∑ j, ⟪L.leftSingularVector j, y⟫_ℝ • M.singularValue j.1 •
          L.rightSingularBasis j⟫_ℝ =
          (M.singularValue i.1) ^ 2 * ‖⟪L.leftSingularVector i, y⟫_ℝ‖ ^ 2 := fun i ↦ by
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
            real_inner_self_eq_norm_sq, L.rightSingularBasis.orthonormal.1 i,
            Real.norm_eq_abs, sq_abs]
          simp only [conj_trivial]; ring
        · intro j _ hji
          rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
            orthonormal_iff_ite.mp L.rightSingularBasis.orthonormal i j,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, mul_zero, mul_zero, mul_zero,
            mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      calc ∑ i, (M.singularValue i.1) ^ 2 * ‖⟪L.leftSingularVector i, y⟫_ℝ‖ ^ 2
          ≤ ∑ i, τ ^ 2 * ‖⟪L.leftSingularVector i, y⟫_ℝ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            by_cases hi : τ < M.singularValue i.1
            · simp [hy_orth i hi]
            · exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (M.singularValue_nonneg _) (not_lt.mp hi) 2) (sq_nonneg _)
        _ = τ ^ 2 * ∑ i, ‖⟪L.leftSingularVector i, y⟫_ℝ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ τ ^ 2 * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (L.sum_norm_inner_leftSingularVector_sq_le y) (sq_nonneg _)
    rw [← mul_pow] at hAdj_sq
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _))).mp hAdj_sq
  exact ⟨hinv, hlow, hup⟩

/-- Basis independence of the thresholded left singular subspace (`main.tex:3839-3840`):
retaining all singular values above a fixed `τ ≥ 0` yields the exact same subspace for `W_{Z O}`
and `W_Z`. -/
theorem thresholdedLeftSingularSubspace_ritzOverlapWZ_mul_orth
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (G : Matrix ι ι ℝ) (Z : Matrix ι (Fin d) ℝ) {O : Matrix (Fin d) (Fin d) ℝ}
    (hO_right : O * Oᵀ = 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    thresholdedLeftSingularSubspace (ritzOverlapWZ G (Z * O)) τ =
      thresholdedLeftSingularSubspace (ritzOverlapWZ G Z) τ :=
  isThresholdedLeftSingularSubspace_unique_of_mul_transpose_eq hτ
    (ritzOverlapWZ_mul_transpose_mul_orth G Z hO_right)
    (thresholdedLeftSingularSubspace_spec _ hτ)
    (thresholdedLeftSingularSubspace_spec _ hτ)

end OrthogonalBasisInvariance

end Papers.arxiv_2609_08066
