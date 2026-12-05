module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2607_00844.Defs

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular Value Inequalities (`arXiv:2607.00844v1`)

This module establishes the matrix singular value inequalities from Horn–Johnson and Grcar used in
`arXiv:2607.00844v1` (Appendix Sections G and I):

- **Horn–Johnson singular value perturbation and product bounds (`lem:horn`)**:
  `horn_singularValue_sub_le_add`, `singularValue_mul_le_mul_spectralNorm`,
  `singularValue_mul_le_spectralNorm_mul`, and `horn_singularValue_mul_transpose_le`.
- **Grcar full-rank product lower bounds (`lem:grcar`)**:
  `grcar_minPosSingularValue_mul_ge` and `grcar_spectralNorm_mul_ge`, together with full-row-rank
  specializations phrased directly in terms of `Matrix.singularValue`.

## Main declarations

- `Papers.«arxiv-2607.00844».horn_singularValue_sub_le_add`
- `Papers.«arxiv-2607.00844».singularValue_mul_le_mul_spectralNorm`
- `Papers.«arxiv-2607.00844».singularValue_mul_le_spectralNorm_mul`
- `Papers.«arxiv-2607.00844».horn_singularValue_mul_transpose_le`
- `Papers.«arxiv-2607.00844».grcar_minPosSingularValue_mul_ge`
- `Papers.«arxiv-2607.00844».singularValue_mul_ge_of_rank_eq_row`
- `Papers.«arxiv-2607.00844».grcar_spectralNorm_mul_ge`
- `Papers.«arxiv-2607.00844».singularValue_mul_spectralNorm_le_spectralNorm_mul`

## Source correspondence

- `appendix.tex` (`\label{lem:horn}`, `\label{lem:horn(c)}`, `\label{lem:horn(d)}`):
  Horn–Johnson perturbation and multiplicative upper bounds (`appendix.tex:436-448`).
- `appendix.tex` (`\label{lem:grcar}`, `\label{lem:grcar(a)}`, `\label{lem:grcar(c)}`):
  Grcar multiplicative lower bounds for products with full-column or full-row rank factors
  (`appendix.tex:539-546`).

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2607_00844

section PrivateHelpers

private lemma mul_toEuclideanLin_eq {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma toEuclideanLin_injective_of_rank_eq_col {m n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix m n ℝ} (hMr : M.rank = Fintype.card n) :
    Function.Injective M.toEuclideanLin := by
  have hinj : Function.Injective M.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective M).mp hMr
  intro x y hxy
  have hv : M *ᵥ x.ofLp = M *ᵥ y.ofLp := by
    ext i
    exact congrArg (fun z : EuclideanSpace ℝ m ↦ z.ofLp i) hxy
  have hxy' := hinj hv
  ext i
  exact congrFun hxy' i

end PrivateHelpers

/-! ### 1. Horn–Johnson Singular Value Inequalities (`lem:horn`) -/

section Horn

/-- Weyl perturbation bound (`lem:horn(c)`, `appendix.tex:445`):
`σ_k(M) - ‖N‖ ≤ σ_k(M + N)` for all `k`. -/
theorem horn_singularValue_sub_le_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M N : Matrix m n ℝ) (k : ℕ) :
    M.singularValue k - Matrix.spectralNorm N ≤ (M + N).singularValue k := by
  have h := Matrix.abs_singularValue_sub_le (M + N) M k
  rw [add_sub_cancel_left] at h
  linarith [neg_le_abs ((M + N).singularValue k - M.singularValue k)]

/-- Specialized `lem:horn(c)` at the bottom singular index `q - 1 = min |m| |n| - 1`. -/
theorem horn_singularValue_add_ge_min {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M N : Matrix m n ℝ) :
    M.singularValue (min (Fintype.card m) (Fintype.card n) - 1) - Matrix.spectralNorm N ≤
      (M + N).singularValue (min (Fintype.card m) (Fintype.card n) - 1) :=
  horn_singularValue_sub_le_add M N _

/-- Left-spectral singular value product upper bound:
`σ_k(A B) ≤ ‖A‖ · σ_k(B)` for arbitrary conformable matrices and any index `k`. -/
theorem singularValue_mul_le_spectralNorm_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (k : ℕ) :
    (A * B).singularValue k ≤ Matrix.spectralNorm A * B.singularValue k := by
  rw [Matrix.singularValue_def, Matrix.singularValue_def,
    show (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin from
      LinearMap.ext (mul_toEuclideanLin_eq A B)]
  exact LinearMap.singularValues_comp_le A.toEuclideanLin B.toEuclideanLin
    (fun y ↦ Matrix.norm_toEuclideanLin_le_spectralNorm A y) k

/-- Right-spectral singular value product upper bound:
`σ_k(A B) ≤ σ_k(A) · ‖B‖` for arbitrary conformable matrices and any index `k`. -/
theorem singularValue_mul_le_mul_spectralNorm {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (k : ℕ) :
    (A * B).singularValue k ≤ A.singularValue k * Matrix.spectralNorm B := by
  classical
  calc (A * B).singularValue k
      = (A * B)ᵀ.singularValue k := (Matrix.singularValue_transpose _ k).symm
    _ = (Bᵀ * Aᵀ).singularValue k := by rw [Matrix.transpose_mul]
    _ ≤ Matrix.spectralNorm Bᵀ * Aᵀ.singularValue k :=
        singularValue_mul_le_spectralNorm_mul Bᵀ Aᵀ k
    _ = A.singularValue k * Matrix.spectralNorm B := by
        rw [Matrix.spectralNorm_transpose, Matrix.singularValue_transpose, mul_comm]

/-- Literal `lem:horn(d)` (`appendix.tex:446`): for `N, M ∈ ℝ^{n × m}` and `q = min n m`,
`σ_q(N Mᵀ) ≤ σ_q(N) ‖M‖`. -/
theorem horn_singularValue_mul_transpose_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (N M : Matrix n m ℝ) :
    (N * Mᵀ).singularValue (min (Fintype.card n) (Fintype.card m) - 1) ≤
      N.singularValue (min (Fintype.card n) (Fintype.card m) - 1) * Matrix.spectralNorm M := by
  simpa only [Matrix.spectralNorm_transpose] using
    singularValue_mul_le_mul_spectralNorm N Mᵀ (min (Fintype.card n) (Fintype.card m) - 1)

end Horn

/-! ### 2. Smallest Positive Singular Value Helpers & Grcar Bounds (`lem:grcar`) -/

section Grcar

theorem minPosSingularValue_eq_singularValue_of_rank_eq_row {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] {A : Matrix p q ℝ} (hA : A.rank = Fintype.card p) :
    A.minPosSingularValue = A.singularValue (Fintype.card p - 1) := by
  rw [Matrix.minPosSingularValue_def, ← Matrix.singularValue_def, hA]

theorem minPosSingularValue_eq_singularValue_of_rank_eq_col {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] {A : Matrix p q ℝ} (hA : A.rank = Fintype.card q) :
    A.minPosSingularValue = A.singularValue (Fintype.card q - 1) := by
  rw [Matrix.minPosSingularValue_def, ← Matrix.singularValue_def, hA]

@[simp] theorem minPosSingularValue_transpose {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    Aᵀ.minPosSingularValue = A.minPosSingularValue := by
  rw [Matrix.minPosSingularValue_def, Matrix.minPosSingularValue_def, Matrix.rank_transpose,
    ← Matrix.singularValue_def, ← Matrix.singularValue_def, Matrix.singularValue_transpose]

theorem minSingularValue_eq_singularValue {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (A : Matrix p q ℝ) :
    A.minSingularValue = A.singularValue (Fintype.card q - 1) := by
  rw [Matrix.minSingularValue_def, ← Matrix.singularValue_def]

private lemma rank_mul_eq_right_of_rank_eq_col {p q r : Type*} [Fintype q] [Fintype r]
    {M : Matrix p q ℝ} {N : Matrix q r ℝ}
    (hM : M.rank = Fintype.card q) : (M * N).rank = N.rank :=
  Matrix.rank_mul_eq_right_of_rank_eq_card M N hM

theorem rank_mul_eq_left_of_rank_eq_row {p q r : Type*} [Finite p] [Fintype q] [Fintype r]
    {M : Matrix p q ℝ} {N : Matrix q r ℝ}
    (hN : N.rank = Fintype.card q) : (M * N).rank = M.rank := by
  have := Fintype.ofFinite p
  rw [← Matrix.rank_transpose (M * N), Matrix.transpose_mul,
    rank_mul_eq_right_of_rank_eq_col (by rwa [Matrix.rank_transpose]), Matrix.rank_transpose]

private lemma grcar_minPos_left_full_col {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r] {M : Matrix p q ℝ} {N : Matrix q r ℝ}
    (hMN : M * N ≠ 0) (hMr : M.rank = Fintype.card q) :
    M.minPosSingularValue * N.minPosSingularValue ≤ (M * N).minPosSingularValue := by
  have hM_inj : Function.Injective M.toEuclideanLin := toEuclideanLin_injective_of_rank_eq_col hMr
  have hM_eq : M.minPosSingularValue = M.minSingularValue :=
    Matrix.minPosSingularValue_eq_minSingularValue_of_injective hM_inj
  have hpos_sv : 0 < (M * N).minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hMN
  have hpos_lt : (M * N).rank - 1 < (M * N).rank := by
    rw [Matrix.minPosSingularValue_def] at hpos_sv
    have hsv_pos : 0 < (M * N).singularValue ((M * N).rank - 1) := by
      rw [Matrix.singularValue_def]; exact hpos_sv
    exact (Matrix.singularValue_pos_iff (M * N) ((M * N).rank - 1)).mp hsv_pos
  have hrank_le : (M * N).rank ≤ Fintype.card r := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact (LinearMap.finrank_range_le _).trans_eq (finrank_euclideanSpace (𝕜 := ℝ))
  have hi₀ : (M * N).rank - 1 < Module.finrank ℝ (EuclideanSpace ℝ r) := by
    rw [finrank_euclideanSpace]
    exact lt_of_lt_of_le hpos_lt hrank_le
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ r)) := ⟨(M * N).rank - 1, hi₀⟩
  let A : EuclideanSpace ℝ r →ₗ[ℝ] EuclideanSpace ℝ p := (M * N).toEuclideanLin
  let v : EuclideanSpace ℝ r := A.rightSingularBasis i₀
  have hv_norm : ‖v‖ = 1 := A.rightSingularBasis.orthonormal.norm_eq_one i₀
  have hsing : A.singularValues i₀ = (M * N).minPosSingularValue :=
    (Matrix.minPosSingularValue_def (M * N)).symm
  have hv_apply : ‖A v‖ = (M * N).minPosSingularValue := by
    change ‖A (A.rightSingularBasis i₀)‖ = _
    rw [A.norm_apply_rightSingularBasis i₀, hsing]
  have hv_orthA : v ∈ (LinearMap.ker A)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hhy : A y = 0 := LinearMap.mem_ker.mp hy
    have hadj := congrArg (fun z ↦ ⟪y, z⟫_ℝ) (A.adjoint_comp_self_rightSingularBasis i₀)
    have hL : ⟪y, (LinearMap.adjoint A ∘ₗ A) (A.rightSingularBasis i₀)⟫_ℝ = 0 := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hhy, inner_zero_left]
    rw [hL] at hadj
    change (0 : ℝ) = ⟪y, (A.singularValues i₀ ^ 2 : ℝ) • v⟫_ℝ at hadj
    rw [inner_smul_right] at hadj
    rw [hsing] at hadj
    rcases mul_eq_zero.mp hadj.symm with hsq | hy0
    · exact absurd (sq_eq_zero_iff.mp hsq) hpos_sv.ne'
    · exact hy0
  have hker : LinearMap.ker A = LinearMap.ker N.toEuclideanLin := by
    ext x
    simp only [LinearMap.mem_ker, A, mul_toEuclideanLin_eq]
    constructor
    · intro hx; exact hM_inj (hx.trans (map_zero M.toEuclideanLin).symm)
    · intro hx; rw [hx, map_zero]
  have hv_orthN : v ∈ (LinearMap.ker N.toEuclideanLin)ᗮ := hker ▸ hv_orthA
  have hN := Matrix.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker N hv_orthN
  have hM := Matrix.minSingularValue_mul_norm_le M (N.toEuclideanLin v)
  rw [hv_norm, mul_one] at hN
  rw [hM_eq, ← hv_apply, mul_toEuclideanLin_eq M N v]
  calc M.minSingularValue * N.minPosSingularValue
      ≤ M.minSingularValue * ‖N.toEuclideanLin v‖ :=
        mul_le_mul_of_nonneg_left hN (Matrix.minSingularValue_nonneg M)
    _ ≤ ‖M.toEuclideanLin (N.toEuclideanLin v)‖ := hM

/-- **Grcar's lower bound for smallest positive singular values (`lem:grcar(a)`,
`appendix.tex:543`)**: if `M * N ≠ 0` and either `M` has full column rank or `N` has full row
rank, then `σ_*(M) σ_*(N) ≤ σ_*(MN)`. -/
theorem grcar_minPosSingularValue_mul_ge {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r]
    {M : Matrix p q ℝ} {N : Matrix q r ℝ} (hMN : M * N ≠ 0)
    (hfull : M.rank = Fintype.card q ∨ N.rank = Fintype.card q) :
    M.minPosSingularValue * N.minPosSingularValue ≤ (M * N).minPosSingularValue := by
  classical
  rcases hfull with hM | hN
  · exact grcar_minPos_left_full_col hMN hM
  · have hMN_T : Nᵀ * Mᵀ ≠ 0 := by
      intro h0
      apply hMN
      rw [← Matrix.transpose_transpose (M * N), Matrix.transpose_mul, h0, Matrix.transpose_zero]
    have hNT : Nᵀ.rank = Fintype.card q := by rwa [Matrix.rank_transpose]
    have h := grcar_minPos_left_full_col hMN_T hNT
    rw [minPosSingularValue_transpose, minPosSingularValue_transpose, mul_comm,
      ← Matrix.transpose_mul, minPosSingularValue_transpose] at h
    exact h

/-- Direct `Matrix.singularValue` specialization of `lem:grcar(a)` when both factors have full
row rank on nonempty row spaces (`appendix.tex:560-563`). -/
theorem singularValue_mul_ge_of_rank_eq_row {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r] [Nonempty p]
    {M : Matrix p q ℝ} {N : Matrix q r ℝ}
    (hM : M.rank = Fintype.card p) (hN : N.rank = Fintype.card q) :
    M.singularValue (Fintype.card p - 1) * N.singularValue (Fintype.card q - 1) ≤
      (M * N).singularValue (Fintype.card p - 1) := by
  classical
  have hrank : (M * N).rank = Fintype.card p :=
    (rank_mul_eq_left_of_rank_eq_row hN).trans hM
  have hMN : M * N ≠ 0 := by
    intro h0
    have hzero : (M * N).rank = 0 := by rw [h0, Matrix.rank_zero]
    have hpos : 0 < Fintype.card p := Fintype.card_pos
    omega
  have h := grcar_minPosSingularValue_mul_ge hMN (Or.inr hN)
  rwa [minPosSingularValue_eq_singularValue_of_rank_eq_row hM,
    minPosSingularValue_eq_singularValue_of_rank_eq_row hN,
    minPosSingularValue_eq_singularValue_of_rank_eq_row hrank] at h

/-- **Grcar's spectral-norm lower bound (`lem:grcar(c)`, `appendix.tex:544`)**: if `N` has full
row rank, then `σ_*(N) ‖M‖ ≤ ‖MN‖`. -/
theorem grcar_spectralNorm_mul_ge {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r]
    {M : Matrix p q ℝ} {N : Matrix q r ℝ} (hN : N.rank = Fintype.card q) :
    N.minPosSingularValue * Matrix.spectralNorm M ≤ Matrix.spectralNorm (M * N) := by
  classical
  by_cases hpos : 0 < N.minPosSingularValue
  · have hNT : Nᵀ.rank = Fintype.card q := by rwa [Matrix.rank_transpose]
    have hNT_inj : Function.Injective Nᵀ.toEuclideanLin :=
      toEuclideanLin_injective_of_rank_eq_col hNT
    have hNT_eq : N.minPosSingularValue = Nᵀ.minSingularValue := by
      rw [← minPosSingularValue_transpose N,
        Matrix.minPosSingularValue_eq_minSingularValue_of_injective hNT_inj]
    have hMspec : Matrix.spectralNorm M ≤ Matrix.spectralNorm (M * N) / N.minPosSingularValue := by
      rw [← Matrix.spectralNorm_transpose M]
      refine (Matrix.spectralNorm_le_iff
        (div_nonneg (Matrix.spectralNorm_nonneg _) hpos.le)).mpr fun x ↦ ?_
      have h1 : N.minPosSingularValue * ‖Mᵀ.toEuclideanLin x‖ ≤
          ‖Nᵀ.toEuclideanLin (Mᵀ.toEuclideanLin x)‖ := by
        rw [hNT_eq]
        exact Matrix.minSingularValue_mul_norm_le Nᵀ (Mᵀ.toEuclideanLin x)
      have h2 : ‖Nᵀ.toEuclideanLin (Mᵀ.toEuclideanLin x)‖ ≤
          Matrix.spectralNorm (M * N) * ‖x‖ := by
        rw [← mul_toEuclideanLin_eq Nᵀ Mᵀ x, ← Matrix.transpose_mul]
        calc ‖(M * N)ᵀ.toEuclideanLin x‖
            ≤ Matrix.spectralNorm (M * N)ᵀ * ‖x‖ :=
              Matrix.norm_toEuclideanLin_le_spectralNorm _ x
          _ = Matrix.spectralNorm (M * N) * ‖x‖ := by
              rw [Matrix.spectralNorm_transpose]
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith [h1, h2]
    calc N.minPosSingularValue * Matrix.spectralNorm M
        = Matrix.spectralNorm M * N.minPosSingularValue := mul_comm _ _
      _ ≤ Matrix.spectralNorm (M * N) := (le_div_iff₀ hpos).mp hMspec
  · have h0 : N.minPosSingularValue = 0 :=
      le_antisymm (not_lt.mp hpos) (Matrix.minPosSingularValue_nonneg N)
    rw [h0, zero_mul]
    exact Matrix.spectralNorm_nonneg _

/-- Direct `Matrix.singularValue` specialization of `lem:grcar(c)` when `N` has full row rank. -/
theorem singularValue_mul_spectralNorm_le_spectralNorm_mul {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    {M : Matrix p q ℝ} {N : Matrix q r ℝ} (hN : N.rank = Fintype.card q) :
    N.singularValue (Fintype.card q - 1) * Matrix.spectralNorm M ≤ Matrix.spectralNorm (M * N) := by
  classical
  simpa only [minPosSingularValue_eq_singularValue_of_rank_eq_row hN] using
    grcar_spectralNorm_mul_ge (M := M) hN

end Grcar

end Papers.arxiv_2607_00844
