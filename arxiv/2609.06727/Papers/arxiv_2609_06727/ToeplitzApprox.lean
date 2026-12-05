module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.SignRegularity.Basic
public import PaperLib.Analysis.Toeplitz.Tridiagonal
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2609_06727.Defs
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Eigenvalue Interlacing, Toeplitz–Sine–Hankel Decomposition, and Hankel Nuclear-Norm Bounds

This module proves the linear-algebraic interlacing and bounded-rank trace stability inequalities,
the discrete sine quadrature diagonalization and operator-norm / nuclear-norm bounds for Toeplitz,
Hankel, exchange, and sine-quadrature matrices, the Toeplitz–sine–Hankel approximation theorem for
even Fourier symbols with finite first moment, and the uniform Hankel nuclear-norm and uniform
Fourier tail bounds, all verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.thm_aux_interlacing`: symmetric finite-rank eigenvalue interlacing.
- `Papers.arxiv_2609_06727.lem_aux_trace_rank`: bounded-rank trace difference estimate for
  positive semidefinite matrices with uniformly bounded spectra.
- `Papers.arxiv_2609_06727.sineQuadMatrix_eq_dstOneMatrix_conj`: DST-I conjugation identity.
- `Papers.arxiv_2609_06727.l2_opNorm_sineQuadMatrix_le`,
  `l2_opNorm_realToeplitzSymbol_le`, `l2_opNorm_hankelSymbolMatrix_le`,
  `l2_opNorm_exchangeMatrix_conj`, `nuclearNorm_exchangeMatrix_conj`: spectral and nuclear norm
  bounds.
- `Papers.arxiv_2609_06727.fourierEvenSymbol`, `fourierEvenTrunc`,
  `toeplitz_sub_sineQuad_eq_hankel_add_exchange_trunc`, `lem_aux_toeplitz`,
  `fourierEvenTrunc_sub_symbol_tail_bound`, `fourierEven_tail_tendsto_zero`,
  `nuclearNorm_hankelSymbolMatrix_le`: exact trigonometric-polynomial decomposition, operator-norm
  approximation error, uniform tail decay, and Hankel nuclear-norm bound.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`):
- Appendix B.1: `\label{thm_aux_interlacing}`,
  `\label{lem_aux_toeplitz}` and its proof (`L1756`–`L1930`).
- Appendix B.2: Hankel nuclear-norm and Fourier-tail estimates (`L2151`–`L2183`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Complex Finset MeasureTheory Matrix
open scoped Real Matrix.Norms.L2Operator

/-! ### 1. Eigenvalue Interlacing and Bounded-Rank Trace Stability -/

private lemma matrix_rank_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : (-M).rank = M.rank := by
  have h1 : (-M).rank ≤ M.rank := by
    have h : -M = (-1 : Matrix (Fin n) (Fin n) ℝ) * M := by simp
    conv_lhs => rw [h]
    exact Matrix.rank_mul_le_right (-1 : Matrix (Fin n) (Fin n) ℝ) M
  have h2 : M.rank ≤ (-M).rank := by
    have h : M = (-1 : Matrix (Fin n) (Fin n) ℝ) * (-M) := by simp
    conv_lhs => rw [h]
    exact Matrix.rank_mul_le_right (-1 : Matrix (Fin n) (Fin n) ℝ) (-M)
  exact le_antisymm h1 h2

/-- Finite-rank perturbation eigenvalue interlacing for real symmetric matrices: if
`(A - B).rank ≤ r` and `i + r ≤ k`, then `λ_k(A) ≤ λ_i(B)` and `λ_k(B) ≤ λ_i(A)`. -/
theorem thm_aux_interlacing {n r : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hrank : (A - B).rank ≤ r)
    {i k : Fin (Fintype.card (Fin n))} (hk : (i : ℕ) + r ≤ k) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ i ∧ hB.eigenvalues₀ k ≤ hA.eigenvalues₀ i := by
  have hrank' : (B - A).rank ≤ r := by
    rw [show B - A = -(A - B) by abel, matrix_rank_neg]; exact hrank
  exact ⟨hA.eigenvalues₀_le_of_rank_sub_le hB hrank hk,
    hB.eigenvalues₀_le_of_rank_sub_le hA hrank' hk⟩

private lemma trace_eq_sum_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    A.trace = ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i := by
  rw [hA.trace_eq_sum_eigenvalues]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun i ↦ by
    simp [Matrix.IsHermitian.eigenvalues]

private lemma sum_eigenvalues₀_sub_le_of_posSemidef_rank_le {n r : ℕ} {c : ℝ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hrank : (A - B).rank ≤ r) (hc : 0 ≤ c)
    (hAc : ∀ i, hA.isHermitian.eigenvalues₀ i ≤ c) :
    (∑ i : Fin (Fintype.card (Fin n)), hA.isHermitian.eigenvalues₀ i) -
      (∑ i : Fin (Fintype.card (Fin n)), hB.isHermitian.eigenvalues₀ i) ≤ (r : ℝ) * c := by
  classical
  let m := Fintype.card (Fin n)
  let sLo : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < r
  let sHi : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ r ≤ (k : ℕ)
  have hsplit : ∑ k : Fin m, hA.isHermitian.eigenvalues₀ k =
      (∑ k ∈ sLo, hA.isHermitian.eigenvalues₀ k) +
      (∑ k ∈ sHi, hA.isHermitian.eigenvalues₀ k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ (k : ℕ) < r)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp [sHi, not_lt]
  have hLo_card : sLo.card ≤ r := by
    have hinj := Finset.card_le_card_of_injOn (s := sLo) (t := Finset.range r)
      (fun k : Fin m ↦ (k : ℕ))
      (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hk).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
    simpa [Finset.card_range] using hinj
  have hLo : ∑ k ∈ sLo, hA.isHermitian.eigenvalues₀ k ≤ (r : ℝ) * c := by
    calc ∑ k ∈ sLo, hA.isHermitian.eigenvalues₀ k
        ≤ ∑ _k ∈ sLo, c := Finset.sum_le_sum fun k _ ↦ hAc k
      _ = (sLo.card : ℝ) * c := by simp
      _ ≤ (r : ℝ) * c := by gcongr
  have hHi : ∑ k ∈ sHi, hA.isHermitian.eigenvalues₀ k ≤
      ∑ i : Fin m, hB.isHermitian.eigenvalues₀ i := by
    let f : Fin m → Fin m := fun k ↦ ⟨(k : ℕ) - r, by omega⟩
    calc ∑ k ∈ sHi, hA.isHermitian.eigenvalues₀ k
        ≤ ∑ k ∈ sHi, hB.isHermitian.eigenvalues₀ (f k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkr : r ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
          exact (thm_aux_interlacing hA.isHermitian hB.isHermitian hrank (by dsimp [f]; omega)).1
      _ = ∑ i ∈ sHi.image f, hB.isHermitian.eigenvalues₀ i := by
          symm; refine Finset.sum_image fun a ha b hb hab ↦ ?_
          have har := (Finset.mem_filter.mp ha).2
          have hbr := (Finset.mem_filter.mp hb).2
          have hval : (a : ℕ) - r = (b : ℕ) - r := congrArg Fin.val hab
          exact Fin.ext (by omega)
      _ ≤ ∑ i : Fin m, hB.isHermitian.eigenvalues₀ i :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ hB.eigenvalues₀_nonneg i
  linarith

/-- Bounded-rank trace difference estimate: if `A` and `B` are positive semidefinite matrices
with `(A - B).rank ≤ r` and all eigenvalues bounded above by `c ≥ 0`, then their eigenvalue sums
and traces differ by at most `r * c`. -/
theorem lem_aux_trace_rank {n r : ℕ} {c : ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hrank : (A - B).rank ≤ r) (hc : 0 ≤ c)
    (hAc : ∀ i, hA.isHermitian.eigenvalues₀ i ≤ c)
    (hBc : ∀ i, hB.isHermitian.eigenvalues₀ i ≤ c) :
    |(∑ i : Fin (Fintype.card (Fin n)), hA.isHermitian.eigenvalues₀ i) -
        (∑ i : Fin (Fintype.card (Fin n)), hB.isHermitian.eigenvalues₀ i)| ≤ (r : ℝ) * c ∧
      |A.trace - B.trace| ≤ (r : ℝ) * c := by
  have hrank' : (B - A).rank ≤ r := by
    rw [show B - A = -(A - B) by abel, matrix_rank_neg]; exact hrank
  have habs := abs_sub_le_iff.mpr
    ⟨sum_eigenvalues₀_sub_le_of_posSemidef_rank_le hA hB hrank hc hAc,
     sum_eigenvalues₀_sub_le_of_posSemidef_rank_le hB hA hrank' hc hBc⟩
  refine ⟨habs, ?_⟩
  rwa [trace_eq_sum_eigenvalues₀ hA.isHermitian, trace_eq_sum_eigenvalues₀ hB.isHermitian]

/-! ### 2. Grid Points, Flip Matrix, and Discrete Sine Quadrature Conjugation -/

private lemma gridPoint_mem_Ioo (n : ℕ) (t : Fin n) :
    0 < gridPoint n t ∧ gridPoint n t < Real.pi := by
  rw [gridPoint_def]
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ht : (t : ℝ) < (n : ℝ) := by exact_mod_cast t.isLt
  refine ⟨div_pos (mul_pos Real.pi_pos (by linarith)) hden, ?_⟩
  rw [div_lt_iff₀ hden]; nlinarith [Real.pi_pos, (Nat.cast_nonneg t.1 : (0 : ℝ) ≤ t.1)]

/-- Every frequency grid point `gridPoint n t` lies in `[-π, π]`. -/
theorem gridPoint_mem_Icc (n : ℕ) (t : Fin n) :
    gridPoint n t ∈ Set.Icc (-Real.pi) Real.pi := by
  have h := gridPoint_mem_Ioo n t
  exact ⟨by linarith [Real.pi_pos], h.2.le⟩

private lemma gridPoint_rev (n : ℕ) (t : Fin n) :
    gridPoint n (Fin.rev t) = ((t.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1) := by
  rw [gridPoint_def, Fin.val_rev, Nat.cast_sub t.isLt]; push_cast; ring

/-- The frequency grid `gridPoint n` is decreasing in the index `t : Fin n`. -/
theorem antitone_gridPoint (n : ℕ) : Antitone (gridPoint n) := by
  intro i j hij
  rw [gridPoint_def, gridPoint_def]
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le) (by positivity)

private lemma exchangeMatrix_conj_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Matrix.exchangeMatrix n ℝ * M * Matrix.exchangeMatrix n ℝ) i j =
      M (Fin.rev i) (Fin.rev j) := by
  rw [Matrix.mul_assoc, Matrix.mul_exchangeMatrix, Matrix.exchangeMatrix_mul]
  simp only [Matrix.submatrix_apply, id_eq]

/-- DST-I diagonalization of the discrete sine quadrature matrix:
`R_n(g) = Q_n diag(g(x_{rev t})) Q_n`. -/
theorem sineQuadMatrix_eq_dstOneMatrix_conj (n : ℕ) (g : ℝ → ℝ) :
    sineQuadMatrix n g =
      dstOneMatrix n * Matrix.diagonal (fun t : Fin n ↦ g (gridPoint n (Fin.rev t))) *
        dstOneMatrix n := by
  ext j k; rw [sineQuadMatrix_apply, Matrix.mul_apply]
  have hrhs : ∑ t : Fin n,
        (dstOneMatrix n * Matrix.diagonal (fun s : Fin n ↦ g (gridPoint n (Fin.rev s)))) j t *
          dstOneMatrix n t k =
      (2 / ((n : ℝ) + 1)) * ∑ t : Fin n,
        g (gridPoint n (Fin.rev t)) *
          Real.sin ((j.1 + 1 : ℝ) * gridPoint n (Fin.rev t)) *
          Real.sin ((k.1 + 1 : ℝ) * gridPoint n (Fin.rev t)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.mul_diagonal, dstOneMatrix_apply, dstOneMatrix_apply,
      discreteSineMode_apply, discreteSineMode_apply, gridPoint_rev]
    have hsq : Real.sqrt (2 / ((n : ℝ) + 1)) * Real.sqrt (2 / ((n : ℝ) + 1)) =
        2 / ((n : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
    have h1 : ((((j.1 + 1) * (t.1 + 1) : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
        (j.1 + 1 : ℝ) * (((t.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)) := by push_cast; ring
    have h2 : ((((t.1 + 1) * (k.1 + 1) : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
        (k.1 + 1 : ℝ) * (((t.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)) := by push_cast; ring
    rw [h1, h2]
    linear_combination
      (g (((t.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)) *
        Real.sin ((j.1 + 1 : ℝ) * (((t.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1))) *
        Real.sin ((k.1 + 1 : ℝ) * (((t.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)))) * hsq
  rw [hrhs]; congr 1
  exact (Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun _ ↦ rfl).symm

/-- The discrete sine quadrature matrix for the constant function `1` is the identity matrix. -/
theorem sineQuadMatrix_one (n : ℕ) : sineQuadMatrix n (fun _ ↦ 1) = 1 := by
  rw [sineQuadMatrix_eq_dstOneMatrix_conj, Matrix.diagonal_one, Matrix.mul_one,
    dstOneMatrix_mul_self]

/-- The discrete sine quadrature matrix is symmetric for every function `g`. -/
theorem isSymm_sineQuadMatrix (n : ℕ) (g : ℝ → ℝ) : (sineQuadMatrix n g).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  simp only [sineQuadMatrix_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `sineQuadMatrix` under pointwise subtraction. -/
theorem sineQuadMatrix_sub (n : ℕ) (g₁ g₂ : ℝ → ℝ) :
    sineQuadMatrix n (fun u ↦ g₁ u - g₂ u) = sineQuadMatrix n g₁ - sineQuadMatrix n g₂ := by
  ext j k
  simp only [sineQuadMatrix_apply, Matrix.sub_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 3. Spectral Operator-Norm and Nuclear-Norm Bounds -/

private lemma l2_opNorm_le_of_abs_dotProduct_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ x y : EuclideanSpace ℝ (Fin n),
      |dotProduct x.ofLp (A *ᵥ y.ofLp)| ≤ M * ‖x‖ * ‖y‖) :
    ‖A‖ ≤ M := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun y ↦ ?_
  set x : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (𝕜 := ℝ) A y
  have hxsq : ‖x‖ ^ 2 ≤ M * ‖x‖ * ‖y‖ := by
    have hinner : ‖x‖ ^ 2 = dotProduct x.ofLp (A *ᵥ y.ofLp) := by
      rw [← real_inner_self_eq_norm_sq, show x = Matrix.toEuclideanCLM (𝕜 := ℝ) A y from rfl,
        Matrix.inner_toEuclideanCLM]
    rw [hinner]; exact (le_abs_self _).trans (h x y)
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]; positivity
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    nlinarith

private lemma l2_opNorm_le_one_of_transpose_mul_self {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    have hdot : dotProduct (U *ᵥ x.ofLp) (U *ᵥ x.ofLp) =
        dotProduct x.ofLp ((Uᵀ * U) *ᵥ x.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
        Matrix.dotProduct_mulVec]
    rw [hdot, hU, Matrix.one_mulVec]
    simpa [Matrix.toEuclideanCLM] using
      (Matrix.inner_toEuclideanCLM (1 : Matrix (Fin n) (Fin n) ℝ) x x).symm
  linarith [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]

private lemma l2_opNorm_conj_of_symm_invol {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hT : Uᵀ = U) (hI : U * U = 1) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖U * M * U‖ = ‖M‖ := by
  have hU1 : ‖U‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self (by rw [hT, hI])
  have hle : ∀ X : Matrix (Fin n) (Fin n) ℝ, ‖U * X * U‖ ≤ ‖X‖ := fun X ↦ by
    calc ‖U * X * U‖ ≤ ‖U * X‖ * ‖U‖ := Matrix.l2_opNorm_mul (U * X) U
      _ ≤ (‖U‖ * ‖X‖) * ‖U‖ := by gcongr; exact Matrix.l2_opNorm_mul U X
      _ ≤ (1 * ‖X‖) * 1 := by gcongr
      _ = ‖X‖ := by ring
  refine le_antisymm (hle M) ?_
  have hback : U * (U * M * U) * U = M := by
    calc U * (U * M * U) * U = (U * U) * M * (U * U) := by simp [Matrix.mul_assoc]
      _ = M := by rw [hI, Matrix.one_mul, Matrix.mul_one]
  simpa only [hback] using hle (U * M * U)

/-- Conjugation by the exchange matrix preserves the Euclidean operator norm. -/
theorem l2_opNorm_exchangeMatrix_conj (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.exchangeMatrix n ℝ * M * Matrix.exchangeMatrix n ℝ‖ = ‖M‖ :=
  l2_opNorm_conj_of_symm_invol (Matrix.exchangeMatrix_transpose n ℝ)
    (Matrix.exchangeMatrix_mul_exchangeMatrix n ℝ) M

/-- Conjugation by the DST-I matrix preserves the Euclidean operator norm. -/
theorem l2_opNorm_dstOneMatrix_conj (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖dstOneMatrix n * M * dstOneMatrix n‖ = ‖M‖ :=
  l2_opNorm_conj_of_symm_invol (isSymm_dstOneMatrix n).eq (dstOneMatrix_mul_self n) M

/-- Conjugation by the exchange matrix preserves the matrix nuclear norm. -/
theorem nuclearNorm_exchangeMatrix_conj (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (Matrix.exchangeMatrix n ℝ * M * Matrix.exchangeMatrix n ℝ) = nuclearNorm M := by
  have hW : (Matrix.exchangeMatrix n ℝ)ᵀ * Matrix.exchangeMatrix n ℝ = 1 := by
    rw [Matrix.exchangeMatrix_transpose, Matrix.exchangeMatrix_mul_exchangeMatrix]
  calc nuclearNorm (Matrix.exchangeMatrix n ℝ * M * Matrix.exchangeMatrix n ℝ)
      = nuclearNorm ((Matrix.exchangeMatrix n ℝ * M) * (Matrix.exchangeMatrix n ℝ)ᵀ) := by
          rw [Matrix.exchangeMatrix_transpose]
    _ = nuclearNorm (Matrix.exchangeMatrix n ℝ * M) :=
        Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hW (Matrix.exchangeMatrix n ℝ * M)
    _ = nuclearNorm M := Matrix.nuclearNorm_mul_left_of_transpose_mul_self hW M

/-- Operator-norm bound for the discrete sine quadrature matrix:
if `|g(x_t)| ≤ M` on all grid points with `M ≥ 0`, then `‖R_n(g)‖ ≤ M`. -/
theorem l2_opNorm_sineQuadMatrix_le {n : ℕ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ t : Fin n, |g (gridPoint n t)| ≤ M) :
    ‖sineQuadMatrix n g‖ ≤ M := by
  rw [sineQuadMatrix_eq_dstOneMatrix_conj, l2_opNorm_dstOneMatrix_conj,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hM]
  intro t; simpa [Real.norm_eq_abs] using hg (Fin.rev t)

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simpa [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, (∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hfi := hf i (Finset.mem_insert_self i t)
    have hft : ∀ j ∈ t, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi (intervalIntegrable_finset_sum_aux t f hft), ih hft]

private lemma continuous_sum_aux {ι α : Type*} {β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun u ↦ ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i t hi ih =>
    have h1 := hf i (Finset.mem_insert_self i t)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun u ↦ ∑ j ∈ insert i t, f j u) = fun u ↦ f i u + ∑ j ∈ t, f j u := by
      funext u; exact Finset.sum_insert hi
    rw [hsum]
    exact Continuous.add h1 h2

/-- Orthogonality of complex exponentials `exp(i m u)` on `[-π, π]`. -/
theorem integral_exp_I_int_mul (m : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ite_true,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · simp only [hm, ite_false]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ))
          (Complex.I * (m : ℂ)) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (m : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hc] using h1.cexp.div_const (Complex.I * (m : ℂ))
    have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hexp]

/-- Orthogonality of cosines `cos(m u)` on `[-π, π]`. -/
theorem integral_cos_int_mul (m : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * u) =
      if m = 0 then 2 * Real.pi else 0 := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  have hcomp := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomp
  have h1 : ∫ u in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * u) =
      (∫ u in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))).re := by
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have harg : Complex.I * (m : ℂ) * (u : ℂ) = (((m : ℝ) * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [h1, integral_exp_I_int_mul]
  split_ifs <;> simp

private lemma integral_cos_mul_cos_int (a b : ℤ) :
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        Real.cos ((a : ℝ) * u) * Real.cos ((b : ℝ) * u) =
      ((if a = b then (1 : ℝ) else 0) + (if a = -b then (1 : ℝ) else 0)) / 2 := by
  have htrig : ∀ u : ℝ, Real.cos ((a : ℝ) * u) * Real.cos ((b : ℝ) * u) =
      (Real.cos (((a - b : ℤ) : ℝ) * u) + Real.cos (((a + b : ℤ) : ℝ) * u)) / 2 := fun u ↦ by
    push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [htrig, intervalIntegral.integral_div]
  have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.cos (((a - b : ℤ) : ℝ) * u))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u : ℝ ↦ Real.cos (((a + b : ℤ) : ℝ) * u))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, integral_cos_int_mul, integral_cos_int_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  split_ifs <;> field_simp <;> ring

private lemma integral_norm_trigPoly_mul_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    (1 / (2 * Real.pi)) *
        ∫ u in (-Real.pi)..Real.pi,
          ‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
            ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖ ≤
      ‖x‖ * ‖y‖ := by
  let Px : ℝ → ℂ := Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ))
  let Py : ℝ → ℂ := Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ))
  have hparseval : ∀ z : EuclideanSpace ℝ (Fin n),
      (1 / (2 * Real.pi)) *
          ∫ u in (-Real.pi)..Real.pi, ‖Matrix.trigPoly (fun j ↦ (z.ofLp j : ℂ)) u‖ ^ 2 =
        ‖z‖ ^ 2 := fun z ↦ by
    have hp := Matrix.parseval_trigPoly_ofReal z.ofLp
    have hnorm : z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    simpa only [one_div, hnorm] using hp
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp hx
    subst hx0; simp [Matrix.trigPoly_apply]
  · by_cases hy : ‖y‖ = 0
    · have hy0 : y = 0 := norm_eq_zero.mp hy
      subst hy0; simp [Matrix.trigPoly_apply]
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
      have hpw : ∀ u : ℝ, ‖Px u‖ * ‖Py u‖ ≤
          (‖y‖ / (2 * ‖x‖)) * ‖Px u‖ ^ 2 + (‖x‖ / (2 * ‖y‖)) * ‖Py u‖ ^ 2 := fun u ↦ by
        have hsq : 0 ≤ (‖y‖ * ‖Px u‖ - ‖x‖ * ‖Py u‖) ^ 2 := sq_nonneg _
        have hdiv : ‖Px u‖ * ‖Py u‖ ≤
            (‖y‖ ^ 2 * ‖Px u‖ ^ 2 + ‖x‖ ^ 2 * ‖Py u‖ ^ 2) / (2 * ‖x‖ * ‖y‖) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [hsq]
        have hrew : (‖y‖ ^ 2 * ‖Px u‖ ^ 2 + ‖x‖ ^ 2 * ‖Py u‖ ^ 2) / (2 * ‖x‖ * ‖y‖) =
            (‖y‖ / (2 * ‖x‖)) * ‖Px u‖ ^ 2 + (‖x‖ / (2 * ‖y‖)) * ‖Py u‖ ^ 2 := by field_simp
        linarith
      have hPx_cont : Continuous Px := Matrix.continuous_trigPoly _
      have hPy_cont : Continuous Py := Matrix.continuous_trigPoly _
      have hIntL : IntervalIntegrable (fun u : ℝ ↦ ‖Px u‖ * ‖Py u‖) volume (-Real.pi) Real.pi :=
        (hPx_cont.norm.mul hPy_cont.norm).intervalIntegrable _ _
      have hInt1 : IntervalIntegrable
          (fun u : ℝ ↦ (‖y‖ / (2 * ‖x‖)) * ‖Px u‖ ^ 2) volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hPx_cont.norm.pow 2)).intervalIntegrable _ _
      have hInt2 : IntervalIntegrable
          (fun u : ℝ ↦ (‖x‖ / (2 * ‖y‖)) * ‖Py u‖ ^ 2) volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hPy_cont.norm.pow 2)).intervalIntegrable _ _
      have hle : ∫ u in (-Real.pi)..Real.pi, ‖Px u‖ * ‖Py u‖ ≤
          (‖y‖ / (2 * ‖x‖)) * (∫ u in (-Real.pi)..Real.pi, ‖Px u‖ ^ 2) +
            (‖x‖ / (2 * ‖y‖)) * (∫ u in (-Real.pi)..Real.pi, ‖Py u‖ ^ 2) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hInt1 hInt2]
        exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hIntL (hInt1.add hInt2)
          fun u _ ↦ hpw u
      calc (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, ‖Px u‖ * ‖Py u‖
          ≤ (1 / (2 * Real.pi)) *
              ((‖y‖ / (2 * ‖x‖)) * (∫ u in (-Real.pi)..Real.pi, ‖Px u‖ ^ 2) +
                (‖x‖ / (2 * ‖y‖)) * (∫ u in (-Real.pi)..Real.pi, ‖Py u‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (‖y‖ / (2 * ‖x‖)) *
              ((1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, ‖Px u‖ ^ 2) +
            (‖x‖ / (2 * ‖y‖)) *
              ((1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, ‖Py u‖ ^ 2) := by
            ring
        _ = (‖y‖ / (2 * ‖x‖)) * ‖x‖ ^ 2 + (‖x‖ / (2 * ‖y‖)) * ‖y‖ ^ 2 := by
            rw [hparseval x, hparseval y]
        _ = ‖x‖ * ‖y‖ := by field_simp; ring

private lemma l2_opNorm_fourier_symbol_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ x y : EuclideanSpace ℝ (Fin n),
      ∃ F : ℝ → ℝ, IntervalIntegrable F volume (-Real.pi) Real.pi ∧
        dotProduct x.ofLp (A *ᵥ y.ofLp) = (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, F u ∧
        ∀ u ∈ Set.Icc (-Real.pi) Real.pi,
          |F u| ≤ M * (‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
            ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖)) :
    ‖A‖ ≤ M := by
  refine l2_opNorm_le_of_abs_dotProduct_le hM fun x y ↦ ?_
  rcases hquad x y with ⟨F, hF_int, hdot, hF_le⟩
  rw [hdot, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ M * (‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
        ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖)) volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((Matrix.continuous_trigPoly _).norm.mul
      (Matrix.continuous_trigPoly _).norm)).intervalIntegrable _ _
  have habs_int : |∫ u in (-Real.pi)..Real.pi, F u| ≤
      M * ∫ u in (-Real.pi)..Real.pi,
        ‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
          ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖ := by
    calc |∫ u in (-Real.pi)..Real.pi, F u|
        ≤ ∫ u in (-Real.pi)..Real.pi, |F u| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
      _ ≤ ∫ u in (-Real.pi)..Real.pi,
            M * (‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
              ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖) :=
          intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hF_int.abs hint_rhs hF_le
      _ = M * ∫ u in (-Real.pi)..Real.pi,
            ‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
              ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖ :=
          intervalIntegral.integral_const_mul _ _
  calc (1 / (2 * Real.pi)) * |∫ u in (-Real.pi)..Real.pi, F u|
      ≤ (1 / (2 * Real.pi)) *
          (M * ∫ u in (-Real.pi)..Real.pi,
            ‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
              ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖) := by gcongr
    _ = M * ((1 / (2 * Real.pi)) *
          ∫ u in (-Real.pi)..Real.pi,
            ‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
              ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖) := by ring
    _ ≤ M * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (integral_norm_trigPoly_mul_le x y) hM
    _ = M * ‖x‖ * ‖y‖ := by ring

/-- Operator-norm bound for the Toeplitz matrix `T_n(g)`: if `g` is interval-integrable on
`[-π, π]` and bounded by `M ≥ 0` on `[-π, π]`, then `‖Matrix.realToeplitzSymbol n g‖ ≤ M`. -/
theorem l2_opNorm_realToeplitzSymbol_le {n : ℕ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi)
    (hg : ∀ u ∈ Set.Icc (-Real.pi) Real.pi, |g u| ≤ M) :
    ‖Matrix.realToeplitzSymbol n g‖ ≤ M := by
  refine l2_opNorm_fourier_symbol_le hM fun x y ↦ ?_
  let f : Fin n → Fin n → ℝ → ℝ := fun j k u ↦
    x.ofLp j * y.ofLp k * (g u * Real.cos (((j : ℝ) - (k : ℝ)) * u))
  have hint_jk : ∀ j k : Fin n, IntervalIntegrable (f j k) volume (-Real.pi) Real.pi := fun j k ↦ by
    have hre : f j k =
        fun u ↦ (x.ofLp j * y.ofLp k * Real.cos (((j : ℝ) - (k : ℝ)) * u)) * g u := by
      funext u; dsimp [f]; ring
    rw [hre]
    exact hg_int.continuousOn_mul (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn
  refine ⟨fun u ↦ ∑ j : Fin n, ∑ k : Fin n, f j k u,
    intervalIntegrable_finset_sum_aux Finset.univ _ fun j _ ↦
      intervalIntegrable_finset_sum_aux Finset.univ _ fun k _ ↦ hint_jk j k, ?_, fun u hu ↦ ?_⟩
  · rw [intervalIntegral_sum_aux Finset.univ _ fun j _ ↦
      intervalIntegrable_finset_sum_aux Finset.univ _ fun k _ ↦ hint_jk j k]
    simp_rw [intervalIntegral_sum_aux Finset.univ _ fun k _ ↦ hint_jk _ k]
    simp only [dotProduct, Matrix.mulVec, Matrix.realToeplitzSymbol_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [f]; rw [intervalIntegral.integral_const_mul, one_div]; ring
  · dsimp only
    have hsum_eq : ∑ j : Fin n, ∑ k : Fin n, f j k u =
        ((g u : ℂ) * Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u *
          starRingEnd ℂ (Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u)).re := by
      rw [Matrix.trigPoly_apply, Matrix.trigPoly_apply]
      have hexpand : (g u : ℂ) *
            (∑ j : Fin n, (x.ofLp j : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (u : ℂ))) *
            starRingEnd ℂ (∑ k : Fin n,
              (y.ofLp k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (u : ℂ))) =
          ∑ j : Fin n, ∑ k : Fin n,
            (g u : ℂ) * ((x.ofLp j : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (u : ℂ))) *
              starRingEnd ℂ ((y.ofLp k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (u : ℂ))) := by
        rw [map_sum, Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hexpand, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (Complex.I * (k.1 : ℂ) * (u : ℂ)) =
          -(Complex.I * (k.1 : ℂ) * (u : ℂ)) := by simp [mul_assoc]
      rw [hconj]
      have hexp : Complex.exp (Complex.I * (j.1 : ℂ) * (u : ℂ)) *
            Complex.exp (-(Complex.I * (k.1 : ℂ) * (u : ℂ))) =
          Complex.exp (((((j : ℝ) - (k : ℝ)) * u : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hprod : (g u : ℂ) * ((x.ofLp j : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (u : ℂ))) *
            ((y.ofLp k : ℂ) * Complex.exp (-(Complex.I * (k.1 : ℂ) * (u : ℂ)))) =
          ((x.ofLp j * y.ofLp k * g u : ℝ) : ℂ) *
            Complex.exp (((((j : ℝ) - (k : ℝ)) * u : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hexp]; ring
      dsimp [f]; rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
    rw [hsum_eq]
    have h1 := Complex.abs_re_le_norm
      ((g u : ℂ) * Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u *
        starRingEnd ℂ (Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj] at h1
    have hgu := hg u hu
    calc |((g u : ℂ) * Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u *
            starRingEnd ℂ (Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u)).re|
        ≤ |g u| * ‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
            ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖ := h1
      _ ≤ M * ‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
            ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖ := by gcongr
      _ = M * (‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
            ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖) := by ring

/-- Operator-norm bound for the Hankel matrix `H_n(g)`: if `g` is interval-integrable on
`[-π, π]` and bounded by `M ≥ 0` on `[-π, π]`, then `‖H_n(g)‖ ≤ M`. -/
theorem l2_opNorm_hankelSymbolMatrix_le {n : ℕ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi)
    (hg : ∀ u ∈ Set.Icc (-Real.pi) Real.pi, |g u| ≤ M) :
    ‖hankelSymbolMatrix n g‖ ≤ M := by
  refine l2_opNorm_fourier_symbol_le hM fun x y ↦ ?_
  let f : Fin n → Fin n → ℝ → ℝ := fun j k u ↦ x.ofLp j * y.ofLp k *
    (Complex.exp (Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ)) * (g u : ℂ)).re
  have hint_jk : ∀ j k : Fin n, IntervalIntegrable (f j k) volume (-Real.pi) Real.pi := fun j k ↦ by
    have hre : f j k =
        fun u ↦ (x.ofLp j * y.ofLp k * Real.cos (((j.1 + k.1 + 2 : ℕ) : ℝ) * u)) * g u := by
      funext u; dsimp [f]
      have harg : Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ) =
          ((((j.1 + k.1 + 2 : ℕ) : ℝ) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    rw [hre]
    exact hg_int.continuousOn_mul (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn
  refine ⟨fun u ↦ ∑ j : Fin n, ∑ k : Fin n, f j k u,
    intervalIntegrable_finset_sum_aux Finset.univ _ fun j _ ↦
      intervalIntegrable_finset_sum_aux Finset.univ _ fun k _ ↦ hint_jk j k, ?_, fun u hu ↦ ?_⟩
  · rw [intervalIntegral_sum_aux Finset.univ _ fun j _ ↦
      intervalIntegrable_finset_sum_aux Finset.univ _ fun k _ ↦ hint_jk j k]
    simp_rw [intervalIntegral_sum_aux Finset.univ _ fun k _ ↦ hint_jk _ k]
    simp only [dotProduct, Matrix.mulVec, hankelSymbolMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [f]; rw [intervalIntegral.integral_const_mul]; ring
  · dsimp only
    have hsum_eq : ∑ j : Fin n, ∑ k : Fin n, f j k u =
        ((g u : ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (u : ℂ)) *
          Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u *
          Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u).re := by
      rw [Matrix.trigPoly_apply, Matrix.trigPoly_apply]
      have hexpand : (g u : ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (u : ℂ)) *
            (∑ j : Fin n, (x.ofLp j : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (u : ℂ))) *
            (∑ k : Fin n, (y.ofLp k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (u : ℂ))) =
          ∑ j : Fin n, ∑ k : Fin n,
            (g u : ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (u : ℂ)) *
              ((x.ofLp j : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (u : ℂ))) *
              ((y.ofLp k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (u : ℂ))) := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hexpand, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Complex.exp (Complex.I * (2 : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * (j.1 : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * (k.1 : ℂ) * (u : ℂ)) =
          Complex.exp (Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hprod : (g u : ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (u : ℂ)) *
            ((x.ofLp j : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (u : ℂ))) *
            ((y.ofLp k : ℂ) * Complex.exp (Complex.I * (k.1 : ℂ) * (u : ℂ))) =
          ((x.ofLp j * y.ofLp k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ)) * (g u : ℂ)) := by
        rw [Complex.ofReal_mul, ← hexp]; ring
      dsimp [f]; rw [hprod, Complex.re_ofReal_mul]
    rw [hsum_eq]
    have h1 := Complex.abs_re_le_norm
      ((g u : ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (u : ℂ)) *
        Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u *
        Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u)
    have hexp1 : ‖Complex.exp (Complex.I * (2 : ℂ) * (u : ℂ))‖ = 1 := by
      have harg : Complex.I * (2 : ℂ) * (u : ℂ) = ((2 * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one] at h1
    have hgu := hg u hu
    calc |((g u : ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (u : ℂ)) *
            Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u *
            Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u).re|
        ≤ |g u| * ‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
            ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖ := h1
      _ ≤ M * ‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
            ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖ := by gcongr
      _ = M * (‖Matrix.trigPoly (fun j ↦ (x.ofLp j : ℂ)) u‖ *
            ‖Matrix.trigPoly (fun j ↦ (y.ofLp j : ℂ)) u‖) := by ring

/-! ### 4. Even Fourier Symbols, Exact Trigonometric Identity, and Hankel Nuclear Norm -/

/-- Even Fourier series symbol `g(u) = ∑'_{k ∈ ℤ} c_k cos(k u)`. -/
def fourierEvenSymbol (c : ℤ → ℝ) (u : ℝ) : ℝ :=
  ∑' k : ℤ, c k * Real.cos ((k : ℝ) * u)

lemma fourierEvenSymbol_def (c : ℤ → ℝ) (u : ℝ) :
    fourierEvenSymbol c u = ∑' k : ℤ, c k * Real.cos ((k : ℝ) * u) := by
  rfl

/-- Degree-`n` symmetric Fourier truncation `g_n(u) = ∑_{|k| ≤ n} c_k cos(k u)`. -/
def fourierEvenTrunc (c : ℤ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c k * Real.cos ((k : ℝ) * u)

lemma fourierEvenTrunc_def (c : ℤ → ℝ) (n : ℕ) (u : ℝ) :
    fourierEvenTrunc c n u =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), c k * Real.cos ((k : ℝ) * u) := by
  rfl

private lemma summable_abs_of_summable_mul_abs {c : ℤ → ℝ}
    (hc : Summable fun k : ℤ ↦ |(k : ℝ) * c k|) :
    Summable fun k : ℤ ↦ |c k| := by
  have h0 : Summable fun k : ℤ ↦ if k = 0 then |c 0| else 0 :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun k hk ↦ by
      have : k ≠ 0 := by simpa using hk
      simp [this]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hc.add h0)
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false, add_zero, abs_mul]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    nlinarith [abs_nonneg (c k)]

private lemma continuous_fourierEvenSymbol {c : ℤ → ℝ}
    (hc : Summable fun k : ℤ ↦ |(k : ℝ) * c k|) :
    Continuous (fourierEvenSymbol c) := by
  unfold fourierEvenSymbol
  refine continuous_tsum (fun k ↦ continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    (summable_abs_of_summable_mul_abs hc) fun k u ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)

private lemma continuous_fourierEvenTrunc (c : ℤ → ℝ) (n : ℕ) :
    Continuous (fourierEvenTrunc c n) :=
  continuous_sum_aux _ _ fun _ _ ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma fourierCoeff_fourierEvenSymbol {c : ℤ → ℝ}
    (heven : ∀ k : ℤ, c (-k) = c k)
    (hc : Summable fun k : ℤ ↦ |(k : ℝ) * c k|) (m : ℤ) :
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) * (fourierEvenSymbol c u : ℂ)).re =
      c m := by
  have hre : ∀ u : ℝ,
      (Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) * (fourierEvenSymbol c u : ℂ)).re =
        ∑' k : ℤ, c k * (Real.cos ((m : ℝ) * u) * Real.cos ((k : ℝ) * u)) := fun u ↦ by
    have harg : Complex.I * (m : ℂ) * (u : ℂ) = (((m : ℝ) * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, fourierEvenSymbol_def, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  simp_rw [hre]; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have htsum_int :
      ∫ u in Set.Ioc (-Real.pi) Real.pi,
          (∑' k : ℤ, c k * (Real.cos ((m : ℝ) * u) * Real.cos ((k : ℝ) * u))) =
        ∑' k : ℤ, ∫ u in Set.Ioc (-Real.pi) Real.pi,
          c k * (Real.cos ((m : ℝ) * u) * Real.cos ((k : ℝ) * u)) := by
    symm; refine MeasureTheory.integral_tsum_of_summable_integral_norm (fun k ↦ ?_) ?_
    · exact ((continuous_const.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).continuousOn
        ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · refine Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) ((summable_abs_of_summable_mul_abs hc).mul_left (2 * Real.pi))
      calc ∫ u in Set.Ioc (-Real.pi) Real.pi,
              ‖c k * (Real.cos ((m : ℝ) * u) * Real.cos ((k : ℝ) * u))‖
          ≤ ∫ _u in Set.Ioc (-Real.pi) Real.pi, |c k| := by
            refine MeasureTheory.setIntegral_mono_on ?_
              (MeasureTheory.integrableOn_const (by simp)) measurableSet_Ioc fun u _ ↦ ?_
            · exact ((continuous_const.mul ((Real.continuous_cos.comp
                (continuous_const.mul continuous_id)).mul
                (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).norm.continuousOn
                ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
            · rw [Real.norm_eq_abs, abs_mul, abs_mul]
              calc |c k| * (|Real.cos ((m : ℝ) * u)| * |Real.cos ((k : ℝ) * u)|)
                  ≤ |c k| * (1 * 1) := by
                    gcongr <;> exact Real.abs_cos_le_one _
                _ = |c k| := by ring
        _ = 2 * Real.pi * |c k| := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])]; ring
  rw [htsum_int, ← tsum_mul_left]
  have hterm : ∀ k : ℤ,
      (1 / (2 * Real.pi)) * ∫ u in Set.Ioc (-Real.pi) Real.pi,
          c k * (Real.cos ((m : ℝ) * u) * Real.cos ((k : ℝ) * u)) =
        c k * (((if m = k then (1 : ℝ) else 0) + (if m = -k then (1 : ℝ) else 0)) / 2) := fun k ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const_mul]
    rw [show 1 / (2 * Real.pi) * (c k * ∫ x in (-Real.pi)..Real.pi,
        Real.cos ((m : ℝ) * x) * Real.cos ((k : ℝ) * x)) =
      c k * ((1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        Real.cos ((m : ℝ) * u) * Real.cos ((k : ℝ) * u)) by ring]
    rw [integral_cos_mul_cos_int]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := ({m, -m} : Finset ℤ))]
  · by_cases hm0 : m = 0
    · subst hm0; simp
    · have hne : m ≠ -m := by omega
      rw [Finset.sum_pair hne]; simp [hne, heven m]; ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h1 : m ≠ k := fun h ↦ hk.1 h.symm
    have h2 : m ≠ -k := fun h ↦ hk.2 (by omega)
    simp [h1, h2]

private lemma fourierCoeff_fourierEvenTrunc {c : ℤ → ℝ}
    (heven : ∀ k : ℤ, c (-k) = c k) (n : ℕ) (m : ℤ) :
    (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) * (fourierEvenTrunc c n u : ℂ)).re =
      if m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then c m else 0 := by
  let c' : ℤ → ℝ := fun k ↦ if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then c k else 0
  have heven' : ∀ k : ℤ, c' (-k) = c' k := fun k ↦ by
    dsimp [c']
    have hmem : (-k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) ↔ (k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hmem.mpr hk)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hk).elim, heven k]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk (hmem.mp h)).elim,
        ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
  have hsum' : Summable fun k : ℤ ↦ |(k : ℝ) * c' k| :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) fun k hk ↦ by
      dsimp only [c']
      rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      simp
  have heq : fourierEvenTrunc c n = fourierEvenSymbol c' := by
    funext u; rw [fourierEvenTrunc_def, fourierEvenSymbol_def,
      tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [c']
      rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
    · intro k hk
      dsimp only [c']
      rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      simp
  rw [heq]; exact fourierCoeff_fourierEvenSymbol heven' hsum' m

private lemma sum_cos_grid_eq_aux (n : ℕ) (q : ℤ) :
    (∑ t : Fin n, Real.cos ((q : ℝ) * gridPoint n (Fin.rev t))) =
      if (2 * ((n : ℤ) + 1)) ∣ q then (n : ℝ)
      else if Even q then -1 else 0 := by
  by_cases hdvd : (2 * ((n : ℤ) + 1)) ∣ q
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim]
    rcases hdvd with ⟨m, rfl⟩
    have hterm : ∀ t : Fin n,
        Real.cos (((2 * ((n : ℤ) + 1) * m : ℤ) : ℝ) * gridPoint n (Fin.rev t)) = 1 := fun t ↦ by
      rw [gridPoint_rev]
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      have harg : ((2 * ((n : ℤ) + 1) * m : ℤ) : ℝ) *
            (((t.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 1)) =
          ((m * ((t.1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp
      rw [harg]; simpa [mul_comm] using Real.cos_int_mul_two_pi (m * ((t.1 + 1 : ℕ) : ℤ))
    calc ∑ t : Fin n, Real.cos (((2 * ((n : ℤ) + 1) * m : ℤ) : ℝ) * gridPoint n (Fin.rev t))
        = ∑ _t : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun t _ ↦ hterm t
      _ = (n : ℝ) := by simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hdvd h).elim]
    let θ : ℝ := ((q : ℝ) * Real.pi) / ((n : ℝ) + 1)
    have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
      intro h0; rw [Real.sin_eq_zero_iff] at h0; rcases h0 with ⟨m, hm⟩
      apply hdvd; refine ⟨m, ?_⟩
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hreal : (q : ℝ) = 2 * ((n : ℝ) + 1) * (m : ℝ) := by
        dsimp [θ] at hm
        field_simp at hm
        linarith
      exact_mod_cast hreal
    have harg : ∀ t : Fin n, (q : ℝ) * gridPoint n (Fin.rev t) = ((t.1 + 1 : ℕ) : ℝ) * θ :=
      fun t ↦ by rw [gridPoint_rev]; dsimp [θ]; push_cast; ring
    let f : ℕ → ℝ := fun r ↦ Real.sin (((r : ℝ) + 1 / 2) * θ)
    have htelesc : (2 * Real.sin (θ / 2)) *
        (∑ t : Fin n, Real.cos ((q : ℝ) * gridPoint n (Fin.rev t))) = f n - f 0 := by
      simp_rw [harg]
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos (((r + 1 : ℕ) : ℝ) * θ)), Finset.mul_sum]
      calc ∑ r ∈ Finset.range n, 2 * Real.sin (θ / 2) * Real.cos (((r + 1 : ℕ) : ℝ) * θ)
          = ∑ r ∈ Finset.range n, (f (r + 1) - f r) := Finset.sum_congr rfl fun r _ ↦ by
              dsimp [f]
              rw [show (((r + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((r + 1 : ℕ) : ℝ) * θ + θ / 2 by
                    push_cast; ring,
                  show ((r : ℝ) + 1 / 2) * θ = ((r + 1 : ℕ) : ℝ) * θ - θ / 2 by
                    push_cast; ring,
                  Real.sin_add, Real.sin_sub]; ring
        _ = f n - f 0 := Finset.sum_range_sub f n
    have hfn : f n = -(((-1 : ℝ) ^ q) * Real.sin (θ / 2)) := by
      have h1 : f n = Real.sin ((q : ℝ) * Real.pi - θ / 2) := by
        dsimp [f, θ]; congr 1
        have hden : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [h1, Real.sin_sub, Real.sin_int_mul_pi, Real.cos_int_mul_pi]; ring
    have hf0 : f 0 = Real.sin (θ / 2) := by dsimp [f]; congr 1; ring
    have h2sin : 2 * Real.sin (θ / 2) ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
    by_cases hev : Even q
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hev).elim]
      rcases hev with ⟨m, rfl⟩
      have hpow : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, _root_.zpow_mul]; norm_num
      rw [hpow] at hfn
      exact mul_left_cancel₀ h2sin (by rw [htelesc, hfn, hf0]; ring)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hev h).elim]
      rcases Int.not_even_iff_odd.mp hev with ⟨m, rfl⟩
      have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul]; norm_num
      rw [hpow] at hfn
      exact mul_left_cancel₀ h2sin (by rw [htelesc, hfn, hf0]; ring)

private lemma sineQuad_cos_entry (n : ℕ) (m : ℕ) (hm : m ≤ n) (j k : Fin n) :
    sineQuadMatrix n (fun u ↦ Real.cos ((m : ℝ) * u)) j k =
      ((if ((j : ℤ) - k : ℤ) = (m : ℤ) then (1 : ℝ) else 0) +
       (if ((j : ℤ) - k : ℤ) = -(m : ℤ) then (1 : ℝ) else 0) -
       (if ((j.1 + k.1 + 2 : ℕ) : ℤ) = (m : ℤ) then (1 : ℝ) else 0) -
       (if ((2 * n - (j.1 + k.1) : ℕ) : ℤ) = (m : ℤ) then (1 : ℝ) else 0)) / 2 := by
  rw [sineQuadMatrix_apply]
  have hrev : ∑ t : Fin n, Real.cos ((m : ℝ) * gridPoint n t) *
        Real.sin ((j.1 + 1 : ℝ) * gridPoint n t) * Real.sin ((k.1 + 1 : ℝ) * gridPoint n t) =
      ∑ t : Fin n, Real.cos ((m : ℝ) * gridPoint n (Fin.rev t)) *
        Real.sin ((j.1 + 1 : ℝ) * gridPoint n (Fin.rev t)) *
        Real.sin ((k.1 + 1 : ℝ) * gridPoint n (Fin.rev t)) :=
    (Fintype.sum_equiv (Fin.revPerm (n := n)) _ _ fun _ ↦ rfl).symm
  rw [hrev]
  let a : ℤ := (j : ℤ) - k
  let b : ℤ := (j.1 + k.1 + 2 : ℕ)
  let M : ℤ := (m : ℤ)
  have htrig : ∀ u : ℝ,
      Real.cos ((m : ℝ) * u) * Real.sin ((j.1 + 1 : ℝ) * u) * Real.sin ((k.1 + 1 : ℝ) * u) =
        (Real.cos (((a - M : ℤ) : ℝ) * u) + Real.cos (((a + M : ℤ) : ℝ) * u) -
          Real.cos (((b - M : ℤ) : ℝ) * u) - Real.cos (((b + M : ℤ) : ℝ) * u)) / 4 := fun u ↦ by
    have h1 : 2 * Real.sin ((j.1 + 1 : ℝ) * u) * Real.sin ((k.1 + 1 : ℝ) * u) =
        Real.cos ((a : ℝ) * u) - Real.cos ((b : ℝ) * u) := by
      rw [show (a : ℝ) * u = (j.1 + 1 : ℝ) * u - (k.1 + 1 : ℝ) * u by dsimp [a]; push_cast; ring,
          show (b : ℝ) * u = (j.1 + 1 : ℝ) * u + (k.1 + 1 : ℝ) * u by dsimp [b]; push_cast; ring,
          Real.cos_sub, Real.cos_add]; ring
    have h2 : 2 * Real.cos ((M : ℝ) * u) * Real.cos ((a : ℝ) * u) =
        Real.cos (((a - M : ℤ) : ℝ) * u) + Real.cos (((a + M : ℤ) : ℝ) * u) := by
      rw [show ((a - M : ℤ) : ℝ) * u = (a : ℝ) * u - (M : ℝ) * u by push_cast; ring,
          show ((a + M : ℤ) : ℝ) * u = (a : ℝ) * u + (M : ℝ) * u by push_cast; ring,
          Real.cos_sub, Real.cos_add]; ring
    have h3 : 2 * Real.cos ((M : ℝ) * u) * Real.cos ((b : ℝ) * u) =
        Real.cos (((b - M : ℤ) : ℝ) * u) + Real.cos (((b + M : ℤ) : ℝ) * u) := by
      rw [show ((b - M : ℤ) : ℝ) * u = (b : ℝ) * u - (M : ℝ) * u by push_cast; ring,
          show ((b + M : ℤ) : ℝ) * u = (b : ℝ) * u + (M : ℝ) * u by push_cast; ring,
          Real.cos_sub, Real.cos_add]; ring
    change Real.cos ((M : ℝ) * u) * Real.sin ((j.1 + 1 : ℝ) * u) * Real.sin ((k.1 + 1 : ℝ) * u) = _
    linear_combination (Real.cos ((M : ℝ) * u) / 2) * h1 + (1 / 4) * h2 - (1 / 4) * h3
  simp_rw [htrig, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_cos_grid_eq_aux]
  have hj : j.1 < n := j.isLt
  have hk : k.1 < n := k.isLt
  have hdvd1 : (2 * ((n : ℤ) + 1)) ∣ (a - M) ↔ a = M := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by rw [h, sub_self]; exact dvd_zero _⟩
    have : -2 * ((n : ℤ) + 1) < a - M ∧ a - M < 2 * ((n : ℤ) + 1) := by dsimp [a, M]; omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  have hdvd2 : (2 * ((n : ℤ) + 1)) ∣ (a + M) ↔ a = -M := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by rw [h, neg_add_cancel]; exact dvd_zero _⟩
    have : -2 * ((n : ℤ) + 1) < a + M ∧ a + M < 2 * ((n : ℤ) + 1) := by dsimp [a, M]; omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  have hdvd3 : (2 * ((n : ℤ) + 1)) ∣ (b - M) ↔ b = M := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by rw [h, sub_self]; exact dvd_zero _⟩
    have : -2 * ((n : ℤ) + 1) < b - M ∧ b - M < 2 * ((n : ℤ) + 1) := by dsimp [b, M]; omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  have hdvd4 : (2 * ((n : ℤ) + 1)) ∣ (b + M) ↔ ((2 * n - (j.1 + k.1) : ℕ) : ℤ) = M := by
    have h2n : ((2 * n - (j.1 + k.1) : ℕ) : ℤ) = 2 * ((n : ℤ) + 1) - b := by dsimp [b]; omega
    rw [h2n]
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ⟨1, by omega⟩⟩
    have : 0 < b + M ∧ b + M < 2 * (2 * ((n : ℤ) + 1)) := by dsimp [b, M]; omega
    have hq1 : q = 1 := by nlinarith
    subst hq1; omega
  have hpar12 : Even (a - M) ↔ Even (a + M) :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨r + M, by linarith⟩, fun ⟨r, hr⟩ ↦ ⟨r - M, by linarith⟩⟩
  have hpar13 : Even (a - M) ↔ Even (b - M) :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨r + (k.1 : ℤ) + 1, by dsimp [a, b] at *; omega⟩,
     fun ⟨r, hr⟩ ↦ ⟨r - ((k.1 : ℤ) + 1), by dsimp [a, b] at *; omega⟩⟩
  have hpar14 : Even (a - M) ↔ Even (b + M) :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨r + (k.1 : ℤ) + 1 + M, by dsimp [a, b] at *; omega⟩,
     fun ⟨r, hr⟩ ↦ ⟨r - ((k.1 : ℤ) + 1 + M), by dsimp [a, b] at *; omega⟩⟩
  simp only [hdvd1, hdvd2, hdvd3, hdvd4]
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  by_cases hev : Even (a - M)
  · simp only [hev, hpar12.mp hev, hpar13.mp hev, hpar14.mp hev, ite_true]
    split_ifs <;> field_simp <;> ring
  · have hev2 := mt hpar12.mpr hev
    have hev3 := mt hpar13.mpr hev
    have hev4 := mt hpar14.mpr hev
    have hne1 : a ≠ M := fun h ↦ hev (by rw [h, sub_self]; exact ⟨0, by ring⟩)
    have hne2 : a ≠ -M := fun h ↦ hev2 (by rw [h, neg_add_cancel]; exact ⟨0, by ring⟩)
    have hne3 : b ≠ M := fun h ↦ hev3 (by rw [h, sub_self]; exact ⟨0, by ring⟩)
    have hne4 : ((2 * n - (j.1 + k.1) : ℕ) : ℤ) ≠ M := fun h ↦
      hev4 (by
        have hsum : b + M = 2 * ((n : ℤ) + 1) := by dsimp [b]; omega
        rw [hsum]; exact ⟨(n : ℤ) + 1, by ring⟩)
    change 2 / ((n : ℝ) + 1) *
      (((if a = M then (n : ℝ) else if Even (a - M) then -1 else 0) +
        (if a = -M then (n : ℝ) else if Even (a + M) then -1 else 0) -
        (if b = M then (n : ℝ) else if Even (b - M) then -1 else 0) -
        (if ((2 * n - (j.1 + k.1) : ℕ) : ℤ) = M then (n : ℝ)
          else if Even (b + M) then -1 else 0)) / 4) =
      ((if a = M then (1 : ℝ) else 0) + (if a = -M then (1 : ℝ) else 0) -
       (if b = M then (1 : ℝ) else 0) -
       (if ((2 * n - (j.1 + k.1) : ℕ) : ℤ) = M then (1 : ℝ) else 0)) / 2
    simp only [hev, hev2, hev3, hev4, hne1, hne2, hne3, hne4, ite_false]
    ring

/-- Exact trigonometric-polynomial Toeplitz–sine–Hankel identity:
for an even coefficient sequence `c`, the degree-`n` truncated symbol `g_n` satisfies
`T_n(g_n) - R_n(g_n) = H_n(g_n) + W_n H_n(g_n) W_n`. -/
theorem toeplitz_sub_sineQuad_eq_hankel_add_exchange_trunc {c : ℤ → ℝ}
    (heven : ∀ k : ℤ, c (-k) = c k) (n : ℕ) :
    Matrix.realToeplitzSymbol n (fourierEvenTrunc c n) -
        sineQuadMatrix n (fourierEvenTrunc c n) =
      hankelSymbolMatrix n (fourierEvenTrunc c n) +
        Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n (fourierEvenTrunc c n) *
          Matrix.exchangeMatrix n ℝ := by
  ext j k
  rw [Matrix.sub_apply, Matrix.add_apply, exchangeMatrix_conj_apply,
    Matrix.realToeplitzSymbol_apply, hankelSymbolMatrix_apply, hankelSymbolMatrix_apply]
  have hcos_re : ∀ (m : ℤ) (g : ℝ → ℝ),
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, g θ * Real.cos ((m : ℝ) * θ) =
        (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) * (g u : ℂ)).re := fun m g ↦ by
    rw [one_div]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have harg : Complex.I * (m : ℂ) * (u : ℂ) = (((m : ℝ) * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hT : (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
      fourierEvenTrunc c n θ * Real.cos (((j : ℝ) - (k : ℝ)) * θ) = c ((j : ℤ) - k : ℤ) := by
    have hcos_jk : (fun θ : ℝ ↦ fourierEvenTrunc c n θ * Real.cos (((j : ℝ) - (k : ℝ)) * θ)) =
        fun θ : ℝ ↦ fourierEvenTrunc c n θ * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) := by
      ext θ; push_cast; rfl
    rw [hcos_jk, hcos_re ((j : ℤ) - k : ℤ) (fourierEvenTrunc c n),
      fourierCoeff_fourierEvenTrunc heven n]
    have hmem : ((j : ℤ) - k : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    exact ite_eq_left_iff.mpr fun h ↦ (h hmem).elim
  have hH1 : (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ)) *
        (fourierEvenTrunc c n u : ℂ)).re =
      if ((j.1 + k.1 + 2 : ℕ) : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then
        c ((j.1 + k.1 + 2 : ℕ) : ℤ) else 0 := by
    simpa [Int.cast_natCast] using fourierCoeff_fourierEvenTrunc heven n ((j.1 + k.1 + 2 : ℕ) : ℤ)
  have hrev_idx : ((Fin.rev j).1 + (Fin.rev k).1 + 2 : ℕ) = 2 * n - (j.1 + k.1) := by
    rw [Fin.val_rev, Fin.val_rev]; have := j.isLt; have := k.isLt; omega
  have hH2 : (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * (((Fin.rev j).1 + (Fin.rev k).1 + 2 : ℕ) : ℂ) * (u : ℂ)) *
        (fourierEvenTrunc c n u : ℂ)).re =
      if ((2 * n - (j.1 + k.1) : ℕ) : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then
        c ((2 * n - (j.1 + k.1) : ℕ) : ℤ) else 0 := by
    rw [hrev_idx]
    simpa [Int.cast_natCast] using
      fourierCoeff_fourierEvenTrunc heven n ((2 * n - (j.1 + k.1) : ℕ) : ℤ)
  rw [hT, hH1, hH2]
  have hsine : sineQuadMatrix n (fourierEvenTrunc c n) j k =
      ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        c m * sineQuadMatrix n (fun u ↦ Real.cos ((m.natAbs : ℝ) * u)) j k := by
    rw [sineQuadMatrix_apply]; simp_rw [fourierEvenTrunc_def, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sineQuadMatrix_apply]
    have hcos : ∀ u : ℝ, Real.cos ((m : ℝ) * u) = Real.cos ((m.natAbs : ℝ) * u) := fun u ↦ by
      rcases Int.natAbs_eq m with hm | hm
      · have : (m : ℝ) = (m.natAbs : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) hm
          simpa using this
        rw [this]
      · have : (m : ℝ) = -(m.natAbs : ℝ) := by
          have := congrArg (Int.cast (R := ℝ)) hm
          simpa using this
        rw [this, neg_mul, Real.cos_neg]
    simp_rw [hcos]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsine]
  have hterm : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      c m * sineQuadMatrix n (fun u ↦ Real.cos ((m.natAbs : ℝ) * u)) j k =
        c m * (((if ((j : ℤ) - k : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0) +
                (if ((j : ℤ) - k : ℤ) = -(m.natAbs : ℤ) then (1 : ℝ) else 0) -
                (if ((j.1 + k.1 + 2 : ℕ) : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0) -
                (if ((2 * n - (j.1 + k.1) : ℕ) : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0)) / 2) :=
    fun m hm ↦ by
      rw [sineQuad_cos_entry n m.natAbs (by simp only [Finset.mem_Icc] at hm; omega) j k]
  rw [Finset.sum_congr rfl hterm]
  have hsum_ind : ∀ z : ℤ,
      ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          c m * (((if z = (m.natAbs : ℤ) then (1 : ℝ) else 0) +
                  (if z = -(m.natAbs : ℤ) then (1 : ℝ) else 0)) / 2) =
        if z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then c z else 0 := fun z ↦ by
    have hsplit : ∀ m : ℤ,
        c m * (((if z = (m.natAbs : ℤ) then (1 : ℝ) else 0) +
                (if z = -(m.natAbs : ℤ) then (1 : ℝ) else 0)) / 2) =
          (c m * (if m = z then (1 : ℝ) else 0) + c m * (if m = -z then (1 : ℝ) else 0)) / 2 :=
      fun m ↦ by
        rcases Int.natAbs_eq m with hm | hm
        · have h1 : (z = (m.natAbs : ℤ)) ↔ (m = z) := by omega
          have h2 : (z = -(m.natAbs : ℤ)) ↔ (m = -z) := by omega
          simp only [h1, h2]; split_ifs <;> ring
        · have h1 : (z = (m.natAbs : ℤ)) ↔ (m = -z) := by omega
          have h2 : (z = -(m.natAbs : ℤ)) ↔ (m = z) := by omega
          simp only [h1, h2]; split_ifs <;> ring
    simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    rw [heven z]
    have hmem : (-z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) ↔ (z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    by_cases hz : z ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (hmem.mpr hz)).elim]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hz (hmem.mp h)).elim]; ring
  have hsum_pos : ∀ p : ℕ, 0 < p →
      ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          c m * ((if (p : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0) / 2) =
        if (p : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then c (p : ℤ) else 0 := fun p hp ↦ by
    have h0 := hsum_ind (p : ℤ)
    have hcongr : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        c m * ((if (p : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0) / 2) =
          c m * (((if (p : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0) +
                  (if (p : ℤ) = -(m.natAbs : ℤ) then (1 : ℝ) else 0)) / 2) := fun m _ ↦ by
      have hne : (p : ℤ) ≠ -(m.natAbs : ℤ) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero]
    rw [Finset.sum_congr rfl hcongr]
    exact h0
  have hdecomp :
      ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        c m * (((if ((j : ℤ) - k : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0) +
                (if ((j : ℤ) - k : ℤ) = -(m.natAbs : ℤ) then (1 : ℝ) else 0) -
                (if ((j.1 + k.1 + 2 : ℕ) : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0) -
                (if ((2 * n - (j.1 + k.1) : ℕ) : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0)) / 2) =
      (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          c m * (((if ((j : ℤ) - k : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0) +
                  (if ((j : ℤ) - k : ℤ) = -(m.natAbs : ℤ) then (1 : ℝ) else 0)) / 2)) -
      (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          c m * ((if ((j.1 + k.1 + 2 : ℕ) : ℤ) = (m.natAbs : ℤ) then (1 : ℝ) else 0) / 2)) -
      (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          c m * ((if ((2 * n - (j.1 + k.1) : ℕ) : ℤ) = (m.natAbs : ℤ)
            then (1 : ℝ) else 0) / 2)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmem_jk : ((j : ℤ) - k : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [hdecomp, hsum_ind ((j : ℤ) - k : ℤ), ite_eq_left_iff.mpr fun h ↦ (h hmem_jk).elim,
    hsum_pos (j.1 + k.1 + 2) (by omega), hsum_pos (2 * n - (j.1 + k.1)) (by omega)]
  ring

private lemma toeplitz_eq_trunc {c : ℤ → ℝ} (heven : ∀ k : ℤ, c (-k) = c k)
    (hc : Summable fun k : ℤ ↦ |(k : ℝ) * c k|) (n : ℕ) :
    Matrix.realToeplitzSymbol n (fourierEvenSymbol c) =
      Matrix.realToeplitzSymbol n (fourierEvenTrunc c n) := by
  ext j k
  rw [Matrix.realToeplitzSymbol_apply, Matrix.realToeplitzSymbol_apply]
  have hcos_re : ∀ g : ℝ → ℝ,
      (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, g θ * Real.cos (((j : ℝ) - (k : ℝ)) * θ) =
        (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * (u : ℂ)) * (g u : ℂ)).re := fun g ↦ by
    rw [one_div]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have harg : Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * (u : ℂ) =
        ((((j : ℝ) - (k : ℝ)) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcos_re, hcos_re, fourierCoeff_fourierEvenSymbol heven hc,
    fourierCoeff_fourierEvenTrunc heven n]
  have hmem : ((j : ℤ) - k : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  exact (ite_eq_left_iff.mpr fun h ↦ (h hmem).elim).symm

private lemma hankelSymbolMatrix_sub {n : ℕ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume (-Real.pi) Real.pi)
    (hg₂ : IntervalIntegrable g₂ volume (-Real.pi) Real.pi) :
    hankelSymbolMatrix n g₁ - hankelSymbolMatrix n g₂ =
      hankelSymbolMatrix n (fun u ↦ g₁ u - g₂ u) := by
  ext j k
  rw [Matrix.sub_apply, hankelSymbolMatrix_apply, hankelSymbolMatrix_apply,
    hankelSymbolMatrix_apply, ← mul_sub]
  congr 1
  have hre : ∀ g : ℝ → ℝ, ∀ u : ℝ,
      (Complex.exp (Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ)) * (g u : ℂ)).re =
        Real.cos (((j.1 + k.1 + 2 : ℕ) : ℝ) * u) * g u := fun g u ↦ by
    have harg : Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ) =
        ((((j.1 + k.1 + 2 : ℕ) : ℝ) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcos_c : ContinuousOn (fun u : ℝ ↦ Real.cos (((j.1 + k.1 + 2 : ℕ) : ℝ) * u))
      (Set.uIcc (-Real.pi) Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  simp_rw [hre g₁, hre g₂, hre (fun u ↦ g₁ u - g₂ u)]
  rw [← intervalIntegral.integral_sub (hg₁.continuousOn_mul hcos_c) (hg₂.continuousOn_mul hcos_c)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Toeplitz–sine–Hankel operator-norm approximation:
for an even Fourier symbol `g = fourierEvenSymbol c` with `∑ |k c_k| < ∞`, the error matrix
`T_n(g) - R_n(g) - H_n(g) - W_n H_n(g) W_n` has Euclidean operator norm bounded by
`3 * sup_{u ∈ [-π, π]} |g_n(u) - g(u)|`. -/
theorem lem_aux_toeplitz {c : ℤ → ℝ} (heven : ∀ k : ℤ, c (-k) = c k)
    (hc : Summable fun k : ℤ ↦ |(k : ℝ) * c k|) (n : ℕ) :
    ‖Matrix.realToeplitzSymbol n (fourierEvenSymbol c) -
        sineQuadMatrix n (fourierEvenSymbol c) -
        hankelSymbolMatrix n (fourierEvenSymbol c) -
        Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n (fourierEvenSymbol c) *
          Matrix.exchangeMatrix n ℝ‖ ≤
      3 * sSup (Set.image (fun u ↦ |fourierEvenTrunc c n u - fourierEvenSymbol c u|)
        (Set.Icc (-Real.pi) Real.pi)) := by
  set h : ℝ → ℝ := fun u ↦ fourierEvenTrunc c n u - fourierEvenSymbol c u
  set M : ℝ := sSup (Set.image (fun u ↦ |h u|) (Set.Icc (-Real.pi) Real.pi))
  have hcont_h : Continuous h :=
    (continuous_fourierEvenTrunc c n).sub (continuous_fourierEvenSymbol hc)
  have hM_le : ∀ u ∈ Set.Icc (-Real.pi) Real.pi, |h u| ≤ M :=
    fun u hu ↦ le_csSup (isCompact_Icc.image hcont_h.abs).bddAbove ⟨u, hu, rfl⟩
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (h 0)).trans (hM_le 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  have hR : sineQuadMatrix n (fourierEvenTrunc c n) - sineQuadMatrix n (fourierEvenSymbol c) =
      sineQuadMatrix n h := (sineQuadMatrix_sub n _ _).symm
  have hH : hankelSymbolMatrix n (fourierEvenTrunc c n) -
        hankelSymbolMatrix n (fourierEvenSymbol c) = hankelSymbolMatrix n h :=
    hankelSymbolMatrix_sub ((continuous_fourierEvenTrunc c n).intervalIntegrable _ _)
      ((continuous_fourierEvenSymbol hc).intervalIntegrable _ _)
  have hW : Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n (fourierEvenTrunc c n) *
          Matrix.exchangeMatrix n ℝ -
        Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n (fourierEvenSymbol c) *
          Matrix.exchangeMatrix n ℝ =
      Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n h * Matrix.exchangeMatrix n ℝ := by
    rw [← hH, Matrix.mul_sub, Matrix.sub_mul]
  have hdecomp :
      Matrix.realToeplitzSymbol n (fourierEvenSymbol c) -
          sineQuadMatrix n (fourierEvenSymbol c) -
          hankelSymbolMatrix n (fourierEvenSymbol c) -
          Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n (fourierEvenSymbol c) *
            Matrix.exchangeMatrix n ℝ =
      sineQuadMatrix n h + hankelSymbolMatrix n h +
        Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n h * Matrix.exchangeMatrix n ℝ := by
    have hlin := eq_add_of_sub_eq' (toeplitz_sub_sineQuad_eq_hankel_add_exchange_trunc heven n)
    rw [toeplitz_eq_trunc heven hc n, hlin, ← hW, ← hR, ← hH]; abel
  rw [hdecomp]
  have h1 : ‖sineQuadMatrix n h‖ ≤ M :=
    l2_opNorm_sineQuadMatrix_le hM_nonneg fun t ↦ hM_le _ (gridPoint_mem_Icc n t)
  have h2 : ‖hankelSymbolMatrix n h‖ ≤ M :=
    l2_opNorm_hankelSymbolMatrix_le hM_nonneg (hcont_h.intervalIntegrable _ _) hM_le
  have h3 :
      ‖Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n h * Matrix.exchangeMatrix n ℝ‖ ≤ M := by
    rw [l2_opNorm_exchangeMatrix_conj]; exact h2
  calc ‖sineQuadMatrix n h + hankelSymbolMatrix n h +
          Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n h * Matrix.exchangeMatrix n ℝ‖
      ≤ ‖sineQuadMatrix n h + hankelSymbolMatrix n h‖ +
          ‖Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n h * Matrix.exchangeMatrix n ℝ‖ :=
        norm_add_le _ _
    _ ≤ ‖sineQuadMatrix n h‖ + ‖hankelSymbolMatrix n h‖ +
          ‖Matrix.exchangeMatrix n ℝ * hankelSymbolMatrix n h * Matrix.exchangeMatrix n ℝ‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ 3 * M := by linarith

/-- Uniform Fourier tail bound: for every `u ∈ ℝ` and `n : ℕ`,
`n * |g_n(u) - g(u)| ≤ ∑'_{k : ℤ} if n < |k| then |k c_k| else 0`. -/
theorem fourierEvenTrunc_sub_symbol_tail_bound {c : ℤ → ℝ}
    (hc : Summable fun k : ℤ ↦ |(k : ℝ) * c k|) (n : ℕ) (u : ℝ) :
    (n : ℝ) * |fourierEvenTrunc c n u - fourierEvenSymbol c u| ≤
      ∑' k : ℤ, if n < k.natAbs then |(k : ℝ) * c k| else 0 := by
  let f : ℤ → ℝ := fun k ↦ c k * Real.cos ((k : ℝ) * u)
  have hcos_le : ∀ k : ℤ, ‖f k‖ ≤ |c k| := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  have htail_eq : ∑' k : ℤ, (if n < k.natAbs then f k else 0) =
      fourierEvenSymbol c u - fourierEvenTrunc c n u := by
    have h1 : Summable fun k : ℤ ↦ if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then f k else 0 :=
      summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ (hk h).elim
    have h2 : Summable fun k : ℤ ↦ if n < k.natAbs then f k else 0 :=
      Summable.of_norm_bounded (summable_abs_of_summable_mul_abs hc) fun k ↦ by
        split_ifs
        · exact hcos_le k
        · simp
    have hsplit : ∑' k : ℤ, f k =
        (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then f k else 0) +
        (∑' k : ℤ, if n < k.natAbs then f k else 0) := by
      rw [← h1.tsum_add h2]; refine tsum_congr fun k ↦ ?_
      by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)
      · have hnot : ¬ n < k.natAbs := by simp only [Finset.mem_Icc] at hk; omega
        simp [hk, hnot]
      · have hlt : n < k.natAbs := by simp only [Finset.mem_Icc] at hk; omega
        simp [hk, hlt]
    have hfin : ∑' k : ℤ, (if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then f k else 0) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), f k := by
      rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
      · exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ (h hk).elim
      · exact fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk h).elim
    rw [hfin] at hsplit; rw [fourierEvenSymbol_def, fourierEvenTrunc_def]; linarith
  have htail_sum : Summable fun k : ℤ ↦ if n < k.natAbs then |(k : ℝ) * c k| else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) hc
  have htail_abs : Summable fun k : ℤ ↦ if n < k.natAbs then |c k| else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
      (summable_abs_of_summable_mul_abs hc)
  have hle_abs : |fourierEvenTrunc c n u - fourierEvenSymbol c u| ≤
      ∑' k : ℤ, if n < k.natAbs then |c k| else 0 := by
    rw [abs_sub_comm, ← htail_eq]
    have hnorm_sum : Summable fun k : ℤ ↦ ‖if n < k.natAbs then f k else 0‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by split_ifs; exacts [hcos_le k, by simp]) htail_abs
    calc |∑' k : ℤ, if n < k.natAbs then f k else 0|
        ≤ ∑' k : ℤ, ‖if n < k.natAbs then f k else 0‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℤ, if n < k.natAbs then |c k| else 0 :=
          Summable.tsum_le_tsum (fun k ↦ by split_ifs; exacts [hcos_le k, by simp])
            hnorm_sum htail_abs
  calc (n : ℝ) * |fourierEvenTrunc c n u - fourierEvenSymbol c u|
      ≤ (n : ℝ) * (∑' k : ℤ, if n < k.natAbs then |c k| else 0) := by gcongr
    _ = ∑' k : ℤ, (n : ℝ) * (if n < k.natAbs then |c k| else 0) := tsum_mul_left.symm
    _ ≤ ∑' k : ℤ, if n < k.natAbs then |(k : ℝ) * c k| else 0 := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) (htail_abs.mul_left _) htail_sum
        by_cases hk : n < k.natAbs
        · simp only [hk, ite_true, abs_mul]
          have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
            have h1 : (n : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk.le
            have h2 : (k.natAbs : ℝ) = |(k : ℝ)| := by
              rcases Int.natAbs_eq k with h | h <;>
                have hkR := congrArg (Int.cast (R := ℝ)) h <;>
                simp only [Int.cast_natCast, Int.cast_neg] at hkR <;>
                rw [hkR] <;> simp
            linarith
          gcongr
        · simp [hk]

/-- The weighted Fourier tail `∑'_{n < |k|} |k c_k|` tends to `0` as `n → ∞`. -/
theorem fourierEven_tail_tendsto_zero {c : ℤ → ℝ}
    (hc : Summable fun k : ℤ ↦ |(k : ℝ) * c k|) :
    Filter.Tendsto (fun n : ℕ ↦ ∑' k : ℤ, if n < k.natAbs then |(k : ℝ) * c k| else 0)
      Filter.atTop (nhds 0) := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ ∑' k : ℤ, if n < k.natAbs then |(k : ℝ) * c k| else 0)
      Filter.atTop (nhds (∑' _k : ℤ, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence hc (fun k ↦
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop k.natAbs] with n hn; simp [not_lt.mpr hn]))
      (Filter.Eventually.of_forall fun n k ↦ by
        rw [Real.norm_eq_abs]; split_ifs
        · exact (abs_abs _).le
        · rw [abs_zero]; exact abs_nonneg _)
  simpa using ht

private def antiDiagMat (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ if j.1 + k.1 + 2 = m then 1 else 0

private lemma nuclearNorm_finset_sum_le {ι : Type*} {n : ℕ} (t : Finset ι)
    (F : ι → Matrix (Fin n) (Fin n) ℝ) :
    nuclearNorm (∑ p ∈ t, F p) ≤ ∑ p ∈ t, nuclearNorm (F p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Matrix.nuclearNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.nuclearNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma norm_toLp_piSingle_one {n : ℕ} (i : Fin n) :
    ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin n, ‖(Pi.single i (1 : ℝ) : Fin n → ℝ) j‖ ^ 2 =
        if j = i then 1 else 0 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin n → ℝ))]

private lemma nuclearNorm_antiDiagMat_le (n m : ℕ) :
    nuclearNorm (antiDiagMat n m) ≤ (m : ℝ) := by
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 2 = m
  have heq : antiDiagMat n m =
      ∑ p ∈ S, Matrix.vecMulVec (Pi.single p.1 (1 : ℝ)) (Pi.single p.2 (1 : ℝ)) := by
    ext j k
    rw [antiDiagMat, Matrix.of_apply, Matrix.sum_apply]
    have hterm : ∀ p : Fin n × Fin n,
        Matrix.vecMulVec (Pi.single p.1 (1 : ℝ)) (Pi.single p.2 (1 : ℝ)) j k =
          if p = (j, k) then 1 else 0 := fun p ↦ by
      rw [Matrix.vecMulVec_apply]
      by_cases hp : p = (j, k)
      · subst hp; simp
      · have : p.1 ≠ j ∨ p.2 ≠ k := by
          by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
        rcases this with h1 | h2 <;> simp [hp, Pi.single_eq_of_ne (Ne.symm ‹_›)]
    simp_rw [hterm, Finset.sum_ite_eq']
    by_cases hjk : j.1 + k.1 + 2 = m <;> simp [S, hjk]
  have hcard : S.card ≤ m := by
    have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ p.1.1) (S : Set (Fin n × Fin n)) := by
      intro p hp q hq hpq
      have hp' : p.1.1 + p.2.1 + 2 = m := by simpa [S] using hp
      have hq' : q.1.1 + q.2.1 + 2 = m := by simpa [S] using hq
      have hpq' : p.1.1 = q.1.1 := hpq
      exact Prod.ext (Fin.ext hpq') (Fin.ext (by omega))
    have hmap : Set.MapsTo (fun p : Fin n × Fin n ↦ p.1.1) (S : Set (Fin n × Fin n))
        (Finset.range m : Set ℕ) := fun p hp ↦ by
      have hp' : p.1.1 + p.2.1 + 2 = m := by simpa [S] using hp
      simp only [Finset.mem_coe, Finset.mem_range]; omega
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmap hinj
  calc nuclearNorm (antiDiagMat n m)
      = nuclearNorm (∑ p ∈ S,
          Matrix.vecMulVec (Pi.single p.1 (1 : ℝ)) (Pi.single p.2 (1 : ℝ))) := by rw [heq]
    _ ≤ ∑ p ∈ S, nuclearNorm
          (Matrix.vecMulVec (Pi.single p.1 (1 : ℝ)) (Pi.single p.2 (1 : ℝ))) :=
        nuclearNorm_finset_sum_le S _
    _ = (S.card : ℝ) := by
        rw [Finset.sum_congr rfl fun p _ ↦ by
          rw [Matrix.nuclearNorm_vecMulVec, norm_toLp_piSingle_one, norm_toLp_piSingle_one,
            mul_one]]; simp
    _ ≤ (m : ℝ) := by exact_mod_cast hcard

/-- Uniform Hankel nuclear-norm bound:
for an even Fourier symbol `g = fourierEvenSymbol c` with `∑ |k c_k| < ∞`,
`nuclearNorm (H_n(g)) ≤ ∑'_{k : ℤ} |k c_k|` independently of `n`. -/
theorem nuclearNorm_hankelSymbolMatrix_le {c : ℤ → ℝ}
    (heven : ∀ k : ℤ, c (-k) = c k)
    (hc : Summable fun k : ℤ ↦ |(k : ℝ) * c k|) (n : ℕ) :
    nuclearNorm (hankelSymbolMatrix n (fourierEvenSymbol c)) ≤
      ∑' k : ℤ, |(k : ℝ) * c k| := by
  have heq : hankelSymbolMatrix n (fourierEvenSymbol c) =
      ∑ m ∈ Finset.Icc 2 (2 * n), c (m : ℤ) • antiDiagMat n m := by
    ext j k
    rw [hankelSymbolMatrix_apply, Matrix.sum_apply]
    have hfc : (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * ((j.1 + k.1 + 2 : ℕ) : ℂ) * (u : ℂ)) *
          (fourierEvenSymbol c u : ℂ)).re = c ((j.1 + k.1 + 2 : ℕ) : ℤ) := by
      simpa [Int.cast_natCast] using
        fourierCoeff_fourierEvenSymbol heven hc ((j.1 + k.1 + 2 : ℕ) : ℤ)
    rw [hfc]
    simp only [Matrix.smul_apply, smul_eq_mul, antiDiagMat, Matrix.of_apply, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq (Finset.Icc 2 (2 * n)) (j.1 + k.1 + 2) (fun m ↦ c (m : ℤ))]
    have hmem : j.1 + k.1 + 2 ∈ Finset.Icc 2 (2 * n) := by
      simp only [Finset.mem_Icc]; have := j.isLt; have := k.isLt; omega
    exact (ite_eq_left_iff.mpr fun h ↦ (h hmem).elim).symm
  calc nuclearNorm (hankelSymbolMatrix n (fourierEvenSymbol c))
      = nuclearNorm (∑ m ∈ Finset.Icc 2 (2 * n), c (m : ℤ) • antiDiagMat n m) := by rw [heq]
    _ ≤ ∑ m ∈ Finset.Icc 2 (2 * n), nuclearNorm (c (m : ℤ) • antiDiagMat n m) :=
        nuclearNorm_finset_sum_le _ _
    _ = ∑ m ∈ Finset.Icc 2 (2 * n), |c (m : ℤ)| * nuclearNorm (antiDiagMat n m) :=
        Finset.sum_congr rfl fun _ _ ↦ Matrix.nuclearNorm_smul _ _
    _ ≤ ∑ m ∈ Finset.Icc 2 (2 * n), |((m : ℤ) : ℝ) * c (m : ℤ)| := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rw [abs_mul, Int.cast_natCast, abs_of_nonneg hm0, mul_comm (m : ℝ)]
        exact mul_le_mul_of_nonneg_left (nuclearNorm_antiDiagMat_le n m) (abs_nonneg _)
    _ = ∑ k ∈ (Finset.Icc 2 (2 * n)).image (fun m : ℕ ↦ (m : ℤ)), |(k : ℝ) * c k| :=
        (Finset.sum_image (f := fun k : ℤ ↦ |(k : ℝ) * c k|)
          fun _ _ _ _ h ↦ Nat.cast_injective h).symm
    _ ≤ ∑' k : ℤ, |(k : ℝ) * c k| := hc.sum_le_tsum _ fun _ _ ↦ abs_nonneg _

end Papers.arxiv_2609_06727

end

end
