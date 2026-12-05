module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Sinha, "Lower Bounds for
   Linear-Oracle Online Learning", arXiv:2609.38375 (v1), https://arxiv.org/abs/2609.38375.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.TridiagonalPosDef
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Papers.arxiv_2609_38375.Model

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Basic

/-!
# The Path Construction, Geometry, Dual Increment Bound, and Span-Query Lower Bound

This module formalizes Section `\ref{sec-chain}`, Appendix `\ref{app-chain}`, and Proposition
`\ref{prop-span}` from `arXiv:2609.38375v1` (`main.tex` and
`appendix_chain.tex`), including:

1. Path Laplacian `pathLaplacian M = symTridiag M 2 (-1)` and its scaled shift
   `pathGramMatrix M D = (D^2 / 4) • (pathLaplacian M + (2 / M) • 1)`, with positive
   definiteness via the exact finite-difference quadratic form.
2. Cholesky increment vectors `pathIncrement M D i` realizing `pathGramMatrix M D`, path vertices
   `pathVertex M D j` (`w_0 = 0`, `w_j = -∑_{i < j} Δ_i`), and dual increments
   `pathDualIncrement M D r`.
3. Pairwise distance identity `\eqref{eq-path-distance}`, convex hull diameter `= D`, nested
   prefix inner product `\eqref{eq-path-prefix}`, and the M-matrix / geometric barrier inverse
   norm bound `‖Δ_r^*‖^2 ≤ √(2M) / D^2` (`\eqref{eq-path-inverse}`).
4. Least-index vertex-valued exact LMO (`leastIndexVertexLMO`), hard gradients `pathGradient`,
   and Proposition `\ref{prop-span}` (`spanQuery_regret_eq`): every span-query observed-hull
   learner incurs regret `c_p * T`.

## Main declarations

- `Papers.«arxiv-2609.38375».pathLaplacian`
- `Papers.«arxiv-2609.38375».pathGramMatrix`
- `Papers.«arxiv-2609.38375».pathGramMatrix_posDef`
- `Papers.«arxiv-2609.38375».pathIncrement`
- `Papers.«arxiv-2609.38375».pathVertex`
- `Papers.«arxiv-2609.38375».pathDomain`
- `Papers.«arxiv-2609.38375».pathDualIncrement`
- `Papers.«arxiv-2609.38375».norm_sub_pathVertex_sq`
- `Papers.«arxiv-2609.38375».diam_pathDomain`
- `Papers.«arxiv-2609.38375».inner_pathVertex_of_lt`
- `Papers.«arxiv-2609.38375».norm_sq_pathDualIncrement_le`
- `Papers.«arxiv-2609.38375».leastIndexVertexLMO`
- `Papers.«arxiv-2609.38375».pathGap`
- `Papers.«arxiv-2609.38375».pathGradient`
- `Papers.«arxiv-2609.38375».spanQuery_regret_eq`

## Source correspondence

- `appendix_chain.tex`, Appendix `\ref{app-chain}` (`\eqref{eq-path-distance}`,
  `\eqref{eq-path-prefix}`, `\eqref{eq-path-inverse}`):
  `pathLaplacian`, `pathGramMatrix`, `norm_sub_pathVertex_sq`, `diam_pathDomain`,
  `inner_pathVertex_of_lt`, `norm_sq_pathDualIncrement_le`.
- `main.tex`, Section `\ref{sec-chain}`, `\eqref{eq-path-scores}`, Proposition `\ref{prop-span}`:
  `leastIndexVertexLMO`, `pathGap`, `pathGradient`, `inner_pathGradient_pathVertex`,
  `spanQuery_regret_eq`.

-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2609_38375

private local instance instStarOrderedRingReal : StarOrderedRing ℝ := RCLike.toStarOrderedRing

section PathMatrixAndGeometry

/-- Tridiagonal path matrix `A_p ∈ ℝ^{M × M}` with `2` on the diagonal and `-1` on the
sub/superdiagonals (`Section \ref{sec-chain}`). -/
def pathLaplacian (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.symTridiag M (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ))

/-- Definitional formula for `pathLaplacian`. -/
lemma pathLaplacian_def (M : ℕ) :
    pathLaplacian M = Matrix.symTridiag M (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ)) := rfl

/-- `pathLaplacian M` is symmetric. -/
lemma isSymm_pathLaplacian (M : ℕ) : (pathLaplacian M).IsSymm :=
  Matrix.isSymm_symTridiag M _ _

/-- `pathLaplacian M` is Hermitian. -/
lemma isHermitian_pathLaplacian (M : ℕ) : (pathLaplacian M).IsHermitian :=
  Matrix.isHermitian_symTridiag M _ _

/-- Unshifted matrix `B = A_p + (2 / M) I_M`. -/
def pathNormalizedMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  pathLaplacian M + (2 / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ)

/-- Definitional formula for `pathNormalizedMatrix`. -/
lemma pathNormalizedMatrix_def (M : ℕ) :
    pathNormalizedMatrix M =
      pathLaplacian M + (2 / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ) := rfl

/-- Gram matrix `K = (D^2 / 4) (A_p + (2 / M) I_M)` (`Section \ref{sec-chain}`). -/
def pathGramMatrix (M : ℕ) (D : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (D ^ 2 / 4) • pathNormalizedMatrix M

/-- Definitional formula for `pathGramMatrix`. -/
lemma pathGramMatrix_def (M : ℕ) (D : ℝ) :
    pathGramMatrix M D = (D ^ 2 / 4) • pathNormalizedMatrix M := rfl

private lemma sum_sq_diff_aux :
    ∀ (M : ℕ) (y : Fin M → ℝ),
      (∑ k : Fin M, 2 * y k ^ 2) +
        ∑ k : Fin (M - 1), 2 * (-1 : ℝ) * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩ =
        match M with
        | 0 => 0
        | n + 1 =>
            y 0 ^ 2 +
              (∑ k : Fin n, (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2) +
              y ⟨n, Nat.lt_succ_self n⟩ ^ 2
  | 0, y => by simp
  | 1, y => by
      simp
      ring
  | n + 2, y => by
      have hsplit : (∑ k : Fin (n + 2), 2 * y k ^ 2) =
          (∑ k : Fin (n + 1), y ⟨k.1, by omega⟩ ^ 2) +
            (∑ k : Fin (n + 1), y ⟨k.1 + 1, by omega⟩ ^ 2) +
            y 0 ^ 2 + y ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ^ 2 := by
        have hs1 : (∑ k : Fin (n + 2), y k ^ 2) =
            (∑ k : Fin (n + 1), y ⟨k.1, by omega⟩ ^ 2) +
              y ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ^ 2 := by
          rw [Fin.sum_univ_castSucc]; rfl
        have hs2 : (∑ k : Fin (n + 2), y k ^ 2) =
            y 0 ^ 2 + ∑ k : Fin (n + 1), y ⟨k.1 + 1, by omega⟩ ^ 2 := by
          rw [Fin.sum_univ_succ]; rfl
        calc (∑ k : Fin (n + 2), 2 * y k ^ 2)
            = 2 * ∑ k : Fin (n + 2), y k ^ 2 := by rw [Finset.mul_sum]
          _ = (∑ k : Fin (n + 2), y k ^ 2) + (∑ k : Fin (n + 2), y k ^ 2) := two_mul _
          _ = _ := by rw [hs1] at *; nth_rw 1 [hs2]; ring
      have hcross : (∑ k : Fin (n + 2 - 1),
          2 * (-1 : ℝ) * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩) =
          ∑ k : Fin (n + 1), (-2 * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩) := by
        refine Fintype.sum_equiv (finCongr (by omega : n + 2 - 1 = n + 1)) _ _ fun k ↦ ?_
        simp only [finCongr_apply, Fin.val_cast]
        ring
      rw [hsplit, hcross]
      have hcomb : (∑ k : Fin (n + 1), y ⟨k.1, by omega⟩ ^ 2) +
          (∑ k : Fin (n + 1), y ⟨k.1 + 1, by omega⟩ ^ 2) +
          ∑ k : Fin (n + 1), (-2 * y ⟨k.1, by omega⟩ * y ⟨k.1 + 1, by omega⟩) =
          ∑ k : Fin (n + 1), (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith

/-- Finite-difference quadratic form formula for `pathLaplacian M`:
for `M ≥ 1`, `y ⬝ᵥ pathLaplacian M *ᵥ y = y₀^2 + ∑ (y_i - y_{i+1})^2 + y_{M-1}^2 ≥ 0`. -/
lemma dotProduct_pathLaplacian_mulVec_nonneg (M : ℕ) (y : Fin M → ℝ) :
    0 ≤ y ⬝ᵥ (pathLaplacian M *ᵥ y) := by
  rw [pathLaplacian_def, Matrix.symTridiag_quadraticForm_eq_sum, sum_sq_diff_aux M y]
  cases M with
  | zero => exact le_rfl
  | succ n => positivity

/-- Positive definiteness of `pathLaplacian M` for `M ≥ 1` (matches `Appendix \ref{app-chain}`). -/
lemma pathLaplacian_posDef {M : ℕ} (hM : 1 ≤ M) : (pathLaplacian M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_pathLaplacian M) fun y hy ↦ ?_
  rw [star_trivial, pathLaplacian_def, Matrix.symTridiag_quadraticForm_eq_sum, sum_sq_diff_aux M y]
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have hle0 : (0 : ℝ) ≤ y 0 ^ 2 +
      (∑ k : Fin n, (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2) +
      y ⟨n, Nat.lt_succ_self n⟩ ^ 2 := by positivity
  refine lt_of_le_of_ne hle0 fun h0 ↦ hy (funext fun i ↦ ?_)
  have hy0 : y 0 = 0 := by
    have hsq : y 0 ^ 2 ≤ 0 := by
      have h2 : 0 ≤ (∑ k : Fin n, (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2) +
          y ⟨n, Nat.lt_succ_self n⟩ ^ 2 := by positivity
      linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hdiff : ∀ k : Fin n, y ⟨k.1, by omega⟩ = y ⟨k.1 + 1, by omega⟩ := fun k ↦ by
    have hsum_le : (∑ j : Fin n, (y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩) ^ 2) ≤ 0 := by
      have h1 : 0 ≤ y 0 ^ 2 := sq_nonneg _
      have h3 : 0 ≤ y ⟨n, Nat.lt_succ_self n⟩ ^ 2 := sq_nonneg _
      linarith
    have hsingle : (y ⟨k.1, by omega⟩ - y ⟨k.1 + 1, by omega⟩) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun j : Fin n ↦ (y ⟨j.1, by omega⟩ - y ⟨j.1 + 1, by omega⟩) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans hsum_le
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsingle (sq_nonneg _)))
  have hconst : ∀ m : ℕ, ∀ hm : m < n + 1, y ⟨m, hm⟩ = 0 := by
    intro m
    induction m with
    | zero => intro _; exact hy0
    | succ m ihm =>
        intro hm
        have hprev := ihm (by omega)
        have hd := hdiff ⟨m, by omega⟩
        change y ⟨m, _⟩ = y ⟨m + 1, hm⟩ at hd
        rw [← hd, hprev]
  exact hconst i.1 i.2

/-- `pathNormalizedMatrix M` is Hermitian. -/
lemma isHermitian_pathNormalizedMatrix (M : ℕ) : (pathNormalizedMatrix M).IsHermitian := by
  rw [pathNormalizedMatrix_def]
  refine (isHermitian_pathLaplacian M).add ?_
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- `pathNormalizedMatrix M` is symmetric. -/
lemma isSymm_pathNormalizedMatrix (M : ℕ) : (pathNormalizedMatrix M).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_pathNormalizedMatrix M)

/-- `pathNormalizedMatrix M` is positive definite for `M ≥ 1`. -/
theorem pathNormalizedMatrix_posDef {M : ℕ} (hM : 1 ≤ M) :
    (pathNormalizedMatrix M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_pathNormalizedMatrix M) fun y hy ↦ ?_
  rw [star_trivial, pathNormalizedMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ y ⬝ᵥ (pathLaplacian M *ᵥ y) := dotProduct_pathLaplacian_mulVec_nonneg M y
  have h2 : 0 < (2 / (M : ℝ)) := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    positivity
  have hy_pos : 0 < y ⬝ᵥ y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (y k))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  linarith [mul_pos h2 hy_pos]

/-- `pathGramMatrix M D` is positive definite whenever `M ≥ 1` and `D > 0`. -/
theorem pathGramMatrix_posDef {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    (pathGramMatrix M D).PosDef :=
  (pathNormalizedMatrix_posDef hM).smul (by positivity)

/-- `pathGramMatrix M D` is positive semidefinite for all `M, D`. -/
theorem pathGramMatrix_posSemidef (M : ℕ) (D : ℝ) :
    (pathGramMatrix M D).PosSemidef := by
  by_cases hM : 1 ≤ M
  · by_cases hD : D = 0
    · subst hD
      have h0 : pathGramMatrix M 0 = 0 := by simp [pathGramMatrix_def]
      rw [h0]
      exact Matrix.PosSemidef.zero
    · have hsq : 0 < D ^ 2 / 4 := by positivity
      exact ((pathNormalizedMatrix_posDef hM).posSemidef).smul hsq.le
  · have hM0 : M = 0 := by omega
    subst hM0
    have h0 : pathGramMatrix 0 D = 0 := by ext i; exact Fin.elim0 i
    rw [h0]
    exact Matrix.PosSemidef.zero

/-- Canonical lower-triangular Cholesky factor of `pathGramMatrix M D`. -/
def pathCholeskyFactor (M : ℕ) (D : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (pathGramMatrix_posSemidef M D).choleskyLower

/-- Path increment vector `Δ_i ∈ EuclideanSpace ℝ (Fin M)`, given by column `i` of the
Cholesky factor of `pathGramMatrix M D`. -/
def pathIncrement (M : ℕ) (D : ℝ) (i : Fin M) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun k ↦ (pathCholeskyFactor M D) k i)

/-- The increments `pathIncrement M D` have Gram matrix `pathGramMatrix M D`. -/
theorem gram_pathIncrement (M : ℕ) (D : ℝ) :
    Matrix.gram ℝ (pathIncrement M D) = pathGramMatrix M D := by
  ext i j
  rw [Matrix.gram_apply, PiLp.inner_apply]
  have hcol :
      (∑ k : Fin M, inner ℝ (pathIncrement M D i k) (pathIncrement M D j k)) =
        ((pathCholeskyFactor M D)ᵀ * pathCholeskyFactor M D) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [pathIncrement, Matrix.transpose_apply, mul_comm]
  rw [hcol, pathCholeskyFactor, Matrix.PosSemidef.transpose_choleskyLower_mul_self]

/-- Inner product of two path increments equals the `(i, j)` entry of `pathGramMatrix M D`. -/
@[simp]
theorem inner_pathIncrement (M : ℕ) (D : ℝ) (i j : Fin M) :
    inner ℝ (pathIncrement M D i) (pathIncrement M D j) = pathGramMatrix M D i j := by
  simpa only [Matrix.gram_apply] using
    congrFun (congrFun (gram_pathIncrement M D) i) j

/-- For `M ≥ 1, D > 0`, the path increments `pathIncrement M D` are linearly independent. -/
theorem linearIndependent_pathIncrement {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    LinearIndependent ℝ (pathIncrement M D) := by
  rw [← Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℝ), gram_pathIncrement]
  exact pathGramMatrix_posDef hM hD

/-- Path vertices `w_0, w_1, ..., w_M` (`Fin (M + 1)`):
`w_j = - ∑_{i < j} Δ_i` (with `w_0 = 0`). Note 0-indexed `j : Fin (M + 1)` corresponds to
1-indexed vertex `w_{j+1}` in the paper. -/
def pathVertex (M : ℕ) (D : ℝ) (j : Fin (M + 1)) : EuclideanSpace ℝ (Fin M) :=
  -∑ i : Fin M, if i.1 < j.1 then pathIncrement M D i else 0

/-- Definitional formula for `pathVertex`. -/
lemma pathVertex_def (M : ℕ) (D : ℝ) (j : Fin (M + 1)) :
    pathVertex M D j = -∑ i : Fin M, if i.1 < j.1 then pathIncrement M D i else 0 := rfl

/-- Initial path vertex `w_0 = 0`. -/
@[simp]
lemma pathVertex_zero (M : ℕ) (D : ℝ) : pathVertex M D 0 = 0 := by
  simp [pathVertex_def]

/-- Contiguous vertex difference `w_i - w_j = ∑_{i ≤ k < j} Δ_k` when `i ≤ j`. -/
lemma pathVertex_sub_of_le (M : ℕ) (D : ℝ) {i j : Fin (M + 1)} (hij : i.1 ≤ j.1) :
    pathVertex M D i - pathVertex M D j =
      ∑ k : Fin M, if i.1 ≤ k.1 ∧ k.1 < j.1 then pathIncrement M D k else 0 := by
  rw [pathVertex_def, pathVertex_def, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkj : k.1 < j.1
  · by_cases hik : i.1 ≤ k.1
    · have hnot : ¬ k.1 < i.1 := by omega
      simp [hkj, hnot, hik]
    · have hki : k.1 < i.1 := by omega
      simp [hkj, hki, hik]
  · have hnot : ¬ k.1 < i.1 := by omega
    simp [hkj, hnot]

/-- Convex hull of the `M + 1` path vertices (`Section \ref{sec-chain}`). -/
def pathDomain (M : ℕ) (D : ℝ) : Set (EuclideanSpace ℝ (Fin M)) :=
  convexHull ℝ (Set.range (pathVertex M D))

/-- Definitional formula for `pathDomain`. -/
lemma pathDomain_def (M : ℕ) (D : ℝ) :
    pathDomain M D = convexHull ℝ (Set.range (pathVertex M D)) := rfl

private lemma indicator_quad_pathLaplacian (M a b : ℕ) (ha : a ≤ b) (hb : b ≤ M) :
    let h : Fin M → ℝ := fun k ↦ if a ≤ k.1 ∧ k.1 < b then 1 else 0
    h ⬝ᵥ (pathLaplacian M *ᵥ h) = if a < b then 2 else 0 := by
  intro h
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte, pathLaplacian_def, Matrix.symTridiag_quadraticForm_eq_sum,
      sum_sq_diff_aux M h]
    obtain ⟨n, hM⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    subst hM
    dsimp only
    have hzero : (if a = 0 then (1 : ℝ) else 0) = h 0 := by
      by_cases ha0 : a = 0
      · subst ha0; simp [h, hab]
      · simp [h, ha0, show ¬ a ≤ 0 by omega]
    have h0_sq : h 0 ^ 2 = if a = 0 then 1 else 0 := by
      rw [← hzero]
      split_ifs <;> norm_num
    have hn_sq : h ⟨n, Nat.lt_succ_self n⟩ ^ 2 = if b = n + 1 then 1 else 0 := by
      by_cases hbn : b = n + 1
      · subst hbn
        have ha_le : a ≤ n := by omega
        simp [h, ha_le]
      · have hnot : ¬ n < b := by omega
        simp [h, hbn, hnot]
    have hdiff_sum :
        (∑ k : Fin n, (h ⟨k.1, by omega⟩ - h ⟨k.1 + 1, by omega⟩) ^ 2) =
          (if 0 < a then 1 else 0) + (if b ≤ n then 1 else 0) := by
      have hterm : ∀ k : Fin n,
          (h ⟨k.1, by omega⟩ - h ⟨k.1 + 1, by omega⟩) ^ 2 =
            (if k.1 + 1 = a then (1 : ℝ) else 0) + (if k.1 + 1 = b then (1 : ℝ) else 0) := by
        intro k
        by_cases hka : k.1 + 1 = a
        · dsimp [h]
          simp only [hka, ↓reduceIte]
          split_ifs <;> first | omega | norm_num
        · by_cases hkb : k.1 + 1 = b
          · dsimp [h]
            simp only [hkb, ↓reduceIte]
            split_ifs <;> first | omega | norm_num
          · have heqv : (a ≤ k.1 ∧ k.1 < b) ↔ (a ≤ k.1 + 1 ∧ k.1 + 1 < b) := by omega
            dsimp [h]
            simp only [hka, hkb, ↓reduceIte]
            by_cases c1 : a ≤ k.1 ∧ k.1 < b
            · have c2 : a ≤ k.1 + 1 ∧ k.1 + 1 < b := heqv.mp c1
              simp [c1, c2]
            · have c2 : ¬ (a ≤ k.1 + 1 ∧ k.1 + 1 < b) := fun h2 ↦ c1 (heqv.mpr h2)
              simp [c1, c2]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ k : Fin n, if k.1 + 1 = a then (1 : ℝ) else 0) = if 0 < a then 1 else 0 := by
        by_cases ha0 : 0 < a
        · simp only [ha0, ↓reduceIte]
          let ka : Fin n := ⟨a - 1, by omega⟩
          rw [Finset.sum_eq_single ka]
          · have : ka.1 + 1 = a := by dsimp [ka]; omega
            simp [this]
          · intro k _ hk
            have : k.1 + 1 ≠ a := fun heq ↦ hk (Fin.ext (by dsimp [ka]; omega))
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [ha0, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have : k.1 + 1 ≠ a := by omega
          simp [this]
      have h2 : (∑ k : Fin n, if k.1 + 1 = b then (1 : ℝ) else 0) = if b ≤ n then 1 else 0 := by
        by_cases hbn : b ≤ n
        · simp only [hbn, ↓reduceIte]
          let kb : Fin n := ⟨b - 1, by omega⟩
          rw [Finset.sum_eq_single kb]
          · have : kb.1 + 1 = b := by dsimp [kb]; omega
            simp [this]
          · intro k _ hk
            have : k.1 + 1 ≠ b := fun heq ↦ hk (Fin.ext (by dsimp [kb]; omega))
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [hbn, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have : k.1 + 1 ≠ b := by omega
          simp [this]
      rw [h1, h2]
    rw [h0_sq, hn_sq, hdiff_sum]
    have ha_case : (if a = 0 then (1 : ℝ) else 0) + (if 0 < a then 1 else 0) = 1 := by
      by_cases ha0 : a = 0
      · subst ha0; norm_num
      · have hpos : 0 < a := by omega
        simp [ha0, hpos]
    have hb_case : (if b ≤ n then (1 : ℝ) else 0) + (if b = n + 1 then 1 else 0) = 1 := by
      by_cases hbn : b ≤ n
      · have hne : b ≠ n + 1 := by omega
        simp [hbn, hne]
      · have heq : b = n + 1 := by omega
        simp [heq]
    linarith
  · have hzero : h = 0 := funext fun k ↦ by
      have : ¬ (a ≤ k.1 ∧ k.1 < b) := by omega
      simp [h, this]
    simp [hab, hzero]

/-- **Equation `\eqref{eq-path-distance}`**: for `i < j`,
`‖w_i - w_j‖^2 = (D^2 / 4) (2 + 2(j - i) / M)`. -/
theorem norm_sub_pathVertex_sq {M : ℕ} (D : ℝ) {i j : Fin (M + 1)} (hij : i.1 < j.1) :
    ‖pathVertex M D i - pathVertex M D j‖ ^ 2 =
      (D ^ 2 / 4) * (2 + 2 * ((j.1 - i.1 : ℕ) : ℝ) / (M : ℝ)) := by
  let h : Fin M → ℝ := fun k ↦ if i.1 ≤ k.1 ∧ k.1 < j.1 then 1 else 0
  have hvec : pathVertex M D i - pathVertex M D j = ∑ k : Fin M, h k • pathIncrement M D k := by
    rw [pathVertex_sub_of_le M D hij.le]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [h]
    split_ifs <;> simp
  have hsq : ‖pathVertex M D i - pathVertex M D j‖ ^ 2 =
      h ⬝ᵥ (pathGramMatrix M D *ᵥ h) := by
    rw [← real_inner_self_eq_norm_sq, hvec, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_pathIncrement]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsq, pathGramMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    pathNormalizedMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul,
    indicator_quad_pathLaplacian M i.1 j.1 hij.le (by omega)]
  simp only [hij, ↓reduceIte]
  have hdot : h ⬝ᵥ h = ((j.1 - i.1 : ℕ) : ℝ) := by
    simp only [dotProduct]
    have hterm : ∀ k : Fin M, h k * h k = if i.1 ≤ k.1 ∧ k.1 < j.1 then (1 : ℝ) else 0 := fun k ↦ by
      dsimp [h]; split_ifs <;> norm_num
    simp_rw [hterm]
    have hfin : (∑ k : Fin M, if i.1 ≤ k.1 ∧ k.1 < j.1 then (1 : ℝ) else 0) =
        ∑ k ∈ (Finset.univ.filter fun k : Fin M ↦ i.1 ≤ k.1 ∧ k.1 < j.1), 1 := by
      simp
    rw [hfin, Finset.sum_const, nsmul_eq_mul, mul_one]
    let f : ↥(Finset.univ.filter fun k : Fin M ↦ i.1 ≤ k.1 ∧ k.1 < j.1) ≃ Fin (j.1 - i.1) :=
      { toFun k := ⟨k.1.1 - i.1, by
          have hk := (Finset.mem_filter.mp k.2).2
          omega⟩
        invFun r := ⟨⟨i.1 + r.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        left_inv k := by
          ext; have hk := (Finset.mem_filter.mp k.2).2; dsimp; omega
        right_inv r := by
          ext; dsimp; omega }
    have hcard : (Finset.univ.filter fun k : Fin M ↦ i.1 ≤ k.1 ∧ k.1 < j.1).card = j.1 - i.1 := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr f
    rw [hcard]
  rw [hdot]
  ring

/-- Distance between distinct vertices `w_i, w_j` is at most `D` when `0 ≤ D`. -/
lemma norm_sub_pathVertex_le {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 ≤ D) (i j : Fin (M + 1)) :
    ‖pathVertex M D i - pathVertex M D j‖ ≤ D := by
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · have hsq := norm_sub_pathVertex_sq D hij
    have hle : ((j.1 - i.1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : j.1 - i.1 ≤ M)
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hbound : ‖pathVertex M D i - pathVertex M D j‖ ^ 2 ≤ D ^ 2 := by
      rw [hsq]
      have hfac : 2 + 2 * ((j.1 - i.1 : ℕ) : ℝ) / (M : ℝ) ≤ 4 := by
        have : 2 * ((j.1 - i.1 : ℕ) : ℝ) / (M : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hMpos]
          linarith
        linarith
      nlinarith [sq_nonneg D]
    exact (abs_le_of_sq_le_sq' hbound hD).2
  · have heq : i = j := Fin.ext hij
    subst heq; simpa using hD
  · rw [norm_sub_rev]
    have hsq := norm_sub_pathVertex_sq D hij
    have hle : ((i.1 - j.1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : i.1 - j.1 ≤ M)
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hbound : ‖pathVertex M D j - pathVertex M D i‖ ^ 2 ≤ D ^ 2 := by
      rw [hsq]
      have hfac : 2 + 2 * ((i.1 - j.1 : ℕ) : ℝ) / (M : ℝ) ≤ 4 := by
        have : 2 * ((i.1 - j.1 : ℕ) : ℝ) / (M : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hMpos]
          linarith
        linarith
      nlinarith [sq_nonneg D]
    exact (abs_le_of_sq_le_sq' hbound hD).2

/-- Diameter of `pathDomain M D` is exactly `D` for `M ≥ 1` and `D ≥ 0`. -/
theorem diam_pathDomain {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 ≤ D) :
    Metric.diam (pathDomain M D) = D := by
  rw [pathDomain_def, convexHull_diam]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le hD ?_) ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [dist_eq_norm]
    exact norm_sub_pathVertex_le hM hD i j
  · have hdist : dist (pathVertex M D 0) (pathVertex M D ⟨M, Nat.lt_succ_self M⟩) = D := by
      rw [dist_eq_norm]
      have hsq : ‖pathVertex M D 0 - pathVertex M D ⟨M, Nat.lt_succ_self M⟩‖ ^ 2 = D ^ 2 := by
        rw [norm_sub_pathVertex_sq D (by change 0 < M; omega)]
        have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
        simp only [Fin.val_zero, tsub_zero]
        field_simp
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) hD).mp hsq
    calc D = dist (pathVertex M D 0) (pathVertex M D ⟨M, Nat.lt_succ_self M⟩) := hdist.symm
      _ ≤ Metric.diam (Set.range (pathVertex M D)) :=
          Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
            ⟨0, rfl⟩ ⟨⟨M, Nat.lt_succ_self M⟩, rfl⟩

/-- **Equation `\eqref{eq-path-prefix}`**: for `1 ≤ i < j ≤ M` (0-indexed vertices),
`⟪w_i, w_j⟫_ℝ = (D^2 / 4) (1 + 2 i / M)`. -/
theorem inner_pathVertex_of_lt {M : ℕ} (D : ℝ) {i j : Fin (M + 1)}
    (hi : 1 ≤ i.1) (hij : i.1 < j.1) :
    inner ℝ (pathVertex M D i) (pathVertex M D j) =
      (D ^ 2 / 4) * (1 + 2 * (i.1 : ℝ) / (M : ℝ)) := by
  have hi_pos : (0 : Fin (M + 1)).1 < i.1 := by simp only [Fin.val_zero]; omega
  have hj_pos : (0 : Fin (M + 1)).1 < j.1 := by simp only [Fin.val_zero]; omega
  have h0i : ‖pathVertex M D 0 - pathVertex M D i‖ ^ 2 =
      (D ^ 2 / 4) * (2 + 2 * (i.1 : ℝ) / (M : ℝ)) := by
    simpa using norm_sub_pathVertex_sq D hi_pos
  have h0j : ‖pathVertex M D 0 - pathVertex M D j‖ ^ 2 =
      (D ^ 2 / 4) * (2 + 2 * (j.1 : ℝ) / (M : ℝ)) := by
    simpa using norm_sub_pathVertex_sq D hj_pos
  have hij_sq := norm_sub_pathVertex_sq D hij
  rw [pathVertex_zero, zero_sub, norm_neg] at h0i h0j
  have hpol : ‖pathVertex M D i - pathVertex M D j‖ ^ 2 =
      ‖pathVertex M D i‖ ^ 2 - 2 * inner ℝ (pathVertex M D i) (pathVertex M D j) +
        ‖pathVertex M D j‖ ^ 2 := norm_sub_sq_real _ _
  have hcast : ((j.1 - i.1 : ℕ) : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) := by
    rw [Nat.cast_sub hij.le]
  rw [h0i, h0j, hij_sq, hcast] at hpol
  ring_nf at hpol ⊢
  linarith

end PathMatrixAndGeometry

section DualIncrementsAndInverseBound

/-- Dual increment vectors `Δ_r^* = ∑_j (K⁻¹)_{j r} Δ_j`, satisfying `⟪Δ_r^*, Δ_i⟫ = δ_{r i}` and
`‖Δ_r^*‖^2 = (K⁻¹)_{r r}` (`Section \ref{sec-chain}`). -/
def pathDualIncrement (M : ℕ) (D : ℝ) (r : Fin M) : EuclideanSpace ℝ (Fin M) :=
  ∑ j : Fin M, (pathGramMatrix M D)⁻¹ j r • pathIncrement M D j

/-- Definitional formula for `pathDualIncrement`. -/
lemma pathDualIncrement_def (M : ℕ) (D : ℝ) (r : Fin M) :
    pathDualIncrement M D r = ∑ j : Fin M, (pathGramMatrix M D)⁻¹ j r • pathIncrement M D j := rfl

/-- Duality relation `⟪Δ_r^*, Δ_i⟫ = 1` if `i = r` and `0` otherwise. -/
theorem inner_pathDualIncrement_pathIncrement {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D)
    (r i : Fin M) :
    inner ℝ (pathDualIncrement M D r) (pathIncrement M D i) = if i = r then 1 else 0 := by
  have hKdet : IsUnit (pathGramMatrix M D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (pathGramMatrix_posDef hM hD).isUnit
  have hKinv : pathGramMatrix M D * (pathGramMatrix M D)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hKdet
  have hKsymm : (pathGramMatrix M D).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (pathGramMatrix_posDef hM hD).isHermitian
  rw [pathDualIncrement_def, sum_inner]
  simp_rw [real_inner_smul_left, inner_pathIncrement]
  have hmul : (∑ j : Fin M, (pathGramMatrix M D)⁻¹ j r * pathGramMatrix M D j i) =
      (pathGramMatrix M D * (pathGramMatrix M D)⁻¹) i r := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hKsymm.apply j i, mul_comm]
  rw [hmul, hKinv, Matrix.one_apply]

/-- Loss inner product `\eqref{eq-path-scores}`: `⟪Δ_r^*, w_j⟫ = 0` for `j ≤ r`, `-1` for
`j > r` (0-indexed: `w_j` sums `-Δ_i` for `i < j`, so `r < j` iff `Δ_r` appears). -/
theorem inner_pathDualIncrement_pathVertex {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D)
    (r : Fin M) (j : Fin (M + 1)) :
    inner ℝ (pathDualIncrement M D r) (pathVertex M D j) = if r.1 < j.1 then -1 else 0 := by
  rw [pathVertex_def, inner_neg_right, inner_sum]
  have hterm : ∀ i : Fin M,
      inner ℝ (pathDualIncrement M D r) (if i.1 < j.1 then pathIncrement M D i else 0) =
        if i = r ∧ i.1 < j.1 then 1 else 0 := fun i ↦ by
    by_cases hij : i.1 < j.1
    · simp only [hij, ↓reduceIte, inner_pathDualIncrement_pathIncrement hM hD r i]
      by_cases hir : i = r
      · subst hir; simp
      · simp [hir]
    · simp [hij]
  simp_rw [hterm]
  by_cases hrj : r.1 < j.1
  · simp only [hrj, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp [hrj]
    · intro i _ hne
      have : ¬ (i = r ∧ i.1 < j.1) := fun h ↦ hne h.1
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hrj, ↓reduceIte, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : ¬ (i = r ∧ i.1 < j.1) := by rintro ⟨rfl, h⟩; exact hrj h
    simp [this]

/-- Exact norm identity `‖Δ_r^*‖^2 = (K⁻¹)_{r r}`. -/
theorem norm_sq_pathDualIncrement {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) (r : Fin M) :
    ‖pathDualIncrement M D r‖ ^ 2 = (pathGramMatrix M D)⁻¹ r r := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 2 [pathDualIncrement_def]
  rw [inner_sum]
  have hterm : ∀ j : Fin M,
      inner ℝ (pathDualIncrement M D r) ((pathGramMatrix M D)⁻¹ j r • pathIncrement M D j) =
        if j = r then (pathGramMatrix M D)⁻¹ r r else 0 := fun j ↦ by
    rw [real_inner_smul_right, inner_pathDualIncrement_pathIncrement hM hD r j]
    by_cases hjr : j = r
    · subst hjr; simp
    · simp [hjr]
  simp_rw [hterm]
  simp

private lemma pathNormalizedMatrix_mulVec_apply (M : ℕ) (y : Fin M → ℝ) (j : Fin M) :
    (pathNormalizedMatrix M *ᵥ y) j =
      (2 + 2 / (M : ℝ)) * y j -
        (if h₁ : 0 < j.1 then y ⟨j.1 - 1, by omega⟩ else 0) -
        (if h₂ : j.1 + 1 < M then y ⟨j.1 + 1, h₂⟩ else 0) := by
  rw [pathNormalizedMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, pathLaplacian_def, Matrix.mulVec]
  change (∑ k : Fin M, Matrix.symTridiag M (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ)) j k * y k) +
      2 / (M : ℝ) * y j = _
  have hsplit : ∀ k : Fin M,
      Matrix.symTridiag M (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ)) j k * y k =
        (if k = j then 2 * y j else 0) +
          (if k.1 + 1 = j.1 then -y k else 0) +
          (if j.1 + 1 = k.1 then -y k else 0) := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [Matrix.symTridiag_apply_self]
    · by_cases h1 : k.1 + 1 = j.1
      · have h2 : j.1 + 1 ≠ k.1 := by omega
        have hp := Matrix.symTridiag_pred (N := M) (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ))
          ⟨k.1, by omega⟩
        have hj_eq : (⟨k.1 + 1, by omega⟩ : Fin M) = j := Fin.ext h1
        rw [hj_eq] at hp
        simp [hkj, h1, h2, hp]
      · by_cases h2 : j.1 + 1 = k.1
        · have hs := Matrix.symTridiag_succ (N := M) (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ))
            ⟨j.1, by omega⟩
          have hk_eq : (⟨j.1 + 1, by omega⟩ : Fin M) = k := Fin.ext h2
          rw [hk_eq] at hs
          simp [hkj, h1, h2, hs]
        · have hz := Matrix.symTridiag_eq_zero_of_dist_gt_one (N := M)
            (fun _ ↦ (2 : ℝ)) (fun _ ↦ (-1 : ℝ)) (Ne.symm hkj) h2 h1
          simp [hkj, h1, h2, hz]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s1 : (∑ k : Fin M, if k = j then 2 * y j else 0) = 2 * y j := by
    simp [Finset.sum_ite_eq']
  have s2 : (∑ k : Fin M, if k.1 + 1 = j.1 then -y k else 0) =
      if h₁ : 0 < j.1 then -y ⟨j.1 - 1, by omega⟩ else 0 := by
    by_cases h1 : 0 < j.1
    · simp only [h1, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
      · simp [show (j.1 - 1) + 1 = j.1 by omega]
      · intro k _ hne
        have : k.1 + 1 ≠ j.1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h1, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have : k.1 + 1 ≠ j.1 := by omega
      simp [this]
  have s3 : (∑ k : Fin M, if j.1 + 1 = k.1 then -y k else 0) =
      if h₂ : j.1 + 1 < M then -y ⟨j.1 + 1, h₂⟩ else 0 := by
    by_cases h2 : j.1 + 1 < M
    · simp only [h2, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1 + 1, h2⟩]
      · simp
      · intro k _ hne
        have : j.1 + 1 ≠ k.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [h2, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have : j.1 + 1 ≠ k.1 := by omega
      simp [this]
  rw [s1, s2, s3]
  split_ifs <;> ring

private lemma pathNormalizedMatrix_mulVec_nonneg_imp_nonneg {M : ℕ} (hM : 1 ≤ M) {y : Fin M → ℝ}
    (hy : ∀ i : Fin M, 0 ≤ (pathNormalizedMatrix M *ᵥ y) i) (i : Fin M) : 0 ≤ y i := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ y hne
  by_contra hi
  have hy_lt : y i < 0 := lt_of_not_ge hi
  have hi₀_lt : y i₀ < 0 := (hi₀ i (Finset.mem_univ _)).trans_lt hy_lt
  have hrow := pathNormalizedMatrix_mulVec_apply M y i₀
  have hp1 : y i₀ ≤ if h₁ : 0 < i₀.1 then y ⟨i₀.1 - 1, by omega⟩ else 0 := by
    split_ifs with h₁
    · exact hi₀ _ (Finset.mem_univ _)
    · exact hi₀_lt.le
  have hp2 : y i₀ ≤ if h₂ : i₀.1 + 1 < M then y ⟨i₀.1 + 1, h₂⟩ else 0 := by
    split_ifs with h₂
    · exact hi₀ _ (Finset.mem_univ _)
    · exact hi₀_lt.le
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hneg : (pathNormalizedMatrix M *ᵥ y) i₀ ≤ (2 / (M : ℝ)) * y i₀ := by
    rw [hrow]; linarith
  have hlt0 : (pathNormalizedMatrix M *ᵥ y) i₀ < 0 :=
    hneg.trans_lt (mul_neg_of_pos_of_neg (by positivity) hi₀_lt)
  linarith [hy i₀]

/-- **Equation `\eqref{eq-path-inverse}`**: for every `r : Fin M`,
`‖Δ_r^*‖^2 = (K⁻¹)_{r r} ≤ √(2 M) / D^2`. -/
theorem norm_sq_pathDualIncrement_le {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) (r : Fin M) :
    ‖pathDualIncrement M D r‖ ^ 2 ≤ Real.sqrt (2 * (M : ℝ)) / D ^ 2 := by
  rw [norm_sq_pathDualIncrement hM hD r]
  let B := pathNormalizedMatrix M
  have hBpd : B.PosDef := pathNormalizedMatrix_posDef hM
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det (A := B)).mp hBpd.isUnit
  have hBinv : (pathGramMatrix M D)⁻¹ = (4 / D ^ 2) • B⁻¹ := by
    have : Invertible (D ^ 2 / 4) := invertibleOfNonzero (by positivity)
    rw [pathGramMatrix_def, Matrix.inv_smul (A := B) (D ^ 2 / 4) hBdet]
    congr 1
    simp [invOf_eq_inv]
  rw [hBinv, Matrix.smul_apply, smul_eq_mul]
  let μ : ℝ := 2 / (M : ℝ)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hμpos : 0 < μ := by positivity
  let S : ℝ := Real.sqrt (μ * (4 + μ))
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hSsq : S ^ 2 = μ * (4 + μ) := Real.sq_sqrt (by positivity)
  let ϱ : ℝ := (2 + μ - S) / 2
  have hϱ_pos : 0 < ϱ := by
    have hlt : S < 2 + μ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 + μ)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    dsimp [ϱ]
    linarith
  have hϱ_le : ϱ < 1 := by
    have hgt : μ < S := by
      rw [← Real.sqrt_sq hμpos.le]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    dsimp [ϱ]
    linarith
  have hϱ_quad : ϱ ^ 2 - (2 + μ) * ϱ + 1 = 0 := by
    dsimp [ϱ]
    nlinarith [hSsq]
  have hϱ_sub : 2 + μ - 2 * ϱ = S := by
    dsimp [ϱ]; ring
  let ψ : Fin M → ℝ := fun j ↦ ϱ ^ (Int.natAbs ((j.1 : ℤ) - (r.1 : ℤ))) / S
  have hrec : ∀ j : Fin M,
      (2 + μ) * ψ j - (if h₁ : 0 < j.1 then ψ ⟨j.1 - 1, by omega⟩ else 0) -
        (if h₂ : j.1 + 1 < M then ψ ⟨j.1 + 1, h₂⟩ else 0) ≥
        if j = r then 1 else 0 := fun j ↦ by
    by_cases hjr : j = r
    · subst hjr
      simp only [↓reduceIte]
      have hleft : (if h₁ : 0 < j.1 then ψ ⟨j.1 - 1, by omega⟩ else 0) ≤ ϱ / S := by
        split_ifs with h₁
        · have habs : Int.natAbs ((((j.1 - 1 : ℕ) : ℤ) - (j.1 : ℤ))) = 1 := by omega
          change ϱ ^ Int.natAbs ((((j.1 - 1 : ℕ) : ℤ) - (j.1 : ℤ))) / S ≤ ϱ / S
          rw [habs, pow_one]
        · exact div_nonneg hϱ_pos.le hSpos.le
      have hright : (if h₂ : j.1 + 1 < M then ψ ⟨j.1 + 1, h₂⟩ else 0) ≤ ϱ / S := by
        split_ifs with h₂
        · have habs : Int.natAbs ((((j.1 + 1 : ℕ) : ℤ) - (j.1 : ℤ))) = 1 := by omega
          change ϱ ^ Int.natAbs ((((j.1 + 1 : ℕ) : ℤ) - (j.1 : ℤ))) / S ≤ ϱ / S
          rw [habs, pow_one]
        · exact div_nonneg hϱ_pos.le hSpos.le
      have hself : ψ j = 1 / S := by simp [ψ]
      calc (2 + μ) * ψ j - (if h₁ : 0 < j.1 then ψ ⟨j.1 - 1, by omega⟩ else 0) -
            (if h₂ : j.1 + 1 < M then ψ ⟨j.1 + 1, h₂⟩ else 0)
          ≥ (2 + μ) * (1 / S) - ϱ / S - ϱ / S := by rw [hself]; linarith
        _ = (2 + μ - 2 * ϱ) / S := by ring
        _ = 1 := by rw [hϱ_sub, div_self hSpos.ne']
    · simp only [hjr, ↓reduceIte]
      have hne : j.1 ≠ r.1 := fun h ↦ hjr (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set d : ℕ := r.1 - j.1
        have hd : 1 ≤ d := by omega
        have hd_j : Int.natAbs ((j.1 : ℤ) - (r.1 : ℤ)) = d := by omega
        have hd_succ : Int.natAbs (((j.1 + 1 : ℕ) : ℤ) - (r.1 : ℤ)) = d - 1 := by omega
        have hj_succ : j.1 + 1 < M := by omega
        have hright_eq :
            (if h₂ : j.1 + 1 < M then ψ ⟨j.1 + 1, h₂⟩ else 0) = ϱ ^ (d - 1) / S := by
          simp only [hj_succ, ↓reduceDIte]
          change ϱ ^ Int.natAbs (((j.1 + 1 : ℕ) : ℤ) - (r.1 : ℤ)) / S = _
          rw [hd_succ]
        have hleft_le :
            (if h₁ : 0 < j.1 then ψ ⟨j.1 - 1, by omega⟩ else 0) ≤ ϱ ^ (d + 1) / S := by
          split_ifs with h₁
          · have hd_pred : Int.natAbs (((j.1 - 1 : ℕ) : ℤ) - (r.1 : ℤ)) = d + 1 := by omega
            change ϱ ^ Int.natAbs (((j.1 - 1 : ℕ) : ℤ) - (r.1 : ℤ)) / S ≤ _
            rw [hd_pred]
          · exact div_nonneg (pow_nonneg hϱ_pos.le _) hSpos.le
        have hself_eq : ψ j = ϱ ^ d / S := by dsimp [ψ]; rw [hd_j]
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have hcancel : (2 + μ) * (ϱ ^ d / S) - ϱ ^ (d + 1) / S - ϱ ^ (d - 1) / S = 0 := by
          rw [hd']
          have hsub1 : d' + 1 - 1 = d' := by omega
          have hadd2 : d' + 1 + 1 = d' + 2 := by omega
          rw [hsub1, hadd2]
          have hq' : (2 + μ) * ϱ ^ (d' + 1) - ϱ ^ (d' + 2) - ϱ ^ d' = 0 := by
            calc (2 + μ) * ϱ ^ (d' + 1) - ϱ ^ (d' + 2) - ϱ ^ d'
                = -ϱ ^ d' * (ϱ ^ 2 - (2 + μ) * ϱ + 1) := by ring
              _ = 0 := by rw [hϱ_quad, mul_zero]
          calc (2 + μ) * (ϱ ^ (d' + 1) / S) - ϱ ^ (d' + 2) / S - ϱ ^ d' / S
              = ((2 + μ) * ϱ ^ (d' + 1) - ϱ ^ (d' + 2) - ϱ ^ d') / S := by ring
            _ = 0 := by rw [hq', zero_div]
        rw [hself_eq]
        linarith
      · set d : ℕ := j.1 - r.1
        have hd : 1 ≤ d := by omega
        have hd_j : Int.natAbs ((j.1 : ℤ) - (r.1 : ℤ)) = d := by omega
        have hd_pred : Int.natAbs (((j.1 - 1 : ℕ) : ℤ) - (r.1 : ℤ)) = d - 1 := by omega
        have hj_pred : 0 < j.1 := by omega
        have hleft_eq :
            (if h₁ : 0 < j.1 then ψ ⟨j.1 - 1, by omega⟩ else 0) = ϱ ^ (d - 1) / S := by
          simp only [hj_pred, ↓reduceDIte]
          change ϱ ^ Int.natAbs (((j.1 - 1 : ℕ) : ℤ) - (r.1 : ℤ)) / S = _
          rw [hd_pred]
        have hright_le :
            (if h₂ : j.1 + 1 < M then ψ ⟨j.1 + 1, h₂⟩ else 0) ≤ ϱ ^ (d + 1) / S := by
          split_ifs with h₂
          · have hd_succ : Int.natAbs (((j.1 + 1 : ℕ) : ℤ) - (r.1 : ℤ)) = d + 1 := by omega
            change ϱ ^ Int.natAbs (((j.1 + 1 : ℕ) : ℤ) - (r.1 : ℤ)) / S ≤ _
            rw [hd_succ]
          · exact div_nonneg (pow_nonneg hϱ_pos.le _) hSpos.le
        have hself_eq : ψ j = ϱ ^ d / S := by dsimp [ψ]; rw [hd_j]
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have hcancel : (2 + μ) * (ϱ ^ d / S) - ϱ ^ (d - 1) / S - ϱ ^ (d + 1) / S = 0 := by
          rw [hd']
          have hsub1 : d' + 1 - 1 = d' := by omega
          have hadd2 : d' + 1 + 1 = d' + 2 := by omega
          rw [hsub1, hadd2]
          have hq' : (2 + μ) * ϱ ^ (d' + 1) - ϱ ^ d' - ϱ ^ (d' + 2) = 0 := by
            calc (2 + μ) * ϱ ^ (d' + 1) - ϱ ^ d' - ϱ ^ (d' + 2)
                = -ϱ ^ d' * (ϱ ^ 2 - (2 + μ) * ϱ + 1) := by ring
              _ = 0 := by rw [hϱ_quad, mul_zero]
          calc (2 + μ) * (ϱ ^ (d' + 1) / S) - ϱ ^ d' / S - ϱ ^ (d' + 2) / S
              = ((2 + μ) * ϱ ^ (d' + 1) - ϱ ^ d' - ϱ ^ (d' + 2)) / S := by ring
            _ = 0 := by rw [hq', zero_div]
        rw [hself_eq]
        linarith
  let er : Fin M → ℝ := fun j ↦ if j = r then 1 else 0
  let col : Fin M → ℝ := B⁻¹ *ᵥ er
  have hBcol : B *ᵥ col = er := by
    dsimp [col]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hBdet, Matrix.one_mulVec]
  have hdiff_nonneg : ∀ j : Fin M, 0 ≤ (B *ᵥ (ψ - col)) j := fun j ↦ by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hBcol, pathNormalizedMatrix_mulVec_apply M ψ j]
    exact sub_nonneg.mpr (hrec j)
  have hcol_le : col r ≤ ψ r := by
    have hnn := pathNormalizedMatrix_mulVec_nonneg_imp_nonneg hM hdiff_nonneg r
    simpa [Pi.sub_apply] using hnn
  have hcol_eq : col r = B⁻¹ r r := by
    simp only [col, Matrix.mulVec, dotProduct, er]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hψ_r : ψ r = 1 / S := by simp [ψ]
  have hS_lower : 2 * Real.sqrt (2 / (M : ℝ)) ≤ S := by
    dsimp [S, μ]
    have hmul : 4 * (2 / (M : ℝ)) ≤ (2 / (M : ℝ)) * (4 + 2 / (M : ℝ)) := by
      have : (0 : ℝ) ≤ (2 / (M : ℝ)) ^ 2 := sq_nonneg _
      linarith
    calc 2 * Real.sqrt (2 / (M : ℝ))
        = Real.sqrt (4 * (2 / (M : ℝ))) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]
      _ ≤ Real.sqrt ((2 / (M : ℝ)) * (4 + 2 / (M : ℝ))) := Real.sqrt_le_sqrt hmul
  have hBinv_le : B⁻¹ r r ≤ Real.sqrt (M : ℝ) / (2 * Real.sqrt 2) := by
    calc B⁻¹ r r = col r := hcol_eq.symm
      _ ≤ ψ r := hcol_le
      _ = 1 / S := hψ_r
      _ ≤ 1 / (2 * Real.sqrt (2 / (M : ℝ))) :=
          one_div_le_one_div_of_le (by positivity) hS_lower
      _ = Real.sqrt (M : ℝ) / (2 * Real.sqrt 2) := by
          rw [Real.sqrt_div zero_le_two]
          have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          have hsqrtM : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
          field_simp
  calc (4 / D ^ 2) * B⁻¹ r r
      ≤ (4 / D ^ 2) * (Real.sqrt (M : ℝ) / (2 * Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left hBinv_le (by positivity)
    _ = Real.sqrt (2 * (M : ℝ)) / D ^ 2 := by
        rw [Real.sqrt_mul zero_le_two]
        have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        field_simp
        nlinarith [hsq2]

end DualIncrementsAndInverseBound

section SpanQueryLowerBound

/-- Least-index vertex-valued exact LMO on `pathDomain M D`: given query `q`, returns the vertex
`w_j` minimizing `⟪q, w_j⟫_ℝ` with the smallest index `j : Fin (M + 1)`. -/
def leastIndexVertexLMO (M : ℕ) (D : ℝ) (q : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  let s : Finset (Fin (M + 1)) := Finset.univ
  have hs : s.Nonempty := ⟨0, Finset.mem_univ _⟩
  let m : ℝ := s.inf' hs fun j ↦ inner ℝ q (pathVertex M D j)
  let hit : Finset (Fin (M + 1)) := s.filter fun j ↦ inner ℝ q (pathVertex M D j) = m
  have hhit : hit.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hs fun j ↦ inner ℝ q (pathVertex M D j)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  pathVertex M D (hit.min' hhit)

/-- Least minimizing index selected by `leastIndexVertexLMO`. -/
def leastMinVertexIdx (M : ℕ) (D : ℝ) (q : EuclideanSpace ℝ (Fin M)) : Fin (M + 1) :=
  let s : Finset (Fin (M + 1)) := Finset.univ
  have hs : s.Nonempty := ⟨0, Finset.mem_univ _⟩
  let m : ℝ := s.inf' hs fun j ↦ inner ℝ q (pathVertex M D j)
  let hit : Finset (Fin (M + 1)) := s.filter fun j ↦ inner ℝ q (pathVertex M D j) = m
  have hhit : hit.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hs fun j ↦ inner ℝ q (pathVertex M D j)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  hit.min' hhit

/-- `leastIndexVertexLMO` evaluates to `pathVertex M D (leastMinVertexIdx M D q)`. -/
lemma leastIndexVertexLMO_eq (M : ℕ) (D : ℝ) (q : EuclideanSpace ℝ (Fin M)) :
    leastIndexVertexLMO M D q = pathVertex M D (leastMinVertexIdx M D q) := rfl

/-- `leastMinVertexIdx` attains the minimum query inner product among all vertices. -/
lemma leastMinVertexIdx_le (M : ℕ) (D : ℝ) (q : EuclideanSpace ℝ (Fin M)) (j : Fin (M + 1)) :
    inner ℝ q (pathVertex M D (leastMinVertexIdx M D q)) ≤ inner ℝ q (pathVertex M D j) := by
  dsimp [leastMinVertexIdx]
  set s : Finset (Fin (M + 1)) := Finset.univ
  have hs : s.Nonempty := ⟨0, Finset.mem_univ _⟩
  set m : ℝ := s.inf' hs fun k ↦ inner ℝ q (pathVertex M D k)
  set hit : Finset (Fin (M + 1)) := s.filter fun k ↦ inner ℝ q (pathVertex M D k) = m
  have hhit : hit.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hs fun k ↦ inner ℝ q (pathVertex M D k)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  have hmem := (Finset.mem_filter.mp (hit.min'_mem hhit)).2
  rw [hmem]
  exact Finset.inf'_le (f := fun k ↦ inner ℝ q (pathVertex M D k)) (Finset.mem_univ j)

/-- Least-index minimality: any `j` achieving value at most that of `leastMinVertexIdx` has
`leastMinVertexIdx ≤ j`. -/
lemma leastMinVertexIdx_le_of_inner_le (M : ℕ) (D : ℝ) (q : EuclideanSpace ℝ (Fin M))
    {j : Fin (M + 1)}
    (hj : inner ℝ q (pathVertex M D j) ≤ inner ℝ q (pathVertex M D (leastMinVertexIdx M D q))) :
    leastMinVertexIdx M D q ≤ j := by
  have heq : inner ℝ q (pathVertex M D j) = inner ℝ q (pathVertex M D (leastMinVertexIdx M D q)) :=
    le_antisymm hj (leastMinVertexIdx_le M D q j)
  dsimp [leastMinVertexIdx] at heq ⊢
  set s : Finset (Fin (M + 1)) := Finset.univ
  have hs : s.Nonempty := ⟨0, Finset.mem_univ _⟩
  set m : ℝ := s.inf' hs fun k ↦ inner ℝ q (pathVertex M D k)
  set hit : Finset (Fin (M + 1)) := s.filter fun k ↦ inner ℝ q (pathVertex M D k) = m
  have hhit : hit.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hs fun k ↦ inner ℝ q (pathVertex M D k)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  have hmem_min := (Finset.mem_filter.mp (hit.min'_mem hhit)).2
  have hj_mem : j ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans hmem_min⟩
  exact hit.min'_le j hj_mem

/-- If `q` gives the same inner product to all vertices `w_j` with `j ≥ K + 1`, then the
least-index oracle returns a vertex of index at most `K + 1`. -/
lemma leastMinVertexIdx_le_of_const_tail (M : ℕ) (D : ℝ) (q : EuclideanSpace ℝ (Fin M))
    (K : ℕ) (hKM : K + 1 ≤ M)
    (hconst : ∀ j : Fin (M + 1), K + 1 ≤ j.1 →
      inner ℝ q (pathVertex M D j) = inner ℝ q (pathVertex M D ⟨K + 1, by omega⟩)) :
    (leastMinVertexIdx M D q).1 ≤ K + 1 := by
  by_contra hgt
  have hj_lt : K + 1 < (leastMinVertexIdx M D q).1 := by omega
  have heq := hconst (leastMinVertexIdx M D q) hj_lt.le
  have hle := leastMinVertexIdx_le_of_inner_le M D q (j := ⟨K + 1, by omega⟩) heq.symm.le
  change (leastMinVertexIdx M D q).1 ≤ K + 1 at hle
  omega

/-- `leastIndexVertexLMO` is an exact LMO on `pathDomain M D`. -/
theorem isExactLMO_leastIndexVertexLMO (M : ℕ) (D : ℝ) :
    IsExactLMO (pathDomain M D) (leastIndexVertexLMO M D) := by
  intro q
  refine ⟨subset_convexHull ℝ _ ⟨leastMinVertexIdx M D q, rfl⟩, fun v hv ↦ ?_⟩
  rw [leastIndexVertexLMO_eq]
  let p := pathVertex M D (leastMinVertexIdx M D q)
  have hsub : Set.range (pathVertex M D) ⊆ {w | inner ℝ q p ≤ inner ℝ q w} := by
    rintro _ ⟨j, rfl⟩
    exact leastMinVertexIdx_le M D q j
  have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin M) | inner ℝ q p ≤ inner ℝ q w} := by
    intro x hx y hy a b ha hb hab
    change inner ℝ q p ≤ inner ℝ q x at hx
    change inner ℝ q p ≤ inner ℝ q y at hy
    change inner ℝ q p ≤ inner ℝ q (a • x + b • y)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : a * inner ℝ q p ≤ a * inner ℝ q x := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * inner ℝ q p ≤ b * inner ℝ q y := mul_le_mul_of_nonneg_left hy hb
    calc inner ℝ q p = (a + b) * inner ℝ q p := by rw [hab, one_mul]
      _ = a * inner ℝ q p + b * inner ℝ q p := by ring
      _ ≤ a * inner ℝ q x + b * inner ℝ q y := add_le_add h1 h2
  exact convexHull_min hsub hconv hv

/-- `pathDomain M D` is an admissible domain of diameter `D` whenever `M ≥ 1` and `D ≥ 0`. -/
theorem isAdmissibleDomain_pathDomain {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 ≤ D) :
    IsAdmissibleDomain D (pathDomain M D) := by
  refine ⟨⟨0, subset_convexHull ℝ _ ⟨0, pathVertex_zero M D⟩⟩, ?_,
    convex_convexHull ℝ _, (diam_pathDomain hM hD).le⟩
  exact (Set.finite_range _).isCompact_convexHull ℝ

/-- Loss gap `c_p = L D (2 M)^{-1/4}` (`Section \ref{sec-chain}`). -/
def pathGap (M : ℕ) (L D : ℝ) : ℝ :=
  L * D * (2 * (M : ℝ)) ^ (-(1 / 4 : ℝ))

/-- Definitional formula for `pathGap`. -/
lemma pathGap_def (M : ℕ) (L D : ℝ) :
    pathGap M L D = L * D * (2 * (M : ℝ)) ^ (-(1 / 4 : ℝ)) := rfl

/-- Hard gradient `g_t = c_p Δ_{b * t}^*` (`Section \ref{sec-chain}`, 0-indexed `t : Fin T`).
Note: in 1-indexed paper notation, `k_t = 1 + b(t-1)` and `g_t = c_p Δ_{k_t}^*`, so 0-indexed
round `t` uses 0-indexed dual increment `b * t`. -/
def pathGradient (T b : ℕ) (L D : ℝ) (t : Fin T) :
    EuclideanSpace ℝ (Fin (b * (T - 1) + 1)) :=
  pathGap (b * (T - 1) + 1) L D •
    pathDualIncrement (b * (T - 1) + 1) D ⟨b * t.1, by
      have : t.1 ≤ T - 1 := by omega
      nlinarith⟩

/-- Definitional formula for `pathGradient`. -/
lemma pathGradient_def (T b : ℕ) (L D : ℝ) (t : Fin T) :
    pathGradient T b L D t =
      pathGap (b * (T - 1) + 1) L D •
        pathDualIncrement (b * (T - 1) + 1) D ⟨b * t.1, by
          have : t.1 ≤ T - 1 := by omega
          nlinarith⟩ := rfl

/-- Admissibility of `pathGradient T b L D`: `‖g_t‖ ≤ L` for all `t : Fin T`. -/
theorem isAdmissibleGradientSeq_pathGradient (T b : ℕ) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 < D) :
    IsAdmissibleGradientSeq L (pathGradient T b L D) := by
  intro t
  set M := b * (T - 1) + 1
  have hM : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbt_lt : b * t.1 < M := by
    have : t.1 ≤ T - 1 := by omega
    dsimp [M]
    nlinarith
  rw [pathGradient_def, norm_smul, Real.norm_of_nonneg (by rw [pathGap_def]; positivity)]
  have hsq : (pathGap M L D * ‖pathDualIncrement M D ⟨b * t.1, hbt_lt⟩‖) ^ 2 ≤ L ^ 2 := by
    rw [mul_pow, pathGap_def]
    have hdual := norm_sq_pathDualIncrement_le hM hD ⟨b * t.1, hbt_lt⟩
    have hpow : ((2 * (M : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt (2 * (M : ℝ)))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    have hgap_sq : (L * D * (2 * (M : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 2 =
        L ^ 2 * D ^ 2 * (Real.sqrt (2 * (M : ℝ)))⁻¹ := by
      calc (L * D * (2 * (M : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 2
          = L ^ 2 * D ^ 2 * ((2 * (M : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
        _ = L ^ 2 * D ^ 2 * (Real.sqrt (2 * (M : ℝ)))⁻¹ := by rw [hpow]
    calc (L * D * (2 * (M : ℝ)) ^ (-(1 / 4 : ℝ))) ^ 2 *
          ‖pathDualIncrement M D ⟨b * t.1, hbt_lt⟩‖ ^ 2
        ≤ (L ^ 2 * D ^ 2 * (Real.sqrt (2 * (M : ℝ)))⁻¹) *
            (Real.sqrt (2 * (M : ℝ)) / D ^ 2) := by
            rw [hgap_sq]
            exact mul_le_mul_of_nonneg_left hdual (by positivity)
      _ = L ^ 2 := by
          have hsqrt : Real.sqrt (2 * (M : ℝ)) ≠ 0 :=
            (Real.sqrt_pos.mpr (by positivity)).ne'
          have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD.ne'
          field_simp
  exact (abs_le_of_sq_le_sq' hsq hL).2

/-- **Equation `\eqref{eq-path-scores}`**:
`⟪pathGradient T b L D t, pathVertex M D j⟫ = 0` for `j ≤ b * t` and `-c_p` for `j > b * t`. -/
theorem inner_pathGradient_pathVertex {T b : ℕ} {L D : ℝ} (hD : 0 < D)
    (t : Fin T) (j : Fin ((b * (T - 1) + 1) + 1)) :
    inner ℝ (pathGradient T b L D t) (pathVertex (b * (T - 1) + 1) D j) =
      if b * t.1 < j.1 then -pathGap (b * (T - 1) + 1) L D else 0 := by
  set M := b * (T - 1) + 1
  have hM : 1 ≤ M := by omega
  rw [pathGradient_def, real_inner_smul_left,
    inner_pathDualIncrement_pathVertex hM hD]
  split_ifs <;> ring

/-- **Proposition 2 (One instance for span queries, `prop-span`)**:
On the path instance `(pathDomain M D, leastIndexVertexLMO M D, pathGradient T b L D)`, every
learner whose queries lie in the linear span of previously observed gradients and returned points,
and whose decisions lie in the observed convex hull, incurs regret `c_p * T`. -/
theorem spanQuery_regret_eq {T b : ℕ} (hT : 1 ≤ T) (hb : 1 ≤ b) {L D : ℝ} (hL : 0 < L)
    (hD : 0 < D) (L_learn : DeterministicLearner T b (b * (T - 1) + 1))
    (hspan : ∀ (t : Fin (T - 1)) (j : Fin b) (q : EuclideanSpace ℝ (Fin (b * (T - 1) + 1))),
      L_learn.issuedQuery 0 (pathGradient T b L D) (leastIndexVertexLMO (b * (T - 1) + 1) D)
        t j = some q →
      q ∈ Submodule.span ℝ
        ((Set.range (DeterministicLearner.roundPrefixGrad (pathGradient T b L D) t) :
            Set (EuclideanSpace ℝ (Fin (b * (T - 1) + 1)))) ∪
          {v | ∃ (s : Fin (T - 1)) (k : Fin b),
            (s.1 < t.1 ∨ (s = t ∧ k.1 < j.1)) ∧
              L_learn.runReplies 0 (pathGradient T b L D)
                (leastIndexVertexLMO (b * (T - 1) + 1) D) s k = some v}))
    (hhull : ∀ t : Fin T,
      L_learn.runDecisions 0 (pathGradient T b L D) (leastIndexVertexLMO (b * (T - 1) + 1) D) t ∈
        L_learn.observedHull 0 (pathGradient T b L D)
          (leastIndexVertexLMO (b * (T - 1) + 1) D) t) :
    regret (pathGradient T b L D)
      (L_learn.runDecisions 0 (pathGradient T b L D) (leastIndexVertexLMO (b * (T - 1) + 1) D))
      (pathDomain (b * (T - 1) + 1) D) =
      pathGap (b * (T - 1) + 1) L D * (T : ℝ) := by
  let M := b * (T - 1) + 1
  let oracle : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) := leastIndexVertexLMO M D
  let g : Fin T → EuclideanSpace ℝ (Fin M) := pathGradient T b L D
  let x : Fin T → EuclideanSpace ℝ (Fin M) := L_learn.runDecisions 0 g oracle
  let C : Set (EuclideanSpace ℝ (Fin M)) := pathDomain M D
  have hM : 1 ≤ M := by dsimp [M]; omega
  have htail_const : ∀ (t : Fin (T - 1)) (j : Fin b) (K : ℕ)
      (hprev : ∀ (s : Fin (T - 1)) (k : Fin b) (v : EuclideanSpace ℝ (Fin M)),
        (s.1 < t.1 ∨ (s = t ∧ k.1 < j.1)) →
        L_learn.runReplies 0 g oracle s k = some v →
        ∃ idx : Fin (M + 1), idx.1 ≤ K ∧ v = pathVertex M D idx)
      (hKB : max K (b * t.1) + 1 ≤ M)
      (q : EuclideanSpace ℝ (Fin M)) (hq : L_learn.issuedQuery 0 g oracle t j = some q),
      ∀ r : Fin (M + 1), max K (b * t.1) + 1 ≤ r.1 →
        inner ℝ q (pathVertex M D r) =
          inner ℝ q (pathVertex M D ⟨max K (b * t.1) + 1, by omega⟩) := by
    intro t j K hprev hKB q hq r hr
    have hq_mem := hspan t j q hq
    let target : EuclideanSpace ℝ (Fin M) := pathVertex M D ⟨max K (b * t.1) + 1, by omega⟩
    let eqSub : Submodule ℝ (EuclideanSpace ℝ (Fin M)) :=
      { carrier := {w | inner ℝ w (pathVertex M D r) = inner ℝ w target}
        add_mem' {w₁ w₂} hw₁ hw₂ := by
          change inner ℝ (w₁ + w₂) (pathVertex M D r) = inner ℝ (w₁ + w₂) target
          rw [inner_add_left, inner_add_left, hw₁, hw₂]
        zero_mem' := by simp
        smul_mem' c {w} hw := by
          change inner ℝ (c • w) (pathVertex M D r) = inner ℝ (c • w) target
          rw [real_inner_smul_left, real_inner_smul_left, hw] }
    have hsub : ((Set.range (DeterministicLearner.roundPrefixGrad g t) :
          Set (EuclideanSpace ℝ (Fin M))) ∪
        {v | ∃ (s : Fin (T - 1)) (k : Fin b),
          (s.1 < t.1 ∨ (s = t ∧ k.1 < j.1)) ∧
          L_learn.runReplies 0 g oracle s k = some v}) ⊆ eqSub := by
      rintro w (⟨s, rfl⟩ | ⟨s, k, hsk, hrep⟩)
      · change inner ℝ (g ⟨s.1, by omega⟩) (pathVertex M D r) =
          inner ℝ (g ⟨s.1, by omega⟩) target
        dsimp [g, target, M]
        rw [inner_pathGradient_pathVertex hD, inner_pathGradient_pathVertex hD]
        have hsle : s.1 ≤ t.1 := by omega
        have hlt1 : b * s.1 < r.1 := by
          have : b * s.1 ≤ b * t.1 := Nat.mul_le_mul_left b hsle
          omega
        have hlt2 : b * s.1 < (⟨max K (b * t.1) + 1, by omega⟩ : Fin (M + 1)).1 := by
          have : b * s.1 ≤ b * t.1 := Nat.mul_le_mul_left b hsle
          change b * s.1 < max K (b * t.1) + 1
          omega
        simp [hlt1, hlt2]
      · obtain ⟨idx, hidx_le, rfl⟩ := hprev s k w hsk hrep
        change inner ℝ (pathVertex M D idx) (pathVertex M D r) =
          inner ℝ (pathVertex M D idx) target
        rcases eq_or_lt_of_le (Nat.zero_le idx.1) with h0 | hpos
        · have hidx0 : idx = 0 := Fin.ext h0.symm
          subst hidx0
          simp
        · have hir : idx.1 < r.1 := by omega
          have hit : idx.1 < (⟨max K (b * t.1) + 1, by omega⟩ : Fin (M + 1)).1 := by
            change idx.1 < max K (b * t.1) + 1
            omega
          rw [inner_pathVertex_of_lt D hpos hir, inner_pathVertex_of_lt D hpos hit]
    have hq_in : q ∈ eqSub := (Submodule.span_le.mpr hsub) hq_mem
    change inner ℝ q (pathVertex M D r) = inner ℝ q target at hq_in
    exact hq_in
  have hbound_inner : ∀ (t : Fin (T - 1)) (j : Fin b) (v : EuclideanSpace ℝ (Fin M)),
      L_learn.runReplies 0 g oracle t j = some v →
      ∃ idx : Fin (M + 1), idx.1 ≤ b * t.1 + (j.1 + 1) ∧ v = pathVertex M D idx := by
    have hstrong : ∀ (m : ℕ), m ≤ (T - 1) * b →
        ∀ (t : Fin (T - 1)) (j : Fin b), t.1 * b + j.1 < m →
        ∀ v : EuclideanSpace ℝ (Fin M),
        L_learn.runReplies 0 g oracle t j = some v →
        ∃ idx : Fin (M + 1), idx.1 ≤ b * t.1 + (j.1 + 1) ∧ v = pathVertex M D idx := by
      intro m
      induction m with
      | zero => intro _ t j hlt; omega
      | succ m ih =>
          intro hm t j hlt v hrep
          by_cases hlt' : t.1 * b + j.1 < m
          · exact ih (Nat.le_of_succ_le hm) t j hlt' v hrep
          · have heq : t.1 * b + j.1 = m := by omega
            have hprev : ∀ (s : Fin (T - 1)) (k : Fin b) (w : EuclideanSpace ℝ (Fin M)),
                (s.1 < t.1 ∨ (s = t ∧ k.1 < j.1)) →
                L_learn.runReplies 0 g oracle s k = some w →
                ∃ idx : Fin (M + 1), idx.1 ≤ b * t.1 + j.1 ∧ w = pathVertex M D idx := by
              intro s k w hsk hw
              have hsk_num : s.1 * b + k.1 < m := by
                rcases hsk with hst | ⟨rfl, hkj⟩
                · have hk : k.1 < b := k.2
                  calc s.1 * b + k.1 < s.1 * b + b := by omega
                    _ = (s.1 + 1) * b := by ring
                    _ ≤ t.1 * b := Nat.mul_le_mul_right b hst
                    _ ≤ t.1 * b + j.1 := by omega
                    _ = m := heq
                · omega
              obtain ⟨idx, hidx, hweq⟩ := ih (Nat.le_of_succ_le hm) s k hsk_num w hw
              refine ⟨idx, ?_, hweq⟩
              rcases hsk with hst | ⟨rfl, hkj⟩
              · calc idx.1 ≤ b * s.1 + (k.1 + 1) := hidx
                  _ ≤ b * s.1 + b := by have := k.2; omega
                  _ = b * (s.1 + 1) := by ring
                  _ ≤ b * t.1 := Nat.mul_le_mul_left b hst
                  _ ≤ b * t.1 + j.1 := by omega
              · omega
            rw [L_learn.runReplies_apply] at hrep
            cases hq : L_learn.issuedQuery 0 g oracle t j with
            | none => simp [hq] at hrep
            | some q =>
                simp only [hq, Option.map_some, Option.some.injEq] at hrep
                have hKM : max (b * t.1 + j.1) (b * t.1) + 1 ≤ M := by
                  have ht_le : t.1 + 1 ≤ T - 1 := t.2
                  have hj_le : j.1 + 1 ≤ b := j.2
                  have hbt : b * t.1 + b ≤ b * (T - 1) := by
                    have : b * (t.1 + 1) ≤ b * (T - 1) := Nat.mul_le_mul_left b ht_le
                    linarith
                  dsimp [M]; omega
                have hconst := htail_const t j (b * t.1 + j.1) hprev hKM q hq
                have hmax : max (b * t.1 + j.1) (b * t.1) = b * t.1 + j.1 :=
                  max_eq_left (by omega)
                have hidx := leastMinVertexIdx_le_of_const_tail M D q (b * t.1 + j.1) (by omega)
                  fun r hr ↦ by
                    have hr' : max (b * t.1 + j.1) (b * t.1) + 1 ≤ r.1 := by omega
                    have hc := hconst r hr'
                    have hfin : (⟨max (b * t.1 + j.1) (b * t.1) + 1, by omega⟩ : Fin (M + 1)) =
                        ⟨b * t.1 + j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rwa [hfin] at hc
                refine ⟨leastMinVertexIdx M D q, by omega, ?_⟩
                rw [← hrep]
                exact leastIndexVertexLMO_eq M D q
    intro t j v hrep
    have hlt : t.1 * b + j.1 < (T - 1) * b := by
      have ht_le : t.1 + 1 ≤ T - 1 := t.2
      have hj_lt : j.1 < b := j.2
      calc t.1 * b + j.1 < t.1 * b + b := by omega
        _ = (t.1 + 1) * b := by ring
        _ ≤ (T - 1) * b := Nat.mul_le_mul_right b ht_le
    exact hstrong ((T - 1) * b) le_rfl t j hlt v hrep
  have hx_loss : ∀ t : Fin T, inner ℝ (g t) (x t) = 0 := fun t ↦ by
    have hx_mem : x t ∈ convexHull ℝ (L_learn.observedPoints 0 g oracle t) := hhull t
    have hobs_zero : L_learn.observedPoints 0 g oracle t ⊆ {w | inner ℝ (g t) w = 0} := by
      rintro w (rfl | ⟨s, j, hst, hsj⟩)
      · simp
      · obtain ⟨idx, hidx_le, rfl⟩ := hbound_inner s j w hsj
        have hidx_le_bt : idx.1 ≤ b * t.1 := by
          have hj_le : j.1 + 1 ≤ b := j.2
          calc idx.1 ≤ b * s.1 + (j.1 + 1) := hidx_le
            _ ≤ b * s.1 + b := by omega
            _ = b * (s.1 + 1) := by ring
            _ ≤ b * t.1 := Nat.mul_le_mul_left b hst
        dsimp [g, M]
        rw [inner_pathGradient_pathVertex hD]
        simp [show ¬ b * t.1 < idx.1 by omega]
    have hker : {w : EuclideanSpace ℝ (Fin M) | inner ℝ (g t) w = 0} =
        LinearMap.ker (innerSL ℝ (g t)).toLinearMap := by
      ext w
      simp
    have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin M) | inner ℝ (g t) w = 0} := by
      rw [hker]; exact (LinearMap.ker (innerSL ℝ (g t)).toLinearMap).convex
    exact convexHull_min hobs_zero hconv hx_mem
  let wLast : EuclideanSpace ℝ (Fin M) := pathVertex M D ⟨M, Nat.lt_succ_self M⟩
  have hwLast_mem : wLast ∈ C := subset_convexHull ℝ _ ⟨⟨M, Nat.lt_succ_self M⟩, rfl⟩
  have hwLast_score : ∀ t : Fin T, inner ℝ (g t) wLast = -pathGap M L D := fun t ↦ by
    dsimp [g, wLast, M]
    rw [inner_pathGradient_pathVertex hD]
    have hlt : b * t.1 < b * (T - 1) + 1 := by
      have : t.1 ≤ T - 1 := by omega
      nlinarith
    simp [hlt]
  have hwLast_min : ∀ v ∈ C, ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) v := by
    have hsub : Set.range (pathVertex M D) ⊆
        {v : EuclideanSpace ℝ (Fin M) |
          ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) v} := by
      rintro _ ⟨j, rfl⟩
      change ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) (pathVertex M D j)
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [hwLast_score t]
      dsimp [g, M]
      rw [inner_pathGradient_pathVertex hD]
      split_ifs
      · exact le_rfl
      · have hgap : 0 ≤ pathGap (b * (T - 1) + 1) L D := by rw [pathGap_def]; positivity
        linarith
    have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin M) |
        ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) v} := by
      intro u hu v hv a b ha hb hab
      change ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) u at hu
      change ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) v at hv
      change ∑ t : Fin T, inner ℝ (g t) wLast ≤ ∑ t : Fin T, inner ℝ (g t) (a • u + b • v)
      simp_rw [inner_add_right, real_inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc ∑ t : Fin T, inner ℝ (g t) wLast
          = (a + b) * ∑ t : Fin T, inner ℝ (g t) wLast := by rw [hab, one_mul]
        _ = a * (∑ t : Fin T, inner ℝ (g t) wLast) +
              b * (∑ t : Fin T, inner ℝ (g t) wLast) := by ring
        _ ≤ a * (∑ t : Fin T, inner ℝ (g t) u) + b * (∑ t : Fin T, inner ℝ (g t) v) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    exact convexHull_min hsub hconv
  have hC_adm := isAdmissibleDomain_pathDomain hM hD.le
  change regret g x C = pathGap M L D * (T : ℝ)
  rw [regret_eq_of_isMinOn g x hC_adm.1 hC_adm.2.1 hwLast_mem hwLast_min,
    regretAgainst_eq_sum_sub]
  have hsum_x : (∑ t : Fin T, inner ℝ (g t) (x t)) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ hx_loss t
  have hsum_w : (∑ t : Fin T, inner ℝ (g t) wLast) = -(pathGap M L D * (T : ℝ)) := by
    simp_rw [hwLast_score]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_x, hsum_w, zero_sub, neg_neg]

end SpanQueryLowerBound

end Papers.arxiv_2609_38375
