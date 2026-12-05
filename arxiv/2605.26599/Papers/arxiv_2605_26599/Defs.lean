module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiyi Zhan, Dajun Huang, Lu Shi, Shaoshuai
   Zhang, "Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal Eigensolver from
   Algorithmic Perspective", arXiv:2605.26599 (v1), https://arxiv.org/abs/2605.26599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SecularPerturbation
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Boundary-Row Divide-and-Conquer Tridiagonal EVD (`arXiv:2605.26599v1`)

Canonical mathematical carriers and core definitions for Ruiyi Zhan, Dajun Huang, Lu Shi, and
Shaoshuai Zhang, *"Reducing Internal State in Eigenvalue-Only Divide-and-Conquer Tridiagonal
Eigensolvers"* (arXiv listing title: *"Revisiting Eigenvalue-Only Divide-and-Conquer Tridiagonal
Eigensolver from Algorithmic Perspective"*), `arXiv:2605.26599v1`, proved under standard Lean
axioms:

1. **Boundary-row state and selected-row extraction**: `blo`, `bhi`, `bloVec`, `bhiVec`,
   `BoundaryState`, `boundaryStateOf`, `signedPermBoundaryState`, `boundaryStateNorm`,
   `boundaryStateDist`, and `rowSelect`.
2. **Euclidean concatenation, rank-one tridiagonal split, and secular problems**: `concatLp`
   (built on Mathlib's `Fin.append`), `splitCouplingVec`, `dcSplitMatrix`, `SecularProblem`,
   `secularMatrix`, `secularEigenvalues` (via `Matrix.IsHermitian.eigenvalues₀`),
   `secularFun`, `secularEigenvector`, and `secularProblemDist`.
3. **Inductive D&C merge trees**: `MergeTree`, `MergeTree.size`, `MergeTree.toMatrix`, and
   `MergeSolver` (using upstream `Matrix.IsTridiagonal` and `Matrix.orthogonalGroup`).
4. **Compact delta representations and WPROD growth function**: `CompactDelta`,
   `CompactDeltaList`, and `gammaPM`.

## Main declarations

- `Papers.arxiv_2605_26599.blo`, `Papers.arxiv_2605_26599.bhi`,
  `Papers.arxiv_2605_26599.bloVec`, `Papers.arxiv_2605_26599.bhiVec`,
  `Papers.arxiv_2605_26599.BoundaryState`, `Papers.arxiv_2605_26599.boundaryStateOf`,
  `Papers.arxiv_2605_26599.signedPermBoundaryState`,
  `Papers.arxiv_2605_26599.boundaryStateNorm`, `Papers.arxiv_2605_26599.boundaryStateDist`,
  `Papers.arxiv_2605_26599.rowSelect`.
- `Papers.arxiv_2605_26599.concatLp`, `Papers.arxiv_2605_26599.splitCouplingVec`,
  `Papers.arxiv_2605_26599.dcSplitMatrix`, `Papers.arxiv_2605_26599.SecularProblem`,
  `Papers.arxiv_2605_26599.secularMatrix`, `Papers.arxiv_2605_26599.secularEigenvalues`,
  `Papers.arxiv_2605_26599.secularFun`, `Papers.arxiv_2605_26599.secularEigenvector`,
  `Papers.arxiv_2605_26599.secularProblemDist`.
- `Papers.arxiv_2605_26599.MergeTree`, `Papers.arxiv_2605_26599.MergeTree.size`,
  `Papers.arxiv_2605_26599.MergeTree.toMatrix`, `Papers.arxiv_2605_26599.MergeSolver`.
- `Papers.arxiv_2605_26599.CompactDelta`, `Papers.arxiv_2605_26599.CompactDeltaList`,
  `Papers.arxiv_2605_26599.gammaPM`.

## Source correspondence

- `sections/method.tex` `\eqref{eq:dc-split}` (`dcSplitMatrix`, `splitCouplingVec`),
  `\eqref{eq:merge-problem}` (`SecularProblem`, `secularMatrix`),
  `\eqref{eq:boundary-state}` (`blo`, `bhi`, `BoundaryState`, `boundaryStateOf`),
  `\label{alg:boundary-row-dc}` (`MergeTree`, `MergeSolver`, `rowSelect`).
- `sections/implementation.tex` lines 16–40 (`secularFun`, `secularEigenvector`,
  `CompactDelta`, `CompactDeltaList`).
- `sections/appendix-proof.tex` Appendix A (`secularProblemDist`), Appendix B
  (`signedPermBoundaryState`), Appendix C (`CompactDelta`, `CompactDeltaList`), and Appendix E
  (`gammaPM`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26599

/-! ### Boundary rows, boundary state, and row selection -/

section BoundaryAndSelection

/-- First row `Q_{0,:}` of a nonempty-row real matrix `Q`. -/
def blo {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) : Fin k → ℝ :=
  fun j ↦ Q ⟨0, hm⟩ j

theorem blo_def {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) :
    blo hm Q = fun j ↦ Q ⟨0, hm⟩ j := by rfl

@[simp, grind =] theorem blo_apply {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ)
    (j : Fin k) : blo hm Q j = Q ⟨0, hm⟩ j := by rfl

/-- Last row `Q_{m-1,:}` of a nonempty-row real matrix `Q`. -/
def bhi {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) : Fin k → ℝ :=
  fun j ↦ Q ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j

theorem bhi_def {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) :
    bhi hm Q = fun j ↦ Q ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j := by rfl

@[simp, grind =] theorem bhi_apply {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ)
    (j : Fin k) : bhi hm Q j = Q ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j := by rfl

/-- First row `blo hm Q` viewed in `EuclideanSpace ℝ (Fin k)`. -/
def bloVec {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (blo hm Q)

theorem bloVec_def {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) :
    bloVec hm Q = WithLp.toLp 2 (blo hm Q) := by rfl

@[simp, grind =] theorem bloVec_ofLp {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) :
    (bloVec hm Q).ofLp = blo hm Q := by rfl

/-- Last row `bhi hm Q` viewed in `EuclideanSpace ℝ (Fin k)`. -/
def bhiVec {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (bhi hm Q)

theorem bhiVec_def {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) :
    bhiVec hm Q = WithLp.toLp 2 (bhi hm Q) := by rfl

@[simp, grind =] theorem bhiVec_ofLp {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) :
    (bhiVec hm Q).ofLp = bhi hm Q := by rfl

/-- Boundary-row state `B(Q) = (blo(Q), bhi(Q))` storing the first and last rows of a local
eigenvector block of width `k`. -/
@[ext]
structure BoundaryState (k : ℕ) where
  /-- First row (`blo`) of the local eigenvector block. -/
  lo : Fin k → ℝ
  /-- Last row (`bhi`) of the local eigenvector block. -/
  hi : Fin k → ℝ

/-- Boundary-row state extracted from a nonempty-row real matrix `Q`. -/
def boundaryStateOf {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) : BoundaryState k :=
  ⟨blo hm Q, bhi hm Q⟩

theorem boundaryStateOf_def {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ) :
    boundaryStateOf hm Q = ⟨blo hm Q, bhi hm Q⟩ := by rfl

@[simp, grind =] theorem boundaryStateOf_lo {m k : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin m) (Fin k) ℝ) : (boundaryStateOf hm Q).lo = blo hm Q := by rfl

@[simp, grind =] theorem boundaryStateOf_hi {m k : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin m) (Fin k) ℝ) : (boundaryStateOf hm Q).hi = bhi hm Q := by rfl

/-- Signed and permuted boundary-row state `B(Q, π, s) = (s ⊙ Q_{1,π}, s ⊙ Q_{m,π})`
incorporating a column permutation `π` and a column-sign convention `s`. -/
def signedPermBoundaryState {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin k)) (s : Fin k → ℝ) : BoundaryState k :=
  ⟨fun j ↦ s j * blo hm Q (π j), fun j ↦ s j * bhi hm Q (π j)⟩

theorem signedPermBoundaryState_def {m k : ℕ} (hm : 0 < m) (Q : Matrix (Fin m) (Fin k) ℝ)
    (π : Equiv.Perm (Fin k)) (s : Fin k → ℝ) :
    signedPermBoundaryState hm Q π s =
      ⟨fun j ↦ s j * blo hm Q (π j), fun j ↦ s j * bhi hm Q (π j)⟩ := by rfl

@[simp, grind =] theorem signedPermBoundaryState_lo {m k : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin m) (Fin k) ℝ) (π : Equiv.Perm (Fin k)) (s : Fin k → ℝ) (j : Fin k) :
    (signedPermBoundaryState hm Q π s).lo j = s j * blo hm Q (π j) := by rfl

@[simp, grind =] theorem signedPermBoundaryState_hi {m k : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin m) (Fin k) ℝ) (π : Equiv.Perm (Fin k)) (s : Fin k → ℝ) (j : Fin k) :
    (signedPermBoundaryState hm Q π s).hi j = s j * bhi hm Q (π j) := by rfl

/-- Frobenius norm `√(‖lo‖₂² + ‖hi‖₂²)` of a boundary-row state `B`. -/
noncomputable def boundaryStateNorm {k : ℕ} (B : BoundaryState k) : ℝ :=
  Real.sqrt (∑ j : Fin k, B.lo j ^ 2 + ∑ j : Fin k, B.hi j ^ 2)

theorem boundaryStateNorm_def {k : ℕ} (B : BoundaryState k) :
    boundaryStateNorm B = Real.sqrt (∑ j : Fin k, B.lo j ^ 2 + ∑ j : Fin k, B.hi j ^ 2) := by rfl

/-- Nonnegativity of `boundaryStateNorm`. -/
theorem boundaryStateNorm_nonneg {k : ℕ} (B : BoundaryState k) : 0 ≤ boundaryStateNorm B :=
  Real.sqrt_nonneg _

/-- Frobenius distance `‖B₁ - B₂‖` between two boundary-row states `B₁` and `B₂`. -/
noncomputable def boundaryStateDist {k : ℕ} (B₁ B₂ : BoundaryState k) : ℝ :=
  boundaryStateNorm ⟨B₁.lo - B₂.lo, B₁.hi - B₂.hi⟩

theorem boundaryStateDist_def {k : ℕ} (B₁ B₂ : BoundaryState k) :
    boundaryStateDist B₁ B₂ =
      Real.sqrt (∑ j : Fin k, (B₁.lo j - B₂.lo j) ^ 2 +
        ∑ j : Fin k, (B₁.hi j - B₂.hi j) ^ 2) := by rfl

/-- Nonnegativity of `boundaryStateDist`. -/
theorem boundaryStateDist_nonneg {k : ℕ} (B₁ B₂ : BoundaryState k) :
    0 ≤ boundaryStateDist B₁ B₂ :=
  Real.sqrt_nonneg _

/-- Componentwise Euclidean norm bounds implied by `boundaryStateDist B₁ B₂ ≤ η`. -/
theorem lo_and_hi_norm_le_of_boundaryStateDist_le {k : ℕ} {B₁ B₂ : BoundaryState k} {η : ℝ}
    (h : boundaryStateDist B₁ B₂ ≤ η) :
    ‖WithLp.toLp 2 (B₁.lo - B₂.lo)‖ ≤ η ∧ ‖WithLp.toLp 2 (B₁.hi - B₂.hi)‖ ≤ η := by
  have hη : 0 ≤ η := le_trans (boundaryStateDist_nonneg B₁ B₂) h
  rw [boundaryStateDist_def] at h
  have hlo_sq : ∑ j : Fin k, (B₁.lo j - B₂.lo j) ^ 2 ≤ η ^ 2 := by
    have hsum : ∑ j : Fin k, (B₁.lo j - B₂.lo j) ^ 2 ≤
        ∑ j : Fin k, (B₁.lo j - B₂.lo j) ^ 2 + ∑ j : Fin k, (B₁.hi j - B₂.hi j) ^ 2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact le_trans hsum ((Real.sqrt_le_iff.mp h).2)
  have hhi_sq : ∑ j : Fin k, (B₁.hi j - B₂.hi j) ^ 2 ≤ η ^ 2 := by
    have hsum : ∑ j : Fin k, (B₁.hi j - B₂.hi j) ^ 2 ≤
        ∑ j : Fin k, (B₁.lo j - B₂.lo j) ^ 2 + ∑ j : Fin k, (B₁.hi j - B₂.hi j) ^ 2 :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact le_trans hsum ((Real.sqrt_le_iff.mp h).2)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  exact ⟨Real.sqrt_le_iff.mpr ⟨hη, hlo_sq⟩, Real.sqrt_le_iff.mpr ⟨hη, hhi_sq⟩⟩

/-- Row selection `Q_σ` extracting rows indexed by an arbitrary index map `σ : I → M`
(possibly unordered and with repetitions). -/
def rowSelect {I M K R : Type*} (Q : Matrix M K R) (σ : I → M) : Matrix I K R :=
  Q.submatrix σ id

theorem rowSelect_def {I M K R : Type*} (Q : Matrix M K R) (σ : I → M) :
    rowSelect Q σ = Q.submatrix σ id := by rfl

@[simp, grind =] theorem rowSelect_apply {I M K R : Type*} (Q : Matrix M K R) (σ : I → M)
    (i : I) (j : K) : rowSelect Q σ i j = Q (σ i) j := by rfl

@[simp, grind =] theorem rowSelect_id {M K R : Type*} (Q : Matrix M K R) :
    rowSelect Q id = Q := Matrix.submatrix_id_id Q

end BoundaryAndSelection

/-! ### Euclidean concatenation, rank-one tridiagonal split, and secular problems -/

section SplitAndSecular

/-- Concatenation `Fin.append x y` in `EuclideanSpace ℝ (Fin (kL + kR))`. -/
def concatLp {kL kR : ℕ} (x : EuclideanSpace ℝ (Fin kL)) (y : EuclideanSpace ℝ (Fin kR)) :
    EuclideanSpace ℝ (Fin (kL + kR)) :=
  WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)

theorem concatLp_def {kL kR : ℕ} (x : EuclideanSpace ℝ (Fin kL))
    (y : EuclideanSpace ℝ (Fin kR)) :
    concatLp x y = WithLp.toLp 2 (Fin.append x.ofLp y.ofLp) := by rfl

@[simp, grind =] theorem concatLp_ofLp {kL kR : ℕ} (x : EuclideanSpace ℝ (Fin kL))
    (y : EuclideanSpace ℝ (Fin kR)) :
    (concatLp x y).ofLp = Fin.append x.ofLp y.ofLp := by rfl

/-- Rank-one split coupling vector `u` supported only on the two split-boundary coordinates
`(nL - 1, nL)` with left weight `signL` (default `1`) and right weight `1`. -/
def splitCouplingVec {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) (signL : ℝ := 1) :
    Fin (nL + nR) → ℝ :=
  Fin.append
    (fun i : Fin nL ↦ if i = ⟨nL - 1, Nat.sub_lt hnL zero_lt_one⟩ then signL else 0)
    (fun j : Fin nR ↦ if j = ⟨0, hnR⟩ then 1 else 0)

theorem splitCouplingVec_def {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) (signL : ℝ := 1) :
    splitCouplingVec hnL hnR signL =
      Fin.append
        (fun i : Fin nL ↦ if i = ⟨nL - 1, Nat.sub_lt hnL zero_lt_one⟩ then signL else 0)
        (fun j : Fin nR ↦ if j = ⟨0, hnR⟩ then 1 else 0) := by rfl

@[simp, grind =] theorem splitCouplingVec_castAdd {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    (signL : ℝ) (i : Fin nL) :
    splitCouplingVec hnL hnR signL (Fin.castAdd nR i) =
      if i = ⟨nL - 1, Nat.sub_lt hnL zero_lt_one⟩ then signL else 0 := by
  simp [splitCouplingVec_def]

@[simp, grind =] theorem splitCouplingVec_natAdd {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR)
    (signL : ℝ) (j : Fin nR) :
    splitCouplingVec hnL hnR signL (Fin.natAdd nL j) =
      if j = ⟨0, hnR⟩ then 1 else 0 := by
  simp [splitCouplingVec_def]

/-- Divide-and-conquer rank-one tridiagonal split matrix `(T_L ⊕ T_R) + ρ u uᵀ` indexed over
`Fin (nL + nR)`. -/
def dcSplitMatrix {nL nR : ℕ} (T_L : Matrix (Fin nL) (Fin nL) ℝ)
    (T_R : Matrix (Fin nR) (Fin nR) ℝ) (hnL : 0 < nL) (hnR : 0 < nR)
    (ρ : ℝ) (signL : ℝ := 1) : Matrix (Fin (nL + nR)) (Fin (nL + nR)) ℝ :=
  (Matrix.fromBlocks T_L 0 0 T_R).reindex finSumFinEquiv finSumFinEquiv +
    ρ • Matrix.vecMulVec (splitCouplingVec hnL hnR signL) (splitCouplingVec hnL hnR signL)

theorem dcSplitMatrix_def {nL nR : ℕ} (T_L : Matrix (Fin nL) (Fin nL) ℝ)
    (T_R : Matrix (Fin nR) (Fin nR) ℝ) (hnL : 0 < nL) (hnR : 0 < nR)
    (ρ : ℝ) (signL : ℝ := 1) :
    dcSplitMatrix T_L T_R hnL hnR ρ signL =
      (Matrix.fromBlocks T_L 0 0 T_R).reindex finSumFinEquiv finSumFinEquiv +
        ρ • Matrix.vecMulVec (splitCouplingVec hnL hnR signL)
          (splitCouplingVec hnL hnR signL) := by rfl

/-- Secular problem `P = (D, z, ρ)` representing the diagonal-plus-rank-one matrix
`diag(D) + ρ z zᵀ` of dimension `K`. -/
@[ext]
structure SecularProblem (K : ℕ) where
  /-- Diagonal pole vector `D`. -/
  poles : Fin K → ℝ
  /-- Rank-one merge vector `z`. -/
  vec : Fin K → ℝ
  /-- Rank-one coupling scalar `ρ`. -/
  rho : ℝ

/-- Symmetric matrix `A(P) = diag(D) + ρ z zᵀ` associated with a secular problem `P = (D, z, ρ)`.
-/
def secularMatrix {K : ℕ} (P : SecularProblem K) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal P.poles + P.rho • Matrix.vecMulVec P.vec P.vec

theorem secularMatrix_def {K : ℕ} (P : SecularProblem K) :
    secularMatrix P = Matrix.diagonal P.poles + P.rho • Matrix.vecMulVec P.vec P.vec := by rfl

@[simp, grind =] theorem secularMatrix_apply {K : ℕ} (P : SecularProblem K) (i j : Fin K) :
    secularMatrix P i j =
      (if i = j then P.poles i else 0) + P.rho * (P.vec i * P.vec j) := by
  simp [secularMatrix_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Symmetry (`A(P)ᵀ = A(P)`) of `secularMatrix P`. -/
theorem secularMatrix_transpose {K : ℕ} (P : SecularProblem K) :
    (secularMatrix P).transpose = secularMatrix P := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, mul_comm]

/-- Every `secularMatrix P` is real symmetric (`Matrix.IsHermitian`). -/
theorem secularMatrix_isHermitian {K : ℕ} (P : SecularProblem K) :
    (secularMatrix P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact secularMatrix_transpose P

/-- Canonical nonincreasing eigenvalue vector `λ(P) ∈ EuclideanSpace ℝ (Fin K)` of the symmetric
diagonal-plus-rank-one matrix `secularMatrix P`, defined via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def secularEigenvalues {K : ℕ} (P : SecularProblem K) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 ((secularMatrix_isHermitian P).eigenvalues₀ ∘ Fin.cast (Fintype.card_fin K).symm)

theorem secularEigenvalues_def {K : ℕ} (P : SecularProblem K) :
    secularEigenvalues P =
      WithLp.toLp 2
        ((secularMatrix_isHermitian P).eigenvalues₀ ∘ Fin.cast (Fintype.card_fin K).symm) := by rfl

@[simp, grind =] theorem secularEigenvalues_ofLp {K : ℕ} (P : SecularProblem K) (i : Fin K) :
    (secularEigenvalues P).ofLp i =
      (secularMatrix_isHermitian P).eigenvalues₀ (Fin.cast (Fintype.card_fin K).symm i) := by rfl

/-- Secular rational function `1 + ρ ∑_i z_i² / (D_i - λ)` associated with `P = (D, z, ρ)` for
`lam` distinct from all poles `P.poles i`, expressed via `Matrix.rationalSecular` (division by zero
defaults to `0` at poles). -/
noncomputable def secularFun {K : ℕ} (P : SecularProblem K) (lam : ℝ) : ℝ :=
  1 + P.rho * Matrix.rationalSecular P.poles (fun i ↦ P.vec i ^ 2) lam

/-- Representation of `secularFun` in terms of `Matrix.rationalSecular`. -/
theorem secularFun_eq_rationalSecular {K : ℕ} (P : SecularProblem K) (lam : ℝ) :
    secularFun P lam = 1 + P.rho * Matrix.rationalSecular P.poles (fun i ↦ P.vec i ^ 2) lam := by
  rfl

theorem secularFun_def {K : ℕ} (P : SecularProblem K) (lam : ℝ) :
    secularFun P lam = 1 + P.rho * ∑ i : Fin K, P.vec i ^ 2 / (P.poles i - lam) := by
  rw [secularFun_eq_rationalSecular, Matrix.rationalSecular_def]

/-- Normalized secular eigenvector `y(λ)_i = (z_i / (D_i - λ)) / ‖z / (D - λ)‖₂` for an active
root `λ` distinct from all poles of `P` with `P.vec ≠ 0` (defaulting to `0` when the denominator
vanishes). -/
noncomputable def secularEigenvector {K : ℕ} (P : SecularProblem K) (lam : ℝ) : Fin K → ℝ :=
  let w : Fin K → ℝ := fun j ↦ P.vec j / (P.poles j - lam)
  fun i ↦ w i / ‖WithLp.toLp 2 w‖

theorem secularEigenvector_def {K : ℕ} (P : SecularProblem K) (lam : ℝ) :
    secularEigenvector P lam =
      fun i ↦ (P.vec i / (P.poles i - lam)) /
        ‖WithLp.toLp 2 (fun j : Fin K ↦ P.vec j / (P.poles j - lam))‖ := by rfl

@[simp, grind =] theorem secularEigenvector_apply {K : ℕ} (P : SecularProblem K) (lam : ℝ)
    (i : Fin K) :
    secularEigenvector P lam i =
      (P.vec i / (P.poles i - lam)) /
        ‖WithLp.toLp 2 (fun j : Fin K ↦ P.vec j / (P.poles j - lam))‖ := by rfl

/-- Agreement between `secularEigenvector P lam` and upstream
`Matrix.rankOneSubEigenvector P.poles P.vec lam`. -/
theorem secularEigenvector_eq_rankOneSubEigenvector {K : ℕ} (P : SecularProblem K) (lam : ℝ) :
    secularEigenvector P lam = Matrix.rankOneSubEigenvector P.poles P.vec lam := by
  ext i
  rw [secularEigenvector_apply, Matrix.rankOneSubEigenvector_def, EuclideanSpace.norm_eq]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, div_pow]

/-- Perturbation distance `‖P₁ - P₂‖_P = √(‖D₁ - D₂‖₂² + ‖z₁ - z₂‖₂² + |ρ₁ - ρ₂|²)`
between two secular problems of dimension `K`. -/
noncomputable def secularProblemDist {K : ℕ} (P₁ P₂ : SecularProblem K) : ℝ :=
  Real.sqrt (∑ i : Fin K, (P₁.poles i - P₂.poles i) ^ 2 +
    ∑ i : Fin K, (P₁.vec i - P₂.vec i) ^ 2 + (P₁.rho - P₂.rho) ^ 2)

theorem secularProblemDist_def {K : ℕ} (P₁ P₂ : SecularProblem K) :
    secularProblemDist P₁ P₂ =
      Real.sqrt (∑ i : Fin K, (P₁.poles i - P₂.poles i) ^ 2 +
        ∑ i : Fin K, (P₁.vec i - P₂.vec i) ^ 2 + (P₁.rho - P₂.rho) ^ 2) := by rfl

/-- Nonnegativity of `secularProblemDist`. -/
theorem secularProblemDist_nonneg {K : ℕ} (P₁ P₂ : SecularProblem K) :
    0 ≤ secularProblemDist P₁ P₂ :=
  Real.sqrt_nonneg _

end SplitAndSecular

/-! ### Inductive D&C merge trees and local eigensolver interface -/

section MergeTrees

/-- Binary divide-and-conquer merge tree over nonempty real tridiagonal leaf blocks and
rank-one split couplings `ρ`. -/
inductive MergeTree : Type where
  /-- Leaf subproblem of size `n > 0` with matrix `mat`. -/
  | leaf (n : ℕ) (hn : 0 < n) (mat : Matrix (Fin n) (Fin n) ℝ) : MergeTree
  /-- Internal merge node combining `left` and `right` subtrees with rank-one coupling `rho`. -/
  | node (left right : MergeTree) (rho : ℝ) : MergeTree

/-- Total matrix dimension of a `MergeTree`. -/
@[expose] def MergeTree.size : MergeTree → ℕ
  | .leaf n _ _ => n
  | .node left right _ => left.size + right.size

@[simp, grind =] theorem MergeTree.size_leaf (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) : (MergeTree.leaf n hn mat).size = n := by rfl

@[simp, grind =] theorem MergeTree.size_node (left right : MergeTree) (rho : ℝ) :
    (MergeTree.node left right rho).size = left.size + right.size := by rfl

/-- Every `MergeTree` has strictly positive dimension `0 < t.size`. -/
theorem MergeTree.pos_size : ∀ t : MergeTree, 0 < t.size
  | .leaf _ hn _ => hn
  | .node left _ _ => Nat.add_pos_left (MergeTree.pos_size left) _

/-- Global real matrix represented by a `MergeTree` under recursive rank-one splits with left
boundary sign `signL` (default `1`). -/
def MergeTree.toMatrix : (t : MergeTree) → (signL : ℝ := 1) → Matrix (Fin t.size) (Fin t.size) ℝ
  | .leaf _ _ mat, _ => mat
  | .node left right rho, signL =>
      dcSplitMatrix (left.toMatrix signL) (right.toMatrix signL)
        left.pos_size right.pos_size rho signL

@[simp, grind =] theorem MergeTree.toMatrix_leaf (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) (signL : ℝ) :
    (MergeTree.leaf n hn mat).toMatrix signL = mat := by rfl

@[simp, grind =] theorem MergeTree.toMatrix_node (left right : MergeTree) (rho signL : ℝ) :
    (MergeTree.node left right rho).toMatrix signL =
      dcSplitMatrix (left.toMatrix signL) (right.toMatrix signL)
        left.pos_size right.pos_size rho signL := by rfl

/-- Shared local eigensolver interface for leaf tridiagonal subproblems and internal
diagonal-plus-rank-one secular problems. -/
structure MergeSolver where
  /-- Leaf eigensolver returning `(eigenvalues, eigenvectorMatrix)` on a leaf of size `n > 0`. -/
  leafSolve : (n : ℕ) → 0 < n → Matrix (Fin n) (Fin n) ℝ →
    (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ
  /-- Internal secular/deflation eigensolver returning `(eigenvalues, localTransform)` on a
  secular problem `P` of dimension `K`. -/
  mergeSolve : (K : ℕ) → SecularProblem K → (Fin K → ℝ) × Matrix (Fin K) (Fin K) ℝ

/-- Reflexive-transitive subtree membership predicate `u.MemSubtree t` asserting that `u` is a
node (leaf or internal subtree) of `t : MergeTree`. -/
inductive MergeTree.MemSubtree (u : MergeTree) : MergeTree → Prop where
  /-- Every merge tree is a subtree of itself. -/
  | refl : u.MemSubtree u
  /-- Any subtree of `left` is a subtree of `MergeTree.node left right rho`. -/
  | left {left right : MergeTree} {rho : ℝ} :
      u.MemSubtree left → u.MemSubtree (.node left right rho)
  /-- Any subtree of `right` is a subtree of `MergeTree.node left right rho`. -/
  | right {left right : MergeTree} {rho : ℝ} :
      u.MemSubtree right → u.MemSubtree (.node left right rho)

@[simp, grind =] theorem MergeTree.memSubtree_leaf_iff (u : MergeTree) (n : ℕ) (hn : 0 < n)
    (mat : Matrix (Fin n) (Fin n) ℝ) :
    u.MemSubtree (.leaf n hn mat) ↔ u = .leaf n hn mat := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact .refl

@[simp, grind =] theorem MergeTree.memSubtree_node_iff (u left right : MergeTree) (rho : ℝ) :
    u.MemSubtree (.node left right rho) ↔
      u = .node left right rho ∨ u.MemSubtree left ∨ u.MemSubtree right := by
  constructor
  · rintro (_ | hL | hR)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hL)
    · exact Or.inr (Or.inr hR)
  · rintro (rfl | hL | hR)
    · exact .refl
    · exact .left hL
    · exact .right hR

/-- Transitivity of `MergeTree.MemSubtree`. -/
theorem MergeTree.MemSubtree.trans {u v : MergeTree} (huv : u.MemSubtree v) :
    ∀ {w : MergeTree}, v.MemSubtree w → u.MemSubtree w
  | _, .refl => huv
  | _, .left hvw => .left (huv.trans hvw)
  | _, .right hvw => .right (huv.trans hvw)

end MergeTrees

/-! ### Compact delta representations and WPROD product bound -/

section DeltaAndWprod

/-- Compact representation of denominator shifts `Δ_i = D_i - D_org - τ` caching exact values
on a near-pole index subset `nearSet` and reconstructing far entries from `(D, D_org, τ)`. -/
@[ext]
structure CompactDelta (n : ℕ) where
  /-- Pole vector `D`. -/
  poles : Fin n → ℝ
  /-- Origin pole `D_org`. -/
  origin : ℝ
  /-- Offset `τ` such that `λ = D_org + τ`. -/
  offset : ℝ
  /-- Cached near-pole index subset. -/
  nearSet : Finset (Fin n)
  /-- Cached denominator values at near indices. -/
  nearCache : Fin n → ℝ

/-- Index-list compact representation of denominator shifts `Δ_i = D_i - D_org - τ` storing an
explicit list of `m` near indices and their cached values. -/
@[ext]
structure CompactDeltaList (n m : ℕ) where
  /-- Pole vector `D`. -/
  poles : Fin n → ℝ
  /-- Origin pole `D_org`. -/
  origin : ℝ
  /-- Offset `τ` such that `λ = D_org + τ`. -/
  offset : ℝ
  /-- List of `m` near-pole indices. -/
  nearIndices : Fin m → Fin n
  /-- Cached denominator values for each entry of `nearIndices`. -/
  nearValues : Fin m → ℝ

/-- Two-sided relative product perturbation bound
`Γ_m^±(u) = max{(1 + u)^m - 1, 1 - (1 - u)^m}` for multiplicative factor chains. -/
def gammaPM (m : ℕ) (u : ℝ) : ℝ :=
  max ((1 + u) ^ m - 1) (1 - (1 - u) ^ m)

theorem gammaPM_def (m : ℕ) (u : ℝ) :
    gammaPM m u = max ((1 + u) ^ m - 1) (1 - (1 - u) ^ m) := by rfl

@[simp, grind =] theorem gammaPM_zero (u : ℝ) : gammaPM 0 u = 0 := by
  simp [gammaPM_def]

@[simp, grind =] theorem gammaPM_zero_right (m : ℕ) : gammaPM m 0 = 0 := by
  simp [gammaPM_def]

/-- Nonnegativity of `gammaPM m u` for `0 ≤ u`. -/
theorem gammaPM_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gammaPM m u := by
  rw [gammaPM_def]
  have h1 : 0 ≤ (1 + u) ^ m - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  exact le_trans h1 (le_max_left _ _)

end DeltaAndWprod

end Papers.arxiv_2605_26599
