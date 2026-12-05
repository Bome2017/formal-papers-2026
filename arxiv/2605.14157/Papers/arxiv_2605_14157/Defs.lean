module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2605_14157.BlockThree

/-!
# Canonical Double Saddle-Point Matrices, Schur Complements, and Spectral Parameters

Foundational carriers and algebraic API for the double saddle-point classification of
Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`), built on `Matrix.fromBlocks3` /
`Matrix.HasFullRowRank` (`PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix`) and the
$3 \times 3$ block utilities in `Papers.«arxiv-2605.14157».BlockThree`:

1. **Classical and double saddle-point forms (`classicalSaddlePointMatrix`,
   `IsClassicalSaddlePoint`, `nsArrowMatrix`, `nsTridiagMatrix`, `nsKMatrix`,
   `arrowMatrix`, `unregArrowMatrix`, `tridiagMatrix`, `kMatrix`)**: classical $2 \times 2$
   saddle-point systems (Definition 1, `\label{defn:sp}`), nonsymmetric and symmetric
   block-arrow ($\mathcal{A}$) and block-tridiagonal ($\mathcal{T}$) forms on `(n₁ ⊕ n₂) ⊕ n₃`
   together with the permuted saddle-point form $\mathcal{K}$ and the family $\mathcal{S}^3$
   (`IsS3Arrow`, `IsS3Tridiag`).
2. **Block-LDL factors, Schur complements, and preconditioners**: $S_{a,1}, S_{a,2},
   \bar{S}_{a,2}$, $\mathcal{L}_a, \mathcal{D}_a$, $S_{t,1}, S_{t,2}$, $\mathcal{L}_t,
   \mathcal{D}_t$, the block-diagonal and block-triangular preconditioners
   $\mathcal{P}_{D,1}^a$, $\mathcal{P}_{D,2}^a$, $\mathcal{P}_{D,3}^a$,
   $\tilde{\mathcal{P}}_{D,1}^a$, $\mathcal{P}_{T,1}^a$, $\mathcal{P}_{T,2}^a$, $\mathcal{P}_D^t$,
   and $\mathcal{P}_T^t$, and the spectral-equivalence assumption `SpecEquivAssump`.
3. **Spectral extremals, reduced $3 \times 3$ matrices, and characteristic cubics**: block
   extremal eigenvalues $\mu_i^{\min}, \mu_i^{\max}$ (delegating to
   `Matrix.IsHermitian.minEigenvalue` and `Matrix.IsHermitian.maxEigenvalue`) and row singular
   values $\sigma_i^{\min}, \sigma_i^{\max}$, reduced matrices $R_U, R_L, R_{\mathcal{T}}^+,
   R_{\mathcal{T}}^-$, and characteristic cubics $p, q, r, s, t$.

## Main definitions

- `Papers.«arxiv-2605.14157».classicalSaddlePointMatrix`,
  `Papers.«arxiv-2605.14157».IsClassicalSaddlePoint`,
  `Papers.«arxiv-2605.14157».nsArrowMatrix`, `Papers.«arxiv-2605.14157».nsTridiagMatrix`,
  `Papers.«arxiv-2605.14157».nsKMatrix`, `Papers.«arxiv-2605.14157».arrowMatrix`,
  `Papers.«arxiv-2605.14157».unregArrowMatrix`, `Papers.«arxiv-2605.14157».tridiagMatrix`,
  `Papers.«arxiv-2605.14157».kMatrix`.
- `Papers.«arxiv-2605.14157».hasFullRowRank_iff_transpose_mulVec_zero`,
  `Papers.«arxiv-2605.14157».rowRankDeficiency`,
  `Papers.«arxiv-2605.14157».card_le_of_hasFullRowRank`,
  `Papers.«arxiv-2605.14157».IsS3Arrow`, `Papers.«arxiv-2605.14157».IsS3Tridiag`.
- `Papers.«arxiv-2605.14157».arrowSchur₁` (`arrowSchur₁_def`),
  `Papers.«arxiv-2605.14157».arrowSchur₂` (`arrowSchur₂_def`),
  `Papers.«arxiv-2605.14157».arrowBarSchur₂` (`arrowBarSchur₂_def`),
  `Papers.«arxiv-2605.14157».arrowL`, `Papers.«arxiv-2605.14157».arrowD`,
  `Papers.«arxiv-2605.14157».tridiagSchur₁` (`tridiagSchur₁_def`),
  `Papers.«arxiv-2605.14157».tridiagSchur₂` (`tridiagSchur₂_def`),
  `Papers.«arxiv-2605.14157».tridiagL`, `Papers.«arxiv-2605.14157».tridiagD`.
- `Papers.«arxiv-2605.14157».arrowDiagPrecond₁` (`arrowDiagPrecond₁_def`),
  `Papers.«arxiv-2605.14157».arrowDiagPrecond₂` (`arrowDiagPrecond₂_def`),
  `Papers.«arxiv-2605.14157».arrowDiagPrecond₃` (`arrowDiagPrecond₃_def`),
  `Papers.«arxiv-2605.14157».approxArrowDiagPrecond₁` (`approxArrowDiagPrecond₁_def`),
  `Papers.«arxiv-2605.14157».SpecEquivAssump`,
  `Papers.«arxiv-2605.14157».arrowTriPrecond₁`,
  `Papers.«arxiv-2605.14157».arrowTriPrecond₂` (`arrowTriPrecond₂_def`),
  `Papers.«arxiv-2605.14157».tridiagDiagPrecond`, `Papers.«arxiv-2605.14157».tridiagTriPrecond`.
- `Papers.«arxiv-2605.14157».minEig`, `Papers.«arxiv-2605.14157».maxEig`,
  `Papers.«arxiv-2605.14157».minRowSingularValue`,
  `Papers.«arxiv-2605.14157».maxRowSingularValue`,
  `Papers.«arxiv-2605.14157».arrowUpperCubic`, `Papers.«arxiv-2605.14157».arrowLowerCubic`,
  `Papers.«arxiv-2605.14157».tridiagInteriorCubic`,
  `Papers.«arxiv-2605.14157».tridiagUpperCubic`,
  `Papers.«arxiv-2605.14157».tridiagPaperCubicS`,
  `Papers.«arxiv-2605.14157».tridiagLowerCubic`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`):
  - Equation `\label{eq:2sp_arrow_ns}` (lines 98–111): `nsArrowMatrix`, `nsTridiagMatrix`.
  - Definition 1 (`\label{defn:sp}`, lines 119–123): `classicalSaddlePointMatrix`,
    `IsClassicalSaddlePoint`.
  - Lines 145–151: `nsKMatrix`.
  - Definition 2 (`\label{defn:dsp}`, `\label{eq:2sp}`, `\label{[C1]}`–`\label{[C3]}`,
    lines 157–180): `arrowMatrix`, `tridiagMatrix`, `rowRankDeficiency`, `IsS3Arrow`,
    `IsS3Tridiag`.
  - Remark 1, Equation `\label{eq:K}` (lines 184–196): `kMatrix`.
  - Equations `\label{eq:arrow_ldl}`, `\label{eq:sca1}`, `\label{eq:sca2}`, `\label{eq:tri_ldl}`
    (lines 854–939): `arrowSchur₁`, `arrowSchur₂`, `arrowL`, `arrowD`, `tridiagSchur₁`,
    `tridiagSchur₂`, `tridiagL`, `tridiagD`.
  - Table `\label{tab:notation}` and Equations `\label{eq:p}`, `\label{eq:q}`, `\label{eq:U}`,
    `\label{eq:L}`, `\label{eq:r}`, `\label{eq:s}`, `\label{eq:t}` (lines 1170–1495): `minEig`,
    `maxEig`, `minRowSingularValue`, `maxRowSingularValue`, `arrowReducedUpper`,
    `arrowReducedLower`, `arrowUpperCubic`, `arrowLowerCubic`, `tridiagInteriorCubic`,
    `tridiagUpperCubic`, `tridiagPaperCubicS`, `tridiagLowerCubic`, `tridiagReducedUpper`,
    `tridiagReducedLower`.
  - Section `\label{sec:iter-prec}` (lines 1528–1961): `unregArrowMatrix`, `arrowDiagPrecond₁`,
    `arrowDiagPrecond₂`, `arrowBarSchur₂`, `arrowDiagPrecond₃` (`bg_arxiv_R.tex` lines 1632–1638,
    1655), `approxArrowDiagPrecond₁`, `SpecEquivAssump` (`\label{thm:spec_equiv_unreg}`,
    `bg_arxiv_R.tex` lines 1754–1775), `arrowTriPrecond₁`, `arrowTriPrecond₂`,
    `tridiagDiagPrecond`, `tridiagTriPrecond`.
  - See `Papers/arxiv-2605.14157/README.md` (`## Formalization Notes`) regarding the cubic
    `\label{eq:s}` (`tridiagPaperCubicS` vs `tridiagUpperCubic`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial

/-! ### Classical and Double Saddle-Point Matrices -/

section CanonicalForms

variable {R : Type*}

/-- Classical $2 \times 2$-block saddle-point matrix $\begin{bmatrix} A & B_1^T \\ B_2 & -C
\end{bmatrix}$ (Definition 1, `\label{defn:sp}`, `bg_arxiv_R.tex:119-123`). -/
def classicalSaddlePointMatrix {n m : Type*} [Neg R]
    (A : Matrix n n R) (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.fromBlocks A B₁ᵀ B₂ (-C)

theorem classicalSaddlePointMatrix_def {n m : Type*} [Neg R]
    (A : Matrix n n R) (B₁ B₂ : Matrix m n R) (C : Matrix m m R) :
    classicalSaddlePointMatrix A B₁ B₂ C = Matrix.fromBlocks A B₁ᵀ B₂ (-C) := by
  rfl

/-- Classical $2 \times 2$ saddle-point system dimension condition $n \ge m$
(Definition 1, `\label{defn:sp}`, `bg_arxiv_R.tex:119-123`). -/
structure IsClassicalSaddlePoint {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B₁ B₂ : Matrix m n ℝ) (C : Matrix m m ℝ) : Prop where
  card_le : Fintype.card m ≤ Fintype.card n

/-- Nonsymmetric block-arrow double saddle-point matrix $\mathcal{A}_{\mathrm{ns}}$
(Equation `\label{eq:2sp_arrow_ns}`). -/
def nsArrowMatrix {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R)
    (B₃ : Matrix n₂ n₁ R) (B₄ : Matrix n₃ n₁ R) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) R :=
  Matrix.fromBlocks3 A₁ B₃ᵀ B₄ᵀ B₁ (-A₂) 0 B₂ 0 (-A₃)

theorem nsArrowMatrix_def {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R)
    (B₃ : Matrix n₂ n₁ R) (B₄ : Matrix n₃ n₁ R) :
    nsArrowMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄ =
      Matrix.fromBlocks3 A₁ B₃ᵀ B₄ᵀ B₁ (-A₂) 0 B₂ 0 (-A₃) := by
  rfl

/-- Nonsymmetric block-tridiagonal double saddle-point matrix $\mathcal{T}_{\mathrm{ns}}$
(Equation `\label{eq:2sp_arrow_ns}`). -/
def nsTridiagMatrix {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₂ R)
    (B₃ : Matrix n₂ n₁ R) (B₄ : Matrix n₃ n₂ R) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) R :=
  Matrix.fromBlocks3 A₁ B₃ᵀ 0 B₁ (-A₂) B₄ᵀ 0 B₂ A₃

theorem nsTridiagMatrix_def {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₂ R)
    (B₃ : Matrix n₂ n₁ R) (B₄ : Matrix n₃ n₂ R) :
    nsTridiagMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄ =
      Matrix.fromBlocks3 A₁ B₃ᵀ 0 B₁ (-A₂) B₄ᵀ 0 B₂ A₃ := by
  rfl

/-- Symmetrically permuted nonsymmetric matrix $\mathcal{K}_{\mathrm{ns}}$ obtained by swapping
blocks 2 and 3 of $\mathcal{T}_{\mathrm{ns}}$ (lines 140–145). -/
def nsKMatrix {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₂ R)
    (B₃ : Matrix n₂ n₁ R) (B₄ : Matrix n₃ n₂ R) :
    Matrix ((n₁ ⊕ n₃) ⊕ n₂) ((n₁ ⊕ n₃) ⊕ n₂) R :=
  Matrix.fromBlocks3 A₁ 0 B₃ᵀ 0 A₃ B₂ B₁ B₄ᵀ (-A₂)

theorem nsKMatrix_def {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₂ R)
    (B₃ : Matrix n₂ n₁ R) (B₄ : Matrix n₃ n₂ R) :
    nsKMatrix A₁ A₂ A₃ B₁ B₂ B₃ B₄ =
      Matrix.fromBlocks3 A₁ 0 B₃ᵀ 0 A₃ B₂ B₁ B₄ᵀ (-A₂) := by
  rfl

/-- Symmetric block-arrow double saddle-point matrix $\mathcal{A}$
(Definition `\label{defn:dsp}`, Equation `\label{eq:2sp}`). -/
def arrowMatrix {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) R :=
  Matrix.fromBlocks3 A₁ B₁ᵀ B₂ᵀ B₁ (-A₂) 0 B₂ 0 (-A₃)

theorem arrowMatrix_def {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R) :
    arrowMatrix A₁ A₂ A₃ B₁ B₂ =
      Matrix.fromBlocks3 A₁ B₁ᵀ B₂ᵀ B₁ (-A₂) 0 B₂ 0 (-A₃) := by
  rfl

/-- Unregularized block-arrow double saddle-point matrix $\mathcal{A}_0$ (`A₂ = 0`, `A₃ = 0`,
Section 5.1.1). -/
def unregArrowMatrix {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) R :=
  arrowMatrix A₁ 0 0 B₁ B₂

theorem unregArrowMatrix_def {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R) :
    unregArrowMatrix A₁ B₁ B₂ = arrowMatrix A₁ 0 0 B₁ B₂ := by
  rfl

/-- Symmetric block-tridiagonal double saddle-point matrix $\mathcal{T}$
(Definition `\label{defn:dsp}`, Equation `\label{eq:2sp}`). -/
def tridiagMatrix {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₂ R) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) R :=
  Matrix.fromBlocks3 A₁ B₁ᵀ 0 B₁ (-A₂) B₂ᵀ 0 B₂ A₃

theorem tridiagMatrix_def {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₂ R) :
    tridiagMatrix A₁ A₂ A₃ B₁ B₂ =
      Matrix.fromBlocks3 A₁ B₁ᵀ 0 B₁ (-A₂) B₂ᵀ 0 B₂ A₃ := by
  rfl

/-- Symmetrically permuted double saddle-point matrix $\mathcal{K}$ with block-diagonal leading
part (Remark 1, Equation `\label{eq:K}`). -/
def kMatrix {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₃ n₁ R) (B₂ : Matrix n₃ n₂ R) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) R :=
  Matrix.fromBlocks3 A₁ 0 B₁ᵀ 0 A₂ B₂ᵀ B₁ B₂ (-A₃)

theorem kMatrix_def {n₁ n₂ n₃ : Type*} [Zero R] [Neg R]
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (A₃ : Matrix n₃ n₃ R)
    (B₁ : Matrix n₃ n₁ R) (B₂ : Matrix n₃ n₂ R) :
    kMatrix A₁ A₂ A₃ B₁ B₂ = Matrix.fromBlocks3 A₁ 0 B₁ᵀ 0 A₂ B₂ᵀ B₁ B₂ (-A₃) := by
  rfl

theorem isSymm_arrowMatrix {n₁ n₂ n₃ : Type*} [AddGroup R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R} {A₃ : Matrix n₃ n₃ R}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) (hA₃ : A₃.IsSymm)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₁ R) :
    (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsSymm := by
  rw [arrowMatrix_def, isSymm_fromBlocks3_iff]
  exact ⟨hA₁, hA₂.neg, hA₃.neg, rfl, rfl, transpose_zero⟩

theorem isHermitian_arrowMatrix {n₁ n₂ n₃ : Type*}
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hA₃ : A₃.IsHermitian)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    (arrowMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
  isSymm_arrowMatrix hA₁ hA₂ hA₃ B₁ B₂

theorem isSymm_tridiagMatrix {n₁ n₂ n₃ : Type*} [AddGroup R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R} {A₃ : Matrix n₃ n₃ R}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) (hA₃ : A₃.IsSymm)
    (B₁ : Matrix n₂ n₁ R) (B₂ : Matrix n₃ n₂ R) :
    (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsSymm := by
  rw [tridiagMatrix_def, isSymm_fromBlocks3_iff]
  exact ⟨hA₁, hA₂.neg, hA₃, rfl, transpose_zero, rfl⟩

theorem isHermitian_tridiagMatrix {n₁ n₂ n₃ : Type*}
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hA₃ : A₃.IsHermitian)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    (tridiagMatrix A₁ A₂ A₃ B₁ B₂).IsHermitian :=
  isSymm_tridiagMatrix hA₁ hA₂ hA₃ B₁ B₂

theorem isSymm_kMatrix {n₁ n₂ n₃ : Type*} [AddGroup R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R} {A₃ : Matrix n₃ n₃ R}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm) (hA₃ : A₃.IsSymm)
    (B₁ : Matrix n₃ n₁ R) (B₂ : Matrix n₃ n₂ R) :
    (kMatrix A₁ A₂ A₃ B₁ B₂).IsSymm := by
  rw [kMatrix_def, isSymm_fromBlocks3_iff]
  exact ⟨hA₁, hA₂, hA₃.neg, transpose_zero, rfl, rfl⟩

end CanonicalForms

/-! ### Full Row Rank Bridge, Row Rank Deficiency, and the $\mathcal{S}^3$ Family -/

/-- Over `ℝ`, canonical `Matrix.HasFullRowRank` is equivalent to `ker(Bᵀ) = {0}` via
`Bᵀ *ᵥ y = 0 → y = 0`. -/
theorem hasFullRowRank_iff_transpose_mulVec_zero {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} :
    B.HasFullRowRank ↔ ∀ y : m → ℝ, Bᵀ *ᵥ y = 0 → y = 0 := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  change Function.Injective Bᵀ.mulVecLin ↔ _
  rw [injective_iff_map_eq_zero]
  rfl

/-- Row-rank deficiency `card m - rank B` ($= \dim \ker(B^T)$) of
$B \in \mathbb{R}^{m \times n}$. -/
noncomputable def rowRankDeficiency {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) : ℕ :=
  Fintype.card m - B.rank

theorem rowRankDeficiency_def {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    rowRankDeficiency B = Fintype.card m - B.rank := by
  rfl

/-- Full row rank of $B \in \mathbb{R}^{m \times n}$ implies $\mathrm{card}(m) \le
\mathrm{card}(n)$. -/
theorem card_le_of_hasFullRowRank {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    Fintype.card m ≤ Fintype.card n := by
  have hinj : Function.Injective Bᵀ.mulVecLin := hB.transpose_mulVec_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi] using hle

/-- Membership of a symmetric block-arrow matrix $\mathcal{A}$ in the $\mathcal{S}^3$ double
saddle-point family (Definition `\label{defn:dsp}`). -/
structure IsS3Arrow {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) : Prop where
  /-- The leading block $A_1$ is nonempty (`n₁ > 0`). -/
  card_pos₁ : 0 < Fintype.card n₁
  /-- `[C1]`: $n_1 \ge n_2$. -/
  card_le₂ : Fintype.card n₂ ≤ Fintype.card n₁
  /-- `[C1]`: $n_1 \ge n_3$. -/
  card_le₃ : Fintype.card n₃ ≤ Fintype.card n₁
  /-- `[C1]`: $A_1$ is symmetric positive definite. -/
  posDef₁ : A₁.PosDef
  /-- `[C2]`: $A_2$ is symmetric positive semidefinite. -/
  posSemidef₂ : A₂.PosSemidef
  /-- `[C2]`: $A_3$ is symmetric positive semidefinite. -/
  posSemidef₃ : A₃.PosSemidef
  /-- $\mathcal{A}$ is nonsingular. -/
  isUnit_matrix : IsUnit (arrowMatrix A₁ A₂ A₃ B₁ B₂)

/-- Membership of a symmetric block-tridiagonal matrix $\mathcal{T}$ in the $\mathcal{S}^3$
double saddle-point family (Definition `\label{defn:dsp}`). -/
structure IsS3Tridiag {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) : Prop where
  /-- The leading block $A_1$ is nonempty (`n₁ > 0`). -/
  card_pos₁ : 0 < Fintype.card n₁
  /-- `[C1]`: $n_1 \ge n_2$. -/
  card_le₂ : Fintype.card n₂ ≤ Fintype.card n₁
  /-- `[C1]`: $n_1 \ge n_3$. -/
  card_le₃ : Fintype.card n₃ ≤ Fintype.card n₁
  /-- `[C1]`: $A_1$ is symmetric positive definite. -/
  posDef₁ : A₁.PosDef
  /-- `[C2]`: $A_2$ is symmetric positive semidefinite. -/
  posSemidef₂ : A₂.PosSemidef
  /-- `[C2]`: $A_3$ is symmetric positive semidefinite. -/
  posSemidef₃ : A₃.PosSemidef
  /-- $\mathcal{T}$ is nonsingular. -/
  isUnit_matrix : IsUnit (tridiagMatrix A₁ A₂ A₃ B₁ B₂)

/-! ### Schur Complements, Block-LDL Factors, and Preconditioners -/

/-- First block-arrow Schur complement $S_{a,1} = A_2 + B_1 A_1^{-1} B_1^T$
(Equation `\label{eq:sca1}`). -/
noncomputable def arrowSchur₁ {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    Matrix n₂ n₂ ℝ :=
  A₂ + B₁ * A₁⁻¹ * B₁ᵀ

theorem arrowSchur₁_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    arrowSchur₁ A₁ A₂ B₁ = A₂ + B₁ * A₁⁻¹ * B₁ᵀ := by
  rfl

/-- Second block-arrow Schur complement
$S_{a,2} = A_3 + B_2 A_1^{-1} B_2^T - B_2 A_1^{-1} B_1^T S_{a,1}^{-1} B_1 A_1^{-1} B_2^T$
(Equation `\label{eq:sca2}`). -/
noncomputable def arrowSchur₂ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix n₃ n₃ ℝ :=
  A₃ + B₂ * A₁⁻¹ * B₂ᵀ -
    (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹ * B₂ᵀ)

theorem arrowSchur₂_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowSchur₂ A₁ A₂ A₃ B₁ B₂ =
      A₃ + B₂ * A₁⁻¹ * B₂ᵀ -
        (B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹ * (B₁ * A₁⁻¹ * B₂ᵀ) := by
  rfl

/-- Unit lower-triangular block factor $\mathcal{L}_a$ of $\mathcal{A}$
(Equation `\label{eq:arrow_ldl}`). -/
noncomputable def arrowL {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  Matrix.fromBlocks3 1 0 0
    (B₁ * A₁⁻¹) 1 0
    (B₂ * A₁⁻¹) ((B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹) 1

theorem arrowL_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowL A₁ A₂ B₁ B₂ =
      Matrix.fromBlocks3 1 0 0
        (B₁ * A₁⁻¹) 1 0
        (B₂ * A₁⁻¹) ((B₂ * A₁⁻¹ * B₁ᵀ) * (arrowSchur₁ A₁ A₂ B₁)⁻¹) 1 := by
  rfl

/-- Block-diagonal factor $\mathcal{D}_a = \mathrm{diag}(A_1, -S_{a,1}, -S_{a,2})$ of $\mathcal{A}$
(Equation `\label{eq:arrow_ldl}`). -/
noncomputable def arrowD {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  blockDiag₃ A₁ (-arrowSchur₁ A₁ A₂ B₁) (-arrowSchur₂ A₁ A₂ A₃ B₁ B₂)

theorem arrowD_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowD A₁ A₂ A₃ B₁ B₂ =
      blockDiag₃ A₁ (-arrowSchur₁ A₁ A₂ B₁) (-arrowSchur₂ A₁ A₂ A₃ B₁ B₂) := by
  rfl

/-- First block-tridiagonal Schur complement $S_{t,1} = A_2 + B_1 A_1^{-1} B_1^T$
(Section `\label{sec:block-tri-ldl}`). -/
noncomputable def tridiagSchur₁ {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    Matrix n₂ n₂ ℝ :=
  A₂ + B₁ * A₁⁻¹ * B₁ᵀ

theorem tridiagSchur₁_def {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (B₁ : Matrix n₂ n₁ ℝ) :
    tridiagSchur₁ A₁ A₂ B₁ = A₂ + B₁ * A₁⁻¹ * B₁ᵀ := by
  rfl

/-- Second block-tridiagonal Schur complement $S_{t,2} = A_3 + B_2 S_{t,1}^{-1} B_2^T$
(Section `\label{sec:block-tri-ldl}`). -/
noncomputable def tridiagSchur₂ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    Matrix n₃ n₃ ℝ :=
  A₃ + B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹ * B₂ᵀ

theorem tridiagSchur₂_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    tridiagSchur₂ A₁ A₂ A₃ B₁ B₂ = A₃ + B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹ * B₂ᵀ := by
  rfl

/-- Unit lower-bidiagonal block factor $\mathcal{L}_t$ of $\mathcal{T}$
(Equation `\label{eq:tri_ldl}`). -/
noncomputable def tridiagL {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  Matrix.fromBlocks3 1 0 0
    (B₁ * A₁⁻¹) 1 0
    0 (-(B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹)) 1

theorem tridiagL_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    tridiagL A₁ A₂ B₁ B₂ =
      Matrix.fromBlocks3 1 0 0
        (B₁ * A₁⁻¹) 1 0
        0 (-(B₂ * (tridiagSchur₁ A₁ A₂ B₁)⁻¹)) 1 := by
  rfl

/-- Block-diagonal factor $\mathcal{D}_t = \mathrm{diag}(A_1, -S_{t,1}, S_{t,2})$ of $\mathcal{T}$
(Equation `\label{eq:tri_ldl}`). -/
noncomputable def tridiagD {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  blockDiag₃ A₁ (-tridiagSchur₁ A₁ A₂ B₁) (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂)

theorem tridiagD_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    tridiagD A₁ A₂ A₃ B₁ B₂ =
      blockDiag₃ A₁ (-tridiagSchur₁ A₁ A₂ B₁) (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂) := by
  rfl

/-- Beik–Benzi decoupled block-diagonal preconditioner
$\mathcal{P}_{D,1}^a = \mathrm{diag}(A_1, B_1 A_1^{-1} B_1^T, B_2 A_1^{-1} B_2^T)$ for
$\mathcal{A}_0$ (Section 5.1.1). -/
noncomputable def arrowDiagPrecond₁ {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  blockDiag₃ A₁ (B₁ * A₁⁻¹ * B₁ᵀ) (B₂ * A₁⁻¹ * B₂ᵀ)

theorem arrowDiagPrecond₁_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowDiagPrecond₁ A₁ B₁ B₂ = blockDiag₃ A₁ (B₁ * A₁⁻¹ * B₁ᵀ) (B₂ * A₁⁻¹ * B₂ᵀ) := by
  rfl

/-- Exact Schur-complement block-diagonal preconditioner
$\mathcal{P}_{D,2}^a = \mathrm{diag}(A_1, S_{a,1}, S_{a,2})$ for $\mathcal{A}_0$
(Section 5.1.1). -/
noncomputable def arrowDiagPrecond₂ {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  blockDiag₃ A₁ (arrowSchur₁ A₁ 0 B₁) (arrowSchur₂ A₁ 0 0 B₁ B₂)

theorem arrowDiagPrecond₂_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowDiagPrecond₂ A₁ B₁ B₂ =
      blockDiag₃ A₁ (arrowSchur₁ A₁ 0 B₁) (arrowSchur₂ A₁ 0 0 B₁ B₂) := by
  rfl

/-- Approximate Schur-complement block $\bar{S}_{a,2} = A_3 + B_2 A_1^{-1} B_2^T$ used in
$\mathcal{P}_{D,3}^a$ (Section 5.1.1, `bg_arxiv_R.tex:1655`). -/
noncomputable def arrowBarSchur₂ {n₁ n₃ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₃ : Matrix n₃ n₃ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix n₃ n₃ ℝ :=
  A₃ + B₂ * A₁⁻¹ * B₂ᵀ

theorem arrowBarSchur₂_def {n₁ n₃ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₃ : Matrix n₃ n₃ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowBarSchur₂ A₁ A₃ B₂ = A₃ + B₂ * A₁⁻¹ * B₂ᵀ := by
  rfl

/-- Regularized block-diagonal preconditioner
$\mathcal{P}_{D,3}^a = \mathrm{diag}(A_1, S_{a,1}, \bar{S}_{a,2})$ for $\mathcal{A}$
(Section 5.1.1, `bg_arxiv_R.tex:1632-1638`). -/
noncomputable def arrowDiagPrecond₃ {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  blockDiag₃ A₁ (arrowSchur₁ A₁ A₂ B₁) (arrowBarSchur₂ A₁ A₃ B₂)

theorem arrowDiagPrecond₃_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowDiagPrecond₃ A₁ A₂ A₃ B₁ B₂ =
      blockDiag₃ A₁ (arrowSchur₁ A₁ A₂ B₁) (arrowBarSchur₂ A₁ A₃ B₂) := by
  rfl

/-- Approximate block-diagonal preconditioner
$\tilde{\mathcal{P}}_{D,1}^a = \mathrm{diag}(\tilde{A}_1, \tilde{S}_1, \tilde{S}_2)$ for
$\mathcal{A}_0$ (Section 5.1.2, `bg_arxiv_R.tex:1756-1760`). -/
def approxArrowDiagPrecond₁ {n₁ n₂ n₃ : Type*}
    (tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₁ : Matrix n₂ n₂ ℝ) (tildeS₂ : Matrix n₃ n₃ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  blockDiag₃ tildeA₁ tildeS₁ tildeS₂

theorem approxArrowDiagPrecond₁_def {n₁ n₂ n₃ : Type*}
    (tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₁ : Matrix n₂ n₂ ℝ) (tildeS₂ : Matrix n₃ n₃ ℝ) :
    approxArrowDiagPrecond₁ tildeA₁ tildeS₁ tildeS₂ = blockDiag₃ tildeA₁ tildeS₁ tildeS₂ := by
  rfl

/-- Spectral-equivalence assumption for the approximate preconditioner
$\tilde{\mathcal{P}}_{D,1}^a = \mathrm{diag}(\tilde{A}_1, \tilde{S}_1, \tilde{S}_2)$
(Assumption 1, `\label{thm:spec_equiv_unreg}`, `bg_arxiv_R.tex:1766-1775`):
$\tilde{A}_1, \tilde{S}_1, \tilde{S}_2 \succ 0$ and the real eigenvalues of $\tilde{A}_1^{-1} A_1$,
$\tilde{S}_1^{-1} S_1$, and $\tilde{S}_2^{-1} S_2$ lie in $[\alpha_i, \beta_i]$ with
$0 < \alpha_i \le 1 \le \beta_i$. -/
structure SpecEquivAssump {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ tildeA₁ : Matrix n₁ n₁ ℝ) (tildeS₁ : Matrix n₂ n₂ ℝ) (tildeS₂ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ)
    (α₀ β₀ α₁ β₁ α₂ β₂ : ℝ) : Prop where
  /-- $\tilde{A}_1 \succ 0$. -/
  posDef_tildeA₁ : tildeA₁.PosDef
  /-- $\tilde{S}_1 \succ 0$. -/
  posDef_tildeS₁ : tildeS₁.PosDef
  /-- $\tilde{S}_2 \succ 0$. -/
  posDef_tildeS₂ : tildeS₂.PosDef
  α₀_pos : 0 < α₀
  α₀_le_one : α₀ ≤ 1
  one_le_β₀ : 1 ≤ β₀
  α₁_pos : 0 < α₁
  α₁_le_one : α₁ ≤ 1
  one_le_β₁ : 1 ≤ β₁
  α₂_pos : 0 < α₂
  α₂_le_one : α₂ ≤ 1
  one_le_β₂ : 1 ≤ β₂
  /-- $\Lambda(\tilde{A}_1^{-1} A_1) \subseteq [\alpha_0, \beta_0]$. -/
  spec_Q₀ : ∀ μ ∈ spectrum ℝ (tildeA₁⁻¹ * A₁), μ ∈ Set.Icc α₀ β₀
  /-- $\Lambda(\tilde{S}_1^{-1} (B_1 A_1^{-1} B_1^T)) \subseteq [\alpha_1, \beta_1]$. -/
  spec_Q₁ : ∀ μ ∈ spectrum ℝ (tildeS₁⁻¹ * (B₁ * A₁⁻¹ * B₁ᵀ)), μ ∈ Set.Icc α₁ β₁
  /-- $\Lambda(\tilde{S}_2^{-1} (B_2 A_1^{-1} B_2^T)) \subseteq [\alpha_2, \beta_2]$. -/
  spec_Q₂ : ∀ μ ∈ spectrum ℝ (tildeS₂⁻¹ * (B₂ * A₁⁻¹ * B₂ᵀ)), μ ∈ Set.Icc α₂ β₂

/-- Exact upper block-triangular preconditioner $\mathcal{P}_{T,1}^a := \mathcal{D}_a
\mathcal{L}_a^T$ for $\mathcal{A}$ (Section 5.1.3). -/
noncomputable def arrowTriPrecond₁ {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  arrowD A₁ A₂ A₃ B₁ B₂ * (arrowL A₁ A₂ B₁ B₂)ᵀ

theorem arrowTriPrecond₁_def {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowTriPrecond₁ A₁ A₂ A₃ B₁ B₂ = arrowD A₁ A₂ A₃ B₁ B₂ * (arrowL A₁ A₂ B₁ B₂)ᵀ := by
  rfl

/-- Beik–Benzi upper block-triangular preconditioner $\mathcal{P}_{T,2}^a$ when $A_2 = 0$ and
$A_3 \succeq 0$ (Section 5.1.3, lines 1872–1888). -/
noncomputable def arrowTriPrecond₂ {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  Matrix.fromBlocks3 A₁ B₁ᵀ B₂ᵀ 0 (-(B₁ * A₁⁻¹ * B₁ᵀ)) (-(B₁ * A₁⁻¹ * B₂ᵀ))
    0 0 (-(A₃ + B₂ * A₁⁻¹ * B₂ᵀ))

theorem arrowTriPrecond₂_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [DecidableEq n₁]
    (A₁ : Matrix n₁ n₁ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₁ ℝ) :
    arrowTriPrecond₂ A₁ A₃ B₁ B₂ =
      Matrix.fromBlocks3 A₁ B₁ᵀ B₂ᵀ 0 (-(B₁ * A₁⁻¹ * B₁ᵀ)) (-(B₁ * A₁⁻¹ * B₂ᵀ))
        0 0 (-(A₃ + B₂ * A₁⁻¹ * B₂ᵀ)) := by
  rfl

/-- Exact Schur-complement block-diagonal preconditioner
$\mathcal{P}_D^t = \mathrm{diag}(A_1, S_{t,1}, S_{t,2})$ for $\mathcal{T}$
(Equation `\label{eq:pre_blockdi_kt}`). -/
noncomputable def tridiagDiagPrecond {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  blockDiag₃ A₁ (tridiagSchur₁ A₁ A₂ B₁) (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂)

theorem tridiagDiagPrecond_def {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    tridiagDiagPrecond A₁ A₂ A₃ B₁ B₂ =
      blockDiag₃ A₁ (tridiagSchur₁ A₁ A₂ B₁) (tridiagSchur₂ A₁ A₂ A₃ B₁ B₂) := by
  rfl

/-- Exact upper block-triangular preconditioner $\mathcal{P}_T^t := \mathcal{D}_t
\mathcal{L}_t^T$ for $\mathcal{T}$ (Section 5.2.2). -/
noncomputable def tridiagTriPrecond {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    Matrix ((n₁ ⊕ n₂) ⊕ n₃) ((n₁ ⊕ n₂) ⊕ n₃) ℝ :=
  tridiagD A₁ A₂ A₃ B₁ B₂ * (tridiagL A₁ A₂ B₁ B₂)ᵀ

theorem tridiagTriPrecond_def {n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (A₃ : Matrix n₃ n₃ ℝ)
    (B₁ : Matrix n₂ n₁ ℝ) (B₂ : Matrix n₃ n₂ ℝ) :
    tridiagTriPrecond A₁ A₂ A₃ B₁ B₂ = tridiagD A₁ A₂ A₃ B₁ B₂ * (tridiagL A₁ A₂ B₁ B₂)ᵀ := by
  rfl

/-! ### Extremal Eigenvalues/Singular Values, Reduced Matrices, and Characteristic Cubics -/

/-- Smallest eigenvalue $\mu^{\min}$ of a Hermitian matrix $M$ on a nonempty finite index type. -/
noncomputable def minEig {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) : ℝ :=
  hM.minEigenvalue

theorem minEig_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    minEig hM = hM.eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
  hM.minEigenvalue_def

/-- Largest eigenvalue $\mu^{\max}$ of a Hermitian matrix $M$ on a nonempty finite index type. -/
noncomputable def maxEig {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) : ℝ :=
  hM.maxEigenvalue

theorem maxEig_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    maxEig hM = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  hM.maxEigenvalue_def

/-- Smallest row singular value $\sigma^{\min}(B) = \sqrt{\lambda_{\min}(B B^T)}$ of
$B \in \mathbb{R}^{m \times n}$ (`m` nonempty; Table `\label{tab:notation}`). -/
noncomputable def minRowSingularValue {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [Nonempty m] (B : Matrix m n ℝ) : ℝ :=
  Real.sqrt (minEig (Matrix.posSemidef_transpose_mul_self Bᵀ).isHermitian)

theorem minRowSingularValue_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [Nonempty m] (B : Matrix m n ℝ) :
    minRowSingularValue B =
      Real.sqrt (minEig (Matrix.posSemidef_transpose_mul_self Bᵀ).isHermitian) := by
  rfl

/-- Largest row singular value $\sigma^{\max}(B) = \sqrt{\lambda_{\max}(B B^T)}$ of
$B \in \mathbb{R}^{m \times n}$ (`m` nonempty; Table `\label{tab:notation}`). -/
noncomputable def maxRowSingularValue {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [Nonempty m] (B : Matrix m n ℝ) : ℝ :=
  Real.sqrt (maxEig (Matrix.posSemidef_transpose_mul_self Bᵀ).isHermitian)

theorem maxRowSingularValue_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [Nonempty m] (B : Matrix m n ℝ) :
    maxRowSingularValue B =
      Real.sqrt (maxEig (Matrix.posSemidef_transpose_mul_self Bᵀ).isHermitian) := by
  rfl

/-- Upper $3 \times 3$ reduced matrix $R_U$ for $\mathcal{A}$ (Equation `\label{eq:U}`). -/
def arrowReducedUpper (μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![μ₁max, σ₁max, σ₂max], ![σ₁max, -μ₂min, 0], ![σ₂max, 0, -μ₃min]]

theorem arrowReducedUpper_def (μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ) :
    arrowReducedUpper μ₁max μ₂min μ₃min σ₁max σ₂max =
      Matrix.of ![![μ₁max, σ₁max, σ₂max], ![σ₁max, -μ₂min, 0], ![σ₂max, 0, -μ₃min]] := by
  rfl

/-- Lower $3 \times 3$ reduced matrix $R_L$ for $\mathcal{A}$ (Equation `\label{eq:L}`). -/
def arrowReducedLower (μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![μ₁min, -σ₁max, -σ₂max], ![-σ₁max, -μ₂max, 0], ![-σ₂max, 0, -μ₃max]]

theorem arrowReducedLower_def (μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ) :
    arrowReducedLower μ₁min μ₂max μ₃max σ₁max σ₂max =
      Matrix.of ![![μ₁min, -σ₁max, -σ₂max], ![-σ₁max, -μ₂max, 0], ![-σ₂max, 0, -μ₃max]] := by
  rfl

/-- Cubic polynomial $p(\lambda) = \det(\lambda I - R_U)$ for $\mathcal{A}$
(Equation `\label{eq:p}`). -/
noncomputable def arrowUpperCubic (μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ) : ℝ[X] :=
  X ^ 3 - C (μ₁max - μ₂min - μ₃min) * X ^ 2 -
    C (μ₁max * (μ₂min + μ₃min) - μ₂min * μ₃min + σ₁max ^ 2 + σ₂max ^ 2) * X -
    C (μ₁max * μ₂min * μ₃min + σ₁max ^ 2 * μ₃min + σ₂max ^ 2 * μ₂min)

theorem arrowUpperCubic_def (μ₁max μ₂min μ₃min σ₁max σ₂max : ℝ) :
    arrowUpperCubic μ₁max μ₂min μ₃min σ₁max σ₂max =
      X ^ 3 - C (μ₁max - μ₂min - μ₃min) * X ^ 2 -
        C (μ₁max * (μ₂min + μ₃min) - μ₂min * μ₃min + σ₁max ^ 2 + σ₂max ^ 2) * X -
        C (μ₁max * μ₂min * μ₃min + σ₁max ^ 2 * μ₃min + σ₂max ^ 2 * μ₂min) := by
  rfl

/-- Cubic polynomial $q(\lambda) = \det(\lambda I - R_L)$ for $\mathcal{A}$
(Equation `\label{eq:q}`). -/
noncomputable def arrowLowerCubic (μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ) : ℝ[X] :=
  X ^ 3 - C (μ₁min - μ₂max - μ₃max) * X ^ 2 -
    C (μ₁min * (μ₂max + μ₃max) - μ₂max * μ₃max + σ₁max ^ 2 + σ₂max ^ 2) * X -
    C (μ₁min * μ₂max * μ₃max + σ₁max ^ 2 * μ₃max + σ₂max ^ 2 * μ₂max)

theorem arrowLowerCubic_def (μ₁min μ₂max μ₃max σ₁max σ₂max : ℝ) :
    arrowLowerCubic μ₁min μ₂max μ₃max σ₁max σ₂max =
      X ^ 3 - C (μ₁min - μ₂max - μ₃max) * X ^ 2 -
        C (μ₁min * (μ₂max + μ₃max) - μ₂max * μ₃max + σ₁max ^ 2 + σ₂max ^ 2) * X -
        C (μ₁min * μ₂max * μ₃max + σ₁max ^ 2 * μ₃max + σ₂max ^ 2 * μ₂max) := by
  rfl

/-- Upper $3 \times 3$ reduced matrix $R_{\mathcal{T}}^+$ for $\mathcal{T}$
(Section 4.3.1 & 4.3.3). -/
def tridiagReducedUpper (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![μ₁max, σ₁max, 0], ![σ₁max, -μ₂min, σ₂max], ![0, σ₂max, μ₃max]]

theorem tridiagReducedUpper_def (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) :
    tridiagReducedUpper μ₁max μ₂min μ₃max σ₁max σ₂max =
      Matrix.of ![![μ₁max, σ₁max, 0], ![σ₁max, -μ₂min, σ₂max], ![0, σ₂max, μ₃max]] := by
  rfl

/-- Lower $3 \times 3$ reduced matrix $R_{\mathcal{T}}^-$ for $\mathcal{T}$
(Section 4.3.1 & 4.3.3). -/
def tridiagReducedLower (μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![μ₁min, -σ₁max, 0], ![-σ₁max, -μ₂max, -σ₂max], ![0, -σ₂max, μ₃min]]

theorem tridiagReducedLower_def (μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ) :
    tridiagReducedLower μ₁min μ₂max μ₃min σ₁max σ₂max =
      Matrix.of ![![μ₁min, -σ₁max, 0], ![-σ₁max, -μ₂max, -σ₂max], ![0, -σ₂max, μ₃min]] := by
  rfl

/-- Interior positive-bound cubic $r(\lambda)$ for $\mathcal{T}$ (Equation `\label{eq:r}`). -/
noncomputable def tridiagInteriorCubic (μ₁min μ₂max σ₁max σ₂min : ℝ) : ℝ[X] :=
  X ^ 3 + C (μ₂max - μ₁min) * X ^ 2 -
    C (μ₁min * μ₂max + σ₁max ^ 2 + σ₂min ^ 2) * X + C (μ₁min * σ₂min ^ 2)

theorem tridiagInteriorCubic_def (μ₁min μ₂max σ₁max σ₂min : ℝ) :
    tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min =
      X ^ 3 + C (μ₂max - μ₁min) * X ^ 2 -
        C (μ₁min * μ₂max + σ₁max ^ 2 + σ₂min ^ 2) * X + C (μ₁min * σ₂min ^ 2) := by
  rfl

/-- Repaired upper-bound cubic $s(\lambda) = \det(\lambda I - R_{\mathcal{T}}^+)$ for
$\mathcal{T}$ (repaired Equation `\label{eq:s}`, matching Bradley & Greif 2022, Theorem 2.2). -/
noncomputable def tridiagUpperCubic (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) : ℝ[X] :=
  X ^ 3 + C (μ₂min - μ₁max - μ₃max) * X ^ 2 +
    C (μ₁max * μ₃max - μ₁max * μ₂min - μ₂min * μ₃max - σ₁max ^ 2 - σ₂max ^ 2) * X +
    C (μ₁max * μ₂min * μ₃max + μ₁max * σ₂max ^ 2 + σ₁max ^ 2 * μ₃max)

theorem tridiagUpperCubic_def (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) :
    tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max =
      X ^ 3 + C (μ₂min - μ₁max - μ₃max) * X ^ 2 +
        C (μ₁max * μ₃max - μ₁max * μ₂min - μ₂min * μ₃max - σ₁max ^ 2 - σ₂max ^ 2) * X +
        C (μ₁max * μ₂min * μ₃max + μ₁max * σ₂max ^ 2 + σ₁max ^ 2 * μ₃max) := by
  rfl

/-- Literal cubic $s_{\mathrm{paper}}(\lambda)$ printed in Equation `\label{eq:s}` (with
$\mu_2^{\max}\mu_2^{\min}$ and $\mu_1^{\max}\mu_2^{\min}\mu_2^{\max}$), recorded for the
discrepancy analysis in `ErrataSpectral.lean`. -/
noncomputable def tridiagPaperCubicS (μ₁max μ₂min μ₂max μ₃max σ₁max σ₂max : ℝ) : ℝ[X] :=
  X ^ 3 + C (μ₂min - μ₁max - μ₃max) * X ^ 2 +
    C (μ₁max * μ₃max - μ₂max * μ₂min - μ₂min * μ₃max - σ₁max ^ 2 - σ₂max ^ 2) * X +
    C (μ₁max * μ₂min * μ₂max + μ₁max * σ₂max ^ 2 + σ₁max ^ 2 * μ₃max)

theorem tridiagPaperCubicS_def (μ₁max μ₂min μ₂max μ₃max σ₁max σ₂max : ℝ) :
    tridiagPaperCubicS μ₁max μ₂min μ₂max μ₃max σ₁max σ₂max =
      X ^ 3 + C (μ₂min - μ₁max - μ₃max) * X ^ 2 +
        C (μ₁max * μ₃max - μ₂max * μ₂min - μ₂min * μ₃max - σ₁max ^ 2 - σ₂max ^ 2) * X +
        C (μ₁max * μ₂min * μ₂max + μ₁max * σ₂max ^ 2 + σ₁max ^ 2 * μ₃max) := by
  rfl

/-- Lower-bound cubic $t(\lambda) = \det(\lambda I - R_{\mathcal{T}}^-)$ for $\mathcal{T}$
(Equation `\label{eq:t}`). -/
noncomputable def tridiagLowerCubic (μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ) : ℝ[X] :=
  X ^ 3 + C (μ₂max - μ₁min - μ₃min) * X ^ 2 +
    C (μ₁min * μ₃min - μ₁min * μ₂max - μ₂max * μ₃min - σ₁max ^ 2 - σ₂max ^ 2) * X +
    C (μ₁min * μ₂max * μ₃min + μ₁min * σ₂max ^ 2 + σ₁max ^ 2 * μ₃min)

theorem tridiagLowerCubic_def (μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ) :
    tridiagLowerCubic μ₁min μ₂max μ₃min σ₁max σ₂max =
      X ^ 3 + C (μ₂max - μ₁min - μ₃min) * X ^ 2 +
        C (μ₁min * μ₃min - μ₁min * μ₂max - μ₂max * μ₃min - σ₁max ^ 2 - σ₂max ^ 2) * X +
        C (μ₁min * μ₂max * μ₃min + μ₁min * σ₂max ^ 2 + σ₁max ^ 2 * μ₃min) := by
  rfl

end Papers.arxiv_2605_14157
