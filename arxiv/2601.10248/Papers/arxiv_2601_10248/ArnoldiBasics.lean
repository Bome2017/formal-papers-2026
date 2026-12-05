module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grigori, Daniel Kressner, Nian Shao,
   Igor Simunec, "Restoring Similarity in Randomized Krylov Methods with Applications to
   Eigenvalue Problems and Matrix Functions", arXiv:2601.10248,
   https://arxiv.org/abs/2601.10248, DOI: https://doi.org/10.1137/26m1841641. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.IncompleteOrthogonalization
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Mathlib.Data.Nat.Dist

/-!
# Arnoldi, Lanczos, Subspace Embeddings, and Randomized Arnoldi (`arXiv:2601.10248`)

This module formalizes Subsection 2.1 (`\label{subsec:arnoldi-process}`, `algorithm.tex`,
lines 1–63) together with the exact-arithmetic equivalence of `RGS` and `RCGS2`
(`numexp.tex`, lines 8–15) and the non-real Ritz-value pathology noted in `intro.tex` (lines 20–21)
and `eigenvalue.tex` (line 47) of *Restoring Similarity in Randomized Krylov Methods with
Applications to Eigenvalue Problems and Matrix Functions* (`arXiv:2601.10248`):

1. **Lanczos Hermitian tridiagonal reduction (`\eqref{eq:AD}`)**: if `A` is Hermitian in an
   `m`-step Arnoldi decomposition `A.IsArnoldiDecomp Q G g_next q_next`, then `G` is Hermitian and
   tridiagonal (`G.IsTridiagonal` and `∀ i j : Fin m, 1 < Nat.dist i.val j.val → G i j = 0`).
2. **$\varepsilon$-subspace embeddings, $\Omega$-orthogonality, and randomized Gram–Schmidt
   (`\label{defn:epsilon-subspace-embedding}`, `\eqref{eq:randgs}`)**: `IsEpsSubspaceEmbedding`,
   `AreSketchedOrthogonal`, `IsSketchedOrthonormal`, `randGramSchmidtStep`, unconditional
   $\Omega$-orthogonality, idempotence, and exact-arithmetic agreement with `RCGS2`.
3. **Randomized Arnoldi decomposition (`\eqref{eq:rAD}`)**: `IsRandArnoldiDecomp`, sketched
   Galerkin projection `(Ω * U)ᴴ * Ω * A * U = H`, a `Fin 4` Hermitian witness where `H` is
   neither Hermitian nor tridiagonal, and a `Fin 3` Hermitian witness over `ℂ` where `H` has a
   non-real eigenvalue `Complex.I` (not a Ritz value of `A`).

## Main declarations

- `Papers.arxiv_2601_10248.isHermitian_of_isArnoldiDecomp`,
  `Papers.arxiv_2601_10248.isTridiagonal_of_isHermitian_of_isArnoldiDecomp`,
  `Papers.arxiv_2601_10248.tridiagonal_of_isHermitian_of_isArnoldiDecomp`,
  `Papers.arxiv_2601_10248.lanczos_tridiagonal_of_isArnoldiDecomp`.
- `Papers.arxiv_2601_10248.IsEpsSubspaceEmbedding`,
  `Papers.arxiv_2601_10248.AreSketchedOrthogonal`,
  `Papers.arxiv_2601_10248.IsSketchedOrthonormal`,
  `Papers.arxiv_2601_10248.randGramSchmidtStep`,
  `Papers.arxiv_2601_10248.areSketchedOrthogonal_randGramSchmidtStep`,
  `Papers.arxiv_2601_10248.randGramSchmidtStep_eq_of_isSketchedOrthonormal`,
  `Papers.arxiv_2601_10248.randGramSchmidtStep_idempotent`.
- `Papers.arxiv_2601_10248.IsRandArnoldiDecomp`,
  `Papers.arxiv_2601_10248.IsRandArnoldiDecomp.sketched_galerkin`,
  `Papers.arxiv_2601_10248.exists_isRandArnoldiDecomp_not_hermitian_tridiagonal`,
  `Papers.arxiv_2601_10248.exists_isRandArnoldiDecomp_nonreal_eigenvalue`.

## Source correspondence

- `algorithm.tex`, Subsection `\label{subsec:arnoldi-process}`:
  - `\eqref{eq:AD}` (lines 13–18): `isHermitian_of_isArnoldiDecomp`,
    `isTridiagonal_of_isHermitian_of_isArnoldiDecomp`, `lanczos_tridiagonal_of_isArnoldiDecomp`.
  - `\label{defn:epsilon-subspace-embedding}` (lines 25–31): `IsEpsSubspaceEmbedding`.
  - `\eqref{eq:randgs}` (lines 41–46): `AreSketchedOrthogonal`, `IsSketchedOrthonormal`,
    `randGramSchmidtStep`, `areSketchedOrthogonal_randGramSchmidtStep`.
  - `\eqref{eq:rAD}` (lines 48–63): `IsRandArnoldiDecomp`, `IsRandArnoldiDecomp.sketched_galerkin`,
    `exists_isRandArnoldiDecomp_not_hermitian_tridiagonal`.
- `intro.tex` (lines 20–21) and `eigenvalue.tex` (line 47):
  `exists_isRandArnoldiDecomp_nonreal_eigenvalue`.
- `numexp.tex` (lines 8–15, `RGS`/`RCGS2`):
  `randGramSchmidtStep_eq_of_isSketchedOrthonormal`, `randGramSchmidtStep_idempotent`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2601_10248

/-! ### 1. Standard Arnoldi & Lanczos Hermitian Tridiagonal Reduction -/

section Lanczos

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- If `A` is Hermitian in an `m`-step Arnoldi decomposition `A.IsArnoldiDecomp Q G g_next q_next`,
then the projected upper-Hessenberg matrix `G` is Hermitian. -/
theorem isHermitian_of_isArnoldiDecomp {m : ℕ} {A : Matrix n n 𝕜}
    {Q : Matrix n (Fin m) 𝕜} {G : Matrix (Fin m) (Fin m) 𝕜} {g_next : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (h : A.IsArnoldiDecomp Q G g_next q_next)
    (hA : A.IsHermitian) : G.IsHermitian := by
  rw [← h.conjTranspose_mul_mul, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- If `A` is Hermitian in an `m`-step Arnoldi decomposition `A.IsArnoldiDecomp Q G g_next q_next`,
then `G` is tridiagonal in the canonical sense `G.IsTridiagonal`. -/
theorem isTridiagonal_of_isHermitian_of_isArnoldiDecomp {m : ℕ} {A : Matrix n n 𝕜}
    {Q : Matrix n (Fin m) 𝕜} {G : Matrix (Fin m) (Fin m) 𝕜} {g_next : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (h : A.IsArnoldiDecomp Q G g_next q_next)
    (hA : A.IsHermitian) : G.IsTridiagonal := by
  have hG : G.IsHermitian := isHermitian_of_isArnoldiDecomp h hA
  have hhess : G.IsUpperHessenberg := (Matrix.isArnoldiDecomp_iff.mp h).2.2.2.1
  rw [Matrix.isUpperHessenberg_fin_iff] at hhess
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  rcases hij with hlt | hlt
  · have hji : G j i = 0 := hhess j i hlt
    rw [← hG.eq, Matrix.conjTranspose_apply, hji, star_zero]
  · exact hhess i j hlt

/-- If `A` is Hermitian in an `m`-step Arnoldi decomposition `A.IsArnoldiDecomp Q G g_next q_next`,
then `G` is tridiagonal in index-distance form: `G i j = 0` whenever `1 < Nat.dist i.val j.val`. -/
theorem tridiagonal_of_isHermitian_of_isArnoldiDecomp {m : ℕ} {A : Matrix n n 𝕜}
    {Q : Matrix n (Fin m) 𝕜} {G : Matrix (Fin m) (Fin m) 𝕜} {g_next : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (h : A.IsArnoldiDecomp Q G g_next q_next)
    (hA : A.IsHermitian) :
    ∀ i j : Fin m, 1 < Nat.dist i.val j.val → G i j = 0 := by
  have htri := Matrix.isTridiagonal_iff.mp (isTridiagonal_of_isHermitian_of_isArnoldiDecomp h hA)
  intro i j hij
  rw [Nat.dist_eq_max_sub_min] at hij
  rcases le_total i.val j.val with hle | hle
  · exact htri i j (Or.inl (by rw [max_eq_right hle, min_eq_left hle] at hij; omega))
  · exact htri i j (Or.inr (by rw [max_eq_left hle, min_eq_right hle] at hij; omega))

/-- **Lanczos reduction**: when `A` is Hermitian in `A.IsArnoldiDecomp Q G g_next q_next`, the
projected matrix `G` is both Hermitian and tridiagonal. -/
theorem lanczos_tridiagonal_of_isArnoldiDecomp {m : ℕ} {A : Matrix n n 𝕜}
    {Q : Matrix n (Fin m) 𝕜} {G : Matrix (Fin m) (Fin m) 𝕜} {g_next : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (h : A.IsArnoldiDecomp Q G g_next q_next)
    (hA : A.IsHermitian) :
    G.IsHermitian ∧ G.IsTridiagonal ∧ ∀ i j : Fin m, 1 < Nat.dist i.val j.val → G i j = 0 :=
  ⟨isHermitian_of_isArnoldiDecomp h hA,
    isTridiagonal_of_isHermitian_of_isArnoldiDecomp h hA,
    tridiagonal_of_isHermitian_of_isArnoldiDecomp h hA⟩

end Lanczos

/-! ### 2. $\varepsilon$-Subspace Embeddings, $\Omega$-Orthogonality, Randomized Gram–Schmidt &
Randomized Arnoldi -/

section SubspaceEmbeddingAndRandGS

variable {𝕜 d n k : Type*} [RCLike 𝕜] [Fintype d] [Fintype n]

/-- A matrix `Ω : Matrix d n 𝕜` is an *`ε`-subspace embedding* for a subspace
`W : Submodule 𝕜 (EuclideanSpace 𝕜 n)` when `0 < ε < 1` and
`(1 - ε) * ‖w‖ ^ 2 ≤ ‖Ω w‖ ^ 2 ≤ (1 + ε) * ‖w‖ ^ 2` for all `w ∈ W`. -/
def IsEpsSubspaceEmbedding [DecidableEq n] (Ω : Matrix d n 𝕜)
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 n)) (ε : ℝ) : Prop :=
  0 < ε ∧ Ω.IsSubspaceEmbedding W ε

/-- Definitional expansion of `IsEpsSubspaceEmbedding`. -/
theorem isEpsSubspaceEmbedding_def [DecidableEq n] (Ω : Matrix d n 𝕜)
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 n)) (ε : ℝ) :
    IsEpsSubspaceEmbedding Ω W ε ↔ 0 < ε ∧ Ω.IsSubspaceEmbedding W ε := Iff.rfl

/-- Simplification characterization of `IsEpsSubspaceEmbedding`. -/
@[simp, grind =]
theorem isEpsSubspaceEmbedding_iff [DecidableEq n] {Ω : Matrix d n 𝕜}
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ} :
    IsEpsSubspaceEmbedding Ω W ε ↔ 0 < ε ∧ Ω.IsSubspaceEmbedding W ε := Iff.rfl

/-- Extracts the underlying `Matrix.IsSubspaceEmbedding` from `IsEpsSubspaceEmbedding`. -/
theorem IsEpsSubspaceEmbedding.isSubspaceEmbedding [DecidableEq n] {Ω : Matrix d n 𝕜}
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ} (hΩ : IsEpsSubspaceEmbedding Ω W ε) :
    Ω.IsSubspaceEmbedding W ε := hΩ.2

/-- The distortion parameter `ε` of an `IsEpsSubspaceEmbedding` is strictly positive. -/
theorem IsEpsSubspaceEmbedding.pos [DecidableEq n] {Ω : Matrix d n 𝕜}
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ} (hΩ : IsEpsSubspaceEmbedding Ω W ε) :
    0 < ε := hΩ.1

/-- The distortion parameter `ε` of an `IsEpsSubspaceEmbedding` is strictly less than `1`. -/
theorem IsEpsSubspaceEmbedding.lt_one [DecidableEq n] {Ω : Matrix d n 𝕜}
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ} (hΩ : IsEpsSubspaceEmbedding Ω W ε) :
    ε < 1 := hΩ.2.lt_one

/-- Two vectors `w₁, w₂ : EuclideanSpace 𝕜 n` are `Ω`-orthogonal when their sketches `Ω w₁` and
`Ω w₂` are orthogonal in `EuclideanSpace 𝕜 d`: `⟪Ω w₁, Ω w₂⟫_𝕜 = 0`. -/
def AreSketchedOrthogonal [DecidableEq n] (Ω : Matrix d n 𝕜) (w₁ w₂ : EuclideanSpace 𝕜 n) :
    Prop :=
  ⟪Ω.toEuclideanLin w₁, Ω.toEuclideanLin w₂⟫_𝕜 = 0

/-- Definitional expansion of `AreSketchedOrthogonal`. -/
theorem areSketchedOrthogonal_def [DecidableEq n] (Ω : Matrix d n 𝕜)
    (w₁ w₂ : EuclideanSpace 𝕜 n) :
    AreSketchedOrthogonal Ω w₁ w₂ ↔ ⟪Ω.toEuclideanLin w₁, Ω.toEuclideanLin w₂⟫_𝕜 = 0 := Iff.rfl

/-- Simplification characterization of `AreSketchedOrthogonal`. -/
@[simp, grind =]
theorem areSketchedOrthogonal_iff [DecidableEq n] {Ω : Matrix d n 𝕜}
    {w₁ w₂ : EuclideanSpace 𝕜 n} :
    AreSketchedOrthogonal Ω w₁ w₂ ↔ ⟪Ω.toEuclideanLin w₁, Ω.toEuclideanLin w₂⟫_𝕜 = 0 := Iff.rfl

/-- `Ω`-orthogonality is symmetric. -/
theorem AreSketchedOrthogonal.symm [DecidableEq n] {Ω : Matrix d n 𝕜}
    {w₁ w₂ : EuclideanSpace 𝕜 n} (h : AreSketchedOrthogonal Ω w₁ w₂) :
    AreSketchedOrthogonal Ω w₂ w₁ := by
  rw [areSketchedOrthogonal_iff, ← inner_conj_symm, areSketchedOrthogonal_iff.mp h, map_zero]

/-- A matrix `U : Matrix n k 𝕜` is `Ω`-orthonormal (`IsSketchedOrthonormal Ω U`) when its sketched
columns are orthonormal: `(Ω * U)ᴴ * (Ω * U) = 1`. -/
def IsSketchedOrthonormal [DecidableEq k]
    (Ω : Matrix d n 𝕜) (U : Matrix n k 𝕜) : Prop :=
  (Ω * U)ᴴ * (Ω * U) = 1

/-- Definitional expansion of `IsSketchedOrthonormal`. -/
theorem isSketchedOrthonormal_def [DecidableEq k]
    (Ω : Matrix d n 𝕜) (U : Matrix n k 𝕜) :
    IsSketchedOrthonormal Ω U ↔ (Ω * U)ᴴ * (Ω * U) = 1 := Iff.rfl

/-- Simplification characterization of `IsSketchedOrthonormal`. -/
@[simp, grind =]
theorem isSketchedOrthonormal_iff [DecidableEq k]
    {Ω : Matrix d n 𝕜} {U : Matrix n k 𝕜} :
    IsSketchedOrthonormal Ω U ↔ (Ω * U)ᴴ * (Ω * U) = 1 := Iff.rfl

/-- If `U` is `Ω`-orthonormal, then `(Ω * U).mulVec` is injective. -/
theorem IsSketchedOrthonormal.mulVec_injective_sketched [Fintype k] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {U : Matrix n k 𝕜} (hU : IsSketchedOrthonormal Ω U) :
    Function.Injective (Ω * U).mulVec := fun x y hxy ↦ by
  have hmul : ((Ω * U)ᴴ * (Ω * U)) *ᵥ x = ((Ω * U)ᴴ * (Ω * U)) *ᵥ y := by
    conv_lhs => rw [← Matrix.mulVec_mulVec]
    conv_rhs => rw [← Matrix.mulVec_mulVec]
    rw [hxy]
  simpa only [isSketchedOrthonormal_iff.mp hU, Matrix.one_mulVec] using hmul

/-- If `U` is `Ω`-orthonormal, then `U.mulVec` is injective (full column rank). -/
theorem IsSketchedOrthonormal.mulVec_injective [Fintype k] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {U : Matrix n k 𝕜} (hU : IsSketchedOrthonormal Ω U) :
    Function.Injective U.mulVec := fun x y hxy ↦
  hU.mulVec_injective_sketched (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy])

/-- If `U` is `Ω`-orthonormal, the Moore–Penrose pseudoinverse of `Ω * U` equals `(Ω * U)ᴴ`. -/
theorem IsSketchedOrthonormal.pinv_sketched [Fintype k] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {U : Matrix n k 𝕜} (hU : IsSketchedOrthonormal Ω U) :
    (Ω * U).pinv = (Ω * U)ᴴ := by
  rw [Matrix.pinv_eq_of_mulVec_injective hU.mulVec_injective_sketched,
    isSketchedOrthonormal_iff.mp hU, inv_one, Matrix.one_mul]

/-- One step of the randomized Gram–Schmidt process:
`randGramSchmidtStep Ω W w = w - W * (Ω * W)† * Ω * w`. -/
noncomputable def randGramSchmidtStep [DecidableEq n] [Fintype k]
    (Ω : Matrix d n 𝕜) (W : Matrix n k 𝕜) (w : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  w - (W * (Ω * W).pinv * Ω).toEuclideanLin w

/-- Definitional expansion of `randGramSchmidtStep`. -/
theorem randGramSchmidtStep_def [DecidableEq n] [Fintype k]
    (Ω : Matrix d n 𝕜) (W : Matrix n k 𝕜) (w : EuclideanSpace 𝕜 n) :
    randGramSchmidtStep Ω W w = w - (W * (Ω * W).pinv * Ω).toEuclideanLin w := rfl

/-- **Unconditional `Ω`-orthogonality of randomized Gram–Schmidt** (coordinate form): for any
basis matrix `W` (not necessarily `Ω`-orthonormal) and any vector `w`,
`(Ω * W)ᴴ *ᵥ (Ω *ᵥ (randGramSchmidtStep Ω W w).ofLp) = 0`. -/
theorem conjTranspose_mul_mulVec_randGramSchmidtStep [DecidableEq n] [Fintype k]
    (Ω : Matrix d n 𝕜) (W : Matrix n k 𝕜) (w : EuclideanSpace 𝕜 n) :
    (Ω * W)ᴴ *ᵥ (Ω *ᵥ (randGramSchmidtStep Ω W w).ofLp) = 0 := by
  have hmul : (Ω * W)ᴴ * (Ω * (W * (Ω * W).pinv * Ω)) = (Ω * W)ᴴ * Ω := by
    calc (Ω * W)ᴴ * (Ω * (W * (Ω * W).pinv * Ω))
        = ((Ω * W)ᴴ * (Ω * W) * (Ω * W).pinv) * Ω := by simp only [Matrix.mul_assoc]
      _ = (Ω * W)ᴴ * Ω := by rw [Matrix.conjTranspose_mul_self_mul_pinv]
  calc (Ω * W)ᴴ *ᵥ (Ω *ᵥ (randGramSchmidtStep Ω W w).ofLp)
      = ((Ω * W)ᴴ * Ω) *ᵥ w.ofLp -
          ((Ω * W)ᴴ * (Ω * (W * (Ω * W).pinv * Ω))) *ᵥ w.ofLp := by
            rw [randGramSchmidtStep_def, WithLp.ofLp_sub, Matrix.mulVec_sub, Matrix.mulVec_sub,
              Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            simp only [Matrix.mul_assoc]
    _ = ((Ω * W)ᴴ * Ω) *ᵥ w.ofLp - ((Ω * W)ᴴ * Ω) *ᵥ w.ofLp := by rw [hmul]
    _ = 0 := sub_self _

/-- **Unconditional `Ω`-orthogonality of randomized Gram–Schmidt**: for any matrix `W` (not
necessarily `Ω`-orthonormal), `randGramSchmidtStep Ω W w` is `Ω`-orthogonal to every vector
`W y` in the column space of `W`. -/
theorem areSketchedOrthogonal_randGramSchmidtStep [DecidableEq n] [Fintype k]
    [DecidableEq k] (Ω : Matrix d n 𝕜) (W : Matrix n k 𝕜) (w : EuclideanSpace 𝕜 n)
    (y : EuclideanSpace 𝕜 k) :
    AreSketchedOrthogonal Ω (W.toEuclideanLin y) (randGramSchmidtStep Ω W w) := by
  classical
  rw [areSketchedOrthogonal_iff]
  have hcomp : Ω.toEuclideanLin (W.toEuclideanLin y) = (Ω * W).toEuclideanLin y := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hzero : (Ω * W)ᴴ.toEuclideanLin (Ω.toEuclideanLin (randGramSchmidtStep Ω W w)) = 0 := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero]
    exact conjTranspose_mul_mulVec_randGramSchmidtStep Ω W w
  rw [hcomp, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hzero, inner_zero_right]

/-- When `U` is `Ω`-orthonormal, randomized Gram–Schmidt simplifies to the classical sketched
projection `w - U * (Ω * U)ᴴ * Ω * w`. -/
theorem randGramSchmidtStep_eq_of_isSketchedOrthonormal [DecidableEq n] [Fintype k] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {U : Matrix n k 𝕜} (hU : IsSketchedOrthonormal Ω U)
    (w : EuclideanSpace 𝕜 n) :
    randGramSchmidtStep Ω U w = w - (U * (Ω * U)ᴴ * Ω).toEuclideanLin w := by
  rw [randGramSchmidtStep_def, hU.pinv_sketched]

/-- Idempotence of randomized Gram–Schmidt: applying a second randomized Gram–Schmidt pass
leaves `randGramSchmidtStep Ω W w` unchanged. -/
theorem randGramSchmidtStep_idempotent [DecidableEq n] [Fintype k]
    (Ω : Matrix d n 𝕜) (W : Matrix n k 𝕜) (w : EuclideanSpace 𝕜 n) :
    randGramSchmidtStep Ω W (randGramSchmidtStep Ω W w) = randGramSchmidtStep Ω W w := by
  have hmp := Matrix.isMoorePenroseInverse_pinv (Ω * W)
  have hproj_zero : (W * (Ω * W).pinv * Ω).toEuclideanLin (randGramSchmidtStep Ω W w) = 0 := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.toLpLin_apply, WithLp.ofLp_zero]
    have hpinv : (Ω * W).pinv = ((Ω * W).pinv * (Ω * W).pinvᴴ) * (Ω * W)ᴴ := by
      calc (Ω * W).pinv = (Ω * W).pinv * ((Ω * W) * (Ω * W).pinv) := by
            rw [← Matrix.mul_assoc, hmp.2.1]
        _ = (Ω * W).pinv * ((Ω * W) * (Ω * W).pinv)ᴴ := by rw [hmp.2.2.1.eq]
        _ = ((Ω * W).pinv * (Ω * W).pinvᴴ) * (Ω * W)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    calc (W * (Ω * W).pinv * Ω) *ᵥ (randGramSchmidtStep Ω W w).ofLp
        = (W * ((Ω * W).pinv * (Ω * W).pinvᴴ)) *ᵥ
            ((Ω * W)ᴴ *ᵥ (Ω *ᵥ (randGramSchmidtStep Ω W w).ofLp)) := by
              conv_lhs => rw [hpinv]
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = 0 := by rw [conjTranspose_mul_mulVec_randGramSchmidtStep, Matrix.mulVec_zero]
  rw [randGramSchmidtStep_def, hproj_zero, sub_zero]

/-- An `m`-step **randomized Arnoldi decomposition** with sketching matrix `Ω`:
`U` is `Ω`-orthonormal, `u_next` is `Ω`-orthogonal to `U` with `‖Ω u_next‖ ∈ {0, 1}`, `H` is
upper Hessenberg, and `A * U = U * H + h_next * u_next * e_{m-1}ᴴ`. -/
def IsRandArnoldiDecomp [DecidableEq d] [DecidableEq n] (Ω : Matrix d n 𝕜) (A : Matrix n n 𝕜)
    {m : ℕ} (U : Matrix n (Fin m) 𝕜) (H : Matrix (Fin m) (Fin m) 𝕜) (h_next : 𝕜)
    (u_next : EuclideanSpace 𝕜 n) : Prop :=
  IsSketchedOrthonormal Ω U ∧
    (Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_next) = 0 ∧
    (‖Ω.toEuclideanLin u_next‖ = 0 ∨ ‖Ω.toEuclideanLin u_next‖ = 1) ∧
    H.IsUpperHessenberg ∧
    A * U = U * H + Matrix.of fun i (j : Fin m) ↦
      if (j : ℕ) + 1 = m then h_next * u_next.ofLp i else 0

/-- Definitional expansion of `IsRandArnoldiDecomp`. -/
theorem isRandArnoldiDecomp_def [DecidableEq d] [DecidableEq n] (Ω : Matrix d n 𝕜)
    (A : Matrix n n 𝕜) {m : ℕ} (U : Matrix n (Fin m) 𝕜) (H : Matrix (Fin m) (Fin m) 𝕜)
    (h_next : 𝕜) (u_next : EuclideanSpace 𝕜 n) :
    IsRandArnoldiDecomp Ω A U H h_next u_next ↔
      IsSketchedOrthonormal Ω U ∧
        (Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_next) = 0 ∧
        (‖Ω.toEuclideanLin u_next‖ = 0 ∨ ‖Ω.toEuclideanLin u_next‖ = 1) ∧
        H.IsUpperHessenberg ∧
        A * U = U * H + Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then h_next * u_next.ofLp i else 0 := Iff.rfl

/-- Simplification characterization of `IsRandArnoldiDecomp`. -/
@[simp, grind =]
theorem isRandArnoldiDecomp_iff [DecidableEq d] [DecidableEq n] {Ω : Matrix d n 𝕜}
    {A : Matrix n n 𝕜} {m : ℕ} {U : Matrix n (Fin m) 𝕜} {H : Matrix (Fin m) (Fin m) 𝕜}
    {h_next : 𝕜} {u_next : EuclideanSpace 𝕜 n} :
    IsRandArnoldiDecomp Ω A U H h_next u_next ↔
      IsSketchedOrthonormal Ω U ∧
        (Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_next) = 0 ∧
        (‖Ω.toEuclideanLin u_next‖ = 0 ∨ ‖Ω.toEuclideanLin u_next‖ = 1) ∧
        H.IsUpperHessenberg ∧
        A * U = U * H + Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then h_next * u_next.ofLp i else 0 := Iff.rfl

/-- Extracts `IsSketchedOrthonormal` from `IsRandArnoldiDecomp`. -/
theorem IsRandArnoldiDecomp.isSketchedOrthonormal [DecidableEq d] [DecidableEq n]
    {Ω : Matrix d n 𝕜} {A : Matrix n n 𝕜} {m : ℕ} {U : Matrix n (Fin m) 𝕜}
    {H : Matrix (Fin m) (Fin m) 𝕜} {h_next : 𝕜} {u_next : EuclideanSpace 𝕜 n}
    (h : IsRandArnoldiDecomp Ω A U H h_next u_next) :
    IsSketchedOrthonormal Ω U := (isRandArnoldiDecomp_iff.mp h).1

/-- In any randomized Arnoldi decomposition, `U.mulVec` is injective. -/
theorem IsRandArnoldiDecomp.mulVec_injective [DecidableEq d] [DecidableEq n]
    {Ω : Matrix d n 𝕜} {A : Matrix n n 𝕜} {m : ℕ} {U : Matrix n (Fin m) 𝕜}
    {H : Matrix (Fin m) (Fin m) 𝕜} {h_next : 𝕜} {u_next : EuclideanSpace 𝕜 n}
    (h : IsRandArnoldiDecomp Ω A U H h_next u_next) :
    Function.Injective U.mulVec := h.isSketchedOrthonormal.mulVec_injective

/-- Every randomized Arnoldi decomposition satisfies `Matrix.IsArnoldiRelation`. -/
theorem IsRandArnoldiDecomp.isArnoldiRelation [DecidableEq d] [DecidableEq n]
    {Ω : Matrix d n 𝕜} {A : Matrix n n 𝕜} {m : ℕ} {U : Matrix n (Fin m) 𝕜}
    {H : Matrix (Fin m) (Fin m) 𝕜} {h_next : 𝕜} {u_next : EuclideanSpace 𝕜 n}
    (h : IsRandArnoldiDecomp Ω A U H h_next u_next) :
    A.IsArnoldiRelation U H h_next u_next.ofLp := by
  rcases isRandArnoldiDecomp_iff.mp h with ⟨-, -, -, hH, hAU⟩
  exact (Matrix.isArnoldiRelation_iff).mpr ⟨hH, hAU⟩

/-- Sketched Galerkin projection identity for randomized Arnoldi:
`(Ω * U)ᴴ * Ω * A * U = H`. -/
theorem IsRandArnoldiDecomp.sketched_galerkin [DecidableEq d] [DecidableEq n]
    {Ω : Matrix d n 𝕜} {A : Matrix n n 𝕜} {m : ℕ} {U : Matrix n (Fin m) 𝕜}
    {H : Matrix (Fin m) (Fin m) 𝕜} {h_next : 𝕜} {u_next : EuclideanSpace 𝕜 n}
    (h : IsRandArnoldiDecomp Ω A U H h_next u_next) :
    (Ω * U)ᴴ * Ω * A * U = H := by
  rcases isRandArnoldiDecomp_iff.mp h with ⟨hU, hu_orth, -, -, hAU⟩
  have hu_mul : (Ω * U)ᴴ *ᵥ (Ω *ᵥ u_next.ofLp) = 0 := by
    have h_of := congr_arg (WithLp.ofLp (p := 2)) hu_orth
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero] at h_of
    exact h_of
  have hzero : (Ω * U)ᴴ * Ω * (Matrix.of fun i (j : Fin m) ↦
      if (j : ℕ) + 1 = m then h_next * u_next.ofLp i else 0) = 0 := by
    ext r j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with hj
    · have hr := congr_fun hu_mul r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
      calc ∑ x : n, (∑ y : d, (Ω * U)ᴴ r y * Ω y x) * (h_next * u_next.ofLp x)
          = h_next * ∑ y : d, (Ω * U)ᴴ r y * ∑ x : n, Ω y x * u_next.ofLp x := by
              rw [Finset.mul_sum]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
              ring
        _ = h_next * 0 := by rw [hr]
        _ = 0 := mul_zero _
    · simp
  calc (Ω * U)ᴴ * Ω * A * U
      = (Ω * U)ᴴ * Ω * (A * U) := by simp only [Matrix.mul_assoc]
    _ = (Ω * U)ᴴ * Ω * (U * H + Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then h_next * u_next.ofLp i else 0) := by rw [hAU]
    _ = ((Ω * U)ᴴ * (Ω * U)) * H + (Ω * U)ᴴ * Ω * (Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then h_next * u_next.ofLp i else 0) := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
    _ = 1 * H + 0 := by rw [isSketchedOrthonormal_iff.mp hU, hzero]
    _ = H := by rw [Matrix.one_mul, add_zero]

/-- **Counterexample to Hermitian tridiagonality for randomized Arnoldi**: over any `[RCLike 𝕜]`,
there exist a Hermitian matrix `A : Matrix (Fin 4) (Fin 4) 𝕜`, an invertible sketching matrix `Ω`,
and a non-breakdown `3`-step randomized Arnoldi decomposition
`IsRandArnoldiDecomp Ω A U H h_next u_next` (`h_next ≠ 0`, `‖Ω u_next‖ = 1`) such that `H` is
neither Hermitian nor tridiagonal (`¬ H.IsHermitian`, `¬ H.IsTridiagonal`, and
`∃ i j, 1 < Nat.dist i.val j.val ∧ H i j ≠ 0`). -/
theorem exists_isRandArnoldiDecomp_not_hermitian_tridiagonal :
    ∃ (Ω A : Matrix (Fin 4) (Fin 4) 𝕜) (U : Matrix (Fin 4) (Fin 3) 𝕜)
      (H : Matrix (Fin 3) (Fin 3) 𝕜) (h_next : 𝕜) (u_next : EuclideanSpace 𝕜 (Fin 4)),
      IsUnit Ω ∧ A.IsHermitian ∧ h_next ≠ 0 ∧ ‖Ω.toEuclideanLin u_next‖ = 1 ∧
        IsRandArnoldiDecomp Ω A U H h_next u_next ∧
        ¬ H.IsHermitian ∧ ¬ H.IsTridiagonal ∧
        ∃ i j : Fin 3, 1 < Nat.dist i.val j.val ∧ H i j ≠ 0 := by
  let Ω : Matrix (Fin 4) (Fin 4) 𝕜 :=
    Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let Ω_inv : Matrix (Fin 4) (Fin 4) 𝕜 :=
    Matrix.of ![![1, 0, -1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let A : Matrix (Fin 4) (Fin 4) 𝕜 :=
    Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 0]]
  let U : Matrix (Fin 4) (Fin 3) 𝕜 :=
    Matrix.of ![![1, 0, -1], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  let H : Matrix (Fin 3) (Fin 3) 𝕜 :=
    Matrix.of ![![1, 1, -1], ![0, 0, 1], ![0, 1, 0]]
  let u_next : EuclideanSpace 𝕜 (Fin 4) := EuclideanSpace.single 3 1
  have hΩ_unit : IsUnit Ω := IsUnit.of_mul_eq_one Ω_inv <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, Ω_inv, Matrix.mul_apply, Fin.sum_univ_four]
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A]
  have hOU : Ω * U = Matrix.of fun (i : Fin 4) (j : Fin 3) ↦ if i.1 = j.1 then 1 else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, U, Matrix.mul_apply, Fin.sum_univ_four]
  have hU_orth : IsSketchedOrthonormal Ω U := by
    rw [isSketchedOrthonormal_iff, hOU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hΩ_next : Ω.toEuclideanLin u_next = EuclideanSpace.single 3 1 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [Ω, u_next, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hu_orth : (Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_next) = 0 := by
    rw [hΩ_next, hOU]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, EuclideanSpace.single]
  have hu_norm : ‖Ω.toEuclideanLin u_next‖ = 1 := by
    rw [hΩ_next]
    simp
  have hH_hess : H.IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [H]
  have hAU : A * U = U * H + Matrix.of fun i (j : Fin 3) ↦
      if (j : ℕ) + 1 = 3 then (1 : 𝕜) * u_next.ofLp i else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, H, u_next, Matrix.mul_apply, Fin.sum_univ_four, EuclideanSpace.single]
  have hnotH : ¬ H.IsHermitian := fun hh ↦ by
    have h01 := hh.apply 0 1
    simp [H] at h01
  have h02 : (1 : ℕ) < Nat.dist (0 : Fin 3).val (2 : Fin 3).val ∧ H 0 2 ≠ 0 := by
    refine ⟨by decide, ?_⟩
    simp [H]
  have hnotTri : ¬ H.IsTridiagonal := fun ht ↦
    h02.2 (Matrix.isTridiagonal_iff.mp ht 0 2 (Or.inl (by decide)))
  exact ⟨Ω, A, U, H, 1, u_next, hΩ_unit, hA, one_ne_zero, hu_norm,
    (isRandArnoldiDecomp_iff).mpr ⟨hU_orth, hu_orth, Or.inr hu_norm, hH_hess, hAU⟩,
    hnotH, hnotTri, 0, 2, h02⟩

/-- **Non-real eigenvalue witness for randomized Arnoldi on a Hermitian matrix**: there exist a
Hermitian `3 × 3` complex matrix `A`, an invertible sketching matrix `Ω`, and a non-breakdown
`2`-step randomized Arnoldi decomposition `IsRandArnoldiDecomp Ω A U H h_next u_next`
(`h_next ≠ 0`, `‖Ω u_next‖ = 1`) whose Hessenberg matrix `H` has a non-real eigenvalue `μ`
(`μ.im ≠ 0`). -/
theorem exists_isRandArnoldiDecomp_nonreal_eigenvalue :
    ∃ (Ω A : Matrix (Fin 3) (Fin 3) ℂ) (U : Matrix (Fin 3) (Fin 2) ℂ)
      (H : Matrix (Fin 2) (Fin 2) ℂ) (h_next : ℂ) (u_next : EuclideanSpace ℂ (Fin 3))
      (v : Fin 2 → ℂ) (μ : ℂ),
      IsUnit Ω ∧ A.IsHermitian ∧ h_next ≠ 0 ∧ ‖Ω.toEuclideanLin u_next‖ = 1 ∧
        IsRandArnoldiDecomp Ω A U H h_next u_next ∧
        v ≠ 0 ∧ H *ᵥ v = μ • v ∧ μ.im ≠ 0 := by
  let Ω : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, -2], ![0, 1, 0], ![0, 0, 1]]
  let Ω_inv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, 2], ![0, 1, 0], ![0, 0, 1]]
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]
  let U : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![0, -1], ![1, 0]]
  let u_next : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![2, 0, 1]
  let v : Fin 2 → ℂ := ![1, -Complex.I]
  have hΩ_unit : IsUnit Ω := IsUnit.of_mul_eq_one Ω_inv <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, Ω_inv, Matrix.mul_apply, Fin.sum_univ_three]
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A]
  have hOU : Ω * U = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω, U, Matrix.mul_apply, Fin.sum_univ_three]
  have hU_orth : IsSketchedOrthonormal Ω U := by
    rw [isSketchedOrthonormal_iff, hOU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hΩ_next : Ω.toEuclideanLin u_next = EuclideanSpace.single 2 1 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [Ω, u_next, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hu_orth : (Ω * U)ᴴ.toEuclideanLin (Ω.toEuclideanLin u_next) = 0 := by
    rw [hΩ_next, hOU]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [U, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hu_norm : ‖Ω.toEuclideanLin u_next‖ = 1 := by
    rw [hΩ_next]
    simp
  have hH_hess : H.IsUpperHessenberg := by
    rw [Matrix.isUpperHessenberg_fin_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hAU : A * U = U * H + Matrix.of fun i (j : Fin 2) ↦
      if (j : ℕ) + 1 = 2 then (1 : ℂ) * u_next.ofLp i else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, H, u_next, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 0
    simp [v] at h
  have hv_eig : H *ᵥ v = Complex.I • v := by
    ext i
    fin_cases i <;> simp [H, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨Ω, A, U, H, 1, u_next, v, Complex.I, hΩ_unit, hA, one_ne_zero, hu_norm,
    (isRandArnoldiDecomp_iff).mpr ⟨hU_orth, hu_orth, Or.inr hu_norm, hH_hess, hAU⟩,
    hv_ne, hv_eig, by simp⟩

end SubspaceEmbeddingAndRandGS

end Papers.arxiv_2601_10248
