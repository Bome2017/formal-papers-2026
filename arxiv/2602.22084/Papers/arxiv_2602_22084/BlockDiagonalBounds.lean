module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Two-by-Two Block-Diagonal Matrix Perturbation Bounds

This module formalizes the `2 × 2` block-diagonal matrix perturbation theory from Section 5 of
Francesco Hrobat and Yuji Nakatsukasa, *Matrix Perturbation Theory in the Tangent Space of
Isospectral Matrices* (`arXiv:2602.22084`), including both the scalar upper-left block case
`D₁ = λ₁ I` and the non-scalar diagonal cluster case `D₁` with eigenvalues in `B̄(λ₁; Δ / 2)`.

## Main declarations

- `blockSpectralGap`, `blockSpectralGap_def`, `blockSpectralGap_nonneg`, `blockSpectralGap_le`:
  spectral gap between a scalar `lam1` and the lower-right diagonal entries `d2`.
- `exists_sylvester_blocks_of_ne`, `exists_sylvester_blocks_scalar`,
  `exists_sylvester_blocks_ball`: explicit Sylvester block commutator solutions
  `E₁ = D₁ B₁ - B₁ D₂` and `E₂ = D₂ B₂ - B₂ D₁`.
- `topPart`, `botPart`, `blockResidual`, `topPart_apply`, `botPart_apply`, `blockResidual_apply`,
  `norm_sq_eq_norm_topPart_sq_add_norm_botPart_sq`, `norm_topPart_le`, `norm_botPart_le`: block
  vector projections and the first-order eigenvector residual `r = x_bot + t B₂ x_top`.
- `block_top_eq_of_eigenvector`, `block_residual_eq_of_eigenvector`,
  `block_residual_eq_neg_sq_of_eigenvector`: exact algebraic block eigenvector and residual
  identities.
- `approxSubspace`, `approxSubspace_def`, `norm_sub_starProjection_approxSubspace_le`,
  `norm_diagonal_sub_mulVec_ge`, `norm_blockResidual_le_of_scalar_diag`,
  `norm_sub_starProjection_approxSubspace_cluster`, `norm_sub_starProjection_approxSubspace_one`,
  `norm_blockResidual_le_of_diag_ball`: `t`-dependent approximating subspace `span [I; -t B₂]` and
  quadratic eigenspace projection/residual bounds.

## Source correspondence

- Section 5 (`sec:2x2`), `eq:xidecomp`, `eq:lastrows`, `thm:blkdiag`, & `sub:d1notidentity`
  (`main.tex`, lines 781–895): `blockSpectralGap`,
  `exists_sylvester_blocks_of_ne`, `exists_sylvester_blocks_scalar`,
  `exists_sylvester_blocks_ball`, `topPart`, `botPart`, `blockResidual`,
  `block_top_eq_of_eigenvector`, `block_residual_eq_of_eigenvector`,
  `block_residual_eq_neg_sq_of_eigenvector`, `approxSubspace`,
  `norm_sub_starProjection_approxSubspace_le`, `norm_blockResidual_le_of_scalar_diag`,
  `norm_sub_starProjection_approxSubspace_cluster`, `norm_sub_starProjection_approxSubspace_one`,
  `norm_blockResidual_le_of_diag_ball`.

## Formalization Notes

1. In Section 5 (`thm:blkdiag`), the paper defines the approximating subspace `span [I; -B₂]` at
   `t = 1` (omitting `t`), omits the `t ^ 2` factor in the theorem statement, and omits the
   spectral separation hypothesis `‖E‖ < gap` (such as `‖E‖ < gap / 2` to isolate the
   upper-left cluster). At `t = 0`, `[1; 0]` has distance `‖B₂‖ / √(1 + ‖B₂‖ ^ 2)` to
   `span [I; -B₂]`, exceeding `‖B₂‖ ‖E‖ / (gap - ‖E‖)` when `‖E‖ < gap / 2` and `B₂ ≠ 0`. Using
   `approxSubspace B₂ (t : 𝕜)` (`span [I; -t B₂]`) and restoring `t ^ 2` yields valid bounds for
   all `t ∈ [0, 1]`.
2. In Section 5.1 (`sub:d1notidentity`), when `D₁ = diag(d₁)` has eigenvalues in the closed ball
   of radius `Δ / 2` around `λ₁`, the paper retains `gap - ‖E‖` instead of `gap - ‖E‖ - Δ / 2`
   in the denominator and states that `t ^ 2 ‖B₂‖ Δ` in the numerator cannot be improved. Using
   `(D₁ - μ I) x_top = -t E₁ x_bot` eliminates `Δ` from the numerator, yielding
   `t ^ 2 ‖B₂‖ ‖E‖ / (gap - ‖E‖ - Δ / 2)` and `t ^ 2 ‖B₂‖ (‖E‖ + Δ) / (gap - ‖E‖ - Δ / 2)`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2602_22084

/-! ### 1. Block-Diagonal Sylvester Equations and Residual Identities -/

section BlockSetup

variable {𝕜 m p : Type*} [RCLike 𝕜]

/-- Spectral distance between a scalar `lam1` and the diagonal entries `d2` of the lower-right
block. -/
def blockSpectralGap [Fintype p] [Nonempty p] (lam1 : 𝕜) (d2 : p → 𝕜) : ℝ :=
  (Finset.univ : Finset p).inf' Finset.univ_nonempty fun j ↦ ‖lam1 - d2 j‖

/-- Definitional expansion of `blockSpectralGap`. -/
theorem blockSpectralGap_def [Fintype p] [Nonempty p] (lam1 : 𝕜) (d2 : p → 𝕜) :
    blockSpectralGap lam1 d2 =
      (Finset.univ : Finset p).inf' Finset.univ_nonempty fun j ↦ ‖lam1 - d2 j‖ := rfl

/-- `blockSpectralGap` is always nonnegative. -/
theorem blockSpectralGap_nonneg [Fintype p] [Nonempty p] (lam1 : 𝕜) (d2 : p → 𝕜) :
    0 ≤ blockSpectralGap lam1 d2 :=
  Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _

/-- Every diagonal entry `d2 j` lies at distance at least `blockSpectralGap lam1 d2` from
`lam1`. -/
theorem blockSpectralGap_le [Fintype p] [Nonempty p] (lam1 : 𝕜) (d2 : p → 𝕜) (j : p) :
    blockSpectralGap lam1 d2 ≤ ‖lam1 - d2 j‖ :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- Explicit Sylvester block solutions `E₁ = D₁ * B₁ - B₁ * D₂` and `E₂ = D₂ * B₂ - B₂ * D₁`
for diagonal blocks `D₁ = diagonal d1` and `D₂ = diagonal d2` with disjoint diagonals. -/
theorem exists_sylvester_blocks_of_ne [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {d1 : m → 𝕜} {d2 : p → 𝕜} (hne : ∀ i j, d1 i ≠ d2 j)
    (E₁ : Matrix m p 𝕜) (E₂ : Matrix p m 𝕜) :
    ∃ (B₁ : Matrix m p 𝕜) (B₂ : Matrix p m 𝕜),
      E₁ = Matrix.diagonal d1 * B₁ - B₁ * Matrix.diagonal d2 ∧
      E₂ = Matrix.diagonal d2 * B₂ - B₂ * Matrix.diagonal d1 ∧
      Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0 =
        Matrix.fromBlocks (Matrix.diagonal d1) 0 0 (Matrix.diagonal d2) *
          Matrix.fromBlocks 0 B₁ B₂ 0 -
        Matrix.fromBlocks 0 B₁ B₂ 0 *
          Matrix.fromBlocks (Matrix.diagonal d1) 0 0 (Matrix.diagonal d2) := by
  refine ⟨Matrix.of fun i j ↦ E₁ i j / (d1 i - d2 j),
    Matrix.of fun j i ↦ E₂ j i / (d2 j - d1 i), ?_, ?_, ?_⟩
  · ext i j; have hsub := sub_ne_zero.mpr (hne i j)
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    field_simp [hsub]
  · ext j i; have hsub := sub_ne_zero.mpr (hne i j).symm
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    field_simp [hsub]
  · ext (i | j) (k | l) <;> simp
    · field_simp [sub_ne_zero.mpr (hne i l)]
    · field_simp [sub_ne_zero.mpr (hne k j).symm]

/-- Explicit Sylvester block solutions when `D₁ = lam1 • 1` and `0 < blockSpectralGap lam1 d2`. -/
theorem exists_sylvester_blocks_scalar [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty p] {lam1 : 𝕜} {d2 : p → 𝕜} (hgap : 0 < blockSpectralGap lam1 d2)
    (E₁ : Matrix m p 𝕜) (E₂ : Matrix p m 𝕜) :
    ∃ (B₁ : Matrix m p 𝕜) (B₂ : Matrix p m 𝕜),
      E₁ = (lam1 • (1 : Matrix m m 𝕜)) * B₁ - B₁ * Matrix.diagonal d2 ∧
      E₂ = Matrix.diagonal d2 * B₂ - B₂ * (lam1 • (1 : Matrix m m 𝕜)) := by
  obtain ⟨B₁, B₂, h1, h2, _⟩ := exists_sylvester_blocks_of_ne
    (d1 := fun _ : m ↦ lam1) (d2 := d2) (fun (_ : m) j h ↦ by
      have hle := blockSpectralGap_le lam1 d2 j
      rw [← h, sub_self, norm_zero] at hle; exact hgap.not_ge hle) E₁ E₂
  rw [show Matrix.diagonal (fun _ : m ↦ lam1) = lam1 • (1 : Matrix m m 𝕜) from by
    ext i j; by_cases h : i = j <;> simp [h]] at h1 h2
  exact ⟨B₁, B₂, h1, h2⟩

/-- Explicit Sylvester block solutions when `D₁ = diagonal d1` has entries in the closed ball
of radius `Δ / 2` around `lam1` and `Δ / 2 < blockSpectralGap lam1 d2`. -/
theorem exists_sylvester_blocks_ball [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty p] {lam1 : 𝕜} {d1 : m → 𝕜} {d2 : p → 𝕜} {Δ : ℝ}
    (hd1 : ∀ i, ‖d1 i - lam1‖ ≤ Δ / 2) (hgap : Δ / 2 < blockSpectralGap lam1 d2)
    (E₁ : Matrix m p 𝕜) (E₂ : Matrix p m 𝕜) :
    ∃ (B₁ : Matrix m p 𝕜) (B₂ : Matrix p m 𝕜),
      E₁ = Matrix.diagonal d1 * B₁ - B₁ * Matrix.diagonal d2 ∧
      E₂ = Matrix.diagonal d2 * B₂ - B₂ * Matrix.diagonal d1 := by
  have hne : ∀ i : m, ∀ j : p, d1 i ≠ d2 j := fun i j h ↦ by
    have hle : blockSpectralGap lam1 d2 ≤ ‖d1 i - lam1‖ := by
      simpa only [h, norm_sub_rev] using blockSpectralGap_le lam1 d2 j
    linarith [hd1 i]
  obtain ⟨B₁, B₂, h1, h2, _⟩ := exists_sylvester_blocks_of_ne hne E₁ E₂
  exact ⟨B₁, B₂, h1, h2⟩

/-- Upper `m`-block projection of a vector in `EuclideanSpace 𝕜 (m ⊕ p)`. -/
def topPart (x : EuclideanSpace 𝕜 (m ⊕ p)) : EuclideanSpace 𝕜 m :=
  WithLp.toLp 2 (fun i ↦ x (Sum.inl i))

/-- Lower `p`-block projection of a vector in `EuclideanSpace 𝕜 (m ⊕ p)`. -/
def botPart (x : EuclideanSpace 𝕜 (m ⊕ p)) : EuclideanSpace 𝕜 p :=
  WithLp.toLp 2 (fun j ↦ x (Sum.inr j))

/-- First-order eigenvector residual `x_bot + t • (B₂ *ᵥ x_top)` in `EuclideanSpace 𝕜 p`. -/
def blockResidual [Fintype m] (B₂ : Matrix p m 𝕜) (t : 𝕜)
    (x : EuclideanSpace 𝕜 (m ⊕ p)) : EuclideanSpace 𝕜 p :=
  botPart x + t • WithLp.toLp 2 (B₂ *ᵥ (topPart x).ofLp)

omit [RCLike 𝕜] in
@[simp, grind =]
theorem topPart_apply (x : EuclideanSpace 𝕜 (m ⊕ p)) (i : m) :
    topPart x i = x (Sum.inl i) := rfl

omit [RCLike 𝕜] in
@[simp, grind =]
theorem botPart_apply (x : EuclideanSpace 𝕜 (m ⊕ p)) (j : p) :
    botPart x j = x (Sum.inr j) := rfl

@[simp, grind =]
theorem blockResidual_apply [Fintype m] (B₂ : Matrix p m 𝕜) (t : 𝕜)
    (x : EuclideanSpace 𝕜 (m ⊕ p)) (j : p) :
    blockResidual B₂ t x j = x (Sum.inr j) + t * (B₂ *ᵥ (topPart x).ofLp) j := rfl

/-- Pythagorean decomposition `‖x‖ ^ 2 = ‖topPart x‖ ^ 2 + ‖botPart x‖ ^ 2`. -/
theorem norm_sq_eq_norm_topPart_sq_add_norm_botPart_sq [Fintype m] [Fintype p]
    (x : EuclideanSpace 𝕜 (m ⊕ p)) : ‖x‖ ^ 2 = ‖topPart x‖ ^ 2 + ‖botPart x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, topPart_apply, botPart_apply]

/-- Norm bound `‖topPart x‖ ≤ ‖x‖`. -/
theorem norm_topPart_le [Fintype m] [Fintype p] (x : EuclideanSpace 𝕜 (m ⊕ p)) :
    ‖topPart x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [norm_sq_eq_norm_topPart_sq_add_norm_botPart_sq x, sq_nonneg ‖botPart x‖]

/-- Norm bound `‖botPart x‖ ≤ ‖x‖`. -/
theorem norm_botPart_le [Fintype m] [Fintype p] (x : EuclideanSpace 𝕜 (m ⊕ p)) :
    ‖botPart x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [norm_sq_eq_norm_topPart_sq_add_norm_botPart_sq x, sq_nonneg ‖topPart x‖]

private lemma fromBlocks_add_smul_mulVec [Fintype m] [Fintype p]
    (D₁ : Matrix m m 𝕜) (D₂ : Matrix p p 𝕜) (E₁ : Matrix m p 𝕜) (E₂ : Matrix p m 𝕜)
    (t : 𝕜) (x : EuclideanSpace 𝕜 (m ⊕ p)) :
    (Matrix.fromBlocks D₁ 0 0 D₂ + t • Matrix.fromBlocks 0 E₁ E₂ 0) *ᵥ x.ofLp =
      Sum.elim (D₁ *ᵥ (topPart x).ofLp + t • (E₁ *ᵥ (botPart x).ofLp))
        (t • (E₂ *ᵥ (topPart x).ofLp) + D₂ *ᵥ (botPart x).ofLp) := by
  classical
  rw [Matrix.add_mulVec, Matrix.smul_mulVec]
  ext (i | j) <;> simp [topPart, botPart, Matrix.fromBlocks_mulVec, add_comm, Function.comp_def]

/-- Upper-block eigenvector identity: if `(D + t • E) *ᵥ x = μ • x`, then
`(D₁ - μ • 1) *ᵥ topPart x = (-t) • (E₁ *ᵥ botPart x)`. -/
theorem block_top_eq_of_eigenvector [Fintype m] [DecidableEq m] [Fintype p]
    {D₁ : Matrix m m 𝕜} {D₂ : Matrix p p 𝕜} {E₁ : Matrix m p 𝕜} {E₂ : Matrix p m 𝕜}
    {t μ : 𝕜} {x : EuclideanSpace 𝕜 (m ⊕ p)}
    (hx : (Matrix.fromBlocks D₁ 0 0 D₂ + t • Matrix.fromBlocks 0 E₁ E₂ 0) *ᵥ x.ofLp =
      μ • x.ofLp) :
    (D₁ - μ • (1 : Matrix m m 𝕜)) *ᵥ (topPart x).ofLp = (-t) • (E₁ *ᵥ (botPart x).ofLp) := by
  ext i; have hi := congrFun hx (Sum.inl i); rw [fromBlocks_add_smul_mulVec] at hi
  simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, topPart_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, neg_mul] at hi ⊢
  linear_combination hi

/-- Exact algebraic block residual identity: if `(D + t • E) *ᵥ x = μ • x` and
`E₂ = D₂ * B₂ - B₂ * D₁`, then `(D₂ - μ • 1) *ᵥ r = t • (B₂ *ᵥ ((D₁ - μ • 1) *ᵥ x_top))`
for `r = blockResidual B₂ t x`. -/
theorem block_residual_eq_of_eigenvector [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {D₁ : Matrix m m 𝕜} {D₂ : Matrix p p 𝕜} {E₁ : Matrix m p 𝕜} {E₂ B₂ : Matrix p m 𝕜}
    (hE₂ : E₂ = D₂ * B₂ - B₂ * D₁) {t μ : 𝕜} {x : EuclideanSpace 𝕜 (m ⊕ p)}
    (hx : (Matrix.fromBlocks D₁ 0 0 D₂ + t • Matrix.fromBlocks 0 E₁ E₂ 0) *ᵥ x.ofLp =
      μ • x.ofLp) :
    (D₂ - μ • (1 : Matrix p p 𝕜)) *ᵥ (blockResidual B₂ t x).ofLp =
      t • (B₂ *ᵥ ((D₁ - μ • (1 : Matrix m m 𝕜)) *ᵥ (topPart x).ofLp)) := by
  have hbot' : D₂ *ᵥ (botPart x).ofLp - μ • (botPart x).ofLp =
      (-t) • ((D₂ * B₂ - B₂ * D₁) *ᵥ (topPart x).ofLp) := by
    ext j; have hj := congrFun hx (Sum.inr j); rw [fromBlocks_add_smul_mulVec] at hj
    simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, botPart_apply,
      Pi.sub_apply, hE₂, neg_mul] at hj ⊢; linear_combination hj
  rw [show (D₂ - μ • (1 : Matrix p p 𝕜)) *ᵥ (blockResidual B₂ t x).ofLp =
      (D₂ *ᵥ (botPart x).ofLp - μ • (botPart x).ofLp) +
        t • (D₂ *ᵥ (B₂ *ᵥ (topPart x).ofLp)) - (t * μ) • (B₂ *ᵥ (topPart x).ofLp) from by
    change (D₂ - μ • (1 : Matrix p p 𝕜)) *ᵥ ((botPart x).ofLp + t • (B₂ *ᵥ (topPart x).ofLp)) = _
    ext j
    simp only [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring, hbot']
  simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.one_mulVec]
  ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Second-order residual identity obtained by substituting the upper-block equation into
`block_residual_eq_of_eigenvector`:
`(D₂ - μ • 1) *ᵥ r = (-(t ^ 2)) • (B₂ *ᵥ (E₁ *ᵥ x_bot))`. -/
theorem block_residual_eq_neg_sq_of_eigenvector [Fintype m] [Fintype p] [DecidableEq p]
    {D₁ : Matrix m m 𝕜} {D₂ : Matrix p p 𝕜} {E₁ : Matrix m p 𝕜} {E₂ B₂ : Matrix p m 𝕜}
    (hE₂ : E₂ = D₂ * B₂ - B₂ * D₁) {t μ : 𝕜} {x : EuclideanSpace 𝕜 (m ⊕ p)}
    (hx : (Matrix.fromBlocks D₁ 0 0 D₂ + t • Matrix.fromBlocks 0 E₁ E₂ 0) *ᵥ x.ofLp =
      μ • x.ofLp) :
    (D₂ - μ • (1 : Matrix p p 𝕜)) *ᵥ (blockResidual B₂ t x).ofLp =
      (-(t ^ 2)) • (B₂ *ᵥ (E₁ *ᵥ (botPart x).ofLp)) := by
  classical
  rw [block_residual_eq_of_eigenvector hE₂ hx, block_top_eq_of_eigenvector hx,
    Matrix.mulVec_smul, smul_smul]; ring_nf

end BlockSetup

/-! ### 2. Approximating Subspace and `2 × 2` Block-Diagonal Eigenspace Bounds -/

section BlockDiagBounds

variable {𝕜 m p : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype p]

/-- First-order `t`-dependent approximating subspace spanned by the columns of
`fromBlocks 1 0 (-t • B₂) 0`. -/
def approxSubspace (B₂ : Matrix p m 𝕜) (t : 𝕜) : Submodule 𝕜 (EuclideanSpace 𝕜 (m ⊕ p)) :=
  Submodule.span 𝕜
    (Set.range fun i : m ↦ WithLp.toLp 2 (Sum.elim (Pi.single i 1) (-t • fun j ↦ B₂ j i)))

omit [Fintype m] [Fintype p] in
/-- Definitional expansion of `approxSubspace`. -/
theorem approxSubspace_def (B₂ : Matrix p m 𝕜) (t : 𝕜) :
    approxSubspace B₂ t = Submodule.span 𝕜
      (Set.range fun i : m ↦ WithLp.toLp 2 (Sum.elim (Pi.single i 1) (-t • fun j ↦ B₂ j i))) :=
  rfl

omit [Fintype p] in
private lemma mem_approxSubspace_elim (B₂ : Matrix p m 𝕜) (t : 𝕜) (z : EuclideanSpace 𝕜 m) :
    WithLp.toLp 2 (Sum.elim z.ofLp (-t • (B₂ *ᵥ z.ofLp))) ∈ approxSubspace B₂ t := by
  rw [show WithLp.toLp 2 (Sum.elim z.ofLp (-t • (B₂ *ᵥ z.ofLp))) =
      ∑ i : m, z i • WithLp.toLp 2 (Sum.elim (Pi.single i (1 : 𝕜)) (-t • fun j ↦ B₂ j i)) from by
    ext (i | j)
    · simp [Pi.single_apply]
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The orthogonal projection distance from `x` to `approxSubspace B₂ t` is bounded by the norm
of `blockResidual B₂ t x`. -/
theorem norm_sub_starProjection_approxSubspace_le (B₂ : Matrix p m 𝕜) (t : 𝕜)
    (x : EuclideanSpace 𝕜 (m ⊕ p)) :
    ‖x - (approxSubspace B₂ t).starProjection x‖ ≤ ‖blockResidual B₂ t x‖ := by
  let y : EuclideanSpace 𝕜 (m ⊕ p) :=
    WithLp.toLp 2 (Sum.elim (topPart x).ofLp (-t • (B₂ *ᵥ (topPart x).ofLp)))
  have hxy_norm : ‖x - y‖ = ‖blockResidual B₂ t x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
        Finset.sum_eq_zero (fun i _ ↦ by simp [y]), zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [y, blockResidual_apply, sub_neg_eq_add]
  let px := (approxSubspace B₂ t).starProjection x
  have horth : ⟪x - px, px - y⟫_𝕜 = 0 := by
    have h1 := (approxSubspace B₂ t).starProjection_inner_eq_zero x (y - px)
      (Submodule.sub_mem _ (mem_approxSubspace_elim B₂ t (topPart x))
        ((approxSubspace B₂ t).starProjection_apply_mem x))
    rw [show px - y = -(y - px) by abel, inner_neg_right, h1, neg_zero]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [show (x - px) + (px - y) = x - y by abel] at hsq
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖px - y‖])).trans_eq hxy_norm

/-- Lower bound on `‖(diagonal d - μ • 1) *ᵥ r‖` when every diagonal entry satisfies
`δ ≤ ‖d j - μ‖`. -/
theorem norm_diagonal_sub_mulVec_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → 𝕜) (μ : 𝕜) {δ : ℝ} (hδ : 0 ≤ δ) (hbd : ∀ j, δ ≤ ‖d j - μ‖)
    (r : EuclideanSpace 𝕜 ι) :
    δ * ‖r‖ ≤ ‖WithLp.toLp 2 ((Matrix.diagonal d - μ • (1 : Matrix ι ι 𝕜)) *ᵥ r.ofLp)‖ := by
  refine (sq_le_sq₀ (mul_nonneg hδ (norm_nonneg r)) (norm_nonneg _)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ (hbd j) 2) (sq_nonneg _)

private lemma l2_opNorm_fromBlocks_topRight_le [DecidableEq p]
    (E₁ : Matrix m p 𝕜) (E₂ : Matrix p m 𝕜) :
    ‖E₁‖ ≤ ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0‖ := by
  let E : Matrix (m ⊕ p) (m ⊕ p) 𝕜 := Matrix.fromBlocks 0 E₁ E₂ 0
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E) fun xBot ↦ ?_
  let v : EuclideanSpace 𝕜 (m ⊕ p) := WithLp.toLp 2 (Sum.elim (0 : m → 𝕜) xBot.ofLp)
  have hv : ‖v‖ = ‖xBot‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, v]
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [show E *ᵥ v.ofLp = Sum.elim (E₁ *ᵥ xBot.ofLp) (0 : p → 𝕜) by
      ext (i | j) <;> simp [E, Matrix.fromBlocks_mulVec, v]]
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Matrix.toLpLin_apply]).trans
    ((E.l2_opNorm_mulVec v).trans_eq (by rw [hv]))

private lemma norm_blockResidual_le_of_gap_bound [DecidableEq p] [Nonempty p]
    {lam1 : 𝕜} {d1 : m → 𝕜} {d2 : p → 𝕜} {E₁ : Matrix m p 𝕜} {E₂ B₂ : Matrix p m 𝕜}
    (hE₂ : E₂ = Matrix.diagonal d2 * B₂ - B₂ * Matrix.diagonal d1)
    {t : ℝ} (ht : 0 ≤ t) {μ : 𝕜} {δ : ℝ} (hδ : 0 < δ)
    (hμ_bd : ‖μ - lam1‖ + δ ≤ blockSpectralGap lam1 d2)
    {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks (Matrix.diagonal d1) 0 0 (Matrix.diagonal d2) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₂ 0) *ᵥ x.ofLp = μ • x.ofLp) :
    ‖blockResidual B₂ (t : 𝕜) x‖ ≤
      t ^ 2 * ‖B₂‖ * ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0‖ / δ := by
  let E := Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0
  let r := blockResidual B₂ (t : 𝕜) x
  have hlow := norm_diagonal_sub_mulVec_ge d2 μ hδ.le (fun j ↦ by
    have h1 := blockSpectralGap_le lam1 d2 j
    have h2 : ‖lam1 - d2 j‖ ≤ ‖μ - lam1‖ + ‖d2 j - μ‖ := by
      rw [norm_sub_rev lam1 (d2 j)]
      exact (norm_sub_le_norm_sub_add_norm_sub (d2 j) μ lam1).trans_eq (add_comm _ _)
    linarith) r
  have hup : ‖WithLp.toLp 2 ((Matrix.diagonal d2 - μ • (1 : Matrix p p 𝕜)) *ᵥ r.ofLp)‖ ≤
      t ^ 2 * ‖B₂‖ * ‖E‖ := by
    rw [show (Matrix.diagonal d2 - μ • (1 : Matrix p p 𝕜)) *ᵥ r.ofLp =
        (-(t : 𝕜) ^ 2) • (B₂ *ᵥ (E₁ *ᵥ (botPart x).ofLp)) from by
      simpa [neg_sq] using block_residual_eq_neg_sq_of_eigenvector hE₂ hx,
      WithLp.toLp_smul, norm_smul, norm_neg, norm_pow, RCLike.norm_ofReal, abs_of_nonneg ht]
    have h1 := B₂.l2_opNorm_mulVec (WithLp.toLp 2 (E₁ *ᵥ (botPart x).ofLp))
    have h2 := (E₁.l2_opNorm_mulVec (botPart x)).trans (mul_le_mul
      (l2_opNorm_fromBlocks_topRight_le E₁ E₂) (hx1 ▸ norm_botPart_le x)
      (norm_nonneg _) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg B₂)))
      (sq_nonneg t)).trans_eq (by ring)
  exact (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact hlow.trans hup)

private lemma l2_opNorm_eq_zero_of_isEmpty_right {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [IsEmpty ι₂] (A : Matrix ι₁ ι₂ 𝕜) : ‖A‖ = 0 := by
  rw [Matrix.l2_opNorm_def]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ ?_) (norm_nonneg _)
  rw [show x = 0 from by ext i; exact isEmptyElim i]; simp

private lemma exists_diag_sub_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → 𝕜) (M : Matrix ι ι 𝕜) {μ : 𝕜} {x : EuclideanSpace 𝕜 ι} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.diagonal d + M) *ᵥ x.ofLp = μ • x.ofLp) :
    ∃ k : ι, ‖μ - d k‖ ≤ ‖M‖ := by
  let δ := (Finset.univ : Finset ι).inf' Finset.univ_nonempty fun k ↦ ‖μ - d k‖
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k ↦ ‖μ - d k‖
  have hlow : δ ≤ ‖WithLp.toLp 2 ((Matrix.diagonal d - μ • (1 : Matrix ι ι 𝕜)) *ᵥ x.ofLp)‖ := by
    simpa [hx1] using norm_diagonal_sub_mulVec_ge d μ
      (Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _)
      (fun j ↦ by rw [norm_sub_rev]; exact Finset.inf'_le _ (Finset.mem_univ j)) x
  rw [show (Matrix.diagonal d - μ • (1 : Matrix ι ι 𝕜)) *ᵥ x.ofLp = -(M *ᵥ x.ofLp) from by
    ext i; have hi := congrFun hx i
    simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.neg_apply] at hi ⊢
    linear_combination hi, WithLp.toLp_neg, norm_neg] at hlow
  exact ⟨k, hk ▸ hlow.trans (by simpa [hx1] using M.l2_opNorm_mulVec x)⟩

private lemma norm_sub_lam1_le_of_cluster [DecidableEq p] [Nonempty p] {lam1 : 𝕜} {d1 : m → 𝕜}
    {d2 : p → 𝕜} {Δ t : ℝ} (ht : 0 ≤ t) (hd1 : ∀ i, ‖d1 i - lam1‖ ≤ Δ / 2)
    (E : Matrix (m ⊕ p) (m ⊕ p) 𝕜) {μ : 𝕜} {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks (Matrix.diagonal d1) 0 0 (Matrix.diagonal d2) + (t : 𝕜) • E) *ᵥ
      x.ofLp = μ • x.ofLp)
    (hclust : ‖μ - lam1‖ < blockSpectralGap lam1 d2 - t * ‖E‖) :
    ‖μ - lam1‖ ≤ t * ‖E‖ + Δ / 2 := by
  rw [show Matrix.fromBlocks (Matrix.diagonal d1) (0 : Matrix m p 𝕜) 0 (Matrix.diagonal d2) =
      Matrix.diagonal (Sum.elim d1 d2) from by
    ext (i | j) (k | l) <;> simp [Matrix.diagonal_apply]] at hx
  obtain ⟨k, hk⟩ := exists_diag_sub_le_l2_opNorm (Sum.elim d1 d2) ((t : 𝕜) • E) hx1 hx
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht] at hk
  rcases k with i | j
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (d1 i) _).trans (add_le_add hk (hd1 i))
  · dsimp only [Sum.elim_inr] at hk
    have hgap_le := blockSpectralGap_le lam1 d2 j
    have htri : ‖lam1 - d2 j‖ ≤ ‖μ - lam1‖ + ‖μ - d2 j‖ := by
      rw [norm_sub_rev lam1 (d2 j), norm_sub_rev μ (d2 j)]
      exact (norm_sub_le_norm_sub_add_norm_sub (d2 j) μ lam1).trans_eq (add_comm _ _)
    linarith

variable [DecidableEq p]

/-- **Repaired `2 × 2` block-diagonal eigenspace perturbation bound** (scalar upper-left block
`D₁ = lam1 • 1`): for a unit eigenvector `x` of `D + (t : 𝕜) • E` with eigenvalue `μ` satisfying
`0 ≤ t`, `‖μ - lam1‖ ≤ t * ‖E‖`, and `t * ‖E‖ < gap`, both the residual `r = blockResidual B₂ t x`
and the projection error `‖x - (approxSubspace B₂ (t : 𝕜)).starProjection x‖` are bounded by
`t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - t * ‖E‖)` (and by `t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖)` when
additionally `t ≤ 1`). -/
theorem norm_blockResidual_le_of_scalar_diag [Nonempty p] {lam1 : 𝕜} {d2 : p → 𝕜}
    {E₁ : Matrix m p 𝕜} {E₂ B₂ : Matrix p m 𝕜}
    (hE₂ : E₂ = Matrix.diagonal d2 * B₂ - B₂ * (lam1 • (1 : Matrix m m 𝕜)))
    {t : ℝ} (ht : 0 ≤ t) {μ : 𝕜}
    (hμ : ‖μ - lam1‖ ≤ t * ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0‖)
    (hlt : t * ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0‖ < blockSpectralGap lam1 d2)
    {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks (lam1 • (1 : Matrix m m 𝕜)) 0 0 (Matrix.diagonal d2) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₂ 0) *ᵥ x.ofLp = μ • x.ofLp) :
    let E := Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0
    let gap := blockSpectralGap lam1 d2
    let r := blockResidual B₂ (t : 𝕜) x
    ‖x - (approxSubspace B₂ (t : 𝕜)).starProjection x‖ ≤ ‖r‖ ∧
    ‖r‖ ≤ t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - t * ‖E‖) ∧
    (t ≤ 1 → ‖E‖ < gap →
      ‖r‖ ≤ t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖) ∧
      ‖x - (approxSubspace B₂ (t : 𝕜)).starProjection x‖ ≤
        t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖)) := by
  intro E gap r
  have hproj := norm_sub_starProjection_approxSubspace_le B₂ (t : 𝕜) x
  have hdiag_lam : lam1 • (1 : Matrix m m 𝕜) = Matrix.diagonal (fun _ : m ↦ lam1) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag_lam] at hE₂ hx
  have hr_bd := norm_blockResidual_le_of_gap_bound (lam1 := lam1)
    hE₂ ht (sub_pos.mpr hlt) (by linarith) hx1 hx
  refine ⟨hproj, hr_bd, fun ht1 hE_lt ↦ ?_⟩
  have h1 : t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - t * ‖E‖) ≤ t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖) := by
    rw [div_eq_mul_one_div _ (gap - t * ‖E‖), div_eq_mul_one_div _ (gap - ‖E‖)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sub_pos.mpr hE_lt)
      (sub_le_sub_left (mul_le_of_le_one_left (norm_nonneg E) ht1) gap)) (by positivity)
  exact ⟨hr_bd.trans h1, hproj.trans (hr_bd.trans h1)⟩

/-- Cluster specialization of the `2 × 2` block-diagonal eigenspace bound: when
`t ∈ Set.Icc (0 : ℝ) 1`, `‖E‖ < gap / 2`, and `‖μ - lam1‖ < gap / 2`, any unit eigenvector
`x` of `D + (t : 𝕜) • E` with eigenvalue `μ` satisfies the quadratic projection and residual
bounds with denominator `gap - t * ‖E‖` and `gap - ‖E‖`. -/
theorem norm_sub_starProjection_approxSubspace_cluster [Nonempty p] {lam1 : 𝕜} {d2 : p → 𝕜}
    {E₁ : Matrix m p 𝕜} {E₂ B₂ : Matrix p m 𝕜}
    (hE₂ : E₂ = Matrix.diagonal d2 * B₂ - B₂ * (lam1 • (1 : Matrix m m 𝕜)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ : 𝕜}
    (hE : ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0‖ < blockSpectralGap lam1 d2 / 2)
    (hμ : ‖μ - lam1‖ < blockSpectralGap lam1 d2 / 2)
    {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks (lam1 • (1 : Matrix m m 𝕜)) 0 0 (Matrix.diagonal d2) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₂ 0) *ᵥ x.ofLp = μ • x.ofLp) :
    let E := Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0
    let gap := blockSpectralGap lam1 d2
    let r := blockResidual B₂ (t : 𝕜) x
    ‖x - (approxSubspace B₂ (t : 𝕜)).starProjection x‖ ≤ ‖r‖ ∧
    ‖r‖ ≤ t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - t * ‖E‖) ∧
    ‖r‖ ≤ t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖) ∧
    ‖x - (approxSubspace B₂ (t : 𝕜)).starProjection x‖ ≤
      t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖) := by
  intro E gap r
  have htE : t * ‖E‖ ≤ ‖E‖ := mul_le_of_le_one_left (norm_nonneg E) ht.2
  have hlt : t * ‖E‖ < gap := by linarith [norm_nonneg E]
  have hdiag_lam : lam1 • (1 : Matrix m m 𝕜) = Matrix.diagonal (fun _ : m ↦ lam1) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hμ_le : ‖μ - lam1‖ ≤ t * ‖E‖ := by
    simpa only [zero_div, add_zero] using norm_sub_lam1_le_of_cluster
      (d1 := fun _ : m ↦ lam1) (Δ := 0) ht.1 (fun _ ↦ by simp) E hx1
      (by simpa only [E, hdiag_lam] using hx) (by linarith)
  obtain ⟨h1, h2, h3⟩ := norm_blockResidual_le_of_scalar_diag hE₂ ht.1 hμ_le hlt hx1 hx
  have hE_lt : ‖E‖ < gap := by linarith [norm_nonneg E]
  exact ⟨h1, h2, (h3 ht.2 hE_lt).1, (h3 ht.2 hE_lt).2⟩

/-- `t = 1` specialization for the static approximating subspace `approxSubspace B₂ 1`. -/
theorem norm_sub_starProjection_approxSubspace_one [Nonempty p] {lam1 : 𝕜} {d2 : p → 𝕜}
    {E₁ : Matrix m p 𝕜} {E₂ B₂ : Matrix p m 𝕜}
    (hE₂ : E₂ = Matrix.diagonal d2 * B₂ - B₂ * (lam1 • (1 : Matrix m m 𝕜)))
    {μ : 𝕜}
    (hμ : ‖μ - lam1‖ ≤ ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0‖)
    (hlt : ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0‖ < blockSpectralGap lam1 d2)
    {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks (lam1 • (1 : Matrix m m 𝕜)) 0 0 (Matrix.diagonal d2) +
      Matrix.fromBlocks 0 E₁ E₂ 0) *ᵥ x.ofLp = μ • x.ofLp) :
    let E := Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0
    let gap := blockSpectralGap lam1 d2
    ‖x - (approxSubspace B₂ 1).starProjection x‖ ≤ ‖B₂‖ * ‖E‖ / (gap - ‖E‖) := by
  obtain ⟨_, _, h3⟩ := norm_blockResidual_le_of_scalar_diag hE₂ zero_le_one
    (by simpa only [one_mul] using hμ) (by simpa only [one_mul] using hlt) hx1
    (by simpa only [RCLike.ofReal_one, one_smul] using hx)
  simpa only [RCLike.ofReal_one, one_pow, one_mul] using (h3 le_rfl hlt).2

/-- **Repaired `2 × 2` block-diagonal eigenspace bound for non-scalar `D₁`**: when
`D₁ = diagonal d1` has entries within `Δ / 2` of `lam1`, `0 ≤ t ≤ 1`, `‖E‖ + Δ / 2 < gap`,
and `‖μ - lam1‖ ≤ t * ‖E‖ + Δ / 2`, the residual `r = blockResidual B₂ (t : 𝕜) x` satisfies
`‖r‖ ≤ t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖ - Δ / 2)` and
`‖r‖ ≤ t ^ 2 * ‖B₂‖ * (‖E‖ + Δ) / (gap - ‖E‖ - Δ / 2)` (with denominator `gap - ‖E‖` when
additionally `‖μ - lam1‖ ≤ t * ‖E‖` and `0 ≤ Δ`). -/
theorem norm_blockResidual_le_of_diag_ball [Nonempty p] {lam1 : 𝕜} {d1 : m → 𝕜} {d2 : p → 𝕜}
    {Δ : ℝ} (hd1 : ∀ i, ‖d1 i - lam1‖ ≤ Δ / 2)
    {E₁ : Matrix m p 𝕜} {E₂ B₂ : Matrix p m 𝕜}
    (hE₂ : E₂ = Matrix.diagonal d2 * B₂ - B₂ * Matrix.diagonal d1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ : 𝕜}
    (hgap : ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0‖ + Δ / 2 < blockSpectralGap lam1 d2)
    (hμ : ‖μ - lam1‖ ≤ t * ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0‖ + Δ / 2)
    {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks (Matrix.diagonal d1) 0 0 (Matrix.diagonal d2) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₂ 0) *ᵥ x.ofLp = μ • x.ofLp) :
    let E := Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₂ 0
    let gap := blockSpectralGap lam1 d2
    let r := blockResidual B₂ (t : 𝕜) x
    ‖x - (approxSubspace B₂ (t : 𝕜)).starProjection x‖ ≤ ‖r‖ ∧
    ‖r‖ ≤ t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖ - Δ / 2) ∧
    ‖r‖ ≤ t ^ 2 * ‖B₂‖ * (‖E‖ + Δ) / (gap - ‖E‖ - Δ / 2) ∧
    (0 ≤ Δ → ‖μ - lam1‖ ≤ t * ‖E‖ →
      ‖r‖ ≤ t ^ 2 * ‖B₂‖ * ‖E‖ / (gap - ‖E‖) ∧
      ‖r‖ ≤ t ^ 2 * ‖B₂‖ * (‖E‖ + Δ) / (gap - ‖E‖)) := by
  intro E gap r
  have hproj := norm_sub_starProjection_approxSubspace_le B₂ (t : 𝕜) x
  have hden_pos : 0 < gap - ‖E‖ - Δ / 2 := by linarith
  have htE : t * ‖E‖ ≤ ‖E‖ := mul_le_of_le_one_left (norm_nonneg E) ht1
  have hr_bd := norm_blockResidual_le_of_gap_bound (lam1 := lam1)
    hE₂ ht0 hden_pos (by linarith) hx1 hx
  have hnum_le : t ^ 2 * ‖B₂‖ * ‖E‖ ≤ t ^ 2 * ‖B₂‖ * (‖E‖ + Δ) := by
    by_cases hm : Nonempty m
    · obtain ⟨i₀⟩ := hm; have hΔ : 0 ≤ Δ := by linarith [norm_nonneg (d1 i₀ - lam1), hd1 i₀]
      gcongr; linarith
    · have : IsEmpty m := not_nonempty_iff.mp hm; simp [l2_opNorm_eq_zero_of_isEmpty_right B₂]
  refine ⟨hproj, hr_bd, hr_bd.trans (div_le_div_of_nonneg_right hnum_le hden_pos.le),
    fun hΔ _ ↦ ?_⟩
  have hden0_pos : 0 < gap - ‖E‖ := by linarith
  have hr_bd0 := norm_blockResidual_le_of_gap_bound (lam1 := lam1)
    hE₂ ht0 hden0_pos (by linarith) hx1 hx
  exact ⟨hr_bd0, hr_bd0.trans (div_le_div_of_nonneg_right hnum_le hden0_pos.le)⟩

end BlockDiagBounds
end Papers.arxiv_2602_22084
