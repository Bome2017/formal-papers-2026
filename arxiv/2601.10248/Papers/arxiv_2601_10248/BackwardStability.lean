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

public import Papers.arxiv_2601_10248.KrylovDecomposition
public import Papers.arxiv_2601_10248.SubspaceConditioning

/-!
# Backward Stability of Similarity-Restoring Randomized Krylov–Schur (`arXiv:2601.10248`)

This module formalizes Subsection 3.2.2 (`\label{subsec:condition-number-oblique}`, Theorem 3.2,
`\eqref{eq:assume1}`–`\eqref{eq:thmbs2new}`, `eigenvalue.tex`,
lines 268–337) of *Restoring Similarity in Randomized Krylov Methods with Applications to
Eigenvalue Problems and Matrix Functions* (`arXiv:2601.10248`):

1. **Explicit backward-stability witnesses (`backwardStableVec`, `backwardErrorMatrix`)**:
   defines `u_hat = (I - U * U.pinv) u_bar / ‖(I - U * U.pinv) u_bar‖` and
   `E = (-R + (u_hat - u_bar) c_barᴴ) U.pinv`, proving exact unit normalization, column
   orthogonality `Uᴴ *ᵥ u_hat = 0`, exact perturbed decomposition
   `(A + E) * U = U * H_bar + u_hat * c_barᴴ`, and sharp norm-level backward-error bounds
   (`backwardStableVec_backwardErrorMatrix_spec`).
2. **Theorem 3.2 under stated and repaired subspace-embedding assumptions**:
   - `backward_stability_of_stated_assumptions`: Theorem 3.2 directly under `\eqref{eq:assume1}`–
     `\eqref{eq:assume4}`.
   - `backward_stability_of_subspaceEmbedding` and
     `backward_stability_of_subspaceEmbedding_assume3`: repaired end-to-end versions deriving the
     sharp bounds on `‖U‖` and `‖U.pinv‖` directly from `Ω.IsSubspaceEmbedding W ε` and
     `‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ` (see `README.md#formalization-notes`).
3. **Ritz-value similarity corollary and joint non-vacuity witness**: proves that `H_bar` is
   similar to `Q_hatᴴ * (A + E) * Q_hat` (same characteristic polynomial and eigenvalues) for any
   orthonormal basis `Q_hat` of `range U` (`ritz_similarity_of_backwardStable`,
   `backward_stability_ritz_values_of_subspaceEmbedding`), and exhibits a concrete `Fin 3 × Fin 2`
   witness over `ℂ` satisfying every hypothesis simultaneously
   (`backward_stability_nonvacuity_witness_fin_three`).

## Main declarations

- `Papers.arxiv_2601_10248.backwardStableVec`,
  `Papers.arxiv_2601_10248.backwardErrorMatrix`,
  `Papers.arxiv_2601_10248.backwardStableVec_conjTranspose_mulVec`,
  `Papers.arxiv_2601_10248.l2_opNorm_vecMulVec_le`,
  `Papers.arxiv_2601_10248.backwardStableVec_backwardErrorMatrix_spec`,
  `Papers.arxiv_2601_10248.backwardStableVec_backwardErrorMatrix_spec_of_sketchedGram`.
- `Papers.arxiv_2601_10248.backward_stability_of_stated_assumptions`,
  `Papers.arxiv_2601_10248.backward_stability_of_subspaceEmbedding`,
  `Papers.arxiv_2601_10248.backward_stability_of_subspaceEmbedding_assume3`.
- `Papers.arxiv_2601_10248.ritz_similarity_of_backwardStable`,
  `Papers.arxiv_2601_10248.backward_stability_ritz_values_of_subspaceEmbedding`,
  `Papers.arxiv_2601_10248.backward_stability_nonvacuity_witness_fin_three`.

## Source correspondence

- `eigenvalue.tex`, Section `\label{sec:eigenvalue}`,
  Subsection `\label{subsec:condition-number-oblique}` (`\eqref{eq:assume1}`–`\eqref{eq:thmbs2new}`,
  Theorem 3.2, lines 268–337): `backwardStableVec`, `backwardErrorMatrix`,
  `backwardStableVec_backwardErrorMatrix_spec`, `backward_stability_of_stated_assumptions`,
  `backward_stability_of_subspaceEmbedding`, `backward_stability_of_subspaceEmbedding_assume3`,
  `ritz_similarity_of_backwardStable`, `backward_stability_ritz_values_of_subspaceEmbedding`,
  `backward_stability_nonvacuity_witness_fin_three`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2601_10248/SubspaceConditioning.lean`
regarding Eq. `(3.13)` (`\eqref{eq:assume2}` in `arXiv:2601.10248`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2601_10248

/-! ### 1. Explicit backward-stability witnesses and norm-level master theorem -/

section BackwardStability

private lemma toEuclideanLin_mul_apply {m n p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) (x : EuclideanSpace 𝕜 p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Normalized orthogonalized residual vector
`u_hat = ((I - U U.pinv) u_bar) / ‖(I - U U.pinv) u_bar‖` used in the backward stability proof. -/
noncomputable def backwardStableVec {n k 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]
    [DecidableEq n] (U : Matrix n k 𝕜) (u_bar : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  let w := (1 - U * U.pinv).toEuclideanLin u_bar
  ((‖w‖⁻¹ : ℝ) : 𝕜) • w

/-- Definitional formula for `backwardStableVec`. -/
theorem backwardStableVec_def {n k 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]
    [DecidableEq n] (U : Matrix n k 𝕜) (u_bar : EuclideanSpace 𝕜 n) :
    backwardStableVec U u_bar =
      let w := (1 - U * U.pinv).toEuclideanLin u_bar
      ((‖w‖⁻¹ : ℝ) : 𝕜) • w := rfl

/-- Backward error matrix `E = (-R + (u_hat - u_bar) c_barᴴ) U.pinv`. -/
noncomputable def backwardErrorMatrix {n k 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]
    [DecidableEq n] (U : Matrix n k 𝕜) (u_bar : EuclideanSpace 𝕜 n)
    (c_bar : k → 𝕜) (R : Matrix n k 𝕜) : Matrix n n 𝕜 :=
  (-R + Matrix.vecMulVec ((backwardStableVec U u_bar - u_bar).ofLp) (star c_bar)) * U.pinv

/-- Definitional formula for `backwardErrorMatrix`. -/
theorem backwardErrorMatrix_def {n k 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]
    [DecidableEq n] (U : Matrix n k 𝕜) (u_bar : EuclideanSpace 𝕜 n)
    (c_bar : k → 𝕜) (R : Matrix n k 𝕜) :
    backwardErrorMatrix U u_bar c_bar R =
      (-R + Matrix.vecMulVec ((backwardStableVec U u_bar - u_bar).ofLp) (star c_bar)) * U.pinv :=
  rfl

/-- `backwardStableVec U u_bar` is unconditionally orthogonal to the columns of `U`. -/
theorem backwardStableVec_conjTranspose_mulVec {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq n] (U : Matrix n k 𝕜) (u_bar : EuclideanSpace 𝕜 n) :
    Uᴴ *ᵥ (backwardStableVec U u_bar).ofLp = 0 := by
  rw [backwardStableVec_def]
  dsimp only
  set w := (1 - U * U.pinv).toEuclideanLin u_bar
  have hw : Uᴴ *ᵥ w.ofLp = 0 := by
    change Uᴴ *ᵥ ((1 - U * U.pinv) *ᵥ u_bar.ofLp) = 0
    rw [Matrix.mulVec_mulVec, conjTranspose_mul_one_sub_mul_pinv, Matrix.zero_mulVec]
  change Uᴴ *ᵥ (((‖w‖⁻¹ : ℝ) : 𝕜) • w.ofLp) = 0
  rw [Matrix.mulVec_smul, hw, smul_zero]

/-- Rank-one Euclidean operator norm bound: `‖vecMulVec v.ofLp (star c)‖ ≤ ‖v‖ * ‖toLp 2 c‖`. -/
theorem l2_opNorm_vecMulVec_le {n k 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]
    [DecidableEq k] (v : EuclideanSpace 𝕜 n) (c : k → 𝕜) :
    ‖Matrix.vecMulVec v.ofLp (star c)‖ ≤ ‖v‖ * ‖WithLp.toLp 2 c‖ := by
  classical
  let M : Matrix n k 𝕜 := Matrix.vecMulVec v.ofLp (star c)
  change ‖M‖ ≤ ‖v‖ * ‖WithLp.toLp 2 c‖
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖M.toEuclideanLin x‖ ≤ (‖v‖ * ‖WithLp.toLp 2 c‖) * ‖x‖
  have hact : M.toEuclideanLin x = ⟪WithLp.toLp 2 c, x⟫_𝕜 • v := by
    apply WithLp.ofLp_injective 2
    ext i
    simp only [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, ← RCLike.star_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hact, norm_smul]
  calc ‖⟪WithLp.toLp 2 c, x⟫_𝕜‖ * ‖v‖
      ≤ (‖WithLp.toLp 2 c‖ * ‖x‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = (‖v‖ * ‖WithLp.toLp 2 c‖) * ‖x‖ := by ring

private lemma vecMulVec_sub_left {n k 𝕜 : Type*} [Ring 𝕜] (a b : n → 𝕜) (c : k → 𝕜) :
    Matrix.vecMulVec (a - b) c = Matrix.vecMulVec a c - Matrix.vecMulVec b c := by
  ext i j
  simp [Matrix.vecMulVec_apply, sub_mul]

/-- **Master quantitative backward stability theorem**: given a perturbed Krylov decomposition
`A * U = U * H_bar + vecMulVec u_bar.ofLp (star c_bar) + R` with full-column-rank `U` satisfying
`|‖u_bar‖ - 1| + ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ < 1`, the explicit witnesses
`backwardStableVec U u_bar` and `backwardErrorMatrix U u_bar c_bar R` satisfy unit normalization,
orthogonality, exact perturbed Krylov decomposition, and sharp norm-level backward-error bounds. -/
theorem backwardStableVec_backwardErrorMatrix_spec {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {A : Matrix n n 𝕜} {U : Matrix n k 𝕜} {H_bar : Matrix k k 𝕜}
    {u_bar : EuclideanSpace 𝕜 n} {c_bar : k → 𝕜} {R : Matrix n k 𝕜}
    (hU : Function.Injective U.mulVec)
    (hEq : A * U = U * H_bar + Matrix.vecMulVec u_bar.ofLp (star c_bar) + R)
    (hsmall : |‖u_bar‖ - 1| + ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ < 1) :
    let u_hat := backwardStableVec U u_bar
    let E := backwardErrorMatrix U u_bar c_bar R
    ‖u_hat‖ = 1 ∧
      Uᴴ *ᵥ u_hat.ofLp = 0 ∧
      (A + E) * U = U * H_bar + Matrix.vecMulVec u_hat.ofLp (star c_bar) ∧
      ‖u_hat - u_bar‖ ≤ |‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ ∧
      ‖E‖ ≤ ‖U.pinv‖ * (‖R‖ +
        (|‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖) * ‖WithLp.toLp 2 c_bar‖) := by
  intro u_hat E
  set p : EuclideanSpace 𝕜 n := (U * U.pinv).toEuclideanLin u_bar
  set w : EuclideanSpace 𝕜 n := (1 - U * U.pinv).toEuclideanLin u_bar
  have hp_eq : p = U.toEuclideanLin (U.pinv.toEuclideanLin u_bar) :=
    toEuclideanLin_mul_apply U U.pinv u_bar
  have hp_norm : ‖p‖ ≤ ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ := by
    rw [hp_eq]
    exact U.l2_opNorm_mulVec (U.pinv.toEuclideanLin u_bar)
  have hu_split : u_bar = p + w := by
    dsimp only [p, w]
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have horth : ⟪p, w⟫_𝕜 = 0 := by
    rw [hp_eq, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      show w = (1 - U * U.pinv).toEuclideanLin u_bar from rfl,
      ← toEuclideanLin_mul_apply Uᴴ (1 - U * U.pinv),
      conjTranspose_mul_one_sub_mul_pinv, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hpyth : ‖u_bar‖ ^ 2 = ‖p‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hu_split, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) p w horth,
      ← sq, ← sq]
  have hw_le_u : ‖w‖ ≤ ‖u_bar‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖p‖])
  have hu_le_pw : ‖u_bar‖ ≤ ‖p‖ + ‖w‖ := hu_split ▸ norm_add_le p w
  rcases abs_le.mp (le_refl |‖u_bar‖ - 1|) with ⟨hu_lo, hu_hi⟩
  have hw_pos : 0 < ‖w‖ := by linarith
  have huhat_norm : ‖u_hat‖ = 1 := by
    dsimp only [u_hat, backwardStableVec]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hpinvU : U.pinv * U = 1 := pinv_mul_self_of_mulVec_injective hU
  have hAE : (A + E) * U = U * H_bar + Matrix.vecMulVec u_hat.ofLp (star c_bar) := by
    have hEU : E * U = -R + (Matrix.vecMulVec u_hat.ofLp (star c_bar) -
        Matrix.vecMulVec u_bar.ofLp (star c_bar)) := by
      dsimp only [E, backwardErrorMatrix]
      rw [Matrix.mul_assoc, hpinvU, Matrix.mul_one, ← vecMulVec_sub_left]
      rfl
    rw [Matrix.add_mul, hEq, hEU]
    abel
  have hdiff_w : ‖u_hat - w‖ = |1 - ‖w‖| := by
    have hsub : u_hat - w = ((‖w‖⁻¹ - 1 : ℝ) : 𝕜) • w := by
      dsimp only [u_hat, backwardStableVec]
      rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    rw [hsub, norm_smul, RCLike.norm_ofReal]
    calc |‖w‖⁻¹ - 1| * ‖w‖ = |‖w‖⁻¹ - 1| * |‖w‖| := by rw [abs_of_pos hw_pos]
      _ = |(‖w‖⁻¹ - 1) * ‖w‖| := (abs_mul _ _).symm
      _ = |1 - ‖w‖| := by rw [sub_mul, inv_mul_cancel₀ hw_pos.ne', one_mul]
  have habs_w : |1 - ‖w‖| ≤ |‖u_bar‖ - 1| + ‖p‖ := by rw [abs_le]; constructor <;> linarith
  have hdiff_u : ‖u_hat - u_bar‖ ≤ |‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ := by
    have hsplit : u_hat - u_bar = (u_hat - w) - p := by rw [hu_split]; abel_nf
    calc ‖u_hat - u_bar‖ = ‖(u_hat - w) - p‖ := congrArg norm hsplit
      _ ≤ ‖u_hat - w‖ + ‖p‖ := norm_sub_le _ _
      _ = |1 - ‖w‖| + ‖p‖ := by rw [hdiff_w]
      _ ≤ (|‖u_bar‖ - 1| + ‖p‖) + ‖p‖ := add_le_add habs_w le_rfl
      _ = |‖u_bar‖ - 1| + 2 * ‖p‖ := by ring
      _ ≤ |‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ := by linarith
  have hE_norm : ‖E‖ ≤ ‖U.pinv‖ * (‖R‖ +
      (|‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖) * ‖WithLp.toLp 2 c_bar‖) := by
    have hr1 : ‖Matrix.vecMulVec ((u_hat - u_bar).ofLp) (star c_bar)‖ ≤
        (|‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖) * ‖WithLp.toLp 2 c_bar‖ :=
      (l2_opNorm_vecMulVec_le (u_hat - u_bar) c_bar).trans
        (mul_le_mul_of_nonneg_right hdiff_u (norm_nonneg _))
    have hnum : ‖-R + Matrix.vecMulVec ((u_hat - u_bar).ofLp) (star c_bar)‖ ≤
        ‖R‖ + (|‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖) * ‖WithLp.toLp 2 c_bar‖ :=
      (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add le_rfl hr1)
    calc ‖E‖ ≤ ‖-R + Matrix.vecMulVec ((u_hat - u_bar).ofLp) (star c_bar)‖ * ‖U.pinv‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖R‖ + (|‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖) *
            ‖WithLp.toLp 2 c_bar‖) * ‖U.pinv‖ :=
          mul_le_mul_of_nonneg_right hnum (norm_nonneg _)
      _ = ‖U.pinv‖ * (‖R‖ +
            (|‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖) * ‖WithLp.toLp 2 c_bar‖) :=
          mul_comm _ _
  exact ⟨huhat_norm, backwardStableVec_conjTranspose_mulVec U u_bar, hAE, hdiff_u, hE_norm⟩

/-- Variant of `backwardStableVec_backwardErrorMatrix_spec` deriving `Function.Injective U.mulVec`
automatically from sketched Gram conditioning `‖(Ω * U)ᴴ * (Ω * U) - 1‖ < 1`. -/
theorem backwardStableVec_backwardErrorMatrix_spec_of_sketchedGram {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {A : Matrix n n 𝕜} {U : Matrix n k 𝕜} {H_bar : Matrix k k 𝕜}
    {u_bar : EuclideanSpace 𝕜 n} {c_bar : k → 𝕜} {R : Matrix n k 𝕜}
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ < 1)
    (hEq : A * U = U * H_bar + Matrix.vecMulVec u_bar.ofLp (star c_bar) + R)
    (hsmall : |‖u_bar‖ - 1| + ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ < 1) :
    let u_hat := backwardStableVec U u_bar
    let E := backwardErrorMatrix U u_bar c_bar R
    ‖u_hat‖ = 1 ∧
      Uᴴ *ᵥ u_hat.ofLp = 0 ∧
      (A + E) * U = U * H_bar + Matrix.vecMulVec u_hat.ofLp (star c_bar) ∧
      ‖u_hat - u_bar‖ ≤ |‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ ∧
      ‖E‖ ≤ ‖U.pinv‖ * (‖R‖ +
        (|‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖) * ‖WithLp.toLp 2 c_bar‖) :=
  backwardStableVec_backwardErrorMatrix_spec
    (mulVec_injective_of_sketchedGram_sub_one_lt_one hGram) hEq hsmall

private lemma backwardStableVec_of_bounds {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {A : Matrix n n 𝕜} {U : Matrix n k 𝕜} {H_bar : Matrix k k 𝕜}
    {u_bar : EuclideanSpace 𝕜 n} {c_bar : k → 𝕜} {R : Matrix n k 𝕜}
    {δ₁ δ_u M_U M_pinv δ_R M_c : ℝ}
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ < 1)
    (hEq : A * U = U * H_bar + Matrix.vecMulVec u_bar.ofLp (star c_bar) + R)
    (hδ₁ : |‖u_bar‖ - 1| ≤ δ₁)
    (hδu : ‖U.pinv.toEuclideanLin u_bar‖ ≤ δ_u)
    (hMU : ‖U‖ ≤ M_U)
    (hMpinv : ‖U.pinv‖ ≤ M_pinv)
    (hδR : ‖R‖ ≤ δ_R)
    (hMc : ‖WithLp.toLp 2 c_bar‖ ≤ M_c)
    (hsmall : δ₁ + M_U * δ_u < 1) :
    ‖backwardStableVec U u_bar‖ = 1 ∧
      Uᴴ *ᵥ (backwardStableVec U u_bar).ofLp = 0 ∧
      (A + backwardErrorMatrix U u_bar c_bar R) * U =
        U * H_bar + Matrix.vecMulVec (backwardStableVec U u_bar).ofLp (star c_bar) ∧
      ‖backwardStableVec U u_bar - u_bar‖ ≤ δ₁ + 2 * M_U * δ_u ∧
      ‖backwardErrorMatrix U u_bar c_bar R‖ ≤ M_pinv * (δ_R + (δ₁ + 2 * M_U * δ_u) * M_c) := by
  have hprod : ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ ≤ M_U * δ_u :=
    mul_le_mul hMU hδu (norm_nonneg _) ((norm_nonneg _).trans hMU)
  have hsmall0 : |‖u_bar‖ - 1| + ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ < 1 := by linarith
  obtain ⟨hu_norm, hu_orth, hAE, hdiff, hE⟩ :=
    backwardStableVec_backwardErrorMatrix_spec_of_sketchedGram hGram hEq hsmall0
  have hdiff_le : |‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ ≤ δ₁ + 2 * M_U * δ_u := by
    linarith
  have hdiff_nn : 0 ≤ |‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖ := by positivity
  have hMc_nn : 0 ≤ M_c := (norm_nonneg _).trans hMc
  have hinner_le : ‖R‖ + (|‖u_bar‖ - 1| + 2 * ‖U‖ * ‖U.pinv.toEuclideanLin u_bar‖) *
        ‖WithLp.toLp 2 c_bar‖ ≤ δ_R + (δ₁ + 2 * M_U * δ_u) * M_c :=
    add_le_add hδR (mul_le_mul hdiff_le hMc (norm_nonneg _) (hdiff_nn.trans hdiff_le))
  refine ⟨hu_norm, hu_orth, hAE, hdiff.trans hdiff_le, hE.trans ?_⟩
  exact mul_le_mul hMpinv hinner_le (by positivity) ((norm_nonneg _).trans hMpinv)

private lemma nonneg_of_mul_pos_nonneg {a r : ℝ} (hr : 0 < r) (h : 0 ≤ a * r) : 0 ≤ a :=
  nonneg_of_mul_nonneg_left h hr

private lemma kappa_weighted_error_le {ε t₁ t₂ t₃ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) :
    (1 + ε) * subspaceKappa ε * t₁ + (1 + ε) * t₂ + (1 + ε) * subspaceKappa ε * t₃ ≤
      (t₁ + t₂ + t₃) * subspaceKappa ε ^ 2 := by
  have h1pε_le_κ : 1 + ε ≤ subspaceKappa ε := one_add_le_subspaceKappa hε0 hε1
  have hκ_ge : 1 ≤ subspaceKappa ε := one_le_subspaceKappa hε0 hε1
  have h1pε_le_κsq : 1 + ε ≤ subspaceKappa ε ^ 2 := by nlinarith [sq_nonneg (subspaceKappa ε)]
  have h1 : (1 + ε) * subspaceKappa ε ≤ subspaceKappa ε ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h1pε_le_κ (subspaceKappa_nonneg _)
  calc
    (1 + ε) * subspaceKappa ε * t₁ + (1 + ε) * t₂ + (1 + ε) * subspaceKappa ε * t₃
        ≤ subspaceKappa ε ^ 2 * t₁ + subspaceKappa ε ^ 2 * t₂ + subspaceKappa ε ^ 2 * t₃ :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_right h1 ht₁)
              (mul_le_mul_of_nonneg_right h1pε_le_κsq ht₂))
            (mul_le_mul_of_nonneg_right h1 ht₃)
    _ = (t₁ + t₂ + t₃) * subspaceKappa ε ^ 2 := by ring

/-! ### 2. Theorem 3.2 under stated and repaired subspace-embedding assumptions -/

/-- **Backward stability theorem under explicit norm-bound hypotheses**: given
`‖(Ω * U)ᴴ * (Ω * U) - 1‖ < 1`, `‖U‖ ≤ √(1 + ε)`, `‖U.pinv‖ ≤ 1 / √(1 - ε)`, and residual/vector
error bounds parameterized by `u_round`, yields `u_hat` and `E` satisfying `‖u_hat‖ = 1`,
`Uᴴ *ᵥ u_hat.ofLp = 0`, `(A + E) * U = U * H_bar + vecMulVec u_hat.ofLp (star c_bar)`,
`‖u_hat - u_bar‖ ≤ (C₁ + 2 * C₂ * κ_ε) * u_round`, and
`‖E‖ ≤ (C₃ + C₄ * (C₁ + 2 * C₂)) * ‖A‖ * κ_ε ^ 2 * u_round`. -/
theorem backward_stability_of_stated_assumptions {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {A : Matrix n n 𝕜} {U : Matrix n k 𝕜} {H_bar : Matrix k k 𝕜}
    {u_bar : EuclideanSpace 𝕜 n} {c_bar : k → 𝕜} {R : Matrix n k 𝕜}
    {ε u_round C₁ C₂ C₃ C₄ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ < 1)
    (hU_norm : ‖U‖ ≤ Real.sqrt (1 + ε))
    (hU_pinv : ‖U.pinv‖ ≤ 1 / Real.sqrt (1 - ε))
    (hu_norm : |‖u_bar‖ - 1| ≤ C₁ * u_round)
    (hu_orth : ‖U.pinv.toEuclideanLin u_bar‖ ≤ C₂ * u_round / Real.sqrt (1 - ε))
    (hEq : A * U = U * H_bar + Matrix.vecMulVec u_bar.ofLp (star c_bar) + R)
    (hR : ‖R‖ ≤ C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ * u_round)
    (hc : ‖WithLp.toLp 2 c_bar‖ ≤ C₄ * Real.sqrt (1 + ε) * ‖A‖)
    (hsmall : (C₁ + C₂ * subspaceKappa ε) * u_round < 1) :
    ∃ (u_hat : EuclideanSpace 𝕜 n) (E : Matrix n n 𝕜),
      ‖u_hat‖ = 1 ∧
        Uᴴ *ᵥ u_hat.ofLp = 0 ∧
        (A + E) * U = U * H_bar + Matrix.vecMulVec u_hat.ofLp (star c_bar) ∧
        ‖u_hat - u_bar‖ ≤ (C₁ + 2 * C₂ * subspaceKappa ε) * u_round ∧
        ‖E‖ ≤ (C₃ + C₄ * (C₁ + 2 * C₂)) * ‖A‖ * subspaceKappa ε ^ 2 * u_round := by
  have hs_sub_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
  have hs_add_pos : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr (by linarith)
  have hκ_ge : 1 ≤ subspaceKappa ε := one_le_subspaceKappa hε0.le hε1
  have hsmall' : C₁ * u_round + Real.sqrt (1 + ε) * (C₂ * u_round / Real.sqrt (1 - ε)) < 1 := by
    rwa [show C₁ * u_round + Real.sqrt (1 + ε) * (C₂ * u_round / Real.sqrt (1 - ε)) =
      (C₁ + C₂ * subspaceKappa ε) * u_round by rw [subspaceKappa_def]; ring]
  obtain ⟨hu_hat, hu_orth', hAE, hdiff, hE⟩ :=
    backwardStableVec_of_bounds hGram hEq hu_norm hu_orth hU_norm hU_pinv hR hc hsmall'
  refine ⟨backwardStableVec U u_bar, backwardErrorMatrix U u_bar c_bar R, hu_hat, hu_orth', hAE,
    ?_, ?_⟩
  · rwa [← show C₁ * u_round + 2 * Real.sqrt (1 + ε) * (C₂ * u_round / Real.sqrt (1 - ε)) =
      (C₁ + 2 * C₂ * subspaceKappa ε) * u_round by rw [subspaceKappa_def]; ring]
  · have hC1u_nn : 0 ≤ C₁ * u_round := (abs_nonneg _).trans hu_norm
    have hC4A_nn : 0 ≤ C₄ * ‖A‖ := nonneg_of_mul_pos_nonneg hs_add_pos
      (by linear_combination (norm_nonneg (WithLp.toLp 2 c_bar)).trans hc)
    have hprod_nn : 0 ≤ C₄ * ‖A‖ * (C₁ * u_round) := mul_nonneg hC4A_nn hC1u_nn
    have hE_eq : (1 / Real.sqrt (1 - ε)) * (C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ *
        u_round + (C₁ * u_round + 2 * Real.sqrt (1 + ε) * (C₂ * u_round / Real.sqrt (1 - ε))) *
        (C₄ * Real.sqrt (1 + ε) * ‖A‖)) =
        C₃ * ‖A‖ * subspaceKappa ε ^ 2 * u_round +
          (C₄ * ‖A‖ * (C₁ * u_round)) * subspaceKappa ε +
          2 * C₄ * C₂ * ‖A‖ * subspaceKappa ε ^ 2 * u_round := by
      rw [subspaceKappa_def]
      field_simp [hs_sub_pos.ne']
      ring
    have hκ_sq : subspaceKappa ε ≤ subspaceKappa ε ^ 2 := by nlinarith [sq_nonneg (subspaceKappa ε)]
    calc ‖backwardErrorMatrix U u_bar c_bar R‖
        ≤ C₃ * ‖A‖ * subspaceKappa ε ^ 2 * u_round +
            (C₄ * ‖A‖ * (C₁ * u_round)) * subspaceKappa ε +
            2 * C₄ * C₂ * ‖A‖ * subspaceKappa ε ^ 2 * u_round := by
          rwa [← hE_eq]
      _ ≤ C₃ * ‖A‖ * subspaceKappa ε ^ 2 * u_round +
            (C₄ * ‖A‖ * (C₁ * u_round)) * subspaceKappa ε ^ 2 +
            2 * C₄ * C₂ * ‖A‖ * subspaceKappa ε ^ 2 * u_round :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hκ_sq hprod_nn)) le_rfl
      _ = (C₃ + C₄ * (C₁ + 2 * C₂)) * ‖A‖ * subspaceKappa ε ^ 2 * u_round := by ring

/-- **End-to-end repaired subspace-embedding backward stability theorem**: replaces the swapped
individual bounds by `Ω.IsSubspaceEmbedding W ε` (`range U ≤ W`) and
`‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ` (`δ < 1`), deriving `Function.Injective U.mulVec`, `‖U‖`, and
`‖U.pinv‖` internally and establishing `O(κ_ε u)` and `O(‖A‖ κ_ε² u)` backward stability. -/
theorem backward_stability_of_subspaceEmbedding {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε δ : ℝ}
    (hΩ : Ω.IsSubspaceEmbedding W ε)
    {A : Matrix n n 𝕜} {U : Matrix n k 𝕜} {H_bar : Matrix k k 𝕜}
    {u_bar : EuclideanSpace 𝕜 n} {c_bar : k → 𝕜} {R : Matrix n k 𝕜}
    {u_round C₁ C₂ C₃ C₄ : ℝ}
    (hU_range : LinearMap.range U.toEuclideanLin ≤ W)
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ) (hδ1 : δ < 1)
    (hu_norm : |‖u_bar‖ - 1| ≤ C₁ * u_round)
    (hu_orth : ‖U.pinv.toEuclideanLin u_bar‖ ≤ C₂ * Real.sqrt (1 + ε) * u_round)
    (hEq : A * U = U * H_bar + Matrix.vecMulVec u_bar.ofLp (star c_bar) + R)
    (hR : ‖R‖ ≤ C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ * u_round)
    (hc : ‖WithLp.toLp 2 c_bar‖ ≤ C₄ * Real.sqrt (1 + ε) * ‖A‖)
    (hsmall : (C₁ + C₂ * Real.sqrt (1 + δ) * subspaceKappa ε) * u_round < 1) :
    ∃ (u_hat : EuclideanSpace 𝕜 n) (E : Matrix n n 𝕜),
      ‖u_hat‖ = 1 ∧
        Uᴴ *ᵥ u_hat.ofLp = 0 ∧
        (A + E) * U = U * H_bar + Matrix.vecMulVec u_hat.ofLp (star c_bar) ∧
        ‖u_hat - u_bar‖ ≤ (C₁ + 2 * C₂ * Real.sqrt (1 + δ) * subspaceKappa ε) * u_round ∧
        ‖E‖ ≤ ((C₃ + C₄ * (C₁ + 2 * C₂ * Real.sqrt (1 + δ))) /
          Real.sqrt (1 - δ)) * ‖A‖ * subspaceKappa ε ^ 2 * u_round := by
  have hs_sub_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr hΩ.one_sub_pos
  have hs_add_pos : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr (by linarith [hΩ.nonneg])
  have hs_1δ_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (sub_pos.mpr hδ1)
  have hsmall' : C₁ * u_round + (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) *
      (C₂ * Real.sqrt (1 + ε) * u_round) < 1 := by
    rwa [show C₁ * u_round + (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) *
      (C₂ * Real.sqrt (1 + ε) * u_round) =
      (C₁ + C₂ * Real.sqrt (1 + δ) * subspaceKappa ε) * u_round by rw [subspaceKappa_def]; ring]
  obtain ⟨hu_hat, hu_orth', hAE, hdiff, hE⟩ :=
    backwardStableVec_of_bounds (hGram.trans_lt hδ1) hEq hu_norm
      hu_orth (l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram hΩ hU_range hGram)
      (l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram hΩ hU_range hGram hδ1)
      hR hc hsmall'
  have hD : C₁ * u_round + 2 * (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) *
      (C₂ * Real.sqrt (1 + ε) * u_round) =
      (C₁ + 2 * C₂ * Real.sqrt (1 + δ) * subspaceKappa ε) * u_round := by
    rw [subspaceKappa_def]
    ring
  have hC1u_nn : 0 ≤ C₁ * u_round := (abs_nonneg _).trans hu_norm
  have hC2u_nn : 0 ≤ C₂ * u_round := nonneg_of_mul_pos_nonneg hs_add_pos
    (by linear_combination (norm_nonneg (U.pinv.toEuclideanLin u_bar)).trans hu_orth)
  have hC3A_nn : 0 ≤ C₃ * ‖A‖ * u_round := nonneg_of_mul_pos_nonneg
    (mul_pos (subspaceKappa_pos (by linarith [hΩ.nonneg]) hΩ.lt_one) hs_add_pos)
    (by linear_combination (norm_nonneg R).trans hR)
  have hC4A_nn : 0 ≤ C₄ * ‖A‖ := nonneg_of_mul_pos_nonneg hs_add_pos
    (by linear_combination (norm_nonneg (WithLp.toLp 2 c_bar)).trans hc)
  have hE_eq : (Real.sqrt (1 + ε) / Real.sqrt (1 - δ)) *
      (C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ * u_round +
        (C₁ * u_round + 2 * (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) *
          (C₂ * Real.sqrt (1 + ε) * u_round)) * (C₄ * Real.sqrt (1 + ε) * ‖A‖)) =
      ((1 + ε) * subspaceKappa ε * (C₃ * ‖A‖ * u_round) +
        (1 + ε) * (C₄ * ‖A‖ * (C₁ * u_round)) +
        (1 + ε) * subspaceKappa ε * (2 * (C₄ * ‖A‖) * (C₂ * u_round) * Real.sqrt (1 + δ))) /
          Real.sqrt (1 - δ) := by
    rw [subspaceKappa_def]
    field_simp [hs_sub_pos.ne', hs_1δ_pos.ne']
    rw [Real.sq_sqrt (by linarith [hΩ.nonneg])]
    ring
  have hnum_le := kappa_weighted_error_le hΩ.nonneg hΩ.lt_one hC3A_nn
    (mul_nonneg hC4A_nn hC1u_nn)
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC4A_nn) hC2u_nn)
      (Real.sqrt_nonneg (1 + δ)))
  refine ⟨backwardStableVec U u_bar, backwardErrorMatrix U u_bar c_bar R, hu_hat, hu_orth', hAE,
    hD ▸ hdiff, ?_⟩
  calc ‖backwardErrorMatrix U u_bar c_bar R‖
      ≤ ((1 + ε) * subspaceKappa ε * (C₃ * ‖A‖ * u_round) +
          (1 + ε) * (C₄ * ‖A‖ * (C₁ * u_round)) +
          (1 + ε) * subspaceKappa ε * (2 * (C₄ * ‖A‖) * (C₂ * u_round) * Real.sqrt (1 + δ))) /
            Real.sqrt (1 - δ) := by rwa [← hE_eq]
    _ ≤ ((C₃ * ‖A‖ * u_round + C₄ * ‖A‖ * (C₁ * u_round) +
          2 * (C₄ * ‖A‖) * (C₂ * u_round) * Real.sqrt (1 + δ)) *
            subspaceKappa ε ^ 2) / Real.sqrt (1 - δ) :=
        div_le_div_of_nonneg_right hnum_le hs_1δ_pos.le
    _ = ((C₃ + C₄ * (C₁ + 2 * C₂ * Real.sqrt (1 + δ))) /
          Real.sqrt (1 - δ)) * ‖A‖ * subspaceKappa ε ^ 2 * u_round := by ring

/-- Variant of `backward_stability_of_subspaceEmbedding` keeping the orthogonality-residual bound
`‖U.pinv.toEuclideanLin u_bar‖ ≤ C₂ * u_round / √(1 - ε)`; establishes `‖u_hat - u_bar‖ =
O(u_round / (1 - ε))` and the exact `O(‖A‖ κ_ε² u_round)` backward-error bound. -/
theorem backward_stability_of_subspaceEmbedding_assume3 {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε δ : ℝ}
    (hΩ : Ω.IsSubspaceEmbedding W ε)
    {A : Matrix n n 𝕜} {U : Matrix n k 𝕜} {H_bar : Matrix k k 𝕜}
    {u_bar : EuclideanSpace 𝕜 n} {c_bar : k → 𝕜} {R : Matrix n k 𝕜}
    {u_round C₁ C₂ C₃ C₄ : ℝ}
    (hU_range : LinearMap.range U.toEuclideanLin ≤ W)
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ) (hδ1 : δ < 1)
    (hu_norm : |‖u_bar‖ - 1| ≤ C₁ * u_round)
    (hu_orth : ‖U.pinv.toEuclideanLin u_bar‖ ≤ C₂ * u_round / Real.sqrt (1 - ε))
    (hEq : A * U = U * H_bar + Matrix.vecMulVec u_bar.ofLp (star c_bar) + R)
    (hR : ‖R‖ ≤ C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ * u_round)
    (hc : ‖WithLp.toLp 2 c_bar‖ ≤ C₄ * Real.sqrt (1 + ε) * ‖A‖)
    (hsmall : (C₁ + C₂ * Real.sqrt (1 + δ) / (1 - ε)) * u_round < 1) :
    ∃ (u_hat : EuclideanSpace 𝕜 n) (E : Matrix n n 𝕜),
      ‖u_hat‖ = 1 ∧
        Uᴴ *ᵥ u_hat.ofLp = 0 ∧
        (A + E) * U = U * H_bar + Matrix.vecMulVec u_hat.ofLp (star c_bar) ∧
        ‖u_hat - u_bar‖ ≤ (C₁ + 2 * C₂ * Real.sqrt (1 + δ) / (1 - ε)) * u_round ∧
        ‖E‖ ≤ ((C₃ + C₄ * (C₁ + 2 * C₂ * Real.sqrt (1 + δ))) /
          Real.sqrt (1 - δ)) * ‖A‖ * subspaceKappa ε ^ 2 * u_round := by
  have hs_sub_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr hΩ.one_sub_pos
  have hs_add_pos : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr (by linarith [hΩ.nonneg])
  have hs_1δ_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (sub_pos.mpr hδ1)
  have hsq_sub : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) = 1 - ε :=
    Real.mul_self_sqrt hΩ.one_sub_pos.le
  have hsmall_eq : C₁ * u_round + (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) *
      (C₂ * u_round / Real.sqrt (1 - ε)) =
      (C₁ + C₂ * Real.sqrt (1 + δ) / (1 - ε)) * u_round := by
    calc C₁ * u_round + (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) *
          (C₂ * u_round / Real.sqrt (1 - ε))
        = C₁ * u_round + C₂ * Real.sqrt (1 + δ) /
            (Real.sqrt (1 - ε) * Real.sqrt (1 - ε)) * u_round := by ring
      _ = (C₁ + C₂ * Real.sqrt (1 + δ) / (1 - ε)) * u_round := by rw [hsq_sub]; ring
  obtain ⟨hu_hat, hu_orth', hAE, hdiff, hE⟩ :=
    backwardStableVec_of_bounds (hGram.trans_lt hδ1) hEq hu_norm
      hu_orth (l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram hΩ hU_range hGram)
      (l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram hΩ hU_range hGram hδ1)
      hR hc (hsmall_eq.symm ▸ hsmall)
  have hD : C₁ * u_round + 2 * (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) *
      (C₂ * u_round / Real.sqrt (1 - ε)) =
      (C₁ + 2 * C₂ * Real.sqrt (1 + δ) / (1 - ε)) * u_round := by
    calc C₁ * u_round + 2 * (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) *
          (C₂ * u_round / Real.sqrt (1 - ε))
        = C₁ * u_round + 2 * C₂ * Real.sqrt (1 + δ) /
            (Real.sqrt (1 - ε) * Real.sqrt (1 - ε)) * u_round := by ring
      _ = (C₁ + 2 * C₂ * Real.sqrt (1 + δ) / (1 - ε)) * u_round := by rw [hsq_sub]; ring
  have hC1u_nn : 0 ≤ C₁ * u_round := (abs_nonneg _).trans hu_norm
  have hC3A_nn : 0 ≤ C₃ * ‖A‖ * u_round := nonneg_of_mul_pos_nonneg
    (mul_pos (subspaceKappa_pos (by linarith [hΩ.nonneg]) hΩ.lt_one) hs_add_pos)
    (by linear_combination (norm_nonneg R).trans hR)
  have hC4A_nn : 0 ≤ C₄ * ‖A‖ := nonneg_of_mul_pos_nonneg hs_add_pos
    (by linear_combination (norm_nonneg (WithLp.toLp 2 c_bar)).trans hc)
  have hE_eq : (Real.sqrt (1 + ε) / Real.sqrt (1 - δ)) *
      (C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ * u_round +
        (C₁ * u_round + 2 * (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) *
          (C₂ * u_round / Real.sqrt (1 - ε))) * (C₄ * Real.sqrt (1 + ε) * ‖A‖)) =
      ((1 + ε) * subspaceKappa ε * (C₃ * ‖A‖ * u_round) +
        (1 + ε) * (C₄ * ‖A‖ * (C₁ * u_round)) +
        subspaceKappa ε ^ 2 * (2 * (C₄ * ‖A‖) * (C₂ * u_round) * Real.sqrt (1 + δ))) /
          Real.sqrt (1 - δ) := by
    rw [subspaceKappa_def]
    field_simp [hs_sub_pos.ne', hs_1δ_pos.ne']
    rw [Real.sq_sqrt (by linarith [hΩ.nonneg])]
    ring
  have h12_le := kappa_weighted_error_le hΩ.nonneg hΩ.lt_one hC3A_nn
    (mul_nonneg hC4A_nn hC1u_nn) le_rfl
  refine ⟨backwardStableVec U u_bar, backwardErrorMatrix U u_bar c_bar R, hu_hat, hu_orth', hAE,
    hD ▸ hdiff, ?_⟩
  calc ‖backwardErrorMatrix U u_bar c_bar R‖
      ≤ ((1 + ε) * subspaceKappa ε * (C₃ * ‖A‖ * u_round) +
          (1 + ε) * (C₄ * ‖A‖ * (C₁ * u_round)) +
          subspaceKappa ε ^ 2 * (2 * (C₄ * ‖A‖) * (C₂ * u_round) * Real.sqrt (1 + δ))) /
            Real.sqrt (1 - δ) := by rwa [← hE_eq]
    _ ≤ ((C₃ * ‖A‖ * u_round + C₄ * ‖A‖ * (C₁ * u_round) + 0) * subspaceKappa ε ^ 2 +
          subspaceKappa ε ^ 2 * (2 * (C₄ * ‖A‖) * (C₂ * u_round) * Real.sqrt (1 + δ))) /
            Real.sqrt (1 - δ) :=
        div_le_div_of_nonneg_right
          (add_le_add (by simpa using h12_le) le_rfl) hs_1δ_pos.le
    _ = ((C₃ + C₄ * (C₁ + 2 * C₂ * Real.sqrt (1 + δ))) /
          Real.sqrt (1 - δ)) * ‖A‖ * subspaceKappa ε ^ 2 * u_round := by ring

end BackwardStability

/-! ### 3. Ritz-value similarity corollary and joint non-vacuity witness -/

section RitzSimilarityAndWitness

private lemma matrix_mul_vecMulVec {m n p R : Type*} [Fintype n] [Semiring R]
    (M : Matrix m n R) (u : n → R) (v : p → R) :
    M * Matrix.vecMulVec u v = Matrix.vecMulVec (M *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

private lemma eq_of_toEuclideanLin_single_eq {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype k] [DecidableEq k] {M N : Matrix n k 𝕜}
    (h : ∀ j : k, M.toEuclideanLin (EuclideanSpace.single j 1) =
      N.toEuclideanLin (EuclideanSpace.single j 1)) : M = N := by
  ext i j
  have hij := congrArg (fun v : EuclideanSpace 𝕜 n ↦ v.ofLp i) (h j)
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single] using hij

private lemma hasEigenvalue_conj_mulVecLin_iff {k 𝕜 : Type*} [Field 𝕜] [Fintype k] [DecidableEq k]
    {R H : Matrix k k 𝕜} (hR : IsUnit R) (μ : 𝕜) :
    Module.End.HasEigenvalue (R * H * R⁻¹).mulVecLin μ ↔
      Module.End.HasEigenvalue H.mulVecLin μ := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  constructor <;> intro hμ <;> obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector <;>
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv_eig
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := R⁻¹ *ᵥ v)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun hw0 ↦ hv_ne ?_⟩
    · change H *ᵥ (R⁻¹ *ᵥ v) = μ • (R⁻¹ *ᵥ v)
      calc H *ᵥ (R⁻¹ *ᵥ v) = (1 * (H * R⁻¹)) *ᵥ v := by rw [Matrix.one_mul, Matrix.mulVec_mulVec]
        _ = (R⁻¹ * R * (H * R⁻¹)) *ᵥ v := by rw [Matrix.nonsing_inv_mul R hdet]
        _ = (R⁻¹ * (R * H * R⁻¹)) *ᵥ v := by simp only [Matrix.mul_assoc]
        _ = R⁻¹ *ᵥ ((R * H * R⁻¹) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = R⁻¹ *ᵥ (μ • v) := by rw [hv_eig]
        _ = μ • (R⁻¹ *ᵥ v) := Matrix.mulVec_smul _ _ _
    · calc v = R *ᵥ (R⁻¹ *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hdet, Matrix.one_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := R *ᵥ v)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun hw0 ↦ hv_ne ?_⟩
    · change (R * H * R⁻¹) *ᵥ (R *ᵥ v) = μ • (R *ᵥ v)
      calc (R * H * R⁻¹) *ᵥ (R *ᵥ v) = ((R * H * R⁻¹) * R) *ᵥ v := Matrix.mulVec_mulVec _ _ _
        _ = (R * H) *ᵥ v := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R hdet, Matrix.mul_one]
        _ = R *ᵥ (H *ᵥ v) := (Matrix.mulVec_mulVec v R H).symm
        _ = R *ᵥ (μ • v) := by rw [hv_eig]
        _ = μ • (R *ᵥ v) := Matrix.mulVec_smul _ _ _
    · calc v = R⁻¹ *ᵥ (R *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hdet, Matrix.one_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]

private lemma hasEigenvalue_toEuclideanLin_iff_mulVecLin {k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype k] [DecidableEq k] (M : Matrix k k 𝕜) (μ : 𝕜) :
    Module.End.HasEigenvalue M.toEuclideanLin μ ↔ Module.End.HasEigenvalue M.mulVecLin μ := by
  constructor <;> intro hμ <;> obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector <;>
    rw [Module.End.mem_eigenspace_iff] at hv_eig
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (congrArg WithLp.ofLp hv_eig),
        fun h0 ↦ hv_ne (WithLp.ofLp_injective 2 h0)⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (WithLp.ofLp_injective 2 hv_eig),
        fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0)⟩

/-- **Ritz-value similarity corollary**: for any orthonormal basis `Q_hat : Matrix n k 𝕜` of
`LinearMap.range U.toEuclideanLin` (`Q_hatᴴ * Q_hat = 1`), any perturbed Krylov decomposition
`(A + E) * U = U * H_bar + vecMulVec u_hat.ofLp (star c_bar)` with `Uᴴ *ᵥ u_hat.ofLp = 0`
yields `U = Q_hat * (Q_hatᴴ * U)`, `IsUnit (Q_hatᴴ * U)`, `Q_hatᴴ *ᵥ u_hat.ofLp = 0`, the exact
similarity `Q_hatᴴ * (A + E) * Q_hat = (Q_hatᴴ * U) * H_bar * (Q_hatᴴ * U)⁻¹`, equal
characteristic polynomials, and identical eigenvalues (Ritz values of `A + E` on `range U`). -/
theorem ritz_similarity_of_backwardStable {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq k]
    {A E : Matrix n n 𝕜} {U Q_hat : Matrix n k 𝕜} {H_bar : Matrix k k 𝕜}
    {u_hat : EuclideanSpace 𝕜 n} {c_bar : k → 𝕜}
    (hQ_orth : Q_hatᴴ * Q_hat = 1)
    (hQ_range : LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin)
    (hAE : (A + E) * U = U * H_bar + Matrix.vecMulVec u_hat.ofLp (star c_bar))
    (hu_orth : Uᴴ *ᵥ u_hat.ofLp = 0) :
    let R_mat : Matrix k k 𝕜 := Q_hatᴴ * U
    U = Q_hat * R_mat ∧
      IsUnit R_mat ∧
      Q_hatᴴ *ᵥ u_hat.ofLp = 0 ∧
      Q_hatᴴ * (A + E) * Q_hat = R_mat * H_bar * R_mat⁻¹ ∧
      (Q_hatᴴ * (A + E) * Q_hat).charpoly = H_bar.charpoly ∧
      (∀ μ : 𝕜, Module.End.HasEigenvalue (Q_hatᴴ * (A + E) * Q_hat).toEuclideanLin μ ↔
        Module.End.HasEigenvalue H_bar.toEuclideanLin μ) ∧
      (∀ μ : 𝕜, Module.End.HasEigenvalue (Q_hatᴴ * (A + E) * Q_hat).mulVecLin μ ↔
        Module.End.HasEigenvalue H_bar.mulVecLin μ) := by
  classical
  intro R_mat
  have hU_eq : U = Q_hat * R_mat := eq_mul_conjTranspose_mul_of_range_eq hQ_orth hQ_range
  have hQ_eq_U : ∃ W : Matrix k k 𝕜, U * W = Q_hat := by
    have hcol : ∀ j : k, ∃ w : EuclideanSpace 𝕜 k,
        U.toEuclideanLin w = Q_hat.toEuclideanLin (EuclideanSpace.single j 1) := fun j ↦ by
      change Q_hat.toEuclideanLin (EuclideanSpace.single j 1) ∈ LinearMap.range U.toEuclideanLin
      rw [← hQ_range]
      exact ⟨EuclideanSpace.single j 1, rfl⟩
    choose w hw using hcol
    let W : Matrix k k 𝕜 := Matrix.of fun i j ↦ (w j).ofLp i
    refine ⟨W, eq_of_toEuclideanLin_single_eq fun j ↦ ?_⟩
    rw [toEuclideanLin_mul_apply]
    have hWj : W.toEuclideanLin (EuclideanSpace.single j 1) = w j := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [W, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
    rw [hWj, hw j]
  rcases hQ_eq_U with ⟨W, hUW⟩
  have hRW : R_mat * W = 1 := by
    rw [Matrix.mul_assoc, hUW, hQ_orth]
  have hR_unit : IsUnit R_mat := isUnit_iff_exists_inv.mpr ⟨W, hRW⟩
  have hR_det : IsUnit R_mat.det := (Matrix.isUnit_iff_isUnit_det R_mat).mp hR_unit
  have hW_inv : W = R_mat⁻¹ := by
    calc W = R_mat⁻¹ * (R_mat * W) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R_mat hR_det, Matrix.one_mul]
      _ = R_mat⁻¹ := by rw [hRW, Matrix.mul_one]
  have hQ_u_orth : Q_hatᴴ *ᵥ u_hat.ofLp = 0 := by
    rw [← hUW, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, hu_orth, Matrix.mulVec_zero]
  have hzero_vec : Matrix.vecMulVec (Q_hatᴴ *ᵥ u_hat.ofLp) (star c_bar) = 0 := by
    rw [hQ_u_orth]
    ext i j
    simp [Matrix.vecMulVec_apply]
  have hsim : Q_hatᴴ * (A + E) * Q_hat = R_mat * H_bar * R_mat⁻¹ := by
    have hmul : Q_hatᴴ * ((A + E) * U) = Q_hatᴴ * (U * H_bar +
        Matrix.vecMulVec u_hat.ofLp (star c_bar)) := congrArg (Q_hatᴴ * ·) hAE
    rw [Matrix.mul_add, matrix_mul_vecMulVec, hzero_vec, add_zero,
      ← Matrix.mul_assoc Q_hatᴴ U H_bar] at hmul
    calc Q_hatᴴ * (A + E) * Q_hat = Q_hatᴴ * (A + E) * (U * W) := by rw [hUW]
      _ = (Q_hatᴴ * ((A + E) * U)) * W := by simp only [Matrix.mul_assoc]
      _ = (R_mat * H_bar) * R_mat⁻¹ := by rw [hmul, hW_inv]
  have hchar : (Q_hatᴴ * (A + E) * Q_hat).charpoly = H_bar.charpoly := by
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul R_mat hR_det,
      Matrix.one_mul]
  refine ⟨hU_eq, hR_unit, hQ_u_orth, hsim, hchar, fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [hasEigenvalue_toEuclideanLin_iff_mulVecLin, hasEigenvalue_toEuclideanLin_iff_mulVecLin,
      hsim]
    exact hasEigenvalue_conj_mulVecLin_iff hR_unit μ
  · rw [hsim]
    exact hasEigenvalue_conj_mulVecLin_iff hR_unit μ

/-- **End-to-end Ritz-value backward stability corollary**: under the repaired subspace-embedding
hypotheses of `backward_stability_of_subspaceEmbedding`, there exist `u_hat`, `E`, and an
orthonormal basis `Q_hat` of `range U` such that `u_hat` and `E` satisfy the backward stability
bounds and `H_bar` is similar to `Q_hatᴴ * (A + E) * Q_hat` (preserving characteristic
polynomials and eigenvalues). -/
theorem backward_stability_ritz_values_of_subspaceEmbedding {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε δ : ℝ}
    (hΩ : Ω.IsSubspaceEmbedding W ε)
    {A : Matrix n n 𝕜} {U : Matrix n k 𝕜} {H_bar : Matrix k k 𝕜}
    {u_bar : EuclideanSpace 𝕜 n} {c_bar : k → 𝕜} {R : Matrix n k 𝕜}
    {u_round C₁ C₂ C₃ C₄ : ℝ}
    (hU_range : LinearMap.range U.toEuclideanLin ≤ W)
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ) (hδ1 : δ < 1)
    (hu_norm : |‖u_bar‖ - 1| ≤ C₁ * u_round)
    (hu_orth : ‖U.pinv.toEuclideanLin u_bar‖ ≤ C₂ * Real.sqrt (1 + ε) * u_round)
    (hEq : A * U = U * H_bar + Matrix.vecMulVec u_bar.ofLp (star c_bar) + R)
    (hR : ‖R‖ ≤ C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ * u_round)
    (hc : ‖WithLp.toLp 2 c_bar‖ ≤ C₄ * Real.sqrt (1 + ε) * ‖A‖)
    (hsmall : (C₁ + C₂ * Real.sqrt (1 + δ) * subspaceKappa ε) * u_round < 1) :
    ∃ (u_hat : EuclideanSpace 𝕜 n) (E : Matrix n n 𝕜) (Q_hat : Matrix n k 𝕜),
      ‖u_hat‖ = 1 ∧
        Uᴴ *ᵥ u_hat.ofLp = 0 ∧
        Q_hatᴴ * Q_hat = 1 ∧
        LinearMap.range Q_hat.toEuclideanLin = LinearMap.range U.toEuclideanLin ∧
        IsUnit (Q_hatᴴ * U) ∧
        Q_hatᴴ * (A + E) * Q_hat = (Q_hatᴴ * U) * H_bar * (Q_hatᴴ * U)⁻¹ ∧
        (Q_hatᴴ * (A + E) * Q_hat).charpoly = H_bar.charpoly ∧
        (∀ μ : 𝕜, Module.End.HasEigenvalue (Q_hatᴴ * (A + E) * Q_hat).toEuclideanLin μ ↔
          Module.End.HasEigenvalue H_bar.toEuclideanLin μ) ∧
        ‖u_hat - u_bar‖ ≤ (C₁ + 2 * C₂ * Real.sqrt (1 + δ) * subspaceKappa ε) * u_round ∧
        ‖E‖ ≤ ((C₃ + C₄ * (C₁ + 2 * C₂ * Real.sqrt (1 + δ))) /
          Real.sqrt (1 - δ)) * ‖A‖ * subspaceKappa ε ^ 2 * u_round := by
  have hU_inj := mulVec_injective_of_sketchedGram_sub_one_lt_one (hGram.trans_lt hδ1)
  obtain ⟨u_hat, E, hu_norm', hu_orth', hAE, hdiff, hE⟩ :=
    backward_stability_of_subspaceEmbedding hΩ hU_range hGram hδ1 hu_norm hu_orth hEq hR hc hsmall
  obtain ⟨Q_hat, hQ_orth, hQ_range⟩ := exists_orthonormalBasis_of_mulVec_injective hU_inj
  obtain ⟨_, hR_unit, _, hsim, hchar, heig, _⟩ :=
    ritz_similarity_of_backwardStable hQ_orth hQ_range hAE hu_orth'
  exact ⟨u_hat, E, Q_hat, hu_norm', hu_orth', hQ_orth, hQ_range, hR_unit, hsim, hchar, heig,
    hdiff, hE⟩

private lemma nonvacuity_witness_aux (s u_round : ℝ) (hs : 0 < s) (hu : u_round = 1 / 100) :
    let U : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then ((s⁻¹ : ℝ) : ℂ) else 0
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦
        if i = 2 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 1 else 0
    let H_bar : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let c_bar : Fin 2 → ℂ := ![((s⁻¹ : ℝ) : ℂ), 0]
    let u_bar : EuclideanSpace ℂ (Fin 3) :=
      EuclideanSpace.single 2 1 + ((u_round : ℝ) : ℂ) • EuclideanSpace.single 0 1
    let R : Matrix (Fin 3) (Fin 2) ℂ :=
      A * U - U * H_bar - Matrix.vecMulVec u_bar.ofLp (star c_bar)
    A ≠ 0 ∧ ‖A‖ = 1 ∧ R = -Matrix.vecMulVec
        (((u_round : ℝ) : ℂ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3)).ofLp)
        (star c_bar) ∧
      R ≠ 0 ∧ ‖WithLp.toLp 2 c_bar‖ = s⁻¹ ∧ ‖u_bar‖ ^ 2 = 1 + u_round ^ 2 ∧
      U.pinv.toEuclideanLin u_bar = ((s * u_round : ℝ) : ℂ) • EuclideanSpace.single 0 1 := by
  intro U A H_bar c_bar u_bar R
  obtain ⟨_, -, hU_pinv⟩ := scaled_partial_isometry_gram_and_pinv s hs
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 0) h
    simp [A] at h20
  have hA_norm : ‖A‖ = 1 := by
    have hAA : Aᴴ * A = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply]
    have hsq : ‖A‖ ^ 2 = 1 ^ 2 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hAA, ← Matrix.diagonal_one,
        Matrix.l2_opNorm_diagonal]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hR_eq : R = -Matrix.vecMulVec
      (((u_round : ℝ) : ℂ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3)).ofLp)
      (star c_bar) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, A, U, H_bar, u_bar, c_bar, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMulVec_apply, EuclideanSpace.single]
  have hR_ne : R ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ ↦ M 0 0) h
    rw [hR_eq] at h00
    simp only [Matrix.neg_apply, Matrix.vecMulVec_apply, Pi.smul_apply, PiLp.ofLp_single,
      smul_eq_mul, Pi.star_apply, c_bar, Matrix.cons_val_zero, RCLike.star_def,
      Complex.conj_ofReal, Matrix.zero_apply, neg_eq_zero, mul_eq_zero] at h00
    rcases h00 with h0 | h0
    · subst hu; norm_num at h0
    · exact hs.ne' (inv_eq_zero.mp (Complex.ofReal_eq_zero.mp h0))
  have hc_norm : ‖WithLp.toLp 2 c_bar‖ = s⁻¹ := by
    have hsq : ‖WithLp.toLp 2 c_bar‖ ^ 2 = (s⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [c_bar, Complex.norm_real]
    exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hs.le)).mp hsq
  have hu_sq : ‖u_bar‖ ^ 2 = 1 + u_round ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [u_bar, EuclideanSpace.single, Complex.norm_real,
      Real.norm_of_nonneg (by subst hu; norm_num : 0 ≤ u_round)]
    ring
  have hpinv_u : U.pinv.toEuclideanLin u_bar =
      ((s * u_round : ℝ) : ℂ) • EuclideanSpace.single 0 1 := by
    apply WithLp.ofLp_injective 2
    ext j
    rw [Matrix.toLpLin_apply, hU_pinv]
    fin_cases j <;> simp [u_bar, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      EuclideanSpace.single, Complex.ofReal_mul]
  exact ⟨hA_ne, hA_norm, hR_eq, hR_ne, hc_norm, hu_sq, hpinv_u⟩

/-- **Joint intended-domain non-vacuity witness**: concrete `Fin 3 × Fin 2` realization over `ℂ`
with `A ≠ 0`, `ε = 1 / 2`, `u_round = 1 / 100 > 0`, `R ≠ 0`, `‖u_bar‖ ≠ 1`, and
`U.pinv.toEuclideanLin u_bar ≠ 0` satisfying all hypotheses of
`backward_stability_of_subspaceEmbedding` simultaneously. -/
theorem backward_stability_nonvacuity_witness_fin_three :
    let ε : ℝ := 1 / 2; let δ : ℝ := 0; let u_round : ℝ := 1 / 100
    let C₁ : ℝ := 1; let C₂ : ℝ := 1; let C₃ : ℝ := 1; let C₄ : ℝ := 2
    let s : ℝ := Real.sqrt (1 - ε)
    let Ω : Matrix (Fin 3) (Fin 3) ℂ := ((s : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let U : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then ((s⁻¹ : ℝ) : ℂ) else 0
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦
        if i = 2 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 1 else 0
    let H_bar : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let c_bar : Fin 2 → ℂ := ![((s⁻¹ : ℝ) : ℂ), 0]
    let u_bar : EuclideanSpace ℂ (Fin 3) :=
      EuclideanSpace.single 2 1 + ((u_round : ℝ) : ℂ) • EuclideanSpace.single 0 1
    let R : Matrix (Fin 3) (Fin 2) ℂ :=
      A * U - U * H_bar - Matrix.vecMulVec u_bar.ofLp (star c_bar)
    A ≠ 0 ∧ 0 < ε ∧ ε < 1 ∧ 0 < u_round ∧ R ≠ 0 ∧ ‖u_bar‖ ≠ 1 ∧
      U.pinv.toEuclideanLin u_bar ≠ 0 ∧ Ω.IsSubspaceEmbedding ⊤ ε ∧
      LinearMap.range U.toEuclideanLin ≤ ⊤ ∧ ‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ ∧ δ < 1 ∧
      |‖u_bar‖ - 1| ≤ C₁ * u_round ∧
      ‖U.pinv.toEuclideanLin u_bar‖ ≤ C₂ * Real.sqrt (1 + ε) * u_round ∧
      A * U = U * H_bar + Matrix.vecMulVec u_bar.ofLp (star c_bar) + R ∧
      ‖R‖ ≤ C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ * u_round ∧
      ‖WithLp.toLp 2 c_bar‖ ≤ C₄ * Real.sqrt (1 + ε) * ‖A‖ ∧
      (C₁ + C₂ * Real.sqrt (1 + δ) * subspaceKappa ε) * u_round < 1 := by
  intro ε δ u_round C₁ C₂ C₃ C₄ s Ω U A H_bar c_bar u_bar R
  have h1ε_pos : 0 < 1 - ε := by norm_num [ε]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1ε_pos
  have hΩ : Ω.IsSubspaceEmbedding ⊤ ε :=
    isSubspaceEmbedding_scaled_one_fin_three s hs_pos.le (by norm_num [ε]) (by norm_num [ε])
      (by rw [Real.sq_sqrt h1ε_pos.le]) (by rw [Real.sq_sqrt h1ε_pos.le]; norm_num [ε])
  obtain ⟨_, hGram1, -⟩ := scaled_partial_isometry_gram_and_pinv s hs_pos
  obtain ⟨hA_ne, hA_norm, hR_eq, hR_ne, hc_norm, hu_sq, hpinv_u⟩ :=
    nonvacuity_witness_aux s u_round hs_pos rfl
  have hu_ne_1 : ‖u_bar‖ ≠ 1 := fun h ↦ by rw [h, one_pow] at hu_sq; norm_num [u_round] at hu_sq
  have hu_abs : |‖u_bar‖ - 1| ≤ C₁ * u_round := by
    have h1 : 1 ≤ ‖u_bar‖ :=
      (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by linarith [sq_nonneg u_round])
    have hu : ‖u_bar‖ ≤ 1 + u_round :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num [u_round])).mp (by rw [hu_sq]; norm_num [u_round])
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith [show C₁ * u_round = u_round by ring]
  have hpinv_ne : U.pinv.toEuclideanLin u_bar ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    rw [hpinv_u] at h0
    simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, Complex.ofReal_eq_zero, mul_eq_zero] at h0
    rcases h0 with hzero | hu0
    · rcases hzero with hs0 | hu0
      · exact hs_pos.ne' hs0
      · norm_num [u_round] at hu0
    · norm_num at hu0
  have hpinv_le : ‖U.pinv.toEuclideanLin u_bar‖ ≤ C₂ * Real.sqrt (1 + ε) * u_round := by
    have he0_2 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    rw [hpinv_u, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hs_pos.le (by norm_num [u_round])), he0_2, mul_one]
    have hs_le : s ≤ Real.sqrt (1 + ε) := Real.sqrt_le_sqrt (by norm_num [ε])
    nlinarith [show C₂ = 1 from rfl, show 0 ≤ u_round by norm_num [u_round]]
  have hR_le : ‖R‖ ≤ C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ * u_round := by
    have hR_norm : ‖R‖ ≤ u_round * s⁻¹ := by
      have hvec : ‖((u_round : ℝ) : ℂ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3))‖ =
          u_round := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num [u_round]),
          show ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3))‖ = 1 by
            simp [PiLp.norm_single], mul_one]
      have hle := l2_opNorm_vecMulVec_le
        (((u_round : ℝ) : ℂ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3))) c_bar
      rw [WithLp.ofLp_smul, hvec, hc_norm] at hle
      change ‖A * U - U * H_bar - Matrix.vecMulVec u_bar.ofLp (star c_bar)‖ ≤ u_round * s⁻¹
      rw [hR_eq, norm_neg]
      exact hle
    have hrhs : C₃ * subspaceKappa ε * Real.sqrt (1 + ε) * ‖A‖ * u_round =
        (3 / 2) * s⁻¹ * u_round := by
      rw [subspaceKappa_def, hA_norm]
      have hsq : Real.sqrt (1 + ε) * Real.sqrt (1 + ε) = 3 / 2 := by
        rw [Real.mul_self_sqrt (by norm_num [ε])]
        norm_num [ε]
      calc C₃ * (Real.sqrt (1 + ε) / Real.sqrt (1 - ε)) * Real.sqrt (1 + ε) * 1 * u_round
          = (Real.sqrt (1 + ε) * Real.sqrt (1 + ε)) * (Real.sqrt (1 - ε))⁻¹ * u_round := by
            simp only [C₃]; ring
        _ = (3 / 2) * s⁻¹ * u_round := by rw [hsq]
    rw [hrhs]
    linarith [show 0 ≤ s⁻¹ * u_round by positivity]
  have hc_le : ‖WithLp.toLp 2 c_bar‖ ≤ C₄ * Real.sqrt (1 + ε) * ‖A‖ := by
    rw [hc_norm, hA_norm]
    refine (sq_le_sq₀ (inv_nonneg.mpr hs_pos.le) (by positivity)).mp ?_
    rw [inv_pow, Real.sq_sqrt h1ε_pos.le, mul_pow, mul_pow, Real.sq_sqrt (by norm_num [ε])]
    norm_num [ε, C₄]
  have hκ_lt : subspaceKappa ε < 2 := by
    rw [subspaceKappa_def, div_lt_iff₀ hs_pos]
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num [ε]), Real.sq_sqrt h1ε_pos.le]
    norm_num [ε]
  have hsmall : (C₁ + C₂ * Real.sqrt (1 + δ) * subspaceKappa ε) * u_round < 1 := by
    rw [show Real.sqrt (1 + δ) = 1 by norm_num [δ]]
    have hle : subspaceKappa ε ≤ 2 := hκ_lt.le
    calc (C₁ + C₂ * 1 * subspaceKappa ε) * u_round ≤ (1 + 1 * 1 * 2) * (1 / 100) := by
          change (1 + 1 * 1 * subspaceKappa ε) * (1 / 100) ≤ (1 + 1 * 1 * 2) * (1 / 100); gcongr
      _ < 1 := by norm_num
  exact ⟨hA_ne, by norm_num [ε], by norm_num [ε], by norm_num [u_round], hR_ne, hu_ne_1,
    hpinv_ne, hΩ, le_top, by rw [hGram1, sub_self, norm_zero], by norm_num [δ],
    hu_abs, hpinv_le, by dsimp only [R]; abel, hR_le, hc_le, hsmall⟩

end RitzSimilarityAndWitness

end Papers.arxiv_2601_10248
