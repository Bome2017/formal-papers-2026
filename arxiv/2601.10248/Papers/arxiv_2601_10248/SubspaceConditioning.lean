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

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subspace-Embedding Conditioning and Counterexample to Equation `(3.13)` (`arXiv:2601.10248`)

This module formalizes the conditioning foundations in Subsection 3.2.2
(`\label{subsec:condition-number-oblique}`, `\eqref{eq:assume1}`, `\eqref{eq:assume2}`) of
*Restoring Similarity in Randomized Krylov Methods with Applications to Eigenvalue Problems and
Matrix Functions* (`eigenvalue.tex`):

1. **Subspace conditioning constants & rectangular condition number**: `subspaceKappa`
   ($\kappa_\varepsilon = \sqrt{1 + \varepsilon} / \sqrt{1 - \varepsilon}$) and
   `matrixCondNum` ($\kappa(U) = \|U\|_2 \|U^\dagger\|_2$).
2. **Sharp subspace-embedding conditioning bounds**: from `Ω.IsSubspaceEmbedding W ε`
   (`range U ≤ W`) and perturbed sketched-Gram conditioning `‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ`
   (`δ < 1`), two-sided sketched norm bounds, automatic injectivity of `U.mulVec` and
   left-invertibility `U.pinv * U = 1`, orthogonal projector bounds, and the sharp conditioning
   bounds `‖U‖ ≤ √(1 + δ) / √(1 - ε)`, `‖U.pinv‖ ≤ √(1 + ε) / √(1 - δ)`, and
   `matrixCondNum U ≤ subspaceKappa ε * (√(1 + δ) / √(1 - δ))`, with the `δ = 0` exact
   `Ω`-orthonormal specialization.
3. **Counterexample to the swapped individual factor bounds in `\eqref{eq:assume2}`**: proof of
   `sqrt_one_add_lt_one_div_sqrt_one_sub` ($\sqrt{1 + \varepsilon} < 1 / \sqrt{1 - \varepsilon}$
   for $0 < \varepsilon < 1$) and an explicit `Fin 3 × Fin 2` complex witness satisfying all
   standing assumptions (subspace embedding, exact `(Ω * U)ᴴ * (Ω * U) = 1`, unit orthogonal
   extension `u_bar`) while violating `‖U‖ ≤ √(1 + ε)`, alongside sharpness of the true
   pseudoinverse bound `‖U.pinv‖ ≤ √(1 + ε)`.

## Main declarations

- `Papers.arxiv_2601_10248.subspaceKappa`, `Papers.arxiv_2601_10248.matrixCondNum`.
- `Papers.arxiv_2601_10248.sketched_norm_sq_bounds_of_conjTranspose_mul_self_sub_one_le`,
  `Papers.arxiv_2601_10248.mulVec_injective_of_sketchedGram_sub_one_lt_one`,
  `Papers.arxiv_2601_10248.conjTranspose_mul_one_sub_mul_pinv`,
  `Papers.arxiv_2601_10248.pinv_mul_self_of_mulVec_injective`,
  `Papers.arxiv_2601_10248.l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram`,
  `Papers.arxiv_2601_10248.l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram`,
  `Papers.arxiv_2601_10248.matrixCondNum_le_of_isSubspaceEmbedding_of_sketchedGram`,
  `Papers.arxiv_2601_10248.l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one`,
  `Papers.arxiv_2601_10248.l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one`,
  `Papers.arxiv_2601_10248.matrixCondNum_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one`.
- `Papers.arxiv_2601_10248.sqrt_one_add_lt_one_div_sqrt_one_sub`,
  `Papers.arxiv_2601_10248.erratum_counterexample_of_eps`,
  `Papers.arxiv_2601_10248.erratum_counterexample_half`,
  `Papers.arxiv_2601_10248.erratum_dual_sharpness_of_eps`.

## Source correspondence

- `eigenvalue.tex`, Subsection
  `\label{subsec:condition-number-oblique}`, `\eqref{eq:assume1}`–`\eqref{eq:assume2}`:
  `subspaceKappa`, `matrixCondNum`,
  `l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram`,
  `l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram`,
  `matrixCondNum_le_of_isSubspaceEmbedding_of_sketchedGram`,
  `matrixCondNum_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one`,
  `erratum_counterexample_of_eps`, `erratum_dual_sharpness_of_eps`.

## Formalization Notes

- **Statement discrepancy in `\eqref{eq:assume2}` (`eigenvalue.tex:282`)**: Under the standing
  assumptions that `Ω` is an `ε`-subspace embedding (`0 < ε < 1`) for `range([U_m, u_bar])` and
  `(Ω U_m)^H (Ω U_m) = I`, the text writes
  `‖U_m‖ ≤ √(1 + ε)` and `‖U_m†‖ ≤ 1 / √(1 - ε)`. Because
  `(1 - ε) ‖U_m x‖² ≤ ‖Ω U_m x‖² ≤ (1 + ε) ‖U_m x‖²` reduces to
  `(1 - ε) ‖U_m x‖² ≤ ‖x‖² ≤ (1 + ε) ‖U_m x‖²` when `Ω U_m` has orthonormal columns, the sharp
  factor bounds are swapped: the actual consequences are `‖U_m‖ ≤ 1 / √(1 - ε)` and
  `‖U_m†‖ ≤ √(1 + ε)`. Since `√(1 + ε) < 1 / √(1 - ε)` for every `ε ∈ (0, 1)`, the second printed
  bound `‖U_m†‖ ≤ 1 / √(1 - ε)` is weaker than the true bound and still holds, whereas the first
  printed bound `‖U_m‖ ≤ √(1 + ε)` fails in general (disproved by `erratum_counterexample_of_eps`
  on `Fin 3 × Fin 2` over `ℂ`). The combined condition-number bound
  `κ(U_m) ≤ κ_ε = √(1 + ε) / √(1 - ε)` remains valid.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

namespace Papers.arxiv_2601_10248

/-! ### 1. Subspace conditioning constants and rectangular matrix condition number -/

section ConditioningConstants

/-- The subspace-embedding condition number bound `κ_ε = √(1 + ε) / √(1 - ε)`. -/
noncomputable def subspaceKappa (ε : ℝ) : ℝ :=
  Real.sqrt (1 + ε) / Real.sqrt (1 - ε)

/-- Definitional formula for `subspaceKappa`. -/
theorem subspaceKappa_def (ε : ℝ) :
    subspaceKappa ε = Real.sqrt (1 + ε) / Real.sqrt (1 - ε) := rfl

/-- At distortion `ε = 0`, `subspaceKappa 0 = 1`. -/
@[simp, grind =]
theorem subspaceKappa_zero : subspaceKappa 0 = 1 := by simp [subspaceKappa_def]

/-- `subspaceKappa ε` is always nonnegative. -/
theorem subspaceKappa_nonneg (ε : ℝ) : 0 ≤ subspaceKappa ε := by
  rw [subspaceKappa_def]; exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- For `-1 < ε < 1`, `subspaceKappa ε` is strictly positive. -/
theorem subspaceKappa_pos {ε : ℝ} (h0 : -1 < ε) (h1 : ε < 1) : 0 < subspaceKappa ε := by
  rw [subspaceKappa_def]
  exact div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))

/-- For `0 ≤ ε < 1`, `1 ≤ subspaceKappa ε`. -/
theorem one_le_subspaceKappa {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) : 1 ≤ subspaceKappa ε := by
  rw [subspaceKappa_def, one_le_div (Real.sqrt_pos.mpr (by linarith))]
  exact Real.sqrt_le_sqrt (by linarith)

/-- For `0 < ε < 1`, `1 < subspaceKappa ε`. -/
theorem one_lt_subspaceKappa {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 1 < subspaceKappa ε := by
  rw [subspaceKappa_def, one_lt_div (Real.sqrt_pos.mpr (by linarith))]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- For `0 ≤ ε < 1`, `1 + ε ≤ subspaceKappa ε`. -/
theorem one_add_le_subspaceKappa {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) : 1 + ε ≤ subspaceKappa ε := by
  rw [subspaceKappa_def, le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  have h1p : 0 ≤ 1 + ε := by linarith
  have hprod : Real.sqrt (1 + ε) * Real.sqrt (1 - ε) ≤ 1 := by
    refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_one).mp ?_
    rw [mul_pow, Real.sq_sqrt h1p, Real.sq_sqrt (by linarith), one_pow]; nlinarith [sq_nonneg ε]
  calc (1 + ε) * Real.sqrt (1 - ε)
      = (Real.sqrt (1 + ε) * Real.sqrt (1 + ε)) * Real.sqrt (1 - ε) := by
        rw [Real.mul_self_sqrt h1p]
    _ = Real.sqrt (1 + ε) * (Real.sqrt (1 + ε) * Real.sqrt (1 - ε)) := by ring
    _ ≤ Real.sqrt (1 + ε) * 1 := mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + ε) := mul_one _

/-- For `0 < ε < 1`, `√(1 + ε) < 1 / √(1 - ε)`. -/
theorem sqrt_one_add_lt_one_div_sqrt_one_sub {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Real.sqrt (1 + ε) < 1 / Real.sqrt (1 - ε) := by
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  refine (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_one).mp ?_
  rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), one_pow]
  nlinarith [sq_pos_of_pos h0]

/-- The rectangular spectral condition number `κ(U) = ‖U‖ * ‖U.pinv‖` in the `ℓ₂` operator norm. -/
noncomputable def matrixCondNum {n k 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (U : Matrix n k 𝕜) : ℝ :=
  ‖U‖ * ‖U.pinv‖

/-- Definitional formula for `matrixCondNum`. -/
theorem matrixCondNum_def {n k 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (U : Matrix n k 𝕜) :
    matrixCondNum U = ‖U‖ * ‖U.pinv‖ := rfl

/-- `matrixCondNum U` is always nonnegative. -/
theorem matrixCondNum_nonneg {n k 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (U : Matrix n k 𝕜) : 0 ≤ matrixCondNum U :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The condition number of the zero matrix is `0`. -/
@[simp, grind =]
theorem matrixCondNum_zero {n k 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] : matrixCondNum (0 : Matrix n k 𝕜) = 0 := by
  simp [matrixCondNum_def]

/-- For a full-column-rank matrix `U` with `[Nonempty k]`, `1 ≤ matrixCondNum U`. -/
theorem one_le_matrixCondNum_of_mulVec_injective {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] [Nonempty k]
    {U : Matrix n k 𝕜} (hU : Function.Injective U.mulVec) : 1 ≤ matrixCondNum U := by
  have hunit := (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U).mpr hU
  have hdet : IsUnit (Uᴴ * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hpinv : U.pinv * U = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hU, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hone : ‖(1 : Matrix k k 𝕜)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  calc (1 : ℝ) = ‖(1 : Matrix k k 𝕜)‖ := hone.symm
    _ = ‖U.pinv * U‖ := by rw [hpinv]
    _ ≤ ‖U.pinv‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
    _ = matrixCondNum U := by rw [matrixCondNum_def, mul_comm]

end ConditioningConstants

/-! ### 2. Sketched Gram bounds, orthogonal projectors, and sharp conditioning bounds -/

section SubspaceEmbeddingConditioning

private lemma l2_opNorm_le_one_of_isHermitian_isIdempotent {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {P : Matrix n n 𝕜} (hH : P.IsHermitian)
    (hId : IsIdempotentElem P) : ‖P‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖P.toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  have hinner : ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_𝕜 = ⟪x, P.toEuclideanLin x⟫_𝕜 := by
    have h1 := P.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      hH.eq, hId.eq] at h1
    exact h1
  have hre : ‖P.toEuclideanLin x‖ ^ 2 = RCLike.re ⟪x, P.toEuclideanLin x⟫_𝕜 := by
    have h := congrArg RCLike.re hinner
    simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using h
  have hsq : ‖P.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ * ‖P.toEuclideanLin x‖ :=
    hre ▸ (RCLike.re_le_norm _).trans (norm_inner_le_norm x (P.toEuclideanLin x))
  by_cases hx : ‖P.toEuclideanLin x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hpos : 0 < ‖P.toEuclideanLin x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma toEuclideanLin_mul_apply {m n p 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) (x : EuclideanSpace 𝕜 p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Two-sided squared-norm bounds on `B.toEuclideanLin x` from `‖Bᴴ * B - 1‖ ≤ δ`. -/
theorem sketched_norm_sq_bounds_of_conjTranspose_mul_self_sub_one_le {d k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype k] [DecidableEq k]
    {B : Matrix d k 𝕜} {δ : ℝ} (hGram : ‖Bᴴ * B - 1‖ ≤ δ) (x : EuclideanSpace 𝕜 k) :
    (1 - δ) * ‖x‖ ^ 2 ≤ ‖B.toEuclideanLin x‖ ^ 2 ∧
      ‖B.toEuclideanLin x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 := by
  classical
  set G : Matrix k k 𝕜 := Bᴴ * B - 1
  have hG_eq : Bᴴ * B = 1 + G := (add_sub_cancel 1 (Bᴴ * B)).symm
  have hinner : ⟪B.toEuclideanLin x, B.toEuclideanLin x⟫_𝕜 =
      ⟪x, x⟫_𝕜 + ⟪x, G.toEuclideanLin x⟫_𝕜 := by
    have hquad := B.inner_toEuclideanLin_toEuclideanLin 1 x
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      hG_eq, map_add, LinearMap.add_apply, inner_add_right] at hquad
    exact hquad
  have hre : ‖B.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 = RCLike.re ⟪x, G.toEuclideanLin x⟫_𝕜 := by
    have h := congrArg RCLike.re hinner
    simp only [inner_self_eq_norm_sq_to_K, map_add, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h
    linarith
  have habs : |RCLike.re ⟪x, G.toEuclideanLin x⟫_𝕜| ≤ δ * ‖x‖ ^ 2 := by
    calc |RCLike.re ⟪x, G.toEuclideanLin x⟫_𝕜|
        ≤ ‖⟪x, G.toEuclideanLin x⟫_𝕜‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖G.toEuclideanLin x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖G‖ * ‖x‖) := mul_le_mul_of_nonneg_left (G.l2_opNorm_mulVec x) (norm_nonneg _)
      _ = ‖G‖ * ‖x‖ ^ 2 := by ring
      _ ≤ δ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hGram (sq_nonneg _)
  rw [← hre] at habs
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- A sketched matrix `Ω * U` satisfying `‖(Ω * U)ᴴ * (Ω * U) - 1‖ < 1` forces `U.mulVec` to be
injective (full column rank of `U`). -/
theorem mulVec_injective_of_sketchedGram_sub_one_lt_one {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {U : Matrix n k 𝕜}
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ < 1) :
    Function.Injective U.mulVec := by
  classical
  refine (injective_iff_map_eq_zero U.mulVecLin).mpr fun v hv ↦ ?_
  set x : EuclideanSpace 𝕜 k := WithLp.toLp 2 v
  have hOUx : (Ω * U).toEuclideanLin x = 0 := by
    apply WithLp.ofLp_injective 2
    change (Ω * U) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec, show U *ᵥ v = 0 from hv, Matrix.mulVec_zero]
  have hlo := (sketched_norm_sq_bounds_of_conjTranspose_mul_self_sub_one_le
    (le_refl ‖(Ω * U)ᴴ * (Ω * U) - 1‖) x).1
  rw [hOUx, norm_zero, zero_pow two_ne_zero] at hlo
  have hpos : 0 < 1 - ‖(Ω * U)ᴴ * (Ω * U) - 1‖ := sub_pos.mpr hGram
  have hx0 : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlo hpos
  have hx : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx0 (sq_nonneg _)))
  exact congrArg WithLp.ofLp hx

/-- For any matrix `U`, `Uᴴ * (1 - U * U.pinv) = 0`. -/
theorem conjTranspose_mul_one_sub_mul_pinv {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq n] (U : Matrix n k 𝕜) : Uᴴ * (1 - U * U.pinv) = 0 := by
  calc Uᴴ * (1 - U * U.pinv) = Uᴴ - Uᴴ * (U * U.pinv) := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = Uᴴ - Uᴴ * (U * U.pinv)ᴴ := by rw [(Matrix.isHermitian_mul_pinv U).eq]
    _ = Uᴴ - (U * U.pinv * U)ᴴ := by rw [← Matrix.conjTranspose_mul]
    _ = 0 := by rw [Matrix.mul_pinv_mul_self, sub_self]

/-- For a full-column-rank matrix `U`, `U.pinv * U = 1`. -/
theorem pinv_mul_self_of_mulVec_injective {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq k] {U : Matrix n k 𝕜}
    (hU : Function.Injective U.mulVec) : U.pinv * U = 1 := by
  have hdet : IsUnit (Uᴴ * U).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U).mpr hU)
  rw [Matrix.pinv_eq_of_mulVec_injective hU, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Under `‖(Ω * U)ᴴ * (Ω * U) - 1‖ < 1`, `U.pinv * U = 1`. -/
theorem pinv_mul_self_of_sketchedGram_sub_one_lt_one {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq k] {Ω : Matrix d n 𝕜} {U : Matrix n k 𝕜}
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ < 1) : U.pinv * U = 1 :=
  pinv_mul_self_of_mulVec_injective (mulVec_injective_of_sketchedGram_sub_one_lt_one hGram)

/-- The range projector `U * U.pinv` is idempotent. -/
theorem isIdempotentElem_mul_pinv {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] (U : Matrix n k 𝕜) : IsIdempotentElem (U * U.pinv) :=
  (Matrix.isMoorePenroseInverse_pinv U).isInnerInverse.isIdempotentElem_mul_left

/-- The orthogonal complement projector `1 - U * U.pinv` is Hermitian. -/
theorem isHermitian_one_sub_mul_pinv {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq n] (U : Matrix n k 𝕜) :
    (1 - U * U.pinv).IsHermitian :=
  Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_pinv U)

/-- The orthogonal complement projector `1 - U * U.pinv` is idempotent. -/
theorem isIdempotentElem_one_sub_mul_pinv {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq n] (U : Matrix n k 𝕜) :
    IsIdempotentElem (1 - U * U.pinv) := by
  rw [IsIdempotentElem, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, (isIdempotentElem_mul_pinv U).eq, sub_self, sub_zero]

/-- The orthogonal projector `U * U.pinv` has `ℓ₂` operator norm at most `1`. -/
theorem l2_opNorm_mul_pinv_le_one {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq n] (U : Matrix n k 𝕜) : ‖U * U.pinv‖ ≤ 1 :=
  l2_opNorm_le_one_of_isHermitian_isIdempotent (Matrix.isHermitian_mul_pinv U)
    (isIdempotentElem_mul_pinv U)

/-- The orthogonal complement projector `1 - U * U.pinv` has `ℓ₂` operator norm at most `1`. -/
theorem l2_opNorm_one_sub_mul_pinv_le_one {n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype k] [DecidableEq n] (U : Matrix n k 𝕜) : ‖1 - U * U.pinv‖ ≤ 1 :=
  l2_opNorm_le_one_of_isHermitian_isIdempotent (isHermitian_one_sub_mul_pinv U)
    (isIdempotentElem_one_sub_mul_pinv U)

/-- Sharp operator-norm upper bound `‖U‖ ≤ √(1 + δ) / √(1 - ε)` under `ε`-subspace embedding `Ω`
and perturbed sketched Gram conditioning `‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ`. -/
theorem l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ}
    (hΩ : Ω.IsSubspaceEmbedding W ε) {U : Matrix n k 𝕜}
    (hU_range : LinearMap.range U.toEuclideanLin ≤ W) {δ : ℝ}
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ) :
    ‖U‖ ≤ Real.sqrt (1 + δ) / Real.sqrt (1 - ε) := by
  classical
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hGram
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖U.toEuclideanLin x‖ ≤ (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) * ‖x‖
  have hlo := hΩ.le_norm_sq (hU_range ⟨x, rfl⟩)
  have hhi := (sketched_norm_sq_bounds_of_conjTranspose_mul_self_sub_one_le hGram x).2
  rw [toEuclideanLin_mul_apply] at hhi
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 ≤ ((Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) * ‖x‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hΩ.one_sub_pos.le,
      div_mul_eq_mul_div, le_div_iff₀ hΩ.one_sub_pos]
    calc ‖U.toEuclideanLin x‖ ^ 2 * (1 - ε) = (1 - ε) * ‖U.toEuclideanLin x‖ ^ 2 := by ring
      _ ≤ ‖Ω.toEuclideanLin (U.toEuclideanLin x)‖ ^ 2 := hlo
      _ ≤ (1 + δ) * ‖x‖ ^ 2 := hhi
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Sharp pseudoinverse operator-norm bound `‖U.pinv‖ ≤ √(1 + ε) / √(1 - δ)` under `ε`-subspace
embedding `Ω` and perturbed sketched Gram conditioning `‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ` (`δ < 1`). -/
theorem l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ}
    (hΩ : Ω.IsSubspaceEmbedding W ε) {U : Matrix n k 𝕜}
    (hU_range : LinearMap.range U.toEuclideanLin ≤ W) {δ : ℝ}
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ) (hδ1 : δ < 1) :
    ‖U.pinv‖ ≤ Real.sqrt (1 + ε) / Real.sqrt (1 - δ) := by
  classical
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  change ‖U.pinv.toEuclideanLin y‖ ≤ (Real.sqrt (1 + ε) / Real.sqrt (1 - δ)) * ‖y‖
  set x : EuclideanSpace 𝕜 k := U.pinv.toEuclideanLin y
  set p : EuclideanSpace 𝕜 n := U.toEuclideanLin x
  set q : EuclideanSpace 𝕜 n := (1 - U * U.pinv).toEuclideanLin y
  have hp_eq : p = (U * U.pinv).toEuclideanLin y := (toEuclideanLin_mul_apply U U.pinv y).symm
  have hy_split : y = p + q := by
    rw [hp_eq, ← LinearMap.add_apply, ← map_add, add_sub_cancel, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have horth : ⟪p, q⟫_𝕜 = 0 := by
    rw [show p = U.toEuclideanLin x from rfl, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply Uᴴ (1 - U * U.pinv),
      conjTranspose_mul_one_sub_mul_pinv, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hpyth : ‖y‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [hy_split, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) p q horth,
      ← sq, ← sq]
  have hp_le_y : ‖p‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith [sq_nonneg ‖q‖]
  have hlo := (sketched_norm_sq_bounds_of_conjTranspose_mul_self_sub_one_le hGram x).1
  have hhi := hΩ.norm_sq_le (hU_range ⟨x, rfl⟩)
  rw [toEuclideanLin_mul_apply] at hlo
  have hsq : ‖x‖ ^ 2 ≤ ((Real.sqrt (1 + ε) / Real.sqrt (1 - δ)) * ‖y‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith [hΩ.nonneg]), Real.sq_sqrt h1δ_pos.le]
    have h1 : (1 - δ) * ‖x‖ ^ 2 ≤ (1 + ε) * ‖y‖ ^ 2 :=
      hlo.trans (hhi.trans (mul_le_mul_of_nonneg_left hp_le_y (by linarith [hΩ.nonneg])))
    rw [div_mul_eq_mul_div, le_div_iff₀ h1δ_pos]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Sharp rectangular condition-number bound under `ε`-subspace embedding `Ω` and perturbed sketched
Gram conditioning `‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ` (`δ < 1`):
`matrixCondNum U ≤ subspaceKappa ε * (√(1 + δ) / √(1 - δ))`. -/
theorem matrixCondNum_le_of_isSubspaceEmbedding_of_sketchedGram {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ}
    (hΩ : Ω.IsSubspaceEmbedding W ε) {U : Matrix n k 𝕜}
    (hU_range : LinearMap.range U.toEuclideanLin ≤ W) {δ : ℝ}
    (hGram : ‖(Ω * U)ᴴ * (Ω * U) - 1‖ ≤ δ) (hδ1 : δ < 1) :
    matrixCondNum U ≤ subspaceKappa ε * (Real.sqrt (1 + δ) / Real.sqrt (1 - δ)) := by
  have hU := l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram hΩ hU_range hGram
  have hpinv := l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram hΩ hU_range hGram hδ1
  rw [matrixCondNum_def, subspaceKappa_def]
  calc ‖U‖ * ‖U.pinv‖
      ≤ (Real.sqrt (1 + δ) / Real.sqrt (1 - ε)) * (Real.sqrt (1 + ε) / Real.sqrt (1 - δ)) :=
        mul_le_mul hU hpinv (norm_nonneg _) (by positivity)
    _ = (Real.sqrt (1 + ε) / Real.sqrt (1 - ε)) * (Real.sqrt (1 + δ) / Real.sqrt (1 - δ)) := by ring

/-- Exact `Ω`-orthonormal specialization (`(Ω * U)ᴴ * (Ω * U) = 1`): `U.mulVec` is injective. -/
theorem mulVec_injective_of_sketchedGram_eq_one {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq k] {Ω : Matrix d n 𝕜} {U : Matrix n k 𝕜}
    (hGram : (Ω * U)ᴴ * (Ω * U) = 1) : Function.Injective U.mulVec :=
  mulVec_injective_of_sketchedGram_sub_one_lt_one
    (by rw [hGram, sub_self, norm_zero]; exact zero_lt_one)

/-- Exact `Ω`-orthonormal specialization (`(Ω * U)ᴴ * (Ω * U) = 1`): `‖U‖ ≤ 1 / √(1 - ε)`. -/
theorem l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ}
    (hΩ : Ω.IsSubspaceEmbedding W ε) {U : Matrix n k 𝕜}
    (hU_range : LinearMap.range U.toEuclideanLin ≤ W) (hGram : (Ω * U)ᴴ * (Ω * U) = 1) :
    ‖U‖ ≤ 1 / Real.sqrt (1 - ε) := by
  simpa using l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram hΩ hU_range
    (δ := 0) (by rw [hGram, sub_self, norm_zero])

/-- Exact `Ω`-orthonormal specialization (`(Ω * U)ᴴ * (Ω * U) = 1`): `‖U.pinv‖ ≤ √(1 + ε)`. -/
theorem l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ}
    (hΩ : Ω.IsSubspaceEmbedding W ε) {U : Matrix n k 𝕜}
    (hU_range : LinearMap.range U.toEuclideanLin ≤ W) (hGram : (Ω * U)ᴴ * (Ω * U) = 1) :
    ‖U.pinv‖ ≤ Real.sqrt (1 + ε) := by
  simpa using l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram hΩ hU_range
    (δ := 0) (by rw [hGram, sub_self, norm_zero]) zero_lt_one

/-- Exact `Ω`-orthonormal specialization (`(Ω * U)ᴴ * (Ω * U) = 1`):
`matrixCondNum U ≤ subspaceKappa ε`. -/
theorem matrixCondNum_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one {d n k 𝕜 : Type*} [RCLike 𝕜]
    [Fintype d] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {Ω : Matrix d n 𝕜} {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} {ε : ℝ}
    (hΩ : Ω.IsSubspaceEmbedding W ε) {U : Matrix n k 𝕜}
    (hU_range : LinearMap.range U.toEuclideanLin ≤ W) (hGram : (Ω * U)ᴴ * (Ω * U) = 1) :
    matrixCondNum U ≤ subspaceKappa ε := by
  simpa using matrixCondNum_le_of_isSubspaceEmbedding_of_sketchedGram hΩ hU_range
    (δ := 0) (by rw [hGram, sub_self, norm_zero]) zero_lt_one

end SubspaceEmbeddingConditioning

/-! ### 3. Counterexample to the swapped individual factor bounds -/

section Counterexample

/-- Helper characterization of the scaled `Fin 3 × Fin 2` partial isometry
`U = s⁻¹ • [I₂; 0]` paired with `Ω = s • I₃` (`s > 0`): exact sketched Gram identity and explicit
Moore–Penrose pseudoinverse `U.pinv = s • [I₂, 0]`. -/
theorem scaled_partial_isometry_gram_and_pinv (s : ℝ) (hs : 0 < s) :
    let Ω : Matrix (Fin 3) (Fin 3) ℂ := ((s : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let U : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then ((s⁻¹ : ℝ) : ℂ) else 0
    (Ω * U = Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0) ∧
      (Ω * U)ᴴ * (Ω * U) = 1 ∧
      U.pinv = Matrix.of fun (j : Fin 2) (i : Fin 3) ↦
        if (j : ℕ) = (i : ℕ) then ((s : ℝ) : ℂ) else 0 := by
  intro Ω U
  have hmul : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
  have hΩU : Ω * U = Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if (i : ℕ) = (j : ℕ) then (1 : ℂ) else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ω, U, Matrix.mul_apply, Fin.sum_univ_three, hmul]
  have hGram1 : (Ω * U)ᴴ * (Ω * U) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [hΩU, Matrix.mul_apply, Fin.sum_univ_three]
  have hU_pinv : U.pinv = Matrix.of fun (j : Fin 2) (i : Fin 3) ↦
      if (j : ℕ) = (i : ℕ) then ((s : ℝ) : ℂ) else 0 := by
    symm; rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    set G : Matrix (Fin 2) (Fin 3) ℂ :=
      Matrix.of fun (j : Fin 2) (i : Fin 3) ↦ if (j : ℕ) = (i : ℕ) then ((s : ℝ) : ℂ) else 0
    have hGU : G * U = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [G, U, Matrix.mul_apply, Fin.sum_univ_three, hmul]
    have hUG : U * G = Matrix.diagonal ![(1 : ℂ), 1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [G, U, Matrix.mul_apply, Fin.sum_univ_two,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')]
    refine ⟨by rw [Matrix.mul_assoc, hGU, Matrix.mul_one], by rw [hGU, Matrix.one_mul], ?_,
      by rw [hGU]; exact Matrix.isHermitian_one⟩
    rw [hUG, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext i; fin_cases i <;> simp
  exact ⟨hΩU, hGram1, hU_pinv⟩

/-- A scaled `3 × 3` identity matrix `s • 1` is an `ε`-subspace embedding on `⊤` whenever
`1 - ε ≤ s ^ 2 ≤ 1 + ε`. -/
theorem isSubspaceEmbedding_scaled_one_fin_three (s : ℝ) (hs : 0 ≤ s)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlo : 1 - ε ≤ s ^ 2) (hhi : s ^ 2 ≤ 1 + ε) :
    (((s : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).IsSubspaceEmbedding ⊤ ε := by
  rw [Matrix.isSubspaceEmbedding_iff]
  refine ⟨hε0, hε1, fun y _ ↦ ?_⟩
  have hact : (((s : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).toEuclideanLin y =
      ((s : ℝ) : ℂ) • y := by
    apply WithLp.ofLp_injective 2
    change (((s : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ y.ofLp = ((s : ℝ) : ℂ) • y.ofLp
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hact, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs, mul_pow]
  exact ⟨mul_le_mul_of_nonneg_right hlo (sq_nonneg _),
    mul_le_mul_of_nonneg_right hhi (sq_nonneg _)⟩

/-- Concrete `Fin 3 × Fin 2` witness over `ℂ` for any `ε ∈ (0, 1)` satisfying every standing
assumption (global `ε`-subspace embedding `Ω`, exact `(Ω * U)ᴴ * (Ω * U) = 1`, unit orthogonal
vector `u_bar` with `U.pinv u_bar = 0`), while strictly violating `‖U‖ ≤ √(1 + ε)`. Also confirms
that `‖U.pinv‖ ≤ √(1 + ε) < 1 / √(1 - ε)`. -/
theorem erratum_counterexample_of_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let Ω : Matrix (Fin 3) (Fin 3) ℂ :=
      ((Real.sqrt (1 - ε) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let U : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (((Real.sqrt (1 - ε))⁻¹ : ℝ) : ℂ) else 0
    let u_bar : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
    (0 < ε ∧ ε < 1) ∧
      Ω.IsSubspaceEmbedding ⊤ ε ∧
      (Ω * U)ᴴ * (Ω * U) - 1 = 0 ∧
      ‖u_bar‖ = 1 ∧
      U.pinv.toEuclideanLin u_bar = 0 ∧
      Real.sqrt (1 + ε) < ‖U‖ ∧
      ¬ ‖U‖ ≤ Real.sqrt (1 + ε) ∧
      ‖U.pinv‖ ≤ Real.sqrt (1 + ε) ∧
      Real.sqrt (1 + ε) < 1 / Real.sqrt (1 - ε) := by
  intro Ω U u_bar
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hs_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1ε_pos
  have hΩ : Ω.IsSubspaceEmbedding ⊤ ε :=
    isSubspaceEmbedding_scaled_one_fin_three (Real.sqrt (1 - ε)) hs_pos.le hε0.le hε1
      (by rw [Real.sq_sqrt h1ε_pos.le]) (by rw [Real.sq_sqrt h1ε_pos.le]; linarith)
  obtain ⟨_, hGram1, hU_pinv⟩ := scaled_partial_isometry_gram_and_pinv (Real.sqrt (1 - ε)) hs_pos
  have hGram0 : (Ω * U)ᴴ * (Ω * U) - 1 = 0 := by rw [hGram1, sub_self]
  have hu_norm : ‖u_bar‖ = 1 := by simp [u_bar, PiLp.norm_single]
  have hu_pinv : U.pinv.toEuclideanLin u_bar = 0 := by
    apply WithLp.ofLp_injective 2; ext j; rw [Matrix.toLpLin_apply, hU_pinv]
    fin_cases j <;> simp [u_bar, Matrix.mulVec, dotProduct]
  have hU_e0 : U.toEuclideanLin (EuclideanSpace.single 0 1) =
      (((Real.sqrt (1 - ε))⁻¹ : ℝ) : ℂ) • EuclideanSpace.single 0 1 := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm_U_ge : 1 / Real.sqrt (1 - ε) ≤ ‖U‖ := by
    have hle := U.l2_opNorm_mulVec (EuclideanSpace.single 0 1)
    have he0_2 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    have he0_3 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3))‖ = 1 := by
      simp [PiLp.norm_single]
    change ‖U.toEuclideanLin (EuclideanSpace.single 0 1)‖ ≤
      ‖U‖ * ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))‖ at hle
    rw [hU_e0, he0_2, mul_one, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), he0_3, mul_one, ← one_div] at hle
    exact hle
  have hstrict := sqrt_one_add_lt_one_div_sqrt_one_sub hε0 hε1
  have hU_gt : Real.sqrt (1 + ε) < ‖U‖ := lt_of_lt_of_le hstrict hnorm_U_ge
  have hpinv_le : ‖U.pinv‖ ≤ Real.sqrt (1 + ε) :=
    l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one hΩ (fun _ _ ↦ trivial) hGram1
  exact ⟨⟨hε0, hε1⟩, hΩ, hGram0, hu_norm, hu_pinv, hU_gt, not_le.mpr hU_gt, hpinv_le, hstrict⟩

/-- Explicit specialization of `erratum_counterexample_of_eps` at `ε = 1 / 2`. -/
theorem erratum_counterexample_half :
    let ε : ℝ := 1 / 2
    let Ω : Matrix (Fin 3) (Fin 3) ℂ :=
      ((Real.sqrt (1 - ε) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let U : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (((Real.sqrt (1 - ε))⁻¹ : ℝ) : ℂ) else 0
    let u_bar : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
    Ω.IsSubspaceEmbedding ⊤ ε ∧ (Ω * U)ᴴ * (Ω * U) - 1 = 0 ∧ ‖u_bar‖ = 1 ∧
      U.pinv.toEuclideanLin u_bar = 0 ∧ Real.sqrt (1 + ε) < ‖U‖ ∧
      ¬ ‖U‖ ≤ Real.sqrt (1 + ε) ∧ ‖U.pinv‖ ≤ Real.sqrt (1 + ε) ∧
      Real.sqrt (1 + ε) < 1 / Real.sqrt (1 - ε) :=
  (erratum_counterexample_of_eps (ε := 1 / 2) (by norm_num) (by norm_num)).2

/-- Dual sharpness witness (`Ω = √(1 + ε) • 1` on `Fin 3 × Fin 2` over `ℂ`): `‖U.pinv‖` attains
the sharp upper bound `√(1 + ε)` while `‖U‖ = 1 / √(1 + ε) ≤ 1 / √(1 - ε)`. -/
theorem erratum_dual_sharpness_of_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let Ω : Matrix (Fin 3) (Fin 3) ℂ :=
      ((Real.sqrt (1 + ε) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    let U : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (((Real.sqrt (1 + ε))⁻¹ : ℝ) : ℂ) else 0
    Ω.IsSubspaceEmbedding ⊤ ε ∧ (Ω * U)ᴴ * (Ω * U) = 1 ∧
      ‖U.pinv‖ = Real.sqrt (1 + ε) ∧ ‖U‖ = 1 / Real.sqrt (1 + ε) := by
  intro Ω U
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hs_pos : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr h1ε_pos
  have hΩ : Ω.IsSubspaceEmbedding ⊤ ε :=
    isSubspaceEmbedding_scaled_one_fin_three (Real.sqrt (1 + ε)) hs_pos.le hε0.le hε1
      (by rw [Real.sq_sqrt h1ε_pos.le]; linarith) (by rw [Real.sq_sqrt h1ε_pos.le])
  obtain ⟨_, hGram1, hU_pinv⟩ := scaled_partial_isometry_gram_and_pinv (Real.sqrt (1 + ε)) hs_pos
  have hpinv_le : ‖U.pinv‖ ≤ Real.sqrt (1 + ε) :=
    l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one hΩ (fun _ _ ↦ trivial) hGram1
  have hpinv_ge : Real.sqrt (1 + ε) ≤ ‖U.pinv‖ := by
    have hle := U.pinv.l2_opNorm_mulVec (EuclideanSpace.single 0 1)
    have he0_3 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3))‖ = 1 := by
      simp [PiLp.norm_single]
    have he0_2 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    have hact : U.pinv.toEuclideanLin (EuclideanSpace.single 0 1) =
        ((Real.sqrt (1 + ε) : ℝ) : ℂ) • EuclideanSpace.single 0 1 := by
      apply WithLp.ofLp_injective 2; ext j; rw [Matrix.toLpLin_apply, hU_pinv]
      fin_cases j <;> simp [Matrix.mulVec, dotProduct]
    change ‖U.pinv.toEuclideanLin (EuclideanSpace.single 0 1)‖ ≤
      ‖U.pinv‖ * ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 3))‖ at hle
    rw [hact, he0_3, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
      he0_2, mul_one] at hle
    exact hle
  have hU_norm : ‖U‖ = 1 / Real.sqrt (1 + ε) := by
    have hinv_sq : ((Real.sqrt (1 + ε))⁻¹ : ℂ) * ((Real.sqrt (1 + ε))⁻¹ : ℂ) = ((1 + ε)⁻¹ : ℂ) := by
      norm_cast; rw [← mul_inv, Real.mul_self_sqrt h1ε_pos.le]
    have hUU : Uᴴ * U = (((1 + ε)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_three, Complex.ofReal_inv, hinv_sq]
    have hsq : ‖U‖ ^ 2 = (1 / Real.sqrt (1 + ε)) ^ 2 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hUU, ← Matrix.diagonal_one,
        ← Matrix.diagonal_smul, Matrix.l2_opNorm_diagonal]
      have hpos_inv : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr h1ε_pos.le
      have hnorm_entry : ‖(((1 + ε)⁻¹ : ℝ) : ℂ)‖ = (1 + ε)⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hpos_inv]
      have hconst : ‖(fun _ : Fin 2 ↦ (((1 + ε)⁻¹ : ℝ) : ℂ))‖ = (1 + ε)⁻¹ := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg hpos_inv).mpr fun i ↦ hnorm_entry.le) ?_
        have h0 := norm_le_pi_norm (fun _ : Fin 2 ↦ (((1 + ε)⁻¹ : ℝ) : ℂ)) 0
        rwa [hnorm_entry] at h0
      have hvec : ((((1 + ε)⁻¹ : ℝ) : ℂ) • (1 : Fin 2 → ℂ)) =
          fun _ : Fin 2 ↦ (((1 + ε)⁻¹ : ℝ) : ℂ) := by ext i; simp
      change ‖((((1 + ε)⁻¹ : ℝ) : ℂ) • (1 : Fin 2 → ℂ))‖ = (1 / Real.sqrt (1 + ε)) ^ 2
      rw [hvec, hconst, div_pow, one_pow, Real.sq_sqrt h1ε_pos.le, one_div]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact ⟨hΩ, hGram1, le_antisymm hpinv_le hpinv_ge, hU_norm⟩

end Counterexample

end Papers.arxiv_2601_10248
