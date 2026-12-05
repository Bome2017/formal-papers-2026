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

public import Papers.arxiv_2602_22084.BlockDiagonalBounds
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.Analysis.Matrix.BlockPerturbation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Hermitian Matrix Perturbation Bounds and Skew-Hermitian Tangent Inclusion

This module formalizes the Hermitian commutator perturbation bound, skew-Hermitian tangent
inclusion, and `2 × 2` block-diagonal Hermitian eigenvalue and eigenvector residual bounds from
Section 6 of Francesco Hrobat and Yuji Nakatsukasa, *Matrix Perturbation Theory in the Tangent
Space of Isospectral Matrices* (`arXiv:2602.22084`):

1. **Hermitian commutator bound and skew-Hermitian tangent inclusion**: for Hermitian `A` and
   skew-Hermitian `B` (`Bᴴ = -B`), `E = A * B - B * A` is Hermitian and every sorted eigenvalue
   satisfies `|λᵢ(A + E) - λᵢ(A)| ≤ ‖B‖ * ‖E‖`, proved via unitary conjugation by `exp (t • B)`.
   Moreover, every skew-Hermitian `E` satisfies `Re ⟪x, E x⟫ = 0` (`⟪x, E x⟫ = 0` over `ℝ`).
2. **`2 × 2` block-diagonal Hermitian eigenvalue and cubic eigenvector bounds**: using Weyl
   Lipschitz continuity of sorted eigenvalues, Rademacher's theorem (`ae_differentiableAt`),
   unit-sphere compactness at differentiability points to extract the Rayleigh-quotient derivative
   `dλ/dt = Re ⟪x, E x⟫`, and the exact off-diagonal block Rayleigh-quotient expansion, we prove
   quadratic eigenvalue bounds (`(t ^ 2 / 2) * ‖B₁ E₁ᴴ + E₁ B₁ᴴ‖ + O(t ^ 3)`) and both
   `t ^ 3, t ^ 4` and `t ^ 2, t ^ 3` cubic eigenvector residual bounds for `t ∈ [0, 1]`.

## Main declarations

- `isHermitian_commutator_of_skewHermitian`, `abs_eigenvalues₀_add_commutator_le`,
  `re_inner_skewHermitian_self`, `inner_skewSymmetric_self`: first Hermitian commutator theorem
  and skew-Hermitian / skew-symmetric tangent inclusion.
- `re_inner_offDiag_block_eq`, `abs_re_inner_offDiag_block_le`: exact Rayleigh-quotient
  decomposition and upper bound for Hermitian off-diagonal block perturbations.
- `eigenvalues₀_block_hermitian_sub_le_of_Icc`, `eigenvalues₀_block_hermitian_sub_le`,
  `norm_sub_lam1_le_of_cluster_hermitian`: block Hermitian eigenvalue perturbation bounds.
- `norm_blockResidual_hermitian_le`, `norm_blockResidual_hermitian_le_of_index`,
  `norm_blockResidual_hermitian_le_cluster`: cubic eigenvector residual and subspace projection
  bounds for block Hermitian matrices.

## Source correspondence

- Section 6.1 (`sec:hermi`), Hermitian commutator bound and skew-Hermitian tangent inclusion
  (`main.tex`, lines 898–956):
  `isHermitian_commutator_of_skewHermitian`, `abs_eigenvalues₀_add_commutator_le`,
  `re_inner_skewHermitian_self`, `inner_skewSymmetric_self`.
- Sections 6.2–6.3 (`sub:2x2herm`, `thm:blkeigen`, `thm:blkvecherm`, lines 957–1043):
  `re_inner_offDiag_block_eq`, `abs_re_inner_offDiag_block_le`,
  `eigenvalues₀_block_hermitian_sub_le_of_Icc`, `eigenvalues₀_block_hermitian_sub_le`,
  `norm_sub_lam1_le_of_cluster_hermitian`, `norm_blockResidual_hermitian_le`,
  `norm_blockResidual_hermitian_le_of_index`, `norm_blockResidual_hermitian_le_cluster`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2602_22084

/-! ### 1. Hermitian Commutator Bound and Skew-Hermitian Tangent Inclusion -/

section HermitianCommutator

private lemma hasDerivAt_add_smul_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A E : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A + s • E) E t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const E).const_add A

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- If `A` is Hermitian and `B` is skew-Hermitian (`Bᴴ = -B`), then `E = A * B - B * A` and
`A + E` are Hermitian. -/
theorem isHermitian_commutator_of_skewHermitian {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : Bᴴ = -B) :
    (A * B - B * A).IsHermitian ∧ (A + (A * B - B * A)).IsHermitian := by
  have hE : (A * B - B * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hA.eq, hB, Matrix.mul_neg, Matrix.neg_mul]; abel
  exact ⟨hE, hA.add hE⟩

/-- **First Hermitian commutator theorem**: if `A` is Hermitian, `B` is skew-Hermitian
(`Bᴴ = -B`), and `E = A * B - B * A`, then `|λᵢ(A + E) - λᵢ(A)| ≤ ‖B‖ * ‖E‖` for every sorted
eigenvalue index `i`. -/
theorem abs_eigenvalues₀_add_commutator_le [DecidableEq n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : Bᴴ = -B) (i : Fin (Fintype.card n)) :
    let E := A * B - B * A
    have hAE : (A + E).IsHermitian := (isHermitian_commutator_of_skewHermitian hA hB).2
    |hAE.eigenvalues₀ i - hA.eigenvalues₀ i| ≤ ‖B‖ * ‖E‖ := by
  intro E hAE
  let instNACG : NormedAddCommGroup (Matrix n n 𝕜) := inferInstance
  let instTS : TopologicalSpace (Matrix n n 𝕜) := instNACG.toUniformSpace.toTopologicalSpace
  let instReal : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let instRat : NormedAlgebra ℚ (Matrix n n 𝕜) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n 𝕜)
  let U : ℝ → Matrix n n 𝕜 := fun t ↦ NormedSpace.exp ((-t) • B)
  let W : ℝ → Matrix n n 𝕜 := fun t ↦ NormedSpace.exp (t • B) * (A + t • E) * U t
  have hU_star : ∀ t : ℝ, (U t)ᴴ = NormedSpace.exp (t • B) := fun t ↦ by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hB,
      smul_neg, neg_smul, neg_neg]
  have hU_unit : ∀ t : ℝ, (U t)ᴴ * U t = 1 := fun t ↦ by
    rw [hU_star t]; dsimp only [U]
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left t).smul_right (-t))]; simp
  have hU_norm : ∀ t : ℝ, ‖U t‖ ≤ 1 := fun t ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [one_mul]
    have hmul : ((U t)ᴴ).toEuclideanLin ((U t).toEuclideanLin x) = x := by
      ext j; simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      rw [Matrix.mulVec_mulVec x.ofLp ((U t)ᴴ) (U t), hU_unit t, Matrix.one_mulVec]
    have hinner : ⟪(U t).toEuclideanLin x, (U t).toEuclideanLin x⟫_𝕜 = ⟪x, x⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul]
    exact (by simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using
      congrArg RCLike.re hinner : ‖(U t).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2).le
  have hexp_norm : ∀ t : ℝ, ‖NormedSpace.exp (t • B)‖ ≤ 1 := fun t ↦ by
    simpa only [U, neg_neg] using hU_norm (-t)
  have hW_herm : ∀ t : ℝ, (W t).IsHermitian := fun t ↦ by
    have hAtE : (A + t • E).IsHermitian := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact hA.add (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
          (isHermitian_commutator_of_skewHermitian hA hB).1.eq])
    simpa only [hU_star t] using Matrix.isHermitian_conjTranspose_mul_mul (U t) hAtE
  have hW0 : W 0 = A := by simp [W, U]
  have hW1_eig : (hW_herm 1).eigenvalues₀ i = hAE.eigenvalues₀ i := by
    rw [Matrix.IsHermitian.eigenvalues₀_congr
      (by simp [W, hU_star 1] : W 1 = (U 1)ᴴ * (A + E) * U 1)
      (hW_herm 1) (Matrix.isHermitian_conjTranspose_mul_mul (U 1) hAE)]
    exact hAE.eigenvalues₀_conjTranspose_mul_mul_of_unitary (hU_unit 1) i
  have hW_deriv : ∀ t : ℝ,
      @HasDerivAt ℝ _ (Matrix n n 𝕜) _ _ instTS _
        W (t • (NormedSpace.exp (t • B) * (B * E - E * B) * U t)) t := fun t ↦ by
    have h1 := hasDerivAt_exp_smul_const B t
    have h2 : @HasDerivAt ℝ _ (Matrix n n 𝕜) _ _ instTS _ (fun s : ℝ ↦ A + s • E) E t := by
      convert @hasDerivAt_add_smul_const (Matrix n n 𝕜) instNACG instReal.toNormedSpace A E t
    have h3 : @HasDerivAt ℝ _ (Matrix n n 𝕜) _ _ instTS _ U ((-B) * U t) t := by
      simpa only [U, smul_neg, neg_smul] using hasDerivAt_exp_smul_const' (-B) t
    convert (h1.mul h2).mul h3 using 1
    have hcommB : B * (A + t • E) + E - (A + t • E) * B = t • (B * E - E * B) := by
      calc B * (A + t • E) + E - (A + t • E) * B
          = (B * A + E - A * B) + (t • (B * E) - t • (E * B)) := by
            rw [Matrix.mul_add, Matrix.add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            abel
        _ = t • (B * E - E * B) := by simp [E, smul_sub]
    rw [Pi.mul_apply,
      show ((NormedSpace.exp (t • B) * B) * (A + t • E) + NormedSpace.exp (t • B) * E) * U t +
          NormedSpace.exp (t • B) * (A + t • E) * ((-B) * U t) =
        NormedSpace.exp (t • B) * (B * (A + t • E) + E - (A + t • E) * B) * U t from by
      simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc], hcommB, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hcont : @Continuous ℝ (Matrix n n 𝕜) _ instTS
      (fun t : ℝ ↦ t • (NormedSpace.exp (t • B) * (B * E - E * B) * U t)) :=
    continuous_id.smul
      (((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
        continuous_const).mul
        (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)))
  have hW_int : ∫ t in (0 : ℝ)..1,
      t • (NormedSpace.exp (t • B) * (B * E - E * B) * U t) = W 1 - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW_deriv t)
      (Continuous.intervalIntegrable hcont 0 1)
  have hW1_sub : ‖W 1 - A‖ ≤ ‖B‖ * ‖E‖ := by
    rw [← hW0, ← hW_int]
    have hnorm_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖t • (NormedSpace.exp (t • B) * (B * E - E * B) * U t)‖ ≤ (2 * ‖B‖ * ‖E‖) * t :=
      fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hmul_norm : ‖NormedSpace.exp (t • B) * (B * E - E * B) * U t‖ ≤ 2 * (‖B‖ * ‖E‖) :=
        calc ‖NormedSpace.exp (t • B) * (B * E - E * B) * U t‖
            ≤ ‖NormedSpace.exp (t • B)‖ * ‖B * E - E * B‖ * ‖U t‖ :=
              (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * (2 * (‖B‖ * ‖E‖)) * 1 :=
              mul_le_mul (mul_le_mul (hexp_norm t) ((norm_sub_le _ _).trans
                ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring)))
                (norm_nonneg _) zero_le_one) (hU_norm t) (norm_nonneg _) (by positivity)
          _ = 2 * (‖B‖ * ‖E‖) := by ring
      exact (mul_le_mul_of_nonneg_left hmul_norm ht.1).trans_eq (by ring)
    calc ‖∫ t in (0 : ℝ)..1, t • (NormedSpace.exp (t • B) * (B * E - E * B) * U t)‖
        ≤ ∫ t in (0 : ℝ)..1, (2 * ‖B‖ * ‖E‖) * t := intervalIntegral.norm_integral_le_of_norm_le
          zero_le_one (Filter.Eventually.of_forall fun t ht ↦ hnorm_bd t ⟨ht.1.le, ht.2⟩)
          (Continuous.intervalIntegrable (continuous_const.mul continuous_id) 0 1)
      _ = ‖B‖ * ‖E‖ := by rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
  have hweyl := (hW_herm 1).abs_eigenvalues₀_sub_le_norm hA i
  rw [hW1_eig] at hweyl; exact hweyl.trans hW1_sub

/-- **Skew-Hermitian tangent inclusion (complex/RCLike)**: if `Eᴴ = -E`, then
`RCLike.re ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 = 0` for every `x : EuclideanSpace 𝕜 n`. -/
theorem re_inner_skewHermitian_self {E : Matrix n n 𝕜} (hE : Eᴴ = -E) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 = 0 := by
  classical
  have hconj : star ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 = -⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 := by
    change star ⟪x, E.toEuclideanLin x⟫_𝕜 = -⟪x, E.toEuclideanLin x⟫_𝕜
    calc star ⟪x, E.toEuclideanLin x⟫_𝕜 = ⟪E.toEuclideanLin x, x⟫_𝕜 := inner_conj_symm _ _
      _ = ⟪x, Eᴴ.toEuclideanLin x⟫_𝕜 := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = -⟪x, E.toEuclideanLin x⟫_𝕜 := by rw [hE, map_neg, LinearMap.neg_apply, inner_neg_right]
  have hre : RCLike.re (star ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜) =
      -RCLike.re ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 := by rw [hconj, map_neg]
  rw [RCLike.star_def, RCLike.conj_re] at hre; linarith

/-- **Skew-symmetric tangent inclusion (real)**: if `Eᵀ = -E`, then
`⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_ℝ = 0` for every `x : EuclideanSpace ℝ n`. -/
theorem inner_skewSymmetric_self {E : Matrix n n ℝ} (hE : Eᵀ = -E) (x : EuclideanSpace ℝ n) :
    ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_ℝ = 0 := by
  simpa only [RCLike.re_to_real] using re_inner_skewHermitian_self
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hE) x

end HermitianCommutator

/-! ### 2. `2 × 2` Block-Diagonal Hermitian Eigenvalue and Eigenvector Bounds -/

section BlockHermitian

variable {𝕜 m p : Type*} [RCLike 𝕜]

private lemma isHermitian_smul_real {n : Type*} {A : Matrix n n 𝕜} (hA : A.IsHermitian) (t : ℝ) :
    ((t : 𝕜) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, hA.eq]

private lemma isHermitian_scalar_one [DecidableEq m] (lam1 : ℝ) :
    ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma isHermitian_blockDiag [DecidableEq m] [DecidableEq p] (lam1 : ℝ) (d2 : p → ℝ) :
    (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜))).IsHermitian :=
  (isHermitian_scalar_one (m := m) (𝕜 := 𝕜) lam1).fromBlocks_zero
    (Matrix.isHermitian_diagonal_ofReal (𝕜 := 𝕜) d2)

private lemma isHermitian_blockPerturb [DecidableEq m] [DecidableEq p]
    (lam1 : ℝ) (d2 : p → ℝ) (E₁ : Matrix m p 𝕜) (t : ℝ) :
    (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜)) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₁ᴴ 0).IsHermitian :=
  (isHermitian_blockDiag lam1 d2).add
    (isHermitian_smul_real (Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl
      Matrix.isHermitian_zero) t)

variable [Fintype m] [Fintype p]

private lemma sylvester_bot_of_top [DecidableEq m] [DecidableEq p]
    (lam1 : ℝ) (d2 : p → ℝ) {E₁ B₁ : Matrix m p 𝕜}
    (hB₁ : E₁ = ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) * B₁ -
      B₁ * Matrix.diagonal (fun j ↦ (d2 j : 𝕜))) :
    E₁ᴴ = Matrix.diagonal (fun j ↦ (d2 j : 𝕜)) * (-B₁ᴴ) -
      (-B₁ᴴ) * ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) := by
  rw [hB₁, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_scalar_one lam1).eq, (Matrix.isHermitian_diagonal_ofReal d2).eq,
    Matrix.mul_neg, Matrix.neg_mul]; abel

/-- Exact Rayleigh-quotient decomposition for a Hermitian off-diagonal block matrix
`E = fromBlocks 0 E₁ E₁ᴴ 0`:
`Re ⟪x, E x⟫ = t * Re ⟪x_top, (B₁ E₁ᴴ + E₁ B₁ᴴ) x_top⟫ + 2 * Re ⟪x_top, E₁ r⟫`
where `r = blockResidual (-B₁ᴴ) (t : 𝕜) x`. -/
theorem re_inner_offDiag_block_eq (E₁ B₁ : Matrix m p 𝕜) (t : ℝ)
    (x : EuclideanSpace 𝕜 (m ⊕ p)) :
    let E := Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₁ᴴ 0
    let r := blockResidual (-B₁ᴴ) (t : 𝕜) x
    RCLike.re ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 =
      t * RCLike.re ⟪topPart x, WithLp.toLp 2 ((B₁ * E₁ᴴ + E₁ * B₁ᴴ) *ᵥ (topPart x).ofLp)⟫_𝕜 +
        2 * RCLike.re ⟪topPart x, WithLp.toLp 2 (E₁ *ᵥ r.ofLp)⟫_𝕜 := by
  classical
  intro E r
  have hsplit : ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 =
      ⟪topPart x, WithLp.toLp 2 (E₁ *ᵥ (botPart x).ofLp)⟫_𝕜 +
        ⟪botPart x, WithLp.toLp 2 (E₁ᴴ *ᵥ (topPart x).ofLp)⟫_𝕜 := by
    rw [show WithLp.toLp 2 (E *ᵥ x.ofLp) =
        WithLp.toLp 2 (Sum.elim (E₁ *ᵥ (botPart x).ofLp) (E₁ᴴ *ᵥ (topPart x).ofLp)) from by
      have htop : (topPart x).ofLp = fun i ↦ x (Sum.inl i) := funext (topPart_apply x)
      have hbot : (botPart x).ofLp = fun j ↦ x (Sum.inr j) := funext (botPart_apply x)
      ext (i | j) <;> simp [E, Matrix.fromBlocks_mulVec, htop, hbot, Function.comp_def]]
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      topPart_apply, botPart_apply]
  have hconj : ⟪botPart x, WithLp.toLp 2 (E₁ᴴ *ᵥ (topPart x).ofLp)⟫_𝕜 =
      star ⟪topPart x, WithLp.toLp 2 (E₁ *ᵥ (botPart x).ofLp)⟫_𝕜 := by
    change ⟪botPart x, E₁ᴴ.toEuclideanLin (topPart x)⟫_𝕜 =
      star ⟪topPart x, E₁.toEuclideanLin (botPart x)⟫_𝕜
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    exact (inner_conj_symm _ _).symm
  have hre2 : RCLike.re ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 =
      2 * RCLike.re ⟪topPart x, WithLp.toLp 2 (E₁ *ᵥ (botPart x).ofLp)⟫_𝕜 := by
    rw [hsplit, hconj, map_add, RCLike.star_def, RCLike.conj_re]; ring
  have hE₁_bot : WithLp.toLp 2 (E₁ *ᵥ (botPart x).ofLp) =
      WithLp.toLp 2 (E₁ *ᵥ r.ofLp) +
        (t : 𝕜) • WithLp.toLp 2 ((E₁ * B₁ᴴ) *ᵥ (topPart x).ofLp) := by
    ext i; rw [show (botPart x).ofLp = r.ofLp + (t : 𝕜) • (B₁ᴴ *ᵥ (topPart x).ofLp) from by
      ext j; simp only [r, blockResidual_apply, botPart_apply, Matrix.neg_mulVec, Pi.neg_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]; simp
  have hsymm : RCLike.re ⟪topPart x, WithLp.toLp 2 ((B₁ * E₁ᴴ) *ᵥ (topPart x).ofLp)⟫_𝕜 =
      RCLike.re ⟪topPart x, WithLp.toLp 2 ((E₁ * B₁ᴴ) *ᵥ (topPart x).ofLp)⟫_𝕜 := by
    have hadj : ⟪topPart x, (B₁ * E₁ᴴ).toEuclideanLin (topPart x)⟫_𝕜 =
        star ⟪topPart x, (E₁ * B₁ᴴ).toEuclideanLin (topPart x)⟫_𝕜 := by
      rw [show (B₁ * E₁ᴴ) = (E₁ * B₁ᴴ)ᴴ by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose],
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      exact (inner_conj_symm _ _).symm
    simpa only [RCLike.star_def, RCLike.conj_re, Matrix.toLpLin_apply] using
      congrArg RCLike.re hadj
  rw [hre2, hE₁_bot, inner_add_right, inner_smul_right, map_add, RCLike.re_ofReal_mul,
    show WithLp.toLp 2 ((B₁ * E₁ᴴ + E₁ * B₁ᴴ) *ᵥ (topPart x).ofLp) =
      WithLp.toLp 2 ((B₁ * E₁ᴴ) *ᵥ (topPart x).ofLp) +
        WithLp.toLp 2 ((E₁ * B₁ᴴ) *ᵥ (topPart x).ofLp) from by
      ext i; rw [Matrix.add_mulVec]; simp,
    inner_add_right, map_add, hsymm]; ring

variable [DecidableEq m] [DecidableEq p]

/-- Upper bound on `|Re ⟪x, E x⟫|` for a unit vector `x` (`‖x‖ = 1`) and `0 ≤ t`:
`|Re ⟪x, E x⟫| ≤ t * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ + 2 * ‖E₁‖ * ‖blockResidual (-B₁ᴴ) (t : 𝕜) x‖`. -/
theorem abs_re_inner_offDiag_block_le (E₁ B₁ : Matrix m p 𝕜) {t : ℝ} (ht : 0 ≤ t)
    {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1) :
    let E := Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₁ᴴ 0
    let r := blockResidual (-B₁ᴴ) (t : 𝕜) x
    |RCLike.re ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜| ≤
      t * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ + 2 * ‖E₁‖ * ‖r‖ := by
  intro E r; rw [re_inner_offDiag_block_eq E₁ B₁ t x]
  have hxtop : ‖topPart x‖ ≤ 1 := hx1 ▸ norm_topPart_le x
  have h1 : |RCLike.re ⟪topPart x, WithLp.toLp 2 ((B₁ * E₁ᴴ + E₁ * B₁ᴴ) *ᵥ (topPart x).ofLp)⟫_𝕜| ≤
      ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ :=
    (RCLike.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
      simpa using mul_le_mul hxtop ((B₁ * E₁ᴴ + E₁ * B₁ᴴ).l2_opNorm_mulVec (topPart x) |>.trans
        (mul_le_mul_of_nonneg_left hxtop (norm_nonneg _))) (norm_nonneg _) zero_le_one
  have h2 : |RCLike.re ⟪topPart x, WithLp.toLp 2 (E₁ *ᵥ r.ofLp)⟫_𝕜| ≤ ‖E₁‖ * ‖r‖ :=
    (RCLike.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
      simpa using mul_le_mul hxtop (E₁.l2_opNorm_mulVec r) (norm_nonneg _) zero_le_one
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ht, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  nlinarith

private lemma deriv_eigenvalues₀_eq_re_inner_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {A E : Matrix n n 𝕜} (hA : A.IsHermitian) (hE : E.IsHermitian) (k : Fin (Fintype.card n))
    {t₀ : ℝ}
    (hf : DifferentiableAt ℝ
      (fun t : ℝ ↦ (hA.add (isHermitian_smul_real hE t)).eigenvalues₀ k) t₀) :
    ∃ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 ∧
      (A + (t₀ : 𝕜) • E) *ᵥ x.ofLp =
        ((hA.add (isHermitian_smul_real hE t₀)).eigenvalues₀ k : 𝕜) • x.ofLp ∧
      deriv (fun t : ℝ ↦ (hA.add (isHermitian_smul_real hE t)).eigenvalues₀ k) t₀ =
        RCLike.re ⟪x, WithLp.toLp 2 (E *ᵥ x.ofLp)⟫_𝕜 := by
  let hM : ∀ t : ℝ, (A + (t : 𝕜) • E).IsHermitian := fun t ↦ hA.add (isHermitian_smul_real hE t)
  let f : ℝ → ℝ := fun t ↦ (hM t).eigenvalues₀ k; have hf' : DifferentiableAt ℝ f t₀ := hf
  let eN := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let s : ℕ → ℝ := fun j ↦ t₀ + 1 / ((j : ℝ) + 1)
  let y : ℕ → EuclideanSpace 𝕜 n := fun j ↦ (hM (s j)).eigenvectorBasis (eN k)
  obtain ⟨x, hx_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace 𝕜 n) 1).tendsto_subseq (fun j ↦ by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (hM (s j)).eigenvectorBasis.norm_eq_one (eN k))
  have hx1 : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx_mem
  have hs_lim : Filter.Tendsto (s ∘ φ) Filter.atTop (𝓝 t₀) := by
    simpa only [s, Function.comp_def, add_zero] using (tendsto_const_nhds (x := t₀)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hy_eig : ∀ j, (A + (s j : 𝕜) • E) *ᵥ (y j).ofLp = (f (s j) : 𝕜) • (y j).ofLp := fun j ↦ by
    have hmv := (hM (s j)).mulVec_eigenvectorBasis (eN k)
    dsimp only [eN] at hmv; rw [(hM (s j)).eigenvalues_apply_equivOfCardEq k] at hmv
    simpa only [y, f, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hmv
  have hf_cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t ↦
      Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨ε / (‖E‖ + 1), div_pos hε (by positivity), ?_⟩
    intro u hu; rw [Real.dist_eq] at hu ⊢
    have hweyl := (hM u).abs_eigenvalues₀_sub_le_norm (hM t) k
    have hdiff : (A + (u : 𝕜) • E) - (A + (t : 𝕜) • E) = ((u - t : ℝ) : 𝕜) • E := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        RCLike.ofReal_sub]; ring
    rw [hdiff, norm_smul, RCLike.norm_ofReal] at hweyl
    exact hweyl.trans_lt ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity)).mp hu))
  have hx_eig : (A + (t₀ : 𝕜) • E) *ᵥ x.ofLp = (f t₀ : 𝕜) • x.ofLp := by
    let cA := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := n) A
    let cE := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := n) E
    have hlim_op : Filter.Tendsto (fun j ↦ cA (y (φ j)) + (s (φ j) : 𝕜) • cE (y (φ j)))
        Filter.atTop (𝓝 (cA x + (t₀ : 𝕜) • cE x)) := ((cA.continuous.tendsto x).comp hφ_lim).add
      ((RCLike.continuous_ofReal.continuousAt.tendsto.comp hs_lim).smul
        ((cE.continuous.tendsto x).comp hφ_lim))
    have h_rhs : Filter.Tendsto (fun j ↦ (f (s (φ j)) : 𝕜) • y (φ j))
        Filter.atTop (𝓝 ((f t₀ : 𝕜) • x)) := (RCLike.continuous_ofReal.continuousAt.tendsto.comp
      (hf_cont.continuousAt.tendsto.comp hs_lim)).smul hφ_lim
    rw [show (fun j ↦ cA (y (φ j)) + (s (φ j) : 𝕜) • cE (y (φ j))) =
        (fun j ↦ (f (s (φ j)) : 𝕜) • y (φ j)) from funext fun j ↦ by
      ext i; dsimp only [cA, cE]
      simp only [Matrix.toEuclideanCLM_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
        Matrix.toLpLin_apply, ← Matrix.smul_mulVec, ← Matrix.add_mulVec]
      exact congrFun (hy_eig (φ j)) i] at hlim_op
    have hlim_eq := tendsto_nhds_unique hlim_op h_rhs
    ext i; have hi := congrFun (congrArg WithLp.ofLp hlim_eq) i; dsimp only [cA, cE] at hi
    simp only [Matrix.toEuclideanCLM_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Matrix.toLpLin_apply, ← Matrix.smul_mulVec, ← Matrix.add_mulVec] at hi; exact hi
  refine ⟨x, hx1, hx_eig, ?_⟩
  have hslope_eq : ∀ j : ℕ,
      (((f (s (φ j)) - f t₀) / (s (φ j) - t₀) : ℝ) : 𝕜) * ⟪x, y (φ j)⟫_𝕜 =
        ⟪x, WithLp.toLp 2 (E *ᵥ (y (φ j)).ofLp)⟫_𝕜 := fun j ↦ by
    have hdt : s (φ j) - t₀ ≠ 0 := by
      simp only [s, add_sub_cancel_left, one_div, ne_eq, inv_eq_zero]; positivity
    have hinner1 : (f (s (φ j)) : 𝕜) * ⟪x, y (φ j)⟫_𝕜 =
        ⟪x, WithLp.toLp 2 ((A + (s (φ j) : 𝕜) • E) *ᵥ (y (φ j)).ofLp)⟫_𝕜 := by
      rw [show WithLp.toLp 2 ((A + (s (φ j) : 𝕜) • E) *ᵥ (y (φ j)).ofLp) =
        (f (s (φ j)) : 𝕜) • y (φ j) from by ext i; exact congrFun (hy_eig (φ j)) i,
        inner_smul_right]
    have hinner2 : ⟪x, WithLp.toLp 2 ((A + (s (φ j) : 𝕜) • E) *ᵥ (y (φ j)).ofLp)⟫_𝕜 =
        (f t₀ : 𝕜) * ⟪x, y (φ j)⟫_𝕜 +
          ((s (φ j) - t₀ : ℝ) : 𝕜) * ⟪x, WithLp.toLp 2 (E *ᵥ (y (φ j)).ofLp)⟫_𝕜 := by
      have hadj : ⟪x, (A + (t₀ : 𝕜) • E).toEuclideanLin (y (φ j))⟫_𝕜 =
          (f t₀ : 𝕜) * ⟪x, y (φ j)⟫_𝕜 := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          (hM t₀).eq, show (A + (t₀ : 𝕜) • E).toEuclideanLin x = (f t₀ : 𝕜) • x from by
            ext i; exact congrFun hx_eig i, inner_smul_left, RCLike.conj_ofReal]
      rw [show WithLp.toLp 2 ((A + (s (φ j) : 𝕜) • E) *ᵥ (y (φ j)).ofLp) =
          (A + (t₀ : 𝕜) • E).toEuclideanLin (y (φ j)) +
            ((s (φ j) - t₀ : ℝ) : 𝕜) • WithLp.toLp 2 (E *ᵥ (y (φ j)).ofLp) from by
        ext i; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, WithLp.ofLp_add, Matrix.toLpLin_apply, WithLp.ofLp_smul,
          RCLike.ofReal_sub]; ring, inner_add_right, hadj, inner_smul_right]
    rw [RCLike.ofReal_div, div_mul_eq_mul_div,
      show ((f (s (φ j)) - f t₀ : ℝ) : 𝕜) * ⟪x, y (φ j)⟫_𝕜 =
        ((s (φ j) - t₀ : ℝ) : 𝕜) * ⟪x, WithLp.toLp 2 (E *ᵥ (y (φ j)).ofLp)⟫_𝕜 from by
      rw [RCLike.ofReal_sub, sub_mul, hinner1, hinner2, add_sub_cancel_left],
      mul_div_cancel_left₀ _ (RCLike.ofReal_ne_zero.mpr hdt)]
  have hslope_lim : Filter.Tendsto
      (fun j ↦ (f (s (φ j)) - f t₀) / (s (φ j) - t₀)) Filter.atTop (𝓝 (deriv f t₀)) := by
    simpa only [slope_def_field, Function.comp_def] using
      (hasDerivAt_iff_tendsto_slope.mp hf'.hasDerivAt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
          (Filter.Eventually.of_forall fun j ↦ by
            simp only [Function.comp_apply, Set.mem_compl_iff, Set.mem_singleton_iff, s,
              add_eq_left, one_div, inv_eq_zero]; positivity))
  have hinner_tendsto : ∀ {g : ℕ → EuclideanSpace 𝕜 n} {y₀ : EuclideanSpace 𝕜 n},
      Filter.Tendsto g Filter.atTop (𝓝 y₀) →
        Filter.Tendsto (fun j ↦ ⟪x, g j⟫_𝕜) Filter.atTop (𝓝 ⟪x, y₀⟫_𝕜) := fun hg ↦
    ((@continuous_inner 𝕜 (EuclideanSpace 𝕜 n) _ _ _).tendsto (x, _)).comp
      (tendsto_const_nhds.prodMk_nhds hg)
  have hlhs_lim := (RCLike.continuous_ofReal.continuousAt.tendsto.comp hslope_lim).mul
    (hinner_tendsto hφ_lim)
  have hrhs_lim := hinner_tendsto
    ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := n) E).continuous.continuousAt.tendsto.comp hφ_lim)
  dsimp only [y] at hslope_eq; simp only [Function.comp_apply, hslope_eq] at hlhs_lim
  have heq_lim := tendsto_nhds_unique hlhs_lim hrhs_lim
  rw [show ⟪x, x⟫_𝕜 = 1 by rw [inner_self_eq_norm_sq_to_K, hx1]; norm_num, mul_one] at heq_lim
  simpa only [RCLike.ofReal_re, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply] using
    congrArg RCLike.re heq_lim

private lemma exists_eigenvalues₀_eq_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {μ : 𝕜} {x : EuclideanSpace 𝕜 n}
    (hx1 : ‖x‖ = 1) (hx : A *ᵥ x.ofLp = μ • x.ofLp) :
    ∃ k : Fin (Fintype.card n), μ = (hA.eigenvalues₀ k : 𝕜) := by
  let U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  let y : n → 𝕜 := (star U) *ᵥ x.ofLp
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hx0 : x.ofLp = 0 := by
      calc x.ofLp = (U * star U) *ᵥ x.ofLp := by simp [U]
        _ = U *ᵥ y := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by simp [hy0]
    have : ‖x‖ = 0 := by rw [show x = 0 from WithLp.ofLp_injective 2 hx0, norm_zero]
    linarith
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy_ne
  have hdiag : (star U) * A * U = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hy_eig : μ * y j = (hA.eigenvalues j : 𝕜) * y j := by
    have h1 : ((star U) *ᵥ (A *ᵥ x.ofLp)) j = μ * y j := by rw [hx, Matrix.mulVec_smul]; simp [y]
    have h2 : ((star U) *ᵥ (A *ᵥ x.ofLp)) j = (hA.eigenvalues j : 𝕜) * y j := by
      rw [Matrix.mulVec_mulVec, show (star U) * A =
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U) from by
          calc (star U) * A = ((star U) * A * U) * star U := by simp [U, Matrix.mul_assoc]
            _ = _ := by rw [hdiag], ← Matrix.mulVec_mulVec]; simp [y, Matrix.mulVec_diagonal]
    exact h1.symm.trans h2
  let eN := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine ⟨eN.symm j, ?_⟩
  have h1 := hA.eigenvalues_apply_equivOfCardEq (eN.symm j)
  simp only [eN, Equiv.apply_symm_apply] at h1; rw [← h1]; exact mul_right_cancel₀ hj hy_eig

private lemma card_fin_le_of_embedding {N M : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (f : {i : Fin N // P i} → Fin M) (hf : Function.Injective f) :
    (Finset.univ.filter P).card ≤ M := by
  simpa only [Fintype.card_subtype, Fintype.card_fin] using Fintype.card_le_of_injective f hf

private lemma card_filter_inr_le {N M K : ℕ} (e₀ : Fin N ≃ Fin (N - M) ⊕ Fin M)
    (P : Fin N → Prop) [DecidablePred P] (R : Fin M → Prop) (g : {r : Fin M // R r} → Fin K)
    (hg : Function.Injective g) (hP : ∀ i, P i → ∃ r : Fin M, R r ∧ e₀ i = Sum.inr r) :
    (Finset.univ.filter P).card ≤ K := by
  classical
  refine (Finset.card_le_card (t := Finset.univ.filter fun i ↦ ∃ r, R r ∧ e₀ i = Sum.inr r)
    fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hP i (Finset.mem_filter.mp hi).2⟩).trans ?_
  simpa only [Fintype.card_subtype, Fintype.card_fin] using Fintype.card_le_of_injective
    (fun i : {i : Fin N // ∃ r : Fin M, R r ∧ e₀ i = Sum.inr r} ↦
      g ⟨Classical.choose i.2, (Classical.choose_spec i.2).1⟩)
    fun i₁ i₂ h ↦ Subtype.ext (e₀.injective ((Classical.choose_spec i₁.2).2.trans
      ((congrArg Sum.inr (congrArg Subtype.val (hg h))).trans
        (Classical.choose_spec i₂.2).2.symm)))

private lemma eigenvalues₀_eq_lam1_of_abs_sub_lt [Nonempty p] (lam1 : ℝ) (d2 : p → ℝ)
    (E₁ : Matrix m p 𝕜) (t : ℝ) (k : Fin (Fintype.card (m ⊕ p)))
    (hlt : |((isHermitian_blockPerturb lam1 d2 E₁ t).eigenvalues₀ k) - lam1| <
      blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜))) :
    (isHermitian_blockDiag (m := m) (𝕜 := 𝕜) lam1 d2).eigenvalues₀ k = lam1 := by
  let D₁ : Matrix m m 𝕜 := (lam1 : 𝕜) • 1
  let D₂ : Matrix p p 𝕜 := Matrix.diagonal fun j ↦ (d2 j : 𝕜)
  have hD₁ : D₁.IsHermitian := isHermitian_scalar_one lam1
  have hD₂ : D₂.IsHermitian := Matrix.isHermitian_diagonal_ofReal d2
  let M := Matrix.fromBlocks D₁ 0 0 D₂ + (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₁ᴴ 0
  have hM : M.IsHermitian := isHermitian_blockPerturb lam1 d2 E₁ t
  have hM_eig : hM.eigenvalues₀ k = (isHermitian_blockPerturb lam1 d2 E₁ t).eigenvalues₀ k := rfl
  let f : p ↪ m ⊕ p := ⟨Sum.inr, Sum.inr_injective⟩
  have hsub_eig : ∀ r, (hM.submatrix f).eigenvalues₀ r = hD₂.eigenvalues₀ r := fun r ↦
    congrFun (Matrix.IsHermitian.eigenvalues₀_congr
      (by ext j₁ j₂; simp [M, D₂, f, Matrix.fromBlocks]) (hM.submatrix f) hD₂) r
  let eP := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
  let π : Fin (Fintype.card p) ≃ p := (Tuple.sortDesc (d2 ∘ eP)).trans eP
  have hπ_anti : Antitone (d2 ∘ π) := Tuple.antitone_sortDesc (d2 ∘ eP)
  have hD₂_eig : ∀ r : Fin (Fintype.card p), hD₂.eigenvalues₀ r = d2 (π r) := fun r ↦ by
    let r' : Fin (Fintype.card (Fin (Fintype.card p))) := r.cast (Fintype.card_fin _).symm
    have hc := congrFun (Matrix.IsHermitian.eigenvalues₀_congr
      (by ext s₁ s₂; simp [D₂, Matrix.diagonal_apply] :
        D₂.reindex π.symm π.symm = Matrix.diagonal fun s ↦ (d2 (π s) : 𝕜))
      (hD₂.reindex π.symm) (Matrix.isHermitian_diagonal_ofReal (d2 ∘ π))) r'
    rw [Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone hπ_anti,
      hD₂.eigenvalues₀_reindex π.symm r'] at hc; simpa [r'] using hc
  let gap := blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜))
  have hgap_d2 : ∀ j : p, gap ≤ |lam1 - d2 j| := fun j ↦ by
    have h1 := blockSpectralGap_le (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜)) j
    rwa [← RCLike.ofReal_sub, RCLike.norm_ofReal] at h1
  have hgap_pos : 0 < gap := (abs_nonneg _).trans_lt (hM_eig ▸ hlt)
  let pPos : ℕ := (Finset.univ.filter fun r : Fin (Fintype.card p) ↦ lam1 < d2 (π r)).card
  have hpPos_le : pPos ≤ Fintype.card p :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hgt_of_lt : ∀ r : Fin (Fintype.card p), r.1 < pPos → lam1 + gap ≤ hD₂.eigenvalues₀ r :=
    fun r hr ↦ by
    rw [hD₂_eig r]
    have hlt_lam : lam1 < d2 (π r) := by
      by_contra! hle
      have hsub : (Finset.univ.filter fun s : Fin (Fintype.card p) ↦ lam1 < d2 (π s)) ⊆
          Finset.univ.filter fun s : Fin (Fintype.card p) ↦ s.1 < r.1 := fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        by_contra! hrs; exact absurd (hs.trans_le ((hπ_anti hrs).trans hle)) (lt_irrefl _)
      have hle_pPos := (Finset.card_le_card hsub).trans (card_fin_le_of_embedding _
        (fun s ↦ ⟨s.1.1, s.2⟩)
        (fun _ _ h ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))))
      omega
    have hg := hgap_d2 (π r); rw [abs_of_neg (sub_neg.mpr hlt_lam)] at hg; linarith
  have hlt_of_ge : ∀ r : Fin (Fintype.card p), pPos ≤ r.1 → hD₂.eigenvalues₀ r ≤ lam1 - gap :=
    fun r hr ↦ by
    rw [hD₂_eig r]
    have hle_lam : d2 (π r) ≤ lam1 := by
      by_contra! hlt_r
      have hsub : (Finset.univ.filter fun s : Fin (Fintype.card p) ↦ s.1 ≤ r.1) ⊆
          Finset.univ.filter fun s : Fin (Fintype.card p) ↦ lam1 < d2 (π s) := fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact hlt_r.trans_le (hπ_anti hs)
      have h1 : (Finset.univ.filter fun s : Fin (Fintype.card p) ↦ s.1 ≤ r.1).card = r.1 + 1 :=
        le_antisymm (card_fin_le_of_embedding _ (fun s ↦ ⟨s.1.1, Nat.lt_succ_of_le s.2⟩)
          (fun _ _ h ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))) <| by
          simpa only [Fintype.card_subtype, Fintype.card_fin] using
            Fintype.card_le_of_injective (fun s : Fin (r.1 + 1) ↦
              (⟨⟨s.1, by omega⟩, by dsimp; omega⟩ : {s : Fin (Fintype.card p) // s.1 ≤ r.1}))
              (fun _ _ h ↦ Fin.ext (congrArg (fun z ↦ z.1.1) h))
      have hge_pPos := h1 ▸ Finset.card_le_card hsub; omega
    have hg := hgap_d2 (π r)
    have hne : d2 (π r) ≠ lam1 := fun h ↦ by rw [h, sub_self, abs_zero] at hg; linarith
    rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_ne hle_lam hne))] at hg; linarith
  have hk_ge : pPos ≤ k.1 := by
    by_contra! hk_lt; let r : Fin (Fintype.card p) := ⟨k.1, hk_lt.trans_le hpPos_le⟩
    have hinter := hM.eigenvalues₀_submatrix_le f r
    rw [hsub_eig r, show Fin.castLE (Fintype.card_le_of_embedding f) r = k from Fin.ext rfl,
      hM_eig] at hinter
    have := (hgt_of_lt r hk_lt).trans hinter; rw [abs_lt] at hlt; linarith
  have hk_lt : k.1 < pPos + Fintype.card m := by
    by_contra! hk_ge'
    have hcard_sum : Fintype.card (m ⊕ p) = Fintype.card m + Fintype.card p := Fintype.card_sum
    let r : Fin (Fintype.card p) := ⟨k.1 - Fintype.card m, by have := k.2; omega⟩
    have hinter := hM.eigenvalues₀_le_eigenvalues₀_submatrix f r
    rw [hsub_eig r, show Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        (r.addNat (Fintype.card (m ⊕ p) - Fintype.card p)) = k from
      Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat, r, hcard_sum]; omega),
      hM_eig] at hinter
    have := hinter.trans (hlt_of_ge r (by dsimp [r]; omega)); rw [abs_lt] at hlt; linarith
  rw [congrFun (Matrix.IsHermitian.eigenvalues₀_congr rfl _ (hD₁.fromBlocks_zero hD₂)) k]
  obtain ⟨e₀, he₀⟩ := hD₁.eigenvalues₀_fromBlocks_zero_equiv hD₂
  have hD₁_eig : ∀ a : Fin (Fintype.card m), hD₁.eigenvalues₀ a = lam1 := fun a ↦ by
    let eM := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
    let v := hD₁.eigenvectorBasis (eM a)
    have hmv := hD₁.mulVec_eigenvectorBasis (eM a)
    rw [hD₁.eigenvalues_apply_equivOfCardEq a, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hmv
    have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
      have hn : ‖v‖ = 1 := hD₁.eigenvectorBasis.norm_eq_one (eM a)
      rw [show v = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn; norm_num at hn
    exact RCLike.ofReal_injective (K := 𝕜) (sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, ← hmv, sub_eq_zero]; dsimp [D₁]; rw [Matrix.smul_mulVec, Matrix.one_mulVec] :
      (((hD₁.eigenvalues₀ a : ℝ) : 𝕜) - (lam1 : 𝕜)) • v.ofLp = 0)).resolve_right hv_ne))
  by_contra! hne_lam
  have hsum : Fintype.card (m ⊕ p) = Fintype.card m + Fintype.card p := Fintype.card_sum
  have hcard_m : Fintype.card (m ⊕ p) - Fintype.card p = Fintype.card m := by omega
  let e₀' : Fin (Fintype.card (m ⊕ p)) ≃
      Fin (Fintype.card (m ⊕ p) - Fintype.card p) ⊕ Fin (Fintype.card p) :=
    e₀.trans (Equiv.sumCongr (Fin.castOrderIso hcard_m.symm).toEquiv (Equiv.refl _))
  rcases lt_or_gt_of_ne hne_lam with hlt_lam | hgt_lam
  · have hcard1 : Fintype.card (m ⊕ p) - k.1 ≤
        (Finset.univ.filter fun i : Fin (Fintype.card (m ⊕ p)) ↦ k.1 ≤ i.1).card := by
      simpa only [Fintype.card_subtype, Fintype.card_fin] using Fintype.card_le_of_injective
        (fun j : Fin (Fintype.card (m ⊕ p) - k.1) ↦ (⟨⟨k.1 + j.1, by have := j.2; omega⟩,
          by dsimp; omega⟩ : {i : Fin (Fintype.card (m ⊕ p)) // k.1 ≤ i.1}))
        (fun _ _ h ↦ Fin.ext (by have := congrArg (fun z ↦ z.1.1) h; dsimp at this; omega))
    have hcard2 := card_filter_inr_le (K := Fintype.card p - pPos)
      e₀' (fun i ↦ k.1 ≤ i.1) (fun r ↦ pPos ≤ r.1)
      (fun r ↦ ⟨r.1.1 - pPos, by have := r.2; have := r.1.2; omega⟩)
      (fun r₁ r₂ h ↦ Subtype.ext (Fin.ext (by
        have h1 := r₁.2; have h2 := r₂.2; have hv := congrArg Fin.val h; dsimp at hv; omega)))
      fun i hi ↦ by
        have hi_lt := ((hD₁.fromBlocks_zero hD₂).eigenvalues₀_antitone hi).trans_lt hlt_lam
        rw [he₀ i] at hi_lt; rcases h : e₀ i with a | r
        · simp [h, hD₁_eig a] at hi_lt
        · refine ⟨r, ?_, by simp [e₀', h]⟩
          by_contra! hr_lt; have := hgt_of_lt r hr_lt
          simp only [h, Sum.elim_inr] at hi_lt; linarith
    have hk_le : k.1 ≤ Fintype.card (m ⊕ p) := k.2.le; omega
  · have hcard1 : k.1 + 1 ≤
        (Finset.univ.filter fun i : Fin (Fintype.card (m ⊕ p)) ↦ i.1 ≤ k.1).card := by
      simpa only [Fintype.card_subtype, Fintype.card_fin] using Fintype.card_le_of_injective
        (fun j : Fin (k.1 + 1) ↦ (⟨⟨j.1, by have := k.2; omega⟩, by dsimp; omega⟩ :
          {i : Fin (Fintype.card (m ⊕ p)) // i.1 ≤ k.1}))
        (fun _ _ h ↦ Fin.ext (congrArg (fun z ↦ z.1.1) h))
    have hcard2 := card_filter_inr_le (K := pPos) e₀' (fun i ↦ i.1 ≤ k.1) (fun r ↦ r.1 < pPos)
      (fun r ↦ ⟨r.1.1, r.2⟩)
      (fun r₁ r₂ h ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))
      fun i hi ↦ by
        have hi_gt := hgt_lam.trans_le ((hD₁.fromBlocks_zero hD₂).eigenvalues₀_antitone hi)
        rw [he₀ i] at hi_gt; rcases h : e₀ i with a | r
        · simp [h, hD₁_eig a] at hi_gt
        · refine ⟨r, ?_, by simp [e₀', h]⟩
          by_contra! hr_ge; have := hlt_of_ge r hr_ge
          simp only [h, Sum.elim_inr] at hi_gt; linarith
    omega

/-- **Block Hermitian eigenvalue perturbation bound (time-dependent)**: for
`D = fromBlocks ((lam1 : 𝕜) • 1) 0 0 (diagonal d2)`, Hermitian off-diagonal perturbation
`E = fromBlocks 0 E₁ E₁ᴴ 0` with `E₁ = D₁ * B₁ - B₁ * D₂`, and `‖E₁‖ < gap`, any sorted index
`k` with `hD.eigenvalues₀ k = lam1` satisfies for all `t ∈ Set.Icc (0 : ℝ) 1`:
`|hDtE.eigenvalues₀ k - lam1| ≤`
`(t ^ 2 / 2) * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ + (2 / 3) * t ^ 3 * (‖E₁‖ ^ 2 * ‖B₁‖ / (gap - ‖E₁‖))`. -/
theorem eigenvalues₀_block_hermitian_sub_le_of_Icc [Nonempty p]
    {lam1 : ℝ} {d2 : p → ℝ} {E₁ B₁ : Matrix m p 𝕜}
    (hB₁ : E₁ = ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) * B₁ -
      B₁ * Matrix.diagonal (fun j ↦ (d2 j : 𝕜)))
    (hE : ‖E₁‖ < blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin (Fintype.card (m ⊕ p)))
    (hD : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜))).IsHermitian)
    (hDtE : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜)) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₁ᴴ 0).IsHermitian)
    (hk : hD.eigenvalues₀ k = lam1) :
    let gap := blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜))
    |hDtE.eigenvalues₀ k - lam1| ≤
      (t ^ 2 / 2) * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
        (2 / 3) * t ^ 3 * (‖E₁‖ ^ 2 * ‖B₁‖ / (gap - ‖E₁‖)) := by
  intro gap
  let D : Matrix (m ⊕ p) (m ⊕ p) 𝕜 :=
    Matrix.fromBlocks ((lam1 : 𝕜) • 1) 0 0 (Matrix.diagonal fun j ↦ (d2 j : 𝕜))
  let E : Matrix (m ⊕ p) (m ⊕ p) 𝕜 := Matrix.fromBlocks 0 E₁ E₁ᴴ 0
  have hE_herm : E.IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl Matrix.isHermitian_zero
  have hE_norm : ‖E‖ = ‖E₁‖ := by
    simpa only [E, Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
      Matrix.l2_opNorm_fromBlocks_offDiag E₁ᴴ
  let f : ℝ → ℝ := fun s ↦ (hD.add (isHermitian_smul_real hE_herm s)).eigenvalues₀ k
  have hf0 : f 0 = lam1 := hk ▸ congrFun (Matrix.IsHermitian.eigenvalues₀_congr
    (by simp) (hD.add (isHermitian_smul_real hE_herm 0)) hD) k
  have hft : f t = hDtE.eigenvalues₀ k := congrFun (Matrix.IsHermitian.eigenvalues₀_congr
    rfl (hD.add (isHermitian_smul_real hE_herm t)) hDtE) k
  have hf_lip : LipschitzWith ‖E₁‖₊ f := LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm]
    have hweyl :=
      (hD.add (isHermitian_smul_real hE_herm s₁)).abs_eigenvalues₀_sub_le_norm
        (hD.add (isHermitian_smul_real hE_herm s₂)) k
    rwa [show (D + (s₁ : 𝕜) • E) - (D + (s₂ : 𝕜) • E) = ((s₁ - s₂ : ℝ) : 𝕜) • E from by
      ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        RCLike.ofReal_sub]; ring, norm_smul, RCLike.norm_ofReal, hE_norm, mul_comm] at hweyl
  have hint_eq : ∫ s in (0 : ℝ)..t, deriv f s = f t - lam1 := by
    have hac := (hf_lip.lipschitzOnWith (s := Set.uIcc 0 t)).absolutelyContinuousOnInterval
    simpa only [hf0] using hac.integral_deriv_eq_sub
  let C₁ : ℝ := ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖
  let C₂ : ℝ := 2 * (‖E₁‖ ^ 2 * ‖B₁‖ / (gap - ‖E₁‖))
  have hderiv_ae :
      ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioc 0 t → ‖deriv f s‖ ≤ C₁ * s + C₂ * s ^ 2 := by
    filter_upwards [hf_lip.ae_differentiableAt] with s hs_diff hs_mem
    have hs0 : 0 ≤ s := hs_mem.1.le; have hs1 : s ≤ 1 := hs_mem.2.trans ht.2
    obtain ⟨x, hx1, hx_eig, hderiv_eq⟩ :=
      deriv_eigenvalues₀_eq_re_inner_eigenvector hD hE_herm k hs_diff
    have hfs_sub : ‖(f s : 𝕜) - (lam1 : 𝕜)‖ ≤ s * ‖E‖ := by
      have h1 := hf_lip.dist_le_mul s 0
      rw [Real.dist_eq, Real.dist_eq, sub_zero, hf0, abs_of_nonneg hs0, mul_comm, coe_nnNorm,
        ← hE_norm] at h1
      simpa only [← RCLike.ofReal_sub, RCLike.norm_ofReal] using h1
    obtain ⟨_, _, hres⟩ := norm_blockResidual_le_of_scalar_diag (sylvester_bot_of_top lam1 d2 hB₁)
      hs0 (by simpa [E, f] using hfs_sub)
      (by simpa [E] using hE_norm ▸ (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt hE)
      hx1 hx_eig
    have hr_le : ‖blockResidual (-B₁ᴴ) (s : 𝕜) x‖ ≤ s ^ 2 * ‖B₁‖ * ‖E₁‖ / (gap - ‖E₁‖) := by
      simpa [E, hE_norm, Matrix.l2_opNorm_conjTranspose] using
        (hres hs1 (by simpa [E, hE_norm] using hE)).1
    have habs_re := abs_re_inner_offDiag_block_le E₁ B₁ hs0 hx1
    dsimp only at habs_re; rw [← hderiv_eq] at habs_re; rw [Real.norm_eq_abs]
    exact (habs_re.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hr_le (by positivity)) _)).trans_eq (by dsimp [C₁, C₂]; ring)
  rw [← hft, ← hint_eq]
  exact (intervalIntegral.norm_integral_le_of_norm_le ht.1 hderiv_ae
    (Continuous.intervalIntegrable (by fun_prop) 0 t)).trans_eq (by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
          (Continuous.intervalIntegrable (by fun_prop) 0 t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_id, integral_pow]; dsimp [C₂]; ring)

/-- **Block Hermitian eigenvalue perturbation bound (`t = 1`)**: for
`D = fromBlocks ((lam1 : 𝕜) • 1) 0 0 (diagonal d2)`, Hermitian off-diagonal perturbation
`E = fromBlocks 0 E₁ E₁ᴴ 0` with `E₁ = D₁ * B₁ - B₁ * D₂`, and `‖E₁‖ < gap`, any sorted index
`k` with `hD.eigenvalues₀ k = lam1` satisfies
`|hDE.eigenvalues₀ k - lam1| ≤
(1 / 2) * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ + (2 / 3) * (‖E₁‖ ^ 2 * ‖B₁‖ / (gap - ‖E₁‖))`. -/
theorem eigenvalues₀_block_hermitian_sub_le [Nonempty p]
    {lam1 : ℝ} {d2 : p → ℝ} {E₁ B₁ : Matrix m p 𝕜}
    (hB₁ : E₁ = ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) * B₁ -
      B₁ * Matrix.diagonal (fun j ↦ (d2 j : 𝕜)))
    (hE : ‖E₁‖ < blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜)))
    (k : Fin (Fintype.card (m ⊕ p)))
    (hD : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜))).IsHermitian)
    (hDE : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜)) +
      Matrix.fromBlocks 0 E₁ E₁ᴴ 0).IsHermitian)
    (hk : hD.eigenvalues₀ k = lam1) :
    let gap := blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜))
    |hDE.eigenvalues₀ k - lam1| ≤
      (1 / 2) * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
        (2 / 3) * (‖E₁‖ ^ 2 * ‖B₁‖ / (gap - ‖E₁‖)) := by
  have hDE' : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜)) +
      ((1 : ℝ) : 𝕜) • Matrix.fromBlocks 0 E₁ E₁ᴴ 0).IsHermitian := by
    simpa only [RCLike.ofReal_one, one_smul] using hDE
  have h1 := eigenvalues₀_block_hermitian_sub_le_of_Icc hB₁ hE
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) k hD hDE' hk
  rw [congrFun (Matrix.IsHermitian.eigenvalues₀_congr
    (by simp only [RCLike.ofReal_one, one_smul]) hDE' hDE) k] at h1
  simpa only [one_pow, mul_one] using h1

/-- Eigenvalue-cluster form of the block Hermitian eigenvalue perturbation theorem: for any unit
eigenvector `x` of `D + (t : 𝕜) • E` with eigenvalue `μ : 𝕜` satisfying `‖μ - (lam1 : 𝕜)‖ < gap`
(in particular when `‖E₁‖ < gap / 2` and `‖μ - (lam1 : 𝕜)‖ < gap / 2`), `μ` is real and satisfies
`‖μ - (lam1 : 𝕜)‖ ≤
(t ^ 2 / 2) * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ + (2 / 3) * t ^ 3 * (‖E₁‖ ^ 2 * ‖B₁‖ / (gap - ‖E₁‖))`. -/
theorem norm_sub_lam1_le_of_cluster_hermitian [Nonempty p]
    {lam1 : ℝ} {d2 : p → ℝ} {E₁ B₁ : Matrix m p 𝕜}
    (hB₁ : E₁ = ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) * B₁ -
      B₁ * Matrix.diagonal (fun j ↦ (d2 j : 𝕜)))
    (hE : ‖E₁‖ < blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ : 𝕜} {x : EuclideanSpace 𝕜 (m ⊕ p)}
    (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜)) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₁ᴴ 0) *ᵥ x.ofLp = μ • x.ofLp)
    (hclust : ‖μ - (lam1 : 𝕜)‖ < blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜))) :
    let gap := blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜))
    ‖μ - (lam1 : 𝕜)‖ ≤
      (t ^ 2 / 2) * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
        (2 / 3) * t ^ 3 * (‖E₁‖ ^ 2 * ‖B₁‖ / (gap - ‖E₁‖)) := by
  obtain ⟨k, hk_eq⟩ := exists_eigenvalues₀_eq_of_eigenvector
    (isHermitian_blockPerturb lam1 d2 E₁ t) hx1 hx
  rw [show ‖μ - (lam1 : 𝕜)‖ =
      |(isHermitian_blockPerturb lam1 d2 E₁ t).eigenvalues₀ k - lam1| from by
    rw [hk_eq, ← RCLike.ofReal_sub, RCLike.norm_ofReal]] at hclust ⊢
  exact eigenvalues₀_block_hermitian_sub_le_of_Icc hB₁ hE ht k
    (isHermitian_blockDiag lam1 d2) (isHermitian_blockPerturb lam1 d2 E₁ t)
    (eigenvalues₀_eq_lam1_of_abs_sub_lt lam1 d2 E₁ t k hclust)

/-- **Cubic eigenvector residual improvement for block Hermitian matrices**: for a unit
eigenvector `x` of `D + (t : 𝕜) • E` with real eigenvalue `μ` satisfying `|μ - lam1| ≤ t * ‖E₁‖`
(where `0 < gap`, `‖E₁‖ < gap`, and `t ∈ Set.Icc (0 : ℝ) 1`), the residual
`r = blockResidual (-B₁ᴴ) (t : 𝕜) x` satisfies both the sharper `t ^ 3, t ^ 4` bound and the
`t ^ 2, t ^ 3` bound:
`‖r‖ ≤ (1 / (gap - ‖E₁‖)) * ((t ^ 2 / 2) * ‖B₁‖ * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +`
`(2 / 3) * t ^ 3 * (‖B₁‖ ^ 2 * ‖E₁‖ ^ 2 / (gap - ‖E₁‖)))`. -/
theorem norm_blockResidual_hermitian_le [Nonempty p]
    {lam1 : ℝ} {d2 : p → ℝ} {E₁ B₁ : Matrix m p 𝕜}
    (hB₁ : E₁ = ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) * B₁ -
      B₁ * Matrix.diagonal (fun j ↦ (d2 j : 𝕜)))
    (hE : ‖E₁‖ < blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ}
    (hμ : |μ - lam1| ≤ t * ‖E₁‖) {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜)) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₁ᴴ 0) *ᵥ x.ofLp = (μ : 𝕜) • x.ofLp) :
    let gap := blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜))
    let r := blockResidual (-B₁ᴴ) (t : 𝕜) x
    ‖x - (approxSubspace (-B₁ᴴ) (t : 𝕜)).starProjection x‖ ≤ ‖r‖ ∧
    ‖r‖ ≤ (1 / (gap - ‖E₁‖)) *
      ((t ^ 3 / 2) * ‖B₁‖ * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
        (2 / 3) * t ^ 4 * (‖B₁‖ ^ 2 * ‖E₁‖ ^ 2 / (gap - ‖E₁‖))) ∧
    ‖r‖ ≤ (1 / (gap - ‖E₁‖)) *
      ((t ^ 2 / 2) * ‖B₁‖ * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
        (2 / 3) * t ^ 3 * (‖B₁‖ ^ 2 * ‖E₁‖ ^ 2 / (gap - ‖E₁‖))) := by
  intro gap r
  have hproj := norm_sub_starProjection_approxSubspace_le (-B₁ᴴ) (t : 𝕜) x
  have htE : t * ‖E₁‖ ≤ ‖E₁‖ := mul_le_of_le_one_left (norm_nonneg E₁) ht.2
  have hclust : ‖(μ : 𝕜) - (lam1 : 𝕜)‖ < gap := by
    rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]; exact hμ.trans_lt (htE.trans_lt hE)
  have hμ_eig : |μ - lam1| ≤ (t ^ 2 / 2) * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
      (2 / 3) * t ^ 3 * (‖E₁‖ ^ 2 * ‖B₁‖ / (gap - ‖E₁‖)) := by
    simpa only [← RCLike.ofReal_sub, RCLike.norm_ofReal] using
      norm_sub_lam1_le_of_cluster_hermitian hB₁ hE ht hx1 hx hclust
  have hres_eq := block_residual_eq_of_eigenvector (sylvester_bot_of_top lam1 d2 hB₁) hx
  rw [show (((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) - (μ : 𝕜) • (1 : Matrix m m 𝕜)) *ᵥ
      (topPart x).ofLp = ((lam1 - μ : ℝ) : 𝕜) • (topPart x).ofLp from by
    rw [RCLike.ofReal_sub, ← sub_smul, Matrix.smul_mulVec, Matrix.one_mulVec],
    Matrix.mulVec_smul, smul_smul] at hres_eq
  have hden_pos : 0 < gap - ‖E₁‖ := sub_pos.mpr hE
  have hlow := norm_diagonal_sub_mulVec_ge (fun j ↦ (d2 j : 𝕜)) (μ : 𝕜) hden_pos.le (fun j ↦ by
    have h1 := blockSpectralGap_le (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜)) j
    have h2 : ‖(lam1 : 𝕜) - (d2 j : 𝕜)‖ ≤ ‖(lam1 : 𝕜) - (μ : 𝕜)‖ + ‖(d2 j : 𝕜) - (μ : 𝕜)‖ := by
      rw [norm_sub_rev (d2 j : 𝕜) (μ : 𝕜)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h3 : ‖(lam1 : 𝕜) - (μ : 𝕜)‖ = |μ - lam1| := by
      rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, abs_sub_comm]
    dsimp only [gap] at h1 ⊢; linarith) r
  have hup : ‖WithLp.toLp 2 ((Matrix.diagonal (fun j ↦ (d2 j : 𝕜)) -
        (μ : 𝕜) • (1 : Matrix p p 𝕜)) *ᵥ r.ofLp)‖ ≤ t * ‖B₁‖ * |μ - lam1| := by
    rw [hres_eq, WithLp.toLp_smul, norm_smul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg ht.1, abs_sub_comm]
    have hB_vec : ‖(EuclideanSpace.equiv p 𝕜).symm ((-B₁ᴴ) *ᵥ (topPart x).ofLp)‖ ≤ ‖B₁‖ := by
      simpa [norm_neg, Matrix.l2_opNorm_conjTranspose] using
        ((-B₁ᴴ).l2_opNorm_mulVec (topPart x)).trans
          (mul_le_of_le_one_right (norm_nonneg (-B₁ᴴ)) (hx1 ▸ norm_topPart_le x))
    exact (mul_le_mul_of_nonneg_left hB_vec (mul_nonneg ht.1 (abs_nonneg _))).trans_eq (by ring)
  have hr_sharp : ‖r‖ ≤ (1 / (gap - ‖E₁‖)) *
      ((t ^ 3 / 2) * ‖B₁‖ * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
        (2 / 3) * t ^ 4 * (‖B₁‖ ^ 2 * ‖E₁‖ ^ 2 / (gap - ‖E₁‖))) := by
    rw [one_div, inv_mul_eq_div]; exact (le_div_iff₀ hden_pos).mpr (by
      rw [mul_comm]; exact (hlow.trans hup).trans <|
        (mul_le_mul_of_nonneg_left hμ_eig (mul_nonneg ht.1 (norm_nonneg B₁))).trans_eq (by ring))
  refine ⟨hproj, hr_sharp, hr_sharp.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by simpa [pow_succ] using mul_le_of_le_one_right (sq_nonneg t) ht.2) zero_le_two)
      (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by simpa [pow_succ] using mul_le_of_le_one_right (pow_nonneg ht.1 3) ht.2)
      (by positivity)) (by positivity))) (by positivity))⟩

/-- Sorted-index form of the cubic eigenvector residual improvement for block Hermitian matrices:
if `hD.eigenvalues₀ k = lam1` and `x` is a unit eigenvector of `D + (t : 𝕜) • E` for
`μ = hDtE.eigenvalues₀ k`, then `|μ - lam1| ≤ t * ‖E₁‖` holds automatically by Weyl's inequality,
yielding the cubic residual bounds. -/
theorem norm_blockResidual_hermitian_le_of_index [Nonempty p]
    {lam1 : ℝ} {d2 : p → ℝ} {E₁ B₁ : Matrix m p 𝕜}
    (hB₁ : E₁ = ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) * B₁ -
      B₁ * Matrix.diagonal (fun j ↦ (d2 j : 𝕜)))
    (hE : ‖E₁‖ < blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin (Fintype.card (m ⊕ p)))
    (hD : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜))).IsHermitian)
    (hDtE : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜)) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₁ᴴ 0).IsHermitian)
    (hk : hD.eigenvalues₀ k = lam1)
    {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜)) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₁ᴴ 0) *ᵥ x.ofLp =
      (hDtE.eigenvalues₀ k : 𝕜) • x.ofLp) :
    let gap := blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜))
    let r := blockResidual (-B₁ᴴ) (t : 𝕜) x
    ‖x - (approxSubspace (-B₁ᴴ) (t : 𝕜)).starProjection x‖ ≤ ‖r‖ ∧
    ‖r‖ ≤ (1 / (gap - ‖E₁‖)) * ((t ^ 3 / 2) * ‖B₁‖ * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
      (2 / 3) * t ^ 4 * (‖B₁‖ ^ 2 * ‖E₁‖ ^ 2 / (gap - ‖E₁‖))) ∧
    ‖r‖ ≤ (1 / (gap - ‖E₁‖)) * ((t ^ 2 / 2) * ‖B₁‖ * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
      (2 / 3) * t ^ 3 * (‖B₁‖ ^ 2 * ‖E₁‖ ^ 2 / (gap - ‖E₁‖))) :=
  norm_blockResidual_hermitian_le hB₁ hE ht (by
    have hweyl := hDtE.abs_eigenvalues₀_sub_le_norm hD k
    rwa [add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht.1, show
      ‖Matrix.fromBlocks (0 : Matrix m m 𝕜) E₁ E₁ᴴ 0‖ = ‖E₁‖ from by
        simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] using
          Matrix.l2_opNorm_fromBlocks_offDiag E₁ᴴ, hk] at hweyl) hx1 hx

/-- Eigenvalue-cluster form of the cubic eigenvector residual improvement for block Hermitian
matrices: when `‖E₁‖ < gap / 2` and `|μ - lam1| < gap / 2`, any unit eigenvector `x` of
`D + (t : 𝕜) • E` with real eigenvalue `μ` satisfies `|μ - lam1| ≤ t * ‖E₁‖` and the cubic
residual bounds. -/
theorem norm_blockResidual_hermitian_le_cluster [Nonempty p]
    {lam1 : ℝ} {d2 : p → ℝ} {E₁ B₁ : Matrix m p 𝕜}
    (hB₁ : E₁ = ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) * B₁ -
      B₁ * Matrix.diagonal (fun j ↦ (d2 j : 𝕜)))
    (hE : ‖E₁‖ < blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜)) / 2)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ}
    (hμ : |μ - lam1| < blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜)) / 2)
    {x : EuclideanSpace 𝕜 (m ⊕ p)} (hx1 : ‖x‖ = 1)
    (hx : (Matrix.fromBlocks ((lam1 : 𝕜) • (1 : Matrix m m 𝕜)) 0 0
      (Matrix.diagonal fun j ↦ (d2 j : 𝕜)) +
      (t : 𝕜) • Matrix.fromBlocks 0 E₁ E₁ᴴ 0) *ᵥ x.ofLp = (μ : 𝕜) • x.ofLp) :
    let gap := blockSpectralGap (lam1 : 𝕜) (fun j ↦ (d2 j : 𝕜))
    let r := blockResidual (-B₁ᴴ) (t : 𝕜) x
    ‖x - (approxSubspace (-B₁ᴴ) (t : 𝕜)).starProjection x‖ ≤ ‖r‖ ∧
    ‖r‖ ≤ (1 / (gap - ‖E₁‖)) * ((t ^ 3 / 2) * ‖B₁‖ * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
      (2 / 3) * t ^ 4 * (‖B₁‖ ^ 2 * ‖E₁‖ ^ 2 / (gap - ‖E₁‖))) ∧
    ‖r‖ ≤ (1 / (gap - ‖E₁‖)) * ((t ^ 2 / 2) * ‖B₁‖ * ‖B₁ * E₁ᴴ + E₁ * B₁ᴴ‖ +
      (2 / 3) * t ^ 3 * (‖B₁‖ ^ 2 * ‖E₁‖ ^ 2 / (gap - ‖E₁‖))) := by
  obtain ⟨k, hk_eq⟩ :=
    exists_eigenvalues₀_eq_of_eigenvector (isHermitian_blockPerturb lam1 d2 E₁ t) hx1 hx
  have hμ_eq := (RCLike.ofReal_injective hk_eq).symm
  rw [← hμ_eq] at hx
  exact norm_blockResidual_hermitian_le_of_index hB₁ (by linarith [norm_nonneg E₁]) ht k
    (isHermitian_blockDiag lam1 d2) (isHermitian_blockPerturb lam1 d2 E₁ t)
    (eigenvalues₀_eq_lam1_of_abs_sub_lt lam1 d2 E₁ t k (by rw [hμ_eq]; linarith [norm_nonneg E₁]))
    hx1 hx

end BlockHermitian
end Papers.arxiv_2602_22084
