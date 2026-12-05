module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Catherine E. Powell,
   Valeria Simoncini, "A class of low-rank short recurrences for nonsymmetric linear matrix
   equations", arXiv:2605.01276, https://arxiv.org/abs/2605.01276. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01276.Defs

/-!
# Low-Rank Short Matrix Recurrences: SS-MR, SS-GCR(1), and Descent Analysis

Matrix-oriented Subspace Minimal Residual (`SS-MR`) and one-term Subspace Generalized Conjugate
Residual (`SS-GCR(1)`) short recurrences for nonsymmetric multiterm linear matrix equations from
`arXiv:2605.01276v2` (Section 3, `main_rev.tex` lines 369–505), including the unconditional
variational characterization of `α_k`, the `L* L`-orthogonality characterization of `β_k`, and the
exact Frobenius gradient descent analysis for `Φ`.

## Main declarations

* `Papers.arxiv_2605_01276.frobenius_inner_pos_of_strictlyAccretive`,
  `Papers.arxiv_2605_01276.bijective_multitermSylvesterMap_of_strictlyAccretive`: strict
  Frobenius coercivity and unique solvability under strict accretivity of
  `multitermSylvesterKronecker A B`.
* `Papers.arxiv_2605_01276.ssmr_objective_eq`, `Papers.arxiv_2605_01276.prop_alpha_tfae`,
  `Papers.arxiv_2605_01276.ssmr_min_iff_projectedAlpha`,
  `Papers.arxiv_2605_01276.norm_residual_lowRankUpdate_sq`,
  `Papers.arxiv_2605_01276.bijective_projectedNormalOp`,
  `Papers.arxiv_2605_01276.posDef_kronecker_normal_matrix`,
  `Papers.arxiv_2605_01276.existsUnique_projectedAlpha`: variational characterization,
  Pythagorean residual norm identity, and unique solvability for `α_k`.
* `Papers.arxiv_2605_01276.multitermDirUpdate`, `Papers.arxiv_2605_01276.ssgcrDirUpdate`,
  `Papers.arxiv_2605_01276.ssgcr_orthog_tfae`,
  `Papers.arxiv_2605_01276.ssgcr_orthog_iff_projectedBeta`,
  `Papers.arxiv_2605_01276.existsUnique_projectedBeta`: direction updates and equivalence
  between `L* L`-orthogonality and the projected equation for `β_k`.
* `Papers.arxiv_2605_01276.isSymm_multitermSylvesterKronecker_iff_adjoint_eq`,
  `Papers.arxiv_2605_01276.inner_residualPhiGrad_multitermAdjoint_ssgcrDir`,
  `Papers.arxiv_2605_01276.descent_direction_adjoint_of_llstar_orthog`,
  `Papers.arxiv_2605_01276.descent_direction_adjoint_of_normal`,
  `Papers.arxiv_2605_01276.prop_3_2_descent_direction`,
  `Papers.arxiv_2605_01276.inner_residualPhiGrad_ssgcrDir_of_projectedAlpha`,
  `Papers.arxiv_2605_01276.descent_direction_self_of_strictlyAccretive`,
  `Papers.arxiv_2605_01276.exists_threeTerm_nonsymm_ssgcr_witness`: Kronecker symmetry
  characterization, exact gradient pairing identities, Proposition 3.2 descent for `L(P_{k+1})`
  under `L* = L`, descent theorems for `L*(P_{k+1})` (under normality) and `P_{k+1}` (under strict
  accretivity), and an explicit 3-term nonsymmetric strictly accretive witness showing non-vacuity
  and sharpness of the symmetry and normality hypotheses.

## Source correspondence

* `main_rev.tex`, Section 3.1 `\label{sec:mr}`, Proposition 3.1 `\label{prop:alpha}`,
  `\label{eqn:doublesum}` (lines 369–425): `ssmr_objective_eq`,
  `residualPhi_lowRankUpdate_eq`, `prop_alpha_tfae`, `ssmr_min_iff_projectedAlpha`,
  `ssmr_matrixResidual_min_iff_projectedAlpha`, `norm_residual_lowRankUpdate_sq`,
  `norm_matrixResidual_lowRankUpdate_sq`, `bijective_projectedNormalOp`,
  `posDef_kronecker_normal_matrix`, `existsUnique_projectedAlpha`, `existsUnique_ssmr_minimizer`.
* `main_rev.tex`, Section 3.2 `\label{sscr}`,
  `\label{eq:projectedeq_beta}` (lines 429–472): `multitermDirUpdate`, `ssgcrDirUpdate`,
  `ssgcr_orthog_tfae`, `ssgcr_orthog_iff_projectedBeta`, `ssgcr_dir_frobenius_orthog`,
  `existsUnique_projectedBeta`.
* `main_rev.tex`, Proposition 3.2 `\label{Prop:Discent_direction}`
  (lines 473–505; symmetric Kronecker matrix remark at line 482):
  `isSymm_multitermSylvesterKronecker_iff_adjoint_eq`, `prop_3_2_descent_direction`,
  `inner_residualPhiGrad_multitermAdjoint_ssgcrDir`,
  `descent_direction_adjoint_of_llstar_orthog`, `descent_direction_adjoint_of_normal`,
  `inner_residualPhiGrad_ssgcrDir_of_projectedAlpha`,
  `descent_direction_self_of_strictlyAccretive`, and `exists_threeTerm_nonsymm_ssgcr_witness`.

## Source notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01276

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Strict accretivity and unique solvability of the multiterm operator -/

section StrictlyAccretiveSolvability

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- When `multitermSylvesterKronecker A B` is strictly accretive, `multitermSylvesterMap A B` is
strictly coercive in the Frobenius inner product on nonzero matrices. -/
theorem frobenius_inner_pos_of_strictlyAccretive {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive) {X : Matrix m n ℝ} (hX : X ≠ 0) :
    0 < ⟪X, multitermSylvesterMap A B X⟫_ℝ := by
  have hvec : X.vec ≠ 0 := fun h0 ↦ hX (vec_inj.mp (h0.trans vec_zero.symm))
  rw [frobenius_inner_eq_dotProduct_vec, vec_multitermSylvesterMap]
  exact isStrictlyAccretive_real_iff_dotProduct.mp hAcc X.vec hvec

/-- When `multitermSylvesterKronecker A B` is strictly accretive, `multitermSylvesterMap A B` is
bijective. -/
theorem bijective_multitermSylvesterMap_of_strictlyAccretive
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive) :
    Function.Bijective (multitermSylvesterMap A B) :=
  bijective_of_frobenius_inner_pos fun _ hX ↦ frobenius_inner_pos_of_strictlyAccretive hAcc hX

end StrictlyAccretiveSolvability

/-! ### 2. Subspace Minimal Residual (`SS-MR`) recurrence and local residual minimization -/

section SSMRObjective

variable {ι m n q q_l q_r : Type*} [Fintype ι] [Fintype m] [Fintype n]
  [Fintype q] [Fintype q_l] [Fintype q_r]

/-- Equivalence between the full low-rank Frobenius residual objective
`‖C * Dᵀ - L(X_k + R_l * α * R_rᵀ)‖_F^2` and `‖R(X_k) - L(R_l * α * R_rᵀ)‖_F^2`. -/
theorem ssmr_objective_eq (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_k : Matrix m n ℝ)
    (R_l : Matrix m q_l ℝ) (α : Matrix q_l q_r ℝ) (R_r : Matrix n q_r ℝ) :
    ‖C * Dᵀ - multitermSylvesterMap A B (lowRankUpdate X_k R_l α R_r)‖ ^ 2 =
      ‖matrixResidual A B C D X_k - multitermSylvesterMap A B (R_l * α * R_rᵀ)‖ ^ 2 := by
  rw [← matrixResidual_def, matrixResidual_lowRankUpdate]

/-- Evaluation of `residualPhi` at a factored low-rank update `lowRankUpdate X_k R_l α R_r`. -/
theorem residualPhi_lowRankUpdate_eq (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_k : Matrix m n ℝ)
    (R_l : Matrix m q_l ℝ) (α : Matrix q_l q_r ℝ) (R_r : Matrix n q_r ℝ) :
    residualPhi A B C D (lowRankUpdate X_k R_l α R_r) =
      ‖matrixResidual A B C D X_k - multitermSylvesterMap A B (R_l * α * R_rᵀ)‖ ^ 2 := by
  rw [residualPhi_def, matrixResidual_lowRankUpdate]

end SSMRObjective

section PropAlpha

variable {ι m n q_l q_r : Type*} [Fintype ι] [Fintype m] [Fintype n]
  [Fintype q_l] [Fintype q_r]

private theorem frobenius_inner_smul_right (c : ℝ) (X Y : Matrix m n ℝ) :
    ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]

/-- Frobenius inner-product identity relating Petrov-Galerkin residual orthogonality against
`L(R_l * β * R_rᵀ)` to the residual of the projected normal equation for `α_k`. -/
theorem frobenius_inner_sub_multitermSylvesterMap (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_k : Matrix m n ℝ) (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) (α_k β : Matrix q_l q_r ℝ) :
    ⟪R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ),
      multitermSylvesterMap A B (R_l * β * R_rᵀ)⟫_ℝ =
      ⟪β, projectedAlphaRHS A B R_k R_l R_r - projectedNormalOp A B R_l R_r α_k⟫_ℝ := by
  rw [inner_sub_left, real_inner_comm _ R_k, frobenius_inner_multitermAdjoint,
    frobenius_inner_twoSided_mul, ← projectedAlphaRHS_def,
    real_inner_comm _ (multitermSylvesterMap A B (R_l * α_k * R_rᵀ)),
    ← frobenius_inner_projectedNormalOp, ← inner_sub_right]

/-- Unconditional six-way variational characterization of the matrix coefficient `α_k`:
(1) global Frobenius minimization of `‖R_k - L(R_l * α * R_rᵀ)‖_F^2`,
(2) reduced multiterm equation `projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS ...`,
(3) explicit `p^2`-term double-sum matrix equation,
(4) vectorized Kronecker normal equation,
(5) Frobenius Petrov-Galerkin orthogonality against `{L(R_l * β * R_rᵀ)}`, and
(6) Euclidean orthogonality of `vec(R_{k+1})` to `A_kron · Range(R_r ⊗ₖ R_l)`. -/
theorem prop_alpha_tfae (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_k : Matrix m n ℝ) (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) (α_k : Matrix q_l q_r ℝ) :
    List.TFAE
      [∀ α : Matrix q_l q_r ℝ,
          ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ^ 2 ≤
            ‖R_k - multitermSylvesterMap A B (R_l * α * R_rᵀ)‖ ^ 2,
       projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r,
       ∑ i, ∑ j, (R_lᵀ * (A i)ᵀ * A j * R_l) * α_k * (R_rᵀ * B j * (B i)ᵀ * R_r) =
          R_lᵀ * multitermAdjoint A B R_k * R_r,
       ((multitermSylvesterKronecker A B * (R_r ⊗ₖ R_l))ᵀ *
          (multitermSylvesterKronecker A B * (R_r ⊗ₖ R_l))) *ᵥ α_k.vec =
          (multitermSylvesterKronecker A B * (R_r ⊗ₖ R_l))ᵀ *ᵥ R_k.vec,
       ∀ β : Matrix q_l q_r ℝ,
          ⟪R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ),
            multitermSylvesterMap A B (R_l * β * R_rᵀ)⟫_ℝ = 0,
       ∀ v : q_r × q_l → ℝ,
          (R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)).vec ⬝ᵥ
            (multitermSylvesterKronecker A B *ᵥ ((R_r ⊗ₖ R_l) *ᵥ v)) = 0] := by
  set L := multitermSylvesterMap A B
  set R_next := R_k - L (R_l * α_k * R_rᵀ)
  have hsplit : ∀ α : Matrix q_l q_r ℝ,
      R_k - L (R_l * α * R_rᵀ) = R_next + L (R_l * (α_k - α) * R_rᵀ) := fun α ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul, map_sub]; dsimp only [R_next]; abel
  tfae_have 2 ↔ 3 := by rw [projectedNormalOp_eq_double_sum, projectedAlphaRHS_def]
  tfae_have 2 ↔ 4 := by rw [← vec_inj, vec_projectedNormalOp, vec_projectedAlphaRHS]
  tfae_have 2 ↔ 5 := by
    refine ⟨fun h β ↦ by rw [frobenius_inner_sub_multitermSylvesterMap, h, sub_self,
      inner_zero_right], fun h ↦ ?_⟩
    have h0 := h (projectedAlphaRHS A B R_k R_l R_r - projectedNormalOp A B R_l R_r α_k)
    rw [frobenius_inner_sub_multitermSylvesterMap] at h0
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
  tfae_have 5 ↔ 6 := by
    refine ⟨fun h v ↦ ?_, fun h β ↦ ?_⟩
    · let β : Matrix q_l q_r ℝ := (vecLinearEquiv ℝ q_l q_r).symm v
      have hβ : β.vec = v := by
        simpa only [coe_vecLinearEquiv] using (vecLinearEquiv ℝ q_l q_r).apply_symm_apply v
      have h0 := h β
      rwa [frobenius_inner_eq_dotProduct_vec, vec_multitermSylvesterMap,
        vec_mul_transpose_eq_kronecker_mulVec, hβ] at h0
    · rw [frobenius_inner_eq_dotProduct_vec, vec_multitermSylvesterMap,
        vec_mul_transpose_eq_kronecker_mulVec]
      exact h β.vec
  tfae_have 5 → 1 := fun horth α ↦ by
    rw [hsplit α, norm_add_sq_real, horth (α_k - α)]
    nlinarith [sq_nonneg ‖L (R_l * (α_k - α) * R_rᵀ)‖]
  tfae_have 1 → 5 := by
    intro hmin β
    set g := ⟪R_next, L (R_l * β * R_rᵀ)⟫_ℝ
    set c := ‖L (R_l * β * R_rᵀ)‖ ^ 2
    have hc : 0 ≤ c := sq_nonneg _
    let t : ℝ := -g / (c + 1)
    have hle := hmin (α_k - t • β)
    have hsmul : L (R_l * (t • β) * R_rᵀ) = t • L (R_l * β * R_rᵀ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]
    rw [hsplit (α_k - t • β), sub_sub_cancel, hsmul, norm_add_sq_real,
      frobenius_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
    have hquad : 0 ≤ 2 * (t * g) + t ^ 2 * c := by linarith
    have hpos : 0 < c + 1 := by linarith
    have hmul : (2 * (t * g) + t ^ 2 * c) * (c + 1) ^ 2 = -(g ^ 2 * (c + 2)) := by
      dsimp [t]; field_simp [hpos.ne']; ring
    have hnonpos : 0 ≤ -(g ^ 2 * (c + 2)) := hmul ▸ mul_nonneg hquad (sq_nonneg (c + 1))
    nlinarith
  tfae_finish

/-- Minimizing `‖R_k - L(R_l * α * R_rᵀ)‖_F^2` is equivalent to solving the projected normal
equation `projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r`. -/
theorem ssmr_min_iff_projectedAlpha (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_k : Matrix m n ℝ) (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) (α_k : Matrix q_l q_r ℝ) :
    (∀ α : Matrix q_l q_r ℝ,
        ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ^ 2 ≤
          ‖R_k - multitermSylvesterMap A B (R_l * α * R_rᵀ)‖ ^ 2) ↔
      projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r :=
  (prop_alpha_tfae A B R_k R_l R_r α_k).out 1 2

/-- Solving `projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r` is equivalent
to Frobenius Petrov-Galerkin orthogonality of `R_k - L(R_l * α_k * R_rᵀ)` against
`L(R_l * β * R_rᵀ)` for all `β`. -/
theorem projectedAlpha_iff_orthog_frobenius (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_k : Matrix m n ℝ) (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) (α_k : Matrix q_l q_r ℝ) :
    projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r ↔
      ∀ β : Matrix q_l q_r ℝ,
        ⟪R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ),
          multitermSylvesterMap A B (R_l * β * R_rᵀ)⟫_ℝ = 0 :=
  (prop_alpha_tfae A B R_k R_l R_r α_k).out 2 5

/-- Solving `projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r` is equivalent
to Euclidean orthogonality of `vec(R_{k+1})` to `A_kron · Range(R_r ⊗ₖ R_l)`. -/
theorem projectedAlpha_iff_orthog_kronecker_range (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_k : Matrix m n ℝ) (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) (α_k : Matrix q_l q_r ℝ) :
    projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r ↔
      ∀ v : q_r × q_l → ℝ,
        (R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)).vec ⬝ᵥ
          (multitermSylvesterKronecker A B *ᵥ ((R_r ⊗ₖ R_l) *ᵥ v)) = 0 :=
  (prop_alpha_tfae A B R_k R_l R_r α_k).out 2 6

/-- Specialization of `ssmr_min_iff_projectedAlpha` to `residualPhi` along `lowRankUpdate`. -/
theorem ssmr_matrixResidual_min_iff_projectedAlpha {q : Type*} [Fintype q]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_k : Matrix m n ℝ)
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) (α_k : Matrix q_l q_r ℝ) :
    (∀ α : Matrix q_l q_r ℝ,
        residualPhi A B C D (lowRankUpdate X_k R_l α_k R_r) ≤
          residualPhi A B C D (lowRankUpdate X_k R_l α R_r)) ↔
      projectedNormalOp A B R_l R_r α_k =
        projectedAlphaRHS A B (matrixResidual A B C D X_k) R_l R_r := by
  simp only [residualPhi_lowRankUpdate_eq]
  exact ssmr_min_iff_projectedAlpha A B (matrixResidual A B C D X_k) R_l R_r α_k

/-- Pythagorean residual norm identity and inner-product reduction when `α_k` solves the projected
normal equation for `R_k`. -/
theorem norm_residual_lowRankUpdate_sq (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_k : Matrix m n ℝ) (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ) {α_k : Matrix q_l q_r ℝ}
    (hα : projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r) :
    let R_next := R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)
    ‖R_next‖ ^ 2 + ‖multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ^ 2 = ‖R_k‖ ^ 2 ∧
      ‖R_next‖ ^ 2 = ‖R_k‖ ^ 2 - ⟪R_k, multitermSylvesterMap A B (R_l * α_k * R_rᵀ)⟫_ℝ := by
  dsimp only
  set U := multitermSylvesterMap A B (R_l * α_k * R_rᵀ)
  set R_next := R_k - U
  have horth : ⟪R_next, U⟫_ℝ = 0 :=
    (projectedAlpha_iff_orthog_frobenius A B R_k R_l R_r α_k).mp hα α_k
  have hRk : R_k = R_next + U := (sub_add_cancel R_k U).symm
  have hpyth : ‖R_next‖ ^ 2 + ‖U‖ ^ 2 = ‖R_k‖ ^ 2 := by rw [hRk, norm_add_sq_real, horth]; ring
  have hinner : ⟪R_k, U⟫_ℝ = ‖U‖ ^ 2 := by
    rw [hRk, inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq]
  exact ⟨hpyth, by linarith⟩

/-- Pythagorean residual norm identity and monotone non-increase for `matrixResidual` across a
low-rank update `lowRankUpdate X_k V_l α_k V_r`. -/
theorem norm_matrixResidual_lowRankUpdate_sq {q : Type*} [Fintype q]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_k : Matrix m n ℝ)
    (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) {α_k : Matrix q_l q_r ℝ}
    (hα : projectedNormalOp A B V_l V_r α_k =
      projectedAlphaRHS A B (matrixResidual A B C D X_k) V_l V_r) :
    ‖matrixResidual A B C D (lowRankUpdate X_k V_l α_k V_r)‖ ^ 2 +
        ‖multitermSylvesterMap A B (V_l * α_k * V_rᵀ)‖ ^ 2 =
      ‖matrixResidual A B C D X_k‖ ^ 2 ∧
      ‖matrixResidual A B C D (lowRankUpdate X_k V_l α_k V_r)‖ ≤
        ‖matrixResidual A B C D X_k‖ := by
  rw [matrixResidual_lowRankUpdate]
  have h := (norm_residual_lowRankUpdate_sq A B (matrixResidual A B C D X_k) V_l V_r hα).1
  refine ⟨h, ?_⟩
  have hle : ‖matrixResidual A B C D X_k - multitermSylvesterMap A B (V_l * α_k * V_rᵀ)‖ ^ 2 ≤
      ‖matrixResidual A B C D X_k‖ ^ 2 := by
    nlinarith [sq_nonneg ‖multitermSylvesterMap A B (V_l * α_k * V_rᵀ)‖]
  nlinarith [norm_nonneg (matrixResidual A B C D X_k -
    multitermSylvesterMap A B (V_l * α_k * V_rᵀ)), norm_nonneg (matrixResidual A B C D X_k)]

private theorem frobenius_inner_projectedNormalOp_pos
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    {R_l : Matrix m q_l ℝ} {R_r : Matrix n q_r ℝ}
    (hL : Function.Injective (multitermSylvesterMap A B))
    (hRl : Function.Injective R_l.mulVec) (hRr : Function.Injective R_r.mulVec)
    {α : Matrix q_l q_r ℝ} (hα : α ≠ 0) :
    0 < ⟪α, projectedNormalOp A B R_l R_r α⟫_ℝ := by
  have hmul : R_l * α * R_rᵀ ≠ 0 := fun h0 ↦ hα (twoSidedMul_injective hRl hRr (by simp [h0]))
  have hLne : multitermSylvesterMap A B (R_l * α * R_rᵀ) ≠ 0 :=
    fun h0 ↦ hmul (hL (by simpa only [map_zero] using h0))
  rw [frobenius_inner_projectedNormalOp, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hLne)

/-- Under injectivity of `multitermSylvesterMap A B` and full column rank of `R_l` and `R_r`,
`projectedNormalOp A B R_l R_r` is bijective. -/
theorem bijective_projectedNormalOp {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    {R_l : Matrix m q_l ℝ} {R_r : Matrix n q_r ℝ}
    (hL : Function.Injective (multitermSylvesterMap A B))
    (hRl : Function.Injective R_l.mulVec) (hRr : Function.Injective R_r.mulVec) :
    Function.Bijective (projectedNormalOp A B R_l R_r) :=
  bijective_of_frobenius_inner_pos fun _ hα ↦ frobenius_inner_projectedNormalOp_pos hL hRl hRr hα

/-- Under injectivity of `multitermSylvesterMap A B` and full column rank of `R_l` and `R_r`, the
vectorized normal matrix `(A_kron * (R_r ⊗ₖ R_l))ᵀ * (A_kron * (R_r ⊗ₖ R_l))` is `PosDef`. -/
theorem posDef_kronecker_normal_matrix {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    {R_l : Matrix m q_l ℝ} {R_r : Matrix n q_r ℝ}
    (hL : Function.Injective (multitermSylvesterMap A B))
    (hRl : Function.Injective R_l.mulVec) (hRr : Function.Injective R_r.mulVec) :
    ((multitermSylvesterKronecker A B * (R_r ⊗ₖ R_l))ᵀ *
      (multitermSylvesterKronecker A B * (R_r ⊗ₖ R_l))).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_transpose], fun v hv ↦ ?_⟩
  let α : Matrix q_l q_r ℝ := (vecLinearEquiv ℝ q_l q_r).symm v
  have hαvec : α.vec = v := by
    simpa only [coe_vecLinearEquiv] using (vecLinearEquiv ℝ q_l q_r).apply_symm_apply v
  have hpos := frobenius_inner_projectedNormalOp_pos hL hRl hRr (α := α) fun h0 ↦
    hv (by rw [← hαvec, h0, vec_zero])
  rw [frobenius_inner_eq_dotProduct_vec, vec_projectedNormalOp, hαvec] at hpos
  simpa only [star_trivial] using hpos

/-- Existence and uniqueness of the solution `α_k` to the projected normal equation for `R_k`
under injectivity of `multitermSylvesterMap A B` and full column rank of `R_l` and `R_r`. -/
theorem existsUnique_projectedAlpha {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    {R_l : Matrix m q_l ℝ} {R_r : Matrix n q_r ℝ}
    (hL : Function.Injective (multitermSylvesterMap A B))
    (hRl : Function.Injective R_l.mulVec) (hRr : Function.Injective R_r.mulVec)
    (R_k : Matrix m n ℝ) :
    ∃! α_k : Matrix q_l q_r ℝ,
      projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r :=
  (bijective_projectedNormalOp hL hRl hRr).existsUnique (projectedAlphaRHS A B R_k R_l R_r)

/-- Existence and uniqueness of the global Frobenius residual minimizer `α_k` under injectivity of
`multitermSylvesterMap A B` and full column rank of `R_l` and `R_r`. -/
theorem existsUnique_ssmr_minimizer {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    {R_l : Matrix m q_l ℝ} {R_r : Matrix n q_r ℝ}
    (hL : Function.Injective (multitermSylvesterMap A B))
    (hRl : Function.Injective R_l.mulVec) (hRr : Function.Injective R_r.mulVec)
    (R_k : Matrix m n ℝ) :
    ∃! α_k : Matrix q_l q_r ℝ,
      ∀ α : Matrix q_l q_r ℝ,
        ‖R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ)‖ ^ 2 ≤
          ‖R_k - multitermSylvesterMap A B (R_l * α * R_rᵀ)‖ ^ 2 := by
  simp only [ssmr_min_iff_projectedAlpha]
  exact existsUnique_projectedAlpha hL hRl hRr R_k

end PropAlpha

/-! ### 3. `SS-GCR(1)` direction updates and `L* L`-orthogonality -/

section SSGCRDirection

/-- General multi-direction matrix update `R_next + ∑ j ∈ S, P_l j * β j * (P_r j)ᵀ` over a finite
window `S` of previous factored directions. -/
def multitermDirUpdate {J m n : Type*} {q_l q_r : J → Type*}
    [∀ j, Fintype (q_l j)] [∀ j, Fintype (q_r j)] (R_next : Matrix m n ℝ) (S : Finset J)
    (P_l : ∀ j, Matrix m (q_l j) ℝ) (β : ∀ j, Matrix (q_l j) (q_r j) ℝ)
    (P_r : ∀ j, Matrix n (q_r j) ℝ) : Matrix m n ℝ :=
  R_next + ∑ j ∈ S, P_l j * β j * (P_r j)ᵀ

/-- Definitional expansion of `multitermDirUpdate`. -/
theorem multitermDirUpdate_def {J m n : Type*} {q_l q_r : J → Type*}
    [∀ j, Fintype (q_l j)] [∀ j, Fintype (q_r j)] (R_next : Matrix m n ℝ) (S : Finset J)
    (P_l : ∀ j, Matrix m (q_l j) ℝ) (β : ∀ j, Matrix (q_l j) (q_r j) ℝ)
    (P_r : ∀ j, Matrix n (q_r j) ℝ) :
    multitermDirUpdate R_next S P_l β P_r = R_next + ∑ j ∈ S, P_l j * β j * (P_r j)ᵀ := by rfl

/-- Over an empty direction window, `multitermDirUpdate` returns `R_next`. -/
@[simp]
theorem multitermDirUpdate_empty {J m n : Type*} {q_l q_r : J → Type*}
    [∀ j, Fintype (q_l j)] [∀ j, Fintype (q_r j)] (R_next : Matrix m n ℝ)
    (P_l : ∀ j, Matrix m (q_l j) ℝ) (β : ∀ j, Matrix (q_l j) (q_r j) ℝ)
    (P_r : ∀ j, Matrix n (q_r j) ℝ) :
    multitermDirUpdate R_next ∅ P_l β P_r = R_next := by simp [multitermDirUpdate]

/-- Single-term `SS-GCR(1)` matrix direction update `P_{k+1} = R_{k+1} + P_l * β_k * P_rᵀ`. -/
def ssgcrDirUpdate {m n q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (R_next : Matrix m n ℝ) (P_l : Matrix m q_l ℝ)
    (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ) : Matrix m n ℝ :=
  R_next + P_l * β_k * P_rᵀ

/-- Definitional expansion of `ssgcrDirUpdate`. -/
theorem ssgcrDirUpdate_def {m n q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (R_next : Matrix m n ℝ) (P_l : Matrix m q_l ℝ)
    (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ) :
    ssgcrDirUpdate R_next P_l β_k P_r = R_next + P_l * β_k * P_rᵀ := by rfl

/-- Zero direction coefficient leaves `R_next` unchanged under `ssgcrDirUpdate`. -/
@[simp]
theorem ssgcrDirUpdate_zero {m n q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (R_next : Matrix m n ℝ) (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) :
    ssgcrDirUpdate R_next P_l 0 P_r = R_next := by simp [ssgcrDirUpdate]

/-- `ssgcrDirUpdate` coincides with `lowRankUpdate` applied to `R_next`. -/
theorem ssgcrDirUpdate_eq_lowRankUpdate {m n q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (R_next : Matrix m n ℝ) (P_l : Matrix m q_l ℝ)
    (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ) :
    ssgcrDirUpdate R_next P_l β_k P_r = lowRankUpdate R_next P_l β_k P_r := by
  rw [ssgcrDirUpdate_def, lowRankUpdate_def]

/-- `ssgcrDirUpdate` is the singleton-window specialization of `multitermDirUpdate`. -/
theorem multitermDirUpdate_singleton {J m n q_l q_r : Type*} [Fintype q_l] [Fintype q_r]
    (R_next : Matrix m n ℝ) (j₀ : J)
    (P_l : Matrix m q_l ℝ) (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ) :
    multitermDirUpdate R_next {j₀} (fun _ ↦ P_l) (fun _ ↦ β_k) (fun _ ↦ P_r) =
      ssgcrDirUpdate R_next P_l β_k P_r := by simp [multitermDirUpdate, ssgcrDirUpdate]

end SSGCRDirection

section SSGCROrthogonality

variable {ι m n q_l q_r : Type*} [Fintype ι] [Fintype m] [Fintype n]
  [Fintype q_l] [Fintype q_r]

/-- Three-way equivalence for `SS-GCR(1)` direction orthogonalization:
(1) two-sided projected `L* L`-orthogonality `P_lᵀ * L*(L(P_{k+1})) * P_r = 0`,
(2) Frobenius orthogonality `⟪L(P_{k+1}), L(P_l * γ * P_rᵀ)⟫_ℝ = 0` for all `γ`, and
(3) the projected normal equation `projectedNormalOp A B P_l P_r β_k = projectedBetaRHS ...`. -/
theorem ssgcr_orthog_tfae (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_next : Matrix m n ℝ) (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) (β_k : Matrix q_l q_r ℝ) :
    List.TFAE
      [P_lᵀ * multitermAdjoint A B
          (multitermSylvesterMap A B (ssgcrDirUpdate R_next P_l β_k P_r)) * P_r = 0,
       ∀ γ : Matrix q_l q_r ℝ,
          ⟪multitermSylvesterMap A B (ssgcrDirUpdate R_next P_l β_k P_r),
            multitermSylvesterMap A B (P_l * γ * P_rᵀ)⟫_ℝ = 0,
       projectedNormalOp A B P_l P_r β_k = projectedBetaRHS A B R_next P_l P_r] := by
  set P_next := ssgcrDirUpdate R_next P_l β_k P_r
  have hinner : ∀ γ : Matrix q_l q_r ℝ,
      ⟪multitermSylvesterMap A B P_next, multitermSylvesterMap A B (P_l * γ * P_rᵀ)⟫_ℝ =
        ⟪γ, P_lᵀ * multitermAdjoint A B (multitermSylvesterMap A B P_next) * P_r⟫_ℝ := fun γ ↦ by
    rw [real_inner_comm, frobenius_inner_multitermAdjoint, frobenius_inner_twoSided_mul]
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h γ ↦ by rw [hinner, h, inner_zero_right], fun h ↦ ?_⟩
    have hM := h (P_lᵀ * multitermAdjoint A B (multitermSylvesterMap A B P_next) * P_r)
    rw [hinner] at hM
    exact inner_self_eq_zero.mp hM
  tfae_have 1 ↔ 3 := by
    have hexp : P_lᵀ * multitermAdjoint A B (multitermSylvesterMap A B P_next) * P_r =
        P_lᵀ * multitermAdjoint A B (multitermSylvesterMap A B R_next) * P_r +
          projectedNormalOp A B P_l P_r β_k := by
      simp only [P_next, ssgcrDirUpdate_def, map_add, Matrix.mul_add, Matrix.add_mul,
        projectedNormalOp_apply]
    rw [hexp, projectedBetaRHS_def]
    exact ⟨eq_neg_of_add_eq_zero_right, fun h ↦ by rw [h, add_neg_cancel]⟩
  tfae_finish

/-- Equivalence of both `SS-GCR(1)` orthogonality formulations with the projected equation for
`β_k`. -/
theorem ssgcr_orthog_iff_projectedBeta (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_next : Matrix m n ℝ) (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) (β_k : Matrix q_l q_r ℝ) :
    (P_lᵀ * multitermAdjoint A B
        (multitermSylvesterMap A B (ssgcrDirUpdate R_next P_l β_k P_r)) * P_r = 0 ↔
      projectedNormalOp A B P_l P_r β_k = projectedBetaRHS A B R_next P_l P_r) ∧
    ((∀ γ : Matrix q_l q_r ℝ,
        ⟪multitermSylvesterMap A B (ssgcrDirUpdate R_next P_l β_k P_r),
          multitermSylvesterMap A B (P_l * γ * P_rᵀ)⟫_ℝ = 0) ↔
      projectedNormalOp A B P_l P_r β_k = projectedBetaRHS A B R_next P_l P_r) :=
  ⟨(ssgcr_orthog_tfae A B R_next P_l P_r β_k).out 1 3,
    (ssgcr_orthog_tfae A B R_next P_l P_r β_k).out 2 3⟩

/-- When `P_k = P_l * P_rᵀ` has matching factor column type `q`, solving the projected equation for
`β_k` implies both `L(P_{k+1}) ⊥ L(P_l * P_rᵀ)` and `P_{k+1} ⊥ L*(L(P_l * P_rᵀ))`. -/
theorem ssgcr_dir_frobenius_orthog {q : Type*} [Fintype q]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_next : Matrix m n ℝ) (P_l : Matrix m q ℝ) (P_r : Matrix n q ℝ) {β_k : Matrix q q ℝ}
    (hβ : projectedNormalOp A B P_l P_r β_k = projectedBetaRHS A B R_next P_l P_r) :
    ⟪multitermSylvesterMap A B (ssgcrDirUpdate R_next P_l β_k P_r),
        multitermSylvesterMap A B (P_l * P_rᵀ)⟫_ℝ = 0 ∧
      ⟪ssgcrDirUpdate R_next P_l β_k P_r,
        multitermAdjoint A B (multitermSylvesterMap A B (P_l * P_rᵀ))⟫_ℝ = 0 := by
  classical
  have h1 : ⟪multitermSylvesterMap A B (ssgcrDirUpdate R_next P_l β_k P_r),
      multitermSylvesterMap A B (P_l * P_rᵀ)⟫_ℝ = 0 := by
    simpa only [Matrix.mul_one] using
      (ssgcr_orthog_iff_projectedBeta A B R_next P_l P_r β_k).2.mpr hβ (1 : Matrix q q ℝ)
  exact ⟨h1, by rwa [← frobenius_inner_multitermAdjoint]⟩

/-- Existence and uniqueness of the `SS-GCR(1)` orthogonalization coefficient `β_k` under
injectivity of `multitermSylvesterMap A B` and full column rank of `P_l` and `P_r`. -/
theorem existsUnique_projectedBeta {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    {P_l : Matrix m q_l ℝ} {P_r : Matrix n q_r ℝ}
    (hL : Function.Injective (multitermSylvesterMap A B))
    (hPl : Function.Injective P_l.mulVec) (hPr : Function.Injective P_r.mulVec)
    (R_next : Matrix m n ℝ) :
    ∃! β_k : Matrix q_l q_r ℝ,
      projectedNormalOp A B P_l P_r β_k = projectedBetaRHS A B R_next P_l P_r :=
  (bijective_projectedNormalOp hL hPl hPr).existsUnique (projectedBetaRHS A B R_next P_l P_r)

end SSGCROrthogonality

/-! ### 4. Gradient pairing identities, Proposition 3.2, and nonsymmetric descent -/

section DescentDirectionAnalysis

variable {ι m n q q_l q_r : Type*} [Fintype ι] [Fintype m] [Fintype n]
  [Fintype q] [Fintype q_l] [Fintype q_r]

/-- The Kronecker matrix `multitermSylvesterKronecker A B` is symmetric if and only if
`multitermAdjoint A B = multitermSylvesterMap A B` (`main_rev.tex`, Proposition 3.2, line 482). -/
theorem isSymm_multitermSylvesterKronecker_iff_adjoint_eq
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) :
    (multitermSylvesterKronecker A B).IsSymm ↔
      multitermAdjoint A B = multitermSylvesterMap A B := by
  constructor
  · intro hSymm
    exact LinearMap.ext fun X ↦ vec_inj.mp (by
      rw [vec_multitermAdjoint, vec_multitermSylvesterMap, hSymm.eq])
  · intro hEq
    classical
    rw [IsSymm]
    ext p q
    have hX : ∀ v : n × m → ℝ,
        (multitermSylvesterKronecker A B)ᵀ *ᵥ v =
          multitermSylvesterKronecker A B *ᵥ v := fun v ↦ by
      let X : Matrix m n ℝ := (vecLinearEquiv ℝ m n).symm v
      have hXvec : X.vec = v := by
        simpa only [coe_vecLinearEquiv] using (vecLinearEquiv ℝ m n).apply_symm_apply v
      have hmap := congrArg Matrix.vec (LinearMap.congr_fun hEq X)
      rwa [vec_multitermAdjoint, vec_multitermSylvesterMap, hXvec] at hmap
    simpa [mulVec_single] using congrFun (hX (Pi.single q 1)) p

/-- Exact Frobenius pairing of `residualPhiGrad` at `X_next` with `multitermAdjoint A B P_next`
for `P_next = ssgcrDirUpdate (matrixResidual A B C D X_next) P_l β_k P_r`, exhibiting the
operator order `multitermSylvesterMap A B (multitermAdjoint A B P_next)` inside the trace term. -/
theorem inner_residualPhiGrad_multitermAdjoint_ssgcrDir
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_next : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ) :
    let R_next := matrixResidual A B C D X_next
    let P_next := ssgcrDirUpdate R_next P_l β_k P_r
    ⟪residualPhiGrad A B C D X_next, multitermAdjoint A B P_next⟫_ℝ =
      -2 * ‖multitermAdjoint A B P_next‖ ^ 2 +
        2 * (β_kᵀ *
          (P_lᵀ * multitermSylvesterMap A B (multitermAdjoint A B P_next) * P_r)).trace := by
  dsimp only
  set R_next := matrixResidual A B C D X_next
  set P_next := ssgcrDirUpdate R_next P_l β_k P_r
  have hR : R_next = P_next - P_l * β_k * P_rᵀ := by simp [P_next, ssgcrDirUpdate_def]
  have htrace : ⟪multitermAdjoint A B (P_l * β_k * P_rᵀ), multitermAdjoint A B P_next⟫_ℝ =
      (β_kᵀ * (P_lᵀ * multitermSylvesterMap A B (multitermAdjoint A B P_next) * P_r)).trace := by
    rw [frobenius_inner_multitermAdjoint_left, frobenius_inner_twoSided_mul,
      frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
  rw [residualPhiGrad_def, frobenius_inner_smul_left, conj_trivial]
  change -2 * ⟪multitermAdjoint A B R_next, multitermAdjoint A B P_next⟫_ℝ = _
  conv_lhs => rw [hR]
  rw [map_sub, inner_sub_left, real_inner_self_eq_norm_sq, htrace]
  ring

/-- If `P_lᵀ * L(L*(P_next)) * P_r = 0` and `L*(P_next) ≠ 0`, then `L*(P_next)` is a strict
descent direction for `residualPhi` at `X_next`. -/
theorem descent_direction_adjoint_of_llstar_orthog
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_next : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ)
    (hOrth : P_lᵀ * multitermSylvesterMap A B
      (multitermAdjoint A B
        (ssgcrDirUpdate (matrixResidual A B C D X_next) P_l β_k P_r)) * P_r = 0)
    (hNe : multitermAdjoint A B
      (ssgcrDirUpdate (matrixResidual A B C D X_next) P_l β_k P_r) ≠ 0) :
    let P_next := ssgcrDirUpdate (matrixResidual A B C D X_next) P_l β_k P_r
    ⟪residualPhiGrad A B C D X_next, multitermAdjoint A B P_next⟫_ℝ =
        -2 * ‖multitermAdjoint A B P_next‖ ^ 2 ∧
      ⟪residualPhiGrad A B C D X_next, multitermAdjoint A B P_next⟫_ℝ < 0 := by
  dsimp only
  set P_next := ssgcrDirUpdate (matrixResidual A B C D X_next) P_l β_k P_r
  have heq : ⟪residualPhiGrad A B C D X_next, multitermAdjoint A B P_next⟫_ℝ =
      -2 * ‖multitermAdjoint A B P_next‖ ^ 2 := by
    rw [inner_residualPhiGrad_multitermAdjoint_ssgcrDir, hOrth, Matrix.mul_zero, trace_zero]; ring
  have hpos : 0 < ‖multitermAdjoint A B P_next‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hNe)
  exact ⟨heq, by linarith⟩

/-- If `multitermSylvesterMap A B` commutes with `multitermAdjoint A B`, `β_k` solves the
`SS-GCR(1)` projected equation, and `L*(P_next) ≠ 0`, then `L*(P_next)` is a strict descent
direction for `residualPhi` at `X_next`. -/
theorem descent_direction_adjoint_of_normal
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_next : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ)
    (hNormal : (multitermSylvesterMap A B).comp (multitermAdjoint A B) =
      (multitermAdjoint A B).comp (multitermSylvesterMap A B))
    (hβ : projectedNormalOp A B P_l P_r β_k =
      projectedBetaRHS A B (matrixResidual A B C D X_next) P_l P_r)
    (hNe : multitermAdjoint A B
      (ssgcrDirUpdate (matrixResidual A B C D X_next) P_l β_k P_r) ≠ 0) :
    let P_next := ssgcrDirUpdate (matrixResidual A B C D X_next) P_l β_k P_r
    ⟪residualPhiGrad A B C D X_next, multitermAdjoint A B P_next⟫_ℝ =
        -2 * ‖multitermAdjoint A B P_next‖ ^ 2 ∧
      ⟪residualPhiGrad A B C D X_next, multitermAdjoint A B P_next⟫_ℝ < 0 := by
  set R_next := matrixResidual A B C D X_next
  set P_next := ssgcrDirUpdate R_next P_l β_k P_r
  have hcomm : multitermSylvesterMap A B (multitermAdjoint A B P_next) =
      multitermAdjoint A B (multitermSylvesterMap A B P_next) := LinearMap.congr_fun hNormal P_next
  have hL2 := (ssgcr_orthog_iff_projectedBeta A B R_next P_l P_r β_k).1.mpr hβ
  exact descent_direction_adjoint_of_llstar_orthog A B C D X_next P_l β_k P_r
    (by rw [hcomm, hL2]) hNe

/-- **Proposition 3.2** (`main_rev.tex`, lines 473–505):
when `multitermAdjoint A B = multitermSylvesterMap A B`, `β_k` solves the `SS-GCR(1)` projected
equation, and `L(P_{k+1}) ≠ 0`, then `L(P_{k+1})` is a strict descent direction for `residualPhi`
at `X_{k+1}`. -/
theorem prop_3_2_descent_direction
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_next : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (β_k : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ)
    (hSymm : multitermAdjoint A B = multitermSylvesterMap A B)
    (hβ : projectedNormalOp A B P_l P_r β_k =
      projectedBetaRHS A B (matrixResidual A B C D X_next) P_l P_r)
    (hNe : multitermSylvesterMap A B
      (ssgcrDirUpdate (matrixResidual A B C D X_next) P_l β_k P_r) ≠ 0) :
    let P_next := ssgcrDirUpdate (matrixResidual A B C D X_next) P_l β_k P_r
    ⟪residualPhiGrad A B C D X_next, multitermSylvesterMap A B P_next⟫_ℝ =
        -2 * ‖multitermSylvesterMap A B P_next‖ ^ 2 ∧
      ⟪residualPhiGrad A B C D X_next, multitermSylvesterMap A B P_next⟫_ℝ < 0 := by
  dsimp only
  have h := descent_direction_adjoint_of_normal A B C D X_next P_l β_k P_r
    (by rw [hSymm]) hβ (by rw [hSymm]; exact hNe)
  dsimp only at h
  rwa [hSymm] at h

/-- Exact Frobenius pairing of `residualPhiGrad` at `X_next = lowRankUpdate X_k P_l α_k P_r` with
`P_next = ssgcrDirUpdate R_next P_l β_k P_r` whenever `α_k` solves the projected normal equation
at step `k` (for any `β_k`). -/
theorem inner_residualPhiGrad_ssgcrDir_of_projectedAlpha
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_k : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) {α_k : Matrix q_l q_r ℝ}
    (hα : projectedNormalOp A B P_l P_r α_k =
      projectedAlphaRHS A B (matrixResidual A B C D X_k) P_l P_r)
    (β_k : Matrix q_l q_r ℝ) :
    let X_next := lowRankUpdate X_k P_l α_k P_r
    let R_next := matrixResidual A B C D X_next
    let P_next := ssgcrDirUpdate R_next P_l β_k P_r
    ⟪residualPhiGrad A B C D X_next, P_next⟫_ℝ =
      -2 * ⟪R_next, multitermSylvesterMap A B R_next⟫_ℝ := by
  dsimp only
  set R_k := matrixResidual A B C D X_k
  set R_next := matrixResidual A B C D (lowRankUpdate X_k P_l α_k P_r)
  have horth : ⟪R_next, multitermSylvesterMap A B (P_l * β_k * P_rᵀ)⟫_ℝ = 0 := by
    rw [show R_next = R_k - multitermSylvesterMap A B (P_l * α_k * P_rᵀ) from
      matrixResidual_lowRankUpdate A B C D X_k P_l α_k P_r]
    exact (projectedAlpha_iff_orthog_frobenius A B R_k P_l P_r α_k).mp hα β_k
  rw [residualPhiGrad_def, frobenius_inner_smul_left, conj_trivial,
    frobenius_inner_multitermAdjoint_left, ssgcrDirUpdate_def, map_add, inner_add_right, horth]
  ring

/-- For any nonsymmetric strictly accretive multiterm equation, if `α_k` solves the projected
normal equation at step `k` and `R_next ≠ 0`, then `P_next = ssgcrDirUpdate R_next P_l β_k P_r`
is a strict descent direction for `residualPhi` at `X_next`. -/
theorem descent_direction_self_of_strictlyAccretive [DecidableEq m] [DecidableEq n]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hAcc : (multitermSylvesterKronecker A B).IsStrictlyAccretive)
    (C : Matrix m q ℝ) (D : Matrix n q ℝ) (X_k : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) {α_k : Matrix q_l q_r ℝ}
    (hα : projectedNormalOp A B P_l P_r α_k =
      projectedAlphaRHS A B (matrixResidual A B C D X_k) P_l P_r)
    (β_k : Matrix q_l q_r ℝ)
    (hR : matrixResidual A B C D (lowRankUpdate X_k P_l α_k P_r) ≠ 0) :
    let X_next := lowRankUpdate X_k P_l α_k P_r
    let R_next := matrixResidual A B C D X_next
    let P_next := ssgcrDirUpdate R_next P_l β_k P_r
    ⟪residualPhiGrad A B C D X_next, P_next⟫_ℝ =
        -2 * ⟪R_next, multitermSylvesterMap A B R_next⟫_ℝ ∧
      ⟪residualPhiGrad A B C D X_next, P_next⟫_ℝ < 0 := by
  dsimp only
  have heq := inner_residualPhiGrad_ssgcrDir_of_projectedAlpha A B C D X_k P_l P_r hα β_k
  dsimp only at heq
  have hpos := frobenius_inner_pos_of_strictlyAccretive hAcc hR
  exact ⟨heq, by linarith⟩

end DescentDirectionAnalysis

/-! ### 5. Explicit 3-term nonsymmetric strictly accretive witness -/

section ThreeTermWitness

private def ceM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, -6], ![-1, 5]]

private def ceA : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![-1, -2], ![1, 1]]
  | 1 => Matrix.of ![![3, 0], ![-2, 1]]
  | 2 => Matrix.of ![![1, -4], ![0, 3]]

private def ceB : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![1, 0], ![2, 1]]
  | 1 => Matrix.of ![![1, 0], ![1, 1]]
  | 2 => Matrix.of ![![1, 0], ![-1, 1]]

private def ceC : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-3], ![-1]]

private def ceD : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]

private theorem ce_kronecker_eq :
    multitermSylvesterKronecker ceA ceB = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ceM := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [multitermSylvesterKronecker_apply, Fin.sum_univ_three,
      ceA, ceB, ceM, kroneckerMap_apply] <;> norm_num

private theorem ce_map_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    multitermSylvesterMap ceA ceB X = ceM * X := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [multitermSylvesterMap_apply, Fin.sum_univ_three, Matrix.mul_apply,
      Fin.sum_univ_two, ceA, ceB, ceM] <;> ring

private theorem ce_adj_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    multitermAdjoint ceA ceB X = ceMᵀ * X := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [multitermAdjoint_apply, Fin.sum_univ_three, Matrix.mul_apply,
      Fin.sum_univ_two, ceA, ceB, ceM] <;> ring

private theorem ceM_strictlyAccretive : ceM.IsStrictlyAccretive := by
  rw [isStrictlyAccretive_real_iff_dotProduct]
  intro v hv
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; exact hv (by ext i; fin_cases i <;> simp [h])
  have hdot : v ⬝ᵥ (ceM *ᵥ v) =
      3 * (v 0 - (7 / 6 : ℝ) * v 1) ^ 2 + (11 / 12 : ℝ) * v 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, ceM]; ring
  rw [hdot]
  rcases hv01 with hv0 | hv1
  · by_cases h1 : v 1 = 0
    · rw [h1]; linarith [sq_pos_of_ne_zero hv0]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 - (7 / 6 : ℝ) * v 1)]
  · nlinarith [sq_pos_of_ne_zero hv1, sq_nonneg (v 0 - (7 / 6 : ℝ) * v 1)]

private theorem injective_mulVec_col_fin_two {V : Matrix (Fin 2) (Fin 1) ℝ} (h0 : V 0 0 ≠ 0) :
    Function.Injective V.mulVec := fun u w huw ↦ by
  ext j; fin_cases j
  have hrow := congrFun huw 0
  simp only [mulVec, dotProduct, Fin.sum_univ_one] at hrow
  exact mul_left_cancel₀ h0 hrow

/-- Explicit 3-term nonsymmetric strictly accretive multiterm equation on `Matrix (Fin 2) (Fin 2) ℝ`
with full-column-rank factors `C, D : Matrix (Fin 2) (Fin 1) ℝ`, witnessing non-vacuity and
sharpness of the symmetry and normality hypotheses in `prop_3_2_descent_direction` and
`descent_direction_adjoint_of_normal`: the first exact `SS-GCR(1)` step produces `P₁` satisfying
`L*(P₁) ≠ 0`, `⟪∇Φ(X₁), L*(P₁)⟫_ℝ = 99792 / 2197 > 0`, and `⟪∇Φ(X₁), P₁⟫_ℝ < 0`. -/
theorem exists_threeTerm_nonsymm_ssgcr_witness :
    ∃ (A B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (C D R₁_l R₁_r P₁_l P₁_r : Matrix (Fin 2) (Fin 1) ℝ)
      (α₀ β₀ : Matrix (Fin 1) (Fin 1) ℝ),
      let X₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
      let R₀ := matrixResidual A B C D X₀
      let X₁ := lowRankUpdate X₀ C α₀ D
      let R₁ := matrixResidual A B C D X₁
      let P₁ := ssgcrDirUpdate R₁ C β₀ D
      (multitermSylvesterKronecker A B).IsStrictlyAccretive ∧
      Function.Bijective (multitermSylvesterMap A B) ∧
      (∀ i, ¬ (A i).IsSymm) ∧ (∀ i, ¬ (B i).IsSymm) ∧
      ¬ (multitermSylvesterKronecker A B).IsSymm ∧
      Function.Injective C.mulVec ∧ Function.Injective D.mulVec ∧ R₀ ≠ 0 ∧
      (projectedNormalOp A B C D α₀ = projectedAlphaRHS A B R₀ C D ∧
        ∀ α', projectedNormalOp A B C D α' = projectedAlphaRHS A B R₀ C D → α' = α₀) ∧
      R₁ = R₁_l * R₁_rᵀ ∧ Function.Injective R₁_l.mulVec ∧ Function.Injective R₁_r.mulVec ∧
      R₁ ≠ 0 ∧
      (projectedNormalOp A B C D β₀ = projectedBetaRHS A B R₁ C D ∧
        ∀ β', projectedNormalOp A B C D β' = projectedBetaRHS A B R₁ C D → β' = β₀) ∧
      Cᵀ * multitermAdjoint A B (multitermSylvesterMap A B P₁) * D = 0 ∧
      P₁ = P₁_l * P₁_rᵀ ∧ Function.Injective P₁_l.mulVec ∧ Function.Injective P₁_r.mulVec ∧
      P₁ ≠ 0 ∧ multitermAdjoint A B P₁ ≠ 0 ∧
      ⟪residualPhiGrad A B C D X₁, multitermAdjoint A B P₁⟫_ℝ = 99792 / 2197 ∧
      0 < ⟪residualPhiGrad A B C D X₁, multitermAdjoint A B P₁⟫_ℝ ∧
      ⟪residualPhiGrad A B C D X₁, P₁⟫_ℝ < 0 := by
  let R₁_l : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-6 / 13], ![9 / 13]]
  let P₁_l : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![264 / 169], ![231 / 169]]
  let α₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![11 / 13]]
  let β₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-114 / 169]]
  have hAcc : (multitermSylvesterKronecker ceA ceB).IsStrictlyAccretive :=
    ce_kronecker_eq ▸ isStrictlyAccretive_one_kronecker ceM_strictlyAccretive
  have hBij := bijective_multitermSylvesterMap_of_strictlyAccretive hAcc
  have hC_inj := injective_mulVec_col_fin_two (V := ceC) (by norm_num [ceC])
  have hD_inj := injective_mulVec_col_fin_two (V := ceD) (by norm_num [ceD])
  have hR₁l_inj := injective_mulVec_col_fin_two (V := R₁_l) (by norm_num [R₁_l])
  have hP₁l_inj := injective_mulVec_col_fin_two (V := P₁_l) (by norm_num [P₁_l])
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let R₀ := matrixResidual ceA ceB ceC ceD X₀
  let X₁ := lowRankUpdate X₀ ceC α₀ ceD
  let R₁ := matrixResidual ceA ceB ceC ceD X₁
  let P₁ := ssgcrDirUpdate R₁ ceC β₀ ceD
  have hR₀_eq : R₀ = ceC * ceDᵀ := matrixResidual_zero_right ceA ceB ceC ceD
  have hα₀ : projectedNormalOp ceA ceB ceC ceD α₀ = projectedAlphaRHS ceA ceB R₀ ceC ceD := by
    rw [projectedNormalOp_apply, projectedAlphaRHS_def, hR₀_eq, ce_map_eq, ce_adj_eq, ce_adj_eq]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, ceC, ceD, ceM, α₀, vecHead, Function.swap]
    norm_num
  have hα_uniq : ∀ α', projectedNormalOp ceA ceB ceC ceD α' =
      projectedAlphaRHS ceA ceB R₀ ceC ceD → α' = α₀ :=
    fun _ h ↦ (existsUnique_projectedAlpha hBij.1 hC_inj hD_inj R₀).unique h hα₀
  have hR₁_eq : R₁ = R₁_l * ceDᵀ := by
    change matrixResidual ceA ceB ceC ceD (lowRankUpdate 0 ceC α₀ ceD) = _
    rw [matrixResidual_lowRankUpdate, matrixResidual_zero_right, ce_map_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceC, ceD, ceM, α₀, R₁_l, vecHead, Function.swap] <;> norm_num
  have hR₁_ne : R₁ ≠ 0 := by
    intro h0; change R₁ = 0 at h0; rw [hR₁_eq] at h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [R₁_l, ceD, vecHead, Function.swap] at h00
  have hβ₀ : projectedNormalOp ceA ceB ceC ceD β₀ = projectedBetaRHS ceA ceB R₁ ceC ceD := by
    rw [projectedNormalOp_apply, projectedBetaRHS_def, hR₁_eq, ce_map_eq, ce_adj_eq,
      ce_map_eq, ce_adj_eq]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, ceC, ceD, ceM, β₀, R₁_l, vecHead, Function.swap]
    norm_num
  have hβ_uniq : ∀ β', projectedNormalOp ceA ceB ceC ceD β' =
      projectedBetaRHS ceA ceB R₁ ceC ceD → β' = β₀ :=
    fun _ h ↦ (existsUnique_projectedBeta hBij.1 hC_inj hD_inj R₁).unique h hβ₀
  have hP₁_eq : P₁ = P₁_l * ceDᵀ := by
    change R₁ + ceC * β₀ * ceDᵀ = _; rw [hR₁_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ceC, ceD, β₀, R₁_l, P₁_l, vecHead, Function.swap] <;> norm_num
  have hval : ⟪residualPhiGrad ceA ceB ceC ceD X₁, multitermAdjoint ceA ceB P₁⟫_ℝ =
      99792 / 2197 := by
    rw [residualPhiGrad_def, frobenius_inner_smul_left, conj_trivial]
    change (-2 : ℝ) * ⟪multitermAdjoint ceA ceB R₁, multitermAdjoint ceA ceB P₁⟫_ℝ = _
    rw [ce_adj_eq, ce_adj_eq, hR₁_eq, hP₁_eq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two, Matrix.mul_apply, ceM, ceD, R₁_l, P₁_l, vecHead, Function.swap]
    norm_num
  refine ⟨ceA, ceB, ceC, ceD, R₁_l, ceD, P₁_l, ceD, α₀, β₀, hAcc, hBij, ?_, ?_, ?_,
    hC_inj, hD_inj, ?_, ⟨hα₀, hα_uniq⟩, hR₁_eq, hR₁l_inj, hD_inj, hR₁_ne, ⟨hβ₀, hβ_uniq⟩,
    (ssgcr_orthog_iff_projectedBeta ceA ceB R₁ ceC ceD β₀).1.mpr hβ₀,
    hP₁_eq, hP₁l_inj, hD_inj, ?_, ?_, hval, by rw [hval]; norm_num,
    (descent_direction_self_of_strictlyAccretive hAcc ceC ceD X₀ ceC ceD hα₀ β₀ hR₁_ne).2⟩
  · intro i hsymm; fin_cases i <;>
      (have h01 := congrFun (congrFun hsymm.eq 0) 1; norm_num [ceA] at h01)
  · intro i hsymm; fin_cases i <;>
      (have h01 := congrFun (congrFun hsymm.eq 0) 1; norm_num [ceB] at h01)
  · intro hsymm; rw [ce_kronecker_eq] at hsymm
    have h01 := congrFun (congrFun hsymm.eq (0, 0)) (0, 1)
    norm_num [kroneckerMap_apply, ceM] at h01
  · intro h0; change R₀ = 0 at h0; rw [hR₀_eq] at h0
    have h00 := congrFun (congrFun h0 0) 0; simp [ceC, ceD, vecHead, Function.swap] at h00
  · intro h0; change P₁ = 0 at h0; rw [hP₁_eq] at h0
    have h00 := congrFun (congrFun h0 0) 0; simp [P₁_l, ceD, vecHead, Function.swap] at h00
  · intro h0; change multitermAdjoint ceA ceB P₁ = 0 at h0; rw [ce_adj_eq, hP₁_eq] at h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ceM, P₁_l, ceD, vecHead, Function.swap] at h00
    norm_num at h00

end ThreeTermWitness

end Papers.arxiv_2605_01276
