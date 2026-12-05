module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar, "Wasserstein
   Distributionally Robust Risk-Sensitive Estimation via Conditional Value-at-Risk",
   arXiv:2604.18546 (v2), https://arxiv.org/abs/2604.18546. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18546.QuadraticDuality
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Algebra.Order.Star.Real

/-!
# Semidefinite Programming Reformulation for Finitely Supported Nominal Distributions

Formalization of Theorem 3 (`\label{thm:sdp}`) and Appendix A.2 of Feras Al Taha and
Eilyan Bitar, *Wasserstein Distributionally Robust Risk-Sensitive Estimation via Conditional
Value-at-Risk* (`arXiv:2604.18546v2`):

1. **Estimator block matrix and quadratic decomposition (`estimatorBlockMatrix`,
   `squaredErrorLoss_eq_quadLoss_add`)**: for an affine estimator `ψ(y) = A y + b` with
   `F := [-I_n, A] ∈ ℝ^{n × (n + m)}`, the squared error loss decomposes as
   `ℓ_ψ(z) = zᵀ (Fᵀ F) z + 2 (Fᵀ b)ᵀ z + bᵀ b`.
2. **Schur complement LMI equivalences (`sdpLmiOne`, `sdpLmiTwo`, `sdpLmiOne_posDef_iff`,
   `sdpLmiTwo_posSemidef_iff`)**:
   - The strict LMI `[γ I, Fᵀ; F, I] ≻ 0` holds iff `γ I - Fᵀ F ≻ 0` (`γ ∈ quadDualDomain (Fᵀ F)`
     for `γ ≥ 0`).
   - Under `[γ I, Fᵀ; F, I] ≻ 0`, the `3 × 3` block LMI
     `[(τ + s_i + γ ‖z_i‖^2), γ z_iᵀ, -bᵀ; γ z_i, γ I, Fᵀ; -b, F, I] ⪰ 0` holds iff
     `bᵀ b - γ ‖z_i‖^2 - τ + (γ z_i + Fᵀ b)ᵀ (γ I - Fᵀ F)⁻¹ (γ z_i + Fᵀ b) ≤ s_i`.
3. **SDP reformulation (`IsSdpFeasible`, `sdpOptValue`, `drRiskSensitiveEstOpt_eq_sdpOptValue`)**:
   for `0 < N`, `0 < r`, `0 < α ≤ 1`, and `P₀ = MeasureTheory.uniformProbMeasure z` supported on
   `z : Fin N → EuclideanSpace ℝ (Fin (n + m))`, the distributionally robust risk-sensitive
   affine estimation problem `drRiskSensitiveEstOpt P₀ r α` equals the optimal value
   `sdpOptValue z r α` of the semidefinite program `\eqref{eq:sdp}`.
4. **Non-vacuity (`isSdpFeasible_nonempty`, `exists_nondegenerate_sdp_feasible_witness`)**: the
   SDP feasible region is nonempty for arbitrary dimensions and data, and inhabited by a concrete
   non-degenerate affine estimator (`A ≠ 0`) on distinct two-point empirical data.

## Main declarations

- `Papers.«arxiv-2604.18546».estimatorBlockMatrix`,
  `Papers.«arxiv-2604.18546».squaredErrorLoss_eq_quadLoss_add`.
- `Papers.«arxiv-2604.18546».sdpLmiOne`, `Papers.«arxiv-2604.18546».sdpLmiOne_posDef_iff`.
- `Papers.«arxiv-2604.18546».sdpLmiTwo`, `Papers.«arxiv-2604.18546».sdpLmiTwo_posSemidef_iff`.
- `Papers.«arxiv-2604.18546».sdpObj`, `Papers.«arxiv-2604.18546».IsSdpFeasible`,
  `Papers.«arxiv-2604.18546».sdpOptValue`.
- `Papers.«arxiv-2604.18546».isSdpFeasible_nonempty`,
  `Papers.«arxiv-2604.18546».bddBelow_sdpObj`,
  `Papers.«arxiv-2604.18546».drRiskSensitiveEstOpt_eq_sdpOptValue`,
  `Papers.«arxiv-2604.18546».exists_nondegenerate_sdp_feasible_witness`.

## Source correspondence

Source files: `Reformulation.tex` (`\label{sec:reformulation}`) and
`Appendix.tex`:

- Equation `\eqref{eq:sdp}` and Theorem 3 (`\label{thm:sdp}`, `Reformulation.tex:50-70`):
  `estimatorBlockMatrix`, `sdpLmiOne`, `sdpLmiTwo`, `sdpObj`, `IsSdpFeasible`, `sdpOptValue`,
  `drRiskSensitiveEstOpt_eq_sdpOptValue`.
- Appendix A.2 (`Appendix.tex:102-154`): `squaredErrorLoss_eq_quadLoss_add`,
  `sdpLmiOne_posDef_iff`, `sdpLmiTwo_posSemidef_iff`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2604_18546

/-! ### 1. Estimator block matrix `F = [-I_n, A]` and quadratic loss decomposition -/

section EstimatorBlockMatrix

/-- The estimator block matrix `F := [-I_n, A] ∈ ℝ^{n × (n + m)}` associated with a gain matrix
`A ∈ ℝ^{n × m}`. -/
def estimatorBlockMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (n + m)) ℝ :=
  Matrix.of fun i k ↦
    Sum.elim (-(1 : Matrix (Fin n) (Fin n) ℝ) i) (A i) (finSumFinEquiv.symm k)

/-- Definitional unfolding of `estimatorBlockMatrix`. -/
theorem estimatorBlockMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    estimatorBlockMatrix A =
      Matrix.of fun i k ↦
        Sum.elim (-(1 : Matrix (Fin n) (Fin n) ℝ) i) (A i) (finSumFinEquiv.symm k) :=
  rfl

@[simp, grind =]
theorem estimatorBlockMatrix_castAdd {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin n) :
    estimatorBlockMatrix A i (Fin.castAdd m j) = -(1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [← finSumFinEquiv_apply_left]
  simp [estimatorBlockMatrix]

@[simp, grind =]
theorem estimatorBlockMatrix_natAdd {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    estimatorBlockMatrix A i (Fin.natAdd n j) = A i j := by
  rw [← finSumFinEquiv_apply_right]
  simp [estimatorBlockMatrix]

theorem estimatorBlockMatrix_inl {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    estimatorBlockMatrix A i (finSumFinEquiv (Sum.inl j)) =
      -(1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  simp [estimatorBlockMatrix]

theorem estimatorBlockMatrix_inr {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    estimatorBlockMatrix A i (finSumFinEquiv (Sum.inr j)) = A i j := by
  simp [estimatorBlockMatrix]

/-- Matrix-vector action `F *ᵥ z = -(x - A *ᵥ y)` on a joint vector `z = (x, y) ∈ ℝ^{n + m}`. -/
theorem estimatorBlockMatrix_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin (n + m))) :
    estimatorBlockMatrix A *ᵥ z.ofLp =
      -((fstVec z).ofLp - A *ᵥ (sndVec z).ofLp) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.sub_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [estimatorBlockMatrix_inl, estimatorBlockMatrix_inr, fstVec_def, sndVec_def,
    WithLp.ofLp_toLp]
  have hdiag :
      ∑ j : Fin n, -(1 : Matrix (Fin n) (Fin n) ℝ) i j * z.ofLp (finSumFinEquiv (Sum.inl j)) =
        -z.ofLp (finSumFinEquiv (Sum.inl i)) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdiag]
  ring

/-- Quadratic decomposition `ℓ_ψ(z) = zᵀ (Fᵀ F) z + 2 (Fᵀ b)ᵀ z + bᵀ b` of the squared error loss
for an affine estimator `ψ(y) = A y + b` with `F = [-I_n, A]` (`Appendix.tex:106`). -/
theorem squaredErrorLoss_eq_quadLoss_add {n m : ℕ} (ψ : AffineEstimator n m)
    (z : EuclideanSpace ℝ (Fin (n + m))) :
    squaredErrorLoss ψ z =
      quadLoss ((estimatorBlockMatrix ψ.weight)ᵀ * estimatorBlockMatrix ψ.weight)
        (WithLp.toLp 2 ((estimatorBlockMatrix ψ.weight)ᵀ *ᵥ ψ.bias.ofLp)) z +
      ψ.bias.ofLp ⬝ᵥ ψ.bias.ofLp := by
  let F : Matrix (Fin n) (Fin (n + m)) ℝ := estimatorBlockMatrix ψ.weight
  let b : EuclideanSpace ℝ (Fin n) := ψ.bias
  have hv_ofLp :
      (fstVec z - ψ.eval (sndVec z)).ofLp = -(F *ᵥ z.ofLp + b.ofLp) := by
    rw [AffineEstimator.eval_apply, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_toLp]
    change (fstVec z).ofLp - (ψ.weight *ᵥ (sndVec z).ofLp + b.ofLp) = -(F *ᵥ z.ofLp + b.ofLp)
    rw [estimatorBlockMatrix_mulVec]
    ext i
    simp [sub_eq_add_neg]
    ring
  have hquad_term :
      (F *ᵥ z.ofLp) ⬝ᵥ (F *ᵥ z.ofLp) = z.ofLp ⬝ᵥ ((Fᵀ * F) *ᵥ z.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hcross_term :
      (F *ᵥ z.ofLp) ⬝ᵥ b.ofLp = (Fᵀ *ᵥ b.ofLp) ⬝ᵥ z.ofLp := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [squaredErrorLoss_apply, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hv_ofLp, neg_dotProduct, dotProduct_neg,
    neg_neg, add_dotProduct, dotProduct_add, dotProduct_add, hquad_term, hcross_term,
    dotProduct_comm b.ofLp (F *ᵥ z.ofLp), hcross_term, quadLoss_apply]
  dsimp only [F, b]
  ring

end EstimatorBlockMatrix

/-! ### 2. Linear matrix inequalities and Schur complement equivalences -/

section SchurComplementLmis

private lemma posDef_fromBlocks_diag_one_iff {p q : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) :
    (Matrix.fromBlocks X 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef ↔ X.PosDef := by
  refine ⟨fun h ↦ h.submatrix Sum.inl_injective, fun hX ↦ ?_⟩
  have hHerm : (Matrix.fromBlocks X 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)).IsHermitian := by
    simp only [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.transpose_one, hX.isHermitian.isSymm.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  rw [star_trivial, Matrix.dotProduct_block, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
    zero_add, Matrix.one_mulVec]
  by_cases h1 : (fun i ↦ v (Sum.inl i)) = 0
  · have h2 : (fun j ↦ v (Sum.inr j)) ≠ 0 := by
      intro h2
      apply hv
      ext u
      rcases u with i | j
      · exact congr_fun h1 i
      · exact congr_fun h2 j
    have hpos2 : 0 < (fun j ↦ v (Sum.inr j)) ⬝ᵥ (fun j ↦ v (Sum.inr j)) := by
      simpa using (Matrix.PosDef.one (n := Fin q) (R := ℝ)).dotProduct_mulVec_pos h2
    simp only [h1, Matrix.mulVec_zero, dotProduct_zero, zero_add]
    exact hpos2
  · have hpos1 : 0 < (fun i ↦ v (Sum.inl i)) ⬝ᵥ (X *ᵥ fun i ↦ v (Sum.inl i)) := by
      simpa using hX.dotProduct_mulVec_pos h1
    have hnn2 : 0 ≤ (fun j ↦ v (Sum.inr j)) ⬝ᵥ (fun j ↦ v (Sum.inr j)) := by
      simpa using
        (Matrix.PosDef.one (n := Fin q) (R := ℝ)).posSemidef.dotProduct_mulVec_nonneg
          (fun j ↦ v (Sum.inr j))
    linarith

private lemma posDef_fromBlocks_one_iff {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) :
    (Matrix.fromBlocks A B Bᵀ (1 : Matrix (Fin q) (Fin q) ℝ)).PosDef ↔ (A - B * Bᵀ).PosDef := by
  let _ : Invertible (1 : Matrix (Fin p) (Fin p) ℝ) :=
    invertibleOfLeftInverse 1 1 (Matrix.one_mul 1)
  let _ : Invertible (1 : Matrix (Fin q) (Fin q) ℝ) :=
    invertibleOfLeftInverse 1 1 (Matrix.one_mul 1)
  have hinv1 : ⅟(1 : Matrix (Fin q) (Fin q) ℝ) = 1 := by simp
  let U : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks 1 0 Bᵀ 1
  let _ : Invertible U := Matrix.fromBlocksZero₁₂Invertible 1 Bᵀ 1
  have hU : IsUnit U := isUnit_of_invertible U
  have hstarU : star U = Matrix.fromBlocks 1 B 0 1 := by
    dsimp only [U]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_transpose]
  have hldu : Matrix.fromBlocks A B Bᵀ (1 : Matrix (Fin q) (Fin q) ℝ) =
      star U * Matrix.fromBlocks (A - B * Bᵀ) 0 0 (1 : Matrix (Fin q) (Fin q) ℝ) * U := by
    have h := Matrix.fromBlocks_eq_of_invertible₂₂ A B Bᵀ (1 : Matrix (Fin q) (Fin q) ℝ)
    rw [hinv1, Matrix.mul_one, Matrix.one_mul] at h
    rw [h, hstarU]
  rw [hldu, Matrix.IsUnit.posDef_star_left_conjugate_iff hU, posDef_fromBlocks_diag_one_iff]

private lemma posSemidef_unit_iff (X : Matrix Unit Unit ℝ) :
    X.PosSemidef ↔ 0 ≤ X () () := by
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · simpa [dotProduct, Matrix.mulVec] using h.dotProduct_mulVec_nonneg (fun _ : Unit ↦ (1 : ℝ))
  · have hHerm : X.IsHermitian := by
      ext ⟨⟩ ⟨⟩
      simp [Matrix.conjTranspose_apply]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton]
    nlinarith [sq_nonneg (x ())]

/-- First linear matrix inequality `[γ I_{n + m}, Fᵀ; F, I_n]` of `\eqref{eq:lmi 1}` in
Theorem 3 (`\label{thm:sdp}`), where `F = [-I_n, A]`. -/
def sdpLmiOne {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) :
    Matrix (Fin ((n + m) + n)) (Fin ((n + m) + n)) ℝ :=
  (Matrix.fromBlocks
    (γ • (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ))
    (estimatorBlockMatrix A)ᵀ
    (estimatorBlockMatrix A)
    (1 : Matrix (Fin n) (Fin n) ℝ)).reindex finSumFinEquiv finSumFinEquiv

/-- Definitional unfolding of `sdpLmiOne`. -/
theorem sdpLmiOne_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) :
    sdpLmiOne A γ =
      (Matrix.fromBlocks
        (γ • (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ))
        (estimatorBlockMatrix A)ᵀ
        (estimatorBlockMatrix A)
        (1 : Matrix (Fin n) (Fin n) ℝ)).reindex finSumFinEquiv finSumFinEquiv :=
  rfl

/-- Schur complement equivalence for `\eqref{eq:lmi 1}` (`Appendix.tex:132`):
`[γ I, Fᵀ; F, I] ≻ 0` iff `γ I - Fᵀ F ≻ 0`. -/
theorem sdpLmiOne_posDef_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) :
    (sdpLmiOne A γ).PosDef ↔
      (pencilMatrix ((estimatorBlockMatrix A)ᵀ * estimatorBlockMatrix A) γ).PosDef := by
  rw [sdpLmiOne_def, Matrix.reindex_apply]
  have hsub :
      ((Matrix.fromBlocks
        (γ • (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ))
        (estimatorBlockMatrix A)ᵀ
        (estimatorBlockMatrix A)
        (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).PosDef ↔
      (Matrix.fromBlocks
        (γ • (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ))
        (estimatorBlockMatrix A)ᵀ
        (estimatorBlockMatrix A)
        (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix finSumFinEquiv.symm.injective⟩
    simpa [Matrix.submatrix_submatrix] using h.submatrix finSumFinEquiv.injective
  rw [hsub]
  have htr : ((estimatorBlockMatrix A)ᵀ)ᵀ = estimatorBlockMatrix A := Matrix.transpose_transpose _
  have hfrom := posDef_fromBlocks_one_iff
    (γ • (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)) (estimatorBlockMatrix A)ᵀ
  rw [htr, ← pencilMatrix_def] at hfrom
  exact hfrom

/-- Canonical equivalence `Unit ≃ Fin 1` used to index the scalar block of `\eqref{eq:lmi 2}`. -/
def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv := fun () ↦ rfl
  right_inv i := (Fin.eq_zero i).symm

/-- Index equivalence `(Unit ⊕ Fin (n + m)) ⊕ Fin n ≃ Fin (1 + (n + m) + n)` for the `3 × 3`
block matrix in `\eqref{eq:lmi 2}`. -/
def sdpLmiTwoEquiv (n m : ℕ) : (Unit ⊕ Fin (n + m)) ⊕ Fin n ≃ Fin (1 + (n + m) + n) :=
  ((unitEquivFinOne.sumCongr (Equiv.refl (Fin (n + m)))).trans finSumFinEquiv).sumCongr
    (Equiv.refl (Fin n)) |>.trans finSumFinEquiv

/-- Top-left `(1 + (n + m)) × (1 + (n + m))` block
`[(τ + s_i + γ ‖z_i‖^2), γ z_iᵀ; γ z_i, γ I_{n + m}]` appearing in `\eqref{eq:lmi 2}`. -/
def sdpLmiTwoTopLeft {d : ℕ} (γ τ s_i : ℝ) (z_i : EuclideanSpace ℝ (Fin d)) :
    Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ τ + s_i + γ * ‖z_i‖ ^ 2)
    (Matrix.of fun _ j ↦ γ * z_i.ofLp j)
    (Matrix.of fun i _ ↦ γ * z_i.ofLp i)
    (γ • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Bottom-left `n × (1 + (n + m))` block `[-b, F]` appearing in `\eqref{eq:lmi 2}`. -/
def sdpLmiTwoBotLeft {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Unit ⊕ Fin (n + m)) ℝ :=
  Matrix.of fun i ↦ Sum.elim (fun _ ↦ -b.ofLp i) (estimatorBlockMatrix A i)

private lemma sdpLmiTwoBotLeft_inl {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (i : Fin n) (u : Unit) :
    sdpLmiTwoBotLeft A b i (Sum.inl u) = -b.ofLp i :=
  rfl

private lemma sdpLmiTwoBotLeft_inr {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin (n + m)) :
    sdpLmiTwoBotLeft A b i (Sum.inr j) = estimatorBlockMatrix A i j :=
  rfl

/-- Second linear matrix inequality
`[(τ + s_i + γ ‖z_i‖^2), γ z_iᵀ, -bᵀ; γ z_i, γ I, Fᵀ; -b, F, I]` of `\eqref{eq:lmi 2}` in
Theorem 3 (`\label{thm:sdp}`). -/
def sdpLmiTwo {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (γ τ s_i : ℝ)
    (z_i : EuclideanSpace ℝ (Fin (n + m))) :
    Matrix (Fin (1 + (n + m) + n)) (Fin (1 + (n + m) + n)) ℝ :=
  (Matrix.fromBlocks
    (sdpLmiTwoTopLeft γ τ s_i z_i)
    (sdpLmiTwoBotLeft A b)ᵀ
    (sdpLmiTwoBotLeft A b)
    (1 : Matrix (Fin n) (Fin n) ℝ)).reindex
    (sdpLmiTwoEquiv n m) (sdpLmiTwoEquiv n m)

/-- Definitional unfolding of `sdpLmiTwo`. -/
theorem sdpLmiTwo_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (γ τ s_i : ℝ)
    (z_i : EuclideanSpace ℝ (Fin (n + m))) :
    sdpLmiTwo A b γ τ s_i z_i =
      (Matrix.fromBlocks
        (sdpLmiTwoTopLeft γ τ s_i z_i)
        (sdpLmiTwoBotLeft A b)ᵀ
        (sdpLmiTwoBotLeft A b)
        (1 : Matrix (Fin n) (Fin n) ℝ)).reindex
        (sdpLmiTwoEquiv n m) (sdpLmiTwoEquiv n m) :=
  rfl

/-- Two-step Schur complement equivalence for `\eqref{eq:lmi 2}` (`Appendix.tex:133-153`):
when `(sdpLmiOne A γ).PosDef`, the `3 × 3` block LMI `\eqref{eq:lmi 2}` is positive semidefinite
iff `bᵀ b - γ ‖z_i‖^2 - τ + (γ z_i + Fᵀ b)ᵀ (γ I - Fᵀ F)⁻¹ (γ z_i + Fᵀ b) ≤ s_i`. -/
theorem sdpLmiTwo_posSemidef_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ}
    (hLmi1 : (sdpLmiOne A γ).PosDef) (b : EuclideanSpace ℝ (Fin n)) (τ s_i : ℝ)
    (z_i : EuclideanSpace ℝ (Fin (n + m))) :
    (sdpLmiTwo A b γ τ s_i z_i).PosSemidef ↔
      b.ofLp ⬝ᵥ b.ofLp - γ * ‖z_i‖ ^ 2 - τ +
        (γ • z_i + WithLp.toLp 2 ((estimatorBlockMatrix A)ᵀ *ᵥ b.ofLp)).ofLp ⬝ᵥ
          ((pencilMatrix ((estimatorBlockMatrix A)ᵀ * estimatorBlockMatrix A) γ)⁻¹ *ᵥ
            (γ • z_i + WithLp.toLp 2 ((estimatorBlockMatrix A)ᵀ *ᵥ b.ofLp)).ofLp) ≤ s_i := by
  let F : Matrix (Fin n) (Fin (n + m)) ℝ := estimatorBlockMatrix A
  let Q : Matrix (Fin (n + m)) (Fin (n + m)) ℝ := Fᵀ * F
  let q : EuclideanSpace ℝ (Fin (n + m)) := WithLp.toLp 2 (Fᵀ *ᵥ b.ofLp)
  let Qγ : Matrix (Fin (n + m)) (Fin (n + m)) ℝ := pencilMatrix Q γ
  have hQγ : Qγ.PosDef := (sdpLmiOne_posDef_iff A γ).mp hLmi1
  rw [sdpLmiTwo_def, Matrix.reindex_apply, Matrix.posSemidef_submatrix_equiv]
  have hconjB : (sdpLmiTwoBotLeft A b)ᵀᴴ = sdpLmiTwoBotLeft A b := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hstep1 :
      (Matrix.fromBlocks
        (sdpLmiTwoTopLeft γ τ s_i z_i)
        (sdpLmiTwoBotLeft A b)ᵀ
        (sdpLmiTwoBotLeft A b)
        (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔
      (sdpLmiTwoTopLeft γ τ s_i z_i -
        (sdpLmiTwoBotLeft A b)ᵀ * sdpLmiTwoBotLeft A b).PosSemidef := by
    let _ : Invertible (1 : Matrix (Fin n) (Fin n) ℝ) :=
      invertibleOfLeftInverse 1 1 (Matrix.one_mul 1)
    have hfrom := Matrix.PosDef.fromBlocks₂₂
      (sdpLmiTwoTopLeft γ τ s_i z_i) (sdpLmiTwoBotLeft A b)ᵀ
      (Matrix.PosDef.one (n := Fin n) (R := ℝ))
    rw [hconjB, inv_one, Matrix.mul_one] at hfrom
    exact hfrom
  rw [hstep1]
  let S₁₁ : Matrix Unit Unit ℝ :=
    Matrix.of fun _ _ ↦ τ + s_i + γ * ‖z_i‖ ^ 2 - b.ofLp ⬝ᵥ b.ofLp
  let S₁₂ : Matrix Unit (Fin (n + m)) ℝ :=
    Matrix.of fun _ j ↦ (γ • z_i + q).ofLp j
  have hdiff_eq :
      sdpLmiTwoTopLeft γ τ s_i z_i - (sdpLmiTwoBotLeft A b)ᵀ * sdpLmiTwoBotLeft A b =
        Matrix.fromBlocks S₁₁ S₁₂ S₁₂ᴴ Qγ := by
    ext u v
    rcases u with ⟨⟩ | j <;> rcases v with ⟨⟩ | k
    · simp [sdpLmiTwoTopLeft, sdpLmiTwoBotLeft_inl, S₁₁, Matrix.mul_apply, dotProduct]
    · simp [sdpLmiTwoTopLeft, sdpLmiTwoBotLeft_inl, sdpLmiTwoBotLeft_inr, S₁₂, q, F,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, sub_eq_add_neg]
    · simp [sdpLmiTwoTopLeft, sdpLmiTwoBotLeft_inl, sdpLmiTwoBotLeft_inr, S₁₂, q, F,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, sub_eq_add_neg]
    · simp [sdpLmiTwoTopLeft, sdpLmiTwoBotLeft_inr, Qγ, Q, F, pencilMatrix_def, Matrix.mul_apply]
  rw [hdiff_eq]
  let _ : Invertible Qγ := hQγ.isUnit.invertible
  rw [Matrix.PosDef.fromBlocks₂₂ S₁₁ S₁₂ hQγ, posSemidef_unit_iff]
  have hentry :
      (S₁₁ - S₁₂ * Qγ⁻¹ * S₁₂ᴴ) () () =
        (τ + s_i + γ * ‖z_i‖ ^ 2 - b.ofLp ⬝ᵥ b.ofLp) -
          (γ • z_i + q).ofLp ⬝ᵥ (Qγ⁻¹ *ᵥ (γ • z_i + q).ofLp) := by
    simp only [Matrix.sub_apply, S₁₁, Matrix.of_apply, Matrix.mul_apply, S₁₂,
      Matrix.conjTranspose_apply, star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
    refine congrArg _ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hentry]
  constructor
  · intro h
    linarith
  · intro h
    linarith

end SchurComplementLmis

/-! ### 3. SDP objective, feasible predicate, and Theorem 3 (`\label{thm:sdp}`) -/

section MainSdpTheorem

/-- Linear objective `τ + α⁻¹ (γ r^2 + N⁻¹ ∑_{i=1}^N s_i)` of the SDP `\eqref{eq:sdp}` in
Theorem 3 (`\label{eq:sdp_obj}`). -/
def sdpObj {N : ℕ} (r α γ τ : ℝ) (s : Fin N → ℝ) : ℝ :=
  τ + α⁻¹ * (γ * r ^ 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, s i)

/-- Definitional unfolding of `sdpObj`. -/
theorem sdpObj_def {N : ℕ} (r α γ τ : ℝ) (s : Fin N → ℝ) :
    sdpObj r α γ τ s = τ + α⁻¹ * (γ * r ^ 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, s i) :=
  rfl

/-- Feasibility predicate for a tuple `(A, b, γ, τ, s)` in the SDP `\eqref{eq:sdp}` of
Theorem 3 (`\label{thm:sdp}`). -/
def IsSdpFeasible {n m N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin (n + m)))
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (γ τ : ℝ) (s : Fin N → ℝ) : Prop :=
  0 ≤ γ ∧ (∀ i : Fin N, 0 ≤ s i) ∧ (sdpLmiOne A γ).PosDef ∧
    ∀ i : Fin N, (sdpLmiTwo A b γ τ (s i) (z i)).PosSemidef

/-- Definitional unfolding of `IsSdpFeasible`. -/
theorem isSdpFeasible_def {n m N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin (n + m)))
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (γ τ : ℝ) (s : Fin N → ℝ) :
    IsSdpFeasible z A b γ τ s =
      (0 ≤ γ ∧ (∀ i : Fin N, 0 ≤ s i) ∧ (sdpLmiOne A γ).PosDef ∧
        ∀ i : Fin N, (sdpLmiTwo A b γ τ (s i) (z i)).PosSemidef) :=
  rfl

/-- Characterization of `IsSdpFeasible`. -/
@[simp, grind =]
theorem isSdpFeasible_iff {n m N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin (n + m)))
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (γ τ : ℝ) (s : Fin N → ℝ) :
    IsSdpFeasible z A b γ τ s ↔
      0 ≤ γ ∧ (∀ i : Fin N, 0 ≤ s i) ∧ (sdpLmiOne A γ).PosDef ∧
        ∀ i : Fin N, (sdpLmiTwo A b γ τ (s i) (z i)).PosSemidef :=
  Iff.rfl

/-- Optimal value of the semidefinite program `\eqref{eq:sdp}` on the right-hand side of
Theorem 3 (`\label{thm:sdp}`). -/
def sdpOptValue {n m N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin (n + m))) (r α : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (γ τ : ℝ) (s : Fin N → ℝ), IsSdpFeasible z A b γ τ s ∧ val = sdpObj r α γ τ s}

/-- Definitional unfolding of `sdpOptValue`. -/
theorem sdpOptValue_def {n m N : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin (n + m))) (r α : ℝ) :
    sdpOptValue z r α =
      sInf {val : ℝ | ∃ (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
        (γ τ : ℝ) (s : Fin N → ℝ), IsSdpFeasible z A b γ τ s ∧ val = sdpObj r α γ τ s} :=
  rfl

private lemma epigraph_sdp_feasible {n m N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin (n + m)))
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {γ : ℝ} (hγ : γ ∈ quadDualDomain ((estimatorBlockMatrix A)ᵀ * estimatorBlockMatrix A))
    (τ : ℝ) :
    let F := estimatorBlockMatrix A
    let Q := Fᵀ * F
    let q := WithLp.toLp 2 (Fᵀ *ᵥ b.ofLp)
    let s : Fin N → ℝ := fun i ↦
      max (b.ofLp ⬝ᵥ b.ofLp - γ * ‖z i‖ ^ 2 - τ +
        (γ • z i + q).ofLp ⬝ᵥ ((pencilMatrix Q γ)⁻¹ *ᵥ (γ • z i + q).ofLp)) 0
    IsSdpFeasible z A b γ τ s := by
  intro F Q q s
  have hLmi1 : (sdpLmiOne A γ).PosDef := (sdpLmiOne_posDef_iff A γ).mpr hγ.2
  refine ⟨hγ.1, fun i ↦ le_max_right _ _, hLmi1, fun i ↦ ?_⟩
  rw [sdpLmiTwo_posSemidef_iff hLmi1]
  exact le_max_left _ _

/-- The SDP feasible set of `\eqref{eq:sdp}` is nonempty for all dimensions `n, m, N` and all
sample configurations `z`. -/
theorem isSdpFeasible_nonempty {n m N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin (n + m))) :
    ∃ (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
      (γ τ : ℝ) (s : Fin N → ℝ), IsSdpFeasible z A b γ τ s := by
  let A : Matrix (Fin n) (Fin m) ℝ := 0
  let F : Matrix (Fin n) (Fin (n + m)) ℝ := estimatorBlockMatrix A
  have hQ_symm : (Fᵀ * F).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨γ, hγ⟩ := quadDualDomain_nonempty hQ_symm
  exact ⟨A, 0, γ, 0, _, epigraph_sdp_feasible z A 0 hγ 0⟩

private lemma worstCaseCVaR_quadLoss_add_const {d : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 ≤ r) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (Q : Matrix (Fin d) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    worstCaseCVaR P₀ r α (fun z ↦ quadLoss Q q z + c) =
      worstCaseCVaR P₀ r α (quadLoss Q q) + c := by
  let S₁ : Set ℝ := (fun P ↦ cvar P α (fun z ↦ quadLoss Q q z + c)) '' wasserstein2Ball P₀ r
  let S₂ : Set ℝ := (fun P ↦ cvar P α (quadLoss Q q)) '' wasserstein2Ball P₀ r
  have hS₂_ne : S₂.Nonempty := ⟨_, P₀, self_mem_wasserstein2Ball hP₀ r, rfl⟩
  have hS₂_bdd : BddAbove S₂ := bddAbove_worstCaseCVaR_quadLoss hP₀ hr hα0 hα1 Q q
  have hS₁_ne : S₁.Nonempty := ⟨_, P₀, self_mem_wasserstein2Ball hP₀ r, rfl⟩
  have hS₁_bdd : BddAbove S₁ := by
    refine ⟨sSup S₂ + c, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hP.1.1
    dsimp only
    rw [cvar_add_const (integrable_quadLoss Q q hP.1) hα0 hα1 c]
    have hle := le_csSup hS₂_bdd ⟨P, hP, rfl⟩
    dsimp only at hle
    linarith
  rw [worstCaseCVaR_def, worstCaseCVaR_def]
  change sSup S₁ = sSup S₂ + c
  refine le_antisymm ?_ ?_
  · refine csSup_le hS₁_ne ?_
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hP.1.1
    dsimp only
    rw [cvar_add_const (integrable_quadLoss Q q hP.1) hα0 hα1 c]
    have hle := le_csSup hS₂_bdd ⟨P, hP, rfl⟩
    dsimp only at hle
    linarith
  · refine le_sub_iff_add_le.mp (csSup_le hS₂_ne ?_)
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hP.1.1
    refine le_sub_iff_add_le.mpr ?_
    dsimp only
    rw [← cvar_add_const (integrable_quadLoss Q q hP.1) hα0 hα1 c]
    exact le_csSup hS₁_bdd ⟨P, hP, rfl⟩

private lemma bddAbove_worstCaseCVaR_squaredErrorLoss {n m : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin (n + m)))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 ≤ r) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ψ : AffineEstimator n m) :
    BddAbove ((fun P ↦ cvar P α (squaredErrorLoss ψ)) '' wasserstein2Ball P₀ r) := by
  let F := estimatorBlockMatrix ψ.weight
  let Q := Fᵀ * F
  let q := WithLp.toLp 2 (Fᵀ *ᵥ ψ.bias.ofLp)
  have hbdd := bddAbove_worstCaseCVaR_quadLoss hP₀ hr hα0 hα1 Q q
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M + ψ.bias.ofLp ⬝ᵥ ψ.bias.ofLp, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have : IsProbabilityMeasure P := hP.1.1
  have hfun : squaredErrorLoss ψ = fun z ↦ quadLoss Q q z + ψ.bias.ofLp ⬝ᵥ ψ.bias.ofLp :=
    funext fun z ↦ squaredErrorLoss_eq_quadLoss_add ψ z
  dsimp only
  rw [hfun, cvar_add_const (integrable_quadLoss Q q hP.1) hα0 hα1 _]
  have hle := hM ⟨P, hP, rfl⟩
  dsimp only at hle
  linarith

private lemma worstCaseCVaR_squaredErrorLoss_nonneg {n m : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin (n + m)))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 ≤ r) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ψ : AffineEstimator n m) :
    0 ≤ worstCaseCVaR P₀ r α (squaredErrorLoss ψ) := by
  have : IsProbabilityMeasure P₀ := hP₀.1
  have h0 : 0 ≤ ∫ z, squaredErrorLoss ψ z ∂P₀ :=
    integral_nonneg (squaredErrorLoss_nonneg ψ)
  have h1 : ∫ z, squaredErrorLoss ψ z ∂P₀ ≤ cvar P₀ α (squaredErrorLoss ψ) :=
    integral_le_cvar (integrable_squaredErrorLoss ψ hP₀) hα0 hα1
  have h2 : cvar P₀ α (squaredErrorLoss ψ) ≤ worstCaseCVaR P₀ r α (squaredErrorLoss ψ) :=
    le_csSup (bddAbove_worstCaseCVaR_squaredErrorLoss hP₀ hr hα0 hα1 ψ)
      ⟨P₀, self_mem_wasserstein2Ball hP₀ r, rfl⟩
  linarith

private lemma worstCaseCVaR_squaredErrorLoss_eq_quadDual {n m : ℕ}
    {P₀ : Measure (EuclideanSpace ℝ (Fin (n + m)))} (hP₀ : IsFiniteSecondMomentProb P₀) {r : ℝ}
    (hr : 0 < r) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ψ : AffineEstimator n m) :
    worstCaseCVaR P₀ r α (squaredErrorLoss ψ) =
      quadDualOptValue P₀ r α ((estimatorBlockMatrix ψ.weight)ᵀ * estimatorBlockMatrix ψ.weight)
        (WithLp.toLp 2 ((estimatorBlockMatrix ψ.weight)ᵀ *ᵥ ψ.bias.ofLp)) +
      ψ.bias.ofLp ⬝ᵥ ψ.bias.ofLp := by
  let F := estimatorBlockMatrix ψ.weight
  let Q := Fᵀ * F
  let q := WithLp.toLp 2 (Fᵀ *ᵥ ψ.bias.ofLp)
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hfun : squaredErrorLoss ψ = fun z ↦ quadLoss Q q z + ψ.bias.ofLp ⬝ᵥ ψ.bias.ofLp :=
    funext fun z ↦ squaredErrorLoss_eq_quadLoss_add ψ z
  rw [hfun, worstCaseCVaR_quadLoss_add_const hP₀ hr.le hα0 hα1 Q q _,
    cvar_quad_strong_duality hP₀ hr hα0 hα1 hQ_symm q]

private lemma cvar_uniformProbMeasure_obj_eq {n m N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin (n + m)))
    (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    {r α : ℝ} (hα0 : 0 < α) (γ τ : ℝ) :
    let F := estimatorBlockMatrix A
    let Q := Fᵀ * F
    let q := WithLp.toLp 2 (Fᵀ *ᵥ b.ofLp)
    let τ_bar := τ + γ * r ^ 2 / α - b.ofLp ⬝ᵥ b.ofLp
    (τ_bar + α⁻¹ * ∫ w, max (quadDualIntegrand Q q r α γ w - τ_bar) 0
      ∂MeasureTheory.uniformProbMeasure z) + b.ofLp ⬝ᵥ b.ofLp =
      τ + α⁻¹ * (γ * r ^ 2 + (N : ℝ)⁻¹ * ∑ i : Fin N,
        max (b.ofLp ⬝ᵥ b.ofLp - γ * ‖z i‖ ^ 2 - τ +
          (γ • z i + q).ofLp ⬝ᵥ ((pencilMatrix Q γ)⁻¹ *ᵥ (γ • z i + q).ofLp)) 0) := by
  intro F Q q τ_bar
  rw [MeasureTheory.integral_uniformProbMeasure z
    (fun w ↦ max (quadDualIntegrand Q q r α γ w - τ_bar) 0), Fintype.card_fin, smul_eq_mul]
  have hterm : ∀ i : Fin N,
      max (quadDualIntegrand Q q r α γ (z i) - τ_bar) 0 =
        max (b.ofLp ⬝ᵥ b.ofLp - γ * ‖z i‖ ^ 2 - τ +
          (γ • z i + q).ofLp ⬝ᵥ ((pencilMatrix Q γ)⁻¹ *ᵥ (γ • z i + q).ofLp)) 0 := by
    intro i
    congr 1
    rw [quadDualIntegrand_def]
    dsimp only [τ_bar]
    ring
  simp_rw [hterm]
  have hα_ne : α ≠ 0 := hα0.ne'
  dsimp only [τ_bar]
  field_simp
  ring

private lemma worstCaseCVaR_le_sdpObj_of_feasible {n m N : ℕ} (hN : 0 < N)
    (z : Fin N → EuclideanSpace ℝ (Fin (n + m))) {r : ℝ} (hr : 0 < r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {A : Matrix (Fin n) (Fin m) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    {γ τ : ℝ} {s : Fin N → ℝ} (hfeas : IsSdpFeasible z A b γ τ s) :
    worstCaseCVaR (MeasureTheory.uniformProbMeasure z) r α
      (squaredErrorLoss ⟨A, b⟩) ≤ sdpObj r α γ τ s := by
  let P₀ := MeasureTheory.uniformProbMeasure z
  have hP₀ : IsFiniteSecondMomentProb P₀ := isFiniteSecondMomentProb_uniformProbMeasure hN z
  have : IsProbabilityMeasure P₀ := hP₀.1
  let F := estimatorBlockMatrix A
  let Q := Fᵀ * F
  let q := WithLp.toLp 2 (Fᵀ *ᵥ b.ofLp)
  have hγ_dom : γ ∈ quadDualDomain Q :=
    ⟨hfeas.1, (sdpLmiOne_posDef_iff A γ).mp hfeas.2.2.1⟩
  have hdual_le :
      quadDualOptValue P₀ r α Q q ≤ cvar P₀ α (quadDualIntegrand Q q r α γ) :=
    csInf_le (bddBelow_quadDual_image hP₀ hr.le hα0 hα1 Q q) ⟨γ, hγ_dom, rfl⟩
  let τ_bar : ℝ := τ + γ * r ^ 2 / α - b.ofLp ⬝ᵥ b.ofLp
  have hcvar_le :
      cvar P₀ α (quadDualIntegrand Q q r α γ) ≤
        τ_bar + α⁻¹ * ∫ w, max (quadDualIntegrand Q q r α γ w - τ_bar) 0 ∂P₀ :=
    cvar_le_obj (integrable_quadDualIntegrand Q q r α γ hP₀) hα0 hα1 τ_bar
  have hsum_le :
      ∑ i : Fin N,
        max (b.ofLp ⬝ᵥ b.ofLp - γ * ‖z i‖ ^ 2 - τ +
          (γ • z i + q).ofLp ⬝ᵥ ((pencilMatrix Q γ)⁻¹ *ᵥ (γ • z i + q).ofLp)) 0 ≤
      ∑ i : Fin N, s i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact max_le ((sdpLmiTwo_posSemidef_iff hfeas.2.2.1 b τ (s i) (z i)).mp (hfeas.2.2.2 i))
      (hfeas.2.1 i)
  have hobj_le :
      (τ_bar + α⁻¹ * ∫ w, max (quadDualIntegrand Q q r α γ w - τ_bar) 0 ∂P₀) +
        b.ofLp ⬝ᵥ b.ofLp ≤ sdpObj r α γ τ s := by
    rw [cvar_uniformProbMeasure_obj_eq z A b hα0 γ τ, sdpObj_def]
    change τ + α⁻¹ * (γ * r ^ 2 + (N : ℝ)⁻¹ * ∑ i : Fin N,
      max (b.ofLp ⬝ᵥ b.ofLp - γ * ‖z i‖ ^ 2 - τ +
        (γ • z i + q).ofLp ⬝ᵥ ((pencilMatrix Q γ)⁻¹ *ᵥ (γ • z i + q).ofLp)) 0) ≤
      τ + α⁻¹ * (γ * r ^ 2 + (N : ℝ)⁻¹ * ∑ i : Fin N, s i)
    have hα_nn : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
    have hN_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    gcongr
  rw [worstCaseCVaR_squaredErrorLoss_eq_quadDual hP₀ hr hα0 hα1 ⟨A, b⟩]
  linarith

/-- The set of feasible objective values of the SDP `\eqref{eq:sdp}` is bounded below (by `0`)
whenever `0 < N`, `0 < r`, and `α ∈ (0, 1]`. -/
theorem bddBelow_sdpObj {n m N : ℕ} (hN : 0 < N)
    (z : Fin N → EuclideanSpace ℝ (Fin (n + m))) {r : ℝ} (hr : 0 < r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    BddBelow {val : ℝ | ∃ (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
      (γ τ : ℝ) (s : Fin N → ℝ), IsSdpFeasible z A b γ τ s ∧ val = sdpObj r α γ τ s} := by
  have hP₀ : IsFiniteSecondMomentProb (MeasureTheory.uniformProbMeasure z) :=
    isFiniteSecondMomentProb_uniformProbMeasure hN z
  refine ⟨0, ?_⟩
  rintro _ ⟨A, b, γ, τ, s, hfeas, rfl⟩
  exact (worstCaseCVaR_squaredErrorLoss_nonneg hP₀ hr.le hα0 hα1 ⟨A, b⟩).trans
    (worstCaseCVaR_le_sdpObj_of_feasible hN z hr hα0 hα1 hfeas)

/-- **Theorem 3 (SDP Reformulation, `\label{thm:sdp}`)**: for `0 < N`, `r > 0`, and
`α ∈ (0, 1]`, when the nominal distribution `P₀ = MeasureTheory.uniformProbMeasure z` is
uniformly distributed on `{z_1, ..., z_N} ⊆ ℝ^{n + m}`, the distributionally robust
risk-sensitive affine estimation problem `drRiskSensitiveEstOpt P₀ r α` equals the optimal value
`sdpOptValue z r α` of the semidefinite program `\eqref{eq:sdp}`. -/
theorem drRiskSensitiveEstOpt_eq_sdpOptValue {n m N : ℕ} (hN : 0 < N)
    (z : Fin N → EuclideanSpace ℝ (Fin (n + m))) {r : ℝ} (hr : 0 < r) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    drRiskSensitiveEstOpt (MeasureTheory.uniformProbMeasure z) r α = sdpOptValue z r α := by
  let P₀ := MeasureTheory.uniformProbMeasure z
  have hP₀ : IsFiniteSecondMomentProb P₀ := isFiniteSecondMomentProb_uniformProbMeasure hN z
  have : IsProbabilityMeasure P₀ := hP₀.1
  let S : Set ℝ := {val : ℝ | ∃ (A : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (γ τ : ℝ) (s : Fin N → ℝ), IsSdpFeasible z A b γ τ s ∧ val = sdpObj r α γ τ s}
  have hS_ne : S.Nonempty := by
    obtain ⟨A, b, γ, τ, s, hfeas⟩ := isSdpFeasible_nonempty z
    exact ⟨sdpObj r α γ τ s, A, b, γ, τ, s, hfeas, rfl⟩
  have hS_bdd : BddBelow S := bddBelow_sdpObj hN z hr hα0 hα1
  have hDR_bdd :
      BddBelow (Set.range fun ψ : AffineEstimator n m ↦
        worstCaseCVaR P₀ r α (squaredErrorLoss ψ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact worstCaseCVaR_squaredErrorLoss_nonneg hP₀ hr.le hα0 hα1 ψ
  rw [drRiskSensitiveEstOpt_def, sdpOptValue_def]
  change sInf (Set.range fun ψ : AffineEstimator n m ↦
    worstCaseCVaR P₀ r α (squaredErrorLoss ψ)) = sInf S
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨A, b, γ, τ, s, hfeas, rfl⟩
    exact (csInf_le hDR_bdd ⟨⟨A, b⟩, rfl⟩).trans
      (worstCaseCVaR_le_sdpObj_of_feasible hN z hr hα0 hα1 hfeas)
  · refine le_csInf ⟨_, ⟨0, 0⟩, rfl⟩ ?_
    rintro _ ⟨ψ, rfl⟩
    let A := ψ.weight
    let b := ψ.bias
    let F := estimatorBlockMatrix A
    let Q := Fᵀ * F
    let q := WithLp.toLp 2 (Fᵀ *ᵥ b.ofLp)
    have hQ_symm : Q.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    dsimp only
    rw [worstCaseCVaR_squaredErrorLoss_eq_quadDual hP₀ hr hα0 hα1 ψ, quadDualOptValue_def]
    refine sub_le_iff_le_add.mp (le_csInf
      ((quadDualDomain_nonempty hQ_symm).image _) ?_)
    rintro _ ⟨γ, hγ, rfl⟩
    dsimp only
    rw [cvar_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨τ_bar, rfl⟩
    refine sub_le_iff_le_add.mpr ?_
    let τ : ℝ := τ_bar - γ * r ^ 2 / α + b.ofLp ⬝ᵥ b.ofLp
    let s : Fin N → ℝ := fun i ↦
      max (b.ofLp ⬝ᵥ b.ofLp - γ * ‖z i‖ ^ 2 - τ +
        (γ • z i + q).ofLp ⬝ᵥ ((pencilMatrix Q γ)⁻¹ *ᵥ (γ • z i + q).ofLp)) 0
    have hfeas : IsSdpFeasible z A b γ τ s := epigraph_sdp_feasible z A b hγ τ
    have hτ_bar : τ_bar = τ + γ * r ^ 2 / α - b.ofLp ⬝ᵥ b.ofLp := by
      dsimp only [τ]
      ring
    have hobj_eq :
        sdpObj r α γ τ s =
          (τ_bar + α⁻¹ * ∫ w, max (quadDualIntegrand Q q r α γ w - τ_bar) 0 ∂P₀) +
            b.ofLp ⬝ᵥ b.ofLp := by
      have hc := cvar_uniformProbMeasure_obj_eq z A b (r := r) hα0 γ τ
      rw [← hτ_bar] at hc
      exact hc.symm
    exact (csInf_le hS_bdd ⟨A, b, γ, τ, s, hfeas, rfl⟩).trans_eq hobj_eq

/-- Concrete non-degenerate intended-domain witness for Theorem 3 (`\label{thm:sdp}`): for
`n = 1`, `m = 1`, `N = 2`, distinct sample points `z₀ ≠ z₁`, `r = 1`, and `α = 1 / 2`, the SDP
feasible region contains a non-zero estimator (`A ≠ 0`) and `drRiskSensitiveEstOpt` equals
`sdpOptValue`. -/
theorem exists_nondegenerate_sdp_feasible_witness :
    let z : Fin 2 → EuclideanSpace ℝ (Fin (1 + 1)) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![-1, -1]]
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    z 0 ≠ z 1 ∧ A ≠ 0 ∧
      (∃ (b : EuclideanSpace ℝ (Fin 1)) (γ τ : ℝ) (s : Fin 2 → ℝ), IsSdpFeasible z A b γ τ s) ∧
      drRiskSensitiveEstOpt (MeasureTheory.uniformProbMeasure z) 1 (1 / 2) =
        sdpOptValue z 1 (1 / 2) := by
  intro z A
  have hz_ne : z 0 ≠ z 1 := by
    intro h
    have h0 := congr_fun (congrArg WithLp.ofLp h) 0
    simp [z] at h0
    norm_num at h0
  have hA_ne : A ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A] at h00
  let F : Matrix (Fin 1) (Fin (1 + 1)) ℝ := estimatorBlockMatrix A
  let Q : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := Fᵀ * F
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h3_posDef : (pencilMatrix Q 3).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (pencilMatrix_isHermitian hQ_symm 3) fun x hx ↦ ?_
    rw [star_trivial]
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hquad_eq : x ⬝ᵥ (pencilMatrix Q 3 *ᵥ x) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      have hF00 : F 0 0 = -1 := by
        change estimatorBlockMatrix A 0 (finSumFinEquiv (Sum.inl 0)) = -1
        rw [estimatorBlockMatrix_inl]
        simp
      have hF01 : F 0 1 = 1 := by
        change estimatorBlockMatrix A 0 (finSumFinEquiv (Sum.inr 0)) = 1
        rw [estimatorBlockMatrix_inr]
        simp [A]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
        Fin.succ_zero_eq_one, pencilMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Q, Matrix.mul_apply, Matrix.transpose_apply,
        hF00, hF01]
      norm_num
      ring
    rw [hquad_eq]
    rcases hx_ne with h0 | h1
    · positivity
    · positivity
  have h3_dom : (3 : ℝ) ∈ quadDualDomain Q := ⟨by norm_num, h3_posDef⟩
  refine ⟨hz_ne, hA_ne, ⟨0, 3, 0, _, epigraph_sdp_feasible z A 0 h3_dom 0⟩,
    drRiskSensitiveEstOpt_eq_sdpOptValue (by norm_num) z zero_lt_one (by norm_num) (by norm_num)⟩

end MainSdpTheorem

end Papers.arxiv_2604_18546
