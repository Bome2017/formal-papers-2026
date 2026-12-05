module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix",
   arXiv:2609.31983 (v1), https://arxiv.org/abs/2609.31983. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Gradient-Flow Dynamics of the Identified Top Subspace

Formalizes Section 3.2 (`\label{eq:subspace_proj}`, and Theorem 1
`\label{thm:subspace_change}`) and Appendix B of Fangshuo Liao and Anastasios Kyrillidis,
*Understanding the Subspace Stabilization of the Hessian and Gradient Covariance Matrix*
(`arXiv:2609.31983v1`), on canonical `Matrix` and `EuclideanSpace` carriers:

- `rowSpaceProj`: orthogonal projector `P(G) = Gᵀ (G Gᵀ)⁻¹ G` onto the row space of `G`;
- `rowSpaceProj_transpose`, `rowSpaceProj_idem`: symmetry and idempotence when `G Gᵀ` is invertible;
- `spectralNorm_inv_gram_mul_le`: operator norm bound `spectralNorm ((G Gᵀ)⁻¹ G) ≤ σ_min(G)⁻¹`;
- `hasDerivAt_rowSpaceProj`: exact time derivative `Ṗ(t) = X(t) + X(t)ᵀ` along differentiable
  trajectories `G(t)`;
- `thm_subspace_change`: Theorem 1 bounding `‖Ṗ(t)‖_F^2` under gradient flow `θ̇(t) = -g(θ(t))`.

## Source correspondence

* `main.tex` (`arXiv:2609.31983v1`), Section 3.2 & Appendix B:
  - `\label{eq:subspace_proj}` (Eq. 7) -> `rowSpaceProj`, `rowSpaceProj_transpose`,
    `rowSpaceProj_idem`
  - `\label{eq:gf}` (Eq. 8) & `\label{thm:subspace_change}` (Theorem 1) ->
    `hasDerivAt_rowSpaceProj`, `thm_subspace_change`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_31983

section EuclideanHelpers

private theorem toEuclideanLin_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i :=
  rfl

private theorem mul_toEuclideanLin {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) :
    (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

end EuclideanHelpers

section RowSpaceProjector

variable {r p : ℕ}

/-- Orthogonal projection matrix `P(G) = Gᵀ (G Gᵀ)⁻¹ G ∈ ℝ^{p × p}` onto the row space of
`G ∈ ℝ^{r × p}` (Equation 7). -/
noncomputable def rowSpaceProj (G : Matrix (Fin r) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Gᵀ * (G * Gᵀ)⁻¹ * G

/-- Definitional expansion of `rowSpaceProj`. -/
theorem rowSpaceProj_def (G : Matrix (Fin r) (Fin p) ℝ) :
    rowSpaceProj G = Gᵀ * (G * Gᵀ)⁻¹ * G :=
  rfl

/-- `rowSpaceProj G` is symmetric (`Pᵀ = P`). -/
theorem rowSpaceProj_transpose (G : Matrix (Fin r) (Fin p) ℝ) :
    (rowSpaceProj G)ᵀ = rowSpaceProj G := by
  simp only [rowSpaceProj_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- When `G * Gᵀ` is invertible, `rowSpaceProj G` is idempotent (`P * P = P`). -/
theorem rowSpaceProj_idem {G : Matrix (Fin r) (Fin p) ℝ} (hG : IsUnit (G * Gᵀ).det) :
    rowSpaceProj G * rowSpaceProj G = rowSpaceProj G := by
  calc
    rowSpaceProj G * rowSpaceProj G
        = Gᵀ * (G * Gᵀ)⁻¹ * ((G * Gᵀ) * (G * Gᵀ)⁻¹) * G := by
          simp [rowSpaceProj_def, Matrix.mul_assoc]
    _ = Gᵀ * (G * Gᵀ)⁻¹ * (1 : Matrix (Fin r) (Fin r) ℝ) * G := by
          rw [Matrix.mul_nonsing_inv (G * Gᵀ) hG]
    _ = rowSpaceProj G := by simp [rowSpaceProj_def]

/-- When `G * Gᵀ` is invertible, `G * rowSpaceProj G = G`. -/
theorem mul_rowSpaceProj {G : Matrix (Fin r) (Fin p) ℝ} (hG : IsUnit (G * Gᵀ).det) :
    G * rowSpaceProj G = G := by
  calc
    G * rowSpaceProj G = ((G * Gᵀ) * (G * Gᵀ)⁻¹) * G := by
      simp [rowSpaceProj_def, Matrix.mul_assoc]
    _ = (1 : Matrix (Fin r) (Fin r) ℝ) * G := by
      rw [Matrix.mul_nonsing_inv (G * Gᵀ) hG]
    _ = G := Matrix.one_mul G

/-- When `G * Gᵀ` is invertible, `(1 - rowSpaceProj G) * rowSpaceProj G = 0`. -/
theorem one_sub_rowSpaceProj_mul_rowSpaceProj {G : Matrix (Fin r) (Fin p) ℝ}
    (hG : IsUnit (G * Gᵀ).det) :
    (1 - rowSpaceProj G) * rowSpaceProj G = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, rowSpaceProj_idem hG, sub_self]

/-- When `G * Gᵀ` is invertible, `rowSpaceProj G * (1 - rowSpaceProj G) = 0`. -/
theorem rowSpaceProj_mul_one_sub_rowSpaceProj {G : Matrix (Fin r) (Fin p) ℝ}
    (hG : IsUnit (G * Gᵀ).det) :
    rowSpaceProj G * (1 - rowSpaceProj G) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, rowSpaceProj_idem hG, sub_self]

/-- Positive smallest singular value `0 < G.singularValue (r - 1)` (`1 ≤ r`) implies invertibility
of the Gram matrix `G * Gᵀ`. -/
theorem isUnit_gram_det_of_singularValue_pos (hr : 1 ≤ r)
    {G : Matrix (Fin r) (Fin p) ℝ} (hσ : 0 < G.singularValue (r - 1)) :
    IsUnit (G * Gᵀ).det := by
  have hinj : Function.Injective (G * Gᵀ).toEuclideanLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hnorm_sq : ‖Gᵀ.toEuclideanLin x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_transpose,
        ← mul_toEuclideanLin, hx, inner_zero_left]
    have hGT_zero : Gᵀ.toEuclideanLin x = 0 := by
      have hnorm_zero : ‖Gᵀ.toEuclideanLin x‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
      exact norm_eq_zero.mp hnorm_zero
    have hlow : G.singularValue (r - 1) * ‖x‖ ≤ ‖Gᵀ.toEuclideanLin x‖ := by
      simpa [Matrix.singularValue_transpose] using
        Matrix.singularValue_min_mul_norm_le_norm_apply hr Gᵀ x
    rw [hGT_zero, norm_zero] at hlow
    have hx_norm : ‖x‖ ≤ 0 := nonpos_of_mul_nonpos_right hlow hσ
    exact norm_le_zero_iff.mp hx_norm
  have hker : LinearMap.ker (G * Gᵀ).toEuclideanLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hsurj : Function.Surjective (G * Gᵀ).toEuclideanLin := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hdim := LinearMap.finrank_range_add_finrank_ker (G * Gᵀ).toEuclideanLin
    rw [hker, finrank_bot, add_zero] at hdim
    exact hdim
  let e : EuclideanSpace ℝ (Fin r) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearEquiv.ofBijective (G * Gᵀ).toEuclideanLin ⟨hinj, hsurj⟩
  let B : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.toEuclideanLin.symm (e.symm : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
  have hBA : B * (G * Gᵀ) = 1 := by
    apply Matrix.toEuclideanLin.injective
    ext x i
    rw [mul_toEuclideanLin, one_toEuclideanLin]
    have hB_apply : B.toEuclideanLin ((G * Gᵀ).toEuclideanLin x) =
        e.symm ((G * Gᵀ).toEuclideanLin x) :=
      LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) _
    rw [hB_apply]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i) (e.symm_apply_apply x)
  exact Matrix.isUnit_det_of_left_inverse hBA

/-- Operator norm bound `spectralNorm ((G * Gᵀ)⁻¹ * G) ≤ (G.singularValue (r - 1))⁻¹`
for `1 ≤ r` and `0 < G.singularValue (r - 1)`. -/
theorem spectralNorm_inv_gram_mul_le (hr : 1 ≤ r)
    {G : Matrix (Fin r) (Fin p) ℝ} (hσ : 0 < G.singularValue (r - 1)) :
    Matrix.spectralNorm ((G * Gᵀ)⁻¹ * G) ≤ (G.singularValue (r - 1))⁻¹ := by
  have hG : IsUnit (G * Gᵀ).det := isUnit_gram_det_of_singularValue_pos hr hσ
  let A : Matrix (Fin r) (Fin r) ℝ := G * Gᵀ
  let B : Matrix (Fin r) (Fin p) ℝ := A⁻¹ * G
  have hAT : Aᵀ = A := by simp [A, Matrix.transpose_mul]
  have hBBT : B * Bᵀ = A⁻¹ := by
    calc
      B * Bᵀ = A⁻¹ * (G * Gᵀ) * (A⁻¹)ᵀ := by
        simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (A⁻¹ * A) * A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAT]
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hG]
      _ = A⁻¹ := Matrix.one_mul A⁻¹
  have hAinv_norm : Matrix.spectralNorm A⁻¹ ≤ ((G.singularValue (r - 1)) ^ 2)⁻¹ := by
    rw [Matrix.spectralNorm_le_iff (inv_nonneg.mpr (sq_nonneg _))]
    intro x
    let y : EuclideanSpace ℝ (Fin r) := A⁻¹.toEuclideanLin x
    have hAy : A.toEuclideanLin y = x := by
      calc
        A.toEuclideanLin y = (A * A⁻¹).toEuclideanLin x := (mul_toEuclideanLin A A⁻¹ x).symm
        _ = (1 : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin x := by
              rw [Matrix.mul_nonsing_inv A hG]
        _ = x := one_toEuclideanLin x
    have hGT_low : G.singularValue (r - 1) * ‖y‖ ≤ ‖Gᵀ.toEuclideanLin y‖ := by
      simpa [Matrix.singularValue_transpose] using
        Matrix.singularValue_min_mul_norm_le_norm_apply hr Gᵀ y
    have hGT_sq : ‖Gᵀ.toEuclideanLin y‖ ^ 2 = ⟪y, x⟫_ℝ := by
      calc
        ‖Gᵀ.toEuclideanLin y‖ ^ 2 = ⟪Gᵀ.toEuclideanLin y, Gᵀ.toEuclideanLin y⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
        _ = ⟪y, G.toEuclideanLin (Gᵀ.toEuclideanLin y)⟫_ℝ := by
              rw [inner_toEuclideanLin_transpose, Matrix.transpose_transpose]
        _ = ⟪y, A.toEuclideanLin y⟫_ℝ := by rw [← mul_toEuclideanLin]
        _ = ⟪y, x⟫_ℝ := by rw [hAy]
    have hquad : (G.singularValue (r - 1)) ^ 2 * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
      calc
        (G.singularValue (r - 1)) ^ 2 * ‖y‖ ^ 2
            = (G.singularValue (r - 1) * ‖y‖) ^ 2 := by ring
        _ ≤ ‖Gᵀ.toEuclideanLin y‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hσ.le (norm_nonneg y)) hGT_low 2
        _ = ⟪y, x⟫_ℝ := hGT_sq
        _ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
    by_cases hy0 : y = 0
    · have hx0 : A⁻¹.toEuclideanLin x = 0 := hy0
      rw [hx0, norm_zero]
      positivity
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have h1 : (G.singularValue (r - 1)) ^ 2 * ‖y‖ ≤ ‖x‖ := by nlinarith
      rw [inv_mul_eq_div, le_div_iff₀' (sq_pos_of_pos hσ)]
      exact h1
  have hB_sq : Matrix.spectralNorm B ^ 2 ≤ ((G.singularValue (r - 1))⁻¹) ^ 2 := by
    rw [← Matrix.spectralNorm_mul_transpose_self B, hBBT, inv_pow]
    exact hAinv_norm
  exact (sq_le_sq₀ (Matrix.spectralNorm_nonneg B) (inv_nonneg.mpr hσ.le)).mp hB_sq

end RowSpaceProjector

section MatrixCalculusHelpers

private theorem matrix_hasDerivAt_iff {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let g : ℝ → m → n → ℝ := f
  let g' : ℝ →L[ℝ] m → n → ℝ := ContinuousLinearMap.toSpanSingleton ℝ (f' : m → n → ℝ)
  have hg : HasDerivAt f f' t ↔ HasFDerivAt g g' t := Iff.rfl
  rw [hg, hasFDerivAt_pi']
  refine forall_congr' fun i ↦ ?_
  rw [hasFDerivAt_pi']
  refine forall_congr' fun j ↦ ?_
  have hproj : ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp g')) =
      ContinuousLinearMap.toSpanSingleton ℝ (f' i j) := by
    refine ContinuousLinearMap.ext fun c ↦ ?_
    rfl
  rw [hproj]
  exact Iff.rfl

private theorem matrix_hasDerivAt_transpose {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t := by
  rw [matrix_hasDerivAt_iff] at hf ⊢
  exact fun i j ↦ hf j i

private theorem matrix_hasDerivAt_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {f' : Matrix l m ℝ}
    {g : ℝ → Matrix m n ℝ} {g' : Matrix m n ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  rw [matrix_hasDerivAt_iff] at hf hg ⊢
  intro i k
  have hsum : HasDerivAt (fun s ↦ ∑ j : m, f s i j * g s j k)
      (∑ j : m, (f' i j * g t j k + f t i j * g' j k)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hf i j).mul (hg j k)
  refine hsum.congr_deriv ?_
  simp [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib]

open scoped Matrix.Norms.Operator in
private theorem matrix_hasDerivAt_inv_op {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ}
    (hA_entry : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hA_unit : IsUnit (A t)) :
    ∀ i j, HasDerivAt (fun s ↦ (A s)⁻¹ i j) ((-(A t)⁻¹ * A' * (A t)⁻¹) i j) t := by
  have h_eq : ∀ M : Matrix n n ℝ,
      ∑ i : n, ∑ j : n, M i j • Matrix.single i j (1 : ℝ) = M := by
    intro M
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hA_op : HasDerivAt A A' t := by
    have hsum : HasDerivAt
        (fun s ↦ ∑ i : n, ∑ j : n, A s i j • Matrix.single i j (1 : ℝ))
        (∑ i : n, ∑ j : n, A' i j • Matrix.single i j (1 : ℝ)) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (hA_entry i j).smul_const (Matrix.single i j (1 : ℝ))
    simpa only [h_eq] using hsum
  have hinv_op := (Matrix.hasFDerivAt_inv_of_isUnit (𝕜 := ℝ) hA_unit).comp_hasDerivAt t hA_op
  intro i j
  let coord : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcoord := (LinearMap.toContinuousLinearMap coord).hasFDerivAt.comp_hasDerivAt t hinv_op
  refine hcoord.congr_deriv ?_
  change coord ((-((ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ)) (A t)⁻¹) (A t)⁻¹) A') = _
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Matrix.neg_mul, Matrix.mul_assoc]
  rfl

private theorem matrix_hasDerivAt_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hA_unit : IsUnit (A t)) :
    HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * A' * (A t)⁻¹) t :=
  matrix_hasDerivAt_iff.mpr (matrix_hasDerivAt_inv_op (matrix_hasDerivAt_iff.mp hA) hA_unit)

private theorem euclideanSpace_hasDerivAt_coord {p : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin p)} {v' : EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (hv : HasDerivAt v v' t) (j : Fin p) :
    HasDerivAt (fun s ↦ (v s).ofLp j) (v'.ofLp j) t := by
  let coord : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ w.ofLp j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (LinearMap.toContinuousLinearMap coord).hasFDerivAt.comp_hasDerivAt t hv

end MatrixCalculusHelpers

section ProjectorDerivativeAndGradientFlow

variable {r p C n : ℕ}

/-- **Appendix B derivative formula**: If `G : ℝ → Matrix (Fin r) (Fin p) ℝ` has derivative `G'`
at `t` and `G t * (G t)ᵀ` is invertible, then `s ↦ rowSpaceProj (G s)` has derivative
`X + Xᵀ` at `t`, where `X = (1 - rowSpaceProj (G t)) * G'ᵀ * (G t * (G t)ᵀ)⁻¹ * G t`. -/
theorem hasDerivAt_rowSpaceProj {G : ℝ → Matrix (Fin r) (Fin p) ℝ}
    {G' : Matrix (Fin r) (Fin p) ℝ} {t : ℝ}
    (hG : HasDerivAt G G' t) (hGram : IsUnit (G t * (G t)ᵀ).det) :
    let P := rowSpaceProj (G t)
    let X := (1 - P) * G'ᵀ * (G t * (G t)ᵀ)⁻¹ * G t
    HasDerivAt (fun s ↦ rowSpaceProj (G s)) (X + Xᵀ) t := by
  classical
  intro P X
  let A : ℝ → Matrix (Fin r) (Fin r) ℝ := fun s ↦ G s * (G s)ᵀ
  let A' : Matrix (Fin r) (Fin r) ℝ := G' * (G t)ᵀ + G t * G'ᵀ
  have hGT : HasDerivAt (fun s ↦ (G s)ᵀ) G'ᵀ t := matrix_hasDerivAt_transpose hG
  have hA : HasDerivAt A A' t := matrix_hasDerivAt_mul hG hGT
  have hA_unit : IsUnit (A t) := (Matrix.isUnit_iff_isUnit_det (A t)).mpr hGram
  have hAinv : HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * A' * (A t)⁻¹) t :=
    matrix_hasDerivAt_inv hA hA_unit
  have hprod1 : HasDerivAt (fun s ↦ (G s)ᵀ * (A s)⁻¹)
      (G'ᵀ * (A t)⁻¹ + (G t)ᵀ * (-(A t)⁻¹ * A' * (A t)⁻¹)) t :=
    matrix_hasDerivAt_mul hGT hAinv
  have hprod2 : HasDerivAt (fun s ↦ (G s)ᵀ * (A s)⁻¹ * G s)
      ((G'ᵀ * (A t)⁻¹ + (G t)ᵀ * (-(A t)⁻¹ * A' * (A t)⁻¹)) * G t +
        (G t)ᵀ * (A t)⁻¹ * G') t :=
    matrix_hasDerivAt_mul hprod1 hG
  have hAT : (A t)ᵀ = A t := by simp [A, Matrix.transpose_mul]
  have hPT : Pᵀ = P := rowSpaceProj_transpose (G t)
  have hXT : Xᵀ = (G t)ᵀ * (A t)⁻¹ * G' * (1 - P) := by
    simp only [X, A, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hAT, hPT, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.mul_assoc]
  have hexpand :
      ((G'ᵀ * (A t)⁻¹ + (G t)ᵀ * (-(A t)⁻¹ * A' * (A t)⁻¹)) * G t +
        (G t)ᵀ * (A t)⁻¹ * G') = X + Xᵀ := by
    rw [hXT]
    simp only [X, A', P, rowSpaceProj_def, A, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  exact hexpand ▸ hprod2

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_add_transpose_of_orth
    {P Y : Matrix (Fin p) (Fin p) ℝ}
    (hPT : Pᵀ = P) (hP_orth : (1 - P) * P = 0)
    (hY_left : (1 - P) * Y = Y) (hY_right : Y * P = Y) :
    ‖Y + Yᵀ‖ ^ 2 = 2 * ‖Y‖ ^ 2 := by
  have hYY : Y * Y = 0 := by
    calc
      Y * Y = (Y * P) * ((1 - P) * Y) := by rw [hY_right, hY_left]
      _ = Y * (P * (1 - P)) * Y := by simp [Matrix.mul_assoc]
      _ = 0 := by
        have hP1 : P * (1 - P) = 0 := by
          have ht := congrArg Matrix.transpose hP_orth
          simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hPT] using ht
        rw [hP1, Matrix.mul_zero, Matrix.zero_mul]
  have hYTYT : Yᵀ * Yᵀ = 0 := by
    rw [← Matrix.transpose_mul, hYY, Matrix.transpose_zero]
  have hsq_gen : ∀ Z : Matrix (Fin p) (Fin p) ℝ, ‖Z‖ ^ 2 = (Zᵀ * Z).trace := by
    intro Z
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    simp [Matrix.trace, Matrix.mul_apply]
  rw [hsq_gen (Y + Yᵀ), hsq_gen Y, Matrix.transpose_add, Matrix.transpose_transpose,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hYY, hYTYT,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_zero,
    Matrix.trace_mul_comm Y Yᵀ]
  ring

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 1 (`thm:subspace_change`)**: Let `G(t) ∈ ℝ^{(C-1) × p}` have `c`-th row
`(g_c(θ(t)) - g(θ(t)))ᵀ` for `c ∈ Fin (C - 1)` (`2 ≤ C`), where `θ(t)` evolves by gradient flow
`θ̇(t) = -g(θ(t))` (Equation 8) with class gradient derivatives `ġ_c(t) = -H_c(t) g(t)` and
full gradient derivative `ġ(t) = -H(t) g(t)`. Then for `P(t) = rowSpaceProj (G(t))`,
`‖Ṗ(t)‖_F^2 ≤ (4 / σ_min(G(t))^2) * ((C - 1) * ‖(1 - P(t)) H(t) g(t)‖_2^2 +`
`∑_{c=1}^{C-1} ‖(1 - P(t)) H_c(t) g(t)‖_2^2)`. -/
theorem thm_subspace_change (hC : 2 ≤ C)
    (θ : ℝ → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (gc : Fin C → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (H : Matrix (Fin p) (Fin p) ℝ)
    (Hc : Fin C → Matrix (Fin p) (Fin p) ℝ)
    {t : ℝ}
    (hgf : HasDerivAt θ (-g (θ t)) t)
    (hg_fderiv : HasFDerivAt g (LinearMap.toContinuousLinearMap H.toEuclideanLin) (θ t))
    (hgc_fderiv : ∀ c : Fin C,
      HasFDerivAt (gc c) (LinearMap.toContinuousLinearMap (Hc c).toEuclideanLin) (θ t))
    (hσ : 0 < (Matrix.of fun (c : Fin (C - 1)) (j : Fin p) ↦
      (gc ⟨c.val, by omega⟩ (θ t) - g (θ t)).ofLp j).singularValue (C - 2)) :
    let G : ℝ → Matrix (Fin (C - 1)) (Fin p) ℝ := fun s ↦
      Matrix.of fun c j ↦ (gc ⟨c.val, by omega⟩ (θ s) - g (θ s)).ofLp j
    let P := rowSpaceProj (G t)
    ∃ P' : Matrix (Fin p) (Fin p) ℝ,
      HasDerivAt (fun s ↦ rowSpaceProj (G s)) P' t ∧
      ‖P'‖ ^ 2 ≤ (4 / (G t).singularValue (C - 2) ^ 2) *
        (((C - 1 : ℕ) : ℝ) * ‖((1 - P) * H).toEuclideanLin (g (θ t))‖ ^ 2 +
          ∑ c : Fin (C - 1),
            ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ ^ 2) := by
  classical
  intro G P
  have hg_deriv : HasDerivAt (fun s ↦ g (θ s)) (H.toEuclideanLin (-g (θ t))) t :=
    hg_fderiv.comp_hasDerivAt t hgf
  have hgc_deriv : ∀ c : Fin C,
      HasDerivAt (fun s ↦ gc c (θ s)) ((Hc c).toEuclideanLin (-g (θ t))) t :=
    fun c ↦ (hgc_fderiv c).comp_hasDerivAt t hgf
  have hr : 1 ≤ C - 1 := by omega
  have hr_sub : (C - 1) - 1 = C - 2 := by omega
  have hσ' : 0 < (G t).singularValue ((C - 1) - 1) := by
    rw [hr_sub]
    exact hσ
  have hGram : IsUnit (G t * (G t)ᵀ).det := isUnit_gram_det_of_singularValue_pos hr hσ'
  let G' : Matrix (Fin (C - 1)) (Fin p) ℝ :=
    Matrix.of fun c j ↦ (((H - Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t)))).ofLp j
  have hG_deriv : HasDerivAt G G' t := by
    rw [matrix_hasDerivAt_iff]
    intro c j
    have hc_sub : HasDerivAt (fun s ↦ (gc ⟨c.val, by omega⟩ (θ s)).ofLp j - (g (θ s)).ofLp j)
        (((Hc ⟨c.val, by omega⟩).toEuclideanLin (-g (θ t))).ofLp j -
          (H.toEuclideanLin (-g (θ t))).ofLp j) t :=
      (euclideanSpace_hasDerivAt_coord (hgc_deriv ⟨c.val, by omega⟩) j).sub
        (euclideanSpace_hasDerivAt_coord hg_deriv j)
    refine hc_sub.congr_deriv ?_
    have hneg : (-g (θ t)).ofLp = -(g (θ t)).ofLp := rfl
    simp only [G', Matrix.of_apply, toEuclideanLin_coord, Matrix.sub_mulVec,
      hneg, Matrix.mulVec_neg, Pi.sub_apply, Pi.neg_apply]
    ring
  let X : Matrix (Fin p) (Fin p) ℝ := (1 - P) * G'ᵀ * (G t * (G t)ᵀ)⁻¹ * G t
  refine ⟨X + Xᵀ, hasDerivAt_rowSpaceProj hG_deriv hGram, ?_⟩
  have hP_orth : (1 - P) * P = 0 := one_sub_rowSpaceProj_mul_rowSpaceProj hGram
  have hPP : P * P = P := rowSpaceProj_idem hGram
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have hX_left : (1 - P) * X = X := by
    calc
      (1 - P) * X = ((1 - P) * (1 - P)) * G'ᵀ * (G t * (G t)ᵀ)⁻¹ * G t := by
        simp [X, Matrix.mul_assoc]
      _ = X := by rw [h1P_idem]
  have hX_right : X * P = X := by
    calc
      X * P = (1 - P) * G'ᵀ * (G t * (G t)ᵀ)⁻¹ * (G t * P) := by
        simp [X, Matrix.mul_assoc]
      _ = X := by rw [mul_rowSpaceProj hGram]
  have hnorm_P'_sq : ‖X + Xᵀ‖ ^ 2 = 2 * ‖X‖ ^ 2 :=
    frobenius_norm_sq_add_transpose_of_orth (rowSpaceProj_transpose (G t)) hP_orth hX_left hX_right
  have hX_bound : ‖X‖ ≤
      ((G t).singularValue (C - 2))⁻¹ * ‖(1 - P) * G'ᵀ‖ := by
    have hmul : ‖((1 - P) * G'ᵀ) * ((G t * (G t)ᵀ)⁻¹ * G t)‖ ≤
        ‖(1 - P) * G'ᵀ‖ * Matrix.spectralNorm ((G t * (G t)ᵀ)⁻¹ * G t) :=
      Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
    have hspec : Matrix.spectralNorm ((G t * (G t)ᵀ)⁻¹ * G t) ≤
        ((G t).singularValue (C - 2))⁻¹ := by
      simpa [hr_sub] using spectralNorm_inv_gram_mul_le hr hσ'
    calc
      ‖X‖ = ‖((1 - P) * G'ᵀ) * ((G t * (G t)ᵀ)⁻¹ * G t)‖ := by
        simp [X, Matrix.mul_assoc]
      _ ≤ ‖(1 - P) * G'ᵀ‖ * Matrix.spectralNorm ((G t * (G t)ᵀ)⁻¹ * G t) := hmul
      _ ≤ ‖(1 - P) * G'ᵀ‖ * ((G t).singularValue (C - 2))⁻¹ :=
        mul_le_mul_of_nonneg_left hspec (norm_nonneg _)
      _ = ((G t).singularValue (C - 2))⁻¹ * ‖(1 - P) * G'ᵀ‖ := mul_comm _ _
  have hcol_sq : ‖(1 - P) * G'ᵀ‖ ^ 2 =
      ∑ c : Fin (C - 1),
        ‖((1 - P) * (H - Hc ⟨c.val, by omega⟩)).toEuclideanLin (g (θ t))‖ ^ 2 := by
    have hsq_gen : ‖(1 - P) * G'ᵀ‖ ^ 2 =
        ∑ c : Fin (C - 1), ∑ j : Fin p,
          (((1 - P) * G'ᵀ : Matrix (Fin p) (Fin (C - 1)) ℝ) j c) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm
    rw [hsq_gen]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    simp only [G', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      toEuclideanLin_coord, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hsum_bound : ‖(1 - P) * G'ᵀ‖ ^ 2 ≤
      2 * (((C - 1 : ℕ) : ℝ) * ‖((1 - P) * H).toEuclideanLin (g (θ t))‖ ^ 2 +
        ∑ c : Fin (C - 1),
          ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ ^ 2) := by
    rw [hcol_sq]
    have hterm : ∀ c : Fin (C - 1),
        ‖((1 - P) * (H - Hc ⟨c.val, by omega⟩)).toEuclideanLin (g (θ t))‖ ^ 2 ≤
          2 * ‖((1 - P) * H).toEuclideanLin (g (θ t))‖ ^ 2 +
          2 * ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ ^ 2 := by
      intro c
      have hvec_sub : ((1 - P) * (H - Hc ⟨c.val, by omega⟩)).toEuclideanLin (g (θ t)) =
          ((1 - P) * H).toEuclideanLin (g (θ t)) -
            ((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t)) := by
        rw [Matrix.mul_sub]
        ext j
        simp [toEuclideanLin_coord]
      rw [hvec_sub]
      have htri : ‖((1 - P) * H).toEuclideanLin (g (θ t)) -
          ((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ ≤
          ‖((1 - P) * H).toEuclideanLin (g (θ t))‖ +
            ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ :=
        norm_sub_le _ _
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (‖((1 - P) * H).toEuclideanLin (g (θ t))‖ +
          ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖) ^ 2 ≤
          2 * ‖((1 - P) * H).toEuclideanLin (g (θ t))‖ ^ 2 +
          2 * ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ ^ 2 := by
        nlinarith [sq_nonneg (‖((1 - P) * H).toEuclideanLin (g (θ t))‖ -
          ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖)]
      exact hsq1.trans hsq2
    calc
      ∑ c : Fin (C - 1),
          ‖((1 - P) * (H - Hc ⟨c.val, by omega⟩)).toEuclideanLin (g (θ t))‖ ^ 2
          ≤ ∑ c : Fin (C - 1),
              (2 * ‖((1 - P) * H).toEuclideanLin (g (θ t))‖ ^ 2 +
               2 * ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ ^ 2) :=
            Finset.sum_le_sum fun c _ ↦ hterm c
      _ = 2 * (((C - 1 : ℕ) : ℝ) * ‖((1 - P) * H).toEuclideanLin (g (θ t))‖ ^ 2 +
            ∑ c : Fin (C - 1),
              ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have hX_sq : ‖X‖ ^ 2 ≤
      (((G t).singularValue (C - 2))⁻¹ * ‖(1 - P) * G'ᵀ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg X) hX_bound 2
  calc
    ‖X + Xᵀ‖ ^ 2 = 2 * ‖X‖ ^ 2 := hnorm_P'_sq
    _ ≤ 2 * ((((G t).singularValue (C - 2))⁻¹ * ‖(1 - P) * G'ᵀ‖) ^ 2) :=
      mul_le_mul_of_nonneg_left hX_sq zero_le_two
    _ = (2 / (G t).singularValue (C - 2) ^ 2) * ‖(1 - P) * G'ᵀ‖ ^ 2 := by
      rw [mul_pow, inv_pow]; ring
    _ ≤ (2 / (G t).singularValue (C - 2) ^ 2) *
          (2 * (((C - 1 : ℕ) : ℝ) * ‖((1 - P) * H).toEuclideanLin (g (θ t))‖ ^ 2 +
            ∑ c : Fin (C - 1),
              ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = (4 / (G t).singularValue (C - 2) ^ 2) *
          (((C - 1 : ℕ) : ℝ) * ‖((1 - P) * H).toEuclideanLin (g (θ t))‖ ^ 2 +
            ∑ c : Fin (C - 1),
              ‖((1 - P) * Hc ⟨c.val, by omega⟩).toEuclideanLin (g (θ t))‖ ^ 2) := by ring

end ProjectorDerivativeAndGradientFlow

end Papers.arxiv_2609_31983
