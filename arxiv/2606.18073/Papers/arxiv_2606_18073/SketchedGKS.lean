module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Mirjeta Pasha, "A Sketched
   Generalized Krylov Subspace Method for Large-Scale Regularization", arXiv:2606.18073 (v1),
   https://arxiv.org/abs/2606.18073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18073.Sketching
public import Papers.arxiv_2606_18073.TikhonovGKS

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sketched Generalized Krylov Subspace Method (sGKS): Equivalence and Quasi-Optimality

Formalization of the Sketched Generalized Krylov Subspace (sGKS) algorithm and its theoretical
properties:

1. **Sketched projected Tikhonov problem and QR compression**: `sketchedProjectedTikhonovVal`,
   equivalence with `tikhonovVal (S_A * A * W) (S_L * L * W) (S_A b) lam`, sketched thin-QR
   compression identity, sketched normal equations, gradient subspace containment, and equivalence
   of sketched-gradient GKS with GKS on the sketched functional.
2. **Exact equivalence between GKS and unsketched sGKS (`sGKS₀`)**: unorthogonalized recurrence
   `sgksUnsketchedBasis`, `sgksUnsketchedProjectedSol`, `sgksUnsketchedIterate`,
   `sgksUnsketchedGrad`, and `prop_equivalent_gks_sgksUnsketched` proving `x_k^{GKS} = x_k^{sGKS₀}`
   and `range(W_k) = range(V_k)` for all `k ≥ 0`.
3. **Quasi-optimality of the sketched Tikhonov objective**: `prop_res_sketching` and
   `prop_res_sketching_minimizer` bounding
   `‖A W_k y_k^{sGKS} - b‖₂² + lam ‖L W_k y_k^{sGKS}‖₂² ≤ ((1 + γ) / (1 - γ))
   (‖A W_k y_k^{sGKS₀} - b‖₂² + lam ‖L W_k y_k^{sGKS₀}‖₂²)`.

## Main declarations

- `Papers.«arxiv-2606.18073».sketchedProjectedTikhonovVal`,
  `Papers.«arxiv-2606.18073».sketchedProjectedTikhonovVal_eq_qr`,
  `Papers.«arxiv-2606.18073».isMinOn_sketchedProjectedTikhonovVal_iff_normal`,
  `Papers.«arxiv-2606.18073».sketchedGradDirection`,
  `Papers.«arxiv-2606.18073».gradTikhonov_sub_mem_range`.
- `Papers.«arxiv-2606.18073».sgksUnsketchedBasis`,
  `Papers.«arxiv-2606.18073».sgksUnsketchedProjectedSol`,
  `Papers.«arxiv-2606.18073».sgksUnsketchedIterate`,
  `Papers.«arxiv-2606.18073».sgksUnsketchedGrad`,
  `Papers.«arxiv-2606.18073».prop_equivalent_gks_sgksUnsketched`.
- `Papers.«arxiv-2606.18073».hasJointTrivialKernel_sketched`,
  `Papers.«arxiv-2606.18073».prop_res_sketching`,
  `Papers.«arxiv-2606.18073».prop_res_sketching_minimizer`.

## Source correspondence

- `Current_GKSpreprint.tex` (`arXiv:2606.18073v1`), Section 3
  (Eqs. (14)–(16), Algorithm 2) and Section 3.1 (Eq. (17), Proposition 1, Proposition 2).

## Formalization notes

- In Proposition 2, `S_A` must be an `ε_A`-subspace embedding of `range(A * W_k) ⊔ (ℝ ∙ b)`
  (rather than `range(A * W_k)` alone) with `0 ≤ ε_A, ε_L < 1`, and the denominator uses `1 - γ`
  (`γ = max ε_A ε_L`) rather than `1 - θ` (`θ = min ε_A ε_L`); see
  `Papers/arxiv-2606.18073/README.md` (`## Formalization Notes`) and
  `Papers/arxiv-2606.18073/TomographyOperators.lean`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2606_18073

private lemma toEuclideanLin_mul_eq' {m r p : Type*} [Fintype r] [Fintype p]
    [DecidableEq r] [DecidableEq p] (A : Matrix m r ℝ) (B : Matrix r p ℝ)
    (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

/-! ### 1. Sketched Projected Tikhonov Objective, QR Compression, and Normal Equations -/

section SketchedProjected

variable {m n p s_A s_L r : Type*} [Fintype m] [Fintype n] [Fintype p]
  [Fintype s_A] [Fintype s_L] [Fintype r]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq r]

/-- Sketched projected Tikhonov objective
`‖S_A (A W y - b)‖₂² + lam * ‖S_L L W y‖₂²` on `EuclideanSpace ℝ r`. -/
noncomputable def sketchedProjectedTikhonovVal (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (S_A : Matrix s_A m ℝ) (S_L : Matrix s_L p ℝ) (W : Matrix n r ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) (y : EuclideanSpace ℝ r) : ℝ :=
  ‖S_A.toEuclideanLin (A.toEuclideanLin (W.toEuclideanLin y) - b)‖ ^ 2 +
    lam * ‖S_L.toEuclideanLin (L.toEuclideanLin (W.toEuclideanLin y))‖ ^ 2

/-- Definitional expansion of `sketchedProjectedTikhonovVal`. -/
theorem sketchedProjectedTikhonovVal_def (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (S_A : Matrix s_A m ℝ) (S_L : Matrix s_L p ℝ) (W : Matrix n r ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) (y : EuclideanSpace ℝ r) :
    sketchedProjectedTikhonovVal A L S_A S_L W b lam y =
      ‖S_A.toEuclideanLin (A.toEuclideanLin (W.toEuclideanLin y) - b)‖ ^ 2 +
        lam * ‖S_L.toEuclideanLin (L.toEuclideanLin (W.toEuclideanLin y))‖ ^ 2 := rfl

/-- `sketchedProjectedTikhonovVal` equals
`tikhonovVal (S_A * A * W) (S_L * L * W) (S_A b) lam y`. -/
theorem sketchedProjectedTikhonovVal_eq_tikhonovVal
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (S_A : Matrix s_A m ℝ) (S_L : Matrix s_L p ℝ)
    (W : Matrix n r ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) (y : EuclideanSpace ℝ r) :
    sketchedProjectedTikhonovVal A L S_A S_L W b lam y =
      tikhonovVal (S_A * A * W) (S_L * L * W) (S_A.toEuclideanLin b) lam y := by
  rw [sketchedProjectedTikhonovVal_def, tikhonovVal_def, map_sub, toEuclideanLin_mul_eq',
    toEuclideanLin_mul_eq', toEuclideanLin_mul_eq', toEuclideanLin_mul_eq']

/-- **Sketched thin-QR compression identity**: when `S_A * A * W = Q_A * R_A` and
`S_L * L * W = Q_L * R_L` have orthonormal columns, `sketchedProjectedTikhonovVal` reduces to
`tikhonovVal R_A R_L (Q_Aᵀ S_A b) lam y` up to the `y`-independent constant
`‖(I - Q_A Q_Aᵀ) S_A b‖₂²`. -/
theorem sketchedProjectedTikhonovVal_eq_qr [DecidableEq s_A]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (S_A : Matrix s_A m ℝ) (S_L : Matrix s_L p ℝ)
    (W : Matrix n r ℝ) (Q_A : Matrix s_A r ℝ) (R_A : Matrix r r ℝ)
    (Q_L : Matrix s_L r ℝ) (R_L : Matrix r r ℝ)
    (hSAW : S_A * A * W = Q_A * R_A) (hQA : Q_A.IsUnitaryCols)
    (hSLW : S_L * L * W = Q_L * R_L) (hQL : Q_L.IsUnitaryCols)
    (b : EuclideanSpace ℝ m) (lam : ℝ) (y : EuclideanSpace ℝ r) :
    sketchedProjectedTikhonovVal A L S_A S_L W b lam y =
      tikhonovVal R_A R_L (Q_Aᵀ.toEuclideanLin (S_A.toEuclideanLin b)) lam y +
        ‖(1 - Q_A * Q_Aᵀ).toEuclideanLin (S_A.toEuclideanLin b)‖ ^ 2 := by
  classical
  rw [sketchedProjectedTikhonovVal_eq_tikhonovVal,
    projected_tikhonovVal_eq_qr (S_A * A) (S_L * L) W Q_A R_A Q_L R_L hSAW hQA hSLW hQL]

/-- Gradient direction `z_{k+1} = Aᵀ S_Aᵀ S_A (A W y - b) + lam Lᵀ S_Lᵀ S_L L W y` of the
sketched Tikhonov objective on `EuclideanSpace ℝ n`. -/
noncomputable def sketchedGradDirection [DecidableEq s_A] [DecidableEq s_L]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (S_A : Matrix s_A m ℝ) (S_L : Matrix s_L p ℝ) (W : Matrix n r ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) (y : EuclideanSpace ℝ r) : EuclideanSpace ℝ n :=
  Aᵀ.toEuclideanLin
      (S_Aᵀ.toEuclideanLin (S_A.toEuclideanLin (A.toEuclideanLin (W.toEuclideanLin y) - b))) +
    lam • Lᵀ.toEuclideanLin
      (S_Lᵀ.toEuclideanLin (S_L.toEuclideanLin (L.toEuclideanLin (W.toEuclideanLin y))))

/-- `sketchedGradDirection` coincides with the Tikhonov gradient of the sketched problem
`min_x ‖S_A A x - S_A b‖₂² + lam ‖S_L L x‖₂²` evaluated at `x = W y`. -/
theorem sketchedGradDirection_eq_gradTikhonov [DecidableEq s_A] [DecidableEq s_L]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (S_A : Matrix s_A m ℝ) (S_L : Matrix s_L p ℝ)
    (W : Matrix n r ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) (y : EuclideanSpace ℝ r) :
    sketchedGradDirection A L S_A S_L W b lam y =
      gradTikhonov (S_A * A) (S_L * L) (S_A.toEuclideanLin b) lam (W.toEuclideanLin y) := by
  rw [sketchedGradDirection, gradTikhonov_def, Matrix.transpose_mul, Matrix.transpose_mul,
    toEuclideanLin_mul_eq', toEuclideanLin_mul_eq', toEuclideanLin_mul_eq',
    toEuclideanLin_mul_eq', map_sub]

/-- Global minimization of `sketchedProjectedTikhonovVal` (`0 ≤ lam`) is equivalent to the
sketched normal equations `Wᵀ z_{k+1} = 0`. -/
theorem isMinOn_sketchedProjectedTikhonovVal_iff_normal [DecidableEq s_A] [DecidableEq s_L]
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (S_A : Matrix s_A m ℝ) (S_L : Matrix s_L p ℝ)
    (W : Matrix n r ℝ) (b : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ r) :
    IsMinOn (sketchedProjectedTikhonovVal A L S_A S_L W b lam) Set.univ y ↔
      Wᵀ.toEuclideanLin (sketchedGradDirection A L S_A S_L W b lam y) = 0 := by
  have hmin_iff : IsMinOn (sketchedProjectedTikhonovVal A L S_A S_L W b lam) Set.univ y ↔
      IsMinOn (tikhonovVal (S_A * A * W) (S_L * L * W) (S_A.toEuclideanLin b) lam) Set.univ y := by
    simp only [isMinOn_univ_iff, sketchedProjectedTikhonovVal_eq_tikhonovVal]
  rw [hmin_iff, isMinOn_tikhonovVal_iff_grad_eq_zero _ _ _ hlam]
  have hrel : Wᵀ.toEuclideanLin (sketchedGradDirection A L S_A S_L W b lam y) =
      gradTikhonov (S_A * A * W) (S_L * L * W) (S_A.toEuclideanLin b) lam y := by
    simp only [sketchedGradDirection, gradTikhonov_def, map_add, map_smul, map_sub,
      ← toEuclideanLin_mul_eq', Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hrel]

/-- The difference between any two Tikhonov gradients evaluated at `W y₁` and `W y₂` lies in
`range((Aᵀ A + lam Lᵀ L) W)`. -/
theorem gradTikhonov_sub_mem_range
    (A : Matrix m n ℝ) (L : Matrix p n ℝ) (W : Matrix n r ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) (y₁ y₂ : EuclideanSpace ℝ r) :
    gradTikhonov A L b lam (W.toEuclideanLin y₁) - gradTikhonov A L b lam (W.toEuclideanLin y₂) ∈
      LinearMap.range ((Aᵀ * A + lam • (Lᵀ * L)) * W).toEuclideanLin := by
  refine ⟨y₁ - y₂, WithLp.ofLp_injective 2 ?_⟩
  change ((Aᵀ * A + lam • (Lᵀ * L)) * W) *ᵥ (y₁.ofLp - y₂.ofLp) =
    (Aᵀ *ᵥ (A *ᵥ (W *ᵥ y₁.ofLp) - b.ofLp) + lam • (Lᵀ *ᵥ (L *ᵥ (W *ᵥ y₁.ofLp)))) -
      (Aᵀ *ᵥ (A *ᵥ (W *ᵥ y₂.ofLp) - b.ofLp) + lam • (Lᵀ *ᵥ (L *ᵥ (W *ᵥ y₂.ofLp))))
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub]
  module

end SketchedProjected

/-! ### 2. Exact Equivalence Between GKS and Unsketched sGKS (`sGKS₀`) -/

section EquivalenceOfGKSAndUnsketchedSGKS

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

/-- Sequence of unorthogonalized sGKS basis matrices `W_k : Matrix n (Fin (ℓ + k)) ℝ` using
unsketched projected Tikhonov solves (`sGKS₀`), appending `r_{k+1}^{sGKS₀}` directly without
reorthogonalization or normalization. -/
noncomputable def sgksUnsketchedBasis (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) {ℓ : ℕ} (W₀ : Matrix n (Fin ℓ) ℝ) :
    (k : ℕ) → Matrix n (Fin (ℓ + k)) ℝ
  | 0 => W₀
  | k + 1 =>
    let Wk := sgksUnsketchedBasis A L b lam W₀ k
    let yk := tikhonovMinimizer (A * Wk) (L * Wk) b lam
    appendCol Wk (gradTikhonov A L b lam (Wk.toEuclideanLin yk))

/-- Projected Tikhonov coefficient vector `y_k^{sGKS₀} ∈ ℝ^{ℓ + k}` at step `k`. -/
noncomputable def sgksUnsketchedProjectedSol (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) {ℓ : ℕ} (W₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin (ℓ + k)) :=
  tikhonovMinimizer (A * sgksUnsketchedBasis A L b lam W₀ k)
    (L * sgksUnsketchedBasis A L b lam W₀ k) b lam

/-- Unsketched sGKS iterate `x_k^{sGKS₀} = W_k y_k^{sGKS₀}` at step `k`. -/
noncomputable def sgksUnsketchedIterate (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) {ℓ : ℕ} (W₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    EuclideanSpace ℝ n :=
  (sgksUnsketchedBasis A L b lam W₀ k).toEuclideanLin
    (sgksUnsketchedProjectedSol A L b lam W₀ k)

/-- Unsketched sGKS Tikhonov gradient `r_{k+1}^{sGKS₀}` at step `k`. -/
noncomputable def sgksUnsketchedGrad (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) {ℓ : ℕ} (W₀ : Matrix n (Fin ℓ) ℝ) (k : ℕ) :
    EuclideanSpace ℝ n :=
  gradTikhonov A L b lam (sgksUnsketchedIterate A L b lam W₀ k)

omit [DecidableEq m] [DecidableEq p] in
/-- Right-multiplication by an invertible matrix `G : Matrix r r ℝ` preserves
`HasJointTrivialKernel` and transforms `tikhonovMinimizer` by `G⁻¹`. -/
theorem tikhonovMinimizer_mul_right_of_isUnit {r : Type*} [Fintype r] [DecidableEq r]
    {M : Matrix m r ℝ} {K : Matrix p r ℝ} (hker : Matrix.HasJointTrivialKernel M K)
    (b : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 < lam)
    {G : Matrix r r ℝ} (hG : IsUnit G) :
    Matrix.HasJointTrivialKernel (M * G) (K * G) ∧
      tikhonovMinimizer M K b lam = G.toEuclideanLin (tikhonovMinimizer (M * G) (K * G) b lam) := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hGinj : Function.Injective G.mulVec := fun x y hxy ↦ by
    have hmul : (G⁻¹ * G) *ᵥ x = (G⁻¹ * G) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    simpa only [Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec] using hmul
  have hkerG : Matrix.HasJointTrivialKernel (M * G) (K * G) := by
    intro y hMy hKy
    rw [← Matrix.mulVec_mulVec] at hMy hKy
    exact hGinj ((hker (G *ᵥ y) hMy hKy).trans (Matrix.mulVec_zero G).symm)
  refine ⟨hkerG, ?_⟩
  have hyG_min : IsMinOn (tikhonovVal (M * G) (K * G) b lam) Set.univ
      (tikhonovMinimizer (M * G) (K * G) b lam) :=
    (isMinOn_tikhonovVal_iff_eq_minimizer hkerG b hlam _).mpr rfl
  have hG_min : IsMinOn (tikhonovVal M K b lam) Set.univ
      (G.toEuclideanLin (tikhonovMinimizer (M * G) (K * G) b lam)) := by
    rw [isMinOn_univ_iff] at hyG_min ⊢
    intro w
    have hw := hyG_min (G⁻¹.toEuclideanLin w)
    have hGGinv : G.toEuclideanLin (G⁻¹.toEuclideanLin w) = w := by
      rw [← toEuclideanLin_mul_eq', Matrix.mul_nonsing_inv G hdet,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    have hval : ∀ z : EuclideanSpace ℝ r,
        tikhonovVal (M * G) (K * G) b lam z = tikhonovVal M K b lam (G.toEuclideanLin z) := by
      intro z
      rw [tikhonovVal_def, tikhonovVal_def, toEuclideanLin_mul_eq', toEuclideanLin_mul_eq']
    rw [hval, hval, hGGinv] at hw
    exact hw
  exact ((isMinOn_tikhonovVal_iff_eq_minimizer hker b hlam _).mp hG_min).symm

private lemma isUnit_borderUpperTriangular_zero {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : IsUnit G) {ρ : ℝ} (hρ : ρ ≠ 0) :
    IsUnit (borderUpperTriangular G 0 ρ) := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  let B := borderUpperTriangular G 0 ρ
  let Binv := borderUpperTriangular G⁻¹ 0 ρ⁻¹
  have hBBinv : B * Binv = 1 := by
    ext i j
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_castSucc, mul_inv_cancel₀ hρ]
    · intro jk
      simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_castSucc,
        Matrix.one_apply_ne (Fin.castSucc_ne_last jk).symm]
    · intro ik
      simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_castSucc,
        Matrix.one_apply_ne (Fin.castSucc_ne_last ik)]
    · intro jk ik
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv G hdet) ik) jk
      simpa [B, Binv, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply, Fin.castSucc_inj]
        using hmul
  have hBinvB : Binv * B = 1 := by
    ext i j
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_castSucc, inv_mul_cancel₀ hρ]
    · intro jk
      simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_castSucc,
        Matrix.one_apply_ne (Fin.castSucc_ne_last jk).symm]
    · intro ik
      simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_castSucc,
        Matrix.one_apply_ne (Fin.castSucc_ne_last ik)]
    · intro jk ik
      have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul G hdet) ik) jk
      simpa [B, Binv, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply, Fin.castSucc_inj]
        using hmul
  exact ⟨⟨B, Binv, hBBinv, hBinvB⟩, rfl⟩

omit [DecidableEq n] in
/-- If `W₀` has injective `mulVec` and `range(W₀) = range(V₀)`, there exists an invertible
change-of-basis matrix `G₀ : Matrix (Fin ℓ) (Fin ℓ) ℝ` (`IsUnit G₀`) such that `W₀ = V₀ * G₀`. -/
theorem exists_isUnit_mul_eq_of_range_eq {ℓ : ℕ}
    {V₀ W₀ : Matrix n (Fin ℓ) ℝ} (hV₀ : V₀.IsUnitaryCols)
    (hWinj : Function.Injective W₀.mulVec)
    (hrange : LinearMap.range W₀.toEuclideanLin = LinearMap.range V₀.toEuclideanLin) :
    ∃ G₀ : Matrix (Fin ℓ) (Fin ℓ) ℝ, IsUnit G₀ ∧ W₀ = V₀ * G₀ := by
  classical
  let G₀ : Matrix (Fin ℓ) (Fin ℓ) ℝ := V₀ᵀ * W₀
  have hV₀tV₀ : V₀ᵀ * V₀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isUnitaryCols_iff.mp hV₀
  have hW₀_eq : W₀ = V₀ * G₀ := by
    ext i j
    have hj_mem : WithLp.toLp 2 (fun r ↦ W₀ r j) ∈ LinearMap.range V₀.toEuclideanLin := by
      rw [← hrange]
      refine ⟨WithLp.toLp 2 (Pi.single j 1), WithLp.ofLp_injective 2 ?_⟩
      ext r
      simp [Matrix.toLpLin_apply]
    rcases hj_mem with ⟨c, hc⟩
    have hc_eq : c = V₀ᵀ.toEuclideanLin (WithLp.toLp 2 (fun r ↦ W₀ r j)) := by
      rw [← hc, ← toEuclideanLin_mul_eq', hV₀tV₀, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hV₀c := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hc
    calc W₀ i j
        = ∑ k : Fin ℓ, V₀ i k * c.ofLp k := by
            simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hV₀c.symm
      _ = ∑ k : Fin ℓ, V₀ i k * G₀ k j := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hck : c.ofLp k = G₀ k j := by
              rw [hc_eq]
              simp [G₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
            rw [hck]
      _ = (V₀ * G₀) i j := by simp [Matrix.mul_apply]
  have hW₀_mul : ∀ v : Fin ℓ → ℝ, W₀ *ᵥ v = V₀ *ᵥ (G₀ *ᵥ v) := fun v ↦
    (congrFun (congrArg Matrix.mulVec hW₀_eq) v).trans (Matrix.mulVec_mulVec v V₀ G₀).symm
  have hG₀_inj : Function.Injective G₀.mulVec := fun x y hxy ↦
    hWinj (by rw [hW₀_mul x, hW₀_mul y, hxy])
  let e : (Fin ℓ → ℝ) ≃ₗ[ℝ] (Fin ℓ → ℝ) :=
    LinearEquiv.ofBijective G₀.toLin'
      ⟨hG₀_inj, LinearMap.injective_iff_surjective.mp hG₀_inj⟩
  let G₀inv : Matrix (Fin ℓ) (Fin ℓ) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hG₀_inv : G₀ * G₀inv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext fun v ↦ e.apply_symm_apply v
  have hinv_G₀ : G₀inv * G₀ = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext fun v ↦ e.symm_apply_apply v
  exact ⟨G₀, ⟨⟨G₀, G₀inv, hG₀_inv, hinv_G₀⟩, rfl⟩, hW₀_eq⟩

/-- **Proposition 1 (`Prop_equivalent`)**: In exact arithmetic, assuming
`HasJointTrivialKernel A L`, `0 < lam`, `V₀.IsUnitaryCols`, `W₀` injective with
`range(W₀) = range(V₀)`, and non-breakdown of GKS (`∀ j < k, gksGrad A L b lam V₀ j ≠ 0`),
at every iteration `k`:
1. `W_k = V_k * G_k` for an invertible `G_k : Matrix (Fin (ℓ + k)) (Fin (ℓ + k)) ℝ`,
2. `y_k^{GKS} = G_k y_k^{sGKS₀}`,
3. `x_k^{sGKS₀} = x_k^{GKS}`,
4. `r_{k+1}^{sGKS₀} = r_{k+1}^{GKS}`, and
5. `range(W_k) = range(V_k)`. -/
theorem prop_equivalent_gks_sgksUnsketched {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    (hker : Matrix.HasJointTrivialKernel A L) (b : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 < lam) {ℓ : ℕ} {V₀ W₀ : Matrix n (Fin ℓ) ℝ}
    (hV₀ : V₀.IsUnitaryCols) (hWinj : Function.Injective W₀.mulVec)
    (hrange₀ : LinearMap.range W₀.toEuclideanLin = LinearMap.range V₀.toEuclideanLin)
    (k : ℕ) (hnb : ∀ j < k, gksGrad A L b lam V₀ j ≠ 0) :
    (∃ G_k : Matrix (Fin (ℓ + k)) (Fin (ℓ + k)) ℝ,
      IsUnit G_k ∧
      sgksUnsketchedBasis A L b lam W₀ k = gksBasis A L b lam V₀ k * G_k ∧
      gksProjectedSol A L b lam V₀ k =
        G_k.toEuclideanLin (sgksUnsketchedProjectedSol A L b lam W₀ k)) ∧
    sgksUnsketchedIterate A L b lam W₀ k = gksIterate A L b lam V₀ k ∧
    sgksUnsketchedGrad A L b lam W₀ k = gksGrad A L b lam V₀ k ∧
    LinearMap.range (sgksUnsketchedBasis A L b lam W₀ k).toEuclideanLin =
      LinearMap.range (gksBasis A L b lam V₀ k).toEuclideanLin := by
  induction k with
  | zero =>
    obtain ⟨G₀, hG₀_unit, hW₀_eq⟩ := exists_isUnit_mul_eq_of_range_eq hV₀ hWinj hrange₀
    have hker₀ : Matrix.HasJointTrivialKernel (A * V₀) (L * V₀) :=
      hasJointTrivialKernel_mul_of_mulVec_injective hker hV₀.mulVec_injective
    have ⟨_, hy₀⟩ := tikhonovMinimizer_mul_right_of_isUnit hker₀ b hlam hG₀_unit
    have hy₀' : gksProjectedSol A L b lam V₀ 0 =
        G₀.toEuclideanLin (sgksUnsketchedProjectedSol A L b lam W₀ 0) := by
      dsimp only [sgksUnsketchedProjectedSol, sgksUnsketchedBasis]
      rw [gksProjectedSol_def, gksBasis_zero]
      conv_rhs => rw [hW₀_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact hy₀
    have hx₀ : sgksUnsketchedIterate A L b lam W₀ 0 = gksIterate A L b lam V₀ 0 := by
      dsimp only [sgksUnsketchedIterate, sgksUnsketchedBasis]
      rw [gksIterate_def, gksBasis_zero, hy₀', ← toEuclideanLin_mul_eq', ← hW₀_eq]
    have hr₀ : sgksUnsketchedGrad A L b lam W₀ 0 = gksGrad A L b lam V₀ 0 := by
      dsimp only [sgksUnsketchedGrad]
      rw [gksGrad_def, hx₀]
    exact ⟨⟨G₀, hG₀_unit, hW₀_eq, hy₀'⟩, hx₀, hr₀, hrange₀⟩
  | succ k ih =>
    obtain ⟨⟨Gk, hGk_unit, hWk_eq, _⟩, _, hrk_eq, _⟩ :=
      ih fun j hj ↦ hnb j (Nat.lt_succ_of_lt hj)
    obtain ⟨hVk_orth, _, hprojk⟩ :=
      gksBasis_isUnitaryCols_and_grad_orth hker b hlam hV₀ k
        (fun j hj ↦ hnb j (Nat.lt_succ_of_lt hj))
    have hrk_ne : gksGrad A L b lam V₀ k ≠ 0 := hnb k (Nat.lt_succ_self k)
    have hρ_pos : 0 < ‖gksGrad A L b lam V₀ k‖ := norm_pos_iff.mpr hrk_ne
    have hcol_rel : sgksUnsketchedGrad A L b lam W₀ k =
        ‖gksGrad A L b lam V₀ k‖ • gksNextCol A L b lam (gksBasis A L b lam V₀ k) := by
      rw [hrk_eq, gksNextCol_def]
      rw [gksGrad_def, gksIterate_def, gksProjectedSol_def] at hprojk hρ_pos ⊢
      rw [hprojk, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
    let Gsucc := borderUpperTriangular Gk 0 ‖gksGrad A L b lam V₀ k‖
    have hGsucc_unit : IsUnit Gsucc := isUnit_borderUpperTriangular_zero hGk_unit hρ_pos.ne'
    have hWsucc_eq : sgksUnsketchedBasis A L b lam W₀ (k + 1) =
        gksBasis A L b lam V₀ (k + 1) * Gsucc := by
      dsimp only [sgksUnsketchedBasis]
      rw [gksBasis_succ]
      have hgrad_eq : gradTikhonov A L b lam
          ((sgksUnsketchedBasis A L b lam W₀ k).toEuclideanLin
            (tikhonovMinimizer (A * sgksUnsketchedBasis A L b lam W₀ k)
              (L * sgksUnsketchedBasis A L b lam W₀ k) b lam)) =
          sgksUnsketchedGrad A L b lam W₀ k := rfl
      rw [hgrad_eq, hWk_eq, hcol_rel, appendCol_mul_borderUpperTriangular, map_zero, zero_add]
    have hVsucc_orth : (gksBasis A L b lam V₀ (k + 1)).IsUnitaryCols :=
      (gksBasis_isUnitaryCols_and_grad_orth hker b hlam hV₀ (k + 1) hnb).1
    have hkersucc : Matrix.HasJointTrivialKernel
        (A * gksBasis A L b lam V₀ (k + 1)) (L * gksBasis A L b lam V₀ (k + 1)) :=
      hasJointTrivialKernel_mul_of_mulVec_injective hker hVsucc_orth.mulVec_injective
    have ⟨_, hysucc⟩ := tikhonovMinimizer_mul_right_of_isUnit hkersucc b hlam hGsucc_unit
    have hysucc' : gksProjectedSol A L b lam V₀ (k + 1) =
        Gsucc.toEuclideanLin (sgksUnsketchedProjectedSol A L b lam W₀ (k + 1)) := by
      dsimp only [sgksUnsketchedProjectedSol]
      rw [gksProjectedSol_def, hWsucc_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact hysucc
    have hxsucc : sgksUnsketchedIterate A L b lam W₀ (k + 1) = gksIterate A L b lam V₀ (k + 1) := by
      dsimp only [sgksUnsketchedIterate]
      rw [gksIterate_def, hWsucc_eq, hysucc', toEuclideanLin_mul_eq']
    have hrsucc : sgksUnsketchedGrad A L b lam W₀ (k + 1) = gksGrad A L b lam V₀ (k + 1) := by
      dsimp only [sgksUnsketchedGrad]
      rw [gksGrad_def, hxsucc]
    have hdet_succ : IsUnit Gsucc.det := (Matrix.isUnit_iff_isUnit_det Gsucc).mp hGsucc_unit
    have hrangesucc : LinearMap.range (sgksUnsketchedBasis A L b lam W₀ (k + 1)).toEuclideanLin =
        LinearMap.range (gksBasis A L b lam V₀ (k + 1)).toEuclideanLin := by
      rw [hWsucc_eq]
      ext z
      simp only [LinearMap.mem_range, toEuclideanLin_mul_eq']
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨Gsucc.toEuclideanLin y, hy⟩,
        fun ⟨u, hu⟩ ↦ ⟨Gsucc⁻¹.toEuclideanLin u, ?_⟩⟩
      have hGGinv : Gsucc.toEuclideanLin (Gsucc⁻¹.toEuclideanLin u) = u := by
        rw [← toEuclideanLin_mul_eq', Matrix.mul_nonsing_inv Gsucc hdet_succ,
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [hGGinv, hu]
    exact ⟨⟨Gsucc, hGsucc_unit, hWsucc_eq, hysucc'⟩, hxsucc, hrsucc, hrangesucc⟩

end EquivalenceOfGKSAndUnsketchedSGKS

/-! ### 3. Quasi-Optimality of the Sketched Tikhonov Objective (Proposition 2) -/

section QuasiOptimality

variable {m n p s_A s_L r : Type*} [Fintype m] [Fintype n] [Fintype p]
  [Fintype s_A] [Fintype s_L] [Fintype r]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq r]

omit [DecidableEq n] in
/-- If `S_A` is an `ε_A`-subspace embedding of `range(A * W)` and `S_L` is an `ε_L`-subspace
embedding of `range(L * W)`, then `HasJointTrivialKernel (A * W) (L * W)` implies
`HasJointTrivialKernel (S_A * A * W) (S_L * L * W)`. -/
theorem hasJointTrivialKernel_sketched
    {A : Matrix m n ℝ} {L : Matrix p n ℝ} {W : Matrix n r ℝ}
    (hker : Matrix.HasJointTrivialKernel (A * W) (L * W))
    {S_A : Matrix s_A m ℝ} {ε_A : ℝ}
    (hSA : S_A.IsSubspaceEmbedding (LinearMap.range (A * W).toEuclideanLin) ε_A)
    {S_L : Matrix s_L p ℝ} {ε_L : ℝ}
    (hSL : S_L.IsSubspaceEmbedding (LinearMap.range (L * W).toEuclideanLin) ε_L) :
    Matrix.HasJointTrivialKernel (S_A * A * W) (S_L * L * W) := by
  intro y hSAy hSLy
  let yE : EuclideanSpace ℝ r := WithLp.toLp 2 y
  have hAy_mem : (A * W).toEuclideanLin yE ∈ LinearMap.range (A * W).toEuclideanLin := ⟨yE, rfl⟩
  have hLy_mem : (L * W).toEuclideanLin yE ∈ LinearMap.range (L * W).toEuclideanLin := ⟨yE, rfl⟩
  have hSA0 : S_A.toEuclideanLin ((A * W).toEuclideanLin yE) = 0 :=
    WithLp.ofLp_injective 2 (by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hSAy)
  have hSL0 : S_L.toEuclideanLin ((L * W).toEuclideanLin yE) = 0 :=
    WithLp.ofLp_injective 2 (by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hSLy)
  have hAy0 : (A * W) *ᵥ y = 0 :=
    congrArg WithLp.ofLp (hSA.eq_zero_of_apply_eq_zero hAy_mem hSA0)
  have hLy0 : (L * W) *ᵥ y = 0 :=
    congrArg WithLp.ofLp (hSL.eq_zero_of_apply_eq_zero hLy_mem hSL0)
  exact hker y hAy0 hLy0

/-- **Proposition 2 (`Prop_res_sketching`, repaired with `b ∈ Y_A` and `1 - γ`)**:
Let `S_A` be an `ε_A`-subspace embedding of `LinearMap.range (A * W).toEuclideanLin ⊔ (ℝ ∙ b)`
(`0 ≤ ε_A < 1`), and `S_L` be an `ε_L`-subspace embedding of
`LinearMap.range (L * W).toEuclideanLin` (`0 ≤ ε_L < 1`), with `0 ≤ lam`. For `γ := max ε_A ε_L`,
any minimizer `y_sk` of the sketched projected Tikhonov objective and any vector
`y₀ : EuclideanSpace ℝ r` satisfy
`tikhonovVal (A * W) (L * W) b lam y_sk ≤
  ((1 + γ) / (1 - γ)) * tikhonovVal (A * W) (L * W) b lam y₀`. -/
theorem prop_res_sketching
    {A : Matrix m n ℝ} {L : Matrix p n ℝ} {W : Matrix n r ℝ} {b : EuclideanSpace ℝ m}
    {S_A : Matrix s_A m ℝ} {ε_A : ℝ}
    (hSA : S_A.IsSubspaceEmbedding (LinearMap.range (A * W).toEuclideanLin ⊔ (ℝ ∙ b)) ε_A)
    {S_L : Matrix s_L p ℝ} {ε_L : ℝ}
    (hSL : S_L.IsSubspaceEmbedding (LinearMap.range (L * W).toEuclideanLin) ε_L)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {y_sk : EuclideanSpace ℝ r}
    (hy_sk : IsMinOn (sketchedProjectedTikhonovVal A L S_A S_L W b lam) Set.univ y_sk)
    (y₀ : EuclideanSpace ℝ r) :
    tikhonovVal (A * W) (L * W) b lam y_sk ≤
      ((1 + max ε_A ε_L) / (1 - max ε_A ε_L)) * tikhonovVal (A * W) (L * W) b lam y₀ := by
  classical
  set γ := max ε_A ε_L
  have h1mA : 0 < 1 - ε_A := hSA.one_sub_pos
  have h1mL : 0 < 1 - ε_L := hSL.one_sub_pos
  have h1mγ : 0 < 1 - γ := by
    dsimp [γ]
    rcases le_total ε_A ε_L with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hmemA : ∀ y : EuclideanSpace ℝ r,
      (A * W).toEuclideanLin y - b ∈ LinearMap.range (A * W).toEuclideanLin ⊔ (ℝ ∙ b) := by
    intro y
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨y, rfl⟩)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
  have hmemL : ∀ y : EuclideanSpace ℝ r,
      (L * W).toEuclideanLin y ∈ LinearMap.range (L * W).toEuclideanLin := fun y ↦ ⟨y, rfl⟩
  have hsk_eval : ∀ y : EuclideanSpace ℝ r,
      sketchedProjectedTikhonovVal A L S_A S_L W b lam y =
        ‖S_A.toEuclideanLin ((A * W).toEuclideanLin y - b)‖ ^ 2 +
          lam * ‖S_L.toEuclideanLin ((L * W).toEuclideanLin y)‖ ^ 2 := by
    intro y
    rw [sketchedProjectedTikhonovVal_def, toEuclideanLin_mul_eq', toEuclideanLin_mul_eq']
  have step1 : tikhonovVal (A * W) (L * W) b lam y_sk ≤
      (1 / (1 - ε_A)) * ‖S_A.toEuclideanLin ((A * W).toEuclideanLin y_sk - b)‖ ^ 2 +
        (lam / (1 - ε_L)) * ‖S_L.toEuclideanLin ((L * W).toEuclideanLin y_sk)‖ ^ 2 := by
    rw [tikhonovVal_def]
    have hA_lo := hSA.le_norm_sq (hmemA y_sk)
    have hL_lo := hSL.le_norm_sq (hmemL y_sk)
    have hA_div : ‖(A * W).toEuclideanLin y_sk - b‖ ^ 2 ≤
        (1 / (1 - ε_A)) * ‖S_A.toEuclideanLin ((A * W).toEuclideanLin y_sk - b)‖ ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀' h1mA]
      exact hA_lo
    have hL_div : lam * ‖(L * W).toEuclideanLin y_sk‖ ^ 2 ≤
        (lam / (1 - ε_L)) * ‖S_L.toEuclideanLin ((L * W).toEuclideanLin y_sk)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀' h1mL]
      calc (1 - ε_L) * (lam * ‖(L * W).toEuclideanLin y_sk‖ ^ 2)
          = lam * ((1 - ε_L) * ‖(L * W).toEuclideanLin y_sk‖ ^ 2) := by ring
        _ ≤ lam * ‖S_L.toEuclideanLin ((L * W).toEuclideanLin y_sk)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hL_lo hlam
    linarith
  have step2 : (1 / (1 - ε_A)) * ‖S_A.toEuclideanLin ((A * W).toEuclideanLin y_sk - b)‖ ^ 2 +
      (lam / (1 - ε_L)) * ‖S_L.toEuclideanLin ((L * W).toEuclideanLin y_sk)‖ ^ 2 ≤
      (1 / (1 - γ)) * sketchedProjectedTikhonovVal A L S_A S_L W b lam y_sk := by
    rw [hsk_eval, mul_add]
    have hA_mono : 1 / (1 - ε_A) ≤ 1 / (1 - γ) :=
      one_div_le_one_div_of_le h1mγ (sub_le_sub_left (le_max_left ε_A ε_L) 1)
    have hL_mono : lam / (1 - ε_L) ≤ (1 / (1 - γ)) * lam := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hlam h1mγ (sub_le_sub_left (le_max_right ε_A ε_L) 1)
    rw [← mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_right hA_mono (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hL_mono (sq_nonneg _))
  have step3 : (1 / (1 - γ)) * sketchedProjectedTikhonovVal A L S_A S_L W b lam y_sk ≤
      (1 / (1 - γ)) * sketchedProjectedTikhonovVal A L S_A S_L W b lam y₀ :=
    mul_le_mul_of_nonneg_left (isMinOn_univ_iff.mp hy_sk y₀) (by positivity)
  have step4 : (1 / (1 - γ)) * sketchedProjectedTikhonovVal A L S_A S_L W b lam y₀ ≤
      (1 / (1 - γ)) *
        ((1 + ε_A) * ‖(A * W).toEuclideanLin y₀ - b‖ ^ 2 +
          lam * ((1 + ε_L) * ‖(L * W).toEuclideanLin y₀‖ ^ 2)) := by
    rw [hsk_eval]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add (hSA.norm_sq_le (hmemA y₀))
      (mul_le_mul_of_nonneg_left (hSL.norm_sq_le (hmemL y₀)) hlam)
  have step5 : (1 / (1 - γ)) *
      ((1 + ε_A) * ‖(A * W).toEuclideanLin y₀ - b‖ ^ 2 +
        lam * ((1 + ε_L) * ‖(L * W).toEuclideanLin y₀‖ ^ 2)) ≤
      ((1 + γ) / (1 - γ)) * tikhonovVal (A * W) (L * W) b lam y₀ := by
    rw [tikhonovVal_def, show (1 + γ) / (1 - γ) = (1 / (1 - γ)) * (1 + γ) by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_add]
    have hA_hi : (1 + ε_A) * ‖(A * W).toEuclideanLin y₀ - b‖ ^ 2 ≤
        (1 + γ) * ‖(A * W).toEuclideanLin y₀ - b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (add_le_add_right (le_max_left ε_A ε_L) 1) (sq_nonneg _)
    have hL_hi : lam * ((1 + ε_L) * ‖(L * W).toEuclideanLin y₀‖ ^ 2) ≤
        (1 + γ) * (lam * ‖(L * W).toEuclideanLin y₀‖ ^ 2) := by
      have h1 : (1 + ε_L) * ‖(L * W).toEuclideanLin y₀‖ ^ 2 ≤
          (1 + γ) * ‖(L * W).toEuclideanLin y₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (add_le_add_right (le_max_right ε_A ε_L) 1) (sq_nonneg _)
      calc lam * ((1 + ε_L) * ‖(L * W).toEuclideanLin y₀‖ ^ 2)
          ≤ lam * ((1 + γ) * ‖(L * W).toEuclideanLin y₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hlam
        _ = (1 + γ) * (lam * ‖(L * W).toEuclideanLin y₀‖ ^ 2) := by ring
    exact add_le_add hA_hi hL_hi
  exact step1.trans (step2.trans (step3.trans (step4.trans step5)))

omit [DecidableEq n] in
/-- Closed-form specialization of Proposition 2 (`Prop_res_sketching`) evaluated at the unique
global minimizers `tikhonovMinimizer (S_A * A * W) (S_L * L * W) (S_A b) lam` and
`tikhonovMinimizer (A * W) (L * W) b lam`. -/
theorem prop_res_sketching_minimizer
    {A : Matrix m n ℝ} {L : Matrix p n ℝ} {W : Matrix n r ℝ}
    (hker : Matrix.HasJointTrivialKernel (A * W) (L * W))
    (b : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 < lam)
    {S_A : Matrix s_A m ℝ} {ε_A : ℝ}
    (hSA : S_A.IsSubspaceEmbedding (LinearMap.range (A * W).toEuclideanLin ⊔ (ℝ ∙ b)) ε_A)
    {S_L : Matrix s_L p ℝ} {ε_L : ℝ}
    (hSL : S_L.IsSubspaceEmbedding (LinearMap.range (L * W).toEuclideanLin) ε_L) :
    let y_sk := tikhonovMinimizer (S_A * A * W) (S_L * L * W) (S_A.toEuclideanLin b) lam
    let y₀ := tikhonovMinimizer (A * W) (L * W) b lam
    tikhonovVal (A * W) (L * W) b lam y_sk ≤
      ((1 + max ε_A ε_L) / (1 - max ε_A ε_L)) * tikhonovVal (A * W) (L * W) b lam y₀ := by
  classical
  intro y_sk y₀
  have hker_sk : Matrix.HasJointTrivialKernel (S_A * A * W) (S_L * L * W) :=
    hasJointTrivialKernel_sketched hker (hSA.mono le_sup_left) hSL
  have hy_sk_min : IsMinOn (sketchedProjectedTikhonovVal A L S_A S_L W b lam) Set.univ y_sk := by
    rw [isMinOn_univ_iff]
    intro y
    rw [sketchedProjectedTikhonovVal_eq_tikhonovVal, sketchedProjectedTikhonovVal_eq_tikhonovVal]
    exact tikhonovVal_le_of_jointTrivialKernel hker_sk (S_A.toEuclideanLin b) hlam y
  exact prop_res_sketching hSA hSL hlam.le hy_sk_min y₀

end QuasiOptimality

end Papers.arxiv_2606_18073
