module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Juan Zhang, "Data-driven
   accelerated multigrid method for Riesz space fractional diffusion equations",
   arXiv:2610.27017v1, https://arxiv.org/abs/2610.27017. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RugeStubenMultigrid.FullWeighting
public import Papers.arxiv_2610_27017.GeneratingSymbol

/-!
# Two-Grid Multigrid Method and Zero-Diffusion Convergence for Riesz Fractional Diffusion

Formalizes the classical Galerkin two-grid method (TGM) with weighted Jacobi smoothing and 2D
full-weighting intergrid operators, the Ruge–Stüben energy inner-product framework, and the
mesh-independent smoothing, prolongation approximation, and contraction bounds for the
zero-diffusion BTTB Riesz fractional diffusion matrices from
`Fde_arxiv.tex` (`arXiv:2610.27017v1`, Section 3, up through
Theorem 3.2), under standard Lean axioms.

## Main declarations

1. **Weighted Jacobi Smoother and Two-Grid Procedure**: `weightedJacobiStep`,
   `weightedJacobiStep_fixedPoint`, `weightedJacobiStep_fixedPoint_iff`,
   `weightedJacobiStep_sub_sol`, `twoGridRestriction`, `twoGridProlongation`,
   `twoGridProlongation_eq_kronecker_transpose`, `injective_twoGridProlongation`,
   `surjective_twoGridRestriction`, `card_coarse_lt_fine`, `twoGridCoarseMatrix`,
   `posDef_twoGridCoarseMatrix`, `twoGridIterStep`, `twoGridCoarseEquation_exact`,
   `twoGridIterStep_sub_sol`, `twoGridIterStep_zero_one_sub_sol`.
2. **Ruge–Stüben Energy Bridges and Abstract Two-Grid Framework**:
   `energyInner0_eq_euclidean_inner`, `energyInner1_eq_euclidean_inner`,
   `energyInner2_eq_euclidean_inner`, `energyNorm0_eq_sqrt_euclidean_inner`,
   `energyNorm1_eq_sqrt_euclidean_inner`, `energyNorm2_eq_sqrt_euclidean_inner`,
   `rugeStuben_twoGrid_lemma`, `weightedJacobi_smoothing_lemma`,
   `weightedJacobi_smoothing_lemma_real`.
3. **Zero-Diffusion Diagonal, Supremum Norm, and Smoothing**: `zeroDiffusionDiag`,
   `zeroDiffusionDiag_eq`, `zeroDiffusionDiag_pos`, `zeroDiffusionSymbolSupNorm`,
   `zeroDiffusionSymbolSupNorm_eq`, `zeroDiffusionSymbolSupNorm_pos`,
   `zeroDiffusionGeneratingSymbol_supNorm_eq`,
   `zeroDiffusionMatrix_diagNormalized_maxEigenvalue_eq`,
   `bttbZeroDiffusion_diagNormalized_maxEigenvalue_eq`, `zeroDiffusionMatrix_smoothing_property`,
   `bttbZeroDiffusion_smoothing_property`.
4. **BTTB Full-Weighting Approximation and Zero-Diffusion Convergence**:
   `bttbSymbol_fullWeighting_approximation`, `grunwaldSymbol_ge_one_sub_cos`,
   `zeroDiffusionSymbol_div_two_sub_cos_ge`, `tendsto_grunwaldSymbol_div_abs_rpow`,
   `tendsto_norm_sq_div_two_sub_cos`, `tendsto_zeroDiffusionSymbol_div_two_sub_cos_atTop`,
   `exists_isMinOn_zeroDiffusionSymbol_div`, `bttbSymbol_zeroDiffusionSymbol_approximation`,
   `zeroDiffusionMatrix_approximation_property`, `bttbZeroDiffusion_approximation_property`,
   `zeroDiffusionMatrix_twoGrid_convergence`, `bttbZeroDiffusion_twoGrid_convergence`.

## Source correspondence

- `Fde_arxiv.tex` (`arXiv:2610.27017v1`, Section 3):
  - Weighted Jacobi smoother & intergrid operators (`\label{tssz}`, Table 1
    `\label{Table1}`, lines 618–672): `weightedJacobiStep`, `weightedJacobiStep_fixedPoint`,
    `weightedJacobiStep_sub_sol`, `twoGridRestriction`, `twoGridProlongation`,
    `twoGridCoarseMatrix`, `twoGridIterStep`, `twoGridIterStep_zero_one_sub_sol`.
  - Definition 3.1 (lines 675–684): `energyInner0_eq_euclidean_inner`,
    `energyInner1_eq_euclidean_inner`, `energyInner2_eq_euclidean_inner`,
    `energyNorm0_eq_sqrt_euclidean_inner`, `energyNorm1_eq_sqrt_euclidean_inner`,
    `energyNorm2_eq_sqrt_euclidean_inner`.
  - Lemma 3.1 (`\label{zyyl}`, lines 688–704): `rugeStuben_twoGrid_lemma`.
  - Lemma 3.2 (lines 716–727): `weightedJacobi_smoothing_lemma`,
    `weightedJacobi_smoothing_lemma_real`.
  - Theorem 3.1 (lines 736–755): `zeroDiffusionDiag`, `zeroDiffusionSymbolSupNorm`,
    `zeroDiffusionSymbolSupNorm_eq`, `zeroDiffusionMatrix_smoothing_property`,
    `bttbZeroDiffusion_smoothing_property`.
  - Lemma 3.3 (lines 766–774): `bttbSymbol_fullWeighting_approximation`.
  - Theorem 3.2 and proof (lines 780–875): `grunwaldSymbol_ge_one_sub_cos`,
    `zeroDiffusionSymbol_div_two_sub_cos_ge`, `tendsto_grunwaldSymbol_div_abs_rpow`,
    `tendsto_norm_sq_div_two_sub_cos`, `tendsto_zeroDiffusionSymbol_div_two_sub_cos_atTop`,
    `exists_isMinOn_zeroDiffusionSymbol_div`, `bttbSymbol_zeroDiffusionSymbol_approximation`,
    `zeroDiffusionMatrix_approximation_property`, `bttbZeroDiffusion_approximation_property`,
    `zeroDiffusionMatrix_twoGrid_convergence`, `bttbZeroDiffusion_twoGrid_convergence`.

## Formalization Notes

- Inherited Kronecker-factor coordinate-swap note from Section 2 (`\label{thm3.1}`, documented with
  an intended-domain counterexample in `Papers.arxiv_2610_27017.GeneratingSymbol`): under
  Definition 2.2, $f_{\gamma_1,\gamma_2}(\theta_1,\theta_2)$ generates
  $T_N^{\gamma_1} \otimes I_N + \frac{\eta_2}{\eta_1}(I_N \otimes T_N^{\gamma_2})$, whereas
  $A_N = I_N \otimes T_N^{\gamma_1} + \frac{\eta_2}{\eta_1}(T_N^{\gamma_2} \otimes I_N)$ is
  generated by $\widetilde{f}_{\gamma_1,\gamma_2}(\theta_1,\theta_2) = f_{\gamma_1}(\theta_2) +
  \frac{\eta_2}{\eta_1} f_{\gamma_2}(\theta_1)$. Theorems 3.1 and 3.2 hold with identical
  mesh-independent constants $\alpha, \beta_0$ for both matrices and are proved in both forms.
-/

public section

open Complex Filter MeasureTheory PaperLib Set
open scoped BigOperators ENNReal Kronecker Matrix Real Topology

namespace Papers.arxiv_2610_27017

/-! ### 1. Weighted Jacobi Smoother and Two-Grid Iteration Procedure -/

section TwoGridProcedure

/-- Single weighted Jacobi relaxation step
$u \mapsto G_\omega u + \omega\,\mathrm{diag}(A)^{-1} b$ for $A u = b$. -/
noncomputable def weightedJacobiStep {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (ω : ℝ) (b u : I → ℝ) : I → ℝ :=
  Matrix.weightedJacobiMatrix A ω *ᵥ u + ω • ((Matrix.diagonal A.diag)⁻¹ *ᵥ b)

/-- Definitional unfolding of `weightedJacobiStep`. -/
theorem weightedJacobiStep_def {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (ω : ℝ) (b u : I → ℝ) :
    weightedJacobiStep A ω b u =
      Matrix.weightedJacobiMatrix A ω *ᵥ u + ω • ((Matrix.diagonal A.diag)⁻¹ *ᵥ b) := by rfl

@[simp, grind =]
theorem weightedJacobiStep_apply {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (ω : ℝ) (b u : I → ℝ) :
    weightedJacobiStep A ω b u =
      Matrix.weightedJacobiMatrix A ω *ᵥ u + ω • ((Matrix.diagonal A.diag)⁻¹ *ᵥ b) := by rfl

/-- Fixed-point consistency of `weightedJacobiStep`: every solution of $A u = b$ is fixed by
`weightedJacobiStep A ω b`. -/
theorem weightedJacobiStep_fixedPoint {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (ω : ℝ) {b u : I → ℝ} (hu : A *ᵥ u = b) :
    weightedJacobiStep A ω b u = u := by
  rw [weightedJacobiStep_def, Matrix.weightedJacobiMatrix_def, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hu, sub_add_cancel]

/-- Exact fixed-point characterization of `weightedJacobiStep` for positive-definite $A$ and
$\omega \neq 0$. -/
theorem weightedJacobiStep_fixedPoint_iff {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {ω : ℝ} (hω : ω ≠ 0) (b u : I → ℝ) :
    weightedJacobiStep A ω b u = u ↔ A *ᵥ u = b := by
  refine ⟨fun hfix ↦ ?_, weightedJacobiStep_fixedPoint A ω⟩
  rw [weightedJacobiStep_def, Matrix.weightedJacobiMatrix_def, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hfix
  have hsmul : ω • ((Matrix.diagonal A.diag)⁻¹ *ᵥ (b - A *ᵥ u)) = 0 := by
    ext i; have hi := congr_fun hfix i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_sub, Pi.zero_apply,
      smul_eq_mul] at hi ⊢
    linarith
  have hinv_zero : (Matrix.diagonal A.diag)⁻¹ *ᵥ (b - A *ᵥ u) = 0 :=
    (smul_eq_zero.mp hsmul).resolve_left hω
  have hD_inv : (Matrix.diagonal A.diag)⁻¹ = Matrix.diagonal fun i ↦ (A i i)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_; ext i j; by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ hA.diag_pos.ne']
    · simp [hij]
  rw [hD_inv] at hinv_zero
  have hsub : b - A *ᵥ u = 0 := by
    ext i; have hi := congr_fun hinv_zero i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hA.diag_pos.ne')
  exact (sub_eq_zero.mp hsub).symm

/-- Error propagation identity for `weightedJacobiStep`: if $A u_{\mathrm{sol}} = b$, then
`weightedJacobiStep A ω b u - u_sol = G_ω *ᵥ (u - u_sol)`. -/
theorem weightedJacobiStep_sub_sol {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (ω : ℝ) {b u_sol : I → ℝ} (hu : A *ᵥ u_sol = b) (u : I → ℝ) :
    weightedJacobiStep A ω b u - u_sol = Matrix.weightedJacobiMatrix A ω *ᵥ (u - u_sol) := by
  have hfix := weightedJacobiStep_fixedPoint A ω hu
  rw [weightedJacobiStep_def] at hfix ⊢
  rw [Matrix.mulVec_sub]; ext i; have hi := congr_fun hfix i
  simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith

private lemma weightedJacobiStep_iterate_sub_sol {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (ω : ℝ) {b u_sol : I → ℝ} (hu : A *ᵥ u_sol = b) (j : ℕ) (u : I → ℝ) :
    (weightedJacobiStep A ω b)^[j] u - u_sol =
      (Matrix.weightedJacobiMatrix A ω ^ j) *ᵥ (u - u_sol) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', weightedJacobiStep_sub_sol A ω hu, ih,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- Two-dimensional full-weighting restriction operator $I_h^H = P \otimes P$. -/
def twoGridRestriction (N : ℕ) : Matrix (Fin (N / 2) × Fin (N / 2)) (Fin N × Fin N) ℝ :=
  Matrix.fullWeighting2D N

/-- Definitional unfolding of `twoGridRestriction`. -/
theorem twoGridRestriction_def (N : ℕ) : twoGridRestriction N = Matrix.fullWeighting2D N := by rfl

@[simp, grind =]
theorem twoGridRestriction_apply (N : ℕ) (p : Fin (N / 2) × Fin (N / 2)) (q : Fin N × Fin N) :
    twoGridRestriction N p q = Matrix.fullWeighting2D N p q := by rfl

/-- Kronecker product factorization $I_h^H = P \otimes P$ of `twoGridRestriction`. -/
theorem twoGridRestriction_eq_kronecker (N : ℕ) :
    twoGridRestriction N = Matrix.fullWeighting1D N ⊗ₖ Matrix.fullWeighting1D N :=
  Matrix.fullWeighting2D_def N

/-- Two-dimensional full-weighting prolongation operator $I_H^h = (I_h^H)^T$. -/
def twoGridProlongation (N : ℕ) : Matrix (Fin N × Fin N) (Fin (N / 2) × Fin (N / 2)) ℝ :=
  (Matrix.fullWeighting2D N)ᵀ

/-- Definitional unfolding of `twoGridProlongation`. -/
theorem twoGridProlongation_def (N : ℕ) :
    twoGridProlongation N = (Matrix.fullWeighting2D N)ᵀ := by rfl

@[simp, grind =]
theorem twoGridProlongation_apply (N : ℕ) (q : Fin N × Fin N) (p : Fin (N / 2) × Fin (N / 2)) :
    twoGridProlongation N q p = (Matrix.fullWeighting2D N)ᵀ q p := by rfl

/-- Kronecker-transpose factorization $I_H^h = P^T \otimes P^T$ of `twoGridProlongation`. -/
theorem twoGridProlongation_eq_kronecker_transpose (N : ℕ) :
    twoGridProlongation N = (Matrix.fullWeighting1D N)ᵀ ⊗ₖ (Matrix.fullWeighting1D N)ᵀ := by
  rw [twoGridProlongation_def, Matrix.fullWeighting2D_def, ← Matrix.kroneckerMap_transpose]

/-- Full column rank (injectivity of `mulVec`) of `twoGridProlongation N`. -/
theorem injective_twoGridProlongation (N : ℕ) :
    Function.Injective (twoGridProlongation N).mulVec :=
  Matrix.injective_mulVec_transpose_fullWeighting2D N

/-- Full row rank (surjectivity of `mulVec`) of `twoGridRestriction N`. -/
theorem surjective_twoGridRestriction (N : ℕ) :
    Function.Surjective (twoGridRestriction N).mulVec := by
  intro y
  have hRP : (twoGridRestriction N * twoGridProlongation N).PosDef := by
    have h := Matrix.posDef_amgCoarseMatrix
      (Matrix.PosDef.one (n := Fin N × Fin N) (R := ℝ)) (injective_twoGridProlongation N)
    simpa [Matrix.amgCoarseMatrix_one_mid, Matrix.conjTranspose_eq_transpose_of_trivial,
      twoGridProlongation_def, twoGridRestriction_def] using h
  have hdet : IsUnit (twoGridRestriction N * twoGridProlongation N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hRP.isUnit
  refine ⟨twoGridProlongation N *ᵥ ((twoGridRestriction N * twoGridProlongation N)⁻¹ *ᵥ y), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Strict coarse-to-fine grid dimension reduction $\lfloor N/2 \rfloor^2 < N^2$ for $N \ge 1$. -/
theorem card_coarse_lt_fine {N : ℕ} [NeZero N] :
    Fintype.card (Fin (N / 2) × Fin (N / 2)) < Fintype.card (Fin N × Fin N) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hdiv : N / 2 < N := Nat.div_lt_self (NeZero.pos N) (by decide)
  exact Nat.mul_lt_mul'' hdiv hdiv

/-- Galerkin coarse-grid matrix $A_H = I_h^H A I_H^h$ associated with a fine-grid matrix $A$. -/
def twoGridCoarseMatrix (N : ℕ) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) :
    Matrix (Fin (N / 2) × Fin (N / 2)) (Fin (N / 2) × Fin (N / 2)) ℝ :=
  twoGridRestriction N * A * twoGridProlongation N

/-- Definitional unfolding of `twoGridCoarseMatrix`. -/
theorem twoGridCoarseMatrix_def (N : ℕ) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) :
    twoGridCoarseMatrix N A = twoGridRestriction N * A * twoGridProlongation N := by rfl

@[simp, grind =]
theorem twoGridCoarseMatrix_apply (N : ℕ) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)
    (p q : Fin (N / 2) × Fin (N / 2)) :
    twoGridCoarseMatrix N A p q = (twoGridRestriction N * A * twoGridProlongation N) p q := by rfl

/-- Positive definiteness of the Galerkin coarse matrix $A_H = I_h^H A I_H^h$ when $A$ is SPD. -/
theorem posDef_twoGridCoarseMatrix {N : ℕ} {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ}
    (hA : A.PosDef) : (twoGridCoarseMatrix N A).PosDef := by
  simpa [Matrix.amgCoarseMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    twoGridCoarseMatrix_def, twoGridProlongation_def, twoGridRestriction_def] using
    Matrix.posDef_amgCoarseMatrix hA (injective_twoGridProlongation N)

/-- Six-stage $(j_1, j_2)$-smoothed Galerkin two-grid cycle update map for $A u = b$. -/
noncomputable def twoGridIterStep {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) (P : Matrix I J ℝ) (ω : ℝ)
    (j₁ j₂ : ℕ) (b u : I → ℝ) : I → ℝ :=
  let u_pre := (weightedJacobiStep A ω b)^[j₁] u
  (weightedJacobiStep A ω b)^[j₂] (u_pre + P *ᵥ ((Pᵀ * A * P)⁻¹ *ᵥ (Pᵀ *ᵥ (b - A *ᵥ u_pre))))

/-- Definitional unfolding of `twoGridIterStep`. -/
theorem twoGridIterStep_def {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) (P : Matrix I J ℝ) (ω : ℝ)
    (j₁ j₂ : ℕ) (b u : I → ℝ) :
    twoGridIterStep A P ω j₁ j₂ b u =
      (weightedJacobiStep A ω b)^[j₂]
        ((weightedJacobiStep A ω b)^[j₁] u +
          P *ᵥ ((Pᵀ * A * P)⁻¹ *ᵥ (Pᵀ *ᵥ (b - A *ᵥ ((weightedJacobiStep A ω b)^[j₁] u))))) := by
  rfl

@[simp, grind =]
theorem twoGridIterStep_apply {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) (P : Matrix I J ℝ) (ω : ℝ)
    (j₁ j₂ : ℕ) (b u : I → ℝ) :
    twoGridIterStep A P ω j₁ j₂ b u =
      (weightedJacobiStep A ω b)^[j₂]
        ((weightedJacobiStep A ω b)^[j₁] u +
          P *ᵥ ((Pᵀ * A * P)⁻¹ *ᵥ (Pᵀ *ᵥ (b - A *ᵥ ((weightedJacobiStep A ω b)^[j₁] u))))) := by
  rfl

/-- Exact coarse-grid solvability: when $A$ is positive definite and $P$ has full column rank,
$\hat{e} = (P^T A P)^{-1} b_H$ solves $(P^T A P) \hat{e} = b_H$ uniquely. -/
theorem twoGridCoarseEquation_exact {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} (hA : A.PosDef) {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    (b_H : J → ℝ) :
    (Pᵀ * A * P) *ᵥ ((Pᵀ * A * P)⁻¹ *ᵥ b_H) = b_H ∧
      ∀ e : J → ℝ, (Pᵀ * A * P) *ᵥ e = b_H → e = (Pᵀ * A * P)⁻¹ *ᵥ b_H := by
  have hAc : (Pᵀ * A * P).PosDef := by
    simpa [Matrix.amgCoarseMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_amgCoarseMatrix hA hP
  have hdet : IsUnit (Pᵀ * A * P).det := (Matrix.isUnit_iff_isUnit_det _).mp hAc.isUnit
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Error propagation identity for the general $(j_1, j_2)$-smoothed Galerkin two-grid cycle. -/
theorem twoGridIterStep_sub_sol {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) (P : Matrix I J ℝ) (ω : ℝ)
    (j₁ j₂ : ℕ) {b u_sol : I → ℝ} (hu : A *ᵥ u_sol = b) (u : I → ℝ) :
    twoGridIterStep A P ω j₁ j₂ b u - u_sol =
      (Matrix.weightedJacobiMatrix A ω ^ j₂ *
        Matrix.amgErrorPropagation Pᵀ A P *
        Matrix.weightedJacobiMatrix A ω ^ j₁) *ᵥ (u - u_sol) := by
  rw [twoGridIterStep_def, weightedJacobiStep_iterate_sub_sol A ω hu j₂]
  set u_pre := (weightedJacobiStep A ω b)^[j₁] u
  have hres : b - A *ᵥ u_pre = -(A *ᵥ (u_pre - u_sol)) := by rw [← hu, Matrix.mulVec_sub, neg_sub]
  have hhat : u_pre + P *ᵥ ((Pᵀ * A * P)⁻¹ *ᵥ (Pᵀ *ᵥ (b - A *ᵥ u_pre))) - u_sol =
      Matrix.amgErrorPropagation Pᵀ A P *ᵥ (u_pre - u_sol) := by
    rw [hres, Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_neg,
      Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def, Matrix.amgCoarseMatrix_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  rw [hhat, weightedJacobiStep_iterate_sub_sol A ω hu j₁, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Specialization of `twoGridIterStep` to $j_1 = 0, j_2 = 1$: when $A u_{\mathrm{sol}} = b$, the
error propagation operator equals `Matrix.rugeStubenTwoGridMatrix A P G_ω`. -/
theorem twoGridIterStep_zero_one_sub_sol {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℝ) (P : Matrix I J ℝ) (ω : ℝ)
    {b u_sol : I → ℝ} (hu : A *ᵥ u_sol = b) (u : I → ℝ) :
    twoGridIterStep A P ω 0 1 b u - u_sol =
      Matrix.rugeStubenTwoGridMatrix A P (Matrix.weightedJacobiMatrix A ω) *ᵥ (u - u_sol) := by
  rw [twoGridIterStep_sub_sol A P ω 0 1 hu u, pow_zero, pow_one, Matrix.mul_one,
    Matrix.rugeStubenTwoGridMatrix_def]

end TwoGridProcedure

/-! ### 2. Energy Inner-Product Bridges and Ruge–Stüben Two-Grid Framework -/

section RugeStubenFramework

/-- Euclidean inner-product representation $\langle u, v \rangle_{0, A} =
\langle \mathrm{diag}(A) u, v \rangle$. -/
theorem energyInner0_eq_euclidean_inner {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (u v : I → ℝ) :
    Matrix.energyInner0 A u v =
      inner ℝ (WithLp.toLp 2 (Matrix.diagonal A.diag *ᵥ u)) (WithLp.toLp 2 v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.energyInner0_apply]
  simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Euclidean inner-product representation $\langle u, v \rangle_{1, A} = \langle A u, v \rangle$
for symmetric $A$. -/
theorem energyInner1_eq_euclidean_inner {I : Type*} [Fintype I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (u v : I → ℝ) :
    Matrix.energyInner1 A u v = inner ℝ (WithLp.toLp 2 (A *ᵥ u)) (WithLp.toLp 2 v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hA.energyInner1_comm,
    Matrix.energyInner1_apply]

/-- Euclidean inner-product representation $\langle u, v \rangle_{2, A} =
\langle \mathrm{diag}(A)^{-1} A u, A v \rangle$. -/
theorem energyInner2_eq_euclidean_inner {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (u v : I → ℝ) :
    Matrix.energyInner2 A u v =
      inner ℝ (WithLp.toLp 2 ((Matrix.diagonal A.diag)⁻¹ *ᵥ (A *ᵥ u)))
        (WithLp.toLp 2 (A *ᵥ v)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.energyInner2_comm,
    Matrix.energyInner2_def, dotProduct_comm]

/-- Euclidean inner-product square-root formula for `Matrix.energyNorm0`. -/
theorem energyNorm0_eq_sqrt_euclidean_inner {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (u : I → ℝ) :
    Matrix.energyNorm0 A u =
      Real.sqrt (inner ℝ (WithLp.toLp 2 (Matrix.diagonal A.diag *ᵥ u)) (WithLp.toLp 2 u)) := by
  rw [Matrix.energyNorm0_def, energyInner0_eq_euclidean_inner]

/-- Euclidean inner-product square-root formula for `Matrix.energyNorm1`. -/
theorem energyNorm1_eq_sqrt_euclidean_inner {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (u : I → ℝ) :
    Matrix.energyNorm1 A u =
      Real.sqrt (inner ℝ (WithLp.toLp 2 (A *ᵥ u)) (WithLp.toLp 2 u)) := by
  rw [Matrix.energyNorm1_def, Matrix.energyInner1_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]

/-- Euclidean inner-product square-root formula for `Matrix.energyNorm2`. -/
theorem energyNorm2_eq_sqrt_euclidean_inner {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (u : I → ℝ) :
    Matrix.energyNorm2 A u =
      Real.sqrt (inner ℝ (WithLp.toLp 2 ((Matrix.diagonal A.diag)⁻¹ *ᵥ (A *ᵥ u)))
        (WithLp.toLp 2 (A *ᵥ u))) := by
  rw [Matrix.energyNorm2_def, energyInner2_eq_euclidean_inner]

/-- Ruge–Stüben two-grid convergence theorem: for SPD $A$, full-column-rank prolongation $P$ with
$n_c < n$, smoothing constant $\alpha > 0$, and approximation constant $\beta > 0$,
$\alpha \le \beta$ and $\rho(E_{TG}) \le \|E_{TG}\|_{1, A} \le \sqrt{1 - \alpha / \beta} < 1$. -/
theorem rugeStuben_twoGrid_lemma {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) (G : Matrix I I ℝ)
    (hcard : Fintype.card J < Fintype.card I) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsmooth : ∀ e : I → ℝ,
      Matrix.energyNorm1 A (G *ᵥ e) ^ 2 ≤
        Matrix.energyNorm1 A e ^ 2 - α * Matrix.energyNorm2 A e ^ 2)
    (happrox : ∀ e : I → ℝ, ∃ e_H : J → ℝ,
      Matrix.energyNorm0 A (e - P *ᵥ e_H) ^ 2 ≤ β * Matrix.energyNorm1 A e ^ 2) :
    let E_TG := Matrix.rugeStubenTwoGridMatrix A P G
    α ≤ β ∧
      spectralRadius ℂ (E_TG.map Complex.ofReal) ≤
        ENNReal.ofReal (Matrix.energyOpNorm1 A E_TG) ∧
      Matrix.energyOpNorm1 A E_TG ≤ Real.sqrt (1 - α / β) ∧
      Real.sqrt (1 - α / β) < 1 ∧
      spectralRadius ℂ (E_TG.map Complex.ofReal) < 1 := by
  intro E_TG
  obtain ⟨hαβ, _, ⟨hop_le, hsqrt_lt⟩, ⟨_, hspec_lt⟩⟩ :=
    Matrix.rugeStuben_twoGrid_convergence hA hP G hcard hα hβ hsmooth happrox
  have hop_nonneg : 0 ≤ Matrix.energyOpNorm1 A E_TG := Matrix.energyOpNorm1_nonneg A E_TG
  have hspec_le_op : spectralRadius ℂ (E_TG.map Complex.ofReal) ≤
      ENNReal.ofReal (Matrix.energyOpNorm1 A E_TG) :=
    (Matrix.spectralRadius_le_energyOpNorm1 hA hop_nonneg
      ((Matrix.energyOpNorm1_le_iff hA hop_nonneg).mp le_rfl)).2
  exact ⟨hαβ, hspec_le_op, hop_le, hsqrt_lt, hspec_lt⟩

/-- Weighted Jacobi smoothing theorem (spectral-radius form): for SPD $A$ on nonempty $I$ and
$\omega > 0$ with $\omega \cdot \rho(\mathrm{diag}(A)^{-1} A) < 2$, there exists $\alpha > 0$
satisfying the smoothing inequality. -/
theorem weightedJacobi_smoothing_lemma {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {ω : ℝ} (hω0 : 0 < ω)
    (hω_rho :
      ENNReal.ofReal ω *
        spectralRadius ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) < 2) :
    ∃ α > 0, ∀ e : I → ℝ,
      Matrix.energyNorm1 A (Matrix.weightedJacobiMatrix A ω *ᵥ e) ^ 2 ≤
        Matrix.energyNorm1 A e ^ 2 - α * Matrix.energyNorm2 A e ^ 2 := by
  obtain ⟨hA_norm, _, hrad⟩ := Matrix.spectralRadius_diagInv_mul_eq_maxEigenvalue hA
  have hmax_eq : hA_norm.isHermitian.maxEigenvalue =
      hA.diagNormalizedMatrix.isHermitian.maxEigenvalue := rfl
  rw [hrad, hmax_eq, ← ENNReal.ofReal_mul hω0.le,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num] at hω_rho
  obtain ⟨hα, hsm⟩ := Matrix.weightedJacobi_smoothing_property hA hω0
    ((ENNReal.ofReal_lt_ofReal_iff two_pos).mp hω_rho)
  exact ⟨ω * (2 - ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue), hα, hsm⟩

/-- Real maximum-eigenvalue form of the weighted Jacobi smoothing theorem: for SPD $A$ on nonempty
$I$ and $0 < \omega < 2 / \lambda_{\max}(D^{-1/2} A D^{-1/2})$,
$\alpha = \omega (2 - \omega \lambda_{\max}(D^{-1/2} A D^{-1/2})) > 0$ satisfies smoothing. -/
theorem weightedJacobi_smoothing_lemma_real {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {ω : ℝ} (hω0 : 0 < ω)
    (hω : ω < 2 / hA.diagNormalizedMatrix.isHermitian.maxEigenvalue) :
    let α := ω * (2 - ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue)
    0 < α ∧ ∀ e : I → ℝ,
      Matrix.energyNorm1 A (Matrix.weightedJacobiMatrix A ω *ᵥ e) ^ 2 ≤
        Matrix.energyNorm1 A e ^ 2 - α * Matrix.energyNorm2 A e ^ 2 := by
  obtain ⟨_, h1_le, _⟩ := Matrix.spectralRadius_diagInv_mul_eq_maxEigenvalue hA
  exact Matrix.weightedJacobi_smoothing_property hA hω0
    ((lt_div_iff₀ (zero_lt_one.trans_le h1_le)).mp hω)

end RugeStubenFramework

/-! ### 3. Zero-Diffusion Diagonal, Supremum Norm, and Mesh-Independent Smoothing -/

section ZeroDiffusionSmoothing

/-- Constant diagonal entry $a_0 = -2 g_1^{(\gamma_1)} - 2 \eta_{\mathrm{ratio}} g_1^{(\gamma_2)}$
of the zero-diffusion matrix $A_N$. -/
noncomputable def zeroDiffusionDiag (γ₁ γ₂ η_ratio : ℝ) : ℝ :=
  -2 * grunwaldCoeff γ₁ 1 - 2 * η_ratio * grunwaldCoeff γ₂ 1

/-- Definitional unfolding of `zeroDiffusionDiag`. -/
theorem zeroDiffusionDiag_def (γ₁ γ₂ η_ratio : ℝ) :
    zeroDiffusionDiag γ₁ γ₂ η_ratio =
      -2 * grunwaldCoeff γ₁ 1 - 2 * η_ratio * grunwaldCoeff γ₂ 1 := by rfl

@[simp, grind =]
theorem zeroDiffusionDiag_apply (γ₁ γ₂ η_ratio : ℝ) :
    zeroDiffusionDiag γ₁ γ₂ η_ratio =
      -2 * grunwaldCoeff γ₁ 1 - 2 * η_ratio * grunwaldCoeff γ₂ 1 := by rfl

/-- Explicit linear formula $a_0 = 2 \gamma_1 + 2 \eta_{\mathrm{ratio}} \gamma_2$. -/
theorem zeroDiffusionDiag_eq (γ₁ γ₂ η_ratio : ℝ) :
    zeroDiffusionDiag γ₁ γ₂ η_ratio = 2 * γ₁ + 2 * η_ratio * γ₂ := by
  rw [zeroDiffusionDiag_def, grunwaldCoeff_one, grunwaldCoeff_one]; ring

/-- Positivity of `zeroDiffusionDiag` when $\gamma_1, \gamma_2 > 0$ and $\eta_{\mathrm{ratio}} \ge
0$. -/
theorem zeroDiffusionDiag_pos {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hη : 0 ≤ η_ratio) :
    0 < zeroDiffusionDiag γ₁ γ₂ η_ratio := by
  rw [zeroDiffusionDiag_eq]
  exact add_pos_of_pos_of_nonneg (mul_pos two_pos hγ₁)
    (mul_nonneg (mul_nonneg two_pos.le hη) hγ₂.le)

/-- Supremum norm $\|f_{\gamma_1,\gamma_2}\|_\infty$ of `zeroDiffusionSymbol` on $[-\pi,\pi]^2$. -/
noncomputable def zeroDiffusionSymbolSupNorm (γ₁ γ₂ η_ratio : ℝ) : ℝ :=
  sSup (Set.image (fun p : ℝ × ℝ ↦ |zeroDiffusionSymbol γ₁ γ₂ η_ratio p.1 p.2|)
    (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))

/-- Definitional unfolding of `zeroDiffusionSymbolSupNorm`. -/
theorem zeroDiffusionSymbolSupNorm_def (γ₁ γ₂ η_ratio : ℝ) :
    zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio =
      sSup (Set.image (fun p : ℝ × ℝ ↦ |zeroDiffusionSymbol γ₁ γ₂ η_ratio p.1 p.2|)
        (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)) := by rfl

@[simp, grind =]
theorem zeroDiffusionSymbolSupNorm_apply (γ₁ γ₂ η_ratio : ℝ) :
    zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio =
      sSup (Set.image (fun p : ℝ × ℝ ↦ |zeroDiffusionSymbol γ₁ γ₂ η_ratio p.1 p.2|)
        (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)) := by rfl

/-- Exact supremum norm $\|f_{\gamma_1,\gamma_2}\|_\infty = 2^{\gamma_1 + 1} +
\eta_{\mathrm{ratio}} 2^{\gamma_2 + 1}$ on $[-\pi,\pi]^2$, attained at $(\pi, \pi)$. -/
theorem zeroDiffusionSymbolSupNorm_eq {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 ≤ η_ratio) :
    zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio = 2 ^ (γ₁ + 1) + η_ratio * 2 ^ (γ₂ + 1) := by
  rw [zeroDiffusionSymbolSupNorm_def]
  set M : ℝ := 2 ^ (γ₁ + 1) + η_ratio * 2 ^ (γ₂ + 1)
  set K : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  set S : Set ℝ := Set.image (fun p : ℝ × ℝ ↦ |zeroDiffusionSymbol γ₁ γ₂ η_ratio p.1 p.2|) K
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hM_mem : M ∈ S := ⟨(Real.pi, Real.pi),
    ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩,
    by dsimp only; rw [zeroDiffusionSymbol_pi_pi, abs_of_nonneg hM_nonneg]⟩
  have hub : ∀ y ∈ S, y ≤ M := by
    rintro y ⟨⟨θ₁, θ₂⟩, ⟨hθ₁, hθ₂⟩, rfl⟩
    dsimp only
    rw [abs_of_nonneg (zeroDiffusionSymbol_nonneg hγ₁ hγ₂ hη hθ₁ hθ₂)]
    exact zeroDiffusionSymbol_le hγ₁ hγ₂ hη hθ₁ hθ₂
  exact le_antisymm (csSup_le ⟨M, hM_mem⟩ hub) (le_csSup ⟨M, hub⟩ hM_mem)

/-- Positivity of `zeroDiffusionSymbolSupNorm` for $\gamma_1, \gamma_2 \in (1, 2)$ and
$\eta_{\mathrm{ratio}} \ge 0$. -/
theorem zeroDiffusionSymbolSupNorm_pos {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 ≤ η_ratio) :
    0 < zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio := by
  rw [zeroDiffusionSymbolSupNorm_eq hγ₁ hγ₂ hη]
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hη (by positivity))

/-- Coincidence of the supremum norms of `zeroDiffusionGeneratingSymbol` and
`zeroDiffusionSymbol` on $[-\pi,\pi]^2$. -/
theorem zeroDiffusionGeneratingSymbol_supNorm_eq (γ₁ γ₂ η_ratio : ℝ) :
    sSup (Set.image (fun p : ℝ × ℝ ↦ |zeroDiffusionGeneratingSymbol γ₁ γ₂ η_ratio p.1 p.2|)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)) =
      zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio := by
  rw [zeroDiffusionSymbolSupNorm_def]; congr 1; ext y
  simp only [Set.mem_image, Prod.exists, Set.mem_prod, zeroDiffusionGeneratingSymbol_eq_swap]
  exact ⟨fun ⟨θ₁, θ₂, ⟨h₁, h₂⟩, hy⟩ ↦ ⟨θ₂, θ₁, ⟨h₂, h₁⟩, hy⟩,
    fun ⟨θ₁, θ₂, ⟨h₁, h₂⟩, hy⟩ ↦ ⟨θ₂, θ₁, ⟨h₂, h₁⟩, hy⟩⟩

private lemma maxEigenvalue_smul_pos {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A B : Matrix I I ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hB_eq : B = c • A) : hB.maxEigenvalue = c * hA.maxEigenvalue := by
  have hunit_eig : ∀ {M : Matrix I I ℝ} (hM : M.IsHermitian),
      ∃ x : I → ℝ, dotProduct x x = 1 ∧ dotProduct x (M *ᵥ x) = hM.maxEigenvalue :=
    fun {M} hM ↦ by
      obtain ⟨i₀, hi₀⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
      let x : I → ℝ := (hM.eigenvectorBasis i₀).ofLp
      have hdot : dotProduct x x = 1 := by
        have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ I)‖ ^ 2 = dotProduct x x := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
        simpa [x, hM.eigenvectorBasis.norm_eq_one i₀] using hsq.symm
      have heig : M *ᵥ x = hM.maxEigenvalue • x := by
        simpa [x, hi₀, RCLike.real_smul_eq_coe_smul] using hM.mulVec_eigenvectorBasis i₀
      exact ⟨x, hdot, by rw [heig, dotProduct_smul, smul_eq_mul, hdot, mul_one]⟩
  obtain ⟨x, hx1, hxB⟩ := hunit_eig hB
  obtain ⟨y, hy1, hyA⟩ := hunit_eig hA
  have hle : hB.maxEigenvalue ≤ c * hA.maxEigenvalue := by
    have hray := hA.dotProduct_le_maxEigenvalue_mul x
    rw [hx1, mul_one] at hray
    rw [← hxB, hB_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hray hc.le
  have hge : c * hA.maxEigenvalue ≤ hB.maxEigenvalue := by
    have hray := hB.dotProduct_le_maxEigenvalue_mul y
    rw [hy1, mul_one] at hray
    calc c * hA.maxEigenvalue
      _ = dotProduct y (B *ᵥ y) := by
          rw [hB_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hyA]
      _ ≤ hB.maxEigenvalue := hray
  exact le_antisymm hle hge

private lemma diagNormalized_maxEigenvalue_eq_div_of_const_diag {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hdiag : ∀ i : I, A i i = a₀) :
    hA.diagNormalizedMatrix.isHermitian.maxEigenvalue = hA.isHermitian.maxEigenvalue / a₀ := by
  have hnorm_eq : Matrix.diagNormalizedMatrix A = a₀⁻¹ • A := by
    ext i j; rw [Matrix.diagNormalizedMatrix_apply, hdiag i, hdiag j, Matrix.smul_apply,
      smul_eq_mul]
    calc (Real.sqrt a₀)⁻¹ * A i j * (Real.sqrt a₀)⁻¹
      _ = (Real.sqrt a₀ * Real.sqrt a₀)⁻¹ * A i j := by rw [mul_inv]; ring
      _ = a₀⁻¹ * A i j := by rw [Real.mul_self_sqrt ha₀.le]
  rw [maxEigenvalue_smul_pos hA.isHermitian hA.diagNormalizedMatrix.isHermitian
    (inv_pos.mpr ha₀) hnorm_eq, inv_mul_eq_div]

/-- Exact maximum-eigenvalue scaling $\lambda_{\max}(D^{-1/2} A_N D^{-1/2}) =
\lambda_{\max}(A_N) / a_0$ for `zeroDiffusionMatrix`. -/
theorem zeroDiffusionMatrix_diagNormalized_maxEigenvalue_eq (N : ℕ) [NeZero N]
    {γ₁ γ₂ η_ratio : ℝ} (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    (posDef_zeroDiffusionMatrix N hγ₁ hγ₂ hη).diagNormalizedMatrix.isHermitian.maxEigenvalue =
      (posDef_zeroDiffusionMatrix N hγ₁ hγ₂ hη).isHermitian.maxEigenvalue /
        zeroDiffusionDiag γ₁ γ₂ η_ratio := by
  refine diagNormalized_maxEigenvalue_eq_div_of_const_diag
    (posDef_zeroDiffusionMatrix N hγ₁ hγ₂ hη)
    (zeroDiffusionDiag_pos (by linarith [hγ₁.1]) (by linarith [hγ₂.1]) hη.le) fun p ↦ ?_
  rw [zeroDiffusionMatrix_diag_eq, zeroDiffusionDiag_eq]; ring

/-- Exact maximum-eigenvalue scaling $\lambda_{\max}(D^{-1/2} T_N^{(2)}(f_{\gamma_1,\gamma_2})
D^{-1/2}) = \lambda_{\max}(T_N^{(2)}(f_{\gamma_1,\gamma_2})) / a_0$. -/
theorem bttbZeroDiffusion_diagNormalized_maxEigenvalue_eq (N : ℕ) [NeZero N]
    {γ₁ γ₂ η_ratio : ℝ} (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    (posDef_realBTTBSymbol_zeroDiffusionSymbol N hγ₁ hγ₂
        hη).diagNormalizedMatrix.isHermitian.maxEigenvalue =
      (posDef_realBTTBSymbol_zeroDiffusionSymbol N hγ₁ hγ₂ hη).isHermitian.maxEigenvalue /
        zeroDiffusionDiag γ₁ γ₂ η_ratio := by
  refine diagNormalized_maxEigenvalue_eq_div_of_const_diag
    (posDef_realBTTBSymbol_zeroDiffusionSymbol N hγ₁ hγ₂ hη)
    (zeroDiffusionDiag_pos (by linarith [hγ₁.1]) (by linarith [hγ₂.1]) hη.le) fun p ↦ ?_
  rw [realBTTBSymbol_zeroDiffusionSymbol_diag_eq N hγ₁ hγ₂ η_ratio p, zeroDiffusionDiag_eq]; ring

private lemma smoothing_of_diagNormalized_maxEigenvalue_le {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {a₀ M ω : ℝ} (ha₀ : 0 < a₀) (hM : 0 < M)
    (hmax : hA.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤ M / a₀)
    (hω0 : 0 < ω) (hω : ω < 2 * a₀ / M) :
    let α := ω * (2 - ω * M / a₀)
    0 < α ∧ ∀ e : I → ℝ,
      Matrix.energyNorm1 A (Matrix.weightedJacobiMatrix A ω *ᵥ e) ^ 2 ≤
        Matrix.energyNorm1 A e ^ 2 - α * Matrix.energyNorm2 A e ^ 2 := by
  intro α
  have hωM : ω * (M / a₀) < 2 := by
    have hmul := mul_lt_mul_of_pos_right hω (div_pos hM ha₀)
    rwa [show (2 * a₀ / M) * (M / a₀) = 2 by field_simp [ha₀.ne', hM.ne']] at hmul
  have hα_pos : 0 < α := by
    dsimp [α]; rw [show ω * M / a₀ = ω * (M / a₀) by ring]; exact mul_pos hω0 (sub_pos.mpr hωM)
  have hω_eig : ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue < 2 :=
    (mul_le_mul_of_nonneg_left hmax hω0.le).trans_lt hωM
  obtain ⟨_, h1_le, _⟩ := Matrix.spectralRadius_diagInv_mul_eq_maxEigenvalue hA
  have hmax_pos : 0 < hA.diagNormalizedMatrix.isHermitian.maxEigenvalue :=
    zero_lt_one.trans_le h1_le
  obtain ⟨_, hsm⟩ := weightedJacobi_smoothing_lemma_real hA hω0 ((lt_div_iff₀ hmax_pos).mpr hω_eig)
  refine ⟨hα_pos, fun e ↦ ?_⟩
  have hα_le : α ≤ ω * (2 - ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue) := by
    dsimp [α]
    have h1 : ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤ ω * M / a₀ := by
      rw [show ω * M / a₀ = ω * (M / a₀) by ring]; exact mul_le_mul_of_nonneg_left hmax hω0.le
    exact mul_le_mul_of_nonneg_left (by linarith) hω0.le
  linarith [hsm e, mul_le_mul_of_nonneg_right hα_le (sq_nonneg (Matrix.energyNorm2 A e))]

/-- Mesh-independent weighted Jacobi smoothing property for `zeroDiffusionMatrix N γ₁ γ₂ η_ratio`
with $\alpha = \omega (2 - \omega \|f_{\gamma_1,\gamma_2}\|_\infty / a_0) > 0$. -/
theorem zeroDiffusionMatrix_smoothing_property (N : ℕ) [NeZero N] {γ₁ γ₂ η_ratio ω : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio)
    (hω0 : 0 < ω)
    (hω : ω < 2 * zeroDiffusionDiag γ₁ γ₂ η_ratio / zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio) :
    let A := zeroDiffusionMatrix N γ₁ γ₂ η_ratio
    let G := Matrix.weightedJacobiMatrix A ω
    let α := ω * (2 - ω * zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio /
      zeroDiffusionDiag γ₁ γ₂ η_ratio)
    0 < α ∧ ∀ e : Fin N × Fin N → ℝ,
      Matrix.energyNorm1 A (G *ᵥ e) ^ 2 ≤
        Matrix.energyNorm1 A e ^ 2 - α * Matrix.energyNorm2 A e ^ 2 := by
  have ha₀ : 0 < zeroDiffusionDiag γ₁ γ₂ η_ratio :=
    zeroDiffusionDiag_pos (by linarith [hγ₁.1]) (by linarith [hγ₂.1]) hη.le
  have hM := zeroDiffusionSymbolSupNorm_pos hγ₁ hγ₂ hη.le
  have hA := posDef_zeroDiffusionMatrix N hγ₁ hγ₂ hη
  have hmax_A : hA.isHermitian.maxEigenvalue ≤ zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio := by
    rw [zeroDiffusionSymbolSupNorm_eq hγ₁ hγ₂ hη.le]
    exact (zeroDiffusionMatrix_eigenvalues_mem_Icc N hγ₁ hγ₂ hη.le).2.2
  have hmax_norm : hA.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤
      zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio / zeroDiffusionDiag γ₁ γ₂ η_ratio := by
    rw [zeroDiffusionMatrix_diagNormalized_maxEigenvalue_eq N hγ₁ hγ₂ hη]
    exact div_le_div_of_nonneg_right hmax_A ha₀.le
  exact smoothing_of_diagNormalized_maxEigenvalue_le hA ha₀ hM hmax_norm hω0 hω

/-- Mesh-independent weighted Jacobi smoothing property for
`Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)`. -/
theorem bttbZeroDiffusion_smoothing_property (N : ℕ) [NeZero N] {γ₁ γ₂ η_ratio ω : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio)
    (hω0 : 0 < ω)
    (hω : ω < 2 * zeroDiffusionDiag γ₁ γ₂ η_ratio / zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio) :
    let A := Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)
    let G := Matrix.weightedJacobiMatrix A ω
    let α := ω * (2 - ω * zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio /
      zeroDiffusionDiag γ₁ γ₂ η_ratio)
    0 < α ∧ ∀ e : Fin N × Fin N → ℝ,
      Matrix.energyNorm1 A (G *ᵥ e) ^ 2 ≤
        Matrix.energyNorm1 A e ^ 2 - α * Matrix.energyNorm2 A e ^ 2 := by
  have ha₀ : 0 < zeroDiffusionDiag γ₁ γ₂ η_ratio :=
    zeroDiffusionDiag_pos (by linarith [hγ₁.1]) (by linarith [hγ₂.1]) hη.le
  have hM := zeroDiffusionSymbolSupNorm_pos hγ₁ hγ₂ hη.le
  have hA := posDef_realBTTBSymbol_zeroDiffusionSymbol N hγ₁ hγ₂ hη
  have hmax_A : hA.isHermitian.maxEigenvalue ≤ zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio := by
    rw [zeroDiffusionSymbolSupNorm_eq hγ₁ hγ₂ hη.le]
    exact (realBTTBSymbol_zeroDiffusionSymbol_eigenvalues_mem_Icc N hγ₁ hγ₂ hη.le).2.2
  have hmax_norm : hA.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤
      zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio / zeroDiffusionDiag γ₁ γ₂ η_ratio := by
    rw [bttbZeroDiffusion_diagNormalized_maxEigenvalue_eq N hγ₁ hγ₂ hη]
    exact div_le_div_of_nonneg_right hmax_A ha₀.le
  exact smoothing_of_diagNormalized_maxEigenvalue_le hA ha₀ hM hmax_norm hω0 hω

end ZeroDiffusionSmoothing

/-! ### 4. BTTB Prolongation Approximation and Zero-Diffusion Two-Grid Convergence -/

section ZeroDiffusionApproximation

private lemma two_sub_cos_sub_cos_pos_of_ne_zero {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (-Real.pi) Real.pi) (hθ₂ : θ₂ ∈ Set.Icc (-Real.pi) Real.pi)
    (hne : (θ₁, θ₂) ≠ (0, 0)) :
    0 < 2 - Real.cos θ₁ - Real.cos θ₂ := by
  have hone_sub_pos : ∀ {θ : ℝ}, θ ∈ Set.Icc (-Real.pi) Real.pi → θ ≠ 0 → 0 < 1 - Real.cos θ := by
    intro θ hθ hne0
    have hcos_lt : Real.cos |θ| < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨abs_nonneg θ, abs_le.mpr hθ⟩ (abs_pos.mpr hne0)
    rw [Real.cos_abs] at hcos_lt; linarith
  by_cases h1 : θ₁ = 0
  · linarith [Real.cos_le_one θ₁, hone_sub_pos hθ₂ fun h2 ↦ hne (Prod.ext h1 h2)]
  · linarith [hone_sub_pos hθ₁ h1, Real.cos_le_one θ₂]

private lemma lower_bound_of_punctured_quotient {f : ℝ → ℝ → ℝ}
    (h00 : 0 ≤ f 0 0) {c : ℝ}
    (hquot : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      (θ₁, θ₂) ≠ (0, 0) → c ≤ f θ₁ θ₂ / (2 - Real.cos θ₁ - Real.cos θ₂))
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Set.Icc (-Real.pi) Real.pi)
    {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Icc (-Real.pi) Real.pi) :
    c * (2 - Real.cos θ₁ - Real.cos θ₂) ≤ f θ₁ θ₂ := by
  by_cases hne : (θ₁, θ₂) = (0, 0)
  · injection hne with h1 h2; subst h1; subst h2
    rw [Real.cos_zero, show (2 : ℝ) - 1 - 1 = 0 by norm_num, mul_zero]; exact h00
  · exact (le_div_iff₀ (two_sub_cos_sub_cos_pos_of_ne_zero hθ₁ hθ₂ hne)).mp
      (hquot θ₁ hθ₁ θ₂ hθ₂ hne)

private lemma realBTTBSymbol_fullWeighting_approx_of_diag_and_lower {f : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    {a₀ c : ℝ} (ha₀ : 0 < a₀)
    (hdiag : ∀ (N : ℕ) (p : Fin N × Fin N), Matrix.realBTTBSymbol N N f p p = a₀)
    (hc : 0 < c)
    (hle : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      c * (2 - Real.cos θ₁ - Real.cos θ₂) ≤ f θ₁ θ₂) :
    ∀ (N : ℕ) (e : Fin N × Fin N → ℝ),
      ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
        Matrix.energyNorm0 (Matrix.realBTTBSymbol N N f) (e - twoGridProlongation N *ᵥ e_H) ^ 2 ≤
          (4 * a₀ / c) * Matrix.energyNorm1 (Matrix.realBTTBSymbol N N f) e ^ 2 := by
  intro N e
  let A := Matrix.realBTTBSymbol N N f
  let L_N : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.realToeplitzSymbol N (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)
  have hdom : ∀ w : Fin N × Fin N → ℝ,
      (c / 2) * dotProduct w ((L_N ⊗ₖ 1 + 1 ⊗ₖ L_N) *ᵥ w) ≤ dotProduct w (A *ᵥ w) := fun w ↦ by
    have hlap_cont : ContinuousOn
        (Function.uncurry fun θ₁ θ₂ : ℝ ↦ c * (2 - Real.cos θ₁ - Real.cos θ₂))
        (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        c * (2 - Real.cos p.1 - Real.cos p.2)).continuousOn
    have hmono := Matrix.dotProduct_mulVec_realBTTBSymbol_mono hlap_cont hcont hle w
    have hlap_mat :
        Matrix.realBTTBSymbol N N (fun θ₁ θ₂ ↦ c * (2 - Real.cos θ₁ - Real.cos θ₂)) =
          (c / 2) • (L_N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) +
            (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ L_N) := by
      change Matrix.realBTTBSymbol N N (c • fun θ₁ θ₂ ↦ 2 - Real.cos θ₁ - Real.cos θ₂) = _
      rw [Matrix.realBTTBSymbol_smul, Matrix.realBTTBSymbol_two_sub_cos_sub_cos, smul_smul,
        add_comm]
      congr 1; ring
    rwa [hlap_mat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hmono
  have happ := Matrix.rugeStuben_twoGrid_approximation_kron_laplacian N A ha₀ (hdiag N)
    (half_pos hc) hdom e
  rwa [show 2 * a₀ / (c / 2) = 4 * a₀ / c by field_simp [hc.ne']; ring, ← twoGridProlongation_def]
    at happ

/-- BTTB full-weighting prolongation approximation theorem: if $f \in C^1([-\pi,\pi]^2)$ is
nonnegative, coordinate-even, and satisfies
$f(\theta_1, \theta_2) / (2 - \cos\theta_1 - \cos\theta_2) \ge c > 0$ on
$[-\pi,\pi]^2 \setminus \{(0, 0)\}$, then `Matrix.realBTTBSymbol N N f` satisfies the Ruge–Stüben
approximation property with a mesh-independent $\beta > 0$ across all $N \in \mathbb{N}$. -/
theorem bttbSymbol_fullWeighting_approximation {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f)
      (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi))
    (heven : ∀ θ₁ θ₂, f |θ₁| |θ₂| = f θ₁ θ₂)
    (hnonneg : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      0 ≤ f θ₁ θ₂)
    (hmin : ∃ c > 0,
      ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
        (θ₁, θ₂) ≠ (0, 0) → c ≤ f θ₁ θ₂ / (2 - Real.cos θ₁ - Real.cos θ₂)) :
    (∀ N : ℕ,
      Matrix.bttbSymbol N N (fun θ₁ θ₂ ↦ (f θ₁ θ₂ : ℂ)) =
        (Matrix.realBTTBSymbol N N f).map Complex.ofReal) ∧
      ∃ β > 0, ∀ (N : ℕ) (e : Fin N × Fin N → ℝ),
        ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
          Matrix.energyNorm0 (Matrix.realBTTBSymbol N N f)
              (e - twoGridProlongation N *ᵥ e_H) ^ 2 ≤
            β * Matrix.energyNorm1 (Matrix.realBTTBSymbol N N f) e ^ 2 := by
  have hcont := hf.continuousOn
  refine ⟨fun N ↦ (bttbSymbol_eq_realBTTBSymbol_of_abs_even N hcont heven).1, ?_⟩
  obtain ⟨c, hc, hquot⟩ := hmin
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hpi_mem : Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hle : ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
      c * (2 - Real.cos θ₁ - Real.cos θ₂) ≤ f θ₁ θ₂ := fun θ₁ hθ₁ θ₂ hθ₂ ↦
    lower_bound_of_punctured_quotient (hnonneg 0 h0_mem 0 h0_mem) hquot hθ₁ hθ₂
  let a₀ : ℝ := Matrix.realBTTBSymbol 1 1 f (0, 0) (0, 0)
  have hpd1 : (Matrix.realBTTBSymbol 1 1 f).PosDef := by
    refine Matrix.posDef_realBTTBSymbol_of_nonneg_of_continuous_pos hcont hnonneg
      ⟨Real.pi, hpi_mem, Real.pi, hpi_mem, ?_⟩
    have hpi := hle Real.pi hpi_mem Real.pi hpi_mem
    rw [Real.cos_pi] at hpi; linarith
  have ha₀ : 0 < a₀ := hpd1.diag_pos
  have hdiag : ∀ (N : ℕ) (p : Fin N × Fin N), Matrix.realBTTBSymbol N N f p p = a₀ := by
    rintro N ⟨i₁, i₂⟩
    change Matrix.realBTTBSymbol N N f (i₁, i₂) (i₁, i₂) = Matrix.realBTTBSymbol 1 1 f (0, 0) (0, 0)
    rw [Matrix.realBTTBSymbol_diag, Matrix.realBTTBSymbol_diag]
  exact ⟨4 * a₀ / c, by positivity,
    realBTTBSymbol_fullWeighting_approx_of_diag_and_lower hcont ha₀ hdiag hc hle⟩

/-- Univariate lower bound $f_\gamma(\theta) \ge -2^\gamma \cos(\gamma \pi / 2) (1 - \cos\theta)$
on $[-\pi, \pi]$ for $\gamma \in (1, 2)$. -/
theorem grunwaldSymbol_ge_one_sub_cos {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    -2 ^ γ * Real.cos (γ * Real.pi / 2) * (1 - Real.cos θ) ≤ grunwaldSymbol γ θ := by
  rw [grunwaldSymbol_def]
  have habs : |θ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg θ, abs_le.mpr hθ⟩
  let φ : ℝ := |θ| * (1 - γ / 2) + γ * Real.pi / 2
  have hφ_ge : γ * Real.pi / 2 ≤ φ := by dsimp [φ]; nlinarith [habs.1, hγ.2]
  have hφ_le_pi : φ ≤ Real.pi := by
    dsimp [φ]
    linarith [mul_le_mul_of_nonneg_right habs.2 (show 0 ≤ 1 - γ / 2 by linarith [hγ.2])]
  have hγ_pi_pos : 0 < γ * Real.pi / 2 := by nlinarith [hγ.1, Real.pi_pos]
  have hγ_pi_gt : Real.pi / 2 < γ * Real.pi / 2 := by nlinarith [hγ.1, Real.pi_pos]
  have hγ_pi_lt : γ * Real.pi / 2 < Real.pi := by nlinarith [hγ.2, Real.pi_pos]
  have hneg_cos_ge : -Real.cos (γ * Real.pi / 2) ≤ -Real.cos φ :=
    neg_le_neg (Real.strictAntiOn_cos.antitoneOn ⟨hγ_pi_pos.le, hγ_pi_lt.le⟩
      ⟨hγ_pi_pos.le.trans hφ_ge, hφ_le_pi⟩ hφ_ge)
  have hneg_cos_pos : 0 < -Real.cos (γ * Real.pi / 2) :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hγ_pi_gt (by linarith [Real.pi_pos]))
  have hsin_nonneg : 0 ≤ Real.sin (|θ| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [habs.1]) (by linarith [habs.2, Real.pi_pos])
  have hsin_pow_ge : (1 - Real.cos θ) / 2 ≤ (Real.sin (|θ| / 2)) ^ γ := by
    have hhalf_angle : (Real.sin (|θ| / 2)) ^ (2 : ℝ) = (1 - Real.cos θ) / 2 := by
      rw [Real.rpow_two, Real.sin_sq_eq_half_sub (|θ| / 2),
        show 2 * (|θ| / 2) = |θ| by ring, Real.cos_abs]
      ring
    rw [← hhalf_angle]
    rcases eq_or_lt_of_le hsin_nonneg with hsin0 | hsin_pos
    · rw [← hsin0, Real.zero_rpow two_ne_zero, Real.zero_rpow (by linarith [hγ.1])]
    · exact Real.rpow_le_rpow_of_exponent_ge hsin_pos (Real.sin_le_one _) hγ.2.le
  have h2_pow : (2 : ℝ) ^ (γ + 1) = 2 * 2 ^ γ := by rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  have hmul1 : ((1 - Real.cos θ) / 2) * (-Real.cos (γ * Real.pi / 2)) ≤
      (Real.sin (|θ| / 2)) ^ γ * (-Real.cos φ) :=
    mul_le_mul hsin_pow_ge hneg_cos_ge hneg_cos_pos.le (Real.rpow_nonneg hsin_nonneg γ)
  calc -2 ^ γ * Real.cos (γ * Real.pi / 2) * (1 - Real.cos θ)
    _ = 2 ^ (γ + 1) * (((1 - Real.cos θ) / 2) * (-Real.cos (γ * Real.pi / 2))) := by
        rw [h2_pow]; ring
    _ ≤ 2 ^ (γ + 1) * ((Real.sin (|θ| / 2)) ^ γ * (-Real.cos φ)) :=
        mul_le_mul_of_nonneg_left hmul1 (by positivity)
    _ = -2 ^ (γ + 1) * (Real.sin (|θ| / 2)) ^ γ * Real.cos φ := by ring

/-- Strict positivity and punctured lower bound for
$f_{\gamma_1,\gamma_2}(\theta_1, \theta_2) / (2 - \cos\theta_1 - \cos\theta_2)$ on
$[-\pi, \pi]^2 \setminus \{(0, 0)\}$. -/
theorem zeroDiffusionSymbol_div_two_sub_cos_ge {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    let c := min (-2 ^ γ₁ * Real.cos (γ₁ * Real.pi / 2))
      (-η_ratio * 2 ^ γ₂ * Real.cos (γ₂ * Real.pi / 2))
    0 < c ∧
      ∀ θ₁ ∈ Set.Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi,
        (θ₁, θ₂) ≠ (0, 0) →
        c ≤ zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ θ₂ / (2 - Real.cos θ₁ - Real.cos θ₂) := by
  intro c
  have hc₁ : 0 < -2 ^ γ₁ * Real.cos (γ₁ * Real.pi / 2) := by
    have hcos : Real.cos (γ₁ * Real.pi / 2) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hγ₁.1, Real.pi_pos])
        (by nlinarith [hγ₁.2, Real.pi_pos])
    nlinarith [show (0 : ℝ) < 2 ^ γ₁ by positivity]
  have hc₂ : 0 < -η_ratio * 2 ^ γ₂ * Real.cos (γ₂ * Real.pi / 2) := by
    have hcos : Real.cos (γ₂ * Real.pi / 2) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hγ₂.1, Real.pi_pos])
        (by nlinarith [hγ₂.2, Real.pi_pos])
    nlinarith [show (0 : ℝ) < η_ratio * 2 ^ γ₂ from mul_pos hη (by positivity)]
  refine ⟨lt_min hc₁ hc₂, fun θ₁ hθ₁ θ₂ hθ₂ hne ↦ ?_⟩
  rw [le_div_iff₀ (two_sub_cos_sub_cos_pos_of_ne_zero hθ₁ hθ₂ hne), zeroDiffusionSymbol_def]
  have hb₁ := grunwaldSymbol_ge_one_sub_cos hγ₁ hθ₁
  have hb₂ := mul_le_mul_of_nonneg_left (grunwaldSymbol_ge_one_sub_cos hγ₂ hθ₂) hη.le
  have hm₁ := mul_le_mul_of_nonneg_right (min_le_left (-2 ^ γ₁ * Real.cos (γ₁ * Real.pi / 2))
    (-η_ratio * 2 ^ γ₂ * Real.cos (γ₂ * Real.pi / 2))) (show 0 ≤ 1 - Real.cos θ₁ by
      linarith [Real.cos_le_one θ₁])
  have hm₂ := mul_le_mul_of_nonneg_right (min_le_right (-2 ^ γ₁ * Real.cos (γ₁ * Real.pi / 2))
    (-η_ratio * 2 ^ γ₂ * Real.cos (γ₂ * Real.pi / 2))) (show 0 ≤ 1 - Real.cos θ₂ by
      linarith [Real.cos_le_one θ₂])
  linarith

private lemma tendsto_sin_div_self_nhdsNE_zero :
    Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using
    (Real.hasDerivAt_sin 0).tendsto_slope_zero

/-- Origin asymptotic limit
$\lim_{\theta \to 0} \frac{f_\gamma(\theta)}{-2 \cos(\gamma \pi / 2) |\theta|^\gamma} = 1$ for
$\gamma \in (1, 2)$. -/
theorem tendsto_grunwaldSymbol_div_abs_rpow {γ : ℝ} (hγ : γ ∈ Set.Ioo 1 2) :
    Tendsto (fun θ : ℝ ↦ grunwaldSymbol γ θ / (-2 * Real.cos (γ * Real.pi / 2) * |θ| ^ γ))
      (𝓝[≠] 0) (𝓝 1) := by
  have hcos_neg : Real.cos (γ * Real.pi / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hγ.1, Real.pi_pos])
      (by nlinarith [hγ.2, Real.pi_pos])
  have hhalf_tend : Tendsto (fun θ : ℝ ↦ |θ| / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((by fun_prop : Continuous fun θ : ℝ ↦ |θ| / 2).tendsto 0).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact div_ne_zero (abs_ne_zero.mpr hθ) two_ne_zero
  have hrpow : Tendsto (fun θ : ℝ ↦ (Real.sin (|θ| / 2) / (|θ| / 2)) ^ γ) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ γ) 1 :=
      ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)
    simpa [Function.comp_def, Real.one_rpow] using
      hcont.tendsto.comp (tendsto_sin_div_self_nhdsNE_zero.comp hhalf_tend)
  have hcos_ratio : Tendsto
      (fun θ : ℝ ↦ Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2) / Real.cos (γ * Real.pi / 2))
      (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous
        (fun θ : ℝ ↦
          Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2) / Real.cos (γ * Real.pi / 2)) :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2)).div_const _
    have h0 : Real.cos (|(0 : ℝ)| * (1 - γ / 2) + γ * Real.pi / 2) / Real.cos (γ * Real.pi / 2) =
        1 := by simp [div_self hcos_neg.ne]
    exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun θ : ℝ ↦ (Real.sin (|θ| / 2) / (|θ| / 2)) ^ γ *
      (Real.cos (|θ| * (1 - γ / 2) + γ * Real.pi / 2) / Real.cos (γ * Real.pi / 2)))
      (𝓝[≠] 0) (𝓝 1) := by simpa using hrpow.mul hcos_ratio
  refine hprod.congr' ?_
  filter_upwards [inter_mem_nhdsWithin _
    (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with θ ⟨hθ_ne, hθ_ioo⟩
  have habs_pos : 0 < |θ| := abs_pos.mpr hθ_ne
  have habs_lt : |θ| < Real.pi := abs_lt.mpr hθ_ioo
  have hhalf_pos : 0 < |θ| / 2 := half_pos habs_pos
  have hsin_pos : 0 < Real.sin (|θ| / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])
  rw [grunwaldSymbol_def, Real.div_rpow hsin_pos.le hhalf_pos.le,
    Real.div_rpow habs_pos.le two_pos.le, Real.rpow_add two_pos, Real.rpow_one]
  have hpow_ne : |θ| ^ γ ≠ 0 := (Real.rpow_pos_of_pos habs_pos γ).ne'
  have h2pow_ne : (2 : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos two_pos γ).ne'
  field_simp [hcos_neg.ne, hpow_ne, h2pow_ne]

/-- Origin asymptotic limit
$\lim_{(\theta_1, \theta_2) \to (0, 0)} \frac{\theta_1^2 + \theta_2^2}{2 - \cos\theta_1 -
\cos\theta_2} = 2$. -/
theorem tendsto_norm_sq_div_two_sub_cos :
    Tendsto (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) / (2 - Real.cos p.1 - Real.cos p.2))
      (𝓝[≠] (0, 0)) (𝓝 2) := by
  let s : ℝ → ℝ := fun t ↦ if t = 0 then 1 else Real.sin (t / 2) / (t / 2)
  have hs_tend0 : Tendsto s (𝓝 0) (𝓝 1) := by
    rw [Metric.tendsto_nhds_nhds]; intro ε hε
    have hhalf : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using div_ne_zero ht two_ne_zero
    obtain ⟨δ, hδ, hr⟩ := Metric.mem_nhdsWithin_iff.mp
      ((tendsto_sin_div_self_nhdsNE_zero.comp hhalf).eventually (Metric.ball_mem_nhds 1 hε))
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    by_cases ht0 : t = 0
    · subst ht0; simp [s, hε]
    · simpa [s, ht0] using hr ⟨ht, ht0⟩
  have h1_sub_cos : ∀ t : ℝ, 1 - Real.cos t = (1 / 2 : ℝ) * t ^ 2 * s t ^ 2 := fun t ↦ by
    have hsq := Real.sin_sq_eq_half_sub (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hsq
    by_cases ht : t = 0
    · subst ht; simp [s]
    · have ht2 : t / 2 ≠ 0 := div_ne_zero ht two_ne_zero
      simp only [s, ht, ↓reduceIte]; field_simp [ht2]; nlinarith
  let invQ : ℝ × ℝ → ℝ := fun p ↦ (2 - Real.cos p.1 - Real.cos p.2) / (p.1 ^ 2 + p.2 ^ 2)
  let err : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * |s p.1 ^ 2 - 1| + (1 / 2 : ℝ) * |s p.2 ^ 2 - 1|
  have herr_tend : Tendsto err (𝓝[≠] (0, 0)) (𝓝 0) := by
    have hf1 : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.tendsto (0, 0)
    have hf2 : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto (0, 0)
    have hs1 : Tendsto (fun p : ℝ × ℝ ↦ |s p.1 ^ 2 - 1|) (𝓝 (0, 0)) (𝓝 0) := by
      simpa [Function.comp_def] using
        (((hs_tend0.comp hf1).pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    have hs2 : Tendsto (fun p : ℝ × ℝ ↦ |s p.2 ^ 2 - 1|) (𝓝 (0, 0)) (𝓝 0) := by
      simpa [Function.comp_def] using
        (((hs_tend0.comp hf2).pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    exact (by simpa [err] using (hs1.const_mul (1 / 2 : ℝ)).add (hs2.const_mul (1 / 2 : ℝ)) :
      Tendsto err (𝓝 (0, 0)) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hbound : ∀ p : ℝ × ℝ, p ≠ (0, 0) → |invQ p - 1 / 2| ≤ err p := fun p hp_ne ↦ by
    have hr_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      rcases ne_or_eq p.1 0 with h1 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_ne_zero fun h2 ↦ hp_ne (Prod.ext h1 h2))
    have hdiff : invQ p - 1 / 2 =
        (p.1 ^ 2 * (s p.1 ^ 2 - 1) + p.2 ^ 2 * (s p.2 ^ 2 - 1)) / (2 * (p.1 ^ 2 + p.2 ^ 2)) := by
      dsimp [invQ]
      rw [show 2 - Real.cos p.1 - Real.cos p.2 = (1 - Real.cos p.1) + (1 - Real.cos p.2) by ring,
        h1_sub_cos p.1, h1_sub_cos p.2]
      field_simp [hr_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos two_pos hr_pos), div_le_iff₀ (mul_pos two_pos hr_pos)]
    calc |p.1 ^ 2 * (s p.1 ^ 2 - 1) + p.2 ^ 2 * (s p.2 ^ 2 - 1)|
      _ ≤ |p.1 ^ 2 * (s p.1 ^ 2 - 1)| + |p.2 ^ 2 * (s p.2 ^ 2 - 1)| := abs_add_le _ _
      _ = p.1 ^ 2 * |s p.1 ^ 2 - 1| + p.2 ^ 2 * |s p.2 ^ 2 - 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p.1), abs_of_nonneg (sq_nonneg p.2)]
      _ ≤ (p.1 ^ 2 + p.2 ^ 2) * |s p.1 ^ 2 - 1| + (p.1 ^ 2 + p.2 ^ 2) * |s p.2 ^ 2 - 1| :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _))
      _ = err p * (2 * (p.1 ^ 2 + p.2 ^ 2)) := by dsimp [err]; ring
  have hinv_tend : Tendsto invQ (𝓝[≠] (0, 0)) (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub herr_tend)
      (by simpa using tendsto_const_nhds.add herr_tend) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp; linarith [(abs_le.mp (hbound p hp)).1]
    · filter_upwards [self_mem_nhdsWithin] with p hp; linarith [(abs_le.mp (hbound p hp)).2]
  have hrec := hinv_tend.inv₀ (by norm_num)
  rw [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hrec
  refine hrec.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p _; dsimp [invQ]; rw [inv_div]

/-- Divergence at the origin
$\lim_{(\theta_1, \theta_2) \to (0, 0)} \frac{f_{\gamma_1,\gamma_2}(\theta_1, \theta_2)}
{2 - \cos\theta_1 - \cos\theta_2} = +\infty$ for $\gamma_1, \gamma_2 \in (1, 2)$ and
$\eta_{\mathrm{ratio}} > 0$. -/
theorem tendsto_zeroDiffusionSymbol_div_two_sub_cos_atTop {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    Tendsto (fun p : ℝ × ℝ ↦
        zeroDiffusionSymbol γ₁ γ₂ η_ratio p.1 p.2 / (2 - Real.cos p.1 - Real.cos p.2))
      (𝓝[≠] (0, 0)) atTop := by
  have hnear : ∀ {γ : ℝ}, γ ∈ Set.Ioo 1 2 → ∃ δ > 0,
      0 < -2 * Real.cos (γ * Real.pi / 2) ∧
        ∀ θ : ℝ, |θ| < δ →
          (1 / 2 : ℝ) * (-2 * Real.cos (γ * Real.pi / 2)) * |θ| ^ γ ≤ grunwaldSymbol γ θ := by
    intro γ hγ
    have hκ : 0 < -2 * Real.cos (γ * Real.pi / 2) := by
      have hcos : Real.cos (γ * Real.pi / 2) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hγ.1, Real.pi_pos])
          (by nlinarith [hγ.2, Real.pi_pos])
      linarith
    obtain ⟨δ, hδ, hr⟩ := Metric.mem_nhdsWithin_iff.mp
      ((tendsto_grunwaldSymbol_div_abs_rpow hγ).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    refine ⟨δ, hδ, hκ, fun θ hθ ↦ ?_⟩
    by_cases h0 : θ = 0
    · subst h0
      rw [grunwaldSymbol_zero (by linarith [hγ.1]), abs_zero,
        Real.zero_rpow (by linarith [hγ.1]), mul_zero]
    · have hgt : (1 / 2 : ℝ) < grunwaldSymbol γ θ / (-2 * Real.cos (γ * Real.pi / 2) * |θ| ^ γ) :=
        hr ⟨by simpa [Real.dist_eq] using hθ, h0⟩
      have hpos : 0 < (-2 * Real.cos (γ * Real.pi / 2)) * |θ| ^ γ :=
        mul_pos hκ (Real.rpow_pos_of_pos (abs_pos.mpr h0) γ)
      have hgt' := (lt_div_iff₀ hpos).mp hgt
      linarith
  obtain ⟨δ₁, hδ₁, hκ₁, hbound₁⟩ := hnear hγ₁
  obtain ⟨δ₂, hδ₂, hκ₂, hbound₂⟩ := hnear hγ₂
  set κ₁ := -2 * Real.cos (γ₁ * Real.pi / 2)
  set κ₂ := -2 * Real.cos (γ₂ * Real.pi / 2)
  let γm : ℝ := max γ₁ γ₂
  have hγm_pos : 0 < γm := by dsimp [γm]; linarith [hγ₁.1, le_max_left γ₁ γ₂]
  have hexp_pos : 0 < 1 - γm / 2 := by linarith [show γm < 2 from max_lt hγ₁.2 hγ₂.2]
  let m₀ : ℝ := min ((1 / 2 : ℝ) * κ₁) (η_ratio * ((1 / 2 : ℝ) * κ₂))
  have hm₀ : 0 < m₀ := lt_min (by positivity) (by positivity)
  let c₀ : ℝ := m₀ / 2 ^ (γm / 2)
  have hc₀ : 0 < c₀ := div_pos hm₀ (by positivity)
  have hr_tend : Tendsto (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ (1 - γm / 2))
      (𝓝[≠] (0, 0)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ (1 - γm / 2)) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2).rpow_const
          fun _ ↦ Or.inr hexp_pos.le
      have h0 : ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ^ (1 - γm / 2) = 0 := by
        simp [Real.zero_rpow hexp_pos.ne']
      exact (h0 ▸ hc.tendsto (0, 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hr2_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
        rcases ne_or_eq p.1 0 with h1 | h1
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_ne_zero fun h2 ↦ hp (Prod.ext h1 h2))
      exact Real.rpow_pos_of_pos hr2_pos _
  have hlow_atTop : Tendsto
      (fun p : ℝ × ℝ ↦ c₀ * ((p.1 ^ 2 + p.2 ^ 2) ^ (1 - γm / 2))⁻¹ *
        ((p.1 ^ 2 + p.2 ^ 2) / (2 - Real.cos p.1 - Real.cos p.2)))
      (𝓝[≠] (0, 0)) atTop :=
    ((Tendsto.const_mul_atTop hc₀ (tendsto_inv_nhdsGT_zero.comp hr_tend)).atTop_mul_pos two_pos
      tendsto_norm_sq_div_two_sub_cos)
  refine tendsto_atTop_mono' _ ?_ hlow_atTop
  let δ : ℝ := min 1 (min (min δ₁ δ₂) Real.pi)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (lt_min hδ₁ hδ₂) Real.pi_pos)
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0, 0) hδ_pos)] with p ⟨hp_ne, hp_b⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero]
    at hp_b
  have h1_lt1 : |p.1| ≤ 1 := (hp_b.1.trans_le (min_le_left _ _)).le
  have h2_lt1 : |p.2| ≤ 1 := (hp_b.2.trans_le (min_le_left _ _)).le
  have h1_δ₁ : |p.1| < δ₁ :=
    hp_b.1.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h2_δ₂ : |p.2| < δ₂ :=
    hp_b.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h1_pi : p.1 ∈ Set.Icc (-Real.pi) Real.pi :=
    abs_le.mp (hp_b.1.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h2_pi : p.2 ∈ Set.Icc (-Real.pi) Real.pi :=
    abs_le.mp (hp_b.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr2_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    rcases ne_or_eq p.1 0 with h1 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero fun h2 ↦ hp_ne (Prod.ext h1 h2))
  have hden_pos := two_sub_cos_sub_cos_pos_of_ne_zero h1_pi h2_pi hp_ne
  have hp1_pow : |p.1| ^ γm ≤ |p.1| ^ γ₁ := by
    rcases eq_or_lt_of_le (abs_nonneg p.1) with h0 | hpos
    · rw [← h0, Real.zero_rpow hγm_pos.ne', Real.zero_rpow (by linarith [hγ₁.1])]
    · exact Real.rpow_le_rpow_of_exponent_ge hpos h1_lt1 (le_max_left γ₁ γ₂)
  have hp2_pow : |p.2| ^ γm ≤ |p.2| ^ γ₂ := by
    rcases eq_or_lt_of_le (abs_nonneg p.2) with h0 | hpos
    · rw [← h0, Real.zero_rpow hγm_pos.ne', Real.zero_rpow (by linarith [hγ₂.1])]
    · exact Real.rpow_le_rpow_of_exponent_ge hpos h2_lt1 (le_max_right γ₁ γ₂)
  have hhalf_pow : ∀ {a b : ℝ}, 0 ≤ a → b ^ 2 ≤ a ^ 2 →
      ((a ^ 2 + b ^ 2) / 2) ^ (γm / 2) ≤ a ^ γm := fun {a b} ha hle_sq ↦ by
    have hhalf : (a ^ 2 + b ^ 2) / 2 ≤ a ^ (2 : ℝ) := by rw [Real.rpow_two]; linarith
    have hrp := Real.rpow_le_rpow (z := γm / 2)
      (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) two_pos.le) hhalf (half_pos hγm_pos).le
    rwa [← Real.rpow_mul ha, show (2 : ℝ) * (γm / 2) = γm by ring] at hrp
  have hsum_pow : ((p.1 ^ 2 + p.2 ^ 2) / 2) ^ (γm / 2) ≤ |p.1| ^ γm + |p.2| ^ γm := by
    rcases le_total (|p.2| ^ 2) (|p.1| ^ 2) with hsq | hsq
    · have h := hhalf_pow (abs_nonneg p.1) hsq
      rw [sq_abs, sq_abs] at h
      exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg p.2) γm))
    · have h := hhalf_pow (abs_nonneg p.2) hsq
      rw [sq_abs, sq_abs, add_comm (p.2 ^ 2)] at h
      exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg p.1) γm))
  have hf_ge : c₀ * (p.1 ^ 2 + p.2 ^ 2) ^ (γm / 2) ≤ zeroDiffusionSymbol γ₁ γ₂ η_ratio p.1 p.2 := by
    rw [zeroDiffusionSymbol_def]
    have hg1 := hbound₁ p.1 h1_δ₁
    have hg2 := mul_le_mul_of_nonneg_left (hbound₂ p.2 h2_δ₂) hη.le
    have hl1 : m₀ * |p.1| ^ γm ≤ (1 / 2 : ℝ) * κ₁ * |p.1| ^ γ₁ :=
      mul_le_mul (min_le_left _ _) hp1_pow (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    have hl2 : m₀ * |p.2| ^ γm ≤ η_ratio * ((1 / 2 : ℝ) * κ₂ * |p.2| ^ γ₂) := by
      rw [← mul_assoc]
      exact mul_le_mul (min_le_right _ _) hp2_pow (Real.rpow_nonneg (abs_nonneg _) _)
        (by positivity)
    have hstep := mul_le_mul_of_nonneg_left hsum_pow hm₀.le
    rw [Real.div_rpow hr2_pos.le two_pos.le (γm / 2)] at hstep
    dsimp [c₀]
    linarith [show m₀ * ((p.1 ^ 2 + p.2 ^ 2) ^ (γm / 2) / 2 ^ (γm / 2)) =
      (m₀ / 2 ^ (γm / 2)) * (p.1 ^ 2 + p.2 ^ 2) ^ (γm / 2) by ring]
  have hrpow_ident : ((p.1 ^ 2 + p.2 ^ 2) ^ (1 - γm / 2))⁻¹ * (p.1 ^ 2 + p.2 ^ 2) =
      (p.1 ^ 2 + p.2 ^ 2) ^ (γm / 2) := by
    have hprod : (p.1 ^ 2 + p.2 ^ 2) ^ (1 - γm / 2) * (p.1 ^ 2 + p.2 ^ 2) ^ (γm / 2) =
        p.1 ^ 2 + p.2 ^ 2 := by
      rw [← Real.rpow_add hr2_pos, show 1 - γm / 2 + γm / 2 = 1 by ring, Real.rpow_one]
    have hne : (p.1 ^ 2 + p.2 ^ 2) ^ (1 - γm / 2) ≠ 0 := (Real.rpow_pos_of_pos hr2_pos _).ne'
    exact mul_left_cancel₀ hne (by
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, hprod])
  calc c₀ * ((p.1 ^ 2 + p.2 ^ 2) ^ (1 - γm / 2))⁻¹ *
        ((p.1 ^ 2 + p.2 ^ 2) / (2 - Real.cos p.1 - Real.cos p.2))
    _ = (c₀ * (((p.1 ^ 2 + p.2 ^ 2) ^ (1 - γm / 2))⁻¹ * (p.1 ^ 2 + p.2 ^ 2))) /
          (2 - Real.cos p.1 - Real.cos p.2) := by ring
    _ = (c₀ * (p.1 ^ 2 + p.2 ^ 2) ^ (γm / 2)) / (2 - Real.cos p.1 - Real.cos p.2) := by
        rw [hrpow_ident]
    _ ≤ zeroDiffusionSymbol γ₁ γ₂ η_ratio p.1 p.2 / (2 - Real.cos p.1 - Real.cos p.2) :=
        div_le_div_of_nonneg_right hf_ge hden_pos.le

/-- Attainment of the strictly positive minimum of
$f_{\gamma_1,\gamma_2}(\theta_1, \theta_2) / (2 - \cos\theta_1 - \cos\theta_2)$ on
$[-\pi, \pi]^2 \setminus \{(0, 0)\}$. -/
theorem exists_isMinOn_zeroDiffusionSymbol_div {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    let S := (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) \ {(0, 0)}
    let Q : ℝ × ℝ → ℝ := fun p ↦
      zeroDiffusionSymbol γ₁ γ₂ η_ratio p.1 p.2 / (2 - Real.cos p.1 - Real.cos p.2)
    ∃ p₀ ∈ S, IsMinOn Q S p₀ ∧ 0 < Q p₀ := by
  intro S Q
  let p_ref : ℝ × ℝ := (Real.pi, Real.pi)
  have hpi_box : p_ref ∈ Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi :=
    ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_zeroDiffusionSymbol_div_two_sub_cos_atTop hγ₁ hγ₂ hη).eventually
      (Ioi_mem_atTop (Q p_ref)))
  let δ : ℝ := min r (Real.pi / 2)
  have hδ0 : 0 < δ := lt_min hr0 (half_pos Real.pi_pos)
  let K_δ : Set (ℝ × ℝ) :=
    (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) \ Metric.ball (0, 0) δ
  have hK_compact : IsCompact K_δ := (isCompact_Icc.prod isCompact_Icc).diff Metric.isOpen_ball
  have href_K : p_ref ∈ K_δ := by
    refine ⟨hpi_box, fun hball ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos Real.pi_pos]
      at hball
    linarith [hball.1, min_le_right r (Real.pi / 2), Real.pi_pos]
  have hK_sub_S : K_δ ⊆ S := fun p ⟨hp_box, hp_nb⟩ ↦
    ⟨hp_box, fun h0 ↦
      hp_nb (by rw [Set.mem_singleton_iff.mp h0]; exact Metric.mem_ball_self hδ0)⟩
  have hQ_cont : ContinuousOn Q K_δ :=
    (continuous_zeroDiffusionSymbol (by linarith [hγ₁.1]) (by linarith [hγ₂.1])
      η_ratio).continuousOn.div
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 - Real.cos p.1 - Real.cos p.2).continuousOn
      fun p hp ↦
        (two_sub_cos_sub_cos_pos_of_ne_zero (hK_sub_S hp).1.1 (hK_sub_S hp).1.2
          (hK_sub_S hp).2).ne'
  obtain ⟨p₀, hp₀_K, hp₀_minK⟩ := hK_compact.exists_isMinOn ⟨p_ref, href_K⟩ hQ_cont
  have hp₀_S : p₀ ∈ S := hK_sub_S hp₀_K
  obtain ⟨hc_pos, hquot_ge⟩ := zeroDiffusionSymbol_div_two_sub_cos_ge hγ₁ hγ₂ hη
  refine ⟨p₀, hp₀_S, fun p hp ↦ ?_,
    hc_pos.trans_le (hquot_ge p₀.1 hp₀_S.1.1 p₀.2 hp₀_S.1.2 hp₀_S.2)⟩
  by_cases hp_K : p ∈ K_δ
  · exact hp₀_minK hp_K
  · have hp_ball : p ∈ Metric.ball (0, 0) δ := by by_contra hnb; exact hp_K ⟨hp.1, hnb⟩
    exact (hp₀_minK href_K).trans
      (hr ⟨Metric.ball_subset_ball (min_le_left r (Real.pi / 2)) hp_ball, hp.2⟩).le

/-- Direct application of `bttbSymbol_fullWeighting_approximation` to `zeroDiffusionSymbol` via
$C^1([-\pi,\pi]^2)$ regularity, evenness, nonnegativity, and attainment of the strictly positive
minimum on $[-\pi,\pi]^2 \setminus \{(0, 0)\}$. -/
theorem bttbSymbol_zeroDiffusionSymbol_approximation {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    (∀ N : ℕ,
      Matrix.bttbSymbol N N (fun θ₁ θ₂ ↦ (zeroDiffusionSymbol γ₁ γ₂ η_ratio θ₁ θ₂ : ℂ)) =
        (Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)).map Complex.ofReal) ∧
      ∃ β > 0, ∀ (N : ℕ) (e : Fin N × Fin N → ℝ),
        ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
          Matrix.energyNorm0 (Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio))
              (e - twoGridProlongation N *ᵥ e_H) ^ 2 ≤
            β * Matrix.energyNorm1
              (Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)) e ^ 2 := by
  obtain ⟨p₀, _, hp₀_min, hQp₀⟩ := exists_isMinOn_zeroDiffusionSymbol_div hγ₁ hγ₂ hη
  exact bttbSymbol_fullWeighting_approximation
    (contDiff_zeroDiffusionSymbol hγ₁ hγ₂ η_ratio).contDiffOn
    (zeroDiffusionSymbol_abs γ₁ γ₂ η_ratio)
    (fun _ h₁ _ h₂ ↦ zeroDiffusionSymbol_nonneg hγ₁ hγ₂ hη.le h₁ h₂)
    ⟨_, hQp₀, fun θ₁ h₁ θ₂ h₂ hne ↦ hp₀_min ⟨⟨h₁, h₂⟩, hne⟩⟩

/-- Mesh-independent Ruge–Stüben approximation property for `zeroDiffusionMatrix N γ₁ γ₂ η_ratio`
with explicit constant
$\beta_0 = 4 a_0 / \min(-2^{\gamma_1}\cos(\gamma_1\pi/2), -\eta_{\mathrm{ratio}} 2^{\gamma_2}
\cos(\gamma_2\pi/2)) > 0$. -/
theorem zeroDiffusionMatrix_approximation_property (N : ℕ) {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    let A := zeroDiffusionMatrix N γ₁ γ₂ η_ratio
    let β₀ := 4 * zeroDiffusionDiag γ₁ γ₂ η_ratio /
      min (-2 ^ γ₁ * Real.cos (γ₁ * Real.pi / 2))
        (-η_ratio * 2 ^ γ₂ * Real.cos (γ₂ * Real.pi / 2))
    0 < β₀ ∧ ∀ e : Fin N × Fin N → ℝ,
      ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
        Matrix.energyNorm0 A (e - twoGridProlongation N *ᵥ e_H) ^ 2 ≤
          β₀ * Matrix.energyNorm1 A e ^ 2 := by
  obtain ⟨hc, hquot⟩ := zeroDiffusionSymbol_div_two_sub_cos_ge hγ₁ hγ₂ hη
  have ha₀ : 0 < zeroDiffusionDiag γ₁ γ₂ η_ratio :=
    zeroDiffusionDiag_pos (by linarith [hγ₁.1]) (by linarith [hγ₂.1]) hη.le
  have h00 : 0 ≤ zeroDiffusionSymbol γ₁ γ₂ η_ratio 0 0 :=
    zeroDiffusionSymbol_nonneg hγ₁ hγ₂ hη.le ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  refine ⟨div_pos (mul_pos (by norm_num) ha₀) hc, fun e ↦ ?_⟩
  rw [← realBTTBSymbol_zeroDiffusionGeneratingSymbol N hγ₁ hγ₂ η_ratio]
  refine realBTTBSymbol_fullWeighting_approx_of_diag_and_lower
    (continuous_zeroDiffusionGeneratingSymbol (by linarith [hγ₁.1]) (by linarith [hγ₂.1])
      η_ratio).continuousOn ha₀ (fun M p ↦ ?_) hc (fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_) N e
  · rw [realBTTBSymbol_zeroDiffusionGeneratingSymbol M hγ₁ hγ₂ η_ratio,
      zeroDiffusionMatrix_diag_eq, zeroDiffusionDiag_eq]; ring
  · rw [zeroDiffusionGeneratingSymbol_eq_swap,
      show 2 - Real.cos θ₁ - Real.cos θ₂ = 2 - Real.cos θ₂ - Real.cos θ₁ by ring]
    exact lower_bound_of_punctured_quotient h00 hquot hθ₂ hθ₁

/-- Mesh-independent Ruge–Stüben approximation property for
`Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)` with explicit $\beta_0 > 0$. -/
theorem bttbZeroDiffusion_approximation_property (N : ℕ) {γ₁ γ₂ η_ratio : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio) :
    let A := Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)
    let β₀ := 4 * zeroDiffusionDiag γ₁ γ₂ η_ratio /
      min (-2 ^ γ₁ * Real.cos (γ₁ * Real.pi / 2))
        (-η_ratio * 2 ^ γ₂ * Real.cos (γ₂ * Real.pi / 2))
    0 < β₀ ∧ ∀ e : Fin N × Fin N → ℝ,
      ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
        Matrix.energyNorm0 A (e - twoGridProlongation N *ᵥ e_H) ^ 2 ≤
          β₀ * Matrix.energyNorm1 A e ^ 2 := by
  obtain ⟨hc, hquot⟩ := zeroDiffusionSymbol_div_two_sub_cos_ge hγ₁ hγ₂ hη
  have ha₀ : 0 < zeroDiffusionDiag γ₁ γ₂ η_ratio :=
    zeroDiffusionDiag_pos (by linarith [hγ₁.1]) (by linarith [hγ₂.1]) hη.le
  have h00 : 0 ≤ zeroDiffusionSymbol γ₁ γ₂ η_ratio 0 0 :=
    zeroDiffusionSymbol_nonneg hγ₁ hγ₂ hη.le ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  refine ⟨div_pos (mul_pos (by norm_num) ha₀) hc, fun e ↦ ?_⟩
  refine realBTTBSymbol_fullWeighting_approx_of_diag_and_lower
    (continuous_zeroDiffusionSymbol (by linarith [hγ₁.1]) (by linarith [hγ₂.1])
      η_ratio).continuousOn ha₀ (fun M p ↦ ?_) hc (fun θ₁ hθ₁ θ₂ hθ₂ ↦
        lower_bound_of_punctured_quotient h00 hquot hθ₁ hθ₂) N e
  rw [realBTTBSymbol_zeroDiffusionSymbol_diag_eq M hγ₁ hγ₂ η_ratio p, zeroDiffusionDiag_eq]; ring

/-- Mesh-independent two-grid contraction theorem for `zeroDiffusionMatrix N γ₁ γ₂ η_ratio`:
for $\gamma_1, \gamma_2 \in (1, 2)$, $\eta_{\mathrm{ratio}} > 0$, and
$0 < \omega < 2 a_0 / \|f_{\gamma_1,\gamma_2}\|_\infty$, $E_{TG}$ contracts uniformly across all
$N \ge 1$ with mesh-independent factor $\sqrt{1 - \alpha / \beta_0} < 1$. -/
theorem zeroDiffusionMatrix_twoGrid_convergence (N : ℕ) [NeZero N] {γ₁ γ₂ η_ratio ω : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio)
    (hω0 : 0 < ω)
    (hω : ω < 2 * zeroDiffusionDiag γ₁ γ₂ η_ratio / zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio) :
    let A := zeroDiffusionMatrix N γ₁ γ₂ η_ratio
    let P := twoGridProlongation N
    let G := Matrix.weightedJacobiMatrix A ω
    let E_TG := Matrix.rugeStubenTwoGridMatrix A P G
    let α := ω * (2 - ω * zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio /
      zeroDiffusionDiag γ₁ γ₂ η_ratio)
    let β₀ := 4 * zeroDiffusionDiag γ₁ γ₂ η_ratio /
      min (-2 ^ γ₁ * Real.cos (γ₁ * Real.pi / 2))
        (-η_ratio * 2 ^ γ₂ * Real.cos (γ₂ * Real.pi / 2))
    0 < α ∧ 0 < β₀ ∧ α ≤ β₀ ∧
      spectralRadius ℂ (E_TG.map Complex.ofReal) ≤
        ENNReal.ofReal (Matrix.energyOpNorm1 A E_TG) ∧
      Matrix.energyOpNorm1 A E_TG ≤ Real.sqrt (1 - α / β₀) ∧
      Real.sqrt (1 - α / β₀) < 1 ∧
      spectralRadius ℂ (E_TG.map Complex.ofReal) < 1 := by
  obtain ⟨hα, hsm⟩ := zeroDiffusionMatrix_smoothing_property N hγ₁ hγ₂ hη hω0 hω
  obtain ⟨hβ₀, happ⟩ := zeroDiffusionMatrix_approximation_property N hγ₁ hγ₂ hη
  obtain ⟨hαβ, hspec_op, hop_sqrt, hsqrt_lt, hspec_lt⟩ :=
    rugeStuben_twoGrid_lemma (posDef_zeroDiffusionMatrix N hγ₁ hγ₂ hη)
      (injective_twoGridProlongation N) _ card_coarse_lt_fine hα hβ₀ hsm happ
  exact ⟨hα, hβ₀, hαβ, hspec_op, hop_sqrt, hsqrt_lt, hspec_lt⟩

/-- Mesh-independent two-grid contraction theorem for
`Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)`. -/
theorem bttbZeroDiffusion_twoGrid_convergence (N : ℕ) [NeZero N] {γ₁ γ₂ η_ratio ω : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη : 0 < η_ratio)
    (hω0 : 0 < ω)
    (hω : ω < 2 * zeroDiffusionDiag γ₁ γ₂ η_ratio / zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio) :
    let A := Matrix.realBTTBSymbol N N (zeroDiffusionSymbol γ₁ γ₂ η_ratio)
    let P := twoGridProlongation N
    let G := Matrix.weightedJacobiMatrix A ω
    let E_TG := Matrix.rugeStubenTwoGridMatrix A P G
    let α := ω * (2 - ω * zeroDiffusionSymbolSupNorm γ₁ γ₂ η_ratio /
      zeroDiffusionDiag γ₁ γ₂ η_ratio)
    let β₀ := 4 * zeroDiffusionDiag γ₁ γ₂ η_ratio /
      min (-2 ^ γ₁ * Real.cos (γ₁ * Real.pi / 2))
        (-η_ratio * 2 ^ γ₂ * Real.cos (γ₂ * Real.pi / 2))
    0 < α ∧ 0 < β₀ ∧ α ≤ β₀ ∧
      spectralRadius ℂ (E_TG.map Complex.ofReal) ≤
        ENNReal.ofReal (Matrix.energyOpNorm1 A E_TG) ∧
      Matrix.energyOpNorm1 A E_TG ≤ Real.sqrt (1 - α / β₀) ∧
      Real.sqrt (1 - α / β₀) < 1 ∧
      spectralRadius ℂ (E_TG.map Complex.ofReal) < 1 := by
  obtain ⟨hα, hsm⟩ := bttbZeroDiffusion_smoothing_property N hγ₁ hγ₂ hη hω0 hω
  obtain ⟨hβ₀, happ⟩ := bttbZeroDiffusion_approximation_property N hγ₁ hγ₂ hη
  obtain ⟨hαβ, hspec_op, hop_sqrt, hsqrt_lt, hspec_lt⟩ :=
    rugeStuben_twoGrid_lemma (posDef_realBTTBSymbol_zeroDiffusionSymbol N hγ₁ hγ₂ hη)
      (injective_twoGridProlongation N) _ card_coarse_lt_fine hα hβ₀ hsm happ
  exact ⟨hα, hβ₀, hαβ, hspec_op, hop_sqrt, hsqrt_lt, hspec_lt⟩

end ZeroDiffusionApproximation

end Papers.arxiv_2610_27017
