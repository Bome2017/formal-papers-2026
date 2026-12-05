module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33406.Schemes2D

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Spatial Fourth-Order Compact 2D SYM L1-ADI Scheme and Benchmark

Formalizes Section 3.4 (*Spatial compact scheme for 2D case*) and Example `ex2` of Dakang Cen,
Caixia Ou, Seakweng Vong, and Zhibo Wang, *Some new numerical schemes for delay sub-diffusion
equations via the idea of symmetry*, `arXiv:2609.33406v1` under standard Lean axioms:

1. 1D/2D compact operators `compact1DMatrix`, `compactOp{X,Y,,XInv,YInv,Inv}CLM`, inverses,
   spectral half-inverses, self-adjointness, strict positivity (`2/3 < λ_k < 1`), commutativity,
   `compactLaplacianCLM`, and `compactGrad2DCLM`.
2. Fourth-order `O(h⁴)` 1D (`compactCenteredSecondDiff_within_error_le`,
   `compactCenteredSecondDiff_error_le`) and 2D (`compactLaplacian2D_consistency_le`) spatial
   consistency estimates.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory NumericalAnalysis Set
open scoped Kronecker Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. 1D and 2D Compact Stencil Operators, Inverses, and Spectral Properties -/

section CompactOperators

/-- 1D compact finite-difference matrix `H_m = I - (1 / 12) T_m` corresponding to
`(u_{i-1} + 10 u_i + u_{i+1}) / 12` with homogeneous Dirichlet boundary conditions. -/
noncomputable def compact1DMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (1 / 12 : ℝ) • Matrix.poissonTridiag m
theorem compact1DMatrix_def (m : ℕ) :
    compact1DMatrix m = 1 - (1 / 12 : ℝ) • Matrix.poissonTridiag m := by rfl
@[simp, grind =] theorem compact1DMatrix_apply (m : ℕ) (i j : Fin m) : compact1DMatrix m i j =
    (1 : Matrix (Fin m) (Fin m) ℝ) i j - (1 / 12 : ℝ) * Matrix.poissonTridiag m i j := by rfl

private lemma poissonTridiag_mulVec_apply (m : ℕ) (u : Fin m → ℝ) (i : Fin m) :
    (Matrix.poissonTridiag m *ᵥ u) i = 2 * u i -
      (if 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0) -
      (if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ else 0) := by
  have hs : ∀ (k : Fin m) (P : Fin m → Prop) [DecidablePred P], P k → (∀ j, P j → j = k) →
      (∑ j : Fin m, if P j then u j else 0) = u k := fun k P _ hk hu ↦
    (Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hu j h) hj)
      (fun hm ↦ (hm (Finset.mem_univ k)).elim)).trans (ite_eq_left_iff.mpr fun h ↦ absurd hk h)
  have hpt : ∀ j : Fin m, Matrix.poissonTridiag m i j * u j = (if i = j then 2 * u j else 0) -
      (if j.1 + 1 = i.1 then u j else 0) - (if i.1 + 1 = j.1 then u j else 0) := fun j ↦ by
    rw [Matrix.poissonTridiag_apply]
    by_cases h1 : i.1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1 <;> by_cases h3 : i.1 + 1 = j.1
    all_goals (try exact False.elim (by omega))
    all_goals simp [Fin.ext_iff, h1, h2, h3]
  rw [Matrix.mulVec, dotProduct]; simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]; congr 1
  · congr 1; split_ifs with hi
    · exact hs ⟨i.1 - 1, by omega⟩ _ (by dsimp; omega) (fun _ hj ↦ Fin.ext (by dsimp; omega))
    · exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · split_ifs with hi
    · exact hs ⟨i.1 + 1, hi⟩ _ rfl (fun _ hj ↦ Fin.ext (by dsimp; omega))
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hi

/-- Action of `compact1DMatrix m` agrees with `(u_{i-1} + 10 u_i + u_{i+1}) / 12`. -/
theorem compact1DMatrix_mulVec_apply (m : ℕ) (u : Fin m → ℝ) (i : Fin m) :
    (compact1DMatrix m *ᵥ u) i = ((if 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0) + 10 * u i +
      (if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ else 0)) / 12 := by
  rw [compact1DMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, poissonTridiag_mulVec_apply]; ring

/-- Spectral bounds `poissonTridiagEig m k < 4` and `2 / 3 < λ_k < 1`. -/
theorem poissonTridiagEig_lt_four (m : ℕ) (k : Fin m) : Matrix.poissonTridiagEig m k < 4 := by
  rw [Matrix.poissonTridiagEig_def]; let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))
  have hθ : θ < Real.pi / 2 := by
    dsimp [θ]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos, (by exact_mod_cast Nat.succ_lt_succ k.isLt : (k.1 : ℝ) + 1 < m + 1)]
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, show 0 < θ by positivity], hθ⟩
  have : Real.sin θ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hcos]
  change 4 * Real.sin θ ^ 2 < 4; linarith
theorem compact1DEig_bounds (m : ℕ) (k : Fin m) :
    (2 / 3 : ℝ) < 1 - Matrix.poissonTridiagEig m k / 12 ∧
      1 - Matrix.poissonTridiagEig m k / 12 < 1 := by
  have := Matrix.poissonTridiagEig_pos m k; have := poissonTridiagEig_lt_four m k
  constructor <;> linarith

/-- Exact DST-I spectral diagonalization of `compact1DMatrix m`. -/
theorem compact1DMatrix_eq_dstOneMatrix_mul_diagonal (m : ℕ) :
    compact1DMatrix m = Matrix.dstOneMatrix m *
      Matrix.diagonal (fun k ↦ 1 - Matrix.poissonTridiagEig m k / 12) * Matrix.dstOneMatrix m := by
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun _ ↦ 1) * Matrix.dstOneMatrix m := by
    rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
  rw [compact1DMatrix_def, h1, Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal m,
    ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← Matrix.diagonal_sub]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, div_eq_inv_mul, mul_comm]

private lemma quad_conj_invol {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQs : Q.IsSymm) (hQq : Q * Q = 1) (d : ι → ℝ) (x : ι → ℝ) :
    dotProduct x ((Q * Matrix.diagonal d * Q) *ᵥ x) = ∑ k : ι, d k * (Q *ᵥ x) k ^ 2 ∧
    dotProduct x x = ∑ k : ι, (Q *ᵥ x) k ^ 2 := by
  have hQx : x ᵥ* Q = Q *ᵥ x := by rw [← Matrix.vecMul_transpose, hQs.eq]
  constructor
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hQx]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · have hyy : dotProduct (Q *ᵥ x) (Q *ᵥ x) = dotProduct x x := by
      nth_rw 1 [← hQx]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQq, Matrix.vecMul_one]
    rw [← hyy]; simp only [dotProduct, sq]
private lemma dotProduct_invol_diag_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQs : Q.IsSymm) (hQq : Q * Q = 1) {d : ι → ℝ} {c₁ c₂ : ℝ}
    (hc : ∀ k : ι, c₁ ≤ d k ∧ d k ≤ c₂) (x : ι → ℝ) :
    c₁ * dotProduct x x ≤ dotProduct x ((Q * Matrix.diagonal d * Q) *ᵥ x) ∧
      dotProduct x ((Q * Matrix.diagonal d * Q) *ᵥ x) ≤ c₂ * dotProduct x x := by
  obtain ⟨hq, hn⟩ := quad_conj_invol hQs hQq d x; rw [hq, hn, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hc k).1 (sq_nonneg _),
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hc k).2 (sq_nonneg _)⟩
private lemma dstOne_diag_dstOne_mul {m : ℕ} (d₁ d₂ : Fin m → ℝ) :
    (Matrix.dstOneMatrix m * Matrix.diagonal d₁ * Matrix.dstOneMatrix m) *
      (Matrix.dstOneMatrix m * Matrix.diagonal d₂ * Matrix.dstOneMatrix m) =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun k ↦ d₁ k * d₂ k) * Matrix.dstOneMatrix m := by
  calc _ = Matrix.dstOneMatrix m * (Matrix.diagonal d₁ * (Matrix.dstOneMatrix m *
          Matrix.dstOneMatrix m) * Matrix.diagonal d₂) * Matrix.dstOneMatrix m := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.dstOneMatrix_mul_self, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
private lemma isSymm_dstOne_diag_dstOne {m : ℕ} (d : Fin m → ℝ) :
    (Matrix.dstOneMatrix m * Matrix.diagonal d * Matrix.dstOneMatrix m).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (Matrix.isSymm_dstOneMatrix m).eq, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Symmetry, coercivity, positive definiteness, and spectral inverse of `compact1DMatrix m`. -/
theorem isSymm_compact1DMatrix (m : ℕ) : (compact1DMatrix m).IsSymm :=
  compact1DMatrix_eq_dstOneMatrix_mul_diagonal m ▸ isSymm_dstOne_diag_dstOne _
theorem dotProduct_compact1DMatrix_bounds (m : ℕ) (x : Fin m → ℝ) :
    (2 / 3 : ℝ) * dotProduct x x ≤ dotProduct x (compact1DMatrix m *ᵥ x) ∧
      dotProduct x (compact1DMatrix m *ᵥ x) ≤ dotProduct x x := by
  rw [compact1DMatrix_eq_dstOneMatrix_mul_diagonal]
  simpa using dotProduct_invol_diag_bounds (Matrix.isSymm_dstOneMatrix m)
    (Matrix.dstOneMatrix_mul_self m)
    (fun k ↦ ⟨(compact1DEig_bounds m k).1.le, (compact1DEig_bounds m k).2.le⟩) x
theorem posDef_compact1DMatrix (m : ℕ) : (compact1DMatrix m).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isSymm_compact1DMatrix m, fun x hx ↦ ?_⟩
  simp only [star_trivial]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hpos := Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact lt_of_lt_of_le (mul_pos (by norm_num) hpos) (dotProduct_compact1DMatrix_bounds m x).1
theorem compact1DMatrix_inv_eq_dstOneMatrix_mul_diagonal (m : ℕ) :
    (compact1DMatrix m)⁻¹ = Matrix.dstOneMatrix m *
      Matrix.diagonal (fun k ↦ (1 - Matrix.poissonTridiagEig m k / 12)⁻¹) *
      Matrix.dstOneMatrix m := by
  refine Matrix.inv_eq_right_inv ?_
  rw [compact1DMatrix_eq_dstOneMatrix_mul_diagonal, dstOne_diag_dstOne_mul,
    show (fun k ↦ (1 - Matrix.poissonTridiagEig m k / 12) *
      (1 - Matrix.poissonTridiagEig m k / 12)⁻¹) = fun _ ↦ 1 from
      funext fun k ↦ mul_inv_cancel₀ (by linarith [(compact1DEig_bounds m k).1]),
    Matrix.diagonal_one, Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
theorem isUnit_compact1DMatrix (m : ℕ) : IsUnit (compact1DMatrix m) :=
  (posDef_compact1DMatrix m).isUnit

/-- Symmetric inverse square root `H_m^{-1/2}`. -/
noncomputable def compact1DHalfInvMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.dstOneMatrix m * Matrix.diagonal
    (fun k ↦ Real.sqrt ((1 - Matrix.poissonTridiagEig m k / 12)⁻¹)) * Matrix.dstOneMatrix m
theorem compact1DHalfInvMatrix_def (m : ℕ) : compact1DHalfInvMatrix m = Matrix.dstOneMatrix m *
    Matrix.diagonal (fun k ↦ Real.sqrt ((1 - Matrix.poissonTridiagEig m k / 12)⁻¹)) *
    Matrix.dstOneMatrix m := by rfl
theorem isSymm_compact1DHalfInvMatrix (m : ℕ) : (compact1DHalfInvMatrix m).IsSymm :=
  compact1DHalfInvMatrix_def m ▸ isSymm_dstOne_diag_dstOne _

/-- 1D compact gradient matrix `(H_m⁻¹ L_{m,h})^{1/2}`. -/
noncomputable def compactGrad1DMatrix (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.dstOneMatrix m * Matrix.diagonal (fun k ↦ Real.sqrt
    ((1 - Matrix.poissonTridiagEig m k / 12)⁻¹ * ((1 / h ^ 2) * Matrix.poissonTridiagEig m k))) *
    Matrix.dstOneMatrix m
theorem compactGrad1DMatrix_def (m : ℕ) (h : ℝ) : compactGrad1DMatrix m h =
    Matrix.dstOneMatrix m * Matrix.diagonal (fun k ↦ Real.sqrt ((1 -
      Matrix.poissonTridiagEig m k / 12)⁻¹ * ((1 / h ^ 2) * Matrix.poissonTridiagEig m k))) *
      Matrix.dstOneMatrix m := by rfl
theorem isSymm_compactGrad1DMatrix (m : ℕ) (h : ℝ) : (compactGrad1DMatrix m h).IsSymm :=
  compactGrad1DMatrix_def m h ▸ isSymm_dstOne_diag_dstOne _
theorem compactGrad1DMatrix_mul_self (m : ℕ) (h : ℝ) :
    compactGrad1DMatrix m h * compactGrad1DMatrix m h =
      (compact1DMatrix m)⁻¹ * Matrix.dirichletLaplacian1D m h := by
  rw [compactGrad1DMatrix_def, dstOne_diag_dstOne_mul,
    compact1DMatrix_inv_eq_dstOneMatrix_mul_diagonal,
    Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, dstOne_diag_dstOne_mul]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    exact Real.mul_self_sqrt (mul_nonneg
      (inv_nonneg.mpr (by linarith [(compact1DEig_bounds m i).1]))
      (mul_nonneg (by positivity) (Matrix.poissonTridiagEig_pos m i).le))
  · simp [hij]

/-- 2D x-direction compact matrix `H_x = H_{m_1} ⊗ I_{m_2}`. -/
noncomputable def compactOpXMatrix (m₁ m₂ : ℕ) : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  compact1DMatrix m₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)
theorem compactOpXMatrix_def (m₁ m₂ : ℕ) :
    compactOpXMatrix m₁ m₂ = compact1DMatrix m₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) := by rfl

/-- 2D y-direction compact matrix `H_y = I_{m_1} ⊗ H_{m_2}`. -/
noncomputable def compactOpYMatrix (m₁ m₂ : ℕ) : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ compact1DMatrix m₂
theorem compactOpYMatrix_def (m₁ m₂ : ℕ) :
    compactOpYMatrix m₁ m₂ = (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ compact1DMatrix m₂ := by rfl

/-- 2D product compact matrix `H = H_{m_1} ⊗ H_{m_2}`. -/
noncomputable def compactOpMatrix (m₁ m₂ : ℕ) : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  compact1DMatrix m₁ ⊗ₖ compact1DMatrix m₂
theorem compactOpMatrix_def (m₁ m₂ : ℕ) :
    compactOpMatrix m₁ m₂ = compact1DMatrix m₁ ⊗ₖ compact1DMatrix m₂ := by rfl

/-- Inverse x-direction compact matrix `H_x⁻¹ = H_{m_1}⁻¹ ⊗ I_{m_2}`. -/
noncomputable def compactOpXInvMatrix (m₁ m₂ : ℕ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  (compact1DMatrix m₁)⁻¹ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)
theorem compactOpXInvMatrix_def (m₁ m₂ : ℕ) :
    compactOpXInvMatrix m₁ m₂ = (compact1DMatrix m₁)⁻¹ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) := by rfl

/-- Inverse y-direction compact matrix `H_y⁻¹ = I_{m_1} ⊗ H_{m_2}⁻¹`. -/
noncomputable def compactOpYInvMatrix (m₁ m₂ : ℕ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ (compact1DMatrix m₂)⁻¹
theorem compactOpYInvMatrix_def (m₁ m₂ : ℕ) :
    compactOpYInvMatrix m₁ m₂ = (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ (compact1DMatrix m₂)⁻¹ := by rfl

/-- Inverse 2D product compact matrix `H⁻¹ = H_{m_1}⁻¹ ⊗ H_{m_2}⁻¹`. -/
noncomputable def compactOpInvMatrix (m₁ m₂ : ℕ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  (compact1DMatrix m₁)⁻¹ ⊗ₖ (compact1DMatrix m₂)⁻¹
theorem compactOpInvMatrix_def (m₁ m₂ : ℕ) :
    compactOpInvMatrix m₁ m₂ = (compact1DMatrix m₁)⁻¹ ⊗ₖ (compact1DMatrix m₂)⁻¹ := by rfl

/-- Fourth-order compact 2D Dirichlet Laplacian matrix `H_x⁻¹ (-δ_x²) + H_y⁻¹ (-δ_y²)`. -/
noncomputable def compactLaplacianMatrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  compactOpXInvMatrix m₁ m₂ * negSecondDiffXMatrix m₁ m₂ h₁ +
    compactOpYInvMatrix m₁ m₂ * negSecondDiffYMatrix m₁ m₂ h₂
theorem compactLaplacianMatrix_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) : compactLaplacianMatrix m₁ m₂ h₁ h₂ =
    compactOpXInvMatrix m₁ m₂ * negSecondDiffXMatrix m₁ m₂ h₁ +
      compactOpYInvMatrix m₁ m₂ * negSecondDiffYMatrix m₁ m₂ h₂ := by rfl

/-- Bounded linear operator on `DiscreteL2Space ι w` induced by left matrix multiplication. -/
noncomputable def discreteL2MatrixCLM {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    (A : Matrix ι ι ℝ) : DiscreteL2Space ι w →L[ℝ] DiscreteL2Space ι w :=
  (DiscreteL2Space.toFunLinearEquiv.symm.toLinearMap ∘ₗ
    Matrix.mulVecLin A ∘ₗ DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap
theorem discreteL2MatrixCLM_def {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    (A : Matrix ι ι ℝ) : discreteL2MatrixCLM (w := w) A =
      (DiscreteL2Space.toFunLinearEquiv.symm.toLinearMap ∘ₗ Matrix.mulVecLin A ∘ₗ
        DiscreteL2Space.toFunLinearEquiv.toLinearMap).toContinuousLinearMap := by rfl
@[simp, grind =] theorem discreteL2MatrixCLM_apply {ι : Type*} [Fintype ι] {w : ℝ}
    [Fact (0 < w)] (A : Matrix ι ι ℝ) (u : DiscreteL2Space ι w) (p : ι) :
    discreteL2MatrixCLM A u p = (A *ᵥ u) p := by rfl

private lemma clm_coe_mulVec {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)] {A : Matrix ι ι ℝ}
    {T : DiscreteL2Space ι w →L[ℝ] DiscreteL2Space ι w} (hT : ∀ u i, T u i = (A *ᵥ u) i)
    (u : DiscreteL2Space ι w) : (⇑(T u) : ι → ℝ) = A *ᵥ u := funext (hT u)
private lemma clm_comp_eq {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)] {A B C : Matrix ι ι ℝ}
    (h : A * B = C) (u : DiscreteL2Space ι w) :
    discreteL2MatrixCLM A (discreteL2MatrixCLM B u) = discreteL2MatrixCLM C u := by
  ext p; rw [discreteL2MatrixCLM_apply, discreteL2MatrixCLM_apply, ← h,
    clm_coe_mulVec (discreteL2MatrixCLM_apply B), Matrix.mulVec_mulVec]
private lemma clm_comp_one {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℝ} [Fact (0 < w)]
    {A B : Matrix ι ι ℝ} (h : A * B = 1) (u : DiscreteL2Space ι w) :
    discreteL2MatrixCLM A (discreteL2MatrixCLM B u) = u := by
  rw [clm_comp_eq h]; ext p; rw [discreteL2MatrixCLM_apply, Matrix.one_mulVec]

/-- Bounded linear operator `H_x` on `DiscreteL2Space`. -/
noncomputable def compactOpXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :=
  discreteL2MatrixCLM (w := h₁ * h₂) (compactOpXMatrix m₁ m₂)
theorem compactOpXCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    compactOpXCLM m₁ m₂ h₁ h₂ = discreteL2MatrixCLM (compactOpXMatrix m₁ m₂) := by rfl
@[simp, grind =] theorem compactOpXCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    compactOpXCLM m₁ m₂ h₁ h₂ u p = (compactOpXMatrix m₁ m₂ *ᵥ u) p := by rfl

/-- Bounded linear operator `H_y` on `DiscreteL2Space`. -/
noncomputable def compactOpYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :=
  discreteL2MatrixCLM (w := h₁ * h₂) (compactOpYMatrix m₁ m₂)
theorem compactOpYCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    compactOpYCLM m₁ m₂ h₁ h₂ = discreteL2MatrixCLM (compactOpYMatrix m₁ m₂) := by rfl
@[simp, grind =] theorem compactOpYCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    compactOpYCLM m₁ m₂ h₁ h₂ u p = (compactOpYMatrix m₁ m₂ *ᵥ u) p := by rfl

/-- Bounded linear operator `H = H_x H_y` on `DiscreteL2Space`. -/
noncomputable def compactOpCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :=
  discreteL2MatrixCLM (w := h₁ * h₂) (compactOpMatrix m₁ m₂)
theorem compactOpCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    compactOpCLM m₁ m₂ h₁ h₂ = discreteL2MatrixCLM (compactOpMatrix m₁ m₂) := by rfl
@[simp, grind =] theorem compactOpCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    compactOpCLM m₁ m₂ h₁ h₂ u p = (compactOpMatrix m₁ m₂ *ᵥ u) p := by rfl

/-- Bounded linear inverse operator `H_x⁻¹` on `DiscreteL2Space`. -/
noncomputable def compactOpXInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :=
  discreteL2MatrixCLM (w := h₁ * h₂) (compactOpXInvMatrix m₁ m₂)
theorem compactOpXInvCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    compactOpXInvCLM m₁ m₂ h₁ h₂ = discreteL2MatrixCLM (compactOpXInvMatrix m₁ m₂) := by rfl
@[simp, grind =] theorem compactOpXInvCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    compactOpXInvCLM m₁ m₂ h₁ h₂ u p = (compactOpXInvMatrix m₁ m₂ *ᵥ u) p := by rfl

/-- Bounded linear inverse operator `H_y⁻¹` on `DiscreteL2Space`. -/
noncomputable def compactOpYInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :=
  discreteL2MatrixCLM (w := h₁ * h₂) (compactOpYInvMatrix m₁ m₂)
theorem compactOpYInvCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    compactOpYInvCLM m₁ m₂ h₁ h₂ = discreteL2MatrixCLM (compactOpYInvMatrix m₁ m₂) := by rfl
@[simp, grind =] theorem compactOpYInvCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    compactOpYInvCLM m₁ m₂ h₁ h₂ u p = (compactOpYInvMatrix m₁ m₂ *ᵥ u) p := by rfl

/-- Bounded linear inverse operator `H⁻¹` on `DiscreteL2Space`. -/
noncomputable def compactOpInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :=
  discreteL2MatrixCLM (w := h₁ * h₂) (compactOpInvMatrix m₁ m₂)
theorem compactOpInvCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    compactOpInvCLM m₁ m₂ h₁ h₂ = discreteL2MatrixCLM (compactOpInvMatrix m₁ m₂) := by rfl
@[simp, grind =] theorem compactOpInvCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    compactOpInvCLM m₁ m₂ h₁ h₂ u p = (compactOpInvMatrix m₁ m₂ *ᵥ u) p := by rfl

/-- Fourth-order compact 2D Dirichlet Laplacian `H_x⁻¹ (-δ_x²) + H_y⁻¹ (-δ_y²)`. -/
noncomputable def compactLaplacianCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
      DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
  compactOpXInvCLM m₁ m₂ h₁ h₂ ∘L negSecondDiffXCLM m₁ m₂ h₁ h₂ +
    compactOpYInvCLM m₁ m₂ h₁ h₂ ∘L negSecondDiffYCLM m₁ m₂ h₁ h₂
theorem compactLaplacianCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    compactLaplacianCLM m₁ m₂ h₁ h₂ =
      compactOpXInvCLM m₁ m₂ h₁ h₂ ∘L negSecondDiffXCLM m₁ m₂ h₁ h₂ +
        compactOpYInvCLM m₁ m₂ h₁ h₂ ∘L negSecondDiffYCLM m₁ m₂ h₁ h₂ := by rfl
@[simp, grind =] theorem compactLaplacianCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : compactLaplacianCLM m₁ m₂ h₁ h₂ u =
      compactOpXInvCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ u) +
        compactOpYInvCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ u) := by rfl
theorem compactLaplacianCLM_apply_eq_matrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    compactLaplacianCLM m₁ m₂ h₁ h₂ u p = (compactLaplacianMatrix m₁ m₂ h₁ h₂ *ᵥ u) p := by
  rw [compactLaplacianCLM_apply, DiscreteL2Space.add_apply, compactOpXInvCLM_apply,
    compactOpYInvCLM_apply, compactLaplacianMatrix_def, Matrix.add_mulVec, Pi.add_apply,
    clm_coe_mulVec (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂),
    clm_coe_mulVec (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Compact 2D discrete gradient operator `(H_x⁻¹ (-δ_x²))^{1/2} ⊕ (H_y⁻¹ (-δ_y²))^{1/2}`. -/
noncomputable def compactGrad2DCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
      DiscreteL2Space ((Fin m₁ × Fin m₂) ⊕ (Fin m₁ × Fin m₂)) (h₁ * h₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟨Sum.elim
        ((compactGrad1DMatrix m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ u)
        (((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ compactGrad1DMatrix m₂ h₂) *ᵥ u)⟩
      map_add' := fun u v ↦ by
        ext p; have h : (⇑(u + v) : Fin m₁ × Fin m₂ → ℝ) = ⇑u + ⇑v := rfl
        cases p <;> simp [h, Matrix.mulVec_add]
      map_smul' := fun r u ↦ by
        ext p; have h : (⇑(r • u) : Fin m₁ × Fin m₂ → ℝ) = r • ⇑u := rfl
        cases p <;> simp [h, Matrix.mulVec_smul] }
theorem compactGrad2DCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    compactGrad2DCLM m₁ m₂ h₁ h₂ = LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ ⟨Sum.elim
          ((compactGrad1DMatrix m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ u)
          (((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ compactGrad1DMatrix m₂ h₂) *ᵥ u)⟩
        map_add' := fun u v ↦ by
          ext p; have h : (⇑(u + v) : Fin m₁ × Fin m₂ → ℝ) = ⇑u + ⇑v := rfl
          cases p <;> simp [h, Matrix.mulVec_add]
        map_smul' := fun r u ↦ by
          ext p; have h : (⇑(r • u) : Fin m₁ × Fin m₂ → ℝ) = r • ⇑u := rfl
          cases p <;> simp [h, Matrix.mulVec_smul] } := by rfl
@[simp, grind =] theorem compactGrad2DCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂))
    (p : (Fin m₁ × Fin m₂) ⊕ (Fin m₁ × Fin m₂)) :
    compactGrad2DCLM m₁ m₂ h₁ h₂ u p = Sum.elim
      ((compactGrad1DMatrix m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ u)
      (((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ compactGrad1DMatrix m₂ h₂) *ᵥ u) p := by rfl

private lemma isSelfAdjoint_of_symm {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {T : DiscreteL2Space ι w →L[ℝ] DiscreteL2Space ι w}
    (hT : ∀ u i, T u i = (A *ᵥ u) i) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  rw [DiscreteL2Space.inner_eq_dotProduct, DiscreteL2Space.inner_eq_dotProduct]; congr 1
  rw [clm_coe_mulVec hT u, clm_coe_mulVec hT v, dotProduct_comm (A *ᵥ u) v,
    Matrix.dotProduct_mulVec]; conv_lhs => rw [← hA.eq]
  rw [Matrix.vecMul_transpose, dotProduct_comm (A *ᵥ v) u]
private lemma inner_sa_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsSelfAdjoint T) (x y : E) : ⟪T x, y⟫ = ⟪x, T y⟫ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) x y

/-- Matrix symmetry and operator self-adjointness for `compactOp*`. -/
theorem isSymm_compactOpXMatrix (m₁ m₂ : ℕ) : (compactOpXMatrix m₁ m₂).IsSymm :=
  (isSymm_compact1DMatrix m₁).kronecker Matrix.isSymm_one
theorem isSymm_compactOpYMatrix (m₁ m₂ : ℕ) : (compactOpYMatrix m₁ m₂).IsSymm :=
  Matrix.isSymm_one.kronecker (isSymm_compact1DMatrix m₂)
theorem isSymm_compactOpMatrix (m₁ m₂ : ℕ) : (compactOpMatrix m₁ m₂).IsSymm :=
  (isSymm_compact1DMatrix m₁).kronecker (isSymm_compact1DMatrix m₂)
theorem isSymm_compactOpXInvMatrix (m₁ m₂ : ℕ) : (compactOpXInvMatrix m₁ m₂).IsSymm :=
  (isSymm_compact1DMatrix m₁).inv.kronecker Matrix.isSymm_one
theorem isSymm_compactOpYInvMatrix (m₁ m₂ : ℕ) : (compactOpYInvMatrix m₁ m₂).IsSymm :=
  Matrix.isSymm_one.kronecker (isSymm_compact1DMatrix m₂).inv
theorem isSymm_compactOpInvMatrix (m₁ m₂ : ℕ) : (compactOpInvMatrix m₁ m₂).IsSymm :=
  (isSymm_compact1DMatrix m₁).inv.kronecker (isSymm_compact1DMatrix m₂).inv
theorem isSelfAdjoint_compactOpXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (compactOpXCLM m₁ m₂ h₁ h₂) :=
  isSelfAdjoint_of_symm (isSymm_compactOpXMatrix m₁ m₂) (compactOpXCLM_apply m₁ m₂ h₁ h₂)
theorem isSelfAdjoint_compactOpYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (compactOpYCLM m₁ m₂ h₁ h₂) :=
  isSelfAdjoint_of_symm (isSymm_compactOpYMatrix m₁ m₂) (compactOpYCLM_apply m₁ m₂ h₁ h₂)
theorem isSelfAdjoint_compactOpCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (compactOpCLM m₁ m₂ h₁ h₂) :=
  isSelfAdjoint_of_symm (isSymm_compactOpMatrix m₁ m₂) (compactOpCLM_apply m₁ m₂ h₁ h₂)
theorem isSelfAdjoint_compactOpXInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (compactOpXInvCLM m₁ m₂ h₁ h₂) :=
  isSelfAdjoint_of_symm (isSymm_compactOpXInvMatrix m₁ m₂) (compactOpXInvCLM_apply m₁ m₂ h₁ h₂)
theorem isSelfAdjoint_compactOpYInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (compactOpYInvCLM m₁ m₂ h₁ h₂) :=
  isSelfAdjoint_of_symm (isSymm_compactOpYInvMatrix m₁ m₂) (compactOpYInvCLM_apply m₁ m₂ h₁ h₂)
theorem isSelfAdjoint_compactOpInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (compactOpInvCLM m₁ m₂ h₁ h₂) :=
  isSelfAdjoint_of_symm (isSymm_compactOpInvMatrix m₁ m₂) (compactOpInvCLM_apply m₁ m₂ h₁ h₂)

private lemma mul_compact1D_inv_self (m : ℕ) : compact1DMatrix m * (compact1DMatrix m)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_compact1DMatrix m))
private lemma mul_inv_compact1D_self (m : ℕ) : (compact1DMatrix m)⁻¹ * compact1DMatrix m = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_compact1DMatrix m))
private lemma kron_mul_comm {m₁ m₂ : ℕ} {A₁ B₁ : Matrix (Fin m₁) (Fin m₁) ℝ}
    {A₂ B₂ : Matrix (Fin m₂) (Fin m₂) ℝ} (h1 : A₁ * B₁ = B₁ * A₁) (h2 : A₂ * B₂ = B₂ * A₂) :
    (A₁ ⊗ₖ A₂) * (B₁ ⊗ₖ B₂) = (B₁ ⊗ₖ B₂) * (A₁ ⊗ₖ A₂) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h1, h2]
private lemma comp_kron_eq {m₁ m₂ : ℕ} {w : ℝ} [Fact (0 < w)]
    {A₁ B₁ C₁ : Matrix (Fin m₁) (Fin m₁) ℝ} {A₂ B₂ C₂ : Matrix (Fin m₂) (Fin m₂) ℝ}
    (h1 : A₁ * B₁ = C₁) (h2 : A₂ * B₂ = C₂) (u : DiscreteL2Space (Fin m₁ × Fin m₂) w) :
    discreteL2MatrixCLM (A₁ ⊗ₖ A₂) (discreteL2MatrixCLM (B₁ ⊗ₖ B₂) u) =
      discreteL2MatrixCLM (C₁ ⊗ₖ C₂) u :=
  clm_comp_eq (by rw [← Matrix.mul_kronecker_mul, h1, h2]) u
private lemma comm_of_def_kron {m₁ m₂ : ℕ} {w : ℝ} [Fact (0 < w)]
    {A B : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ}
    {A₁ B₁ : Matrix (Fin m₁) (Fin m₁) ℝ} {A₂ B₂ : Matrix (Fin m₂) (Fin m₂) ℝ}
    {T S : DiscreteL2Space (Fin m₁ × Fin m₂) w →L[ℝ] DiscreteL2Space (Fin m₁ × Fin m₂) w}
    (hT : ∀ u p, T u p = (A *ᵥ u) p) (hS : ∀ u p, S u p = (B *ᵥ u) p)
    (hA : A = A₁ ⊗ₖ A₂) (hB : B = B₁ ⊗ₖ B₂)
    (h1 : A₁ * B₁ = B₁ * A₁) (h2 : A₂ * B₂ = B₂ * A₂)
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) w) : T (S u) = S (T u) := by
  ext i; rw [hT, hS, clm_coe_mulVec hS u, clm_coe_mulVec hT u, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hA, hB, kron_mul_comm h1 h2]

/-- Inversion, factorization, and commutativity identities among `compactOp*CLM`. -/
@[simp] theorem compactOpXCLM_compactOpXInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpXCLM m₁ m₂ h₁ h₂ (compactOpXInvCLM m₁ m₂ h₁ h₂ u) = u :=
  clm_comp_one (by simp [compactOpXMatrix_def, compactOpXInvMatrix_def,
    ← Matrix.mul_kronecker_mul, mul_compact1D_inv_self]) u
@[simp] theorem compactOpXInvCLM_compactOpXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpXInvCLM m₁ m₂ h₁ h₂ (compactOpXCLM m₁ m₂ h₁ h₂ u) = u :=
  clm_comp_one (by simp [compactOpXInvMatrix_def, compactOpXMatrix_def,
    ← Matrix.mul_kronecker_mul, mul_inv_compact1D_self]) u
@[simp] theorem compactOpYCLM_compactOpYInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpYCLM m₁ m₂ h₁ h₂ (compactOpYInvCLM m₁ m₂ h₁ h₂ u) = u :=
  clm_comp_one (by simp [compactOpYMatrix_def, compactOpYInvMatrix_def,
    ← Matrix.mul_kronecker_mul, mul_compact1D_inv_self]) u
@[simp] theorem compactOpYInvCLM_compactOpYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpYInvCLM m₁ m₂ h₁ h₂ (compactOpYCLM m₁ m₂ h₁ h₂ u) = u :=
  clm_comp_one (by simp [compactOpYInvMatrix_def, compactOpYMatrix_def,
    ← Matrix.mul_kronecker_mul, mul_inv_compact1D_self]) u
@[simp] theorem compactOpCLM_compactOpInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpCLM m₁ m₂ h₁ h₂ (compactOpInvCLM m₁ m₂ h₁ h₂ u) = u :=
  clm_comp_one (by simp [compactOpMatrix_def, compactOpInvMatrix_def,
    ← Matrix.mul_kronecker_mul, mul_compact1D_inv_self]) u
@[simp] theorem compactOpInvCLM_compactOpCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpInvCLM m₁ m₂ h₁ h₂ (compactOpCLM m₁ m₂ h₁ h₂ u) = u :=
  clm_comp_one (by simp [compactOpInvMatrix_def, compactOpMatrix_def,
    ← Matrix.mul_kronecker_mul, mul_inv_compact1D_self]) u
theorem compactOpXCLM_compactOpYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpXCLM m₁ m₂ h₁ h₂ (compactOpYCLM m₁ m₂ h₁ h₂ u) = compactOpCLM m₁ m₂ h₁ h₂ u :=
  comp_kron_eq (Matrix.mul_one _) (Matrix.one_mul _) u
theorem compactOpYCLM_compactOpXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpYCLM m₁ m₂ h₁ h₂ (compactOpXCLM m₁ m₂ h₁ h₂ u) = compactOpCLM m₁ m₂ h₁ h₂ u :=
  comp_kron_eq (Matrix.one_mul _) (Matrix.mul_one _) u
theorem compactOpXInvCLM_compactOpYInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpXInvCLM m₁ m₂ h₁ h₂ (compactOpYInvCLM m₁ m₂ h₁ h₂ u) =
      compactOpInvCLM m₁ m₂ h₁ h₂ u := comp_kron_eq (Matrix.mul_one _) (Matrix.one_mul _) u
theorem compactOpYInvCLM_compactOpXInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpYInvCLM m₁ m₂ h₁ h₂ (compactOpXInvCLM m₁ m₂ h₁ h₂ u) =
      compactOpInvCLM m₁ m₂ h₁ h₂ u := comp_kron_eq (Matrix.one_mul _) (Matrix.mul_one _) u
@[simp] theorem compactOpCLM_compactOpXInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpCLM m₁ m₂ h₁ h₂ (compactOpXInvCLM m₁ m₂ h₁ h₂ u) = compactOpYCLM m₁ m₂ h₁ h₂ u := by
  rw [← compactOpYCLM_compactOpXCLM, compactOpXCLM_compactOpXInvCLM]
@[simp] theorem compactOpCLM_compactOpYInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpCLM m₁ m₂ h₁ h₂ (compactOpYInvCLM m₁ m₂ h₁ h₂ u) = compactOpXCLM m₁ m₂ h₁ h₂ u := by
  rw [← compactOpXCLM_compactOpYCLM, compactOpYCLM_compactOpYInvCLM]
theorem compactOpXCLM_compactOpYInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpXCLM m₁ m₂ h₁ h₂ (compactOpYInvCLM m₁ m₂ h₁ h₂ u) =
      compactOpYInvCLM m₁ m₂ h₁ h₂ (compactOpXCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpXCLM_apply m₁ m₂ h₁ h₂) (compactOpYInvCLM_apply m₁ m₂ h₁ h₂)
    (compactOpXMatrix_def m₁ m₂) (compactOpYInvMatrix_def m₁ m₂) (by simp) (by simp) u
theorem compactOpYCLM_compactOpXInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpYCLM m₁ m₂ h₁ h₂ (compactOpXInvCLM m₁ m₂ h₁ h₂ u) =
      compactOpXInvCLM m₁ m₂ h₁ h₂ (compactOpYCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpYCLM_apply m₁ m₂ h₁ h₂) (compactOpXInvCLM_apply m₁ m₂ h₁ h₂)
    (compactOpYMatrix_def m₁ m₂) (compactOpXInvMatrix_def m₁ m₂) (by simp) (by simp) u

/-- Commutativity of `compact1DMatrix` and `(compact1DMatrix)⁻¹` with `dirichletLaplacian1D`. -/
theorem compact1DMatrix_mul_dirichletLaplacian1D (m : ℕ) (h : ℝ) :
    compact1DMatrix m * Matrix.dirichletLaplacian1D m h =
      Matrix.dirichletLaplacian1D m h * compact1DMatrix m := by
  rw [compact1DMatrix_eq_dstOneMatrix_mul_diagonal,
    Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, dstOne_diag_dstOne_mul,
    dstOne_diag_dstOne_mul]; congr 2; ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
theorem compact1DMatrix_inv_mul_dirichletLaplacian1D (m : ℕ) (h : ℝ) :
    (compact1DMatrix m)⁻¹ * Matrix.dirichletLaplacian1D m h =
      Matrix.dirichletLaplacian1D m h * (compact1DMatrix m)⁻¹ := by
  rw [compact1DMatrix_inv_eq_dstOneMatrix_mul_diagonal,
    Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, dstOne_diag_dstOne_mul,
    dstOne_diag_dstOne_mul]; congr 2; ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]

/-- Mutual commutativity of compact operators and finite-difference Laplacians. -/
theorem compactOpXCLM_negSecondDiffXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpXCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ u) =
      negSecondDiffXCLM m₁ m₂ h₁ h₂ (compactOpXCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpXCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂)
    (compactOpXMatrix_def m₁ m₂) (negSecondDiffXMatrix_def m₁ m₂ h₁)
    (compact1DMatrix_mul_dirichletLaplacian1D m₁ h₁) (by simp) u
theorem compactOpXCLM_negSecondDiffYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpXCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ u) =
      negSecondDiffYCLM m₁ m₂ h₁ h₂ (compactOpXCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpXCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂)
    (compactOpXMatrix_def m₁ m₂) (negSecondDiffYMatrix_def m₁ m₂ h₂) (by simp) (by simp) u
theorem compactOpYCLM_negSecondDiffXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpYCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ u) =
      negSecondDiffXCLM m₁ m₂ h₁ h₂ (compactOpYCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpYCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂)
    (compactOpYMatrix_def m₁ m₂) (negSecondDiffXMatrix_def m₁ m₂ h₁) (by simp) (by simp) u
theorem compactOpYCLM_negSecondDiffYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpYCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ u) =
      negSecondDiffYCLM m₁ m₂ h₁ h₂ (compactOpYCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpYCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂)
    (compactOpYMatrix_def m₁ m₂) (negSecondDiffYMatrix_def m₁ m₂ h₂)
    (by simp) (compact1DMatrix_mul_dirichletLaplacian1D m₂ h₂) u
theorem compactOpCLM_mixedSecondDiffCLM_comm (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ u) =
      mixedSecondDiffCLM m₁ m₂ h₁ h₂ (compactOpCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpCLM_apply m₁ m₂ h₁ h₂) (mixedSecondDiffCLM_apply m₁ m₂ h₁ h₂)
    (compactOpMatrix_def m₁ m₂) (mixedSecondDiffMatrix_def m₁ m₂ h₁ h₂)
    (compact1DMatrix_mul_dirichletLaplacian1D m₁ h₁)
    (compact1DMatrix_mul_dirichletLaplacian1D m₂ h₂) u
theorem compactOpXInvCLM_negSecondDiffXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpXInvCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ u) =
      negSecondDiffXCLM m₁ m₂ h₁ h₂ (compactOpXInvCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpXInvCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂)
    (compactOpXInvMatrix_def m₁ m₂) (negSecondDiffXMatrix_def m₁ m₂ h₁)
    (compact1DMatrix_inv_mul_dirichletLaplacian1D m₁ h₁) (by simp) u
theorem compactOpXInvCLM_negSecondDiffYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpXInvCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ u) =
      negSecondDiffYCLM m₁ m₂ h₁ h₂ (compactOpXInvCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpXInvCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂)
    (compactOpXInvMatrix_def m₁ m₂) (negSecondDiffYMatrix_def m₁ m₂ h₂) (by simp) (by simp) u
theorem compactOpYInvCLM_negSecondDiffXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpYInvCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ u) =
      negSecondDiffXCLM m₁ m₂ h₁ h₂ (compactOpYInvCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpYInvCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂)
    (compactOpYInvMatrix_def m₁ m₂) (negSecondDiffXMatrix_def m₁ m₂ h₁) (by simp) (by simp) u
theorem compactOpYInvCLM_negSecondDiffYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpYInvCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ u) =
      negSecondDiffYCLM m₁ m₂ h₁ h₂ (compactOpYInvCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpYInvCLM_apply m₁ m₂ h₁ h₂) (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂)
    (compactOpYInvMatrix_def m₁ m₂) (negSecondDiffYMatrix_def m₁ m₂ h₂)
    (by simp) (compact1DMatrix_inv_mul_dirichletLaplacian1D m₂ h₂) u
theorem compactOpInvCLM_mixedSecondDiffCLM_comm (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ u) =
      mixedSecondDiffCLM m₁ m₂ h₁ h₂ (compactOpInvCLM m₁ m₂ h₁ h₂ u) :=
  comm_of_def_kron (compactOpInvCLM_apply m₁ m₂ h₁ h₂) (mixedSecondDiffCLM_apply m₁ m₂ h₁ h₂)
    (compactOpInvMatrix_def m₁ m₂) (mixedSecondDiffMatrix_def m₁ m₂ h₁ h₂)
    (compact1DMatrix_inv_mul_dirichletLaplacian1D m₁ h₁)
    (compact1DMatrix_inv_mul_dirichletLaplacian1D m₂ h₂) u

/-- Self-adjointness of `compactLaplacianCLM`. -/
theorem isSelfAdjoint_compactLaplacianCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (compactLaplacianCLM m₁ m₂ h₁ h₂) := by
  have sa_comp : ∀ {A B : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
        DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)},
      IsSelfAdjoint A → IsSelfAdjoint B → (∀ u, A (B u) = B (A u)) → IsSelfAdjoint (A ∘L B) :=
    fun hA hB hAB ↦ by
      rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hB, ContinuousLinearMap.isSelfAdjoint_iff'.mp hA]
      exact ContinuousLinearMap.ext fun u ↦ (hAB u).symm
  rw [compactLaplacianCLM_def]
  exact (sa_comp (isSelfAdjoint_compactOpXInvCLM m₁ m₂ h₁ h₂)
      (isSelfAdjoint_negSecondDiffXCLM m₁ m₂ h₁ h₂)
      (compactOpXInvCLM_negSecondDiffXCLM m₁ m₂ h₁ h₂)).add
    (sa_comp (isSelfAdjoint_compactOpYInvCLM m₁ m₂ h₁ h₂)
      (isSelfAdjoint_negSecondDiffYCLM m₁ m₂ h₁ h₂)
      (compactOpYInvCLM_negSecondDiffYCLM m₁ m₂ h₁ h₂))

private lemma dotProduct_kron_left {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) ℝ)
    (u : Fin m₁ × Fin m₂ → ℝ) :
    dotProduct u ((A ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ u) =
      ∑ i₂ : Fin m₂, dotProduct (fun i₁ ↦ u (i₁, i₂)) (A *ᵥ fun i₁ ↦ u (i₁, i₂)) := by
  rw [← Matrix.kroneckerSum_zero_right, Matrix.dotProduct_kroneckerSum_mulVec]; simp
private lemma dotProduct_kron_right {m₁ m₂ : ℕ} (B : Matrix (Fin m₂) (Fin m₂) ℝ)
    (u : Fin m₁ × Fin m₂ → ℝ) :
    dotProduct u (((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ B) *ᵥ u) =
      ∑ i₁ : Fin m₁, dotProduct (fun i₂ ↦ u (i₁, i₂)) (B *ᵥ fun i₂ ↦ u (i₁, i₂)) := by
  simpa only [star_trivial] using Matrix.star_dotProduct_one_kronecker_mulVec B u
private lemma dstOne_diag_one (m : ℕ) : (1 : Matrix (Fin m) (Fin m) ℝ) =
    Matrix.dstOneMatrix m * Matrix.diagonal (fun _ ↦ 1) * Matrix.dstOneMatrix m := by
  rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
private lemma inner_dstOne_2d_bounds {m₁ m₂ : ℕ} {h₁ h₂ : ℝ} [Fact (0 < h₁ * h₂)]
    {d₁ : Fin m₁ → ℝ} {d₂ : Fin m₂ → ℝ}
    {T : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
      DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)}
    (hT : ∀ u p, T u p = (((Matrix.dstOneMatrix m₁ * Matrix.diagonal d₁ *
        Matrix.dstOneMatrix m₁) ⊗ₖ
      (Matrix.dstOneMatrix m₂ * Matrix.diagonal d₂ * Matrix.dstOneMatrix m₂)) *ᵥ u) p)
    {c₁ c₂ : ℝ} (hc : ∀ p : Fin m₁ × Fin m₂, c₁ ≤ d₁ p.1 * d₂ p.2 ∧ d₁ p.1 * d₂ p.2 ≤ c₂)
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    c₁ * ‖u‖ ^ 2 ≤ ⟪T u, u⟫ ∧ ⟪T u, u⟫ ≤ c₂ * ‖u‖ ^ 2 := by
  have hw : (0 : ℝ) < h₁ * h₂ := Fact.out
  let Q := Matrix.dstOneMatrix m₁ ⊗ₖ Matrix.dstOneMatrix m₂
  have hdiag : Matrix.diagonal d₁ ⊗ₖ Matrix.diagonal d₂ =
      Matrix.diagonal (fun p : Fin m₁ × Fin m₂ ↦ d₁ p.1 * d₂ p.2) := by
    ext p q; by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp [Matrix.diagonal_apply, Prod.ext_iff, h1, h2]
  have hM : (Matrix.dstOneMatrix m₁ * Matrix.diagonal d₁ * Matrix.dstOneMatrix m₁) ⊗ₖ
      (Matrix.dstOneMatrix m₂ * Matrix.diagonal d₂ * Matrix.dstOneMatrix m₂) =
      Q * Matrix.diagonal (fun p : Fin m₁ × Fin m₂ ↦ d₁ p.1 * d₂ p.2) * Q := by
    rw [← hdiag, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [DiscreteL2Space.inner_eq_dotProduct, DiscreteL2Space.norm_sq_eq_sum,
    show (∑ p : Fin m₁ × Fin m₂, u p ^ 2) = dotProduct u u by simp [dotProduct, sq],
    dotProduct_comm (⇑(T u)) (⇑u), clm_coe_mulVec hT u, hM]
  have hb := dotProduct_invol_diag_bounds
    ((Matrix.isSymm_dstOneMatrix m₁).kronecker (Matrix.isSymm_dstOneMatrix m₂))
    (by rw [← Matrix.mul_kronecker_mul, Matrix.dstOneMatrix_mul_self,
      Matrix.dstOneMatrix_mul_self, Matrix.one_kronecker_one]) hc (u : Fin m₁ × Fin m₂ → ℝ)
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hb.1 hw.le],
    by linarith [mul_le_mul_of_nonneg_left hb.2 hw.le]⟩
private lemma inv_bounds_of_eigs {a : ℝ} (hlo : 2 / 3 < a) (hhi : a < 1) : 1 ≤ a⁻¹ ∧ a⁻¹ ≤ 3 / 2 :=
  ⟨(one_le_inv₀ (by linarith)).mpr hhi.le, by rw [← one_div, div_le_iff₀ (by linarith)]; linarith⟩

/-- Coercivity and upper bounds for `compactOp*CLM` and their inverses. -/
theorem inner_compactOpXCLM_bounds (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    (2 / 3 : ℝ) * ‖u‖ ^ 2 ≤ ⟪compactOpXCLM m₁ m₂ h₁ h₂ u, u⟫ ∧
      ⟪compactOpXCLM m₁ m₂ h₁ h₂ u, u⟫ ≤ ‖u‖ ^ 2 := by
  simpa only [one_mul] using inner_dstOne_2d_bounds (T := compactOpXCLM m₁ m₂ h₁ h₂)
    (fun v p ↦ by rw [compactOpXCLM_apply, compactOpXMatrix_def,
      compact1DMatrix_eq_dstOneMatrix_mul_diagonal, ← dstOne_diag_one m₂])
    (c₁ := 2 / 3) (c₂ := 1) (fun p ↦ by
      have := compact1DEig_bounds m₁ p.1; exact ⟨by linarith, by linarith⟩) u
theorem inner_compactOpYCLM_bounds (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    (2 / 3 : ℝ) * ‖u‖ ^ 2 ≤ ⟪compactOpYCLM m₁ m₂ h₁ h₂ u, u⟫ ∧
      ⟪compactOpYCLM m₁ m₂ h₁ h₂ u, u⟫ ≤ ‖u‖ ^ 2 := by
  simpa only [one_mul] using inner_dstOne_2d_bounds (T := compactOpYCLM m₁ m₂ h₁ h₂)
    (fun v p ↦ by rw [compactOpYCLM_apply, compactOpYMatrix_def,
      compact1DMatrix_eq_dstOneMatrix_mul_diagonal, ← dstOne_diag_one m₁])
    (c₁ := 2 / 3) (c₂ := 1) (fun p ↦ by
      have := compact1DEig_bounds m₂ p.2; exact ⟨by linarith, by linarith⟩) u
theorem inner_compactOpCLM_bounds (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    (4 / 9 : ℝ) * ‖u‖ ^ 2 ≤ ⟪compactOpCLM m₁ m₂ h₁ h₂ u, u⟫ ∧
      ⟪compactOpCLM m₁ m₂ h₁ h₂ u, u⟫ ≤ ‖u‖ ^ 2 := by
  simpa only [one_mul] using inner_dstOne_2d_bounds (T := compactOpCLM m₁ m₂ h₁ h₂)
    (fun v p ↦ by rw [compactOpCLM_apply, compactOpMatrix_def,
      compact1DMatrix_eq_dstOneMatrix_mul_diagonal m₁,
      compact1DMatrix_eq_dstOneMatrix_mul_diagonal m₂])
    (c₁ := 4 / 9) (c₂ := 1) (fun p ↦ by
      have ha := compact1DEig_bounds m₁ p.1; have hb := compact1DEig_bounds m₂ p.2
      exact ⟨by nlinarith, by nlinarith⟩) u
theorem inner_compactOpXInvCLM_bounds (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖u‖ ^ 2 ≤ ⟪compactOpXInvCLM m₁ m₂ h₁ h₂ u, u⟫ ∧
      ⟪compactOpXInvCLM m₁ m₂ h₁ h₂ u, u⟫ ≤ (3 / 2 : ℝ) * ‖u‖ ^ 2 := by
  simpa only [one_mul] using inner_dstOne_2d_bounds (T := compactOpXInvCLM m₁ m₂ h₁ h₂)
    (fun v p ↦ by rw [compactOpXInvCLM_apply, compactOpXInvMatrix_def,
      compact1DMatrix_inv_eq_dstOneMatrix_mul_diagonal, ← dstOne_diag_one m₂])
    (c₁ := 1) (c₂ := 3 / 2) (fun p ↦ by
      simpa using inv_bounds_of_eigs (compact1DEig_bounds m₁ p.1).1 (compact1DEig_bounds m₁ p.1).2)
    u
theorem inner_compactOpYInvCLM_bounds (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖u‖ ^ 2 ≤ ⟪compactOpYInvCLM m₁ m₂ h₁ h₂ u, u⟫ ∧
      ⟪compactOpYInvCLM m₁ m₂ h₁ h₂ u, u⟫ ≤ (3 / 2 : ℝ) * ‖u‖ ^ 2 := by
  simpa only [one_mul] using inner_dstOne_2d_bounds (T := compactOpYInvCLM m₁ m₂ h₁ h₂)
    (fun v p ↦ by rw [compactOpYInvCLM_apply, compactOpYInvMatrix_def,
      compact1DMatrix_inv_eq_dstOneMatrix_mul_diagonal, ← dstOne_diag_one m₁])
    (c₁ := 1) (c₂ := 3 / 2) (fun p ↦ by
      simpa using inv_bounds_of_eigs (compact1DEig_bounds m₂ p.2).1 (compact1DEig_bounds m₂ p.2).2)
    u
theorem inner_compactOpInvCLM_bounds (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖u‖ ^ 2 ≤ ⟪compactOpInvCLM m₁ m₂ h₁ h₂ u, u⟫ ∧
      ⟪compactOpInvCLM m₁ m₂ h₁ h₂ u, u⟫ ≤ (9 / 4 : ℝ) * ‖u‖ ^ 2 := by
  simpa only [one_mul] using inner_dstOne_2d_bounds (T := compactOpInvCLM m₁ m₂ h₁ h₂)
    (fun v p ↦ by rw [compactOpInvCLM_apply, compactOpInvMatrix_def,
      compact1DMatrix_inv_eq_dstOneMatrix_mul_diagonal m₁,
      compact1DMatrix_inv_eq_dstOneMatrix_mul_diagonal m₂])
    (c₁ := 1) (c₂ := 9 / 4) (fun p ↦ by
      have ha := inv_bounds_of_eigs (compact1DEig_bounds m₁ p.1).1 (compact1DEig_bounds m₁ p.1).2
      have hb := inv_bounds_of_eigs (compact1DEig_bounds m₂ p.2).1 (compact1DEig_bounds m₂ p.2).2
      exact ⟨one_le_mul_of_one_le_of_one_le ha.1 hb.1, by nlinarith⟩) u

private lemma isStrictlyPositive_of_coercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hsa : IsSelfAdjoint T)
    {c : ℝ} (hc : 0 < c) (hlb : ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪T u, u⟫) : IsStrictlyPositive T :=
  ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨hsa, c, hc, fun u ↦ by simpa only [RCLike.re_to_real, real_inner_comm] using hlb u⟩

/-- Strict positivity of `compactOpXCLM`, `compactOpYCLM`, `compactOpCLM`, and their inverses
(Remark L871–873). -/
theorem isStrictlyPositive_compactOpXCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsStrictlyPositive (compactOpXCLM m₁ m₂ h₁ h₂) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_compactOpXCLM m₁ m₂ h₁ h₂) (by norm_num)
    fun u ↦ (inner_compactOpXCLM_bounds m₁ m₂ h₁ h₂ u).1
theorem isStrictlyPositive_compactOpYCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsStrictlyPositive (compactOpYCLM m₁ m₂ h₁ h₂) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_compactOpYCLM m₁ m₂ h₁ h₂) (by norm_num)
    fun u ↦ (inner_compactOpYCLM_bounds m₁ m₂ h₁ h₂ u).1
theorem isStrictlyPositive_compactOpCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsStrictlyPositive (compactOpCLM m₁ m₂ h₁ h₂) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_compactOpCLM m₁ m₂ h₁ h₂) (by norm_num)
    fun u ↦ (inner_compactOpCLM_bounds m₁ m₂ h₁ h₂ u).1
theorem isStrictlyPositive_compactOpXInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsStrictlyPositive (compactOpXInvCLM m₁ m₂ h₁ h₂) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_compactOpXInvCLM m₁ m₂ h₁ h₂) zero_lt_one
    fun u ↦ by simpa only [one_mul] using (inner_compactOpXInvCLM_bounds m₁ m₂ h₁ h₂ u).1
theorem isStrictlyPositive_compactOpYInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsStrictlyPositive (compactOpYInvCLM m₁ m₂ h₁ h₂) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_compactOpYInvCLM m₁ m₂ h₁ h₂) zero_lt_one
    fun u ↦ by simpa only [one_mul] using (inner_compactOpYInvCLM_bounds m₁ m₂ h₁ h₂ u).1
theorem isStrictlyPositive_compactOpInvCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsStrictlyPositive (compactOpInvCLM m₁ m₂ h₁ h₂) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_compactOpInvCLM m₁ m₂ h₁ h₂) zero_lt_one
    fun u ↦ by simpa only [one_mul] using (inner_compactOpInvCLM_bounds m₁ m₂ h₁ h₂ u).1

private lemma norm_le_of_sa_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hsa : IsSelfAdjoint T)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hbd : ∀ u : E, c₁ * ‖u‖ ^ 2 ≤ ⟪T u, u⟫ ∧ ⟪T u, u⟫ ≤ c₂ * ‖u‖ ^ 2) (u : E) :
    ‖T u‖ ≤ c₂ * ‖u‖ := by
  by_cases hTu : T u = 0
  · rw [hTu, norm_zero]; positivity
  · have htu : ⟪T (T u), u⟫ = ‖T u‖ ^ 2 :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) (T u) u).trans
        (real_inner_self_eq_norm_sq _)
    have hT0 : 0 ≤ ⟪T (u - (1 / c₂) • T u), u - (1 / c₂) • T u⟫ :=
      (mul_nonneg hc₁ (sq_nonneg _)).trans (hbd _).1
    have heq1 : ⟪T (u - (1 / c₂) • T u), u - (1 / c₂) • T u⟫ =
        ⟪T u, u⟫ - 2 * (1 / c₂) * ‖T u‖ ^ 2 + (1 / c₂) ^ 2 * ⟪T (T u), T u⟫ := by
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]; rw [htu]; ring
    rw [heq1] at hT0
    have hmul : (1 / c₂) ^ 2 * ⟪T (T u), T u⟫ ≤ (1 / c₂) * ‖T u‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hbd (T u)).2 (by positivity)).trans_eq (by field_simp [hc₂.ne'])
    have hcs2 := real_inner_le_norm (T u) u; have hpos_Tu : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
    exact (mul_le_mul_of_nonneg_left (by nlinarith : (1 / c₂) * ‖T u‖ ≤ ‖u‖) hc₂.le).trans_eq'
      (by field_simp [hc₂.ne'])

/-- Operator norm bounds for `compactOp*CLM` and their inverses. -/
theorem norm_compactOpXCLM_le (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : ‖compactOpXCLM m₁ m₂ h₁ h₂ u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_sa_bounds (isSelfAdjoint_compactOpXCLM m₁ m₂ h₁ h₂) (by norm_num)
    zero_lt_one (c₁ := 2 / 3) (c₂ := 1)
    (fun v ↦ by simpa only [one_mul] using inner_compactOpXCLM_bounds m₁ m₂ h₁ h₂ v) u
theorem norm_compactOpYCLM_le (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : ‖compactOpYCLM m₁ m₂ h₁ h₂ u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_sa_bounds (isSelfAdjoint_compactOpYCLM m₁ m₂ h₁ h₂) (by norm_num)
    zero_lt_one (c₁ := 2 / 3) (c₂ := 1)
    (fun v ↦ by simpa only [one_mul] using inner_compactOpYCLM_bounds m₁ m₂ h₁ h₂ v) u
theorem norm_compactOpCLM_le (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) : ‖compactOpCLM m₁ m₂ h₁ h₂ u‖ ≤ ‖u‖ :=
  compactOpXCLM_compactOpYCLM m₁ m₂ h₁ h₂ u ▸
    (norm_compactOpXCLM_le m₁ m₂ h₁ h₂ _).trans (norm_compactOpYCLM_le m₁ m₂ h₁ h₂ u)
theorem norm_compactOpXInvCLM_le (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖compactOpXInvCLM m₁ m₂ h₁ h₂ u‖ ≤ (3 / 2 : ℝ) * ‖u‖ :=
  norm_le_of_sa_bounds (isSelfAdjoint_compactOpXInvCLM m₁ m₂ h₁ h₂) zero_le_one (by norm_num)
    (c₁ := 1) (c₂ := 3 / 2)
    (fun v ↦ by simpa only [one_mul] using inner_compactOpXInvCLM_bounds m₁ m₂ h₁ h₂ v) u
theorem norm_compactOpYInvCLM_le (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖compactOpYInvCLM m₁ m₂ h₁ h₂ u‖ ≤ (3 / 2 : ℝ) * ‖u‖ :=
  norm_le_of_sa_bounds (isSelfAdjoint_compactOpYInvCLM m₁ m₂ h₁ h₂) zero_le_one (by norm_num)
    (c₁ := 1) (c₂ := 3 / 2)
    (fun v ↦ by simpa only [one_mul] using inner_compactOpYInvCLM_bounds m₁ m₂ h₁ h₂ v) u
theorem norm_compactOpInvCLM_le (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖compactOpInvCLM m₁ m₂ h₁ h₂ u‖ ≤ (9 / 4 : ℝ) * ‖u‖ :=
  compactOpXInvCLM_compactOpYInvCLM m₁ m₂ h₁ h₂ u ▸ (norm_compactOpXInvCLM_le m₁ m₂ h₁ h₂ _).trans
    ((mul_le_mul_of_nonneg_left (norm_compactOpYInvCLM_le m₁ m₂ h₁ h₂ u) (by norm_num)).trans_eq
      (by ring))

/-- Green's identity `⟪compactLaplacianCLM u, v⟫ = ⟪compactGrad2DCLM u, compactGrad2DCLM v⟫`. -/
theorem inner_compactLaplacianCLM_eq_inner_compactGrad (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    [Fact (0 < h₁ * h₂)] (u v : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ⟪compactLaplacianCLM m₁ m₂ h₁ h₂ u, v⟫ =
      ⟪compactGrad2DCLM m₁ m₂ h₁ h₂ u, compactGrad2DCLM m₁ m₂ h₁ h₂ v⟫ := by
  rw [DiscreteL2Space.inner_eq_sum, DiscreteL2Space.inner_eq_sum]; congr 1
  have hsym_sq : ∀ (G : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ)
      (x y : Fin m₁ × Fin m₂ → ℝ), G.IsSymm →
      dotProduct (G *ᵥ x) (G *ᵥ y) = dotProduct ((G * G) *ᵥ x) y := fun G x y hG ↦ by
    rw [Matrix.dotProduct_mulVec]; nth_rw 2 [← hG.eq]
    rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  have hL : (∑ p : Fin m₁ × Fin m₂, compactLaplacianCLM m₁ m₂ h₁ h₂ u p * v p) =
      dotProduct ((compactOpXInvMatrix m₁ m₂ * negSecondDiffXMatrix m₁ m₂ h₁) *ᵥ u) v +
        dotProduct ((compactOpYInvMatrix m₁ m₂ * negSecondDiffYMatrix m₁ m₂ h₂) *ᵥ u) v := by
    rw [← add_dotProduct, ← Matrix.add_mulVec, ← compactLaplacianMatrix_def]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [compactLaplacianCLM_apply_eq_matrix]
  rw [hL, Fintype.sum_sum_type]; congr 1
  · symm; change dotProduct ((compactGrad1DMatrix m₁ h₁ ⊗ₖ 1) *ᵥ ⇑u)
      ((compactGrad1DMatrix m₁ h₁ ⊗ₖ 1) *ᵥ ⇑v) = _
    rw [hsym_sq _ (⇑u) (⇑v) ((isSymm_compactGrad1DMatrix m₁ h₁).kronecker Matrix.isSymm_one),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, compactGrad1DMatrix_mul_self,
      compactOpXInvMatrix_def, negSecondDiffXMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · symm; change dotProduct ((1 ⊗ₖ compactGrad1DMatrix m₂ h₂) *ᵥ ⇑u)
      ((1 ⊗ₖ compactGrad1DMatrix m₂ h₂) *ᵥ ⇑v) = _
    rw [hsym_sq _ (⇑u) (⇑v) (Matrix.isSymm_one.kronecker (isSymm_compactGrad1DMatrix m₂ h₂)),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, compactGrad1DMatrix_mul_self,
      compactOpYInvMatrix_def, negSecondDiffYMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma dotProduct_inv_dirichletLaplacian1D_bounds (m : ℕ) (h : ℝ) (x : Fin m → ℝ) :
    dotProduct x (Matrix.dirichletLaplacian1D m h *ᵥ x) ≤
      dotProduct x (((compact1DMatrix m)⁻¹ * Matrix.dirichletLaplacian1D m h) *ᵥ x) ∧
    dotProduct x (((compact1DMatrix m)⁻¹ * Matrix.dirichletLaplacian1D m h) *ᵥ x) ≤
      (3 / 2 : ℝ) * dotProduct x (Matrix.dirichletLaplacian1D m h *ᵥ x) := by
  have h1 := Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal m h
  have h2 : (compact1DMatrix m)⁻¹ * Matrix.dirichletLaplacian1D m h = Matrix.dstOneMatrix m *
      Matrix.diagonal (fun k ↦ (1 - Matrix.poissonTridiagEig m k / 12)⁻¹ *
        ((1 / h ^ 2) * Matrix.poissonTridiagEig m k)) * Matrix.dstOneMatrix m := by
    rw [compact1DMatrix_inv_eq_dstOneMatrix_mul_diagonal, h1, dstOne_diag_dstOne_mul]
  obtain ⟨hq1, _⟩ := quad_conj_invol (Matrix.isSymm_dstOneMatrix m)
    (Matrix.dstOneMatrix_mul_self m) (fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig m k) x
  obtain ⟨hq2, _⟩ := quad_conj_invol (Matrix.isSymm_dstOneMatrix m)
    (Matrix.dstOneMatrix_mul_self m) (fun k ↦ (1 - Matrix.poissonTridiagEig m k / 12)⁻¹ *
      ((1 / h ^ 2) * Matrix.poissonTridiagEig m k)) x
  rw [h2, hq2, h1, hq1]; conv_rhs => rw [Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun k _ ↦ ?_
  · have hb := inv_bounds_of_eigs (compact1DEig_bounds m k).1 (compact1DEig_bounds m k).2
    have hlam : 0 ≤ (1 / h ^ 2) * Matrix.poissonTridiagEig m k :=
      mul_nonneg (by positivity) (Matrix.poissonTridiagEig_pos m k).le
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hlam hb.1) (sq_nonneg _)
  · have hb := inv_bounds_of_eigs (compact1DEig_bounds m k).1 (compact1DEig_bounds m k).2
    have hlam : 0 ≤ (1 / h ^ 2) * Matrix.poissonTridiagEig m k :=
      mul_nonneg (by positivity) (Matrix.poissonTridiagEig_pos m k).le
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb.2 hlam) (sq_nonneg _)

private lemma inner_compactLaplacian_vs_dirichlet (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ⟪dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ u, u⟫ ≤ ⟪compactLaplacianCLM m₁ m₂ h₁ h₂ u, u⟫ ∧
    ⟪compactLaplacianCLM m₁ m₂ h₁ h₂ u, u⟫ ≤
      (3 / 2 : ℝ) * ⟪dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ u, u⟫ := by
  have hw : (0 : ℝ) ≤ h₁ * h₂ := (Fact.out : 0 < h₁ * h₂).le
  have hks : ∀ {A : Matrix (Fin m₁) (Fin m₁) ℝ} {B : Matrix (Fin m₂) (Fin m₂) ℝ}
      {T : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
        DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)},
      (∀ v p, T v p = ((A ⊗ₖ 1 + 1 ⊗ₖ B) *ᵥ v) p) →
      ⟪T u, u⟫ = (h₁ * h₂) * ((∑ i₂ : Fin m₂, dotProduct (fun i₁ ↦ u (i₁, i₂))
        (A *ᵥ fun i₁ ↦ u (i₁, i₂))) +
        (∑ i₁ : Fin m₁, dotProduct (fun i₂ ↦ u (i₁, i₂)) (B *ᵥ fun i₂ ↦ u (i₁, i₂)))) := by
    intro A B T hT; rw [DiscreteL2Space.inner_eq_dotProduct, clm_coe_mulVec hT u,
      dotProduct_comm _ (⇑u), Matrix.add_mulVec, dotProduct_add,
      dotProduct_kron_left, dotProduct_kron_right]
  have hd := hks (T := dirichletLaplacian2DCLM m₁ m₂ h₁ h₂) (fun v p ↦ by
    rw [dirichletLaplacian2DCLM_apply, dirichletLaplacian2DMatrix_def, Matrix.kroneckerSum_def])
  have hc := hks (T := compactLaplacianCLM m₁ m₂ h₁ h₂) (fun v p ↦ by
    rw [compactLaplacianCLM_apply_eq_matrix, compactLaplacianMatrix_def, compactOpXInvMatrix_def,
      negSecondDiffXMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      compactOpYInvMatrix_def, negSecondDiffYMatrix_def, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one])
  rw [hd, hc, mul_left_comm (3 / 2 : ℝ)]
  refine ⟨mul_le_mul_of_nonneg_left (add_le_add
      (Finset.sum_le_sum fun _ _ ↦ (dotProduct_inv_dirichletLaplacian1D_bounds m₁ h₁ _).1)
      (Finset.sum_le_sum fun _ _ ↦ (dotProduct_inv_dirichletLaplacian1D_bounds m₂ h₂ _).1)) hw,
    mul_le_mul_of_nonneg_left (le_trans (add_le_add
      (Finset.sum_le_sum fun _ _ ↦ (dotProduct_inv_dirichletLaplacian1D_bounds m₁ h₁ _).2)
      (Finset.sum_le_sum fun _ _ ↦ (dotProduct_inv_dirichletLaplacian1D_bounds m₂ h₂ _).2))
      (by rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add])) hw⟩

/-- Exact `H¹` norm equivalence `‖discreteGrad2DCLM u‖ ≤ ‖compactGrad2DCLM u‖ ≤
√(3 / 2) * ‖discreteGrad2DCLM u‖`. -/
theorem norm_discreteGrad2DCLM_le_compactGrad2DCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ u‖ ≤ ‖compactGrad2DCLM m₁ m₂ h₁ h₂ u‖ := by
  have hsq : ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ u‖ ^ 2 ≤ ‖compactGrad2DCLM m₁ m₂ h₁ h₂ u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← inner_dirichletLaplacian2DCLM_eq_inner_grad,
      ← inner_compactLaplacianCLM_eq_inner_compactGrad]
    exact (inner_compactLaplacian_vs_dirichlet m₁ m₂ h₁ h₂ u).1
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg _)))
theorem norm_compactGrad2DCLM_le (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖compactGrad2DCLM m₁ m₂ h₁ h₂ u‖ ≤ Real.sqrt (3 / 2) * ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ u‖ := by
  have hsq : ‖compactGrad2DCLM m₁ m₂ h₁ h₂ u‖ ^ 2 ≤
      (Real.sqrt (3 / 2) * ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← inner_dirichletLaplacian2DCLM_eq_inner_grad,
      ← inner_compactLaplacianCLM_eq_inner_compactGrad]
    exact (inner_compactLaplacian_vs_dirichlet m₁ m₂ h₁ h₂ u).2
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

private lemma compactGrad1DMatrix_comm_inv (m : ℕ) (h : ℝ) :
    compactGrad1DMatrix m h * (compact1DMatrix m)⁻¹ =
      (compact1DMatrix m)⁻¹ * compactGrad1DMatrix m h := by
  rw [compactGrad1DMatrix_def, compact1DMatrix_inv_eq_dstOneMatrix_mul_diagonal,
    dstOne_diag_dstOne_mul, dstOne_diag_dstOne_mul]; congr 2; ext i j
  by_cases hij : i = j <;> simp [hij, mul_comm]

/-- Norm bound `‖compactGrad2DCLM (compactOpInvCLM w)‖ ≤ (9 / 4) * ‖compactGrad2DCLM w‖`. -/
theorem norm_compactGrad2DCLM_compactOpInvCLM_le (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (w : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (compactOpInvCLM m₁ m₂ h₁ h₂ w)‖ ≤
      (9 / 4 : ℝ) * ‖compactGrad2DCLM m₁ m₂ h₁ h₂ w‖ := by
  let gX : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    ⟨(compactGrad1DMatrix m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ w⟩
  let gY : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
    ⟨((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ compactGrad1DMatrix m₂ h₂) *ᵥ w⟩
  have hcW := clm_coe_mulVec (compactOpInvCLM_apply m₁ m₂ h₁ h₂) w
  have hcommX : (compactGrad1DMatrix m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *
      compactOpInvMatrix m₁ m₂ = compactOpInvMatrix m₁ m₂ *
      (compactGrad1DMatrix m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) :=
    kron_mul_comm (compactGrad1DMatrix_comm_inv m₁ h₁) (by simp)
  have hcommY : ((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ compactGrad1DMatrix m₂ h₂) *
      compactOpInvMatrix m₁ m₂ = compactOpInvMatrix m₁ m₂ *
      ((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ compactGrad1DMatrix m₂ h₂) :=
    kron_mul_comm (by simp) (compactGrad1DMatrix_comm_inv m₂ h₂)
  have hG_sq : ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (compactOpInvCLM m₁ m₂ h₁ h₂ w)‖ ^ 2 =
      ‖compactOpInvCLM m₁ m₂ h₁ h₂ gX‖ ^ 2 + ‖compactOpInvCLM m₁ m₂ h₁ h₂ gY‖ ^ 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum, Fintype.sum_sum_type, mul_add,
      DiscreteL2Space.norm_sq_eq_sum, DiscreteL2Space.norm_sq_eq_sum]
    congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_
    · rw [compactGrad2DCLM_apply, Sum.elim_inl, hcW, Matrix.mulVec_mulVec, hcommX,
        ← Matrix.mulVec_mulVec, compactOpInvCLM_apply]; rfl
    · rw [compactGrad2DCLM_apply, Sum.elim_inr, hcW, Matrix.mulVec_mulVec, hcommY,
        ← Matrix.mulVec_mulVec, compactOpInvCLM_apply]; rfl
  have hW_sq : ‖compactGrad2DCLM m₁ m₂ h₁ h₂ w‖ ^ 2 = ‖gX‖ ^ 2 + ‖gY‖ ^ 2 := by
    rw [DiscreteL2Space.norm_sq_eq_sum, Fintype.sum_sum_type, mul_add,
      DiscreteL2Space.norm_sq_eq_sum, DiscreteL2Space.norm_sq_eq_sum]; rfl
  have h1 := norm_compactOpInvCLM_le m₁ m₂ h₁ h₂ gX
  have h2 := norm_compactOpInvCLM_le m₁ m₂ h₁ h₂ gY
  have hsq : ‖compactGrad2DCLM m₁ m₂ h₁ h₂ (compactOpInvCLM m₁ m₂ h₁ h₂ w)‖ ^ 2 ≤
      ((9 / 4 : ℝ) * ‖compactGrad2DCLM m₁ m₂ h₁ h₂ w‖) ^ 2 := by
    rw [hG_sq, mul_pow, hW_sq, mul_add]
    exact add_le_add (by nlinarith [norm_nonneg (compactOpInvCLM m₁ m₂ h₁ h₂ gX), norm_nonneg gX])
      (by nlinarith [norm_nonneg (compactOpInvCLM m₁ m₂ h₁ h₂ gY), norm_nonneg gY])
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))

private lemma dotProduct_inv_dirichletLaplacian1D_nonneg (m : ℕ) {h : ℝ} (hh : h ≠ 0)
    (x : Fin m → ℝ) :
    0 ≤ dotProduct x (((compact1DMatrix m)⁻¹ * Matrix.dirichletLaplacian1D m h) *ᵥ x) := by
  refine le_trans ?_ (dotProduct_inv_dirichletLaplacian1D_bounds m h x).1
  simpa only [star_trivial] using
    (Matrix.posDef_dirichletLaplacian1D m hh).posSemidef.dotProduct_mulVec_nonneg x

/-- **Compact mixed fourth-difference positivity**:
`0 ≤ ⟪compactGrad2DCLM (compactOpInvCLM (mixedSecondDiffCLM u)), compactGrad2DCLM u⟫`. -/
theorem inner_compactGrad2DCLM_compactOpInv_mixed_nonneg (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    [Fact (0 < h₁ * h₂)] (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    0 ≤ ⟪compactGrad2DCLM m₁ m₂ h₁ h₂
        (compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ u)),
      compactGrad2DCLM m₁ m₂ h₁ h₂ u⟫ := by
  rw [← inner_compactLaplacianCLM_eq_inner_compactGrad, compactLaplacianCLM_apply, inner_add_left]
  let w₁ := compactOpXInvCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ u)
  let w₂ := compactOpYInvCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ u)
  have ht1 : ⟪compactOpXInvCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂
      (compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ u))), u⟫ =
      ⟪compactOpYInvCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ w₁), w₁⟫ := by
    rw [inner_sa_left (isSelfAdjoint_compactOpXInvCLM m₁ m₂ h₁ h₂),
      inner_sa_left (isSelfAdjoint_negSecondDiffXCLM m₁ m₂ h₁ h₂),
      ← compactOpXInvCLM_negSecondDiffXCLM, ← compactOpYInvCLM_compactOpXInvCLM,
      ← negSecondDiffYCLM_negSecondDiffXCLM, compactOpXInvCLM_negSecondDiffYCLM]
  have ht2 : ⟪compactOpYInvCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂
      (compactOpInvCLM m₁ m₂ h₁ h₂ (mixedSecondDiffCLM m₁ m₂ h₁ h₂ u))), u⟫ =
      ⟪compactOpXInvCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ w₂), w₂⟫ := by
    rw [inner_sa_left (isSelfAdjoint_compactOpYInvCLM m₁ m₂ h₁ h₂),
      inner_sa_left (isSelfAdjoint_negSecondDiffYCLM m₁ m₂ h₁ h₂),
      ← compactOpYInvCLM_negSecondDiffYCLM, ← compactOpXInvCLM_compactOpYInvCLM,
      ← negSecondDiffXCLM_negSecondDiffYCLM, compactOpYInvCLM_negSecondDiffXCLM]
  have hw_pos : (0 : ℝ) < h₁ * h₂ := Fact.out
  have hposX : ∀ z : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂),
      0 ≤ ⟪compactOpXInvCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ z), z⟫ := fun z ↦ by
    rw [DiscreteL2Space.inner_eq_dotProduct, dotProduct_comm _ (⇑z), show
      (⇑(compactOpXInvCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ z)) : Fin m₁ × Fin m₂ → ℝ)
      = (((compact1DMatrix m₁)⁻¹ * Matrix.dirichletLaplacian1D m₁ h₁) ⊗ₖ 1) *ᵥ z from
        funext fun p ↦ by rw [compactOpXInvCLM_apply,
          clm_coe_mulVec (negSecondDiffXCLM_apply m₁ m₂ h₁ h₂), Matrix.mulVec_mulVec,
          compactOpXInvMatrix_def, negSecondDiffXMatrix_def, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul], dotProduct_kron_left]
    exact mul_nonneg hw_pos.le (Finset.sum_nonneg fun _ _ ↦
      dotProduct_inv_dirichletLaplacian1D_nonneg m₁ (left_ne_zero_of_mul hw_pos.ne') _)
  have hposY : ∀ z : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂),
      0 ≤ ⟪compactOpYInvCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ z), z⟫ := fun z ↦ by
    rw [DiscreteL2Space.inner_eq_dotProduct, dotProduct_comm _ (⇑z), show
      (⇑(compactOpYInvCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ z)) : Fin m₁ × Fin m₂ → ℝ)
      = (1 ⊗ₖ ((compact1DMatrix m₂)⁻¹ * Matrix.dirichletLaplacian1D m₂ h₂)) *ᵥ z from
        funext fun p ↦ by rw [compactOpYInvCLM_apply,
          clm_coe_mulVec (negSecondDiffYCLM_apply m₁ m₂ h₁ h₂), Matrix.mulVec_mulVec,
          compactOpYInvMatrix_def, negSecondDiffYMatrix_def, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one], dotProduct_kron_right]
    exact mul_nonneg hw_pos.le (Finset.sum_nonneg fun _ _ ↦
      dotProduct_inv_dirichletLaplacian1D_nonneg m₂ (right_ne_zero_of_mul hw_pos.ne') _)
  rw [ht1, ht2]; exact add_nonneg (hposY w₁) (hposX w₂)

end CompactOperators

/-! ### 2. Fourth-Order Compact Spatial Consistency (`O(h⁴)`, L856–858) -/

section CompactConsistency

private lemma iteratedDerivWithin_uIcc_eq {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x) {n k : ℕ}
    (hk : k ≤ n) (hf : ContDiffAt ℝ (n + 1) f a) :
    iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hx)
      (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk)) Set.left_mem_uIcc]

private lemma taylorWithinEval_five_eq_sum {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 6 f a) : taylorWithinEval f 5 (Set.uIcc a x) a x =
      f a + iteratedDeriv 1 f a * (x - a) + (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f a * (x - a) ^ 3 +
        (1 / 24 : ℝ) * iteratedDeriv 4 f a * (x - a) ^ 4 +
        (1 / 120 : ℝ) * iteratedDeriv 5 f a * (x - a) ^ 5 := by
  have hid : ∀ k ≤ 5, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a :=
    fun k hk ↦ iteratedDerivWithin_uIcc_eq hx hk hf
  rw [taylor_within_apply]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    smul_eq_mul, pow_zero, pow_one, mul_one, hid 0 (by omega), hid 1 (by omega),
    hid 2 (by omega), hid 3 (by omega), hid 4 (by omega), hid 5 (by omega), iteratedDeriv_zero]
  norm_num [Nat.factorial]; ring

private lemma taylorWithinEval_three_eq_sum {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 4 f a) : taylorWithinEval f 3 (Set.uIcc a x) a x =
      f a + iteratedDeriv 1 f a * (x - a) + (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f a * (x - a) ^ 3 := by
  have hid : ∀ k ≤ 3, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a :=
    fun k hk ↦ iteratedDerivWithin_uIcc_eq hx hk hf
  rw [taylor_within_apply]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    smul_eq_mul, pow_zero, pow_one, mul_one, hid 0 (by omega), hid 1 (by omega),
    hid 2 (by omega), hid 3 (by omega), iteratedDeriv_zero]
  norm_num [Nat.factorial]; ring

/-- **1D fourth-order compact centered second-difference error bound** using `iteratedDerivWithin`
on `[x - h, x + h]` (so boundary nodes require only `ContDiffOn ℝ 6 f (Icc (x - h) (x + h))`). -/
theorem compactCenteredSecondDiff_within_error_le {f : ℝ → ℝ} {x h M₆ : ℝ} (hh : 0 < h)
    (hf : ContDiffOn ℝ 6 f (Icc (x - h) (x + h)))
    (hM : ∀ t ∈ Icc (x - h) (x + h), |iteratedDerivWithin 6 f (Icc (x - h) (x + h)) t| ≤ M₆) :
    let g := iteratedDerivWithin 2 f (Icc (x - h) (x + h))
    |(g (x + h) + 10 * g x + g (x - h)) / 12 - (f (x + h) - 2 * f x + f (x - h)) / h ^ 2| ≤
      (7 / 720 : ℝ) * M₆ * h ^ 4 := by
  intro g; let s := Icc (x - h) (x + h)
  have hs_ud : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (by linarith)
  have hsub_p : Set.uIcc x (x + h) ⊆ s := by
    rw [Set.uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.uIcc x (x - h) ⊆ s := by
    rw [Set.uIcc_of_ge (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)
  have hfx : ContDiffAt ℝ 6 f x := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ξ₁, hξ₁m, hξ₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) (by linarith : x ≠ x + h) (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂m, hξ₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) (by linarith : x ≠ x - h) (hf.mono hsub_m)
  rw [taylorWithinEval_five_eq_sum (by linarith) hfx] at hξ₁
  rw [taylorWithinEval_five_eq_sum (by linarith) hfx] at hξ₂
  have hsucc : ∀ m : ℕ, iteratedDerivWithin m g s = iteratedDerivWithin (m + 2) f s := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => ext t; simp only [iteratedDerivWithin_succ, ih]
  have hg_cd : ContDiffOn ℝ 4 g s := by
    rw [show (4 : WithTop ℕ∞) = ((4 : ℕ) : WithTop ℕ∞) from rfl,
      contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs_ud]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩ <;> rw [hsucc]
    · exact hf.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : m + 2 ≤ 6)) hs_ud
    · exact hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : m + 2 < 6)) hs_ud
  have hgx : ContDiffAt ℝ 4 g x := hg_cd.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ξ₃, hξ₃m, hξ₃⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    (by linarith : x ≠ x + h) (hg_cd.mono hsub_p)
  obtain ⟨ξ₄, hξ₄m, hξ₄⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    (by linarith : x ≠ x - h) (hg_cd.mono hsub_m)
  rw [taylorWithinEval_three_eq_sum (by linarith) hgx] at hξ₃
  rw [taylorWithinEval_three_eq_sum (by linarith) hgx] at hξ₄
  have hgf_ev : ∀ y ∈ Ioo (x - h) (x + h), g =ᶠ[𝓝 y] iteratedDeriv 2 f := fun y hy ↦ by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
    exact iteratedDerivWithin_eq_iteratedDeriv hs_ud
      ((hf.contDiffAt (Icc_mem_nhds ht.1 ht.2)).of_le (by norm_num)) ⟨ht.1.le, ht.2.le⟩
  have hgk_x : ∀ k ≤ 4, iteratedDeriv k g x = iteratedDeriv (k + 2) f x := fun k _ ↦ by
    rw [(hgf_ev x ⟨by linarith, by linarith⟩).iteratedDeriv_eq k, iteratedDeriv_eq_iterate,
      iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hid6 : ∀ t ∈ Ioo (x - h) (x + h), iteratedDeriv 6 f t = iteratedDerivWithin 6 f s t :=
    fun t ht ↦ (iteratedDerivWithin_eq_iteratedDeriv hs_ud
      (hf.contDiffAt (Icc_mem_nhds ht.1 ht.2)) ⟨ht.1.le, ht.2.le⟩).symm
  have hξ₁_oo : ξ₁ ∈ Ioo (x - h) (x + h) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₁m; exact ⟨by linarith [hξ₁m.1], hξ₁m.2⟩
  have hξ₂_oo : ξ₂ ∈ Ioo (x - h) (x + h) := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂m; exact ⟨hξ₂m.1, by linarith [hξ₂m.2]⟩
  have hξ₃_oo : ξ₃ ∈ Ioo (x - h) (x + h) := by
    rw [Set.uIoo_of_le (by linarith)] at hξ₃m; exact ⟨by linarith [hξ₃m.1], hξ₃m.2⟩
  have hξ₄_oo : ξ₄ ∈ Ioo (x - h) (x + h) := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₄m; exact ⟨hξ₄m.1, by linarith [hξ₄m.2]⟩
  have hg4 : ∀ z ∈ Ioo (x - h) (x + h), iteratedDeriv 4 g z = iteratedDerivWithin 6 f s z :=
    fun z hz ↦ by
      rw [(hgf_ev z hz).iteratedDeriv_eq 4, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate, hid6 z hz]
  rw [hid6 ξ₁ hξ₁_oo] at hξ₁; rw [hid6 ξ₂ hξ₂_oo] at hξ₂
  rw [hg4 ξ₃ hξ₃_oo, hgk_x 1 (by omega), hgk_x 2 (by omega), hgk_x 3 (by omega)] at hξ₃
  rw [hg4 ξ₄ hξ₄_oo, hgk_x 1 (by omega), hgk_x 2 (by omega), hgk_x 3 (by omega)] at hξ₄
  rw [show ((5 + 1 : ℕ).factorial : ℝ) = 720 by norm_num [Nat.factorial]] at hξ₁ hξ₂
  rw [show ((3 + 1 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial]] at hξ₃ hξ₄
  simp only [add_sub_cancel_left, sub_sub_cancel_left, Nat.reduceAdd,
    show (-h) ^ 2 = h ^ 2 by ring, show (-h) ^ 3 = -(h ^ 3) by ring,
    show (-h) ^ 4 = h ^ 4 by ring, show (-h) ^ 5 = -(h ^ 5) by ring,
    show (-h) ^ 6 = h ^ 6 by ring] at hξ₁ hξ₂ hξ₃ hξ₄
  have hgx_eq : g x = iteratedDeriv 2 f x := by simpa using hgk_x 0 (by omega)
  have hdiff : (g (x + h) + 10 * g x + g (x - h)) / 12 -
      (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 =
      ((iteratedDerivWithin 6 f s ξ₃ + iteratedDerivWithin 6 f s ξ₄) / 288 -
        (iteratedDerivWithin 6 f s ξ₁ + iteratedDerivWithin 6 f s ξ₂) / 720) * h ^ 4 := by
    have h1 : f (x + h) - 2 * f x + f (x - h) = iteratedDeriv 2 f x * h ^ 2 +
        (1 / 12 : ℝ) * iteratedDeriv 4 f x * h ^ 4 +
        (iteratedDerivWithin 6 f s ξ₁ + iteratedDerivWithin 6 f s ξ₂) * h ^ 6 / 720 := by linarith
    have h2 : g (x + h) + 10 * g x + g (x - h) = 12 * iteratedDeriv 2 f x +
        iteratedDeriv 4 f x * h ^ 2 +
        (iteratedDerivWithin 6 f s ξ₃ + iteratedDerivWithin 6 f s ξ₄) * h ^ 4 / 24 := by
      rw [hgx_eq]; linarith
    rw [h1, h2]; field_simp [hh.ne']; ring
  rw [hdiff, abs_mul, abs_pow, abs_of_pos hh]
  have b1 := hM ξ₁ (Ioo_subset_Icc_self hξ₁_oo); have b2 := hM ξ₂ (Ioo_subset_Icc_self hξ₂_oo)
  have b3 := hM ξ₃ (Ioo_subset_Icc_self hξ₃_oo); have b4 := hM ξ₄ (Ioo_subset_Icc_self hξ₄_oo)
  have htri : |(iteratedDerivWithin 6 f s ξ₃ + iteratedDerivWithin 6 f s ξ₄) / 288 -
      (iteratedDerivWithin 6 f s ξ₁ + iteratedDerivWithin 6 f s ξ₂) / 720| ≤
      (|iteratedDerivWithin 6 f s ξ₃| + |iteratedDerivWithin 6 f s ξ₄|) / 288 +
        (|iteratedDerivWithin 6 f s ξ₁| + |iteratedDerivWithin 6 f s ξ₂|) / 720 :=
    (abs_sub _ _).trans (add_le_add
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 288)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num))
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 720)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)))
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hh.le 4)

/-- **1D fourth-order compact centered second-difference error bound** in terms of `iteratedDeriv`
when `f` is `C^6` at every point of `[x - h, x + h]` (e.g. `ContDiff ℝ 6 f`). -/
theorem compactCenteredSecondDiff_error_le {f : ℝ → ℝ} {x h M₆ : ℝ} (hh : 0 < h)
    (hf : ∀ t ∈ Icc (x - h) (x + h), ContDiffAt ℝ 6 f t)
    (hM : ∀ t ∈ Icc (x - h) (x + h), |iteratedDeriv 6 f t| ≤ M₆) :
    |(iteratedDeriv 2 f (x + h) + 10 * iteratedDeriv 2 f x + iteratedDeriv 2 f (x - h)) / 12 -
        (f (x + h) - 2 * f x + f (x - h)) / h ^ 2| ≤ (7 / 720 : ℝ) * M₆ * h ^ 4 := by
  let s := Icc (x - h) (x + h); have hs_ud := uniqueDiffOn_Icc (by linarith : x - h < x + h)
  have hid : ∀ k ≤ 6, ∀ t ∈ s, iteratedDerivWithin k f s t = iteratedDeriv k f t := fun k hk t ht ↦
    iteratedDerivWithin_eq_iteratedDeriv hs_ud ((hf t ht).of_le (by exact_mod_cast hk)) ht
  have hres := compactCenteredSecondDiff_within_error_le hh
    (fun t ht ↦ (hf t ht).contDiffWithinAt) (fun t ht ↦ (hid 6 le_rfl t ht) ▸ hM t ht)
  dsimp only at hres
  rwa [hid 2 (by omega) (x + h) ⟨by linarith, le_rfl⟩,
    hid 2 (by omega) x ⟨by linarith, by linarith⟩,
    hid 2 (by omega) (x - h) ⟨le_rfl, by linarith⟩] at hres

private lemma box_compact_1d_error {f : ℝ → ℝ} (m : ℕ) {L M₆ : ℝ} (hL : 0 < L)
    (hf0 : f 0 = 0) (hfL : f L = 0) (hf : ContDiffOn ℝ 6 f (Icc 0 L))
    (h2_0 : iteratedDerivWithin 2 f (Icc 0 L) 0 = 0)
    (h2_L : iteratedDerivWithin 2 f (Icc 0 L) L = 0)
    (hM : ∀ t ∈ Icc 0 L, |iteratedDerivWithin 6 f (Icc 0 L) t| ≤ M₆) (i : Fin m) :
    let h : ℝ := L / ((m : ℝ) + 1); let x : Fin m → ℝ := fun j ↦ ((j : ℝ) + 1) * h
    |(compact1DMatrix m *ᵥ (fun j ↦ -iteratedDerivWithin 2 f (Icc 0 L) (x j)) -
      Matrix.dirichletLaplacian1D m h *ᵥ (fun j ↦ f (x j))) i| ≤ (7 / 720 : ℝ) * M₆ * h ^ 4 := by
  intro h x
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hx_lo : 0 ≤ x i - h := by dsimp [x]; nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
  have hx_hi : x i + h ≤ L := by
    have : (i : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : i.1 + 2 ≤ m + 1)
    calc x i + h = ((i : ℝ) + 2) * h := by dsimp [x]; ring
      _ ≤ ((m : ℝ) + 1) * h := mul_le_mul_of_nonneg_right this hh_pos.le
      _ = L := by dsimp [h]; field_simp
  have hsub : Icc (x i - h) (x i + h) ⊆ Icc 0 L := Icc_subset_Icc hx_lo hx_hi
  have hs_ud := uniqueDiffOn_Icc hL
  have hsub_ud := uniqueDiffOn_Icc (by linarith : x i - h < x i + h)
  have hwithin_sub : ∀ k ≤ 6, ∀ t ∈ Icc (x i - h) (x i + h),
      iteratedDerivWithin k f (Icc (x i - h) (x i + h)) t =
        iteratedDerivWithin k f (Icc 0 L) t := fun k hk t ht ↦ by
    by_cases ht_int : t ∈ Ioo 0 L
    · have hft := (hf.contDiffAt (Icc_mem_nhds ht_int.1 ht_int.2)).of_le
        (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ 6)
      rw [iteratedDerivWithin_eq_iteratedDeriv hsub_ud hft ht,
        iteratedDerivWithin_eq_iteratedDeriv hs_ud hft (hsub ht)]
    · have ht0L := hsub ht; simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rcases eq_or_lt_of_le ht0L.1 with rfl | hgt
      · have hinter : Icc (x i - h) (x i + h) ∩ Iio (x i + h) = Icc 0 L ∩ Iio (x i + h) := by
          ext z
          exact ⟨fun ⟨hza, hz⟩ ↦ ⟨⟨hx_lo.trans hza.1, hz.le.trans hx_hi⟩, hz⟩,
            fun ⟨hzm, hz⟩ ↦ ⟨⟨ht.1.trans hzm.1, hz.le⟩, hz⟩⟩
        rw [← iteratedFDerivWithin_inter_open isOpen_Iio (by change (0 : ℝ) < x i + h; linarith),
          hinter, iteratedFDerivWithin_inter_open isOpen_Iio
            (by change (0 : ℝ) < x i + h; linarith)]
      · have htL : t = L := le_antisymm ht0L.2 (not_lt.mp fun hlt ↦ ht_int ⟨hgt, hlt⟩)
        have hinter : Icc (x i - h) (x i + h) ∩ Ioi (x i - h) = Icc 0 L ∩ Ioi (x i - h) := by
          ext z
          exact ⟨fun ⟨hza, hz⟩ ↦ ⟨⟨hx_lo.trans hz.le, hza.2.trans hx_hi⟩, hz⟩,
            fun ⟨hzm, hz⟩ ↦ ⟨⟨hz.le, by linarith [ht.2, hzm.2, htL]⟩, hz⟩⟩
        rw [← iteratedFDerivWithin_inter_open isOpen_Ioi (by change x i - h < t; linarith),
          hinter, iteratedFDerivWithin_inter_open isOpen_Ioi (by change x i - h < t; linarith)]
  have hbd_LR : ∀ g : ℝ → ℝ, g 0 = 0 → g L = 0 →
      ((if 0 < i.1 then g (x ⟨i.1 - 1, by omega⟩) else 0) = g (x i - h)) ∧
      ((if hlt : i.1 + 1 < m then g (x ⟨i.1 + 1, hlt⟩) else 0) = g (x i + h)) := by
    intro g hg0 hgL; constructor
    · split_ifs with hi
      · dsimp [x]; rw [Nat.cast_sub hi, Nat.cast_one]; ring_nf
      · have hi0 : i.1 = 0 := by omega
        rw [show x i - h = 0 by dsimp [x]; rw [hi0]; simp, hg0]
    · split_ifs with hlt
      · dsimp [x]; push_cast; ring_nf
      · have him : i.1 + 1 = m := by omega
        rw [show x i + h = L by
            dsimp [x, h]; rw [show (i : ℝ) + 1 = m by exact_mod_cast him]; field_simp,
          hgL]
  obtain ⟨hL_val, hR_val⟩ := hbd_LR (fun z ↦ -iteratedDerivWithin 2 f (Icc 0 L) z)
    (by rw [h2_0, neg_zero]) (by rw [h2_L, neg_zero])
  obtain ⟨huL, huR⟩ := hbd_LR f hf0 hfL
  have heq : (compact1DMatrix m *ᵥ (fun j ↦ -iteratedDerivWithin 2 f (Icc 0 L) (x j)) -
      Matrix.dirichletLaplacian1D m h *ᵥ (fun j ↦ f (x j))) i =
      -((iteratedDerivWithin 2 f (Icc (x i - h) (x i + h)) (x i + h) +
          10 * iteratedDerivWithin 2 f (Icc (x i - h) (x i + h)) (x i) +
          iteratedDerivWithin 2 f (Icc (x i - h) (x i + h)) (x i - h)) / 12 -
        (f (x i + h) - 2 * f (x i) + f (x i - h)) / h ^ 2) := by
    rw [Pi.sub_apply, compact1DMatrix_mulVec_apply, Matrix.dirichletLaplacian1D_def,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, poissonTridiag_mulVec_apply,
      hL_val, hR_val, huL, huR, hwithin_sub 2 (by omega) (x i + h) ⟨by linarith, le_rfl⟩,
      hwithin_sub 2 (by omega) (x i) ⟨by linarith, by linarith⟩,
      hwithin_sub 2 (by omega) (x i - h) ⟨le_rfl, by linarith⟩]; ring
  rw [heq, abs_neg]
  exact compactCenteredSecondDiff_within_error_le hh_pos (hf.mono hsub)
    fun t ht ↦ (hwithin_sub 6 le_rfl t ht) ▸ hM t (hsub ht)

/-- **2D fourth-order compact spatial consistency (`O(h₁⁴ + h₂⁴)`, L856–858)** on
`[0, L₁] × [0, L₂]` under homogeneous Dirichlet boundary conditions for `u`, `u_xx`, and `u_yy`. -/
theorem compactLaplacian2D_consistency_le {m₁ m₂ : ℕ} {L₁ L₂ h₁ h₂ M₆ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hh₁ : h₁ = L₁ / ((m₁ : ℝ) + 1)) (hh₂ : h₂ = L₂ / ((m₂ : ℝ) + 1))
    [Fact (0 < h₁ * h₂)] (hM₆ : 0 ≤ M₆)
    (u : ℝ → ℝ → ℝ)
    (hu_x_bd : ∀ j : Fin m₂, let y := ((j : ℝ) + 1) * h₂
      u 0 y = 0 ∧ u L₁ y = 0 ∧
        iteratedDerivWithin 2 (fun x ↦ u x y) (Icc 0 L₁) 0 = 0 ∧
        iteratedDerivWithin 2 (fun x ↦ u x y) (Icc 0 L₁) L₁ = 0)
    (hu_x_cd : ∀ j : Fin m₂, let y := ((j : ℝ) + 1) * h₂
      ContDiffOn ℝ 6 (fun x ↦ u x y) (Icc 0 L₁) ∧
        ∀ x ∈ Icc 0 L₁, |iteratedDerivWithin 6 (fun x ↦ u x y) (Icc 0 L₁) x| ≤ M₆)
    (hu_y_bd : ∀ i : Fin m₁, let x := ((i : ℝ) + 1) * h₁
      u x 0 = 0 ∧ u x L₂ = 0 ∧
        iteratedDerivWithin 2 (fun y ↦ u x y) (Icc 0 L₂) 0 = 0 ∧
        iteratedDerivWithin 2 (fun y ↦ u x y) (Icc 0 L₂) L₂ = 0)
    (hu_y_cd : ∀ i : Fin m₁, let x := ((i : ℝ) + 1) * h₁
      ContDiffOn ℝ 6 (fun y ↦ u x y) (Icc 0 L₂) ∧
        ∀ y ∈ Icc 0 L₂, |iteratedDerivWithin 6 (fun y ↦ u x y) (Icc 0 L₂) y| ≤ M₆) :
    let x₁ : Fin m₁ → ℝ := fun i ↦ ((i : ℝ) + 1) * h₁
    let x₂ : Fin m₂ → ℝ := fun j ↦ ((j : ℝ) + 1) * h₂
    let uGrid : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) := ⟨fun p ↦ u (x₁ p.1) (x₂ p.2)⟩
    let negUxxGrid : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      ⟨fun p ↦ -iteratedDerivWithin 2 (fun x ↦ u x (x₂ p.2)) (Icc 0 L₁) (x₁ p.1)⟩
    let negUyyGrid : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
      ⟨fun p ↦ -iteratedDerivWithin 2 (fun y ↦ u (x₁ p.1) y) (Icc 0 L₂) (x₂ p.2)⟩
    ‖compactLaplacianCLM m₁ m₂ h₁ h₂ uGrid - (negUxxGrid + negUyyGrid)‖ ≤
      (7 / 480 : ℝ) * Real.sqrt (L₁ * L₂) * M₆ * (h₁ ^ 4 + h₂ ^ 4) := by
  intro x₁ x₂ uGrid negUxxGrid negUyyGrid
  have hw : (0 : ℝ) < h₁ * h₂ := Fact.out
  have hh₁_pos : 0 < h₁ := by rw [hh₁]; positivity
  have hh₂_pos : 0 < h₂ := by rw [hh₂]; positivity
  have hm_le : ∀ {m : ℕ} {L : ℝ}, 0 < L → (m : ℝ) * (L / ((m : ℝ) + 1)) ≤ L := fun _ ↦ by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have l2_of_ptwise : ∀ (v : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) {C : ℝ}, 0 ≤ C →
      (∀ p, |v p| ≤ C) → ‖v‖ ≤ Real.sqrt (L₁ * L₂) * C := fun v C hC hpt ↦ by
    have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (L₁ * L₂) * C) ^ 2 := by
      rw [DiscreteL2Space.norm_sq_eq_sum, mul_pow, Real.sq_sqrt (mul_pos hL₁ hL₂).le]
      calc (h₁ * h₂) * ∑ p : Fin m₁ × Fin m₂, v p ^ 2
          ≤ (h₁ * h₂) * ∑ _p : Fin m₁ × Fin m₂, C ^ 2 := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ ↦ by
              rw [← sq_abs (v p)]; exact sq_le_sq' (by linarith [abs_nonneg (v p), hpt p]) (hpt p))
            hw.le
        _ = ((m₁ : ℝ) * h₁) * ((m₂ : ℝ) * h₂) * C ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
        _ ≤ L₁ * L₂ * C ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (hh₁ ▸ hm_le hL₁) (hh₂ ▸ hm_le hL₂) (by positivity) hL₁.le) (sq_nonneg C)
    exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity)))
  have hinv_bd : ∀ (T Tinv S : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
        DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)),
      (∀ z, Tinv (T z) = z) → (∀ z, ‖Tinv z‖ ≤ (3 / 2 : ℝ) * ‖z‖) →
      ∀ (g : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) {h : ℝ},
      ‖T g - S uGrid‖ ≤ Real.sqrt (L₁ * L₂) * ((7 / 720 : ℝ) * M₆ * h ^ 4) →
      ‖Tinv (S uGrid) - g‖ ≤ (7 / 480 : ℝ) * Real.sqrt (L₁ * L₂) * M₆ * h ^ 4 :=
    fun T Tinv S hinv hnorm g h hres ↦ by
      rw [show Tinv (S uGrid) - g = Tinv (S uGrid - T g) by rw [map_sub, hinv]]
      calc ‖Tinv (S uGrid - T g)‖ ≤ (3 / 2 : ℝ) * ‖S uGrid - T g‖ := hnorm _
        _ = (3 / 2 : ℝ) * ‖T g - S uGrid‖ := by rw [norm_sub_rev]
        _ ≤ (3 / 2 : ℝ) * (Real.sqrt (L₁ * L₂) * ((7 / 720 : ℝ) * M₆ * h ^ 4)) :=
            mul_le_mul_of_nonneg_left hres (by norm_num)
        _ = (7 / 480 : ℝ) * Real.sqrt (L₁ * L₂) * M₆ * h ^ 4 := by ring
  have hresX : ‖compactOpXCLM m₁ m₂ h₁ h₂ negUxxGrid - negSecondDiffXCLM m₁ m₂ h₁ h₂ uGrid‖ ≤
      Real.sqrt (L₁ * L₂) * ((7 / 720 : ℝ) * M₆ * h₁ ^ 4) :=
    l2_of_ptwise _ (by positivity) fun p ↦ by
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hu_x_bd p.2; obtain ⟨hc1, hc2⟩ := hu_x_cd p.2
    have hb := hh₁ ▸ box_compact_1d_error (f := fun x ↦ u x (x₂ p.2))
      m₁ hL₁ hb1 hb2 hc1 hb3 hb4 hc2 p.1
    rw [DiscreteL2Space.sub_apply, compactOpXCLM_apply, negSecondDiffXCLM_apply,
      compactOpXMatrix_def, negSecondDiffXMatrix_def,
      show ∀ (A : Matrix (Fin m₁) (Fin m₁) ℝ) (v : Fin m₁ × Fin m₂ → ℝ),
        ((A ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ v) p = (A *ᵥ fun i' ↦ v (i', p.2)) p.1 by
        intro A v; rw [← Matrix.kroneckerSum_zero_right, Matrix.kroneckerSum_mulVec_apply]; simp,
      show ∀ (A : Matrix (Fin m₁) (Fin m₁) ℝ) (v : Fin m₁ × Fin m₂ → ℝ),
        ((A ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) *ᵥ v) p = (A *ᵥ fun i' ↦ v (i', p.2)) p.1 by
        intro A v; rw [← Matrix.kroneckerSum_zero_right, Matrix.kroneckerSum_mulVec_apply]; simp]
    simpa only [DiscreteL2Space.coe_mk, x₁, x₂, uGrid, negUxxGrid, Pi.sub_apply] using hb
  have hresY : ‖compactOpYCLM m₁ m₂ h₁ h₂ negUyyGrid - negSecondDiffYCLM m₁ m₂ h₁ h₂ uGrid‖ ≤
      Real.sqrt (L₁ * L₂) * ((7 / 720 : ℝ) * M₆ * h₂ ^ 4) :=
    l2_of_ptwise _ (by positivity) fun p ↦ by
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hu_y_bd p.1; obtain ⟨hc1, hc2⟩ := hu_y_cd p.1
    have hb := hh₂ ▸ box_compact_1d_error (f := fun y ↦ u (x₁ p.1) y)
      m₂ hL₂ hb1 hb2 hc1 hb3 hb4 hc2 p.2
    have hkR : ∀ (B : Matrix (Fin m₂) (Fin m₂) ℝ) (v : Fin m₁ × Fin m₂ → ℝ),
        (((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ B) *ᵥ v) p = (B *ᵥ fun j' ↦ v (p.1, j')) p.2 :=
      fun B v ↦ by
        rw [show ((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ B) = Matrix.kroneckerSum 0 B by
            rw [Matrix.kroneckerSum_def, Matrix.zero_kronecker, zero_add],
          Matrix.kroneckerSum_mulVec_apply]; simp
    rw [DiscreteL2Space.sub_apply, compactOpYCLM_apply, negSecondDiffYCLM_apply,
      compactOpYMatrix_def, negSecondDiffYMatrix_def, hkR, hkR]
    simpa only [DiscreteL2Space.coe_mk, x₁, x₂, uGrid, negUyyGrid, Pi.sub_apply] using hb
  have hx_inv := hinv_bd _ _ _ (compactOpXInvCLM_compactOpXCLM m₁ m₂ h₁ h₂)
    (norm_compactOpXInvCLM_le m₁ m₂ h₁ h₂) negUxxGrid hresX
  have hy_inv := hinv_bd _ _ _ (compactOpYInvCLM_compactOpYCLM m₁ m₂ h₁ h₂)
    (norm_compactOpYInvCLM_le m₁ m₂ h₁ h₂) negUyyGrid hresY
  rw [show compactLaplacianCLM m₁ m₂ h₁ h₂ uGrid - (negUxxGrid + negUyyGrid) =
      (compactOpXInvCLM m₁ m₂ h₁ h₂ (negSecondDiffXCLM m₁ m₂ h₁ h₂ uGrid) - negUxxGrid) +
        (compactOpYInvCLM m₁ m₂ h₁ h₂ (negSecondDiffYCLM m₁ m₂ h₁ h₂ uGrid) - negUyyGrid) by
      rw [compactLaplacianCLM_apply]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hx_inv hy_inv).trans_eq (by ring))

end CompactConsistency

end Papers.arxiv_2609_33406
