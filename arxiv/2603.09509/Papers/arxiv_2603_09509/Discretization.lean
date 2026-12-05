module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.WeightedSpaces
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Crank–Nicolson Discretization and Nonlinear Newton Solver

Formalizes the finite-difference discretizations in Section 5 (`Identication_HJ.tex:881-908,
1087-1137`) of `arXiv:2603.09509`:

1. Linear Crank–Nicolson spatial/temporal grid (`gridStepX`, `gridStepT`, `xGrid`, `cnGamma`),
   zero-padded Dirichlet boundary extension (`extendZero`), tridiagonal matrices `cnMatrixA` and
   `cnMatrixB`, strict row diagonal dominance (`1 ≤ rowDomMargin`), invertibility, inverse `ℓ_∞`
   norm bound, symmetrized SPD matrix `cnSymMatrixA`, exact stencil equivalence
   (`cnStencil_eq_mulVec`), and discrete evolution `cnEvolution`.
2. Nonlinear Crank–Nicolson residual `nlcnResidual` (`\eqref{discsystem}`), exact Fréchet
   Jacobian `nlcnJacobian` (`nlcnResidual_hasFDerivAt`), strict row diagonal dominance and
   invertibility under the step-size/gradient condition, Newton solver `nlcnNewtonStep` /
   `nlcnNewtonRun`, and the counterexample `nlcnNewton_literal_sign_diverges` to the literal
   compiled sign in Algorithm 2 (`Identication_HJ.tex:1130-1131`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open Set
open scoped Matrix

/-! ### 1. Linear Crank–Nicolson finite-difference discretization -/

/-- Uniform spatial step size `dx = 1 / (Nx + 1)` on `[0, 1]`. -/
def gridStepX (Nx : ℕ) : ℝ := 1 / (Nx + 1 : ℝ)

theorem gridStepX_def (Nx : ℕ) : gridStepX Nx = 1 / (Nx + 1 : ℝ) := by unfold gridStepX; rfl

theorem gridStepX_pos (Nx : ℕ) : 0 < gridStepX Nx := by rw [gridStepX_def]; positivity

theorem gridStepX_ne_zero (Nx : ℕ) : gridStepX Nx ≠ 0 := (gridStepX_pos Nx).ne'

/-- Uniform temporal step size `dt = T / (Nt + 1)` on `[0, T]`. -/
def gridStepT (Nt : ℕ) (T : ℝ) : ℝ := T / (Nt + 1 : ℝ)

theorem gridStepT_def (Nt : ℕ) (T : ℝ) : gridStepT Nt T = T / (Nt + 1 : ℝ) := by
  unfold gridStepT; rfl

theorem gridStepT_pos (Nt : ℕ) {T : ℝ} (hT : 0 < T) : 0 < gridStepT Nt T := by
  rw [gridStepT_def]; positivity

theorem gridStepT_ne_zero (Nt : ℕ) {T : ℝ} (hT : 0 < T) : gridStepT Nt T ≠ 0 :=
  (gridStepT_pos Nt hT).ne'

/-- Interior spatial grid node `x_{j+1} = (j + 1) * dx` for `j : Fin Nx`. -/
def xGrid (Nx : ℕ) (j : Fin Nx) : ℝ := ((j : ℕ) + 1 : ℝ) * gridStepX Nx

theorem xGrid_def (Nx : ℕ) (j : Fin Nx) : xGrid Nx j = ((j : ℕ) + 1 : ℝ) * gridStepX Nx := by
  unfold xGrid; rfl

theorem xGrid_mem_Ioo (Nx : ℕ) (j : Fin Nx) : xGrid Nx j ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [xGrid_def, gridStepX_def]
  have hden : (0 : ℝ) < Nx + 1 := by positivity
  have hlt : ((j : ℕ) + 1 : ℝ) < Nx + 1 := by exact_mod_cast Nat.add_lt_add_right j.isLt 1
  refine ⟨mul_pos (by positivity) (one_div_pos.mpr hden), ?_⟩
  rw [mul_one_div, div_lt_one hden]
  exact hlt

/-- Crank–Nicolson mesh ratio `γ_j = a(x_j) * dt / (2 * dx^2)`. -/
def cnGamma (a : ℝ → ℝ) (Nx Nt : ℕ) (T : ℝ) (j : Fin Nx) : ℝ :=
  a (xGrid Nx j) * gridStepT Nt T / (2 * (gridStepX Nx) ^ 2)

theorem cnGamma_def (a : ℝ → ℝ) (Nx Nt : ℕ) (T : ℝ) (j : Fin Nx) :
    cnGamma a Nx Nt T j = a (xGrid Nx j) * gridStepT Nt T / (2 * (gridStepX Nx) ^ 2) := by
  unfold cnGamma; rfl

theorem cnGamma_pos {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (Nx Nt : ℕ) {T : ℝ}
    (hT : 0 < T) (j : Fin Nx) : 0 < cnGamma a Nx Nt T j := by
  rw [cnGamma_def]
  have := ha.pos _ (xGrid_mem_Ioo Nx j)
  have := gridStepT_pos Nt hT
  have := gridStepX_pos Nx
  positivity

theorem cnGamma_nonneg {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (Nx Nt : ℕ) {T : ℝ}
    (hT : 0 ≤ T) (j : Fin Nx) : 0 ≤ cnGamma a Nx Nt T j := by
  rw [cnGamma_def]
  have := (ha.pos _ (xGrid_mem_Ioo Nx j)).le
  have hdt : 0 ≤ gridStepT Nt T := by rw [gridStepT_def]; positivity
  have := gridStepX_pos Nx
  positivity

/-- Zero-padded boundary extension on grid indices `0, 1, ..., N + 1` with `u_0 = u_{N+1} = 0`. -/
def extendZero {N : ℕ} (v : Fin N → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if h : k < N then v ⟨k, h⟩ else 0

@[simp]
theorem extendZero_zero {N : ℕ} (v : Fin N → ℝ) : extendZero v 0 = 0 := by unfold extendZero; rfl

@[simp]
theorem extendZero_succ_of_lt {N : ℕ} (v : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    extendZero v (k + 1) = v ⟨k, hk⟩ := by unfold extendZero; simp [hk]

@[simp]
theorem extendZero_succ_of_le {N : ℕ} (v : Fin N → ℝ) {k : ℕ} (hk : N ≤ k) :
    extendZero v (k + 1) = 0 := by unfold extendZero; simp [Nat.not_lt.mpr hk]

theorem extendZero_coe_succ {N : ℕ} (v : Fin N → ℝ) (j : Fin N) :
    extendZero v ((j : ℕ) + 1) = v j := by unfold extendZero; simp [j.isLt]

theorem extendZero_add {N : ℕ} (u v : Fin N → ℝ) (k : ℕ) :
    extendZero (u + v) k = extendZero u k + extendZero v k := by
  cases k with
  | zero => simp
  | succ k => by_cases hk : k < N <;> simp [hk, Nat.not_lt.mp]

theorem extendZero_sub {N : ℕ} (u v : Fin N → ℝ) (k : ℕ) :
    extendZero (u - v) k = extendZero u k - extendZero v k := by
  cases k with
  | zero => simp
  | succ k => by_cases hk : k < N <;> simp [hk, Nat.not_lt.mp]

theorem extendZero_smul {N : ℕ} (c : ℝ) (u : Fin N → ℝ) (k : ℕ) :
    extendZero (c • u) k = c * extendZero u k := by
  cases k with
  | zero => simp
  | succ k => by_cases hk : k < N <;> simp [hk, Nat.not_lt.mp]

private def tridiagMatrix {N : ℕ} (sub diag sup : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then diag i
    else if (j : ℕ) + 1 = (i : ℕ) then sub i
    else if (i : ℕ) + 1 = (j : ℕ) then sup i
    else 0

private lemma sum_sub_neighbor {N : ℕ} (i : Fin N) (c : ℝ) (f : Fin N → ℝ) :
    (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then c * f j else 0) =
      c * extendZero f (i : ℕ) := by
  cases hi : (i : ℕ) with
  | zero => simp
  | succ k =>
    have hk : k < N := by omega
    have hiff : ∀ j : Fin N, ((j : ℕ) + 1 = k + 1) ↔ j = ⟨k, hk⟩ := fun j ↦ by
      simp only [Fin.ext_iff]; omega
    simp_rw [hiff]
    simp [hk]

private lemma sum_sup_neighbor {N : ℕ} (i : Fin N) (c : ℝ) (f : Fin N → ℝ) :
    (∑ j : Fin N, if (i : ℕ) + 1 = (j : ℕ) then c * f j else 0) =
      c * extendZero f ((i : ℕ) + 2) := by
  by_cases hlt : (i : ℕ) + 1 < N
  · have hiff : ∀ j : Fin N, ((i : ℕ) + 1 = (j : ℕ)) ↔ j = ⟨(i : ℕ) + 1, hlt⟩ := fun j ↦ by
      simp only [Fin.ext_iff]; omega
    simp_rw [hiff]
    simp [show (i : ℕ) + 2 = ((i : ℕ) + 1) + 1 by rfl, hlt]
  · have hnone : ∀ j : Fin N, ¬ ((i : ℕ) + 1 = (j : ℕ)) := fun j ↦ by omega
    simp [hnone, show (i : ℕ) + 2 = ((i : ℕ) + 1) + 1 by rfl, Nat.not_lt.mp hlt]

private lemma tridiagMatrix_mulVec_apply {N : ℕ} (sub diag sup x : Fin N → ℝ) (i : Fin N) :
    (tridiagMatrix sub diag sup *ᵥ x) i =
      sub i * extendZero x (i : ℕ) + diag i * x i + sup i * extendZero x ((i : ℕ) + 2) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin N, tridiagMatrix sub diag sup i j * x j =
      (if j = i then diag i * x i else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then sub i * x j else 0) +
        (if (i : ℕ) + 1 = (j : ℕ) then sup i * x j else 0) := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp [tridiagMatrix]
    · have hji : j ≠ i := Ne.symm hij
      by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
      · have hsup : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
        simp [tridiagMatrix, hij, hji, hsub, hsup]
      · by_cases hsup : (i : ℕ) + 1 = (j : ℕ) <;> simp [tridiagMatrix, hij, hji, hsub, hsup]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs_diag : (∑ j : Fin N, if j = i then diag i * x i else 0) = diag i * x i := by simp
  rw [hs_diag, sum_sub_neighbor i (sub i) x, sum_sup_neighbor i (sup i) x]
  ring

private lemma tridiagMatrix_offDiagRowSum_eq {N : ℕ} (sub diag sup : Fin N → ℝ) (i : Fin N) :
    (tridiagMatrix sub diag sup).offDiagRowSum i =
      (if 0 < (i : ℕ) then |sub i| else 0) +
        (if (i : ℕ) + 1 < N then |sup i| else 0) := by
  rw [Matrix.offDiagRowSum_def]
  have hterm : ∀ j : Fin N,
      (if j = i then 0 else ‖tridiagMatrix sub diag sup i j‖) =
        (if (j : ℕ) + 1 = (i : ℕ) then |sub i| else 0) +
          (if (i : ℕ) + 1 = (j : ℕ) then |sup i| else 0) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
      · have hsup : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
        simp [tridiagMatrix, hij, hji, hsub, hsup, Real.norm_eq_abs]
      · by_cases hsup : (i : ℕ) + 1 = (j : ℕ) <;>
          simp [tridiagMatrix, hij, hji, hsub, hsup, Real.norm_eq_abs]
  have herase : (∑ j ∈ Finset.univ.erase i, ‖tridiagMatrix sub diag sup i j‖) =
      ∑ j : Fin N, if j = i then 0 else ‖tridiagMatrix sub diag sup i j‖ := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ if j = i then (0 : ℝ) else ‖tridiagMatrix sub diag sup i j‖)
      (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [herase]
  simp_rw [hterm, Finset.sum_add_distrib]
  have he1 : |sub i| * extendZero (fun _ : Fin N ↦ (1 : ℝ)) (i : ℕ) =
      if 0 < (i : ℕ) then |sub i| else 0 := by
    cases hi : (i : ℕ) with
    | zero => simp
    | succ k =>
      have hk : k < N := by omega
      simp [hk]
  have he2 : |sup i| * extendZero (fun _ : Fin N ↦ (1 : ℝ)) ((i : ℕ) + 2) =
      if (i : ℕ) + 1 < N then |sup i| else 0 := by
    by_cases hlt : (i : ℕ) + 1 < N
    · simp [show (i : ℕ) + 2 = ((i : ℕ) + 1) + 1 by rfl, hlt]
    · simp [show (i : ℕ) + 2 = ((i : ℕ) + 1) + 1 by rfl, Nat.not_lt.mp hlt, hlt]
  have hs_sub : (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then |sub i| else 0) =
      if 0 < (i : ℕ) then |sub i| else 0 := by
    simpa [mul_one, he1] using sum_sub_neighbor i |sub i| (fun _ ↦ (1 : ℝ))
  have hs_sup : (∑ j : Fin N, if (i : ℕ) + 1 = (j : ℕ) then |sup i| else 0) =
      if (i : ℕ) + 1 < N then |sup i| else 0 := by
    simpa [mul_one, he2] using sum_sup_neighbor i |sup i| (fun _ ↦ (1 : ℝ))
  rw [hs_sub, hs_sup]

/-- Implicit Crank–Nicolson tridiagonal matrix `A`. -/
def cnMatrixA {N : ℕ} (γ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 + 2 * γ i
    else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then -γ i
    else 0

theorem cnMatrixA_def {N : ℕ} (γ : Fin N → ℝ) :
    cnMatrixA γ = Matrix.of fun i j ↦
      if i = j then 1 + 2 * γ i
      else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then -γ i
      else 0 := by unfold cnMatrixA; rfl

@[simp]
theorem cnMatrixA_apply {N : ℕ} (γ : Fin N → ℝ) (i j : Fin N) :
    cnMatrixA γ i j =
      if i = j then 1 + 2 * γ i
      else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then -γ i
      else 0 := by unfold cnMatrixA; rfl

private lemma cnMatrixA_eq_tridiag {N : ℕ} (γ : Fin N → ℝ) :
    cnMatrixA γ = tridiagMatrix (fun i ↦ -γ i) (fun i ↦ 1 + 2 * γ i) (fun i ↦ -γ i) := by
  ext i j
  by_cases hij : i = j <;> by_cases hsub : (j : ℕ) + 1 = (i : ℕ) <;>
    by_cases hsup : (i : ℕ) + 1 = (j : ℕ) <;> simp [hij, hsub, hsup, tridiagMatrix]

/-- Explicit Crank–Nicolson tridiagonal matrix `B`. -/
def cnMatrixB {N : ℕ} (γ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 - 2 * γ i
    else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then γ i
    else 0

theorem cnMatrixB_def {N : ℕ} (γ : Fin N → ℝ) :
    cnMatrixB γ = Matrix.of fun i j ↦
      if i = j then 1 - 2 * γ i
      else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then γ i
      else 0 := by unfold cnMatrixB; rfl

@[simp]
theorem cnMatrixB_apply {N : ℕ} (γ : Fin N → ℝ) (i j : Fin N) :
    cnMatrixB γ i j =
      if i = j then 1 - 2 * γ i
      else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then γ i
      else 0 := by unfold cnMatrixB; rfl

private lemma cnMatrixB_eq_tridiag {N : ℕ} (γ : Fin N → ℝ) :
    cnMatrixB γ = tridiagMatrix γ (fun i ↦ 1 - 2 * γ i) γ := by
  ext i j
  by_cases hij : i = j <;> by_cases hsub : (j : ℕ) + 1 = (i : ℕ) <;>
    by_cases hsup : (i : ℕ) + 1 = (j : ℕ) <;> simp [hij, hsub, hsup, tridiagMatrix]

theorem cnMatrixA_mulVec_apply {N : ℕ} (γ x : Fin N → ℝ) (i : Fin N) :
    (cnMatrixA γ *ᵥ x) i =
      -γ i * extendZero x (i : ℕ) + (1 + 2 * γ i) * x i - γ i * extendZero x ((i : ℕ) + 2) := by
  rw [cnMatrixA_eq_tridiag, tridiagMatrix_mulVec_apply]; ring

theorem cnMatrixB_mulVec_apply {N : ℕ} (γ x : Fin N → ℝ) (i : Fin N) :
    (cnMatrixB γ *ᵥ x) i =
      γ i * extendZero x (i : ℕ) + (1 - 2 * γ i) * x i + γ i * extendZero x ((i : ℕ) + 2) := by
  rw [cnMatrixB_eq_tridiag, tridiagMatrix_mulVec_apply]

theorem cnMatrixA_offDiagRowSum_le {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i) (i : Fin N) :
    (cnMatrixA γ).offDiagRowSum i ≤ 2 * γ i := by
  rw [cnMatrixA_eq_tridiag, tridiagMatrix_offDiagRowSum_eq]
  have h1 : (if 0 < (i : ℕ) then |-γ i| else 0) ≤ γ i := by
    split_ifs <;> simp [abs_neg, abs_of_nonneg (hγ i), hγ i]
  have h2 : (if (i : ℕ) + 1 < N then |-γ i| else 0) ≤ γ i := by
    split_ifs <;> simp [abs_neg, abs_of_nonneg (hγ i), hγ i]
  linarith

theorem cnMatrixA_rowDomMargin {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i) (i : Fin N) :
    1 ≤ (cnMatrixA γ).rowDomMargin i := by
  rw [Matrix.rowDomMargin_def, cnMatrixA_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    Real.norm_eq_abs, abs_of_nonneg (by linarith [hγ i])]
  linarith [cnMatrixA_offDiagRowSum_le hγ i]

theorem cnMatrixA_isStrictlyRowDiagDominant {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i) :
    (cnMatrixA γ).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin zero_lt_one (cnMatrixA_rowDomMargin hγ)

theorem cnMatrixA_isUnit {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i) : IsUnit (cnMatrixA γ) :=
  Matrix.isUnit_of_pos_le_rowDomMargin zero_lt_one (cnMatrixA_rowDomMargin hγ)

theorem cnMatrixA_norm_inv_mulVec_le {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i) (y : Fin N → ℝ) :
    ‖(cnMatrixA γ)⁻¹ *ᵥ y‖ ≤ ‖y‖ := by
  simpa using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin zero_lt_one
    (cnMatrixA_rowDomMargin hγ) y

/-- Symmetrized Crank–Nicolson matrix `D(γ⁻¹) * A`. -/
def cnSymMatrixA {N : ℕ} (γ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun j ↦ (γ j)⁻¹) * cnMatrixA γ

theorem cnSymMatrixA_def {N : ℕ} (γ : Fin N → ℝ) :
    cnSymMatrixA γ = Matrix.diagonal (fun j ↦ (γ j)⁻¹) * cnMatrixA γ := by
  unfold cnSymMatrixA; rfl

theorem cnSymMatrixA_apply {N : ℕ} (γ : Fin N → ℝ) (i j : Fin N) :
    cnSymMatrixA γ i j = (γ i)⁻¹ * cnMatrixA γ i j := by
  rw [cnSymMatrixA_def, Matrix.diagonal_mul]

theorem cnSymMatrixA_isHermitian {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 < γ i) :
    (cnSymMatrixA γ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp only [star_trivial, cnSymMatrixA_apply, cnMatrixA_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases hadj : (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ)
    · have hadj' : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := hadj.symm
      simp [hadj, hadj', mul_neg, inv_mul_cancel₀ (hγ i).ne', inv_mul_cancel₀ (hγ j).ne']
    · have hadj' : ¬ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := fun h ↦ hadj h.symm
      simp [hadj, hadj']

theorem cnSymMatrixA_isStrictlyRowDiagDominant {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 < γ i) :
    (cnSymMatrixA γ).IsStrictlyRowDiagDominant := by
  rw [cnSymMatrixA_def]
  exact (cnMatrixA_isStrictlyRowDiagDominant fun i ↦ (hγ i).le).diagonal_mul
    fun i ↦ inv_ne_zero (hγ i).ne'

theorem cnSymMatrixA_posDef {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 < γ i) :
    (cnSymMatrixA γ).PosDef := by
  refine (cnSymMatrixA_isHermitian hγ).posDef_of_isStrictlyRowDiagDominant ?_
    (cnSymMatrixA_isStrictlyRowDiagDominant hγ)
  intro i
  rw [RCLike.re_to_real, cnSymMatrixA_apply, cnMatrixA_apply,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hi := hγ i
  positivity

/-- Exact equivalence between the Crank–Nicolson finite-difference stencil (`L887-891`) with
homogeneous Dirichlet boundary values and `cnMatrixA γ *ᵥ uNext = cnMatrixB γ *ᵥ uCurr`. -/
theorem cnStencil_eq_mulVec {a : ℝ → ℝ} {Nx Nt : ℕ} {T : ℝ} (hT : 0 < T)
    (uCurr uNext : Fin Nx → ℝ) :
    (∀ j : Fin Nx,
      (uNext j - uCurr j) / gridStepT Nt T =
        (a (xGrid Nx j) / 2) *
          ((extendZero uNext ((j : ℕ) + 2) - 2 * uNext j + extendZero uNext (j : ℕ)) /
              (gridStepX Nx) ^ 2 +
            (extendZero uCurr ((j : ℕ) + 2) - 2 * uCurr j + extendZero uCurr (j : ℕ)) /
              (gridStepX Nx) ^ 2)) ↔
      cnMatrixA (cnGamma a Nx Nt T) *ᵥ uNext = cnMatrixB (cnGamma a Nx Nt T) *ᵥ uCurr := by
  have hdt : gridStepT Nt T ≠ 0 := gridStepT_ne_zero Nt hT
  have hdx : gridStepX Nx ≠ 0 := gridStepX_ne_zero Nx
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [cnMatrixA_mulVec_apply, cnMatrixB_mulVec_apply, cnGamma_def]
  set dt := gridStepT Nt T
  set dx := gridStepX Nx
  set aj := a (xGrid Nx j)
  set g := aj * dt / (2 * dx ^ 2)
  have halg : (aj / 2) *
        ((extendZero uNext ((j : ℕ) + 2) - 2 * uNext j + extendZero uNext (j : ℕ)) / dx ^ 2 +
          (extendZero uCurr ((j : ℕ) + 2) - 2 * uCurr j + extendZero uCurr (j : ℕ)) / dx ^ 2) *
        dt =
      g * (extendZero uNext ((j : ℕ) + 2) - 2 * uNext j + extendZero uNext (j : ℕ)) +
        g * (extendZero uCurr ((j : ℕ) + 2) - 2 * uCurr j + extendZero uCurr (j : ℕ)) := by
    dsimp only [g]; field_simp [hdx]
  rw [div_eq_iff hdt, halg]
  constructor <;> intro h <;> linear_combination h

/-- Time-stepping Crank–Nicolson evolution `u^{n+1} = A⁻¹ B u^n`. -/
def cnEvolution (a : ℝ → ℝ) (Nx Nt : ℕ) (T : ℝ) (u₀ : Fin Nx → ℝ) : ℕ → (Fin Nx → ℝ)
  | 0 => u₀
  | n + 1 =>
    (cnMatrixA (cnGamma a Nx Nt T))⁻¹ *ᵥ
      (cnMatrixB (cnGamma a Nx Nt T) *ᵥ cnEvolution a Nx Nt T u₀ n)

@[simp]
theorem cnEvolution_zero (a : ℝ → ℝ) (Nx Nt : ℕ) (T : ℝ) (u₀ : Fin Nx → ℝ) :
    cnEvolution a Nx Nt T u₀ 0 = u₀ := by rw [cnEvolution]

theorem cnEvolution_succ (a : ℝ → ℝ) (Nx Nt : ℕ) (T : ℝ) (u₀ : Fin Nx → ℝ) (n : ℕ) :
    cnEvolution a Nx Nt T u₀ (n + 1) =
      (cnMatrixA (cnGamma a Nx Nt T))⁻¹ *ᵥ
        (cnMatrixB (cnGamma a Nx Nt T) *ᵥ cnEvolution a Nx Nt T u₀ n) := by rw [cnEvolution]

theorem cnEvolution_mulVec {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (Nx Nt : ℕ) {T : ℝ}
    (hT : 0 < T) (u₀ : Fin Nx → ℝ) (n : ℕ) :
    cnMatrixA (cnGamma a Nx Nt T) *ᵥ cnEvolution a Nx Nt T u₀ (n + 1) =
      cnMatrixB (cnGamma a Nx Nt T) *ᵥ cnEvolution a Nx Nt T u₀ n := by
  have hunit := cnMatrixA_isUnit (fun j ↦ (cnGamma_pos ha Nx Nt hT j).le)
  have hdet : IsUnit (cnMatrixA (cnGamma a Nx Nt T)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [cnEvolution_succ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem cnEvolution_stencil {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (Nx Nt : ℕ) {T : ℝ}
    (hT : 0 < T) (u₀ : Fin Nx → ℝ) (n : ℕ) (j : Fin Nx) :
    (cnEvolution a Nx Nt T u₀ (n + 1) j - cnEvolution a Nx Nt T u₀ n j) / gridStepT Nt T =
      (a (xGrid Nx j) / 2) *
        ((extendZero (cnEvolution a Nx Nt T u₀ (n + 1)) ((j : ℕ) + 2) -
            2 * cnEvolution a Nx Nt T u₀ (n + 1) j +
            extendZero (cnEvolution a Nx Nt T u₀ (n + 1)) (j : ℕ)) / (gridStepX Nx) ^ 2 +
          (extendZero (cnEvolution a Nx Nt T u₀ n) ((j : ℕ) + 2) -
            2 * cnEvolution a Nx Nt T u₀ n j +
            extendZero (cnEvolution a Nx Nt T u₀ n) (j : ℕ)) / (gridStepX Nx) ^ 2) :=
  (cnStencil_eq_mulVec hT (cnEvolution a Nx Nt T u₀ n) (cnEvolution a Nx Nt T u₀ (n + 1))).mpr
    (cnEvolution_mulVec ha Nx Nt hT u₀ n) j

theorem cnEvolution_norm_succ_le {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (Nx Nt : ℕ) {T : ℝ}
    (hT : 0 < T) (u₀ : Fin Nx → ℝ) (n : ℕ) :
    ‖cnEvolution a Nx Nt T u₀ (n + 1)‖ ≤
      ‖cnMatrixB (cnGamma a Nx Nt T) *ᵥ cnEvolution a Nx Nt T u₀ n‖ := by
  rw [cnEvolution_succ]
  exact cnMatrixA_norm_inv_mulVec_le (fun j ↦ (cnGamma_pos ha Nx Nt hT j).le) _

/-! ### 2. Nonlinear Crank–Nicolson system and Newton solver -/

section NonlinearCN

/-- Discrete residual `F(w, wPrev)` of the nonlinear Crank–Nicolson system (`\eqref{discsystem}`,
`Identication_HJ.tex:1098-1102`) with homogeneous Dirichlet boundary conditions. -/
def nlcnResidual {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ)
    (wPrev w : Fin N → ℝ) (j : Fin N) : ℝ :=
  (w j - wPrev j) / dt -
    (a j / 2) * ((extendZero w ((j : ℕ) + 2) - 2 * w j + extendZero w (j : ℕ)) / dx ^ 2 +
      (extendZero wPrev ((j : ℕ) + 2) - 2 * wPrev j + extendZero wPrev (j : ℕ)) / dx ^ 2) +
    (b j / 2) * ((extendZero w ((j : ℕ) + 2) - extendZero w (j : ℕ)) / (2 * dx)) ^ 2

theorem nlcnResidual_def {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ)
    (wPrev w : Fin N → ℝ) (j : Fin N) :
    nlcnResidual a b dx dt wPrev w j =
      (w j - wPrev j) / dt -
        (a j / 2) * ((extendZero w ((j : ℕ) + 2) - 2 * w j + extendZero w (j : ℕ)) / dx ^ 2 +
          (extendZero wPrev ((j : ℕ) + 2) - 2 * wPrev j + extendZero wPrev (j : ℕ)) / dx ^ 2) +
        (b j / 2) * ((extendZero w ((j : ℕ) + 2) - extendZero w (j : ℕ)) / (2 * dx)) ^ 2 := by
  unfold nlcnResidual; rfl

/-- Exact Jacobian matrix `D_w F(w, wPrev)` of the nonlinear Crank–Nicolson system. -/
def nlcnJacobian {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ) (w : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 / dt + a i / dx ^ 2
    else if (j : ℕ) + 1 = (i : ℕ) then
      -a i / (2 * dx ^ 2) -
        b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)
    else if (i : ℕ) + 1 = (j : ℕ) then
      -a i / (2 * dx ^ 2) +
        b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)
    else 0

theorem nlcnJacobian_def {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ) (w : Fin N → ℝ) :
    nlcnJacobian a b dx dt w = Matrix.of fun i j ↦
      if i = j then 1 / dt + a i / dx ^ 2
      else if (j : ℕ) + 1 = (i : ℕ) then
        -a i / (2 * dx ^ 2) -
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)
      else if (i : ℕ) + 1 = (j : ℕ) then
        -a i / (2 * dx ^ 2) +
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)
      else 0 := by unfold nlcnJacobian; rfl

@[simp]
theorem nlcnJacobian_apply {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ) (w : Fin N → ℝ)
    (i j : Fin N) :
    nlcnJacobian a b dx dt w i j =
      if i = j then 1 / dt + a i / dx ^ 2
      else if (j : ℕ) + 1 = (i : ℕ) then
        -a i / (2 * dx ^ 2) -
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)
      else if (i : ℕ) + 1 = (j : ℕ) then
        -a i / (2 * dx ^ 2) +
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)
      else 0 := by unfold nlcnJacobian; rfl

private lemma nlcnJacobian_eq_tridiag {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ) (w : Fin N → ℝ) :
    nlcnJacobian a b dx dt w =
      tridiagMatrix
        (fun i ↦ -a i / (2 * dx ^ 2) -
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2))
        (fun i ↦ 1 / dt + a i / dx ^ 2)
        (fun i ↦ -a i / (2 * dx ^ 2) +
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)) := by
  ext i j; simp [tridiagMatrix]

theorem nlcnJacobian_mulVec_apply {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ) (w h : Fin N → ℝ)
    (i : Fin N) :
    (nlcnJacobian a b dx dt w *ᵥ h) i =
      (-a i / (2 * dx ^ 2) -
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)) *
          extendZero h (i : ℕ) +
        (1 / dt + a i / dx ^ 2) * h i +
        (-a i / (2 * dx ^ 2) +
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)) *
          extendZero h ((i : ℕ) + 2) := by
  rw [nlcnJacobian_eq_tridiag, tridiagMatrix_mulVec_apply]

private def extendZeroCLM {N : ℕ} (k : ℕ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  match k with
  | 0 => 0
  | m + 1 => if hm : m < N then ContinuousLinearMap.proj (R := ℝ) ⟨m, hm⟩ else 0

private lemma extendZeroCLM_apply {N : ℕ} (k : ℕ) (w : Fin N → ℝ) :
    extendZeroCLM k w = extendZero w k := by
  cases k with
  | zero => simp [extendZeroCLM]
  | succ m => by_cases hm : m < N <;> simp [extendZeroCLM, hm, Nat.not_lt.mp]

theorem nlcnResidual_hasFDerivAt {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ) (wPrev w : Fin N → ℝ) :
    HasFDerivAt (nlcnResidual a b dx dt wPrev)
      (nlcnJacobian a b dx dt w).mulVecLin.toContinuousLinearMap w := by
  let L : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (nlcnJacobian a b dx dt w).mulVecLin.toContinuousLinearMap
  have hpi : (nlcnJacobian a b dx dt w).mulVecLin.toContinuousLinearMap =
      ContinuousLinearMap.pi L := by ext h i; simp [L]
  rw [hpi, hasFDerivAt_pi]
  intro i
  let wi : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  let wL : (Fin N → ℝ) →L[ℝ] ℝ := extendZeroCLM (i : ℕ)
  let wR : (Fin N → ℝ) →L[ℝ] ℝ := extendZeroCLM ((i : ℕ) + 2)
  let cPrev : ℝ :=
    (extendZero wPrev ((i : ℕ) + 2) - 2 * wPrev i + extendZero wPrev (i : ℕ)) / dx ^ 2
  let t1 : (Fin N → ℝ) → ℝ := fun u ↦ dt⁻¹ * (u i - wPrev i)
  let t2 : (Fin N → ℝ) → ℝ := fun u ↦
    (a i / 2) * (dx ^ 2)⁻¹ * (extendZero u ((i : ℕ) + 2) - 2 * u i + extendZero u (i : ℕ)) +
      (a i / 2) * cPrev
  let gradU : (Fin N → ℝ) → ℝ := fun u ↦
    (2 * dx)⁻¹ * (extendZero u ((i : ℕ) + 2) - extendZero u (i : ℕ))
  let t3 : (Fin N → ℝ) → ℝ := fun u ↦ (b i / 2) * (gradU u * gradU u)
  have hcoord : (fun u ↦ nlcnResidual a b dx dt wPrev u i) = fun u ↦ t1 u - t2 u + t3 u := by
    ext u; rw [nlcnResidual_def]; dsimp only [t1, t2, t3, gradU, cPrev]; ring
  have ht1 : HasFDerivAt t1 (dt⁻¹ • wi) w := by
    simpa [t1, wi, div_eq_inv_mul] using
      ((wi.hasFDerivAt.sub (hasFDerivAt_const (wPrev i) w)).const_mul dt⁻¹)
  have ht2 : HasFDerivAt t2 (((a i / 2) * (dx ^ 2)⁻¹) • (wR - (2 : ℝ) • wi + wL)) w := by
    have hinner : HasFDerivAt
        (fun u ↦ extendZero u ((i : ℕ) + 2) - 2 * u i + extendZero u (i : ℕ))
        (wR - (2 : ℝ) • wi + wL) w := by
      have hlin : (fun u ↦ extendZero u ((i : ℕ) + 2) - 2 * u i + extendZero u (i : ℕ)) =
          fun u ↦ wR u - 2 * wi u + wL u := by ext u; simp [wR, wL, wi, extendZeroCLM_apply]
      rw [hlin]; exact (wR.hasFDerivAt.sub (wi.hasFDerivAt.const_mul 2)).add wL.hasFDerivAt
    exact (hinner.const_mul ((a i / 2) * (dx ^ 2)⁻¹)).add_const ((a i / 2) * cPrev)
  have hgradU : HasFDerivAt gradU ((2 * dx)⁻¹ • (wR - wL)) w := by
    have hlin : gradU = fun u ↦ (2 * dx)⁻¹ * (wR u - wL u) := by
      ext u; simp [gradU, wR, wL, extendZeroCLM_apply]
    rw [hlin]; exact (wR.hasFDerivAt.sub wL.hasFDerivAt).const_mul (2 * dx)⁻¹
  have ht3 : HasFDerivAt t3
      ((b i / 2) • (gradU w • ((2 * dx)⁻¹ • (wR - wL)) +
        gradU w • ((2 * dx)⁻¹ • (wR - wL)))) w :=
    (hgradU.mul hgradU).const_mul (b i / 2)
  have hL : dt⁻¹ • wi - ((a i / 2) * (dx ^ 2)⁻¹) • (wR - (2 : ℝ) • wi + wL) +
      (b i / 2) • (gradU w • ((2 * dx)⁻¹ • (wR - wL)) +
        gradU w • ((2 * dx)⁻¹ • (wR - wL))) = L i := by
    ext h
    simp only [L, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, nlcnJacobian_mulVec_apply, wi, wR, wL, extendZeroCLM_apply,
      smul_eq_mul]
    dsimp only [gradU]; ring
  rw [hcoord, ← hL]; exact (ht1.sub ht2).add ht3

theorem nlcnJacobian_rowDomMargin_pos {N : ℕ} {a b : Fin N → ℝ} {dx dt : ℝ} {w : Fin N → ℝ}
    (hdt : 0 < dt) (hdx : dx ≠ 0) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j : Fin N,
      |b j * dt * ((extendZero w ((j : ℕ) + 2) - extendZero w (j : ℕ)) / (4 * dx ^ 2))| <
        a j * dt / (2 * dx ^ 2) + 1 / 2)
    (i : Fin N) :
    0 < (nlcnJacobian a b dx dt w).rowDomMargin i := by
  let α : ℝ := a i / (2 * dx ^ 2)
  let β : ℝ := b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)
  have hdx2 : 0 < dx ^ 2 := sq_pos_iff.mpr hdx
  have hα : 0 ≤ α := div_nonneg (ha i) (by positivity)
  have hoff_le : (nlcnJacobian a b dx dt w).offDiagRowSum i ≤ |α + β| + |α - β| := by
    rw [nlcnJacobian_eq_tridiag, tridiagMatrix_offDiagRowSum_eq]
    have hsub : |-a i / (2 * dx ^ 2) -
        b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)| = |α + β| := by
      rw [show -a i / (2 * dx ^ 2) -
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2) =
          -(α + β) by dsimp only [α, β]; ring, abs_neg]
    have hsup : |-a i / (2 * dx ^ 2) +
        b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)| = |α - β| := by
      rw [show -a i / (2 * dx ^ 2) +
          b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2) =
          -(α - β) by dsimp only [α, β]; ring, abs_neg]
    have h1 : (if 0 < (i : ℕ) then |-a i / (2 * dx ^ 2) -
        b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)| else 0) ≤
        |α + β| := by split_ifs <;> [exact hsub.le; exact abs_nonneg _]
    have h2 : (if (i : ℕ) + 1 < N then |-a i / (2 * dx ^ 2) +
        b i * (extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)| else 0) ≤
        |α - β| := by split_ifs <;> [exact hsup.le; exact abs_nonneg _]
    exact add_le_add h1 h2
  have hsum_abs : |α + β| + |α - β| ≤ 2 * α ∨ |α + β| + |α - β| = 2 * |β| := by
    rcases le_or_gt |β| α with hβα | hαβ
    · left
      rw [abs_of_nonneg (by linarith [neg_le_of_abs_le hβα]),
        abs_of_nonneg (by linarith [le_of_abs_le hβα])]
      ring_nf; rfl
    · right
      rcases le_total 0 β with hβ0 | hβ0
      · rw [abs_of_nonneg hβ0] at hαβ ⊢
        rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; ring
      · rw [abs_of_nonpos hβ0] at hαβ ⊢
        rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; ring
  have hβ_lt : dt * |β| < dt * α + 1 / 2 := by
    have hbi := hb i
    have heq1 : b i * dt * ((extendZero w ((i : ℕ) + 2) - extendZero w (i : ℕ)) / (4 * dx ^ 2)) =
        dt * β := by dsimp only [β]; ring
    have heq2 : a i * dt / (2 * dx ^ 2) = dt * α := by dsimp only [α]; ring
    rw [heq1, heq2, abs_mul, abs_of_pos hdt] at hbi; exact hbi
  have h2β_lt : 2 * |β| < 1 / dt + 2 * α := by
    have hmul : dt * (2 * |β|) < dt * (1 / dt + 2 * α) := by
      rw [mul_add, mul_one_div_cancel hdt.ne']; linarith
    exact lt_of_mul_lt_mul_left hmul hdt.le
  have hdiag : ‖nlcnJacobian a b dx dt w i i‖ = 1 / dt + 2 * α := by
    rw [nlcnJacobian_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Real.norm_eq_abs]
    have hpos : 0 < 1 / dt + a i / dx ^ 2 := by have := ha i; positivity
    rw [abs_of_pos hpos]; dsimp only [α]; field_simp [hdx]
  rw [Matrix.rowDomMargin_def, hdiag, sub_pos]
  refine lt_of_le_of_lt hoff_le ?_
  rcases hsum_abs with h2α | h2β
  · exact h2α.trans_lt (by linarith [one_div_pos.mpr hdt])
  · exact h2β.trans_lt h2β_lt

theorem nlcnJacobian_isStrictlyRowDiagDominant {N : ℕ} {a b : Fin N → ℝ} {dx dt : ℝ}
    {w : Fin N → ℝ} (hdt : 0 < dt) (hdx : dx ≠ 0) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j : Fin N,
      |b j * dt * ((extendZero w ((j : ℕ) + 2) - extendZero w (j : ℕ)) / (4 * dx ^ 2))| <
        a j * dt / (2 * dx ^ 2) + 1 / 2) :
    (nlcnJacobian a b dx dt w).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr
    (nlcnJacobian_rowDomMargin_pos hdt hdx ha hb)

theorem nlcnJacobian_isUnit {N : ℕ} {a b : Fin N → ℝ} {dx dt : ℝ} {w : Fin N → ℝ}
    (hdt : 0 < dt) (hdx : dx ≠ 0) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j : Fin N,
      |b j * dt * ((extendZero w ((j : ℕ) + 2) - extendZero w (j : ℕ)) / (4 * dx ^ 2))| <
        a j * dt / (2 * dx ^ 2) + 1 / 2) :
    IsUnit (nlcnJacobian a b dx dt w) :=
  (nlcnJacobian_isStrictlyRowDiagDominant hdt hdx ha hb).isUnit

/-- Single exact Newton step `w - J(w)⁻¹ F(w, wPrev)` for `\eqref{nonlinequ}`. -/
def nlcnNewtonStep {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ)
    (wPrev w : Fin N → ℝ) : Fin N → ℝ :=
  w - (nlcnJacobian a b dx dt w)⁻¹ *ᵥ nlcnResidual a b dx dt wPrev w

theorem nlcnNewtonStep_def {N : ℕ} (a b : Fin N → ℝ) (dx dt : ℝ)
    (wPrev w : Fin N → ℝ) :
    nlcnNewtonStep a b dx dt wPrev w =
      w - (nlcnJacobian a b dx dt w)⁻¹ *ᵥ nlcnResidual a b dx dt wPrev w := by
  unfold nlcnNewtonStep; rfl

theorem nlcnJacobian_mulVec_sub_nlcnNewtonStep {N : ℕ} {a b : Fin N → ℝ} {dx dt : ℝ}
    {wPrev w : Fin N → ℝ} (hdt : 0 < dt) (hdx : dx ≠ 0) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j : Fin N,
      |b j * dt * ((extendZero w ((j : ℕ) + 2) - extendZero w (j : ℕ)) / (4 * dx ^ 2))| <
        a j * dt / (2 * dx ^ 2) + 1 / 2) :
    nlcnJacobian a b dx dt w *ᵥ (w - nlcnNewtonStep a b dx dt wPrev w) =
      nlcnResidual a b dx dt wPrev w := by
  have hunit := nlcnJacobian_isUnit hdt hdx ha hb
  have hdet : IsUnit (nlcnJacobian a b dx dt w).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [nlcnNewtonStep_def, sub_sub_cancel, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Bounded `Nmax`-step Newton iteration (`Algorithm 2`, `Identication_HJ.tex:1121-1137`). -/
def nlcnNewtonRun {N : ℕ} (a b : Fin N → ℝ) (dx dt ε₁ : ℝ) (Nmax : ℕ)
    (wPrev w₀ : Fin N → ℝ) : ℕ → (Fin N → ℝ)
  | 0 => w₀
  | k + 1 =>
    let w := nlcnNewtonRun a b dx dt ε₁ Nmax wPrev w₀ k
    let _ := Classical.propDecidable (k < Nmax ∧ ‖nlcnResidual a b dx dt wPrev w‖ < ε₁)
    if k < Nmax ∧ ‖nlcnResidual a b dx dt wPrev w‖ < ε₁ then w
    else if k < Nmax then nlcnNewtonStep a b dx dt wPrev w
    else w

@[simp]
theorem nlcnNewtonRun_zero {N : ℕ} (a b : Fin N → ℝ) (dx dt ε₁ : ℝ) (Nmax : ℕ)
    (wPrev w₀ : Fin N → ℝ) :
    nlcnNewtonRun a b dx dt ε₁ Nmax wPrev w₀ 0 = w₀ := by rw [nlcnNewtonRun]

theorem nlcnNewtonRun_succ_of_stop {N : ℕ} (a b : Fin N → ℝ) (dx dt ε₁ : ℝ) (Nmax : ℕ)
    (wPrev w₀ : Fin N → ℝ) {k : ℕ} (hk : k < Nmax)
    (hres : ‖nlcnResidual a b dx dt wPrev (nlcnNewtonRun a b dx dt ε₁ Nmax wPrev w₀ k)‖ < ε₁) :
    nlcnNewtonRun a b dx dt ε₁ Nmax wPrev w₀ (k + 1) =
      nlcnNewtonRun a b dx dt ε₁ Nmax wPrev w₀ k := by
  rw [nlcnNewtonRun]; split_ifs with h
  · rfl
  · exact absurd ⟨hk, hres⟩ h

theorem nlcnNewtonRun_succ_of_step {N : ℕ} (a b : Fin N → ℝ) (dx dt ε₁ : ℝ) (Nmax : ℕ)
    (wPrev w₀ : Fin N → ℝ) {k : ℕ} (hk : k < Nmax)
    (hres : ε₁ ≤ ‖nlcnResidual a b dx dt wPrev (nlcnNewtonRun a b dx dt ε₁ Nmax wPrev w₀ k)‖) :
    nlcnNewtonRun a b dx dt ε₁ Nmax wPrev w₀ (k + 1) =
      nlcnNewtonStep a b dx dt wPrev (nlcnNewtonRun a b dx dt ε₁ Nmax wPrev w₀ k) := by
  rw [nlcnNewtonRun]; split_ifs with h
  · exact absurd h.2 (not_lt.mpr hres)
  · rfl

/-- Counterexample to the literal compiled update in Algorithm 2 lines 7–8
(`Identication_HJ.tex:1130-1131`): solving `\mathcal{J} δw_k = -F(w_k, u^n)` followed by
`w_{k+1} ← w_k - δw_k` (yielding `w_k + \mathcal{J}(w_k)⁻¹ F(w_k, u^n)`) diverges exponentially
away from the unique root `0` on the paper's uniform Crank–Nicolson grid with
`a(x) = x(1 - x)` and Example 3 Hamiltonian `b(x) = (x(1 - x))^2`, whereas the repaired Newton
descent step `nlcnNewtonStep` reaches the exact root in one step. -/
theorem nlcnNewton_literal_sign_diverges :
    let a : ℝ → ℝ := fun x ↦ x * (1 - x)
    let dx : ℝ := gridStepX 1
    let dt : ℝ := gridStepT 1 1
    let aGrid : Fin 1 → ℝ := fun j ↦ a (xGrid 1 j)
    let bGrid : Fin 1 → ℝ := fun j ↦ (xGrid 1 j * (1 - xGrid 1 j)) ^ 2
    let wPrev : Fin 1 → ℝ := 0
    let w₀ : Fin 1 → ℝ := fun _ ↦ 1
    let wLit : ℕ → (Fin 1 → ℝ) := Nat.rec w₀ fun _ w ↦
      w - (nlcnJacobian aGrid bGrid dx dt w)⁻¹ *ᵥ (-nlcnResidual aGrid bGrid dx dt wPrev w)
    IsDegenerateWeight a ∧
    nlcnResidual aGrid bGrid dx dt wPrev 0 = 0 ∧
    (∀ w : Fin 1 → ℝ, nlcnResidual aGrid bGrid dx dt wPrev w = 0 → w = 0) ∧
    nlcnNewtonStep aGrid bGrid dx dt wPrev w₀ = 0 ∧
    (∀ k : ℕ,
      IsUnit (nlcnJacobian aGrid bGrid dx dt (wLit k)) ∧
      nlcnJacobian aGrid bGrid dx dt (wLit k) *ᵥ (wLit k - wLit (k + 1)) =
        -nlcnResidual aGrid bGrid dx dt wPrev (wLit k) ∧
      wLit k 0 = (2 : ℝ) ^ k ∧
      ‖nlcnResidual aGrid bGrid dx dt wPrev (wLit k)‖ = 3 * (2 : ℝ) ^ k ∧
      ∀ ε₁ ≤ 3, ¬ ‖nlcnResidual aGrid bGrid dx dt wPrev (wLit k)‖ < ε₁) := by
  intro a dx dt aGrid bGrid wPrev w₀ wLit
  have ha : IsDegenerateWeight a :=
    ⟨by fun_prop, fun x hx ↦ mul_pos hx.1 (sub_pos.mpr hx.2), by norm_num, by norm_num⟩
  have hdx_val : dx = 1 / 2 := by rw [show dx = gridStepX 1 from rfl, gridStepX_def]; norm_num
  have hdt_val : dt = 1 / 2 := by rw [show dt = gridStepT 1 1 from rfl, gridStepT_def]; norm_num
  have ha0 : aGrid 0 = 1 / 4 := by
    rw [show aGrid 0 = a (xGrid 1 0) from rfl, xGrid_def, gridStepX_def]; norm_num [a]
  have hres_eq : ∀ w : Fin 1 → ℝ, nlcnResidual aGrid bGrid dx dt wPrev w = (3 : ℝ) • w := by
    intro w
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [nlcnResidual_def, Pi.smul_apply, smul_eq_mul, hdx_val, hdt_val, ha0]
    dsimp only [wPrev]
    simp only [Fin.val_zero, Nat.zero_add, extendZero_zero,
      extendZero_succ_of_le w (by omega : 1 ≤ 1),
      extendZero_succ_of_le (0 : Fin 1 → ℝ) (by omega : 1 ≤ 1), Pi.zero_apply]
    ring
  have hjac_mul : ∀ w v : Fin 1 → ℝ, nlcnJacobian aGrid bGrid dx dt w *ᵥ v = (3 : ℝ) • v := by
    intro w v
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [nlcnJacobian_mulVec_apply, Pi.smul_apply, smul_eq_mul, hdx_val, hdt_val, ha0]
    simp only [Fin.val_zero, Nat.zero_add, extendZero_zero,
      extendZero_succ_of_le v (by omega : 1 ≤ 1)]
    ring
  have hunit : ∀ w : Fin 1 → ℝ, IsUnit (nlcnJacobian aGrid bGrid dx dt w) := fun w ↦ by
    refine nlcnJacobian_isUnit (hdt := by norm_num [hdt_val]) (hdx := by norm_num [hdx_val])
      (fun j ↦ by have hj : j = 0 := Subsingleton.elim j 0; subst hj; norm_num [ha0])
      (fun j ↦ ?_)
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [Fin.val_zero, Nat.zero_add, extendZero_zero,
      extendZero_succ_of_le w (by omega : 1 ≤ 1), sub_self, zero_div, mul_zero, abs_zero]
    rw [hdx_val, hdt_val, ha0]
    norm_num
  have hF_zero : nlcnResidual aGrid bGrid dx dt wPrev 0 = 0 := by rw [hres_eq, smul_zero]
  have huniq : ∀ w : Fin 1 → ℝ, nlcnResidual aGrid bGrid dx dt wPrev w = 0 → w = 0 := fun w hw ↦ by
    rw [hres_eq] at hw
    exact (smul_eq_zero.mp hw).resolve_left (by norm_num)
  have hstep_exact : nlcnNewtonStep aGrid bGrid dx dt wPrev w₀ = 0 := by
    rw [nlcnNewtonStep_def, hres_eq, ← hjac_mul w₀ w₀, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit w₀)),
      Matrix.one_mulVec, sub_self]
  have hlit_step : ∀ w : Fin 1 → ℝ,
      w - (nlcnJacobian aGrid bGrid dx dt w)⁻¹ *ᵥ (-nlcnResidual aGrid bGrid dx dt wPrev w) =
        (2 : ℝ) • w := fun w ↦ by
    rw [hres_eq, ← hjac_mul w w, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit w)),
      Matrix.one_mulVec, sub_neg_eq_add, ← two_smul ℝ w]
  have hwLit_eq : ∀ k : ℕ, wLit k = ((2 : ℝ) ^ k) • w₀ := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ k ih =>
      change wLit k - (nlcnJacobian aGrid bGrid dx dt (wLit k))⁻¹ *ᵥ
        (-nlcnResidual aGrid bGrid dx dt wPrev (wLit k)) = ((2 : ℝ) ^ (k + 1)) • w₀
      rw [hlit_step, ih, smul_smul, pow_succ']
  refine ⟨ha, hF_zero, huniq, hstep_exact, fun k ↦ ?_⟩
  have hJk := hunit (wLit k)
  have hdetk : IsUnit (nlcnJacobian aGrid bGrid dx dt (wLit k)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hJk
  have hpde : nlcnJacobian aGrid bGrid dx dt (wLit k) *ᵥ (wLit k - wLit (k + 1)) =
      -nlcnResidual aGrid bGrid dx dt wPrev (wLit k) := by
    change nlcnJacobian aGrid bGrid dx dt (wLit k) *ᵥ
      (wLit k - (wLit k - (nlcnJacobian aGrid bGrid dx dt (wLit k))⁻¹ *ᵥ
        (-nlcnResidual aGrid bGrid dx dt wPrev (wLit k)))) =
      -nlcnResidual aGrid bGrid dx dt wPrev (wLit k)
    rw [sub_sub_cancel, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetk, Matrix.one_mulVec]
  have hval : wLit k 0 = (2 : ℝ) ^ k := by rw [hwLit_eq k, Pi.smul_apply, smul_eq_mul]; simp [w₀]
  have hres_norm : ‖nlcnResidual aGrid bGrid dx dt wPrev (wLit k)‖ = 3 * (2 : ℝ) ^ k := by
    rw [hres_eq, hwLit_eq k, smul_smul, Pi.norm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, Pi.smul_apply,
      smul_eq_mul, w₀, mul_one, coe_nnNorm, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤
        3 * (2 : ℝ) ^ k)]
  refine ⟨hJk, hpde, hval, hres_norm, fun ε₁ hε₁ hlt ↦ ?_⟩
  rw [hres_norm] at hlt
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith

end NonlinearCN

end Papers.arxiv_2603_09509
