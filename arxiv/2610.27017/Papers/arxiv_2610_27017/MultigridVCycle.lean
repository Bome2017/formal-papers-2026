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

public import Papers.arxiv_2610_27017.TwoGridZeroDiffusion

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.Normed

/-!
# Multilevel Galerkin V-Cycle, Work Complexity, and Relative Residual Stopping

Formalizes the recursive multilevel Galerkin V-cycle algorithm with 2D full-weighting restriction
and prolongation, pre- and post-smoothing weighted Jacobi relaxation with shared parameter
$\omega$, the 2D geometric coarsening hierarchy with coarsest-level matrix order threshold
$\le 1000$, linear $O(N_0^2)$ arithmetic work complexity, Galerkin $A$-self-adjointness and
one-coarse-level Ruge–Stüben energy contraction, and the relative $\ell^\infty$ residual stopping
criterion $\mathrm{RRES} = \|Au - b\|_\infty / \|b\|_\infty \le 10^{-7}$ from
`Fde_arxiv.tex` (`arXiv:2610.27017v1`, Sections 3 and 5), under
standard Lean axioms.

## Main declarations

1. **2D Geometric Coarsening Hierarchy, Coarsest-Level Order $\le 1000$, and $O(N_0^2)$ Work**:
   `vCycleGridSize`, `vCycleDOF`, `four_mul_vCycleDOF_succ_le`, `isGeometricCoarsening_vCycleDOF`,
   `isGeometricCoarsening_vCycleDOF_four_of_odd`, `vCycleWork_vCycleDOF_le`,
   `IsAdmissibleCoarsestLevel`, `vCycleWork_vCycleDOF_le_of_admissible`, and concrete minimal
   coarsest-level verifications `isAdmissibleCoarsestLevel_64_2`, `isAdmissibleCoarsestLevel_128_3`,
   `isAdmissibleCoarsestLevel_256_4`, `isAdmissibleCoarsestLevel_512_5`.
2. **Recursive Multilevel Galerkin V-Cycle Solver and Error Propagator**:
   `vCycleErrorMatrix`, `vCycleSolve`, `posDef_fullWeighting2D_coarse`, `vCycleSolve_zero_eq_sol`,
   `vCycleSolve_sub_sol`, `vCycleSolve_fixedPoint`, `vCycleSolve_iterate_sub_sol`,
   `vCycleErrorMatrix_one`, `vCycleErrorMatrix_one_eq_rugeStuben_mul`,
   `mul_vCycleErrorMatrix_isSymm`, `mul_vCycleErrorMatrix_eq_transpose_mul`,
   `posSemidef_mul_vCycleErrorMatrix_one`, `weightedJacobiMatrix_energyNorm1_le`,
   `vCycleErrorMatrix_one_energyOpNorm1_le`, `vCycleErrorMatrix_one_convergence`.
3. **Relative $\ell^\infty$ Residual Stopping Criterion and Riesz System Instantiation**:
   `relInfResidual`, `relInfResidual_nonneg`, `relInfResidual_zero_init`,
   `relInfResidual_eq_zero_iff`, `exists_iter_relInfResidual_lt_tol`,
   `exists_vCycleSolve_relInfResidual_lt_tol`,
   `exists_vCycleSolve_relInfResidual_le_ten_pow_neg_seven`, `systemMatrix_vCycleSolve_sub_sol`,
   `systemMatrix_mul_vCycleErrorMatrix_isSymm`,
   `exists_systemMatrix_vCycleSolve_relInfResidual_lt_tol`, `exists_vCycle_fin_three_witness`.

## Source correspondence

- `Fde_arxiv.tex` (`arXiv:2610.27017v1`):
  - Section 3 (`\label{TGM}`, lines 616–672: weighted Jacobi update, 2D full-weighting transfer
    $I_h^H = P \otimes P$, $I_H^h = (I_h^H)^T$, Galerkin coarse operator $A_H = I_h^H A I_H^h$,
    Table 1): `vCycleErrorMatrix`, `vCycleSolve`, `vCycleErrorMatrix_one`,
    `vCycleErrorMatrix_one_eq_rugeStuben_mul`.
  - Section 5 (`\label{Sec5}`, lines 1321–1340: recursive V-cycle with coarsest order $\le 1000$,
    one pre/post weighted Jacobi step with shared $\omega$, $N \in \{64, 128, 256, 512\}$):
    `vCycleGridSize`, `vCycleDOF`, `isGeometricCoarsening_vCycleDOF`, `vCycleWork_vCycleDOF_le`,
    `IsAdmissibleCoarsestLevel`, `isAdmissibleCoarsestLevel_64_2`,
    `isAdmissibleCoarsestLevel_128_3`, `isAdmissibleCoarsestLevel_256_4`,
    `isAdmissibleCoarsestLevel_512_5`, `vCycleSolve_sub_sol`, `vCycleSolve_fixedPoint`,
    `mul_vCycleErrorMatrix_isSymm`, `vCycleErrorMatrix_one_convergence`,
    `systemMatrix_vCycleSolve_sub_sol`.
  - Section 3 Example (`lines 1105–1110`) and Section 5 (`lines 1336–1340`: zero initial iterate
    and stopping criterion $\mathrm{RRES} = \|Au - b\|_\infty / \|b\|_\infty \le 10^{-7}$):
    `relInfResidual`, `relInfResidual_zero_init`, `relInfResidual_eq_zero_iff`,
    `exists_iter_relInfResidual_lt_tol`, `exists_vCycleSolve_relInfResidual_lt_tol`,
    `exists_vCycleSolve_relInfResidual_le_ten_pow_neg_seven`.

## Formalization Notes

None.
-/

public section

open Filter PaperLib
open scoped BigOperators ENNReal Kronecker Matrix Topology

namespace Papers.arxiv_2610_27017

/-! ### 1. 2D Geometric Coarsening Hierarchy, Coarsest-Level Order, and Linear V-Cycle Work -/

section CoarseningAndWork

/-- One-dimensional interior grid size `N₀ / 2 ^ k` at level `k` of the 2D coarsening hierarchy. -/
def vCycleGridSize (N₀ k : ℕ) : ℕ := N₀ / 2 ^ k

/-- Definitional unfolding of `vCycleGridSize`. -/
theorem vCycleGridSize_def (N₀ k : ℕ) : vCycleGridSize N₀ k = N₀ / 2 ^ k := by rfl

@[simp, grind =]
theorem vCycleGridSize_apply (N₀ k : ℕ) : vCycleGridSize N₀ k = N₀ / 2 ^ k := by rfl

/-- At the finest level `k = 0`, `vCycleGridSize N₀ 0` equals `N₀`. -/
theorem vCycleGridSize_zero (N₀ : ℕ) : vCycleGridSize N₀ 0 = N₀ := by simp

/-- Single-level integer-halving recurrence `vCycleGridSize N₀ (k + 1) = vCycleGridSize N₀ k / 2`.
-/
theorem vCycleGridSize_succ (N₀ k : ℕ) :
    vCycleGridSize N₀ (k + 1) = vCycleGridSize N₀ k / 2 := by
  rw [vCycleGridSize_apply, vCycleGridSize_apply, pow_succ, Nat.div_div_eq_div_mul]

/-- Shift identity: coarsening `j` further levels from level `k` agrees with level `k + j`. -/
theorem vCycleGridSize_shift (N₀ k j : ℕ) :
    vCycleGridSize (vCycleGridSize N₀ k) j = vCycleGridSize N₀ (k + j) := by
  rw [vCycleGridSize_apply, vCycleGridSize_apply, vCycleGridSize_apply, pow_add,
    Nat.div_div_eq_div_mul]

/-- The grid-size sequence `k ↦ vCycleGridSize N₀ k` is antitone in the level index `k`. -/
theorem vCycleGridSize_antitone (N₀ : ℕ) : Antitone (vCycleGridSize N₀) := fun _ _ hk ↦ by
  rw [vCycleGridSize_apply, vCycleGridSize_apply]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hk) (by positivity)

/-- Two-dimensional degree-of-freedom count `(vCycleGridSize N₀ k) ^ 2` at level `k`. -/
def vCycleDOF (N₀ k : ℕ) : ℕ := (vCycleGridSize N₀ k) ^ 2

/-- Definitional unfolding of `vCycleDOF`. -/
theorem vCycleDOF_def (N₀ k : ℕ) : vCycleDOF N₀ k = (vCycleGridSize N₀ k) ^ 2 := by rfl

@[simp, grind =]
theorem vCycleDOF_apply (N₀ k : ℕ) : vCycleDOF N₀ k = (N₀ / 2 ^ k) ^ 2 := by rfl

/-- At the finest level `k = 0`, `vCycleDOF N₀ 0` equals `N₀ ^ 2`. -/
theorem vCycleDOF_zero (N₀ : ℕ) : vCycleDOF N₀ 0 = N₀ ^ 2 := by simp

/-- Factor-of-4 degree-of-freedom reduction `4 * vCycleDOF N₀ (k + 1) ≤ vCycleDOF N₀ k`. -/
theorem four_mul_vCycleDOF_succ_le (N₀ k : ℕ) :
    4 * vCycleDOF N₀ (k + 1) ≤ vCycleDOF N₀ k := by
  rw [vCycleDOF_def, vCycleDOF_def, vCycleGridSize_succ]
  set m := vCycleGridSize N₀ k
  calc 4 * (m / 2) ^ 2 = (2 * (m / 2)) ^ 2 := by ring
    _ ≤ m ^ 2 := Nat.pow_le_pow_left (Nat.mul_div_le m 2) 2

private lemma vCycleDOF_cast_le_geom (N₀ k : ℕ) :
    (vCycleDOF N₀ k : ℝ) ≤ (N₀ : ℝ) ^ 2 * (1 / 4 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (4 : ℝ) * (vCycleDOF N₀ (k + 1) : ℝ) ≤ (vCycleDOF N₀ k : ℝ) := by
      exact_mod_cast four_mul_vCycleDOF_succ_le N₀ k
    calc (vCycleDOF N₀ (k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (vCycleDOF N₀ k : ℝ) := by linarith
      _ ≤ (1 / 4 : ℝ) * ((N₀ : ℝ) ^ 2 * (1 / 4 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (N₀ : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- For `C_m ∈ (1, 4)` and nonempty intermediate grids, `vCycleDOF N₀` satisfies
`Matrix.IsGeometricCoarsening C_m L (vCycleDOF N₀)`. -/
theorem isGeometricCoarsening_vCycleDOF {N₀ L : ℕ} {C_m : ℝ}
    (hC₁ : 1 < C_m) (hC₄ : C_m < 4) (hgrid : ∀ k < L, 0 < vCycleGridSize N₀ k) :
    Matrix.IsGeometricCoarsening C_m L (vCycleDOF N₀) := by
  refine ⟨hC₁, fun k hk ↦ ?_⟩
  have hg_pos : 0 < vCycleDOF N₀ k := by rw [vCycleDOF_def]; exact pow_pos (hgrid k hk) 2
  have hstep : (4 : ℝ) * (vCycleDOF N₀ (k + 1) : ℝ) ≤ (vCycleDOF N₀ k : ℝ) := by
    exact_mod_cast four_mul_vCycleDOF_succ_le N₀ k
  rcases Nat.eq_zero_or_pos (vCycleDOF N₀ (k + 1)) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]; exact Nat.cast_pos.mpr hg_pos
  · have hposR : (0 : ℝ) < (vCycleDOF N₀ (k + 1) : ℝ) := Nat.cast_pos.mpr hpos; nlinarith

/-- When all fine/intermediate 1D grid sizes are odd, `vCycleDOF N₀` satisfies
`Matrix.IsGeometricCoarsening 4 L (vCycleDOF N₀)` with exact factor `4`. -/
theorem isGeometricCoarsening_vCycleDOF_four_of_odd {N₀ L : ℕ}
    (hodd : ∀ k < L, ¬ Even (vCycleGridSize N₀ k)) :
    Matrix.IsGeometricCoarsening 4 L (vCycleDOF N₀) := by
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  have hlt : 4 * vCycleDOF N₀ (k + 1) < vCycleDOF N₀ k := by
    rw [vCycleDOF_def, vCycleDOF_def, vCycleGridSize_succ]
    have hm_mod : vCycleGridSize N₀ k % 2 = 1 := Nat.not_even_iff.mp (hodd k hk)
    calc 4 * (vCycleGridSize N₀ k / 2) ^ 2 = (2 * (vCycleGridSize N₀ k / 2)) ^ 2 := by ring
      _ < vCycleGridSize N₀ k ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  exact_mod_cast hlt

/-- **Linear $O(N_0^2)$ V-cycle work complexity**: for `0 ≤ C_level` and any `C_coarse`, one 2D
V-cycle performs at most `(4 / 3) * C_level * N₀ ^ 2 + C_coarse * vCycleDOF N₀ L` operations. -/
theorem vCycleWork_vCycleDOF_le (N₀ L : ℕ) {C_level : ℝ} (hC_level : 0 ≤ C_level) (C_coarse : ℝ) :
    Matrix.vCycleWork L (vCycleDOF N₀) C_level C_coarse ≤
      (4 / 3) * C_level * (N₀ ^ 2 : ℝ) + C_coarse * (vCycleDOF N₀ L : ℝ) := by
  rw [Matrix.vCycleWork_def]
  have hgeom : ∑ k ∈ Finset.range L, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1),
      show ((1 / 4 : ℝ) ^ L - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ L) by ring]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) L]
  have hsum : ∑ k ∈ Finset.range L, C_level * (vCycleDOF N₀ k : ℝ) ≤
      (4 / 3) * C_level * (N₀ : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.range L, C_level * (vCycleDOF N₀ k : ℝ)
      _ ≤ ∑ k ∈ Finset.range L, C_level * ((N₀ : ℝ) ^ 2 * (1 / 4 : ℝ) ^ k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (vCycleDOF_cast_le_geom N₀ k) hC_level
      _ = C_level * (N₀ : ℝ) ^ 2 * ∑ k ∈ Finset.range L, (1 / 4 : ℝ) ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ C_level * (N₀ : ℝ) ^ 2 * (4 / 3) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC_level (by positivity))
      _ = (4 / 3) * C_level * (N₀ : ℝ) ^ 2 := by ring
  linarith

/-- Admissibility predicate for coarsest V-cycle level `L`: matrix order `vCycleDOF N₀ L ≤ 1000`
with nonempty coarsest grid `0 < vCycleGridSize N₀ L`. -/
def IsAdmissibleCoarsestLevel (N₀ L : ℕ) : Prop :=
  vCycleDOF N₀ L ≤ 1000 ∧ 0 < vCycleGridSize N₀ L

/-- Definitional unfolding of `IsAdmissibleCoarsestLevel`. -/
theorem isAdmissibleCoarsestLevel_def (N₀ L : ℕ) :
    IsAdmissibleCoarsestLevel N₀ L ↔ vCycleDOF N₀ L ≤ 1000 ∧ 0 < vCycleGridSize N₀ L := by rfl

@[simp, grind =]
theorem isAdmissibleCoarsestLevel_iff (N₀ L : ℕ) :
    IsAdmissibleCoarsestLevel N₀ L ↔ vCycleDOF N₀ L ≤ 1000 ∧ 0 < vCycleGridSize N₀ L := by rfl

/-- Any admissible coarsest level `L` implies geometric coarsening for every `C_m ∈ (1, 4)`. -/
theorem IsAdmissibleCoarsestLevel.isGeometricCoarsening {N₀ L : ℕ}
    (hAdm : IsAdmissibleCoarsestLevel N₀ L) {C_m : ℝ} (hC₁ : 1 < C_m) (hC₄ : C_m < 4) :
    Matrix.IsGeometricCoarsening C_m L (vCycleDOF N₀) :=
  isGeometricCoarsening_vCycleDOF hC₁ hC₄ fun _ hk ↦
    lt_of_lt_of_le hAdm.2 (vCycleGridSize_antitone N₀ hk.le)

/-- Under `IsAdmissibleCoarsestLevel N₀ L`, `0 ≤ C_level`, and `0 ≤ C_coarse`, one V-cycle costs
at most `(4 / 3) * C_level * N₀ ^ 2 + 1000 * C_coarse`. -/
theorem vCycleWork_vCycleDOF_le_of_admissible {N₀ L : ℕ}
    (hAdm : IsAdmissibleCoarsestLevel N₀ L) {C_level C_coarse : ℝ}
    (hC_level : 0 ≤ C_level) (hC_coarse : 0 ≤ C_coarse) :
    Matrix.vCycleWork L (vCycleDOF N₀) C_level C_coarse ≤
      (4 / 3) * C_level * (N₀ ^ 2 : ℝ) + 1000 * C_coarse := by
  have h1 := vCycleWork_vCycleDOF_le N₀ L hC_level C_coarse
  have h2 : (vCycleDOF N₀ L : ℝ) ≤ 1000 := by exact_mod_cast hAdm.1
  nlinarith

/-- For `N₀ = 64`, `L = 2` is the first admissible coarsest level (`16 × 16`, order `256 ≤ 1000`).
-/
theorem isAdmissibleCoarsestLevel_64_2 :
    vCycleGridSize 64 2 = 16 ∧ vCycleDOF 64 2 = 256 ∧ IsAdmissibleCoarsestLevel 64 2 ∧
      ∀ k < 2, ¬ IsAdmissibleCoarsestLevel 64 k := by
  refine ⟨by decide, by decide, by simp, fun k hk ↦ ?_⟩; interval_cases k <;> simp

/-- For `N₀ = 128`, `L = 3` is the first admissible coarsest level (`16 × 16`, order `256 ≤ 1000`).
-/
theorem isAdmissibleCoarsestLevel_128_3 :
    vCycleGridSize 128 3 = 16 ∧ vCycleDOF 128 3 = 256 ∧ IsAdmissibleCoarsestLevel 128 3 ∧
      ∀ k < 3, ¬ IsAdmissibleCoarsestLevel 128 k := by
  refine ⟨by decide, by decide, by simp, fun k hk ↦ ?_⟩; interval_cases k <;> simp

/-- For `N₀ = 256`, `L = 4` is the first admissible coarsest level (`16 × 16`, order `256 ≤ 1000`).
-/
theorem isAdmissibleCoarsestLevel_256_4 :
    vCycleGridSize 256 4 = 16 ∧ vCycleDOF 256 4 = 256 ∧ IsAdmissibleCoarsestLevel 256 4 ∧
      ∀ k < 4, ¬ IsAdmissibleCoarsestLevel 256 k := by
  refine ⟨by decide, by decide, by simp, fun k hk ↦ ?_⟩; interval_cases k <;> simp

/-- For `N₀ = 512`, `L = 5` is the first admissible coarsest level (`16 × 16`, order `256 ≤ 1000`).
-/
theorem isAdmissibleCoarsestLevel_512_5 :
    vCycleGridSize 512 5 = 16 ∧ vCycleDOF 512 5 = 256 ∧ IsAdmissibleCoarsestLevel 512 5 ∧
      ∀ k < 5, ¬ IsAdmissibleCoarsestLevel 512 k := by
  refine ⟨by decide, by decide, by simp, fun k hk ↦ ?_⟩; interval_cases k <;> simp

end CoarseningAndWork

/-! ### 2. Recursive Multilevel Galerkin V-Cycle Solver and Error Propagator -/

section MultilevelVCycle

/-- Recursive `L`-level Galerkin V-cycle error matrix on `Fin N × Fin N` with 2D full-weighting
restriction `R = Matrix.fullWeighting2D N`, prolongation `P = Rᵀ`, coarse matrix `R * A * P`, and
one pre-smoothing plus one post-smoothing weighted Jacobi step with parameter `ω`. -/
noncomputable def vCycleErrorMatrix :
    (_L N : ℕ) → Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ → ℝ →
      Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ
  | 0, _, _, _ => 0
  | L + 1, N, A, ω =>
    Matrix.weightedJacobiMatrix A ω *
      (1 - (Matrix.fullWeighting2D N)ᵀ *
        (1 - vCycleErrorMatrix L (N / 2)
          (Matrix.fullWeighting2D N * A * (Matrix.fullWeighting2D N)ᵀ) ω) *
        (Matrix.fullWeighting2D N * A * (Matrix.fullWeighting2D N)ᵀ)⁻¹ *
        Matrix.fullWeighting2D N * A) *
      Matrix.weightedJacobiMatrix A ω

@[simp, grind =]
theorem vCycleErrorMatrix_zero (N : ℕ) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) (ω : ℝ) :
    vCycleErrorMatrix 0 N A ω = 0 := by rfl

/-- Recursive step expansion of `vCycleErrorMatrix`. -/
theorem vCycleErrorMatrix_succ (L N : ℕ) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) (ω : ℝ) :
    vCycleErrorMatrix (L + 1) N A ω =
      Matrix.weightedJacobiMatrix A ω *
        (1 - (Matrix.fullWeighting2D N)ᵀ *
          (1 - vCycleErrorMatrix L (N / 2)
            (Matrix.fullWeighting2D N * A * (Matrix.fullWeighting2D N)ᵀ) ω) *
          (Matrix.fullWeighting2D N * A * (Matrix.fullWeighting2D N)ᵀ)⁻¹ *
          Matrix.fullWeighting2D N * A) *
        Matrix.weightedJacobiMatrix A ω := by rfl

/-- Recursive `L`-level inhomogeneous Galerkin V-cycle solver step for `A *ᵥ u = b`: exact inverse
solve at `L = 0`, and pre-smoothing, full-weighting residual restriction, recursive coarse V-cycle
from zero initial guess, prolongation correction, and post-smoothing at `L + 1`. -/
noncomputable def vCycleSolve :
    (_L N : ℕ) → Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ → ℝ →
      (Fin N × Fin N → ℝ) → (Fin N × Fin N → ℝ) → (Fin N × Fin N → ℝ)
  | 0, _, A, _, b, _ => A⁻¹ *ᵥ b
  | L + 1, N, A, ω, b, u =>
    weightedJacobiStep A ω b
      (weightedJacobiStep A ω b u +
        (Matrix.fullWeighting2D N)ᵀ *ᵥ
          vCycleSolve L (N / 2) (Matrix.fullWeighting2D N * A * (Matrix.fullWeighting2D N)ᵀ) ω
            (Matrix.fullWeighting2D N *ᵥ (b - A *ᵥ weightedJacobiStep A ω b u)) 0)

@[simp, grind =]
theorem vCycleSolve_zero (N : ℕ) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) (ω : ℝ)
    (b u : Fin N × Fin N → ℝ) : vCycleSolve 0 N A ω b u = A⁻¹ *ᵥ b := by rfl

/-- Recursive step expansion of `vCycleSolve`. -/
theorem vCycleSolve_succ (L N : ℕ) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) (ω : ℝ)
    (b u : Fin N × Fin N → ℝ) :
    vCycleSolve (L + 1) N A ω b u =
      weightedJacobiStep A ω b
        (weightedJacobiStep A ω b u +
          (Matrix.fullWeighting2D N)ᵀ *ᵥ
            vCycleSolve L (N / 2) (Matrix.fullWeighting2D N * A * (Matrix.fullWeighting2D N)ᵀ) ω
              (Matrix.fullWeighting2D N *ᵥ (b - A *ᵥ weightedJacobiStep A ω b u)) 0) := by rfl

/-- Positive definiteness is preserved by 2D full-weighting Galerkin coarsening `R * A * Rᵀ`. -/
theorem posDef_fullWeighting2D_coarse {N : ℕ} {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ}
    (hA : A.PosDef) : (Matrix.fullWeighting2D N * A * (Matrix.fullWeighting2D N)ᵀ).PosDef := by
  have h := Matrix.posDef_amgCoarseMatrix hA (Matrix.injective_mulVec_transpose_fullWeighting2D N)
  simpa only [Matrix.amgCoarseMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using h

/-- Exactness of `vCycleSolve` at the coarsest level `L = 0`. -/
theorem vCycleSolve_zero_eq_sol {N : ℕ} {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ}
    (hA : A.PosDef) (ω : ℝ) {b u_sol : Fin N × Fin N → ℝ} (hsol : A *ᵥ u_sol = b)
    (u : Fin N × Fin N → ℝ) : vCycleSolve 0 N A ω b u = u_sol := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  rw [vCycleSolve_zero, ← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- **Exact multilevel V-cycle error recurrence**: for `A.PosDef` and `A *ᵥ u_sol = b`,
`vCycleSolve L N A ω b u - u_sol = vCycleErrorMatrix L N A ω *ᵥ (u - u_sol)`. -/
theorem vCycleSolve_sub_sol (L N : ℕ) {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ}
    (hA : A.PosDef) (ω : ℝ) {b u_sol : Fin N × Fin N → ℝ} (hsol : A *ᵥ u_sol = b)
    (u : Fin N × Fin N → ℝ) :
    vCycleSolve L N A ω b u - u_sol = vCycleErrorMatrix L N A ω *ᵥ (u - u_sol) := by
  induction L generalizing N A b u_sol u with
  | zero =>
    rw [vCycleSolve_zero_eq_sol hA ω hsol u, sub_self, vCycleErrorMatrix_zero, Matrix.zero_mulVec]
  | succ L ih =>
    rw [vCycleSolve_succ, vCycleErrorMatrix_succ]
    set R := Matrix.fullWeighting2D N; set P := Rᵀ; set A_c := R * A * P
    set G := Matrix.weightedJacobiMatrix A ω; set u₁ := weightedJacobiStep A ω b u
    set b_c := R *ᵥ (b - A *ᵥ u₁); set e_c := vCycleSolve L (N / 2) A_c ω b_c 0
    set E_c := vCycleErrorMatrix L (N / 2) A_c ω
    have hAc : A_c.PosDef := posDef_fullWeighting2D_coarse hA
    have hAc_det : IsUnit A_c.det := A_c.isUnit_iff_isUnit_det.mp hAc.isUnit
    set e₁ := u₁ - u_sol
    have he₁ : e₁ = G *ᵥ (u - u_sol) := weightedJacobiStep_sub_sol A ω hsol u
    have hbc_eq : b_c = -(R *ᵥ (A *ᵥ e₁)) := by
      have hr : b - A *ᵥ u₁ = -(A *ᵥ e₁) := by dsimp [e₁]; rw [← hsol, Matrix.mulVec_sub]; abel
      dsimp [b_c]; rw [hr, Matrix.mulVec_neg]
    set e_c_sol := A_c⁻¹ *ᵥ b_c
    have hc_sol : A_c *ᵥ e_c_sol = b_c := by
      dsimp [e_c_sol]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAc_det,
        Matrix.one_mulVec]
    have he_c_ih : e_c - e_c_sol = E_c *ᵥ (0 - e_c_sol) := ih (N / 2) hAc hc_sol 0
    have he_c_eq : e_c = (1 - E_c) *ᵥ e_c_sol := by
      rw [zero_sub, Matrix.mulVec_neg] at he_c_ih
      rw [eq_add_of_sub_eq' he_c_ih, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have he_c_sol_eq : e_c_sol = -(A_c⁻¹ *ᵥ (R *ᵥ (A *ᵥ e₁))) := by
      dsimp [e_c_sol]; rw [hbc_eq, Matrix.mulVec_neg]
    have hPe_c : P *ᵥ e_c = -((P * (1 - E_c) * A_c⁻¹ * R * A) *ᵥ e₁) := by
      rw [he_c_eq, he_c_sol_eq, Matrix.mulVec_neg, Matrix.mulVec_neg]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hu₂ : u₁ + P *ᵥ e_c - u_sol = (1 - P * (1 - E_c) * A_c⁻¹ * R * A) *ᵥ e₁ := by
      rw [hPe_c, Matrix.sub_mulVec, Matrix.one_mulVec]; dsimp [e₁]; abel
    rw [weightedJacobiStep_sub_sol A ω hsol, hu₂, he₁]
    simp only [G, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Fixed-point consistency of `vCycleSolve`**: `u_sol` is a fixed point at every depth `L`. -/
theorem vCycleSolve_fixedPoint (L N : ℕ) {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ}
    (hA : A.PosDef) (ω : ℝ) {b u_sol : Fin N × Fin N → ℝ} (hsol : A *ᵥ u_sol = b) :
    vCycleSolve L N A ω b u_sol = u_sol :=
  sub_eq_zero.mp <| by simpa using vCycleSolve_sub_sol L N hA ω hsol u_sol

/-- Multi-cycle error propagation: `k` cycles propagate initial error by `vCycleErrorMatrix ^ k`. -/
theorem vCycleSolve_iterate_sub_sol (L N : ℕ) {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ}
    (hA : A.PosDef) (ω : ℝ) {b u_sol : Fin N × Fin N → ℝ} (hsol : A *ᵥ u_sol = b)
    (u₀ : Fin N × Fin N → ℝ) (k : ℕ) :
    (vCycleSolve L N A ω b)^[k] u₀ - u_sol =
      (vCycleErrorMatrix L N A ω ^ k) *ᵥ (u₀ - u_sol) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', vCycleSolve_sub_sol L N hA ω hsol, ih,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- **One-coarse-level specialization**: `vCycleErrorMatrix 1 N A ω` equals `twoGridErrorMatrix`. -/
theorem vCycleErrorMatrix_one (N : ℕ) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) (ω : ℝ) :
    vCycleErrorMatrix 1 N A ω =
      Matrix.twoGridErrorMatrix A (Matrix.fullWeighting2D N)ᵀ
        (Matrix.weightedJacobiMatrix A ω) (Matrix.weightedJacobiMatrix A ω) 1 := by
  rw [vCycleErrorMatrix_succ, vCycleErrorMatrix_zero, sub_zero, Matrix.mul_one,
    Matrix.twoGridErrorMatrix_one, Matrix.transpose_transpose, Matrix.amgErrorPropagation_def,
    Matrix.amgCoarseCorrection_def, Matrix.amgCoarseMatrix_def]

/-- Factorization of `vCycleErrorMatrix 1 N A ω` as `rugeStubenTwoGridMatrix * G`. -/
theorem vCycleErrorMatrix_one_eq_rugeStuben_mul (N : ℕ)
    (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) (ω : ℝ) :
    vCycleErrorMatrix 1 N A ω =
      Matrix.rugeStubenTwoGridMatrix A (Matrix.fullWeighting2D N)ᵀ
        (Matrix.weightedJacobiMatrix A ω) * Matrix.weightedJacobiMatrix A ω := by
  rw [vCycleErrorMatrix_one, Matrix.twoGridErrorMatrix_one, Matrix.rugeStubenTwoGridMatrix_def]

private lemma mul_weightedJacobiMatrix_eq_transpose_mul {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (ω : ℝ) :
    A * Matrix.weightedJacobiMatrix A ω = (Matrix.weightedJacobiMatrix A ω)ᵀ * A := by
  have hD : ((Matrix.diagonal A.diag)⁻¹)ᵀ = (Matrix.diagonal A.diag)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.diagonal_transpose]
  rw [Matrix.weightedJacobiMatrix_def, Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_mul, hD, hA.eq,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

private lemma isSymm_one_sub_mul_inv_of_mul_isSymm {I : Type*} [Fintype I] [DecidableEq I]
    {M E : Matrix I I ℝ} (hM : M.IsSymm) (hME : (M * E).IsSymm) :
    ((1 - E) * M⁻¹).IsSymm := by
  have hMinv : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM.eq]
  by_cases hdet : IsUnit M.det
  · have hEM : Eᵀ * M = M * E := by have h := hME.eq; rwa [Matrix.transpose_mul, hM.eq] at h
    have hcomm : M⁻¹ * Eᵀ = E * M⁻¹ := by
      calc M⁻¹ * Eᵀ = M⁻¹ * (Eᵀ * M) * M⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        _ = M⁻¹ * (M * E) * M⁻¹ := by rw [hEM]
        _ = E * M⁻¹ := by
            rw [← Matrix.mul_assoc M⁻¹ M E, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    rw [Matrix.IsSymm, Matrix.transpose_mul, hMinv, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.mul_sub, Matrix.mul_one, hcomm, Matrix.sub_mul, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.mul_zero]; exact Matrix.isSymm_zero

/-- **Galerkin $A$-self-adjointness**: for symmetric `A`, `A * vCycleErrorMatrix L N A ω` is
symmetric at every depth `L`, grid size `N`, and weight `ω`. -/
theorem mul_vCycleErrorMatrix_isSymm (L N : ℕ)
    {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} (hA : A.IsSymm) (ω : ℝ) :
    (A * vCycleErrorMatrix L N A ω).IsSymm := by
  induction L generalizing N A with
  | zero => rw [vCycleErrorMatrix_zero, Matrix.mul_zero]; exact Matrix.isSymm_zero
  | succ L ih =>
    rw [vCycleErrorMatrix_succ]
    set R := Matrix.fullWeighting2D N; set P := Rᵀ; set A_c := R * A * P
    set G := Matrix.weightedJacobiMatrix A ω; set E_c := vCycleErrorMatrix L (N / 2) A_c ω
    have hAc_symm : A_c.IsSymm := by
      rw [Matrix.IsSymm]; dsimp [A_c, P]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
        Matrix.mul_assoc]
    set W := (1 - E_c) * A_c⁻¹
    have hW_symm : W.IsSymm := isSymm_one_sub_mul_inv_of_mul_isSymm hAc_symm (ih (N / 2) hAc_symm)
    set K := 1 - P * W * R * A
    have hAK_symm : (A * K).IsSymm := by
      rw [Matrix.IsSymm]; dsimp [K, P]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_sub, hA.eq]; congr 1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW_symm.eq, hA.eq,
        Matrix.mul_assoc]
    have hK_eq : 1 - P * (1 - E_c) * A_c⁻¹ * R * A = K := by
      dsimp [K, W]; simp only [Matrix.mul_assoc]
    have hAG : A * G = Gᵀ * A := mul_weightedJacobiMatrix_eq_transpose_mul hA ω
    have hrew : A * (G * K * G) = Gᵀ * (A * K) * G := by
      calc A * (G * K * G) = (A * G) * K * G := by simp only [Matrix.mul_assoc]
        _ = Gᵀ * (A * K) * G := by rw [hAG]; simp only [Matrix.mul_assoc]
    rw [hK_eq, hrew, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hAK_symm.eq]
    simp only [Matrix.mul_assoc]

/-- Adjoint identity `A * vCycleErrorMatrix L N A ω = (vCycleErrorMatrix L N A ω)ᵀ * A`. -/
theorem mul_vCycleErrorMatrix_eq_transpose_mul (L N : ℕ)
    {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} (hA : A.IsSymm) (ω : ℝ) :
    A * vCycleErrorMatrix L N A ω = (vCycleErrorMatrix L N A ω)ᵀ * A := by
  have h := (mul_vCycleErrorMatrix_isSymm L N hA ω).eq
  rw [Matrix.transpose_mul, hA.eq] at h; exact h.symm

/-- **Positive semidefiniteness of `A * vCycleErrorMatrix 1 N A ω`** for positive-definite `A`. -/
theorem posSemidef_mul_vCycleErrorMatrix_one {N : ℕ}
    {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} (hA : A.PosDef) (ω : ℝ) :
    (A * vCycleErrorMatrix 1 N A ω).PosSemidef := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (mul_vCycleErrorMatrix_isSymm 1 N hA_symm ω)) fun e ↦ ?_
  rw [star_trivial, vCycleErrorMatrix_one, Matrix.twoGridErrorMatrix_one]
  set P := (Matrix.fullWeighting2D N)ᵀ; set G := Matrix.weightedJacobiMatrix A ω
  set K := Matrix.amgErrorPropagation Pᵀ A P
  have hAc : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P) := by
    have hP := Matrix.injective_mulVec_transpose_fullWeighting2D N
    simpa [P, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posDef_amgCoarseMatrix hA hP).isUnit
  have hAG : A * G = Gᵀ * A := mul_weightedJacobiMatrix_eq_transpose_mul hA_symm ω
  have hAK : A * K = Kᵀ * A := Matrix.mul_amgErrorPropagation_eq_transpose_mul hA_symm P
  have hKK : K * K = K := Matrix.amgErrorPropagation_mul_self hAc
  have hmat : A * (G * K * G) = (K * G)ᵀ * A * (K * G) := by
    calc A * (G * K * G) = (A * G) * (K * K) * G := by rw [hKK]; simp only [Matrix.mul_assoc]
      _ = Gᵀ * ((A * K) * K) * G := by rw [hAG]; simp only [Matrix.mul_assoc]
      _ = (Gᵀ * Kᵀ) * A * (K * G) := by rw [hAK]; simp only [Matrix.mul_assoc]
      _ = (K * G)ᵀ * A * (K * G) := by rw [Matrix.transpose_mul]
  rw [hmat, Matrix.mul_assoc ((K * G)ᵀ) A (K * G),
    ← Matrix.mulVec_mulVec e ((K * G)ᵀ) (A * (K * G)),
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec e A (K * G)]
  simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg ((K * G) *ᵥ e)

/-- **`A`-energy non-expansiveness of weighted Jacobi** when `0 < ω` and
`ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue < 2`. -/
theorem weightedJacobiMatrix_energyNorm1_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {ω : ℝ} (hω0 : 0 < ω)
    (hω2 : ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue < 2) (e : I → ℝ) :
    Matrix.energyNorm1 A (Matrix.weightedJacobiMatrix A ω *ᵥ e) ≤ Matrix.energyNorm1 A e := by
  obtain ⟨hα, hsmooth⟩ := Matrix.weightedJacobi_smoothing_property hA hω0 hω2
  have hsq : Matrix.energyNorm1 A (Matrix.weightedJacobiMatrix A ω *ᵥ e) ^ 2 ≤
      Matrix.energyNorm1 A e ^ 2 := by
    linarith [hsmooth e, mul_nonneg hα.le (sq_nonneg (Matrix.energyNorm2 A e))]
  exact le_of_sq_le_sq hsq (Matrix.energyNorm1_nonneg A e)

/-- **Operator-norm and spectral-radius domination of `vCycleErrorMatrix 1` by Ruge–Stüben** when
`0 < ω` and `spectralRadius ℂ ((diag(A)⁻¹ * A).map Complex.ofReal) < ENNReal.ofReal (2 / ω)`. -/
theorem vCycleErrorMatrix_one_energyOpNorm1_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} (hA : A.PosDef) {ω : ℝ} (hω0 : 0 < ω)
    (hρ : spectralRadius ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) <
      ENNReal.ofReal (2 / ω)) :
    let E_RS := Matrix.rugeStubenTwoGridMatrix A (Matrix.fullWeighting2D N)ᵀ
      (Matrix.weightedJacobiMatrix A ω)
    Matrix.energyOpNorm1 A (vCycleErrorMatrix 1 N A ω) ≤ Matrix.energyOpNorm1 A E_RS ∧
      spectralRadius ℂ ((vCycleErrorMatrix 1 N A ω).map Complex.ofReal) ≤
        ENNReal.ofReal (Matrix.energyOpNorm1 A E_RS) := by
  intro E_RS
  obtain ⟨hA_norm, _, hrad⟩ := Matrix.spectralRadius_diagInv_mul_eq_maxEigenvalue hA
  have h_eq : hA_norm.isHermitian.maxEigenvalue =
      hA.diagNormalizedMatrix.isHermitian.maxEigenvalue := rfl
  rw [hrad, h_eq] at hρ
  have hlt : hA.diagNormalizedMatrix.isHermitian.maxEigenvalue < 2 / ω :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos two_pos hω0)).mp hρ
  have hω2 : ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue < 2 := by
    have hmul := mul_lt_mul_of_pos_left hlt hω0; rwa [mul_div_cancel₀ _ hω0.ne'] at hmul
  have hERS_nonneg : 0 ≤ Matrix.energyOpNorm1 A E_RS := Matrix.energyOpNorm1_nonneg A E_RS
  have hERS_vec : ∀ x, Matrix.energyNorm1 A (E_RS *ᵥ x) ≤
      Matrix.energyOpNorm1 A E_RS * Matrix.energyNorm1 A x :=
    (Matrix.energyOpNorm1_le_iff hA hERS_nonneg).mp le_rfl
  refine Matrix.spectralRadius_le_energyOpNorm1 hA hERS_nonneg fun e ↦ ?_
  rw [vCycleErrorMatrix_one_eq_rugeStuben_mul, ← Matrix.mulVec_mulVec]
  exact (hERS_vec _).trans
    (mul_le_mul_of_nonneg_left (weightedJacobiMatrix_energyNorm1_le hA hω0 hω2 e) hERS_nonneg)

/-- **One-coarse-level V-cycle Ruge–Stüben energy contraction and spectral convergence**: under
`0 < ω`, `spectralRadius ℂ ((diag(A)⁻¹ * A).map Complex.ofReal) < ENNReal.ofReal (2 / ω)`, and
approximation constant `β > 0`, `vCycleErrorMatrix 1 N A ω` contracts `energyNorm1 A ^ 2` by
`1 - α / β < 1` and has `spectralRadius < 1`. -/
theorem vCycleErrorMatrix_one_convergence {N : ℕ} [NeZero N]
    {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} (hA : A.PosDef) {ω : ℝ} (hω0 : 0 < ω)
    (hρ : spectralRadius ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) <
      ENNReal.ofReal (2 / ω))
    {β : ℝ} (hβ : 0 < β)
    (happrox : ∀ e : Fin N × Fin N → ℝ, ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
      Matrix.energyNorm0 A (e - (Matrix.fullWeighting2D N)ᵀ *ᵥ e_H) ^ 2 ≤
        β * Matrix.energyNorm1 A e ^ 2) :
    let α : ℝ := ω * (2 - ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue)
    0 < α ∧ α ≤ β ∧
      (∀ e : Fin N × Fin N → ℝ,
        Matrix.energyNorm1 A (vCycleErrorMatrix 1 N A ω *ᵥ e) ^ 2 ≤
          (1 - α / β) * Matrix.energyNorm1 A e ^ 2) ∧
      (Matrix.energyOpNorm1 A (vCycleErrorMatrix 1 N A ω) ≤ Real.sqrt (1 - α / β) ∧
        Real.sqrt (1 - α / β) < 1) ∧
      (spectralRadius ℂ ((vCycleErrorMatrix 1 N A ω).map Complex.ofReal) ≤
          ENNReal.ofReal (Real.sqrt (1 - α / β)) ∧
        spectralRadius ℂ ((vCycleErrorMatrix 1 N A ω).map Complex.ofReal) < 1) := by
  intro α
  have hN : 0 < N := NeZero.pos N
  obtain ⟨hα, hsmooth⟩ := Matrix.weightedJacobi_smoothing_property_of_spectralRadius_lt hA hω0 hρ
  have hP := Matrix.injective_mulVec_transpose_fullWeighting2D N
  have hcard : Fintype.card (Fin (N / 2) × Fin (N / 2)) < Fintype.card (Fin N × Fin N) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (N / 2) (Nat.div_le_self N 2))
      (Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self hN one_lt_two) hN)
  obtain ⟨hαβ, hRS_contr, ⟨_, hsqrt_lt⟩, _⟩ :=
    Matrix.rugeStuben_twoGrid_convergence hA hP (Matrix.weightedJacobiMatrix A ω) hcard
      hα hβ hsmooth happrox
  have hfac_nonneg : 0 ≤ 1 - α / β := sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)
  have hG_sq : ∀ e, Matrix.energyNorm1 A (Matrix.weightedJacobiMatrix A ω *ᵥ e) ^ 2 ≤
      Matrix.energyNorm1 A e ^ 2 := fun e ↦ by
    linarith [hsmooth e, mul_nonneg hα.le (sq_nonneg (Matrix.energyNorm2 A e))]
  have hcontr : ∀ e : Fin N × Fin N → ℝ,
      Matrix.energyNorm1 A (vCycleErrorMatrix 1 N A ω *ᵥ e) ^ 2 ≤
        (1 - α / β) * Matrix.energyNorm1 A e ^ 2 := fun e ↦ by
    rw [vCycleErrorMatrix_one_eq_rugeStuben_mul, ← Matrix.mulVec_mulVec]
    exact (hRS_contr _).trans (mul_le_mul_of_nonneg_left (hG_sq e) hfac_nonneg)
  have hnorm_le : ∀ e : Fin N × Fin N → ℝ,
      Matrix.energyNorm1 A (vCycleErrorMatrix 1 N A ω *ᵥ e) ≤
        Real.sqrt (1 - α / β) * Matrix.energyNorm1 A e := fun e ↦
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hfac_nonneg]; exact hcontr e)
      (mul_nonneg (Real.sqrt_nonneg _) (Matrix.energyNorm1_nonneg A e))
  obtain ⟨hop, hspec⟩ := Matrix.spectralRadius_le_energyOpNorm1 hA (Real.sqrt_nonneg _) hnorm_le
  have hspec_lt : spectralRadius ℂ ((vCycleErrorMatrix 1 N A ω).map Complex.ofReal) < 1 :=
    hspec.trans_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsqrt_lt)
  exact ⟨hα, hαβ, hcontr, ⟨hop, hsqrt_lt⟩, ⟨hspec, hspec_lt⟩⟩

end MultilevelVCycle

/-! ### 3. Relative $\ell^\infty$ Residual Stopping Criterion and Riesz System Instantiation -/

section ResidualStopping

/-- Relative $\ell^\infty$ residual `‖A *ᵥ u - b‖ / ‖b‖` in the canonical `Pi` supremum norm. -/
noncomputable def relInfResidual {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (b u : I → ℝ) : ℝ := ‖A *ᵥ u - b‖ / ‖b‖

/-- Definitional unfolding of `relInfResidual`. -/
theorem relInfResidual_def {I : Type*} [Fintype I] (A : Matrix I I ℝ) (b u : I → ℝ) :
    relInfResidual A b u = ‖A *ᵥ u - b‖ / ‖b‖ := by rfl

@[simp, grind =]
theorem relInfResidual_apply {I : Type*} [Fintype I] (A : Matrix I I ℝ) (b u : I → ℝ) :
    relInfResidual A b u = ‖A *ᵥ u - b‖ / ‖b‖ := by rfl

/-- Nonnegativity of `relInfResidual`. -/
theorem relInfResidual_nonneg {I : Type*} [Fintype I] (A : Matrix I I ℝ) (b u : I → ℝ) :
    0 ≤ relInfResidual A b u := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At the zero initial iterate `u = 0` with `b ≠ 0`, `relInfResidual A b 0 = 1`. -/
theorem relInfResidual_zero_init {I : Type*} [Fintype I] (A : Matrix I I ℝ) {b : I → ℝ}
    (hb : b ≠ 0) : relInfResidual A b 0 = 1 := by
  rw [relInfResidual_def, Matrix.mulVec_zero, zero_sub, norm_neg]
  exact div_self (norm_ne_zero_iff.mpr hb)

/-- For `b ≠ 0`, `relInfResidual A b u = 0` if and only if `A *ᵥ u = b`. -/
theorem relInfResidual_eq_zero_iff {I : Type*} [Fintype I] (A : Matrix I I ℝ) {b : I → ℝ}
    (hb : b ≠ 0) (u : I → ℝ) : relInfResidual A b u = 0 ↔ A *ᵥ u = b := by
  rw [relInfResidual_def, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (norm_ne_zero_iff.mpr hb), fun h ↦ Or.inl h⟩

section LinftyStoppingHelper

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

private lemma exists_pow_linfty_mulVec_lt {I : Type*} [Fintype I] [DecidableEq I]
    (A E : Matrix I I ℝ) (hρ : spectralRadius ℂ (E.map Complex.ofReal) < 1)
    (e₀ : I → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ‖A *ᵥ ((E ^ k) *ᵥ e₀)‖ < ε := by
  have : CompleteSpace (Matrix I I ℂ) := Matrix.linftyOpCompleteSpace
  let M_C : Matrix I I ℂ := E.map Complex.ofReal
  have hg_eq : spectralRadius ℂ M_C = ENNReal.ofReal (gelfandRadius M_C) :=
    spectrum.spectralRadius_eq_gelfandRadius M_C
  have hg_lt : gelfandRadius M_C < 1 :=
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by rwa [ENNReal.ofReal_one, ← hg_eq])
  have hg_nonneg : 0 ≤ gelfandRadius M_C := gelfandRadius_nonneg M_C
  let r : ℝ := (gelfandRadius M_C + 1) / 2
  have hr_gt : gelfandRadius M_C < r := by dsimp [r]; linarith
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, _, hC_pow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt M_C hr_gt
  have hmap_pow : ∀ k : ℕ, (E ^ k).map Complex.ofReal = M_C ^ k := fun k ↦
    map_pow (Complex.ofRealHom.mapMatrix) E k
  have hnorm_eq : ∀ B : Matrix I I ℝ, ‖B.map Complex.ofReal‖ = ‖B‖ := fun B ↦ by
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]; congr 1
    exact Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Complex.nnNorm_real (B i j)
  have hbound : ∀ k : ℕ, ‖A *ᵥ ((E ^ k) *ᵥ e₀)‖ ≤ (‖A‖ * C * ‖e₀‖) * r ^ k := fun k ↦ by
    have hEk : ‖E ^ k‖ ≤ C * r ^ k := by rw [← hnorm_eq (E ^ k), hmap_pow k]; exact hC_pow k
    calc ‖A *ᵥ ((E ^ k) *ᵥ e₀)‖ ≤ ‖A‖ * ‖(E ^ k) *ᵥ e₀‖ := Matrix.linfty_opNorm_mulVec A _
      _ ≤ ‖A‖ * (‖E ^ k‖ * ‖e₀‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec (E ^ k) e₀) (norm_nonneg A)
      _ ≤ ‖A‖ * ((C * r ^ k) * ‖e₀‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEk (norm_nonneg e₀)) (norm_nonneg A)
      _ = (‖A‖ * C * ‖e₀‖) * r ^ k := by ring
  have htend : Tendsto (fun k : ℕ ↦ (‖A‖ * C * ‖e₀‖) * r ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (‖A‖ * C * ‖e₀‖)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 ε hε).exists
  exact ⟨k, (hbound k).trans_lt hk⟩

end LinftyStoppingHelper

/-- **Finite-iteration relative $\ell^\infty$ residual stopping theorem**: for `A.PosDef`,
`spectralRadius ℂ (E.map Complex.ofReal) < 1`, `b ≠ 0`,
`u k - A⁻¹ *ᵥ b = (E ^ k) *ᵥ (u₀ - A⁻¹ *ᵥ b)`, and `tol > 0`, some iterate `k` satisfies
`relInfResidual A b (u k) < tol`. -/
theorem exists_iter_relInfResidual_lt_tol {I : Type*} [Fintype I] [DecidableEq I]
    {A E : Matrix I I ℝ} (hA : A.PosDef) (hρ : spectralRadius ℂ (E.map Complex.ofReal) < 1)
    {b : I → ℝ} (hb : b ≠ 0) (u₀ : I → ℝ)
    {u : ℕ → I → ℝ} (hu : ∀ k : ℕ, u k - A⁻¹ *ᵥ b = (E ^ k) *ᵥ (u₀ - A⁻¹ *ᵥ b))
    {tol : ℝ} (htol : 0 < tol) :
    ∃ k : ℕ, relInfResidual A b (u k) < tol := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hsol : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  obtain ⟨k, hk⟩ := exists_pow_linfty_mulVec_lt A E hρ (u₀ - A⁻¹ *ᵥ b) (mul_pos htol hb_pos)
  refine ⟨k, ?_⟩
  rw [relInfResidual_def, div_lt_iff₀ hb_pos]
  have hres : A *ᵥ u k - b = A *ᵥ ((E ^ k) *ᵥ (u₀ - A⁻¹ *ᵥ b)) := by
    calc A *ᵥ u k - b = A *ᵥ u k - A *ᵥ (A⁻¹ *ᵥ b) := by rw [hsol]
      _ = A *ᵥ (u k - A⁻¹ *ᵥ b) := (Matrix.mulVec_sub A (u k) (A⁻¹ *ᵥ b)).symm
      _ = A *ᵥ ((E ^ k) *ᵥ (u₀ - A⁻¹ *ᵥ b)) := by rw [hu k]
  rwa [hres]

/-- **Multilevel V-cycle finite-iteration stopping theorem**: when `A.PosDef` and
`spectralRadius ℂ ((vCycleErrorMatrix L N A ω).map Complex.ofReal) < 1`, iterated `vCycleSolve`
reaches `relInfResidual A b _ < tol` in finitely many cycles. -/
theorem exists_vCycleSolve_relInfResidual_lt_tol {L N : ℕ}
    {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} (hA : A.PosDef) {ω : ℝ}
    (hρ : spectralRadius ℂ ((vCycleErrorMatrix L N A ω).map Complex.ofReal) < 1)
    {b : Fin N × Fin N → ℝ} (hb : b ≠ 0) (u₀ : Fin N × Fin N → ℝ) {tol : ℝ} (htol : 0 < tol) :
    ∃ k : ℕ, relInfResidual A b ((vCycleSolve L N A ω b)^[k] u₀) < tol := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hsol : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  exact exists_iter_relInfResidual_lt_tol hA hρ hb u₀
    (vCycleSolve_iterate_sub_sol L N hA ω hsol u₀) htol

/-- From zero initial guess `u₀ = 0`, a convergent V-cycle reaches `RRES ≤ 10^{-7}` in finitely
many cycles. -/
theorem exists_vCycleSolve_relInfResidual_le_ten_pow_neg_seven {L N : ℕ}
    {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} (hA : A.PosDef) {ω : ℝ}
    (hρ : spectralRadius ℂ ((vCycleErrorMatrix L N A ω).map Complex.ofReal) < 1)
    {b : Fin N × Fin N → ℝ} (hb : b ≠ 0) :
    ∃ k : ℕ, relInfResidual A b ((vCycleSolve L N A ω b)^[k] 0) ≤ (10 : ℝ) ^ (-7 : ℤ) := by
  obtain ⟨k, hk⟩ := exists_vCycleSolve_relInfResidual_lt_tol hA hρ hb 0
    (by positivity : (0 : ℝ) < (10 : ℝ) ^ (-7 : ℤ))
  exact ⟨k, hk.le⟩

/-- **Exact multilevel V-cycle error recurrence for `systemMatrix`** under $\gamma_1, \gamma_2 \in
(1, 2)$, $\eta_1, \eta_2 > 0$, and `dVec ≥ 0`. -/
theorem systemMatrix_vCycleSolve_sub_sol (L N : ℕ) {γ₁ γ₂ η₁ η₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    {dVec : Fin N × Fin N → ℝ} (hd : ∀ i, 0 ≤ dVec i) (ω : ℝ)
    {b u_sol : Fin N × Fin N → ℝ}
    (hsol : systemMatrix N γ₁ γ₂ η₁ η₂ dVec *ᵥ u_sol = b) (u : Fin N × Fin N → ℝ) :
    vCycleSolve L N (systemMatrix N γ₁ γ₂ η₁ η₂ dVec) ω b u - u_sol =
      vCycleErrorMatrix L N (systemMatrix N γ₁ γ₂ η₁ η₂ dVec) ω *ᵥ (u - u_sol) :=
  vCycleSolve_sub_sol L N (posDef_systemMatrix N hγ₁ hγ₂ hη₁ hη₂ hd) ω hsol u

/-- **Galerkin $A$-self-adjointness of `vCycleErrorMatrix` for `systemMatrix`**. -/
theorem systemMatrix_mul_vCycleErrorMatrix_isSymm (L N : ℕ) (γ₁ γ₂ η₁ η₂ : ℝ)
    (dVec : Fin N × Fin N → ℝ) (ω : ℝ) :
    (systemMatrix N γ₁ γ₂ η₁ η₂ dVec *
      vCycleErrorMatrix L N (systemMatrix N γ₁ γ₂ η₁ η₂ dVec) ω).IsSymm :=
  mul_vCycleErrorMatrix_isSymm L N (isSymm_systemMatrix N γ₁ γ₂ η₁ η₂ dVec) ω

/-- **Finite-iteration `RRES < tol` stopping guarantee for `systemMatrix`**. -/
theorem exists_systemMatrix_vCycleSolve_relInfResidual_lt_tol {L N : ℕ} {γ₁ γ₂ η₁ η₂ ω : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (hγ₂ : γ₂ ∈ Set.Ioo 1 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    {dVec : Fin N × Fin N → ℝ} (hd : ∀ i, 0 ≤ dVec i)
    (hρ : spectralRadius ℂ
      ((vCycleErrorMatrix L N (systemMatrix N γ₁ γ₂ η₁ η₂ dVec) ω).map Complex.ofReal) < 1)
    {b : Fin N × Fin N → ℝ} (hb : b ≠ 0) (u₀ : Fin N × Fin N → ℝ) {tol : ℝ} (htol : 0 < tol) :
    ∃ k : ℕ, relInfResidual (systemMatrix N γ₁ γ₂ η₁ η₂ dVec) b
      ((vCycleSolve L N (systemMatrix N γ₁ γ₂ η₁ η₂ dVec) ω b)^[k] u₀) < tol :=
  exists_vCycleSolve_relInfResidual_lt_tol (posDef_systemMatrix N hγ₁ hγ₂ hη₁ hη₂ hd)
    hρ hb u₀ htol

/-- **Joint non-vacuity witness on `Fin 3 × Fin 3` (`N = 3`, `L = 1`, `ω = 1 / 2`)**: for the 2D
Kronecker discrete Laplacian `A = L_3 ⊗ₖ 1 + 1 ⊗ₖ L_3` and `b = 1`, `vCycleErrorMatrix 1` is
`A`-self-adjoint, has `spectralRadius < 1`, and reaches `RRES ≤ 10^{-7}` from `u₀ = 0`. -/
theorem exists_vCycle_fin_three_witness :
    let L3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.realToeplitzSymbol 3 (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)
    let A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := L3 ⊗ₖ 1 + 1 ⊗ₖ L3
    let b : Fin 3 × Fin 3 → ℝ := fun _ ↦ 1
    A.PosDef ∧ (A * vCycleErrorMatrix 1 3 A (1 / 2)).IsSymm ∧
      spectralRadius ℂ ((vCycleErrorMatrix 1 3 A (1 / 2)).map Complex.ofReal) < 1 ∧
      relInfResidual A b 0 = 1 ∧
      ∃ k : ℕ, relInfResidual A b ((vCycleSolve 1 3 A (1 / 2) b)^[k] 0) ≤ (10 : ℝ) ^ (-7 : ℤ) := by
  intro L3 A b
  obtain ⟨hA, _, α, β, hα, hβ, hαβ, h15, hsmooth, _, hRS_contr, _, _⟩ :=
    Matrix.exists_rugeStuben_twoGrid_witness_fin_three
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hsymm := mul_vCycleErrorMatrix_isSymm 1 3 hA_symm (1 / 2)
  have hb : b ≠ 0 := fun h ↦ one_ne_zero (congr_fun h (0, 0))
  have hfac_nonneg : 0 ≤ 1 - α / β := sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)
  have hG_sq : ∀ e, Matrix.energyNorm1 A (Matrix.weightedJacobiMatrix A (1 / 2) *ᵥ e) ^ 2 ≤
      Matrix.energyNorm1 A e ^ 2 := fun e ↦ by
    linarith [hsmooth e, mul_nonneg hα.le (sq_nonneg (Matrix.energyNorm2 A e))]
  have hnorm_le : ∀ e : Fin 3 × Fin 3 → ℝ,
      Matrix.energyNorm1 A (vCycleErrorMatrix 1 3 A (1 / 2) *ᵥ e) ≤
        Real.sqrt (15 / 16) * Matrix.energyNorm1 A e := fun e ↦ by
    have hsq : Matrix.energyNorm1 A (vCycleErrorMatrix 1 3 A (1 / 2) *ᵥ e) ^ 2 ≤
        (15 / 16 : ℝ) * Matrix.energyNorm1 A e ^ 2 := by
      rw [vCycleErrorMatrix_one_eq_rugeStuben_mul, ← Matrix.mulVec_mulVec]
      exact (hRS_contr _).trans ((mul_le_mul_of_nonneg_left (hG_sq e) hfac_nonneg).trans
        (mul_le_mul_of_nonneg_right h15 (sq_nonneg _)))
    exact le_of_sq_le_sq
      (by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 16)]; exact hsq)
      (mul_nonneg (Real.sqrt_nonneg _) (Matrix.energyNorm1_nonneg A e))
  obtain ⟨_, hspec⟩ := Matrix.spectralRadius_le_energyOpNorm1 hA (Real.sqrt_nonneg _) hnorm_le
  have hsqrt_lt : Real.sqrt (15 / 16) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
  have hρ : spectralRadius ℂ ((vCycleErrorMatrix 1 3 A (1 / 2)).map Complex.ofReal) < 1 :=
    hspec.trans_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsqrt_lt)
  exact ⟨hA, hsymm, hρ, relInfResidual_zero_init A hb,
    exists_vCycleSolve_relInfResidual_le_ten_pow_neg_seven hA hρ hb⟩

end ResidualStopping

end Papers.arxiv_2610_27017
