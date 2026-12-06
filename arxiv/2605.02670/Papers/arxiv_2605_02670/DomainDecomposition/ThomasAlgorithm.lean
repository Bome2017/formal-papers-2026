module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2605_02670.FEMDiscretization

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid

/-!
# Tridiagonal Thomas Algorithm, Local Edge Schur Complements, and Neumann Reordering

Formalization of Section 3.3 (Eqs. (22)–(28), lines 264–327) and Section 3.4 permutation of the
local Neumann block system into tridiagonal form (Eq. (35) and lines 376–389, lines 363–396) from
`arXiv:2605.02670v1`: general tridiagonal matrices, Thomas LU factorization ($L U = T$), forward and
backward substitution, strict diagonal-dominance pivot positivity, local edge operators and block
decompositions, two-entry boundary sparsity, positive definiteness of local operators and `2 × 2`
Schur complements, and the Section 3.4 reordering permutation equivalence.

## Main declarations

* `DomainDecomposition.tridiagMatrix`, `DomainDecomposition.thomasDiagPivot`,
  `DomainDecomposition.thomasLowerMult`, `DomainDecomposition.thomasLower`,
  `DomainDecomposition.thomasUpper`, `DomainDecomposition.thomasLower_mul_thomasUpper`.
* `DomainDecomposition.thomasForwardSolve`, `DomainDecomposition.thomasBackwardSolve`,
  `DomainDecomposition.thomasSolve`, `DomainDecomposition.tridiagMatrix_mulVec_thomasSolve`,
  `DomainDecomposition.thomasSolve_eq_inv_mulVec`,
  `DomainDecomposition.pos_thomasDiagPivot_of_strictDiagDom`.
* `DomainDecomposition.edgeConsistentMassMatrix`, `DomainDecomposition.edgeLumpedMassMatrix`,
  `DomainDecomposition.edgeStiffnessMatrix`, `DomainDecomposition.edgeLocalOperator`,
  `DomainDecomposition.edgeLumpedLocalOperator`.
* `DomainDecomposition.edgeInteriorBlock`, `DomainDecomposition.edgeInteriorBoundaryBlock`,
  `DomainDecomposition.edgeBoundaryInteriorBlock`, `DomainDecomposition.edgeBoundaryBlock`,
  `DomainDecomposition.edgeSchurComplement`, `DomainDecomposition.edgeInteriorBlock_posDef`,
  `DomainDecomposition.edgeSchurComplement_posDef`,
  `DomainDecomposition.thomasSolve_edgeInteriorBlock_eq_inv_mulVec`.
* `DomainDecomposition.edgeNodeReorderEquiv`, `DomainDecomposition.edgeReorderPermMatrix`,
  `DomainDecomposition.edgeReorderedTridiag`, `DomainDecomposition.edgeNeumannReorderedRhs`,
  `DomainDecomposition.thomasSolve_edgeReorderedTridiag_boundary_eq_inv_schurComplement_mulVec`.

## Source correspondence

* `main.tex`: Section 3.3 (Eqs. (22)–(28), lines 264–327) and Section 3.4 (Eq. (35) and lines
  363–396).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.DomainDecomposition

open Papers.arxiv_2605_02670.FEM
open MetricGraph Matrix
open scoped Matrix

/-! ### 1. General Tridiagonal Matrices and Thomas LU Factorization -/

section TridiagonalThomas

/-- General `m × m` tridiagonal matrix with main diagonal `d`, subdiagonal `d_lo`, and
superdiagonal `d_up`. -/
@[expose, nolint defsWithUnderscore]
def tridiagMatrix {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := fun i j ↦
  if i = j then d i else if hlo : i.1 = j.1 + 1 then d_lo ⟨j.1, by omega⟩
  else if hup : j.1 = i.1 + 1 then d_up ⟨i.1, by omega⟩ else 0

/-- Definitional unfolding of `tridiagMatrix`. -/
theorem tridiagMatrix_def {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) :
    tridiagMatrix d d_lo d_up = fun i j ↦
      if i = j then d i else if hlo : i.1 = j.1 + 1 then d_lo ⟨j.1, by omega⟩
      else if hup : j.1 = i.1 + 1 then d_up ⟨i.1, by omega⟩ else 0 := rfl
/-- Diagonal entry of `tridiagMatrix`. -/
@[simp] theorem tridiagMatrix_apply_self {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (i : Fin m) : tridiagMatrix d d_lo d_up i i = d i := ite_eq_left rfl
/-- Subdiagonal entry `(k + 1, k)` of `tridiagMatrix`. -/
@[simp] theorem tridiagMatrix_apply_subdiag {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (k : Fin (m - 1)) :
    tridiagMatrix d d_lo d_up ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ = d_lo k := by
  rw [tridiagMatrix_def]; dsimp only
  rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega), dite_eq_left rfl]

/-- Superdiagonal entry `(k, k + 1)` of `tridiagMatrix`. -/
@[simp] theorem tridiagMatrix_apply_supdiag {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (k : Fin (m - 1)) :
    tridiagMatrix d d_lo d_up ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ = d_up k := by
  rw [tridiagMatrix_def]; dsimp only
  rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
    dite_eq_right (by intro h; omega), dite_eq_left rfl]

/-- Off-band entries of `tridiagMatrix` vanish whenever `|i - j| ≥ 2`. -/
theorem tridiagMatrix_apply_of_two_le_dist {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    {i j : Fin m} (h1 : i ≠ j) (h2 : i.1 ≠ j.1 + 1) (h3 : j.1 ≠ i.1 + 1) :
    tridiagMatrix d d_lo d_up i j = 0 := by
  rw [tridiagMatrix_def]; dsimp only; rw [ite_eq_right h1, dite_eq_right h2, dite_eq_right h3]

/-- Auxiliary recursion for `thomasDiagPivot`. -/
@[expose, nolint defsWithUnderscore]
def thomasDiagPivotAux {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) :
    (k : ℕ) → k < m → ℝ
  | 0, hk => d ⟨0, hk⟩
  | k + 1, hk => d ⟨k + 1, hk⟩ -
      (d_lo ⟨k, by omega⟩ / thomasDiagPivotAux d d_lo d_up k (by omega)) * d_up ⟨k, by omega⟩

/-- Thomas algorithm modified diagonal pivots $d'_i$ from Eqs. (24)–(26). -/
@[expose, nolint defsWithUnderscore]
def thomasDiagPivot {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) (i : Fin m) :
    ℝ := thomasDiagPivotAux d d_lo d_up i.1 i.isLt

/-- Definitional unfolding of `thomasDiagPivot`. -/
theorem thomasDiagPivot_def {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) (i : Fin m) :
    thomasDiagPivot d d_lo d_up i = thomasDiagPivotAux d d_lo d_up i.1 i.isLt := rfl
/-- Thomas algorithm subdiagonal multipliers $d'_{\mathrm{lo}, i} = d_{\mathrm{lo}, i-1} / d'_{i-1}$
from Eqs. (24)–(26). -/
@[expose, nolint defsWithUnderscore]
def thomasLowerMult {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (k : Fin (m - 1)) : ℝ := d_lo k / thomasDiagPivot d d_lo d_up ⟨k.1, by omega⟩

/-- Definitional unfolding of `thomasLowerMult`. -/
theorem thomasLowerMult_def {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (k : Fin (m - 1)) :
    thomasLowerMult d d_lo d_up k = d_lo k / thomasDiagPivot d d_lo d_up ⟨k.1, by omega⟩ := rfl
/-- Initial pivot `thomasDiagPivot d d_lo d_up ⟨0, hm⟩ = d ⟨0, hm⟩`. -/
@[simp] theorem thomasDiagPivot_zero {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (hm : 0 < m) : thomasDiagPivot d d_lo d_up ⟨0, hm⟩ = d ⟨0, hm⟩ := rfl
/-- Recurrence step `d'_{k+1} = d_{k+1} - d'_{lo, k} * d_{up, k}` for `thomasDiagPivot`. -/
theorem thomasDiagPivot_succ {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (k : Fin (m - 1)) :
    thomasDiagPivot d d_lo d_up ⟨k.1 + 1, by omega⟩ =
      d ⟨k.1 + 1, by omega⟩ - thomasLowerMult d d_lo d_up k * d_up k := rfl
/-- Unit lower bidiagonal factor $L$ in the Thomas LU factorization. -/
@[expose, nolint defsWithUnderscore]
def thomasLower {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := tridiagMatrix (fun _ ↦ 1) (thomasLowerMult d d_lo d_up) (fun _ ↦ 0)

/-- Definitional unfolding of `thomasLower`. -/
theorem thomasLower_def {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) :
    thomasLower d d_lo d_up =
      tridiagMatrix (fun _ ↦ 1) (thomasLowerMult d d_lo d_up) (fun _ ↦ 0) := rfl
/-- Diagonal entry of `thomasLower` is `1`. -/
@[simp] theorem thomasLower_apply_self {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (i : Fin m) : thomasLower d d_lo d_up i i = 1 := tridiagMatrix_apply_self _ _ _ i

/-- Subdiagonal entry of `thomasLower` is `thomasLowerMult`. -/
@[simp] theorem thomasLower_apply_subdiag {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (k : Fin (m - 1)) : thomasLower d d_lo d_up ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩ =
      thomasLowerMult d d_lo d_up k := tridiagMatrix_apply_subdiag _ _ _ k

/-- Upper bidiagonal factor $U$ in the Thomas LU factorization. -/
@[expose, nolint defsWithUnderscore]
def thomasUpper {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := tridiagMatrix (thomasDiagPivot d d_lo d_up) (fun _ ↦ 0) d_up

/-- Definitional unfolding of `thomasUpper`. -/
theorem thomasUpper_def {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) :
    thomasUpper d d_lo d_up = tridiagMatrix (thomasDiagPivot d d_lo d_up) (fun _ ↦ 0) d_up := rfl
/-- Diagonal entry of `thomasUpper` is `thomasDiagPivot`. -/
@[simp] theorem thomasUpper_apply_self {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (i : Fin m) :
    thomasUpper d d_lo d_up i i = thomasDiagPivot d d_lo d_up i := tridiagMatrix_apply_self _ _ _ i

/-- Superdiagonal entry of `thomasUpper` is `d_up`. -/
@[simp] theorem thomasUpper_apply_supdiag {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (k : Fin (m - 1)) :
    thomasUpper d d_lo d_up ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ = d_up k :=
  tridiagMatrix_apply_supdiag _ _ _ k

private lemma sum_ite_subdiag {m : ℕ} (i : Fin m) (f : Fin (m - 1) → ℝ) :
    (∑ r : Fin m, if hr : i.1 = r.1 + 1 then f ⟨r.1, by omega⟩ else 0) =
      if hi0 : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ else 0 := by
  by_cases hi0 : 0 < i.1
  · rw [dite_eq_left hi0]; let r0 : Fin m := ⟨i.1 - 1, by omega⟩
    rw [Finset.sum_eq_single r0]
    · rw [dite_eq_left (by dsimp [r0]; omega)]
    · intro r _ hrr0; rw [dite_eq_right (fun h ↦ hrr0 (Fin.ext (by dsimp [r0]; omega)))]
    · intro hr0; exact absurd (Finset.mem_univ r0) hr0
  · rw [dite_eq_right hi0]; exact Finset.sum_eq_zero fun r _ ↦ dite_eq_right (by omega)

private lemma thomasLower_mulVec_entry {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (v : Fin m → ℝ) (i : Fin m) :
    (thomasLower d d_lo d_up *ᵥ v) i =
      v i + if hi0 : 0 < i.1 then thomasLowerMult d d_lo d_up ⟨i.1 - 1, by omega⟩ *
        v ⟨i.1 - 1, by omega⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ r : Fin m, thomasLower d d_lo d_up i r * v r =
      (if r = i then v i else 0) +
      (if hr : i.1 = r.1 + 1 then thomasLowerMult d d_lo d_up ⟨r.1, by omega⟩ * v r else 0) :=
    fun r ↦ by
      rw [thomasLower_def, tridiagMatrix_def]; dsimp only
      by_cases hir : i = r
      · subst hir; simp
      · rw [ite_eq_right hir, ite_eq_right (Ne.symm hir), zero_add]
        by_cases hlo : i.1 = r.1 + 1
        · rw [dite_eq_left hlo, dite_eq_left hlo]
        · by_cases hup : r.1 = i.1 + 1
          · rw [dite_eq_right hlo, dite_eq_left hup, dite_eq_right hlo, zero_mul]
          · rw [dite_eq_right hlo, dite_eq_right hup, dite_eq_right hlo, zero_mul]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact congrArg (v i + ·) (sum_ite_subdiag i fun k : Fin (m - 1) ↦
    thomasLowerMult d d_lo d_up k * v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩)

/-- Exact Thomas LU factorization `thomasLower * thomasUpper = tridiagMatrix` whenever every
pivot `thomasDiagPivot d d_lo d_up i` is nonzero. -/
theorem thomasLower_mul_thomasUpper {m : ℕ} {d : Fin m → ℝ} {d_lo d_up : Fin (m - 1) → ℝ}
    (hpiv : ∀ i : Fin m, thomasDiagPivot d d_lo d_up i ≠ 0) :
    thomasLower d d_lo d_up * thomasUpper d d_lo d_up = tridiagMatrix d d_lo d_up := by
  ext i j; change (thomasLower d d_lo d_up *ᵥ fun r ↦ thomasUpper d d_lo d_up r j) i = _
  rw [thomasLower_mulVec_entry, tridiagMatrix_def]; dsimp only
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, thomasUpper_apply_self]; rcases i with ⟨_ | k, hk⟩
    · rw [dite_eq_right (by dsimp; omega), add_zero, thomasDiagPivot_zero]
    · rw [dite_eq_left (by dsimp; omega)]
      let k' : Fin (m - 1) := ⟨k, by omega⟩
      calc thomasDiagPivot d d_lo d_up ⟨k + 1, hk⟩ +
              thomasLowerMult d d_lo d_up k' * thomasUpper d d_lo d_up ⟨k, by omega⟩ ⟨k + 1, hk⟩
          = thomasDiagPivot d d_lo d_up ⟨k'.1 + 1, by omega⟩ +
              thomasLowerMult d d_lo d_up k' * d_up k' := by
            rw [thomasUpper_apply_supdiag d d_lo d_up k']
        _ = d ⟨k + 1, hk⟩ := by rw [thomasDiagPivot_succ]; ring
  · rw [ite_eq_right hij]; by_cases hlo : i.1 = j.1 + 1
    · have hi0 : 0 < i.1 := by omega
      rw [dite_eq_left hlo, dite_eq_left hi0]
      have hUij : thomasUpper d d_lo d_up i j = 0 := by
        rw [thomasUpper_def, tridiagMatrix_def]; dsimp only; rw [ite_eq_right hij, dite_eq_left hlo]
      have := j.isLt; let k : Fin (m - 1) := ⟨j.1, by omega⟩
      rw [hUij, zero_add,
        show (⟨i.1 - 1, by omega⟩ : Fin (m - 1)) = k from Fin.ext (by dsimp [k]; omega),
        show (⟨i.1 - 1, by omega⟩ : Fin m) = j from Fin.ext (by change i.1 - 1 = j.1; omega),
        thomasUpper_apply_self, thomasLowerMult_def]
      exact div_mul_cancel₀ _ (hpiv ⟨k.1, by omega⟩)
    · rw [dite_eq_right hlo]
      have hsub_zero : (if hi0 : 0 < i.1 then thomasLowerMult d d_lo d_up ⟨i.1 - 1, by omega⟩ *
          thomasUpper d d_lo d_up ⟨i.1 - 1, by omega⟩ j else 0) = 0 := by
        by_cases hi0 : 0 < i.1
        · rw [dite_eq_left hi0, thomasUpper_def, tridiagMatrix_def]; dsimp only
          have hne : (⟨i.1 - 1, by omega⟩ : Fin m) ≠ j := fun h ↦
            hij (Fin.ext (by have := congrArg Fin.val h; change i.1 - 1 = j.1 at this; omega))
          have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          have hne2 : j.1 ≠ (⟨i.1 - 1, by omega⟩ : Fin m).1 + 1 := by
            change j.1 ≠ (i.1 - 1) + 1; omega
          rw [ite_eq_right hne]
          by_cases hsub_lo : (⟨i.1 - 1, by omega⟩ : Fin m).1 = j.1 + 1
          · rw [dite_eq_left hsub_lo, mul_zero]
          · rw [dite_eq_right hsub_lo, dite_eq_right hne2, mul_zero]
        · rw [dite_eq_right hi0]
      rw [hsub_zero, add_zero]
      by_cases hup : j.1 = i.1 + 1
      · rw [dite_eq_left hup]
        let k : Fin (m - 1) := ⟨i.1, by have := j.isLt; omega⟩
        have hj_eq : j = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rw [show thomasUpper d d_lo d_up i j =
              thomasUpper d d_lo d_up ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ from
            congrArg₂ (thomasUpper d d_lo d_up) (Fin.ext rfl) hj_eq,
          thomasUpper_apply_supdiag]
      · rw [dite_eq_right hup, thomasUpper_def]
        exact tridiagMatrix_apply_of_two_le_dist _ _ _ hij hlo hup

/-- Auxiliary recursion for `thomasForwardSolve`. -/
@[expose, nolint defsWithUnderscore]
def thomasForwardSolveAux {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (b : Fin m → ℝ) : (k : ℕ) → k < m → ℝ
  | 0, hk => b ⟨0, hk⟩
  | k + 1, hk => b ⟨k + 1, hk⟩ -
      thomasLowerMult d d_lo d_up ⟨k, by omega⟩ * thomasForwardSolveAux d d_lo d_up b k (by omega)

/-- Forward substitution `y` solving `thomasLower d d_lo d_up *ᵥ y = b` (lines 316–319). -/
@[expose, nolint defsWithUnderscore]
def thomasForwardSolve {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (b : Fin m → ℝ) (i : Fin m) : ℝ := thomasForwardSolveAux d d_lo d_up b i.1 i.isLt

/-- Definitional unfolding of `thomasForwardSolve`. -/
theorem thomasForwardSolve_def {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (b : Fin m → ℝ) (i : Fin m) :
    thomasForwardSolve d d_lo d_up b i = thomasForwardSolveAux d d_lo d_up b i.1 i.isLt := rfl
/-- Initial value of `thomasForwardSolve` at index `0`. -/
@[simp] theorem thomasForwardSolve_zero {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (b : Fin m → ℝ) (hm : 0 < m) : thomasForwardSolve d d_lo d_up b ⟨0, hm⟩ = b ⟨0, hm⟩ := rfl
/-- Recurrence step of `thomasForwardSolve` at `k + 1`. -/
theorem thomasForwardSolve_succ {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (b : Fin m → ℝ) (k : Fin (m - 1)) :
    thomasForwardSolve d d_lo d_up b ⟨k.1 + 1, by omega⟩ =
      b ⟨k.1 + 1, by omega⟩ -
        thomasLowerMult d d_lo d_up k * thomasForwardSolve d d_lo d_up b ⟨k.1, by omega⟩ := rfl
/-- Exactness of forward substitution: `thomasLower *ᵥ thomasForwardSolve b = b`. -/
theorem thomasLower_mulVec_thomasForwardSolve {m : ℕ} (d : Fin m → ℝ)
    (d_lo d_up : Fin (m - 1) → ℝ) (b : Fin m → ℝ) :
    thomasLower d d_lo d_up *ᵥ thomasForwardSolve d d_lo d_up b = b := by
  ext i; rw [thomasLower_mulVec_entry]; rcases i with ⟨_ | k, hk⟩
  · rw [dite_eq_right (by dsimp; omega), add_zero, thomasForwardSolve_zero]
  · rw [dite_eq_left (by dsimp; omega)]; exact sub_add_cancel _ _

/-- Auxiliary recursion for `thomasBackwardSolve`. -/
@[expose, nolint defsWithUnderscore]
def thomasBackwardSolveAux {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (y : Fin m → ℝ) : (d_rem k : ℕ) → d_rem = m - 1 - k → (hk : k < m) → ℝ
  | 0, k, _, hk => y ⟨k, hk⟩ / thomasDiagPivot d d_lo d_up ⟨k, hk⟩
  | d_rem + 1, k, hrem, hk =>
      (y ⟨k, hk⟩ - d_up ⟨k, by omega⟩ *
          thomasBackwardSolveAux d d_lo d_up y d_rem (k + 1) (by omega) (by omega)) /
        thomasDiagPivot d d_lo d_up ⟨k, hk⟩

/-- Backward substitution `x` solving `thomasUpper d d_lo d_up *ᵥ x = y` (lines 321–326). -/
@[expose, nolint defsWithUnderscore]
def thomasBackwardSolve {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  thomasBackwardSolveAux d d_lo d_up y (m - 1 - i.1) i.1 rfl i.isLt

/-- Definitional unfolding of `thomasBackwardSolve`. -/
theorem thomasBackwardSolve_def {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (y : Fin m → ℝ) (i : Fin m) :
    thomasBackwardSolve d d_lo d_up y i =
      thomasBackwardSolveAux d d_lo d_up y (m - 1 - i.1) i.1 rfl i.isLt := rfl

private theorem thomasBackwardSolveAux_irrel {m : ℕ} (d : Fin m → ℝ)
    (d_lo d_up : Fin (m - 1) → ℝ) (y : Fin m → ℝ) :
    ∀ (d_rem k : ℕ) (h1 h2 : d_rem = m - 1 - k) (hk1 hk2 : k < m),
      thomasBackwardSolveAux d d_lo d_up y d_rem k h1 hk1 =
        thomasBackwardSolveAux d d_lo d_up y d_rem k h2 hk2
  | 0, _, _, _, _, _ => rfl
  | d_rem + 1, k, h1, h2, hk1, hk2 => by dsimp only [thomasBackwardSolveAux]

private theorem thomasBackwardSolveAux_eq_of_eq {m : ℕ} (d : Fin m → ℝ)
    (d_lo d_up : Fin (m - 1) → ℝ) (y : Fin m → ℝ)
    {d1 d2 k : ℕ} (hd : d1 = d2) (h1 : d1 = m - 1 - k) (h2 : d2 = m - 1 - k)
    (hk1 hk2 : k < m) :
    thomasBackwardSolveAux d d_lo d_up y d1 k h1 hk1 =
      thomasBackwardSolveAux d d_lo d_up y d2 k h2 hk2 := by
  subst hd; exact thomasBackwardSolveAux_irrel d d_lo d_up y d1 k h1 h2 hk1 hk2

/-- Terminal value of `thomasBackwardSolve` at `i = ⟨m - 1, hm⟩`. -/
theorem thomasBackwardSolve_last {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (y : Fin m → ℝ) (hm : 0 < m) :
    thomasBackwardSolve d d_lo d_up y ⟨m - 1, by omega⟩ =
      y ⟨m - 1, by omega⟩ / thomasDiagPivot d d_lo d_up ⟨m - 1, by omega⟩ := by
  rw [thomasBackwardSolve_def, thomasBackwardSolveAux_eq_of_eq d d_lo d_up y
    (d1 := m - 1 - (m - 1)) (d2 := 0) (by omega) rfl (by omega) _ _]; rfl
/-- Backward recurrence step of `thomasBackwardSolve` at `k : Fin (m - 1)`. -/
theorem thomasBackwardSolve_step {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (y : Fin m → ℝ) (k : Fin (m - 1)) :
    thomasBackwardSolve d d_lo d_up y ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩ =
      (y ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩ -
          d_up k * thomasBackwardSolve d d_lo d_up y ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.isLt⟩) /
        thomasDiagPivot d d_lo d_up ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩ := by
  have hk : k.1 < m := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)
  rw [thomasBackwardSolve_def, thomasBackwardSolve_def,
    thomasBackwardSolveAux_eq_of_eq d d_lo d_up y (d1 := m - 1 - k.1)
      (d2 := (m - 1 - (k.1 + 1)) + 1) (by omega) rfl (by omega) hk hk]
  dsimp only [thomasBackwardSolveAux]

/-- Exactness of backward substitution: `thomasUpper *ᵥ thomasBackwardSolve y = y` when pivots
are nonzero. -/
theorem thomasUpper_mulVec_thomasBackwardSolve {m : ℕ} {d : Fin m → ℝ}
    {d_lo d_up : Fin (m - 1) → ℝ} (hpiv : ∀ i : Fin m, thomasDiagPivot d d_lo d_up i ≠ 0)
    (y : Fin m → ℝ) :
    thomasUpper d d_lo d_up *ᵥ thomasBackwardSolve d d_lo d_up y = y := by
  ext i; rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin m,
      thomasUpper d d_lo d_up i j * thomasBackwardSolve d d_lo d_up y j =
        (if j = i then thomasDiagPivot d d_lo d_up i * thomasBackwardSolve d d_lo d_up y i else 0) +
        (if hup : j.1 = i.1 + 1 then
          d_up ⟨i.1, by omega⟩ * thomasBackwardSolve d d_lo d_up y j else 0) := fun j ↦ by
    rw [thomasUpper_def, tridiagMatrix_def]; dsimp only; by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), zero_add]; by_cases hlo : i.1 = j.1 + 1
      · rw [dite_eq_left hlo, zero_mul]; by_cases hup : j.1 = i.1 + 1
        · rw [dite_eq_left hup]; have := i.isLt; omega
        · rw [dite_eq_right hup]
      · rw [dite_eq_right hlo]; by_cases hup : j.1 = i.1 + 1
        · rw [dite_eq_left hup, dite_eq_left hup]
        · rw [dite_eq_right hup, dite_eq_right hup, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  by_cases hik : i.1 < m - 1
  · let k : Fin (m - 1) := ⟨i.1, hik⟩; let j1 : Fin m := ⟨k.1 + 1, by omega⟩
    have hs2 : (∑ j : Fin m, if hup : j.1 = i.1 + 1 then
          d_up ⟨i.1, by omega⟩ * thomasBackwardSolve d d_lo d_up y j else 0) =
        d_up k * thomasBackwardSolve d d_lo d_up y j1 := by
      rw [Finset.sum_eq_single j1]
      · rw [dite_eq_left rfl]
      · intro j _ hjj1; rw [dite_eq_right (fun h ↦ hjj1 (Fin.ext (by dsimp [j1, k]; omega)))]
      · intro hj1; exact absurd (Finset.mem_univ j1) hj1
    rw [hs2, show i = ⟨k.1, by omega⟩ from Fin.ext rfl, thomasBackwardSolve_step,
      mul_div_cancel₀ _ (hpiv ⟨k.1, by omega⟩)]; dsimp [j1]; ring
  · have hs2 : (∑ j : Fin m, if hup : j.1 = i.1 + 1 then
          d_up ⟨i.1, by omega⟩ * thomasBackwardSolve d d_lo d_up y j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ dite_eq_right (by have := i.isLt; have := j.isLt; omega)
    have hm0 : 0 < m := Nat.zero_lt_of_lt i.isLt; have := i.isLt
    rw [hs2, add_zero, show i = ⟨m - 1, by omega⟩ from Fin.ext (by simp only; omega),
      thomasBackwardSolve_last _ _ _ _ hm0, mul_div_cancel₀ _ (hpiv ⟨m - 1, by omega⟩)]

/-- Combined tridiagonal Thomas solver `x = U⁻¹ (L⁻¹ b)` solving
`tridiagMatrix d d_lo d_up *ᵥ x = b`. -/
@[expose, nolint defsWithUnderscore]
def thomasSolve {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ)
    (b : Fin m → ℝ) : Fin m → ℝ :=
  thomasBackwardSolve d d_lo d_up (thomasForwardSolve d d_lo d_up b)

/-- Definitional unfolding of `thomasSolve`. -/
theorem thomasSolve_def {m : ℕ} (d : Fin m → ℝ) (d_lo d_up : Fin (m - 1) → ℝ) (b : Fin m → ℝ) :
    thomasSolve d d_lo d_up b =
      thomasBackwardSolve d d_lo d_up (thomasForwardSolve d d_lo d_up b) := rfl
/-- Exactness of `thomasSolve`: `tridiagMatrix d d_lo d_up *ᵥ thomasSolve d d_lo d_up b = b`. -/
theorem tridiagMatrix_mulVec_thomasSolve {m : ℕ} {d : Fin m → ℝ}
    {d_lo d_up : Fin (m - 1) → ℝ} (hpiv : ∀ i : Fin m, thomasDiagPivot d d_lo d_up i ≠ 0)
    (b : Fin m → ℝ) : tridiagMatrix d d_lo d_up *ᵥ thomasSolve d d_lo d_up b = b := by
  rw [thomasSolve_def, ← thomasLower_mul_thomasUpper hpiv, ← Matrix.mulVec_mulVec,
    thomasUpper_mulVec_thomasBackwardSolve hpiv, thomasLower_mulVec_thomasForwardSolve]

/-- Nonsingularity of `tridiagMatrix d d_lo d_up` whenever all Thomas pivots are nonzero. -/
theorem isUnit_det_tridiagMatrix {m : ℕ} {d : Fin m → ℝ} {d_lo d_up : Fin (m - 1) → ℝ}
    (hpiv : ∀ i : Fin m, thomasDiagPivot d d_lo d_up i ≠ 0) :
    IsUnit (tridiagMatrix d d_lo d_up).det := by
  let B : Matrix (Fin m) (Fin m) ℝ := fun i j ↦ thomasSolve d d_lo d_up (Pi.single j 1) i
  have hAB : tridiagMatrix d d_lo d_up * B = 1 := by
    ext i j
    have hj : (tridiagMatrix d d_lo d_up * B) i j =
        (tridiagMatrix d d_lo d_up *ᵥ thomasSolve d d_lo d_up (Pi.single j 1)) i := rfl
    rw [hj, tridiagMatrix_mulVec_thomasSolve hpiv, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  exact Matrix.isUnit_det_of_right_inverse hAB

/-- Identification of `thomasSolve` with matrix-inverse multiplication `(tridiagMatrix)⁻¹ *ᵥ b`. -/
theorem thomasSolve_eq_inv_mulVec {m : ℕ} {d : Fin m → ℝ} {d_lo d_up : Fin (m - 1) → ℝ}
    (hpiv : ∀ i : Fin m, thomasDiagPivot d d_lo d_up i ≠ 0) (b : Fin m → ℝ) :
    thomasSolve d d_lo d_up b = (tridiagMatrix d d_lo d_up)⁻¹ *ᵥ b := by
  conv_rhs => rw [← tridiagMatrix_mulVec_thomasSolve hpiv b]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_tridiagMatrix hpiv),
    Matrix.one_mulVec]

/-- Strict diagonal dominance implies strict positivity `0 < thomasDiagPivot d d_lo d_up i` for
every `i : Fin m` and `|d_up ⟨i.1, _⟩| < thomasDiagPivot d d_lo d_up i` for `i.1 < m - 1`. -/
theorem pos_thomasDiagPivot_of_strictDiagDom {m : ℕ} {d : Fin m → ℝ}
    {d_lo d_up : Fin (m - 1) → ℝ}
    (h0 : ∀ (hm : 0 < m), 0 < d ⟨0, hm⟩)
    (hfirst : ∀ (hm : 1 < m), |d_up ⟨0, by omega⟩| < d ⟨0, by omega⟩)
    (hint : ∀ (k : ℕ) (hk : k + 1 < m - 1),
      |d_lo ⟨k, by omega⟩| + |d_up ⟨k + 1, hk⟩| < d ⟨k + 1, by omega⟩)
    (hlast : ∀ (hm : 1 < m), |d_lo ⟨m - 2, by omega⟩| < d ⟨m - 1, by omega⟩) :
    (∀ (i : Fin m) (hi : i.1 < m - 1), |d_up ⟨i.1, hi⟩| < thomasDiagPivot d d_lo d_up i) ∧
    (∀ i : Fin m, 0 < thomasDiagPivot d d_lo d_up i) := by
  suffices hmain : ∀ (k : ℕ) (hk : k < m),
      (∀ (hk1 : k < m - 1), |d_up ⟨k, hk1⟩| < thomasDiagPivot d d_lo d_up ⟨k, hk⟩) ∧
      0 < thomasDiagPivot d d_lo d_up ⟨k, hk⟩ from
    ⟨fun i hi ↦ (hmain i.1 i.isLt).1 hi, fun i ↦ (hmain i.1 i.isLt).2⟩
  intro k; induction k with
  | zero => intro hk; rw [thomasDiagPivot_zero]; exact ⟨fun hk1 ↦ hfirst (by omega), h0 hk⟩
  | succ r ih =>
      intro hk; obtain ⟨hup_prev, hpos_prev⟩ := ih (by omega); have hr1 : r < m - 1 := by omega
      have hratio : |d_up ⟨r, hr1⟩| / thomasDiagPivot d d_lo d_up ⟨r, by omega⟩ ≤ 1 :=
        (div_le_one hpos_prev).mpr (hup_prev hr1).le
      have hterm_le :
          (d_lo ⟨r, hr1⟩ / thomasDiagPivot d d_lo d_up ⟨r, by omega⟩) * d_up ⟨r, hr1⟩ ≤
            |d_lo ⟨r, hr1⟩| := by
        calc (d_lo ⟨r, hr1⟩ / thomasDiagPivot d d_lo d_up ⟨r, by omega⟩) * d_up ⟨r, hr1⟩
            ≤ |(d_lo ⟨r, hr1⟩ / thomasDiagPivot d d_lo d_up ⟨r, by omega⟩) * d_up ⟨r, hr1⟩| :=
              le_abs_self _
          _ = |d_lo ⟨r, hr1⟩| * (|d_up ⟨r, hr1⟩| / thomasDiagPivot d d_lo d_up ⟨r, by omega⟩) := by
              rw [abs_mul, abs_div, abs_of_pos hpos_prev]; ring
          _ ≤ |d_lo ⟨r, hr1⟩| * 1 := mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
          _ = |d_lo ⟨r, hr1⟩| := mul_one _
      have hpiv_eq := thomasDiagPivot_succ d d_lo d_up ⟨r, hr1⟩; rw [thomasLowerMult_def] at hpiv_eq
      by_cases hk1 : r + 1 < m - 1
      · have hdom := hint r hk1
        have hlt_up : |d_up ⟨r + 1, hk1⟩| < thomasDiagPivot d d_lo d_up ⟨r + 1, hk⟩ := by
          linarith [abs_nonneg (d_up ⟨r + 1, hk1⟩)]
        exact ⟨fun _ ↦ hlt_up, lt_of_le_of_lt (abs_nonneg _) hlt_up⟩
      · have hr_last : (⟨r, hr1⟩ : Fin (m - 1)) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlast' : |d_lo ⟨r, hr1⟩| < d ⟨r + 1, hk⟩ := by
          rw [hr_last]; convert hlast (by omega) using 2; ext; dsimp; omega
        exact ⟨fun h ↦ absurd h hk1, by linarith⟩

end TridiagonalThomas

/-! ### 2. Local Edge Operators, Block Decomposition, Sparsity, and Schur Complements -/

section LocalEdgeOperators

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)

/-- Local consistent mass matrix $M^{(e)}$ on edge `e` (Eq. (22)). -/
@[expose, nolint defsWithUnderscore]
def edgeConsistentMassMatrix (e : BEdge) : Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ :=
  fun j l ↦ edgeMassEntry (localMeshStep G n e) (n e) j l

/-- Definitional unfolding of `edgeConsistentMassMatrix`. -/
theorem edgeConsistentMassMatrix_def (e : BEdge) :
    edgeConsistentMassMatrix G n e =
      fun j l ↦ edgeMassEntry (localMeshStep G n e) (n e) j l := rfl
/-- Entry formula for `edgeConsistentMassMatrix`. -/
@[simp] theorem edgeConsistentMassMatrix_apply (e : BEdge) (j l : Fin (n e + 1)) :
    edgeConsistentMassMatrix G n e j l = edgeMassEntry (localMeshStep G n e) (n e) j l := rfl
/-- Local row-sum lumped mass matrix $M^{(e), \mathrm{lumped}}$ on edge `e`. -/
@[expose, nolint defsWithUnderscore]
def edgeLumpedMassMatrix (e : BEdge) : Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ :=
  Matrix.diagonal fun j ↦ ∑ l, edgeConsistentMassMatrix G n e j l

/-- Definitional unfolding of `edgeLumpedMassMatrix`. -/
theorem edgeLumpedMassMatrix_def (e : BEdge) :
    edgeLumpedMassMatrix G n e =
      Matrix.diagonal fun j ↦ ∑ l, edgeConsistentMassMatrix G n e j l := rfl
/-- Diagonal entry of `edgeLumpedMassMatrix` when `1 ≤ n e`. -/
@[simp] theorem edgeLumpedMassMatrix_apply_self {e : BEdge} (hn : 1 ≤ n e) (j : Fin (n e + 1)) :
    edgeLumpedMassMatrix G n e j j =
      if j.1 = 0 ∨ j.1 = n e then localMeshStep G n e / 2 else localMeshStep G n e := by
  rw [edgeLumpedMassMatrix_def, Matrix.diagonal_apply_eq]
  exact sum_edgeMassEntry_row (localMeshStep G n e) hn j

/-- Off-diagonal entries of `edgeLumpedMassMatrix` vanish. -/
@[simp] theorem edgeLumpedMassMatrix_apply_of_ne (e : BEdge) {j l : Fin (n e + 1)} (hjl : j ≠ l) :
    edgeLumpedMassMatrix G n e j l = 0 := by
  rw [edgeLumpedMassMatrix_def, Matrix.diagonal_apply_ne _ hjl]

/-- Local stiffness matrix $S^{(e)}$ on edge `e` (Eq. (22)). -/
@[expose, nolint defsWithUnderscore]
def edgeStiffnessMatrix (e : BEdge) : Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ :=
  fun j l ↦ edgeStiffnessEntry (localMeshStep G n e) (n e) j l

/-- Definitional unfolding of `edgeStiffnessMatrix`. -/
theorem edgeStiffnessMatrix_def (e : BEdge) :
    edgeStiffnessMatrix G n e =
      fun j l ↦ edgeStiffnessEntry (localMeshStep G n e) (n e) j l := rfl
/-- Entry formula for `edgeStiffnessMatrix`. -/
@[simp] theorem edgeStiffnessMatrix_apply (e : BEdge) (j l : Fin (n e + 1)) :
    edgeStiffnessMatrix G n e j l = edgeStiffnessEntry (localMeshStep G n e) (n e) j l := rfl
/-- Shifted local edge operator $A^{(l, e)} = c_I M^{(e)} + c_L S^{(e)}$ with consistent mass
(Eq. (22)). -/
@[expose, nolint defsWithUnderscore] def edgeLocalOperator (e : BEdge) (cI cL : ℝ) :
    Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ :=
  cI • edgeConsistentMassMatrix G n e + cL • edgeStiffnessMatrix G n e

/-- Definitional unfolding of `edgeLocalOperator`. -/
theorem edgeLocalOperator_def (e : BEdge) (cI cL : ℝ) :
    edgeLocalOperator G n e cI cL =
      cI • edgeConsistentMassMatrix G n e + cL • edgeStiffnessMatrix G n e := rfl
/-- Entry formula for `edgeLocalOperator`. -/
@[simp] theorem edgeLocalOperator_apply (e : BEdge) (cI cL : ℝ) (j l : Fin (n e + 1)) :
    edgeLocalOperator G n e cI cL j l = cI * edgeMassEntry (localMeshStep G n e) (n e) j l +
      cL * edgeStiffnessEntry (localMeshStep G n e) (n e) j l := rfl
/-- Shifted local edge operator
$A_{\mathrm{lumped}}^{(l, e)} = c_I M^{(e), \mathrm{lumped}} + c_L S^{(e)}$
with lumped mass (Eq. (22)). -/
@[expose, nolint defsWithUnderscore] def edgeLumpedLocalOperator (e : BEdge) (cI cL : ℝ) :
    Matrix (Fin (n e + 1)) (Fin (n e + 1)) ℝ :=
  cI • edgeLumpedMassMatrix G n e + cL • edgeStiffnessMatrix G n e

/-- Definitional unfolding of `edgeLumpedLocalOperator`. -/
theorem edgeLumpedLocalOperator_def (e : BEdge) (cI cL : ℝ) :
    edgeLumpedLocalOperator G n e cI cL =
      cI • edgeLumpedMassMatrix G n e + cL • edgeStiffnessMatrix G n e := rfl
/-- Entry formula for `edgeLumpedLocalOperator`. -/
@[simp] theorem edgeLumpedLocalOperator_apply (e : BEdge) (cI cL : ℝ) (j l : Fin (n e + 1)) :
    edgeLumpedLocalOperator G n e cI cL j l = cI * edgeLumpedMassMatrix G n e j l +
      cL * edgeStiffnessEntry (localMeshStep G n e) (n e) j l := rfl

end LocalEdgeOperators

section PositiveDefinitenessLocal

variable {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ)

private lemma isSymm_of_symm_entry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hs : ∀ j l, A j l = A l j) : A.IsSymm := by ext j l; exact hs l j

private lemma isSymm_edgeConsistentMassMatrix (e : BEdge) :
    (edgeConsistentMassMatrix G n e).IsSymm :=
  isSymm_of_symm_entry _ fun j l ↦ by
    simp only [edgeConsistentMassMatrix_apply, edgeMassEntry_def]
    by_cases hjl : j = l; · subst hjl; rfl
    · simp only [hjl, Ne.symm hjl, ↓reduceIte, or_comm]

private lemma isSymm_edgeStiffnessMatrix (e : BEdge) :
    (edgeStiffnessMatrix G n e).IsSymm :=
  isSymm_of_symm_entry _ fun j l ↦ by
    simp only [edgeStiffnessMatrix_apply, edgeStiffnessEntry_def]
    by_cases hjl : j = l; · subst hjl; rfl
    · simp only [hjl, Ne.symm hjl, ↓reduceIte, or_comm]

private lemma sum_ite_pair_quadForm {m : ℕ} (x : Fin (m + 1) → ℝ) (i₀ l₀ : Fin (m + 1)) (c : ℝ) :
    (∑ j : Fin (m + 1), ∑ l : Fin (m + 1), x j * x l * (if j = i₀ ∧ l = l₀ then c else 0)) =
      x i₀ * x l₀ * c := by
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single l₀]
  · simp
  · intro l _ hl; simp [hl]
  · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro j _ hj; exact Finset.sum_eq_zero fun l _ ↦ by simp [hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma sum_ite_pair_quadForm' {m : ℕ} (x : Fin (m + 1) → ℝ) (i₀ l₀ : Fin (m + 1)) (c : ℝ) :
    (∑ l : Fin (m + 1), ∑ j : Fin (m + 1), x j * x l * (if j = i₀ ∧ l = l₀ then c else 0)) =
      x i₀ * x l₀ * c := by rw [Finset.sum_comm]; exact sum_ite_pair_quadForm x i₀ l₀ c

private lemma sum_cellPairSum_quadForm {m : ℕ} (cDiag cOff : ℝ) (x : Fin (m + 1) → ℝ) :
    (∑ j : Fin (m + 1), ∑ l : Fin (m + 1), x j * x l * ∑ k : Fin m, cellPairSum cDiag cOff k j l) =
    ∑ k : Fin m,
      (cDiag * x k.castSucc ^ 2 + 2 * cOff * x k.castSucc * x k.succ +
        cDiag * x k.succ ^ 2) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [cellPairSum_def, mul_add]; simp_rw [Finset.sum_add_distrib]
  simp_rw [sum_ite_pair_quadForm']; ring

private lemma sum_ite_adj_cell {m : ℕ} (c : ℝ) (j l : Fin (m + 1)) :
    (∑ k : Fin m, if j = k.castSucc ∧ l = k.succ then c else 0) =
      if j.1 + 1 = l.1 then c else 0 := by
  by_cases h1 : j.1 + 1 = l.1
  · let k0 : Fin m := ⟨j.1, by have := l.isLt; omega⟩
    rw [ite_eq_left h1, Finset.sum_eq_single k0]
    · exact ite_eq_left ⟨Fin.ext rfl, Fin.ext (by dsimp [k0]; omega)⟩
    · intro k _ hk; exact ite_eq_right fun ⟨hj, _⟩ ↦ hk (Fin.ext (congrArg Fin.val hj).symm)
    · intro hm; exact absurd (Finset.mem_univ k0) hm
  · rw [ite_eq_right h1]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨h1', h2'⟩ ↦ h1 (h1' ▸ h2' ▸ rfl)

private lemma sum_cellPairSum_stiffness_entry (h : ℝ) {m : ℕ} (hm : 1 ≤ m) (j l : Fin (m + 1)) :
    (∑ k : Fin m, cellPairSum (1 / h) (-(1 / h)) k j l) = edgeStiffnessEntry h m j l := by
  simp only [cellPairSum_def, edgeStiffnessEntry_def, Finset.sum_add_distrib]
  have hswap : (∑ k : Fin m, if j = k.succ ∧ l = k.castSucc then -(1 / h) else 0) =
      ∑ k : Fin m, if l = k.castSucc ∧ j = k.succ then -(1 / h) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [and_comm]
  rw [hswap, sum_ite_adj_cell, sum_ite_adj_cell]
  by_cases hjl : j = l
  · subst hjl; rw [ite_eq_left rfl, ite_eq_right (show ¬ (j.1 + 1 = j.1) by omega), add_zero]
    have h0 : (∑ k : Fin m, if j = k.castSucc ∧ j = k.castSucc then 1 / h else 0) =
        if j.1 < m then 1 / h else 0 := by
      by_cases hjm : j.1 < m
      · rw [ite_eq_left hjm, Finset.sum_eq_single (⟨j.1, hjm⟩ : Fin m)]
        · simp
        · intro k _ hk
          simp [show j ≠ k.castSucc from fun heq ↦ hk (Fin.ext (congrArg Fin.val heq).symm)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right hjm]; exact Finset.sum_eq_zero fun k _ ↦
          by simp [show j ≠ k.castSucc from fun heq ↦ hjm (heq ▸ k.isLt)]
    have h1 : (∑ k : Fin m, if j = k.succ ∧ j = k.succ then 1 / h else 0) =
        if 0 < j.1 then 1 / h else 0 := by
      by_cases hj0 : 0 < j.1
      · let k0 : Fin m := ⟨j.1 - 1, by have := j.isLt; omega⟩
        rw [ite_eq_left hj0, Finset.sum_eq_single k0]
        · exact ite_eq_left ⟨Fin.ext (by dsimp [k0]; omega), Fin.ext (by dsimp [k0]; omega)⟩
        · intro k _ hk; exact ite_eq_right fun ⟨hj, _⟩ ↦
            hk (Fin.ext (by have := congrArg Fin.val hj; dsimp [k0] at *; omega))
        · intro hm; exact absurd (Finset.mem_univ k0) hm
      · rw [ite_eq_right hj0]
        exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨hj, _⟩ ↦ hj0 (hj ▸ Nat.succ_pos k.1)
    rw [h0, h1]; by_cases hj0 : j.1 = 0
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero, ite_eq_left (Or.inl hj0)]; ring
    · by_cases hjm : j.1 = m
      · rw [ite_eq_right (by omega), ite_eq_left (Nat.pos_of_ne_zero hj0), zero_add,
          ite_eq_left (Or.inr hjm)]; ring
      · rw [ite_eq_left (by have := j.isLt; omega), ite_eq_left (Nat.pos_of_ne_zero hj0),
          ite_eq_right (not_or.mpr ⟨hj0, hjm⟩)]; ring
  · have hne1 : ∀ k : Fin m, ¬ (j = k.castSucc ∧ l = k.castSucc) := fun k c ↦
      hjl (c.1.trans c.2.symm)
    have hne2 : ∀ k : Fin m, ¬ (j = k.succ ∧ l = k.succ) := fun k c ↦ hjl (c.1.trans c.2.symm)
    simp only [hjl, ↓reduceIte, hne1, hne2, Finset.sum_const_zero, zero_add, add_zero]
    by_cases h1 : j.1 + 1 = l.1
    · rw [ite_eq_left h1, ite_eq_right (show ¬ (l.1 + 1 = j.1) by omega),
        ite_eq_left (Or.inl h1), add_zero]
    · rw [ite_eq_right h1, zero_add]; by_cases h2 : l.1 + 1 = j.1
      · rw [ite_eq_left h2, ite_eq_left (Or.inr h2)]
      · rw [ite_eq_right h2, ite_eq_right (by tauto)]

private lemma dotProduct_eq_cellPairSum_quadForm {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (cDiag cOff : ℝ) (hA : ∀ j l, A j l = ∑ k : Fin m, cellPairSum cDiag cOff k j l)
    (x : Fin (m + 1) → ℝ) :
    dotProduct x (A *ᵥ x) = ∑ k : Fin m,
      (cDiag * x k.castSucc ^ 2 + 2 * cOff * x k.castSucc * x k.succ +
        cDiag * x k.succ ^ 2) := by
  have h1 : dotProduct x (A *ᵥ x) = ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
      x j * x l * ∑ k : Fin m, cellPairSum cDiag cOff k j l := by
    simp only [dotProduct, Matrix.mulVec, hA]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1, sum_cellPairSum_quadForm]

private lemma quadForm_edgeConsistentMassMatrix {e : BEdge} (hn : 1 ≤ n e)
    (x : Fin (n e + 1) → ℝ) :
    dotProduct x (edgeConsistentMassMatrix G n e *ᵥ x) =
      ∑ k : Fin (n e), (localMeshStep G n e / 3) *
        (x k.castSucc ^ 2 + x k.castSucc * x k.succ + x k.succ ^ 2) := by
  rw [dotProduct_eq_cellPairSum_quadForm (edgeConsistentMassMatrix G n e)
    (localMeshStep G n e / 3) (localMeshStep G n e / 6)
    (fun j l ↦ (sum_cellPairSum_mass (localMeshStep G n e) hn j l).symm)]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma quadForm_edgeStiffnessMatrix {e : BEdge} (hn : 1 ≤ n e) (x : Fin (n e + 1) → ℝ) :
    dotProduct x (edgeStiffnessMatrix G n e *ᵥ x) =
      ∑ k : Fin (n e), (1 / localMeshStep G n e) * (x k.castSucc - x k.succ) ^ 2 := by
  rw [dotProduct_eq_cellPairSum_quadForm (edgeStiffnessMatrix G n e)
    (1 / localMeshStep G n e) (-(1 / localMeshStep G n e))
    (fun j l ↦ (sum_cellPairSum_stiffness_entry (localMeshStep G n e) hn j l).symm)]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive definiteness of `edgeConsistentMassMatrix G n e` whenever `1 ≤ n e`. -/
theorem posDef_edgeConsistentMassMatrix {e : BEdge} (hn : 1 ≤ n e) :
    (edgeConsistentMassMatrix G n e).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_edgeConsistentMassMatrix G n e), fun x hx ↦ ?_⟩
  rw [star_trivial, quadForm_edgeConsistentMassMatrix G n hn x]
  have hh3 : 0 < localMeshStep G n e / 3 := div_pos (localMeshStep_pos G hn) zero_lt_three
  have hnonneg : ∀ k : Fin (n e), 0 ≤ (localMeshStep G n e / 3) *
      (x k.castSucc ^ 2 + x k.castSucc * x k.succ + x k.succ ^ 2) := fun k ↦
    mul_nonneg hh3.le (by nlinarith [sq_nonneg (x k.castSucc + x k.succ / 2), sq_nonneg (x k.succ)])
  by_contra hle; push Not at hle
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp
    (le_antisymm hle (Finset.sum_nonneg fun k _ ↦ hnonneg k))
  apply hx; ext j; simp only [Pi.zero_apply]
  have hvanish : ∀ k : Fin (n e), x k.castSucc = 0 ∧ x k.succ = 0 := fun k ↦ by
    have hq := (mul_eq_zero.mp (hzero k (Finset.mem_univ k))).resolve_left hh3.ne'
    have hsq : (x k.castSucc + x k.succ / 2) ^ 2 + 3 * (x k.succ / 2) ^ 2 = 0 := by linarith
    have hs1 : x k.succ / 2 = 0 := by
      nlinarith [sq_nonneg (x k.castSucc + x k.succ / 2), sq_nonneg (x k.succ / 2)]
    have hs2 : x k.castSucc + x k.succ / 2 = 0 := by
      nlinarith [sq_nonneg (x k.castSucc + x k.succ / 2), sq_nonneg (x k.succ / 2)]
    exact ⟨by linarith, by linarith⟩
  by_cases hjm : j.1 < n e
  · rw [show j = (⟨j.1, hjm⟩ : Fin (n e)).castSucc from Fin.ext rfl]; exact (hvanish _).1
  · rw [show j = (⟨n e - 1, by omega⟩ : Fin (n e)).succ from
      Fin.ext (by have := j.isLt; dsimp; omega)]; exact (hvanish _).2

/-- Positive definiteness of `edgeLumpedMassMatrix G n e` whenever `1 ≤ n e`. -/
theorem posDef_edgeLumpedMassMatrix {e : BEdge} (hn : 1 ≤ n e) :
    (edgeLumpedMassMatrix G n e).PosDef := by
  rw [edgeLumpedMassMatrix_def]; refine Matrix.PosDef.diagonal fun j ↦ ?_
  have hrow : (∑ l, edgeConsistentMassMatrix G n e j l) =
      ∑ l, edgeMassEntry (localMeshStep G n e) (n e) j l := rfl
  rw [hrow, sum_edgeMassEntry_row (localMeshStep G n e) hn j]
  split_ifs
  · exact div_pos (localMeshStep_pos G hn) zero_lt_two
  · exact localMeshStep_pos G hn

/-- Positive semidefiniteness of `edgeStiffnessMatrix G n e`. -/
theorem posSemidef_edgeStiffnessMatrix (e : BEdge) :
    (edgeStiffnessMatrix G n e).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_edgeStiffnessMatrix G n e)) fun x ↦ ?_
  rw [star_trivial]
  by_cases hn : 1 ≤ n e
  · rw [quadForm_edgeStiffnessMatrix G n hn x]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (one_div_nonneg.mpr (localMeshStep_nonneg G n e)) (sq_nonneg _)
  · have hn0 : n e = 0 := by omega
    have hzero : edgeStiffnessMatrix G n e = 0 := by
      ext j l; simp [edgeStiffnessMatrix_apply, edgeStiffnessEntry_def, localMeshStep_def, hn0]
    simp [hzero]

private lemma posDef_smul_add_posSemidef {m : ℕ} {M S : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (hS : S.PosSemidef) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) :
    (cI • M + cL • S).PosDef := by
  have hM' : (cI • M).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isHermitian_iff_isSymm.mp hM.1).smul cI),
      fun x hx ↦ ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hcI ((Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hx)
  exact hM'.add_posSemidef (hS.smul hcL)

/-- Positive definiteness of `edgeLocalOperator G n e cI cL` for `0 < cI` and `0 ≤ cL`. -/
theorem posDef_edgeLocalOperator {e : BEdge} (hn : 1 ≤ n e) {cI cL : ℝ}
    (hcI : 0 < cI) (hcL : 0 ≤ cL) : (edgeLocalOperator G n e cI cL).PosDef :=
  posDef_smul_add_posSemidef (posDef_edgeConsistentMassMatrix G n hn)
    (posSemidef_edgeStiffnessMatrix G n e) hcI hcL

/-- Positive definiteness of `edgeLumpedLocalOperator G n e cI cL` for `0 < cI` and `0 ≤ cL`. -/
theorem posDef_edgeLumpedLocalOperator {e : BEdge} (hn : 1 ≤ n e) {cI cL : ℝ}
    (hcI : 0 < cI) (hcL : 0 ≤ cL) : (edgeLumpedLocalOperator G n e cI cL).PosDef :=
  posDef_smul_add_posSemidef (posDef_edgeLumpedMassMatrix G n hn)
    (posSemidef_edgeStiffnessMatrix G n e) hcI hcL

end PositiveDefinitenessLocal

/-! ### 3. Interior/Boundary Block Decomposition, Sparsity, and Local Schur Complement -/

section EdgeBlockDecomposition

/-- Embedding of strictly interior edge nodes `Fin (m - 1)` into `Fin (m + 1)`. -/
@[expose, nolint defsWithUnderscore]
def edgeInteriorIdx {m : ℕ} (i : Fin (m - 1)) : Fin (m + 1) := ⟨i.1 + 1, by omega⟩

/-- Definitional unfolding of `edgeInteriorIdx`. -/
theorem edgeInteriorIdx_def {m : ℕ} (i : Fin (m - 1)) :
    edgeInteriorIdx i = ⟨i.1 + 1, by omega⟩ := rfl
/-- Injectivity of `edgeInteriorIdx`. -/
theorem edgeInteriorIdx_injective {m : ℕ} :
    Function.Injective (edgeInteriorIdx (m := m)) := by
  intro i j h; have := congrArg Fin.val h; dsimp [edgeInteriorIdx] at this; exact Fin.ext (by omega)

/-- Embedding of boundary endpoint nodes `Fin 2` (`0` = left `0`, `1` = right `Fin.last m`)
into `Fin (m + 1)`. -/
@[expose, nolint defsWithUnderscore]
def edgeBoundaryIdx {m : ℕ} (b : Fin 2) : Fin (m + 1) := if b = 0 then 0 else Fin.last m

/-- Definitional unfolding of `edgeBoundaryIdx`. -/
theorem edgeBoundaryIdx_def {m : ℕ} (b : Fin 2) :
    edgeBoundaryIdx b = (if b = 0 then 0 else Fin.last m : Fin (m + 1)) := rfl
/-- Left boundary index `edgeBoundaryIdx 0 = 0`. -/
@[simp] theorem edgeBoundaryIdx_zero {m : ℕ} : (edgeBoundaryIdx 0 : Fin (m + 1)) = 0 := rfl
/-- Right boundary index `edgeBoundaryIdx 1 = Fin.last m`. -/
@[simp] theorem edgeBoundaryIdx_one {m : ℕ} :
    (edgeBoundaryIdx 1 : Fin (m + 1)) = Fin.last m := rfl
/-- Injectivity of `edgeBoundaryIdx` when `1 ≤ m`. -/
theorem edgeBoundaryIdx_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (edgeBoundaryIdx (m := m)) := by
  intro b c h; fin_cases b <;> fin_cases c
  · rfl
  · have := congrArg Fin.val h; simp at this; omega
  · have := congrArg Fin.val h; simp at this; omega
  · rfl

/-- Equivalence `Fin (m - 1) ⊕ Fin 2 ≃ Fin (m + 1)` partitioning local edge nodes into strictly
interior nodes `Fin (m - 1)` and boundary endpoint nodes `Fin 2`. -/
@[expose, nolint defsWithUnderscore]
def edgeBlockEquiv {m : ℕ} (hm : 1 ≤ m) : Fin (m - 1) ⊕ Fin 2 ≃ Fin (m + 1) where
  toFun := Sum.elim edgeInteriorIdx edgeBoundaryIdx
  invFun j := if hj0 : j.1 = 0 then Sum.inr 0
    else if hjm : j.1 = m then Sum.inr 1 else Sum.inl ⟨j.1 - 1, by omega⟩
  left_inv
    | Sum.inl i => by
        simp only [Sum.elim_inl, edgeInteriorIdx_def, show ¬ (i.1 + 1 = 0) by omega,
          ↓reduceDIte, show ¬ (i.1 + 1 = m) by have := i.isLt; omega]
        exact congrArg Sum.inl (Fin.ext (by simp only; omega))
    | Sum.inr b => by fin_cases b <;> simp [show m ≠ 0 by omega]
  right_inv j := by
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte, Sum.elim_inr, edgeBoundaryIdx_zero]; exact Fin.ext hj0.symm
    · by_cases hjm : j.1 = m
      · simp only [hjm, ↓reduceDIte, show m ≠ 0 by omega, Sum.elim_inr, edgeBoundaryIdx_one]
        exact Fin.ext hjm.symm
      · simp only [hj0, hjm, ↓reduceDIte, Sum.elim_inl]
        exact Fin.ext (by dsimp [edgeInteriorIdx]; omega)

/-- Interior `(I, I)` block $A_{II}^{(l,e)}$ of a local edge operator. -/
@[expose, nolint defsWithUnderscore]
def edgeInteriorBlock {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := A.submatrix edgeInteriorIdx edgeInteriorIdx

/-- Definitional unfolding of `edgeInteriorBlock`. -/
theorem edgeInteriorBlock_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    edgeInteriorBlock A = A.submatrix edgeInteriorIdx edgeInteriorIdx := rfl

/-- Entry formula for `edgeInteriorBlock`. -/
@[simp] theorem edgeInteriorBlock_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i j : Fin (m - 1)) :
    edgeInteriorBlock A i j = A ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ := rfl

/-- Interior-boundary `(I, Γ)` block $A_{I\Gamma}^{(l,e)}$ of a local edge operator. -/
@[expose, nolint defsWithUnderscore]
def edgeInteriorBoundaryBlock {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m - 1)) (Fin 2) ℝ := A.submatrix edgeInteriorIdx edgeBoundaryIdx

/-- Definitional unfolding of `edgeInteriorBoundaryBlock`. -/
theorem edgeInteriorBoundaryBlock_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    edgeInteriorBoundaryBlock A = A.submatrix edgeInteriorIdx edgeBoundaryIdx := rfl

/-- Entry formula for `edgeInteriorBoundaryBlock`. -/
@[simp] theorem edgeInteriorBoundaryBlock_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (i : Fin (m - 1)) (b : Fin 2) :
    edgeInteriorBoundaryBlock A i b = A ⟨i.1 + 1, by omega⟩ (edgeBoundaryIdx b) := rfl

/-- Boundary-interior `(Γ, I)` block $A_{\Gamma I}^{(l,e)}$ of a local edge operator. -/
@[expose, nolint defsWithUnderscore]
def edgeBoundaryInteriorBlock {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin 2) (Fin (m - 1)) ℝ := A.submatrix edgeBoundaryIdx edgeInteriorIdx

/-- Definitional unfolding of `edgeBoundaryInteriorBlock`. -/
theorem edgeBoundaryInteriorBlock_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    edgeBoundaryInteriorBlock A = A.submatrix edgeBoundaryIdx edgeInteriorIdx := rfl

/-- Entry formula for `edgeBoundaryInteriorBlock`. -/
@[simp] theorem edgeBoundaryInteriorBlock_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (b : Fin 2) (i : Fin (m - 1)) :
    edgeBoundaryInteriorBlock A b i = A (edgeBoundaryIdx b) ⟨i.1 + 1, by omega⟩ := rfl

/-- Boundary-boundary `(Γ, Γ)` block $A_{\Gamma\Gamma}^{(l,e)}$ of a local edge operator. -/
@[expose, nolint defsWithUnderscore]
def edgeBoundaryBlock {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := A.submatrix edgeBoundaryIdx edgeBoundaryIdx

/-- Definitional unfolding of `edgeBoundaryBlock`. -/
theorem edgeBoundaryBlock_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    edgeBoundaryBlock A = A.submatrix edgeBoundaryIdx edgeBoundaryIdx := rfl

/-- Entry formula for `edgeBoundaryBlock`. -/
@[simp] theorem edgeBoundaryBlock_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (b c : Fin 2) : edgeBoundaryBlock A b c = A (edgeBoundaryIdx b) (edgeBoundaryIdx c) := rfl

/-- Partitioned `2 × 2` block matrix `fromBlocks A_II A_IΓ A_ΓI A_ΓΓ` (Eq. (23)). -/
@[expose, nolint defsWithUnderscore]
def edgeBlockMatrix {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m - 1) ⊕ Fin 2) (Fin (m - 1) ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (edgeInteriorBlock A) (edgeInteriorBoundaryBlock A)
    (edgeBoundaryInteriorBlock A) (edgeBoundaryBlock A)

/-- Definitional unfolding of `edgeBlockMatrix`. -/
theorem edgeBlockMatrix_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    edgeBlockMatrix A = Matrix.fromBlocks (edgeInteriorBlock A) (edgeInteriorBoundaryBlock A)
      (edgeBoundaryInteriorBlock A) (edgeBoundaryBlock A) := rfl

/-- Reindexing `A` along `edgeBlockEquiv hm` produces `edgeBlockMatrix A`. -/
theorem submatrix_edgeBlockEquiv_eq_edgeBlockMatrix {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    A.submatrix (edgeBlockEquiv hm) (edgeBlockEquiv hm) = edgeBlockMatrix A := by
  ext (i | b) (j | c) <;> rfl

/-- Local `2 × 2` Schur complement $S^{(l,e)} = A_{\Gamma\Gamma}^{(l,e)} - A_{\Gamma I}^{(l,e)}
(A_{II}^{(l,e)})^{-1} A_{I\Gamma}^{(l,e)}$ from Eq. (28). -/
@[expose, nolint defsWithUnderscore]
def edgeSchurComplement {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  edgeBoundaryBlock A -
    edgeBoundaryInteriorBlock A * (edgeInteriorBlock A)⁻¹ * edgeInteriorBoundaryBlock A

/-- Definitional unfolding of `edgeSchurComplement`. -/
theorem edgeSchurComplement_def {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    edgeSchurComplement A = edgeBoundaryBlock A -
      edgeBoundaryInteriorBlock A * (edgeInteriorBlock A)⁻¹ * edgeInteriorBoundaryBlock A := rfl

private lemma edgeInteriorBoundaryBlock_eq_zero_of_tridiag {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (htrid : ∀ j l : Fin (m + 1), j ≠ l → ¬ (j.1 + 1 = l.1 ∨ l.1 + 1 = j.1) → A j l = 0)
    (i : Fin (m - 1)) (b : Fin 2)
    (hnot : ¬ ((b = 0 ∧ i.1 = 0) ∨ (b = 1 ∧ i.1 + 2 = m))) :
    edgeInteriorBoundaryBlock A i b = 0 := by
  rw [edgeInteriorBoundaryBlock_apply]
  fin_cases b
  · have hi0 : i.1 ≠ 0 := fun h ↦ hnot (Or.inl ⟨rfl, h⟩)
    refine htrid _ _ (fun h ↦ ?_) (by dsimp; omega)
    have := congrArg Fin.val h; dsimp at this; omega
  · have hil : i.1 + 2 ≠ m := fun h ↦ hnot (Or.inr ⟨rfl, h⟩)
    simp only [edgeBoundaryIdx, Fin.last, Fin.mk_eq_zero, one_ne_zero, ↓reduceIte]
    refine htrid _ _ (fun h ↦ ?_)
      (by have := i.isLt; change ¬ (i.1 + 1 + 1 = m ∨ m + 1 = i.1 + 1); omega)
    have hv : i.1 + 1 = m := congrArg Fin.val h; have := i.isLt; omega

/-- Two-entry boundary sparsity of `edgeInteriorBoundaryBlock` for `edgeLocalOperator`:
only `b = 0, i.1 = 0` and `b = 1, i.1 = n e - 2` can be nonzero. -/
theorem edgeInteriorBoundaryBlock_edgeLocalOperator_eq_zero {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (e : BEdge) (cI cL : ℝ)
    (i : Fin (n e - 1)) (b : Fin 2) (hnot : ¬ ((b = 0 ∧ i.1 = 0) ∨ (b = 1 ∧ i.1 + 2 = n e))) :
    edgeInteriorBoundaryBlock (edgeLocalOperator G n e cI cL) i b = 0 :=
  edgeInteriorBoundaryBlock_eq_zero_of_tridiag _ (fun j l hjl hnadj ↦ by
    simp [edgeLocalOperator_apply, edgeMassEntry_def, edgeStiffnessEntry_def, hjl, hnadj]) i b hnot

/-- Two-entry boundary sparsity of `edgeBoundaryInteriorBlock` for `edgeLocalOperator`. -/
theorem edgeBoundaryInteriorBlock_edgeLocalOperator_eq_zero {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (e : BEdge) (cI cL : ℝ)
    (b : Fin 2) (i : Fin (n e - 1)) (hnot : ¬ ((b = 0 ∧ i.1 = 0) ∨ (b = 1 ∧ i.1 + 2 = n e))) :
    edgeBoundaryInteriorBlock (edgeLocalOperator G n e cI cL) b i = 0 := by
  rw [edgeBoundaryInteriorBlock_apply, edgeLocalOperator_apply,
    ← edgeConsistentMassMatrix_apply, ← edgeStiffnessMatrix_apply,
    (isSymm_edgeConsistentMassMatrix G n e).apply, (isSymm_edgeStiffnessMatrix G n e).apply]
  exact edgeInteriorBoundaryBlock_edgeLocalOperator_eq_zero G n e cI cL i b hnot

/-- Two-entry boundary sparsity of `edgeInteriorBoundaryBlock` for `edgeLumpedLocalOperator`. -/
theorem edgeInteriorBoundaryBlock_edgeLumpedLocalOperator_eq_zero {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (e : BEdge) (cI cL : ℝ)
    (i : Fin (n e - 1)) (b : Fin 2) (hnot : ¬ ((b = 0 ∧ i.1 = 0) ∨ (b = 1 ∧ i.1 + 2 = n e))) :
    edgeInteriorBoundaryBlock (edgeLumpedLocalOperator G n e cI cL) i b = 0 :=
  edgeInteriorBoundaryBlock_eq_zero_of_tridiag _ (fun j l hjl hnadj ↦ by
    simp [edgeLumpedLocalOperator_apply, edgeStiffnessEntry_def, hjl, hnadj]) i b hnot

/-- Positive definiteness of the interior block `edgeInteriorBlock A` when `A.PosDef`. -/
theorem edgeInteriorBlock_posDef {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosDef) : (edgeInteriorBlock A).PosDef := hA.submatrix edgeInteriorIdx_injective

/-- Positive definiteness of the local `2 × 2` Schur complement `edgeSchurComplement A` when
`A.PosDef` and `1 ≤ m`. -/
theorem edgeSchurComplement_posDef {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef) :
    (edgeSchurComplement A).PosDef := by
  have hB : (edgeBlockMatrix A).PosDef := by
    rw [← submatrix_edgeBlockEquiv_eq_edgeBlockMatrix hm]
    exact hA.submatrix (edgeBlockEquiv hm).injective
  have heq : Matrix.fromBlocks (edgeBoundaryBlock A) (edgeBoundaryInteriorBlock A)
      (edgeInteriorBoundaryBlock A) (edgeInteriorBlock A) =
      (edgeBlockMatrix A).submatrix (Equiv.sumComm (Fin 2) (Fin (m - 1)))
        (Equiv.sumComm (Fin 2) (Fin (m - 1))) := by ext (b | i) (c | j) <;> rfl
  have hswap : (Matrix.fromBlocks (edgeBoundaryBlock A) (edgeBoundaryInteriorBlock A)
      (edgeInteriorBoundaryBlock A) (edgeInteriorBlock A)).PosDef := by
    rw [heq]; exact hB.submatrix (Equiv.sumComm (Fin 2) (Fin (m - 1))).injective
  exact Matrix.PosDef.schurComplement₂₂_posDef hswap

/-- Main diagonal extraction of `edgeInteriorBlock A`. -/
@[nolint defsWithUnderscore] def edgeInteriorDiag {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i : Fin (m - 1)) : ℝ := edgeInteriorBlock A i i

/-- Subdiagonal extraction of `edgeInteriorBlock A`. -/
@[nolint defsWithUnderscore] def edgeInteriorLower {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin (m - 1 - 1)) : ℝ :=
  edgeInteriorBlock A ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩

/-- Superdiagonal extraction of `edgeInteriorBlock A`. -/
@[nolint defsWithUnderscore] def edgeInteriorUpper {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin (m - 1 - 1)) : ℝ :=
  edgeInteriorBlock A ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩

private lemma edgeInteriorBlock_eq_tridiagMatrix_of_offBand {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hoff : ∀ i j : Fin (m - 1), i ≠ j → i.1 ≠ j.1 + 1 → j.1 ≠ i.1 + 1 →
      A ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ = 0) :
    edgeInteriorBlock A =
      tridiagMatrix (edgeInteriorDiag A) (edgeInteriorLower A) (edgeInteriorUpper A) := by
  ext i j; rw [tridiagMatrix_def]; dsimp only
  by_cases hij : i = j
  · subst hij; simp [edgeInteriorDiag]
  · rw [ite_eq_right hij]; by_cases hlo : i.1 = j.1 + 1
    · rw [dite_eq_left hlo, edgeInteriorBlock_apply, edgeInteriorLower, edgeInteriorBlock_apply]
      congr 1; ext; dsimp; omega
    · rw [dite_eq_right hlo]; by_cases hup : j.1 = i.1 + 1
      · rw [dite_eq_left hup, edgeInteriorBlock_apply, edgeInteriorUpper, edgeInteriorBlock_apply]
        congr 1; ext; dsimp; omega
      · rw [dite_eq_right hup, edgeInteriorBlock_apply]; exact hoff i j hij hlo hup

/-- Identification of `edgeInteriorBlock (edgeLocalOperator G n e cI cL)` with `tridiagMatrix`. -/
theorem edgeInteriorBlock_edgeLocalOperator_eq_tridiagMatrix {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (e : BEdge) (cI cL : ℝ) :
    edgeInteriorBlock (edgeLocalOperator G n e cI cL) =
      tridiagMatrix (edgeInteriorDiag (edgeLocalOperator G n e cI cL))
        (edgeInteriorLower (edgeLocalOperator G n e cI cL))
        (edgeInteriorUpper (edgeLocalOperator G n e cI cL)) := by
  refine edgeInteriorBlock_eq_tridiagMatrix_of_offBand _ fun i j hij hlo hup ↦ ?_
  have hne : (⟨i.1 + 1, by omega⟩ : Fin (n e + 1)) ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hadj : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
  simp [edgeLocalOperator_apply, edgeMassEntry_def, edgeStiffnessEntry_def, hne, hadj]

/-- Identification of `edgeInteriorBlock (edgeLumpedLocalOperator G n e cI cL)` with
`tridiagMatrix`. -/
theorem edgeInteriorBlock_edgeLumpedLocalOperator_eq_tridiagMatrix {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (e : BEdge) (cI cL : ℝ) :
    edgeInteriorBlock (edgeLumpedLocalOperator G n e cI cL) =
      tridiagMatrix (edgeInteriorDiag (edgeLumpedLocalOperator G n e cI cL))
        (edgeInteriorLower (edgeLumpedLocalOperator G n e cI cL))
        (edgeInteriorUpper (edgeLumpedLocalOperator G n e cI cL)) := by
  refine edgeInteriorBlock_eq_tridiagMatrix_of_offBand _ fun i j hij hlo hup ↦ ?_
  have hne : (⟨i.1 + 1, by omega⟩ : Fin (n e + 1)) ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hadj : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
  simp [edgeLumpedLocalOperator_apply, edgeStiffnessEntry_def, hne, hadj]

private lemma consistent_strictDiagDom_bounds {cI cL h : ℝ}
    (hcI : 0 < cI) (hcL : 0 ≤ cL) (hh : 0 < h) :
    |cI * (h / 6) - cL * (1 / h)| < cI * (h / 3) + cL * (1 / h) ∧
    |cI * (h / 6) - cL * (1 / h)| + |cI * (h / 6) - cL * (1 / h)| <
      cI * (2 * h / 3) + cL * (2 / h) := by
  have h1h : 0 < 1 / h := one_div_pos.mpr hh
  set X : ℝ := cI * h; set Y : ℝ := cL * (1 / h)
  have hX6 : 0 < X / 6 := div_pos (mul_pos hcI hh) (by norm_num)
  have hoff : |cI * (h / 6) - cL * (1 / h)| ≤ X / 6 + Y := by
    calc |cI * (h / 6) - cL * (1 / h)| ≤ |cI * (h / 6)| + |cL * (1 / h)| := abs_sub _ _
      _ = X / 6 + Y := by
          rw [abs_of_pos (mul_pos hcI (div_pos hh (by norm_num))),
            abs_of_nonneg (mul_nonneg hcL h1h.le)]; dsimp [X, Y]; ring
  have h1 : cI * (h / 3) + cL * (1 / h) = 2 * (X / 6) + Y := by dsimp [X, Y]; ring
  have h2 : cI * (2 * h / 3) + cL * (2 / h) = 4 * (X / 6) + 2 * Y := by dsimp [X, Y]; ring
  exact ⟨by linarith, by linarith⟩

private lemma interior_consistent_entries {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) (e : BEdge) (cI cL : ℝ) :
    (∀ i : Fin (n e - 1),
      edgeInteriorDiag (edgeLocalOperator G n e cI cL) i =
        cI * (2 * localMeshStep G n e / 3) + cL * (2 / localMeshStep G n e)) ∧
    (∀ k : Fin (n e - 1 - 1),
      edgeInteriorLower (edgeLocalOperator G n e cI cL) k =
        cI * (localMeshStep G n e / 6) - cL * (1 / localMeshStep G n e)) ∧
    (∀ k : Fin (n e - 1 - 1),
      edgeInteriorUpper (edgeLocalOperator G n e cI cL) k =
        cI * (localMeshStep G n e / 6) - cL * (1 / localMeshStep G n e)) := by
  refine ⟨fun i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h2 : (⟨i.1 + 1, by omega⟩ : Fin (n e + 1)).1 ≠ n e := by have := i.isLt; dsimp; omega
    simp [edgeInteriorDiag, edgeMassEntry_def, edgeStiffnessEntry_def, h2]
  · have hne : (⟨(⟨k.1 + 1, by omega⟩ : Fin (n e - 1)).1 + 1, by omega⟩ : Fin (n e + 1)) ≠
        ⟨(⟨k.1, by omega⟩ : Fin (n e - 1)).1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [edgeInteriorLower, edgeMassEntry_def, edgeStiffnessEntry_def, hne, sub_eq_add_neg]
  · have hne : (⟨(⟨k.1, by omega⟩ : Fin (n e - 1)).1 + 1, by omega⟩ : Fin (n e + 1)) ≠
        ⟨(⟨k.1 + 1, by omega⟩ : Fin (n e - 1)).1 + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [edgeInteriorUpper, edgeMassEntry_def, edgeStiffnessEntry_def, hne, sub_eq_add_neg]

/-- Exact Thomas solver equality `thomasSolve ... b = (edgeInteriorBlock A)⁻¹ *ᵥ b` for the
consistent local edge operator `A = edgeLocalOperator G n e cI cL` (`0 < cI`, `0 ≤ cL`). -/
theorem thomasSolve_edgeInteriorBlock_eq_inv_mulVec {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (b : Fin (n e - 1) → ℝ) :
    thomasSolve (edgeInteriorDiag (edgeLocalOperator G n e cI cL))
        (edgeInteriorLower (edgeLocalOperator G n e cI cL))
        (edgeInteriorUpper (edgeLocalOperator G n e cI cL)) b =
      (edgeInteriorBlock (edgeLocalOperator G n e cI cL))⁻¹ *ᵥ b := by
  obtain ⟨hd, hlo, hup⟩ := interior_consistent_entries G n e cI cL
  obtain ⟨hbnd, hint⟩ := consistent_strictDiagDom_bounds hcI hcL (localMeshStep_pos G hn)
  have hstep : cI * (localMeshStep G n e / 3) + cL * (1 / localMeshStep G n e) <
      cI * (2 * localMeshStep G n e / 3) + cL * (2 / localMeshStep G n e) := by
    have h1 : 0 < cI * (localMeshStep G n e / 3) :=
      mul_pos hcI (div_pos (localMeshStep_pos G hn) zero_lt_three)
    have h2 : 0 ≤ cL * (1 / localMeshStep G n e) :=
      mul_nonneg hcL (one_div_nonneg.mpr (localMeshStep_nonneg G n e))
    have heq : cI * (2 * localMeshStep G n e / 3) + cL * (2 / localMeshStep G n e) =
        2 * (cI * (localMeshStep G n e / 3)) + 2 * (cL * (1 / localMeshStep G n e)) := by ring
    linarith
  have hpiv := (pos_thomasDiagPivot_of_strictDiagDom (m := n e - 1)
    (d := edgeInteriorDiag (edgeLocalOperator G n e cI cL))
    (d_lo := edgeInteriorLower (edgeLocalOperator G n e cI cL))
    (d_up := edgeInteriorUpper (edgeLocalOperator G n e cI cL))
    (fun hm ↦ by rw [hd]; linarith [abs_nonneg (cI * (localMeshStep G n e / 6) -
      cL * (1 / localMeshStep G n e))])
    (fun hm ↦ by rw [hd, hup]; linarith)
    (fun k hk ↦ by rw [hd, hlo, hup]; exact hint)
    (fun hm ↦ by rw [hd, hlo]; linarith)).2
  rw [edgeInteriorBlock_edgeLocalOperator_eq_tridiagMatrix]
  exact thomasSolve_eq_inv_mulVec (fun i ↦ (hpiv i).ne') b

end EdgeBlockDecomposition

/-! ### 4. Section 3.4 Permutation into Tridiagonal Form and Neumann Schur Equivalence -/

section NeumannReordering

/-- Explicit node reordering equivalence `Fin (m + 2) ≃ Fin m ⊕ Fin 2` corresponding to the
permutation matrix $P$ in Section 3.4 (lines 369–373): `0 ↦ Sum.inr 0`, `i + 1 ↦ Sum.inl i`,
`m + 1 ↦ Sum.inr 1`. -/
@[expose, nolint defsWithUnderscore]
def edgeNodeReorderEquiv (m : ℕ) : Fin (m + 2) ≃ Fin m ⊕ Fin 2 where
  toFun j := if hj0 : j.1 = 0 then Sum.inr 0
    else if hjm : j.1 = m + 1 then Sum.inr 1 else Sum.inl ⟨j.1 - 1, by omega⟩
  invFun
    | Sum.inl i => ⟨i.1 + 1, by omega⟩
    | Sum.inr b => if b = 0 then 0 else Fin.last (m + 1)
  left_inv j := by
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceDIte]; exact Fin.ext hj0.symm
    · by_cases hjm : j.1 = m + 1
      · simp only [hjm, ↓reduceDIte]; exact Fin.ext hjm.symm
      · simp only [hj0, hjm, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
  right_inv
    | Sum.inl i => by
        simp only [show ¬ (i.1 + 1 = 0) by omega, ↓reduceDIte,
          show ¬ (i.1 + 1 = m + 1) by have := i.isLt; omega]
        exact congrArg Sum.inl (Fin.ext (by simp only; omega))
    | Sum.inr b => by fin_cases b <;> simp

/-- `edgeNodeReorderEquiv m 0 = Sum.inr 0`. -/
@[simp] theorem edgeNodeReorderEquiv_zero (m : ℕ) : edgeNodeReorderEquiv m 0 = Sum.inr 0 := rfl

/-- `edgeNodeReorderEquiv m (Fin.last (m + 1)) = Sum.inr 1`. -/
@[simp] theorem edgeNodeReorderEquiv_last (m : ℕ) :
    edgeNodeReorderEquiv m (Fin.last (m + 1)) = Sum.inr 1 := by simp [edgeNodeReorderEquiv]

/-- `edgeNodeReorderEquiv m ⟨i.1 + 1, _⟩ = Sum.inl i`. -/
@[simp] theorem edgeNodeReorderEquiv_succ_interior (m : ℕ) (i : Fin m) :
    edgeNodeReorderEquiv m ⟨i.1 + 1, by omega⟩ = Sum.inl i := by
  simp only [edgeNodeReorderEquiv, Equiv.coe_fn_mk, show ¬ (i.1 + 1 = 0) by omega,
    ↓reduceDIte, show ¬ (i.1 + 1 = m + 1) by have := i.isLt; omega]
  exact congrArg Sum.inl (Fin.ext (by simp only; omega))

/-- Permutation matrix $P$ (lines 369–373) realizing `edgeNodeReorderEquiv m`. -/
@[expose, nolint defsWithUnderscore]
def edgeReorderPermMatrix (m : ℕ) : Matrix (Fin (m + 2)) (Fin m ⊕ Fin 2) ℝ :=
  fun i x ↦ if edgeNodeReorderEquiv m i = x then 1 else 0

/-- Definitional unfolding of `edgeReorderPermMatrix`. -/
theorem edgeReorderPermMatrix_def (m : ℕ) :
    edgeReorderPermMatrix m = fun i x ↦ if edgeNodeReorderEquiv m i = x then 1 else 0 := rfl

/-- Entry formula for `edgeReorderPermMatrix`. -/
@[simp] theorem edgeReorderPermMatrix_apply (m : ℕ) (i : Fin (m + 2)) (x : Fin m ⊕ Fin 2) :
    edgeReorderPermMatrix m i x = if edgeNodeReorderEquiv m i = x then 1 else 0 := rfl

/-- Conjugating `edgeBlockMatrix A` by `edgeReorderPermMatrix (m - 1)` (`P * B * Pᵀ`) equals
reindexing `edgeBlockMatrix A` along `edgeNodeReorderEquiv (m - 1)`. -/
theorem edgeReorderPermMatrix_mul_mul_transpose {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    edgeReorderPermMatrix (m - 1) * edgeBlockMatrix A * (edgeReorderPermMatrix (m - 1))ᵀ =
      (edgeBlockMatrix A).submatrix
        (edgeNodeReorderEquiv (m - 1)) (edgeNodeReorderEquiv (m - 1)) := by
  ext i k; simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeReorderPermMatrix_apply,
    Matrix.submatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma edgeBlockEquiv_edgeNodeReorderEquiv {m : ℕ} (hm : 1 ≤ m)
    (i : Fin ((m - 1) + 2)) :
    edgeBlockEquiv hm (edgeNodeReorderEquiv (m - 1) i) = finCongr (by omega) i := by
  by_cases hi0 : i.1 = 0
  · rw [show i = 0 from Fin.ext hi0]; simp [edgeBlockEquiv]
  · by_cases him : i.1 = (m - 1) + 1
    · rw [show i = Fin.last ((m - 1) + 1) from Fin.ext him]
      simp only [edgeNodeReorderEquiv_last, edgeBlockEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
        edgeBoundaryIdx_one, finCongr_apply]
      ext; simp
    · let r : Fin (m - 1) := ⟨i.1 - 1, by omega⟩
      rw [show i = ⟨r.1 + 1, by omega⟩ from Fin.ext (by dsimp [r]; omega),
        edgeNodeReorderEquiv_succ_interior]
      simp only [edgeBlockEquiv, Equiv.coe_fn_mk, Sum.elim_inl, edgeInteriorIdx, finCongr_apply]
      exact Fin.ext rfl

/-- Reindexing `edgeBlockMatrix A` along `edgeNodeReorderEquiv (m - 1)` recovers `A` on
`Fin ((m - 1) + 2)`. -/
theorem edgeBlockMatrix_submatrix_edgeNodeReorderEquiv {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (edgeBlockMatrix A).submatrix
        (edgeNodeReorderEquiv (m - 1)) (edgeNodeReorderEquiv (m - 1)) =
      A.submatrix (finCongr (by omega)) (finCongr (by omega)) := by
  rw [← submatrix_edgeBlockEquiv_eq_edgeBlockMatrix hm]
  ext i k; simp only [Matrix.submatrix_apply, edgeBlockEquiv_edgeNodeReorderEquiv hm]

/-- Main diagonal of `edgeReorderedTridiag`. -/
@[nolint defsWithUnderscore] def edgeReorderedDiag {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i : Fin ((m - 1) + 2)) : ℝ :=
  A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩

/-- Subdiagonal of `edgeReorderedTridiag`. -/
@[nolint defsWithUnderscore] def edgeReorderedLower {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin (((m - 1) + 2) - 1)) : ℝ :=
  A ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩

/-- Superdiagonal of `edgeReorderedTridiag`. -/
@[nolint defsWithUnderscore] def edgeReorderedUpper {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin (((m - 1) + 2) - 1)) : ℝ :=
  A ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩

/-- Tridiagonal matrix $P A^{(l,e)} P^T$ (lines 376–389) in natural
geometric ordering `[left, interior_0, ..., interior_{m-2}, right]`. -/
@[expose, nolint defsWithUnderscore] def edgeReorderedTridiag {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin ((m - 1) + 2)) (Fin ((m - 1) + 2)) ℝ :=
  tridiagMatrix (edgeReorderedDiag hm A) (edgeReorderedLower hm A) (edgeReorderedUpper hm A)

/-- Definitional unfolding of `edgeReorderedTridiag`. -/
theorem edgeReorderedTridiag_def {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    edgeReorderedTridiag hm A =
      tridiagMatrix (edgeReorderedDiag hm A) (edgeReorderedLower hm A)
        (edgeReorderedUpper hm A) := rfl

private lemma edgeReordered_eq_tridiag_of_offBand {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hoff : ∀ i j : Fin ((m - 1) + 2), i ≠ j → i.1 ≠ j.1 + 1 → j.1 ≠ i.1 + 1 →
      A (finCongr (by omega) i) (finCongr (by omega) j) = 0) :
    edgeReorderPermMatrix (m - 1) * edgeBlockMatrix A * (edgeReorderPermMatrix (m - 1))ᵀ =
      edgeReorderedTridiag hm A := by
  rw [edgeReorderPermMatrix_mul_mul_transpose, edgeBlockMatrix_submatrix_edgeNodeReorderEquiv hm,
    edgeReorderedTridiag_def]
  ext i j; simp only [tridiagMatrix_def]; by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Matrix.submatrix_apply, edgeReorderedDiag, finCongr_apply]
    rfl
  · simp only [hij, ↓reduceIte]; by_cases hlo : i.1 = j.1 + 1
    · rw [dite_eq_left hlo]; simp only [Matrix.submatrix_apply, edgeReorderedLower, finCongr_apply]
      congr 1; ext; simp [hlo]
    · rw [dite_eq_right hlo]; by_cases hup : j.1 = i.1 + 1
      · rw [dite_eq_left hup]
        simp only [Matrix.submatrix_apply, edgeReorderedUpper, finCongr_apply]
        congr 1; ext; simp [hup]
      · rw [dite_eq_right hup, Matrix.submatrix_apply]; exact hoff i j hij hlo hup

/-- Exact equality $P A^{(l,e)} P^T = \mathrm{edgeReorderedTridiag}$ for `edgeLocalOperator`. -/
theorem edgeLocalOperator_reordered_eq_tridiag {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e) (cI cL : ℝ) :
    edgeReorderPermMatrix (n e - 1) * edgeBlockMatrix (edgeLocalOperator G n e cI cL) *
        (edgeReorderPermMatrix (n e - 1))ᵀ =
      edgeReorderedTridiag hn (edgeLocalOperator G n e cI cL) := by
  refine edgeReordered_eq_tridiag_of_offBand hn _ fun i j hij hlo hup ↦ ?_
  have hne1 : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
  simp [edgeLocalOperator_apply, edgeMassEntry_def, edgeStiffnessEntry_def, hij, hne1]

/-- Exact equality $P A_{\mathrm{lumped}}^{(l,e)} P^T = \mathrm{edgeReorderedTridiag}$ for
`edgeLumpedLocalOperator`. -/
theorem edgeLumpedLocalOperator_reordered_eq_tridiag {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e) (cI cL : ℝ) :
    edgeReorderPermMatrix (n e - 1) * edgeBlockMatrix (edgeLumpedLocalOperator G n e cI cL) *
        (edgeReorderPermMatrix (n e - 1))ᵀ =
      edgeReorderedTridiag hn (edgeLumpedLocalOperator G n e cI cL) := by
  refine edgeReordered_eq_tridiag_of_offBand hn _ fun i j hij hlo hup ↦ ?_
  have hne1 : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by omega
  simp [edgeLumpedLocalOperator_apply, edgeStiffnessEntry_def, hij, hne1]

/-- Padded reordered Neumann right-hand side `[r_left, 0, ..., 0, r_right]` from lines 376–389.
-/
@[expose, nolint defsWithUnderscore]
def edgeNeumannReorderedRhs (m : ℕ) (r : Fin 2 → ℝ) : Fin (m + 2) → ℝ :=
  Sum.elim (fun _ : Fin m ↦ (0 : ℝ)) r ∘ edgeNodeReorderEquiv m

/-- Definitional unfolding of `edgeNeumannReorderedRhs`. -/
theorem edgeNeumannReorderedRhs_def (m : ℕ) (r : Fin 2 → ℝ) :
    edgeNeumannReorderedRhs m r =
      Sum.elim (fun _ : Fin m ↦ (0 : ℝ)) r ∘ edgeNodeReorderEquiv m :=
  rfl

/-- Left boundary entry `edgeNeumannReorderedRhs m r 0 = r 0`. -/
@[simp] theorem edgeNeumannReorderedRhs_zero (m : ℕ) (r : Fin 2 → ℝ) :
    edgeNeumannReorderedRhs m r 0 = r 0 := by simp [edgeNeumannReorderedRhs_def]

/-- Right boundary entry `edgeNeumannReorderedRhs m r (Fin.last (m + 1)) = r 1`. -/
@[simp] theorem edgeNeumannReorderedRhs_last (m : ℕ) (r : Fin 2 → ℝ) :
    edgeNeumannReorderedRhs m r (Fin.last (m + 1)) = r 1 := by simp [edgeNeumannReorderedRhs_def]

/-- Interior entries of `edgeNeumannReorderedRhs m r` vanish. -/
@[simp] theorem edgeNeumannReorderedRhs_interior (m : ℕ) (r : Fin 2 → ℝ) (i : Fin m) :
    edgeNeumannReorderedRhs m r ⟨i.1 + 1, by omega⟩ = 0 := by simp [edgeNeumannReorderedRhs_def]

private lemma thomasSolve_edgeReorderedTridiag_of_bounds {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {dBnd dInt off : ℝ}
    (hbnd : ∀ j : Fin (m + 1), j.1 = 0 ∨ j.1 = m → A j j = dBnd)
    (hint : ∀ j : Fin (m + 1), j.1 ≠ 0 → j.1 ≠ m → A j j = dInt)
    (hoff : ∀ k : Fin (((m - 1) + 2) - 1),
      edgeReorderedLower hm A k = off ∧ edgeReorderedUpper hm A k = off)
    (hbnd_lt : |off| < dBnd) (hint_lt : |off| + |off| < dInt) (b : Fin ((m - 1) + 2) → ℝ) :
    thomasSolve (edgeReorderedDiag hm A) (edgeReorderedLower hm A) (edgeReorderedUpper hm A) b =
      (edgeReorderedTridiag hm A)⁻¹ *ᵥ b := by
  have hpiv := (pos_thomasDiagPivot_of_strictDiagDom (m := (m - 1) + 2)
    (d := edgeReorderedDiag hm A) (d_lo := edgeReorderedLower hm A)
    (d_up := edgeReorderedUpper hm A)
    (fun _ ↦ by dsimp [edgeReorderedDiag]; rw [hbnd _ (Or.inl rfl)]; linarith [abs_nonneg off])
    (fun _ ↦ by
      dsimp [edgeReorderedDiag]; change |edgeReorderedUpper hm A ⟨0, by omega⟩| < _
      rw [hbnd _ (Or.inl rfl), (hoff ⟨0, by omega⟩).2]; exact hbnd_lt)
    (fun k hk ↦ by
      dsimp [edgeReorderedDiag]; rw [hint _ (by dsimp; omega) (by dsimp; omega),
        (hoff ⟨k, by omega⟩).1, (hoff ⟨k + 1, hk⟩).2]; exact hint_lt)
    (fun _ ↦ by
      dsimp [edgeReorderedDiag]; rw [hbnd ⟨m - 1 + 1, by omega⟩ (Or.inr (by dsimp; omega)),
        (hoff ⟨((m - 1) + 2) - 2, by omega⟩).1]; exact hbnd_lt)).2
  rw [edgeReorderedTridiag_def]; exact thomasSolve_eq_inv_mulVec (fun i ↦ (hpiv i).ne') b

/-- Exact Thomas solver equality for `edgeReorderedTridiag hn (edgeLocalOperator G n e cI cL)`
when `0 < cI` and `0 ≤ cL`. -/
theorem thomasSolve_edgeReorderedTridiag_consistent_eq_inv_mulVec {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (b : Fin ((n e - 1) + 2) → ℝ) :
    thomasSolve (edgeReorderedDiag hn (edgeLocalOperator G n e cI cL))
        (edgeReorderedLower hn (edgeLocalOperator G n e cI cL))
        (edgeReorderedUpper hn (edgeLocalOperator G n e cI cL)) b =
      (edgeReorderedTridiag hn (edgeLocalOperator G n e cI cL))⁻¹ *ᵥ b := by
  obtain ⟨hbnd_lt, hint_lt⟩ := consistent_strictDiagDom_bounds hcI hcL (localMeshStep_pos G hn)
  refine thomasSolve_edgeReorderedTridiag_of_bounds hn _
    (fun j hj ↦ by
      rcases hj with hj0 | hjm
      · rw [show j = 0 from Fin.ext hj0]
        simp [edgeLocalOperator_apply, edgeMassEntry_def, edgeStiffnessEntry_def]
      · simp [edgeLocalOperator_apply, edgeMassEntry_def, edgeStiffnessEntry_def, hjm])
    (fun j h0 hm ↦ by simp [edgeLocalOperator_apply, edgeMassEntry_def, edgeStiffnessEntry_def,
      h0, hm])
    (fun k ↦ by
      have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (n e + 1)) ≠ ⟨k.1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      exact ⟨by simp [edgeReorderedLower, edgeLocalOperator_apply, edgeMassEntry_def,
          edgeStiffnessEntry_def, hne1, sub_eq_add_neg],
        by simp [edgeReorderedUpper, edgeLocalOperator_apply, edgeMassEntry_def,
          edgeStiffnessEntry_def, hne1.symm, sub_eq_add_neg]⟩) hbnd_lt hint_lt b

/-- Exact Thomas solver equality for
`edgeReorderedTridiag hn (edgeLumpedLocalOperator G n e cI cL)` when `0 < cI` and `0 ≤ cL`. -/
theorem thomasSolve_edgeReorderedTridiag_lumped_eq_inv_mulVec {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (b : Fin ((n e - 1) + 2) → ℝ) :
    thomasSolve (edgeReorderedDiag hn (edgeLumpedLocalOperator G n e cI cL))
        (edgeReorderedLower hn (edgeLumpedLocalOperator G n e cI cL))
        (edgeReorderedUpper hn (edgeLumpedLocalOperator G n e cI cL)) b =
      (edgeReorderedTridiag hn (edgeLumpedLocalOperator G n e cI cL))⁻¹ *ᵥ b := by
  have hh : 0 < localMeshStep G n e := localMeshStep_pos G hn
  have hX : 0 < cI * localMeshStep G n e := mul_pos hcI hh
  have hY : 0 ≤ cL * (1 / localMeshStep G n e) := mul_nonneg hcL (one_div_nonneg.mpr hh.le)
  have h2Y : cI * localMeshStep G n e + cL * (2 / localMeshStep G n e) =
      cI * localMeshStep G n e + 2 * (cL * (1 / localMeshStep G n e)) := by ring
  refine thomasSolve_edgeReorderedTridiag_of_bounds hn (edgeLumpedLocalOperator G n e cI cL)
    (dBnd := cI * (localMeshStep G n e / 2) + cL * (1 / localMeshStep G n e))
    (dInt := cI * localMeshStep G n e + cL * (2 / localMeshStep G n e))
    (off := -(cL * (1 / localMeshStep G n e)))
    (fun j hj ↦ by simp only [edgeLumpedLocalOperator_apply, edgeLumpedMassMatrix_apply_self G n hn,
      edgeStiffnessEntry_def, hj, ↓reduceIte])
    (fun j h0 hm ↦ by simp only [edgeLumpedLocalOperator_apply,
      edgeLumpedMassMatrix_apply_self G n hn, edgeStiffnessEntry_def, h0, hm, or_self, ↓reduceIte])
    (fun k ↦ by
      have hne1 : (⟨k.1 + 1, by omega⟩ : Fin (n e + 1)) ≠ ⟨k.1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      exact ⟨by dsimp [edgeReorderedLower, edgeLumpedLocalOperator_apply];
                simp [edgeStiffnessEntry_def, hne1, one_div],
             by dsimp [edgeReorderedUpper, edgeLumpedLocalOperator_apply];
                simp [edgeStiffnessEntry_def, hne1.symm, one_div]⟩)
    (by rw [abs_neg, abs_of_nonneg hY]; linarith) (by rw [abs_neg, abs_of_nonneg hY]; linarith) b

/-- **Neumann Step Schur Complement Equivalence** (Section 3.4, lines 390 & 396):
if `x_reord` solves the reordered tridiagonal system
`(edgeBlockMatrix A).submatrix (edgeNodeReorderEquiv (m - 1)) (edgeNodeReorderEquiv (m - 1))`
`*ᵥ x_reord = edgeNeumannReorderedRhs (m - 1) r`
for a positive-definite local edge matrix `A`, then extracting its boundary components
`b ↦ x_reord ((edgeNodeReorderEquiv (m - 1)).symm (Sum.inr b))` yields
`δ_Γ = (edgeSchurComplement A)⁻¹ *ᵥ r`. -/
theorem edgeReordered_neumann_boundary_eq_inv_schurComplement_mulVec {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef) (r : Fin 2 → ℝ)
    (x_reord : Fin ((m - 1) + 2) → ℝ)
    (hsol : (edgeBlockMatrix A).submatrix
        (edgeNodeReorderEquiv (m - 1)) (edgeNodeReorderEquiv (m - 1)) *ᵥ x_reord =
      edgeNeumannReorderedRhs (m - 1) r) :
    (fun b : Fin 2 ↦ x_reord ((edgeNodeReorderEquiv (m - 1)).symm (Sum.inr b))) =
      (edgeSchurComplement A)⁻¹ *ᵥ r := by
  let e := edgeNodeReorderEquiv (m - 1)
  let δ_I : Fin (m - 1) → ℝ := fun i ↦ x_reord (e.symm (Sum.inl i))
  let δ_Γ : Fin 2 → ℝ := fun b ↦ x_reord (e.symm (Sum.inr b))
  have hblock : edgeBlockMatrix A *ᵥ Sum.elim δ_I δ_Γ = Sum.elim (0 : Fin (m - 1) → ℝ) r := by
    ext x; rw [show Sum.elim δ_I δ_Γ = x_reord ∘ e.symm by ext (i | b) <;> rfl]
    have hmul : (edgeBlockMatrix A *ᵥ (x_reord ∘ e.symm)) x =
        ((edgeBlockMatrix A).submatrix e e *ᵥ x_reord) (e.symm x) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, e.apply_symm_apply]
      simpa only [Function.comp_apply, e.symm_apply_apply] using
        (e.sum_comp fun y ↦ edgeBlockMatrix A x y * (x_reord ∘ e.symm) y).symm
    rw [hmul, hsol, edgeNeumannReorderedRhs_def, Function.comp_apply, e.apply_symm_apply]; rfl
  rw [edgeBlockMatrix_def] at hblock
  have hrow1 : edgeInteriorBlock A *ᵥ δ_I + edgeInteriorBoundaryBlock A *ᵥ δ_Γ = 0 := by
    ext i; simpa [Matrix.fromBlocks_mulVec] using congr_fun hblock (Sum.inl i)
  have hrow2 : edgeBoundaryInteriorBlock A *ᵥ δ_I + edgeBoundaryBlock A *ᵥ δ_Γ = r := by
    ext b; simpa [Matrix.fromBlocks_mulVec] using congr_fun hblock (Sum.inr b)
  have hII_det : IsUnit (edgeInteriorBlock A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (edgeInteriorBlock_posDef hA).isUnit
  have hS_det : IsUnit (edgeSchurComplement A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (edgeSchurComplement_posDef hm hA).isUnit
  have hδI : δ_I = -((edgeInteriorBlock A)⁻¹ *ᵥ (edgeInteriorBoundaryBlock A *ᵥ δ_Γ)) := by
    have hmul : (edgeInteriorBlock A)⁻¹ *ᵥ (edgeInteriorBlock A *ᵥ δ_I) =
        (edgeInteriorBlock A)⁻¹ *ᵥ (-(edgeInteriorBoundaryBlock A *ᵥ δ_Γ)) :=
      congrArg ((edgeInteriorBlock A)⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left hrow1)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hII_det, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hmul
  have hSδ : edgeSchurComplement A *ᵥ δ_Γ = r := by
    rw [edgeSchurComplement_def, Matrix.sub_mulVec, ← hrow2, hδI, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; abel
  have hfin : (edgeSchurComplement A)⁻¹ *ᵥ (edgeSchurComplement A *ᵥ δ_Γ) =
      (edgeSchurComplement A)⁻¹ *ᵥ r := congrArg ((edgeSchurComplement A)⁻¹ *ᵥ ·) hSδ
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec] at hfin

private theorem thomasSolve_edgeReorderedTridiag_boundary_aux {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef)
    (htridiag : edgeReorderPermMatrix (m - 1) * edgeBlockMatrix A *
      (edgeReorderPermMatrix (m - 1))ᵀ = edgeReorderedTridiag hm A) (r : Fin 2 → ℝ)
    (hinv : thomasSolve (edgeReorderedDiag hm A) (edgeReorderedLower hm A)
      (edgeReorderedUpper hm A) (edgeNeumannReorderedRhs (m - 1) r) =
      (edgeReorderedTridiag hm A)⁻¹ *ᵥ edgeNeumannReorderedRhs (m - 1) r) :
    (fun b : Fin 2 ↦ thomasSolve (edgeReorderedDiag hm A) (edgeReorderedLower hm A)
      (edgeReorderedUpper hm A) (edgeNeumannReorderedRhs (m - 1) r)
      ((edgeNodeReorderEquiv (m - 1)).symm (Sum.inr b))) =
      (edgeSchurComplement A)⁻¹ *ᵥ r := by
  refine edgeReordered_neumann_boundary_eq_inv_schurComplement_mulVec hm hA r _ ?_
  have hsub : (edgeBlockMatrix A).submatrix (edgeNodeReorderEquiv (m - 1))
      (edgeNodeReorderEquiv (m - 1)) = edgeReorderedTridiag hm A := by
    rw [← edgeReorderPermMatrix_mul_mul_transpose, htridiag]
  have hT_pos : (edgeReorderedTridiag hm A).PosDef := by
    rw [← hsub, ← submatrix_edgeBlockEquiv_eq_edgeBlockMatrix hm]
    exact (hA.submatrix (edgeBlockEquiv hm).injective).submatrix
      (edgeNodeReorderEquiv (m - 1)).injective
  have hdet : IsUnit (edgeReorderedTridiag hm A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hT_pos.isUnit
  rw [hsub, hinv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Solving the reordered tridiagonal system via `thomasSolve` on `edgeLocalOperator` with
Neumann right-hand side `[r_left, 0, ..., 0, r_right]` yields boundary displacement
`δ_Γ = (edgeSchurComplement (edgeLocalOperator G n e cI cL))⁻¹ *ᵥ r`. -/
theorem thomasSolve_edgeReorderedTridiag_boundary_eq_inv_schurComplement_mulVec {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge} (hn : 1 ≤ n e)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (r : Fin 2 → ℝ) :
    (fun b : Fin 2 ↦ thomasSolve (edgeReorderedDiag hn (edgeLocalOperator G n e cI cL))
      (edgeReorderedLower hn (edgeLocalOperator G n e cI cL))
      (edgeReorderedUpper hn (edgeLocalOperator G n e cI cL))
      (edgeNeumannReorderedRhs (n e - 1) r)
      ((edgeNodeReorderEquiv (n e - 1)).symm (Sum.inr b))) =
      (edgeSchurComplement (edgeLocalOperator G n e cI cL))⁻¹ *ᵥ r :=
  thomasSolve_edgeReorderedTridiag_boundary_aux hn (posDef_edgeLocalOperator G n hn hcI hcL)
    (edgeLocalOperator_reordered_eq_tridiag G n hn cI cL) r
    (thomasSolve_edgeReorderedTridiag_consistent_eq_inv_mulVec G n hn hcI hcL _)

/-- Lumped-mass counterpart of
`thomasSolve_edgeReorderedTridiag_boundary_eq_inv_schurComplement_mulVec`. -/
theorem thomasSolve_edgeReorderedTridiag_lumped_boundary_eq_inv_schurComplement_mulVec
    {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (n : BEdge → ℕ) {e : BEdge}
    (hn : 1 ≤ n e) {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 ≤ cL) (r : Fin 2 → ℝ) :
    (fun b : Fin 2 ↦ thomasSolve (edgeReorderedDiag hn (edgeLumpedLocalOperator G n e cI cL))
      (edgeReorderedLower hn (edgeLumpedLocalOperator G n e cI cL))
      (edgeReorderedUpper hn (edgeLumpedLocalOperator G n e cI cL))
      (edgeNeumannReorderedRhs (n e - 1) r)
      ((edgeNodeReorderEquiv (n e - 1)).symm (Sum.inr b))) =
      (edgeSchurComplement (edgeLumpedLocalOperator G n e cI cL))⁻¹ *ᵥ r :=
  thomasSolve_edgeReorderedTridiag_boundary_aux hn (posDef_edgeLumpedLocalOperator G n hn hcI hcL)
    (edgeLumpedLocalOperator_reordered_eq_tridiag G n hn cI cL) r
    (thomasSolve_edgeReorderedTridiag_lumped_eq_inv_mulVec G n hn hcI hcL _)

end NeumannReordering

end Papers.arxiv_2605_02670.DomainDecomposition
