module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.Data.ZMod.Basic

/-!
# Matrix-Free Three-Grid Preconditioner and Flexible Krylov Hierarchy

This module formalizes under standard Lean axioms the structured 3D periodic Nédélec edge grid
hierarchy and geometric edge transfers, unshifted (`physicalLevelMatrix`) and complex-shifted
(`shiftedLevelMatrix`) Maxwell operators, damped Jacobi sweeps (`dampedJacobiApproxInv`,
`stationaryJacobiSweeps`), Saad's flexible Arnoldi / FGMRES update (`fgmresBasisVec`,
`fgmresSearchMatrix`, `fgmresApprox`) and its linear equivalence with `Matrix.gmresIterate`, the
shifted `2h`–`4h` V-cycle (`shiftedVCycle`), inner FGMRES `2h` correction
(`middleKrylovCorrection`), five-step preconditioner (`threeGridPreconditioner`), outer restarted
FGMRES (`outerFgmresCycle`), and stationary two-grid error propagation (`generalTwoGridStep`,
`stationaryTwoGridPrecondInv`).

## Main declarations

- `PeriodicEdgeIdx`, `card_periodicEdgeIdx`, `cellEdgeToGlobal`, `cellEdgeToGlobal_injective`,
  `copyTransfer1D`, `linearInterpTransfer1D`, `copyTransfer1D_mulVec_const`,
  `linearInterpTransfer1D_mulVec_const`, `edgeProlongation`, `edgeRestriction`,
  `edgeProlongation_mulVec_const`, `midToFineProlongation`, `fineToMidRestriction`,
  `coarseToMidProlongation`, `midToCoarseRestriction`, `coarseToFineProlongation`
- `physicalLevelMatrix`, `shiftedLevelMatrix`, `shiftedLevelMatrix_zero_shift`,
  `shiftedLevelMatrix_eq_physical_sub`, `jacobiDiagInv`, `dampedJacobiIterMatrix`,
  `dampedJacobiApproxInv`, `stationaryJacobiSweeps`, `mul_dampedJacobiApproxInv`,
  `dampedJacobiApproxInv_mul`, `stationaryJacobiSweeps_eq_add_approxInv`
- `fgmresBasisVec`, `fgmresSearchMatrix`, `fgmresApprox`, `fgmresApprox_zero_steps`,
  `fgmresApprox_of_residual_eq_zero`, `isLeast_norm_sub_fgmresApprox`, `norm_sub_fgmresApprox_le`,
  `norm_sub_fgmresApprox_linear_eq_gmresIterate`, `fgmresApprox_linear_eq_inv_of_card_le`
- `gmresJacobiSmoother`, `shiftedVCycle`, `middleKrylovCorrection`, `ThreeGridSchedule`,
  `benchmarkThreeGridSchedule`, `threeGridPreconditioner`, `outerFgmresCycle`,
  `antitone_norm_sub_outerFgmresCycle_threeGrid`, `generalTwoGridStep`,
  `stationaryTwoGridPrecondInv`, `one_sub_stationaryTwoGridPrecondInv_mul`

## Source correspondence

- `maxwell3g.tex` (`arXiv:2608.22903v1`), Section 3, Section 4.2, and Section 6.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22903

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### 1. Structured 3D periodic edge grid hierarchy and local-to-global cell edge DOFs -/

section GridHierarchy

/-- Oriented edge index `(r, j₁, j₂, j₃)` on a periodic `N₁ × N₂ × N₃` Cartesian hexahedral grid,
where `r : Fin 3` selects orientation and `(j₁, j₂, j₃)` indexes the grid cell. -/
abbrev PeriodicEdgeIdx (N₁ N₂ N₃ : ℕ) : Type := Fin 3 × ZMod N₁ × ZMod N₂ × ZMod N₃

/-- Total number of oriented edges `3 * N₁ * N₂ * N₃` on a periodic `N₁ × N₂ × N₃` mesh. -/
theorem card_periodicEdgeIdx (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    Fintype.card (PeriodicEdgeIdx N₁ N₂ N₃) = 3 * N₁ * N₂ * N₃ := by
  simp only [PeriodicEdgeIdx, Fintype.card_prod, Fintype.card_fin, ZMod.card]; ring

/-- Local-to-global edge degree-of-freedom map assigning each of the twelve local Nédélec edges
`(r, α, β) : Fin 3 × Fin 2 × Fin 2` of cell `(j₁, j₂, j₃)` to its global oriented edge index. -/
def cellEdgeToGlobal {N₁ N₂ N₃ : ℕ} (j₁ : ZMod N₁) (j₂ : ZMod N₂) (j₃ : ZMod N₃)
    (e : Fin 3 × Fin 2 × Fin 2) : PeriodicEdgeIdx N₁ N₂ N₃ :=
  if e.1 = 0 then (0, j₁, j₂ + (e.2.1.val : ZMod N₂), j₃ + (e.2.2.val : ZMod N₃))
  else if e.1 = 1 then (1, j₁ + (e.2.1.val : ZMod N₁), j₂, j₃ + (e.2.2.val : ZMod N₃))
  else (2, j₁ + (e.2.1.val : ZMod N₁), j₂ + (e.2.2.val : ZMod N₂), j₃)

theorem cellEdgeToGlobal_def {N₁ N₂ N₃ : ℕ} (j₁ : ZMod N₁) (j₂ : ZMod N₂) (j₃ : ZMod N₃)
    (e : Fin 3 × Fin 2 × Fin 2) : cellEdgeToGlobal j₁ j₂ j₃ e =
      if e.1 = 0 then (0, j₁, j₂ + (e.2.1.val : ZMod N₂), j₃ + (e.2.2.val : ZMod N₃))
      else if e.1 = 1 then (1, j₁ + (e.2.1.val : ZMod N₁), j₂, j₃ + (e.2.2.val : ZMod N₃))
      else (2, j₁ + (e.2.1.val : ZMod N₁), j₂ + (e.2.2.val : ZMod N₂), j₃) := by rfl

@[simp, grind =] theorem cellEdgeToGlobal_zero {N₁ N₂ N₃ : ℕ} (j₁ : ZMod N₁) (j₂ : ZMod N₂)
    (j₃ : ZMod N₃) (α β : Fin 2) : cellEdgeToGlobal j₁ j₂ j₃ (0, α, β) =
      (0, j₁, j₂ + (α.val : ZMod N₂), j₃ + (β.val : ZMod N₃)) := by rfl
@[simp, grind =] theorem cellEdgeToGlobal_one {N₁ N₂ N₃ : ℕ} (j₁ : ZMod N₁) (j₂ : ZMod N₂)
    (j₃ : ZMod N₃) (α β : Fin 2) : cellEdgeToGlobal j₁ j₂ j₃ (1, α, β) =
      (1, j₁ + (α.val : ZMod N₁), j₂, j₃ + (β.val : ZMod N₃)) := by rfl
@[simp, grind =] theorem cellEdgeToGlobal_two {N₁ N₂ N₃ : ℕ} (j₁ : ZMod N₁) (j₂ : ZMod N₂)
    (j₃ : ZMod N₃) (α β : Fin 2) : cellEdgeToGlobal j₁ j₂ j₃ (2, α, β) =
      (2, j₁ + (α.val : ZMod N₁), j₂ + (β.val : ZMod N₂), j₃) := by rfl
@[simp, grind =] theorem cellEdgeToGlobal_fst {N₁ N₂ N₃ : ℕ} (j₁ : ZMod N₁) (j₂ : ZMod N₂)
    (j₃ : ZMod N₃) (e : Fin 3 × Fin 2 × Fin 2) : (cellEdgeToGlobal j₁ j₂ j₃ e).1 = e.1 := by
  rcases e with ⟨r, α, β⟩; fin_cases r <;> rfl

private lemma finTwo_eq_of_natCast_zmod_eq {N : ℕ} (hN : 2 ≤ N) {α β : Fin 2}
    (h : (α.val : ZMod N) = (β.val : ZMod N)) : α = β := by
  have _ : NeZero N := ⟨by omega⟩
  have hval := congr_arg ZMod.val h
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le α.isLt hN),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le β.isLt hN)] at hval
  exact Fin.ext hval

/-- When `2 ≤ N₁`, `2 ≤ N₂`, `2 ≤ N₃`, the twelve local Nédélec edge degrees of freedom of any
hexahedral cell map to twelve distinct global oriented edges. -/
theorem cellEdgeToGlobal_injective {N₁ N₂ N₃ : ℕ} (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) (hN₃ : 2 ≤ N₃)
    (j₁ : ZMod N₁) (j₂ : ZMod N₂) (j₃ : ZMod N₃) :
    Function.Injective (cellEdgeToGlobal j₁ j₂ j₃) := by
  rintro ⟨r₁, α₁, β₁⟩ ⟨r₂, α₂, β₂⟩ heq
  have hr : r₁ = r₂ := by simpa [cellEdgeToGlobal_fst] using congr_arg Prod.fst heq
  subst hr; fin_cases r₁
  · change cellEdgeToGlobal j₁ j₂ j₃ (0, α₁, β₁) = cellEdgeToGlobal j₁ j₂ j₃ (0, α₂, β₂) at heq
    rw [cellEdgeToGlobal_zero, cellEdgeToGlobal_zero] at heq
    rcases Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2 with ⟨h2, h3⟩
    exact Prod.ext rfl (Prod.ext (finTwo_eq_of_natCast_zmod_eq hN₂ (add_left_cancel h2))
      (finTwo_eq_of_natCast_zmod_eq hN₃ (add_left_cancel h3)))
  · change cellEdgeToGlobal j₁ j₂ j₃ (1, α₁, β₁) = cellEdgeToGlobal j₁ j₂ j₃ (1, α₂, β₂) at heq
    rw [cellEdgeToGlobal_one, cellEdgeToGlobal_one] at heq
    rcases Prod.mk.inj (Prod.mk.inj heq).2 with ⟨h1, htail⟩
    exact Prod.ext rfl (Prod.ext (finTwo_eq_of_natCast_zmod_eq hN₁ (add_left_cancel h1))
      (finTwo_eq_of_natCast_zmod_eq hN₃ (add_left_cancel (Prod.mk.inj htail).2)))
  · change cellEdgeToGlobal j₁ j₂ j₃ (2, α₁, β₁) = cellEdgeToGlobal j₁ j₂ j₃ (2, α₂, β₂) at heq
    rw [cellEdgeToGlobal_two, cellEdgeToGlobal_two] at heq
    rcases Prod.mk.inj (Prod.mk.inj heq).2 with ⟨h1, htail⟩
    exact Prod.ext rfl (Prod.ext (finTwo_eq_of_natCast_zmod_eq hN₁ (add_left_cancel h1))
      (finTwo_eq_of_natCast_zmod_eq hN₂ (add_left_cancel (Prod.mk.inj htail).1)))

end GridHierarchy

/-! ### 2. One-dimensional and three-dimensional geometric Nédélec edge transfer matrices -/

section GeometricTransfers

@[simp] private lemma finEquiv_symm_val (N : ℕ) [NeZero N] (J : ZMod N) :
    ((ZMod.finEquiv N).symm J).val = J.val := by
  cases N with | zero => exact (NeZero.ne 0 rfl).elim | succ _ => rfl

/-- One-dimensional geometric edge-direction copy transfer matrix from `ZMod N` to `ZMod (2 * N)`
in edge-average coordinates, valid for all `[NeZero N]` (including `N = 1`). -/
def copyTransfer1D (N : ℕ) [NeZero N] : Matrix (ZMod (2 * N)) (ZMod N) ℂ :=
  Matrix.of fun m J ↦
    let j := ((ZMod.finEquiv N).symm J).val
    (if m = ((2 * j : ℕ) : ZMod (2 * N)) then 1 else 0) +
      (if m = ((2 * j + 1 : ℕ) : ZMod (2 * N)) then 1 else 0)

theorem copyTransfer1D_def (N : ℕ) [NeZero N] : copyTransfer1D N = Matrix.of fun m J ↦
    (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) then 1 else 0) +
      (if m = ((2 * J.val + 1 : ℕ) : ZMod (2 * N)) then 1 else 0) := by
  ext m J; simp [copyTransfer1D]

@[simp, grind =] theorem copyTransfer1D_apply (N : ℕ) [NeZero N] (m : ZMod (2 * N)) (J : ZMod N) :
    copyTransfer1D N m J = (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) then 1 else 0) +
      (if m = ((2 * J.val + 1 : ℕ) : ZMod (2 * N)) then 1 else 0) := by simp [copyTransfer1D]

/-- One-dimensional geometric transverse linear nodal interpolation transfer matrix from `ZMod N`
to `ZMod (2 * N)` with stencil weights `(1/2, 1, 1/2)`, valid for all `[NeZero N]`. -/
noncomputable def linearInterpTransfer1D (N : ℕ) [NeZero N] : Matrix (ZMod (2 * N)) (ZMod N) ℂ :=
  Matrix.of fun m J ↦
    let j := ((ZMod.finEquiv N).symm J).val
    (1 / 2 : ℂ) * (if m = ((2 * j : ℕ) : ZMod (2 * N)) - 1 then 1 else 0) +
      (if m = ((2 * j : ℕ) : ZMod (2 * N)) then 1 else 0) +
      (1 / 2 : ℂ) * (if m = ((2 * j : ℕ) : ZMod (2 * N)) + 1 then 1 else 0)

theorem linearInterpTransfer1D_def (N : ℕ) [NeZero N] :
    linearInterpTransfer1D N = Matrix.of fun m J ↦
      (1 / 2 : ℂ) * (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) - 1 then 1 else 0) +
        (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) then 1 else 0) +
        (1 / 2 : ℂ) * (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) + 1 then 1 else 0) := by
  ext m J; simp [linearInterpTransfer1D]

@[simp, grind =] theorem linearInterpTransfer1D_apply (N : ℕ) [NeZero N] (m : ZMod (2 * N))
    (J : ZMod N) : linearInterpTransfer1D N m J =
      (1 / 2 : ℂ) * (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) - 1 then 1 else 0) +
        (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) then 1 else 0) +
        (1 / 2 : ℂ) * (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) + 1 then 1 else 0) := by
  simp [linearInterpTransfer1D]

@[grind =] theorem star_copyTransfer1D_apply (N : ℕ) [NeZero N] (m : ZMod (2 * N))
    (J : ZMod N) : star (copyTransfer1D N m J) = copyTransfer1D N m J := by
  rw [copyTransfer1D_apply]; split_ifs <;> simp

@[grind =] theorem star_linearInterpTransfer1D_apply (N : ℕ) [NeZero N] (m : ZMod (2 * N))
    (J : ZMod N) : star (linearInterpTransfer1D N m J) = linearInterpTransfer1D N m J := by
  rw [linearInterpTransfer1D_apply]; split_ifs <;> simp

private def evenSlotSum (N : ℕ) [NeZero N] (x : ZMod (2 * N)) : ℂ :=
  ∑ J : ZMod N, if x = ((2 * J.val : ℕ) : ZMod (2 * N)) then 1 else 0

private lemma evenSlotSum_eq (N : ℕ) [NeZero N] (x : ZMod (2 * N)) :
    evenSlotSum N x = if x.val % 2 = 0 then 1 else 0 := by
  have hx_lt : x.val < 2 * N := ZMod.val_lt x
  split_ifs with hpar
  · let J₀ : ZMod N := ((x.val / 2 : ℕ) : ZMod N)
    have hJ₀_val : J₀.val = x.val / 2 := ZMod.val_natCast_of_lt (by omega)
    have heq_iff : ∀ J : ZMod N, x = ((2 * J.val : ℕ) : ZMod (2 * N)) ↔ J = J₀ := fun J ↦ by
      have h2J_lt : 2 * J.val < 2 * N := by have := ZMod.val_lt J; omega
      refine ⟨fun hxJ ↦ ?_, fun hJ ↦ ?_⟩
      · have hval := congr_arg ZMod.val hxJ; rw [ZMod.val_natCast_of_lt h2J_lt] at hval
        exact ZMod.val_injective N (by rw [hJ₀_val]; omega)
      · subst hJ; rw [show 2 * J₀.val = x.val by rw [hJ₀_val]; omega, ZMod.natCast_zmod_val]
    simp only [evenSlotSum, heq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · refine Finset.sum_eq_zero fun J _ ↦ ?_; split_ifs with hxJ
    · have h2J_lt : 2 * J.val < 2 * N := by have := ZMod.val_lt J; omega
      have hval := congr_arg ZMod.val hxJ
      rw [ZMod.val_natCast_of_lt h2J_lt] at hval; exact (hpar (by omega)).elim
    · rfl

private lemma zmod_two_mul_val_add_one_mod_two (N : ℕ) [NeZero N] (x : ZMod (2 * N)) :
    (x + 1).val % 2 = 1 - x.val % 2 := by
  have hx_lt : x.val < 2 * N := ZMod.val_lt x
  rw [show x + 1 = ((x.val + 1 : ℕ) : ZMod (2 * N)) by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val], ZMod.val_natCast]
  by_cases hlt : x.val + 1 < 2 * N
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show x.val + 1 = 2 * N by omega, Nat.mod_self]; omega

/-- Row-sum partition-of-unity identity for `copyTransfer1D N` for every `[NeZero N]`. -/
theorem sum_copyTransfer1D_row (N : ℕ) [NeZero N] (m : ZMod (2 * N)) :
    (∑ J : ZMod N, copyTransfer1D N m J) = 1 := by
  have hshift : ∀ J : ZMod N, (m = ((2 * J.val + 1 : ℕ) : ZMod (2 * N))) ↔
      (m - 1 = ((2 * J.val : ℕ) : ZMod (2 * N))) := fun _ ↦ by
    rw [Nat.cast_add, Nat.cast_one, sub_eq_iff_eq_add]
  have hexp : (∑ J : ZMod N, copyTransfer1D N m J) = evenSlotSum N m + evenSlotSum N (m - 1) := by
    simp only [copyTransfer1D_apply, Finset.sum_add_distrib, evenSlotSum, hshift]
  rw [hexp, evenSlotSum_eq, evenSlotSum_eq]
  have hpar := zmod_two_mul_val_add_one_mod_two N (m - 1); rw [sub_add_cancel] at hpar
  by_cases hm : (m - 1).val % 2 = 0
  · simp [hm, show m.val % 2 = 1 by omega]
  · simp [show (m - 1).val % 2 = 1 by omega, show m.val % 2 = 0 by omega]

/-- Constant-vector reproduction for `copyTransfer1D N` (valid for all `[NeZero N]`). -/
theorem copyTransfer1D_mulVec_const (N : ℕ) [NeZero N] (c : ℂ) :
    copyTransfer1D N *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext m; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sum_copyTransfer1D_row, one_mul]

@[simp, grind =] theorem copyTransfer1D_mulVec_one (N : ℕ) [NeZero N] :
    copyTransfer1D N *ᵥ 1 = 1 := copyTransfer1D_mulVec_const N 1

/-- Row-sum partition-of-unity identity for `linearInterpTransfer1D N` for every `[NeZero N]`. -/
theorem sum_linearInterpTransfer1D_row (N : ℕ) [NeZero N] (m : ZMod (2 * N)) :
    (∑ J : ZMod N, linearInterpTransfer1D N m J) = 1 := by
  have hminus : ∀ J : ZMod N, (m = ((2 * J.val : ℕ) : ZMod (2 * N)) - 1) ↔
      (m + 1 = ((2 * J.val : ℕ) : ZMod (2 * N))) := fun _ ↦ eq_sub_iff_add_eq
  have hplus : ∀ J : ZMod N, (m = ((2 * J.val : ℕ) : ZMod (2 * N)) + 1) ↔
      (m - 1 = ((2 * J.val : ℕ) : ZMod (2 * N))) := fun _ ↦ sub_eq_iff_eq_add.symm
  have hexp : (∑ J : ZMod N, linearInterpTransfer1D N m J) =
      (1 / 2 : ℂ) * evenSlotSum N (m + 1) + evenSlotSum N m +
        (1 / 2 : ℂ) * evenSlotSum N (m - 1) := by
    simp only [linearInterpTransfer1D_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      evenSlotSum, hminus, hplus]
  rw [hexp, evenSlotSum_eq, evenSlotSum_eq, evenSlotSum_eq]
  have hp1 := zmod_two_mul_val_add_one_mod_two N m
  have hm1 := zmod_two_mul_val_add_one_mod_two N (m - 1); rw [sub_add_cancel] at hm1
  by_cases hm : m.val % 2 = 0
  · simp [hm, show (m + 1).val % 2 = 1 by omega, show (m - 1).val % 2 = 1 by omega]
  · norm_num [show m.val % 2 = 1 by omega, show (m + 1).val % 2 = 0 by omega,
      show (m - 1).val % 2 = 0 by omega]

/-- Constant-vector reproduction for `linearInterpTransfer1D N` (valid for all `[NeZero N]`). -/
theorem linearInterpTransfer1D_mulVec_const (N : ℕ) [NeZero N] (c : ℂ) :
    linearInterpTransfer1D N *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext m
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sum_linearInterpTransfer1D_row, one_mul]

@[simp, grind =] theorem linearInterpTransfer1D_mulVec_one (N : ℕ) [NeZero N] :
    linearInterpTransfer1D N *ᵥ 1 = 1 := linearInterpTransfer1D_mulVec_const N 1

/-- Three-dimensional geometric Nédélec edge prolongation matrix from `(N₁, N₂, N₃)` to
`(2 * N₁, 2 * N₂, 2 * N₃)` in edge-average coordinates. -/
noncomputable def edgeProlongation (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    Matrix (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) (PeriodicEdgeIdx N₁ N₂ N₃) ℂ :=
  Matrix.of fun idx_f idx_c ↦
    if idx_f.1 = idx_c.1 then
      if idx_f.1 = 0 then
        copyTransfer1D N₁ idx_f.2.1 idx_c.2.1 * linearInterpTransfer1D N₂ idx_f.2.2.1 idx_c.2.2.1 *
          linearInterpTransfer1D N₃ idx_f.2.2.2 idx_c.2.2.2
      else if idx_f.1 = 1 then
        linearInterpTransfer1D N₁ idx_f.2.1 idx_c.2.1 * copyTransfer1D N₂ idx_f.2.2.1 idx_c.2.2.1 *
          linearInterpTransfer1D N₃ idx_f.2.2.2 idx_c.2.2.2
      else
        linearInterpTransfer1D N₁ idx_f.2.1 idx_c.2.1 *
          linearInterpTransfer1D N₂ idx_f.2.2.1 idx_c.2.2.1 *
          copyTransfer1D N₃ idx_f.2.2.2 idx_c.2.2.2
    else 0

theorem edgeProlongation_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    edgeProlongation N₁ N₂ N₃ = Matrix.of fun idx_f idx_c ↦
      if idx_f.1 = idx_c.1 then
        if idx_f.1 = 0 then
          copyTransfer1D N₁ idx_f.2.1 idx_c.2.1 *
            linearInterpTransfer1D N₂ idx_f.2.2.1 idx_c.2.2.1 *
            linearInterpTransfer1D N₃ idx_f.2.2.2 idx_c.2.2.2
        else if idx_f.1 = 1 then
          linearInterpTransfer1D N₁ idx_f.2.1 idx_c.2.1 *
            copyTransfer1D N₂ idx_f.2.2.1 idx_c.2.2.1 *
            linearInterpTransfer1D N₃ idx_f.2.2.2 idx_c.2.2.2
        else
          linearInterpTransfer1D N₁ idx_f.2.1 idx_c.2.1 *
            linearInterpTransfer1D N₂ idx_f.2.2.1 idx_c.2.2.1 *
            copyTransfer1D N₃ idx_f.2.2.2 idx_c.2.2.2
      else 0 := by rfl

@[simp, grind =] theorem edgeProlongation_apply (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (idx_f : PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) (idx_c : PeriodicEdgeIdx N₁ N₂ N₃) :
    edgeProlongation N₁ N₂ N₃ idx_f idx_c =
      if idx_f.1 = idx_c.1 then
        if idx_f.1 = 0 then
          copyTransfer1D N₁ idx_f.2.1 idx_c.2.1 *
            linearInterpTransfer1D N₂ idx_f.2.2.1 idx_c.2.2.1 *
            linearInterpTransfer1D N₃ idx_f.2.2.2 idx_c.2.2.2
        else if idx_f.1 = 1 then
          linearInterpTransfer1D N₁ idx_f.2.1 idx_c.2.1 *
            copyTransfer1D N₂ idx_f.2.2.1 idx_c.2.2.1 *
            linearInterpTransfer1D N₃ idx_f.2.2.2 idx_c.2.2.2
        else
          linearInterpTransfer1D N₁ idx_f.2.1 idx_c.2.1 *
            linearInterpTransfer1D N₂ idx_f.2.2.1 idx_c.2.2.1 *
            copyTransfer1D N₃ idx_f.2.2.2 idx_c.2.2.2
      else 0 := by rfl

theorem edgeProlongation_apply_of_ne (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    {idx_f : PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)}
    {idx_c : PeriodicEdgeIdx N₁ N₂ N₃} (h : idx_f.1 ≠ idx_c.1) :
    edgeProlongation N₁ N₂ N₃ idx_f idx_c = 0 := by simp [edgeProlongation_apply, h]

@[grind =] theorem star_edgeProlongation_apply (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] (idx_f : PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃))
    (idx_c : PeriodicEdgeIdx N₁ N₂ N₃) :
    star (edgeProlongation N₁ N₂ N₃ idx_f idx_c) = edgeProlongation N₁ N₂ N₃ idx_f idx_c := by
  rw [edgeProlongation_apply]; split_ifs <;>
    simp only [star_zero, star_mul', star_copyTransfer1D_apply,
      star_linearInterpTransfer1D_apply, mul_comm, mul_assoc]

/-- Three-dimensional Euclidean adjoint restriction matrix `R_h = P_hᴴ`. -/
noncomputable def edgeRestriction (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) ℂ :=
  (edgeProlongation N₁ N₂ N₃)ᴴ

theorem edgeRestriction_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    edgeRestriction N₁ N₂ N₃ = (edgeProlongation N₁ N₂ N₃)ᴴ := by rfl

@[simp, grind =] theorem edgeRestriction_apply (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (idx_c : PeriodicEdgeIdx N₁ N₂ N₃) (idx_f : PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) :
    edgeRestriction N₁ N₂ N₃ idx_c idx_f = edgeProlongation N₁ N₂ N₃ idx_f idx_c := by
  rw [edgeRestriction_def, Matrix.conjTranspose_apply, star_edgeProlongation_apply]

theorem edgeRestriction_eq_transpose (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    edgeRestriction N₁ N₂ N₃ = (edgeProlongation N₁ N₂ N₃)ᵀ := by ext idx_c idx_f; simp

private lemma triple_product_row_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → ℂ) (g : β → ℂ) (h : γ → ℂ) (c : ℂ) :
    (∑ x : α × β × γ, f x.1 * g x.2.1 * h x.2.2 * c) =
      (∑ a : α, f a) * (∑ b : β, g b) * (∑ d : γ, h d) * c := by
  calc (∑ x : α × β × γ, f x.1 * g x.2.1 * h x.2.2 * c)
      = (∑ x : α × β × γ, f x.1 * (g x.2.1 * h x.2.2)) * c := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ((∑ a : α, f a) * ∑ y : β × γ, g y.1 * h y.2) * c := by
        rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ a : α, f a) * (∑ b : β, g b) * (∑ d : γ, h d) * c := by
        rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Constant edge-field reproduction for `edgeProlongation`. -/
theorem edgeProlongation_mulVec_const (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (c : Fin 3 → ℂ) :
    edgeProlongation N₁ N₂ N₃ *ᵥ (fun idx ↦ c idx.1) = fun idx ↦ c idx.1 := by
  ext ⟨rf, j₁, j₂, j₃⟩
  change (∑ idx_c : PeriodicEdgeIdx N₁ N₂ N₃,
      edgeProlongation N₁ N₂ N₃ (rf, j₁, j₂, j₃) idx_c * c idx_c.1) = c rf
  rw [Fintype.sum_prod_type, Finset.sum_eq_single rf]
  · fin_cases rf
    · change (∑ x : ZMod N₁ × ZMod N₂ × ZMod N₃,
          edgeProlongation N₁ N₂ N₃ (0, j₁, j₂, j₃) (0, x) * c 0) = c 0
      simp only [edgeProlongation_apply, ↓reduceIte]
      rw [triple_product_row_sum, sum_copyTransfer1D_row, sum_linearInterpTransfer1D_row,
        sum_linearInterpTransfer1D_row, one_mul, one_mul, one_mul]
    · change (∑ x : ZMod N₁ × ZMod N₂ × ZMod N₃,
          edgeProlongation N₁ N₂ N₃ (1, j₁, j₂, j₃) (1, x) * c 1) = c 1
      have h10 : ((1 : Fin 3) = 0) = False := by decide
      simp only [edgeProlongation_apply, h10, ↓reduceIte]
      rw [triple_product_row_sum, sum_linearInterpTransfer1D_row, sum_copyTransfer1D_row,
        sum_linearInterpTransfer1D_row, one_mul, one_mul, one_mul]
    · change (∑ x : ZMod N₁ × ZMod N₂ × ZMod N₃,
          edgeProlongation N₁ N₂ N₃ (2, j₁, j₂, j₃) (2, x) * c 2) = c 2
      have h20 : ((2 : Fin 3) = 0) = False := by decide
      have h21 : ((2 : Fin 3) = 1) = False := by decide
      simp only [edgeProlongation_apply, h20, h21, ↓reduceIte]
      rw [triple_product_row_sum, sum_linearInterpTransfer1D_row, sum_linearInterpTransfer1D_row,
        sum_copyTransfer1D_row, one_mul, one_mul, one_mul]
  · intro rc _ hrc; refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [edgeProlongation_apply_of_ne N₁ N₂ N₃ hrc.symm, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_univ rf)).elim

private def zmodFourEquiv (N : ℕ) [NeZero N] : ZMod (4 * N) ≃ ZMod (2 * (2 * N)) where
  toFun x := ((x.val : ℕ) : ZMod (2 * (2 * N)))
  invFun y := ((y.val : ℕ) : ZMod (4 * N))
  left_inv x := by
    have hx : x.val < 2 * (2 * N) := by have := ZMod.val_lt x; omega
    dsimp only; rw [ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < 4 * N := by have := ZMod.val_lt y; omega
    dsimp only; rw [ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

/-- Canonical equivalence reindexing `PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)` to
`PeriodicEdgeIdx (2 * (2 * N₁)) (2 * (2 * N₂)) (2 * (2 * N₃))`. -/
def periodicEdgeIdxFourEquiv (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃) ≃
      PeriodicEdgeIdx (2 * (2 * N₁)) (2 * (2 * N₂)) (2 * (2 * N₃)) :=
  Equiv.prodCongr (Equiv.refl (Fin 3))
    (Equiv.prodCongr (zmodFourEquiv N₁) (Equiv.prodCongr (zmodFourEquiv N₂) (zmodFourEquiv N₃)))

@[simp, grind =] theorem periodicEdgeIdxFourEquiv_fst (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂]
    [NeZero N₃] (idx : PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)) :
    (periodicEdgeIdxFourEquiv N₁ N₂ N₃ idx).1 = idx.1 := by rfl

theorem periodicEdgeIdxFourEquiv_vals (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (idx : PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)) :
    (periodicEdgeIdxFourEquiv N₁ N₂ N₃ idx).2.1.val = idx.2.1.val ∧
      (periodicEdgeIdxFourEquiv N₁ N₂ N₃ idx).2.2.1.val = idx.2.2.1.val ∧
      (periodicEdgeIdxFourEquiv N₁ N₂ N₃ idx).2.2.2.val = idx.2.2.2.val := by
  have hval : ∀ {N : ℕ} [NeZero N] (x : ZMod (4 * N)), (zmodFourEquiv N x).val = x.val := by
    intro N _ x; exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)
  exact ⟨hval idx.2.1, hval idx.2.2.1, hval idx.2.2.2⟩
/-- Coarsest-to-intermediate (`4h → 2h`) geometric edge prolongation `P_{2h}`. -/
noncomputable def coarseToMidProlongation (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    Matrix (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) (PeriodicEdgeIdx N₁ N₂ N₃) ℂ :=
  edgeProlongation N₁ N₂ N₃
theorem coarseToMidProlongation_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    coarseToMidProlongation N₁ N₂ N₃ = edgeProlongation N₁ N₂ N₃ := by rfl
/-- Intermediate-to-coarsest (`2h → 4h`) geometric edge restriction `R_{2h} = P_{2h}ᴴ`. -/
noncomputable def midToCoarseRestriction (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) ℂ :=
  edgeRestriction N₁ N₂ N₃
theorem midToCoarseRestriction_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    midToCoarseRestriction N₁ N₂ N₃ = (coarseToMidProlongation N₁ N₂ N₃)ᴴ := by rfl
/-- Intermediate-to-fine (`2h → h`) geometric edge prolongation `P_h`. -/
noncomputable def midToFineProlongation (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    Matrix (PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃))
      (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) ℂ :=
  (edgeProlongation (2 * N₁) (2 * N₂) (2 * N₃)).submatrix
    (periodicEdgeIdxFourEquiv N₁ N₂ N₃) id
theorem midToFineProlongation_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    midToFineProlongation N₁ N₂ N₃ =
      (edgeProlongation (2 * N₁) (2 * N₂) (2 * N₃)).submatrix
        (periodicEdgeIdxFourEquiv N₁ N₂ N₃) id := by rfl
/-- Fine-to-intermediate (`h → 2h`) geometric edge restriction `R_h = P_hᴴ`. -/
noncomputable def fineToMidRestriction (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    Matrix (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃))
      (PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)) ℂ :=
  (midToFineProlongation N₁ N₂ N₃)ᴴ

theorem fineToMidRestriction_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    fineToMidRestriction N₁ N₂ N₃ = (midToFineProlongation N₁ N₂ N₃)ᴴ := by rfl

/-- Two-level composite geometric prolongation `P_h * P_{2h}` across the three-grid hierarchy. -/
noncomputable def coarseToFineProlongation (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    Matrix (PeriodicEdgeIdx (4 * N₁) (4 * N₂) (4 * N₃)) (PeriodicEdgeIdx N₁ N₂ N₃) ℂ :=
  midToFineProlongation N₁ N₂ N₃ * coarseToMidProlongation N₁ N₂ N₃

theorem coarseToFineProlongation_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    coarseToFineProlongation N₁ N₂ N₃ =
      midToFineProlongation N₁ N₂ N₃ * coarseToMidProlongation N₁ N₂ N₃ := by rfl

theorem midToFineProlongation_mulVec_const (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (c : Fin 3 → ℂ) :
    midToFineProlongation N₁ N₂ N₃ *ᵥ (fun idx ↦ c idx.1) = fun idx ↦ c idx.1 := by
  ext idx
  simpa [midToFineProlongation_def, Matrix.mulVec, dotProduct] using
    congr_fun (edgeProlongation_mulVec_const (2 * N₁) (2 * N₂) (2 * N₃) c)
      (periodicEdgeIdxFourEquiv N₁ N₂ N₃ idx)

theorem coarseToFineProlongation_mulVec_const (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (c : Fin 3 → ℂ) :
    coarseToFineProlongation N₁ N₂ N₃ *ᵥ (fun idx ↦ c idx.1) = fun idx ↦ c idx.1 := by
  rw [coarseToFineProlongation_def, ← Matrix.mulVec_mulVec, coarseToMidProlongation_def,
    edgeProlongation_mulVec_const, midToFineProlongation_mulVec_const]

theorem conjTranspose_coarseToFineProlongation
    (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃] :
    (coarseToFineProlongation N₁ N₂ N₃)ᴴ =
      midToCoarseRestriction N₁ N₂ N₃ * fineToMidRestriction N₁ N₂ N₃ := by
  rw [coarseToFineProlongation_def, Matrix.conjTranspose_mul, midToCoarseRestriction_def,
    fineToMidRestriction_def]

end GeometricTransfers

/-! ### 3. Unshifted physical and complex-shifted auxiliary Maxwell level operators -/

section LevelOperators

/-- Physical discrete time-harmonic Maxwell level operator `A_ℓ = C_ℓ - k₀² M_ℓ`. -/
noncomputable def physicalLevelMatrix {I : Type*} (C M : Matrix I I ℂ) (k₀ : ℝ) : Matrix I I ℂ :=
  C - ((k₀ ^ 2 : ℝ) : ℂ) • M

theorem physicalLevelMatrix_def {I : Type*} (C M : Matrix I I ℂ) (k₀ : ℝ) :
    physicalLevelMatrix C M k₀ = C - ((k₀ ^ 2 : ℝ) : ℂ) • M := by rfl

@[simp, grind =] theorem physicalLevelMatrix_apply {I : Type*} (C M : Matrix I I ℂ) (k₀ : ℝ)
    (i j : I) : physicalLevelMatrix C M k₀ i j = C i j - ((k₀ ^ 2 : ℝ) : ℂ) * M i j := by rfl

/-- Complex-shifted auxiliary Maxwell level operator `B_ℓ = C_ℓ - (1 + i σ) k₀² M_ℓ`. -/
noncomputable def shiftedLevelMatrix {I : Type*} (C M : Matrix I I ℂ) (k₀ σ : ℝ) : Matrix I I ℂ :=
  C - ((1 + Complex.I * (σ : ℂ)) * ((k₀ ^ 2 : ℝ) : ℂ)) • M

theorem shiftedLevelMatrix_def {I : Type*} (C M : Matrix I I ℂ) (k₀ σ : ℝ) :
    shiftedLevelMatrix C M k₀ σ =
      C - ((1 + Complex.I * (σ : ℂ)) * ((k₀ ^ 2 : ℝ) : ℂ)) • M := by rfl

@[simp, grind =] theorem shiftedLevelMatrix_apply {I : Type*} (C M : Matrix I I ℂ) (k₀ σ : ℝ)
    (i j : I) : shiftedLevelMatrix C M k₀ σ i j =
      C i j - (1 + Complex.I * (σ : ℂ)) * ((k₀ ^ 2 : ℝ) : ℂ) * M i j := by
  simp [shiftedLevelMatrix_def, mul_assoc]

@[simp, grind =] theorem shiftedLevelMatrix_zero_shift {I : Type*} (C M : Matrix I I ℂ) (k₀ : ℝ) :
    shiftedLevelMatrix C M k₀ 0 = physicalLevelMatrix C M k₀ := by ext i j; simp

theorem shiftedLevelMatrix_eq_physical_sub {I : Type*} (C M : Matrix I I ℂ) (k₀ σ : ℝ) :
    shiftedLevelMatrix C M k₀ σ =
      physicalLevelMatrix C M k₀ - (Complex.I * (σ : ℂ) * ((k₀ ^ 2 : ℝ) : ℂ)) • M := by
  ext i j; simp only [shiftedLevelMatrix_apply, physicalLevelMatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]; ring

theorem isSymm_physicalLevelMatrix {I : Type*} {C M : Matrix I I ℂ}
    (hC : C.IsSymm) (hM : M.IsSymm) (k₀ : ℝ) : (physicalLevelMatrix C M k₀).IsSymm := by
  rw [Matrix.IsSymm, physicalLevelMatrix_def, Matrix.transpose_sub, Matrix.transpose_smul,
    hC.eq, hM.eq]

theorem isSymm_shiftedLevelMatrix {I : Type*} {C M : Matrix I I ℂ}
    (hC : C.IsSymm) (hM : M.IsSymm) (k₀ σ : ℝ) : (shiftedLevelMatrix C M k₀ σ).IsSymm := by
  rw [Matrix.IsSymm, shiftedLevelMatrix_def, Matrix.transpose_sub, Matrix.transpose_smul,
    hC.eq, hM.eq]

end LevelOperators

/-! ### 4. Damped Jacobi iteration and `ν`-sweep linear approximate inverse -/

section DampedJacobi

/-- Entrywise inverse of the diagonal part of `L : Matrix I I ℂ`. -/
noncomputable def jacobiDiagInv {I : Type*} [DecidableEq I] (L : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.diagonal fun i ↦ (L i i)⁻¹

theorem jacobiDiagInv_def {I : Type*} [DecidableEq I] (L : Matrix I I ℂ) :
    jacobiDiagInv L = Matrix.diagonal fun i ↦ (L i i)⁻¹ := by rfl

@[simp, grind =] theorem jacobiDiagInv_apply_same {I : Type*} [DecidableEq I] (L : Matrix I I ℂ)
    (i : I) : jacobiDiagInv L i i = (L i i)⁻¹ := by simp [jacobiDiagInv_def]

theorem isUnit_jacobiDiagInv_iff {I : Type*} [Fintype I] [DecidableEq I] (L : Matrix I I ℂ) :
    IsUnit (jacobiDiagInv L) ↔ ∀ i : I, L i i ≠ 0 := by
  rw [jacobiDiagInv_def, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, IsUnit.prod_iff]
  simp [isUnit_iff_ne_zero]

/-- Stationary damped Jacobi error iteration matrix `J = I - ω_J D⁻¹ L`. -/
noncomputable def dampedJacobiIterMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) : Matrix I I ℂ := 1 - (ωJ : ℂ) • (jacobiDiagInv L * L)

theorem dampedJacobiIterMatrix_def {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) :
    dampedJacobiIterMatrix L ωJ = 1 - (ωJ : ℂ) • (jacobiDiagInv L * L) := by rfl

/-- Linear approximate inverse defined by `ν` damped Jacobi sweeps: `∑_{r < ν} J^r (ω_J D⁻¹)`. -/
noncomputable def dampedJacobiApproxInv {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν : ℕ) : Matrix I I ℂ :=
  ∑ r ∈ Finset.range ν, dampedJacobiIterMatrix L ωJ ^ r * ((ωJ : ℂ) • jacobiDiagInv L)

theorem dampedJacobiApproxInv_def {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν : ℕ) : dampedJacobiApproxInv L ωJ ν =
      ∑ r ∈ Finset.range ν, dampedJacobiIterMatrix L ωJ ^ r * ((ωJ : ℂ) • jacobiDiagInv L) := by rfl

@[simp, grind =] theorem dampedJacobiApproxInv_zero {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) : dampedJacobiApproxInv L ωJ 0 = 0 := by
  simp [dampedJacobiApproxInv_def]
@[simp, grind =] theorem dampedJacobiApproxInv_one {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) : dampedJacobiApproxInv L ωJ 1 = (ωJ : ℂ) • jacobiDiagInv L := by
  simp [dampedJacobiApproxInv_def]

private lemma sum_pow_mul_one_sub {R : Type*} [Ring R] (J : R) (ν : ℕ) :
    (∑ r ∈ Finset.range ν, J ^ r * (1 - J)) = 1 - J ^ ν := by
  induction ν with
  | zero => simp
  | succ ν ih => rw [Finset.sum_range_succ, ih, mul_sub, mul_one, ← pow_succ]; abel

theorem dampedJacobiApproxInv_mul {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν : ℕ) :
    dampedJacobiApproxInv L ωJ ν * L = 1 - dampedJacobiIterMatrix L ωJ ^ ν := by
  have hWL : ((ωJ : ℂ) • jacobiDiagInv L) * L = 1 - dampedJacobiIterMatrix L ωJ := by
    rw [dampedJacobiIterMatrix_def, Matrix.smul_mul, sub_sub_cancel]
  rw [dampedJacobiApproxInv_def, Finset.sum_mul, show (∑ r ∈ Finset.range ν,
      dampedJacobiIterMatrix L ωJ ^ r * ((ωJ : ℂ) • jacobiDiagInv L) * L) =
      ∑ r ∈ Finset.range ν, dampedJacobiIterMatrix L ωJ ^ r * (1 - dampedJacobiIterMatrix L ωJ)
    from Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.mul_assoc, hWL], sum_pow_mul_one_sub]

theorem mul_dampedJacobiApproxInv {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν : ℕ) :
    L * dampedJacobiApproxInv L ωJ ν = 1 - (1 - (ωJ : ℂ) • (L * jacobiDiagInv L)) ^ ν := by
  let JR : Matrix I I ℂ := 1 - (ωJ : ℂ) • (L * jacobiDiagInv L)
  have hinter : ∀ r : ℕ, L * dampedJacobiIterMatrix L ωJ ^ r = JR ^ r * L := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep : L * dampedJacobiIterMatrix L ωJ = JR * L := by
        simp only [dampedJacobiIterMatrix_def, JR, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [pow_succ, ← Matrix.mul_assoc, ih, pow_succ, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc]
  rw [dampedJacobiApproxInv_def, Finset.mul_sum, show (∑ r ∈ Finset.range ν,
      L * (dampedJacobiIterMatrix L ωJ ^ r * ((ωJ : ℂ) • jacobiDiagInv L))) =
      ∑ r ∈ Finset.range ν, JR ^ r * (1 - JR) from Finset.sum_congr rfl fun r _ ↦ by
        rw [← Matrix.mul_assoc, hinter r, Matrix.mul_assoc, show L * ((ωJ : ℂ) • jacobiDiagInv L) =
          1 - JR by simp [JR]], sum_pow_mul_one_sub]

theorem jacobiDiagInv_mul_rightIter_mul_diag {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℂ} (hdiag : ∀ i : I, L i i ≠ 0) (ωJ : ℝ) :
    jacobiDiagInv L * (1 - (ωJ : ℂ) • (L * jacobiDiagInv L)) *
        Matrix.diagonal (Matrix.diag L) = dampedJacobiIterMatrix L ωJ := by
  have hcancel : jacobiDiagInv L * Matrix.diagonal (Matrix.diag L) = 1 := by
    rw [jacobiDiagInv_def, Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Matrix.diag_apply]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ (hdiag i)
    · rfl
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hcancel, dampedJacobiIterMatrix_def]

/-- `ν` stationary damped Jacobi sweeps on `L *ᵥ x = g` starting from initial guess `x₀`. -/
noncomputable def stationaryJacobiSweeps {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν : ℕ) (g x₀ : I → ℂ) : I → ℂ :=
  (fun x ↦ x + ((ωJ : ℂ) • jacobiDiagInv L) *ᵥ (g - L *ᵥ x))^[ν] x₀

theorem stationaryJacobiSweeps_def {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν : ℕ) (g x₀ : I → ℂ) : stationaryJacobiSweeps L ωJ ν g x₀ =
      (fun x ↦ x + ((ωJ : ℂ) • jacobiDiagInv L) *ᵥ (g - L *ᵥ x))^[ν] x₀ := by rfl

theorem stationaryJacobiSweeps_eq_add_approxInv {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν : ℕ) (g x₀ : I → ℂ) :
    stationaryJacobiSweeps L ωJ ν g x₀ =
      x₀ + dampedJacobiApproxInv L ωJ ν *ᵥ (g - L *ᵥ x₀) := by
  let W : Matrix I I ℂ := (ωJ : ℂ) • jacobiDiagInv L
  let J : Matrix I I ℂ := dampedJacobiIterMatrix L ωJ
  induction ν with
  | zero => simp [stationaryJacobiSweeps_def]
  | succ ν ih =>
    rw [stationaryJacobiSweeps_def, Function.iterate_succ_apply', ← stationaryJacobiSweeps_def, ih]
    set r₀ : I → ℂ := g - L *ᵥ x₀
    have hres : g - L *ᵥ (x₀ + dampedJacobiApproxInv L ωJ ν *ᵥ r₀) =
        (1 - L * dampedJacobiApproxInv L ωJ ν) *ᵥ r₀ := by
      rw [Matrix.mulVec_add, sub_add_eq_sub_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec]
    have hW_step : W * (1 - L * dampedJacobiApproxInv L ωJ ν) = J ^ ν * W := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        show W * L = 1 - J by simp [W, J, dampedJacobiIterMatrix_def]]
      have hcomm : (1 - J) * dampedJacobiApproxInv L ωJ ν = (1 - J ^ ν) * W := by
        rw [dampedJacobiApproxInv_def, Finset.mul_sum, ← sum_pow_mul_one_sub J ν, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hJr : (1 - J) * J ^ r = J ^ r * (1 - J) :=
          (Commute.one_left J |>.sub_left (Commute.refl J)).pow_right r
        change (1 - J) * (J ^ r * W) = J ^ r * (1 - J) * W; rw [← Matrix.mul_assoc, hJr]
      rw [hcomm, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
    rw [hres, Matrix.mulVec_mulVec]
    change (x₀ + dampedJacobiApproxInv L ωJ ν *ᵥ r₀) +
        (W * (1 - L * dampedJacobiApproxInv L ωJ ν)) *ᵥ r₀ =
      x₀ + dampedJacobiApproxInv L ωJ (ν + 1) *ᵥ r₀
    rw [hW_step, dampedJacobiApproxInv_def L ωJ (ν + 1), Finset.sum_range_succ,
      ← dampedJacobiApproxInv_def L ωJ ν, Matrix.add_mulVec, add_assoc]

@[simp, grind =] theorem stationaryJacobiSweeps_zero_zero {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν : ℕ) : stationaryJacobiSweeps L ωJ ν 0 0 = 0 := by
  rw [stationaryJacobiSweeps_eq_add_approxInv]; simp

end DampedJacobi

/-! ### 5. Saad's flexible GMRES (`fgmresApprox`) and linear `gmresIterate` equivalence -/

section UnitNormalizeHelpers
variable {I : Type*} [Fintype I]

private noncomputable def unitNormalize (w : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  ((‖w‖ : ℂ)⁻¹) • w
private lemma unitNormalize_zero : unitNormalize (0 : EuclideanSpace ℂ I) = 0 := by
  simp [unitNormalize]
private lemma norm_unitNormalize_of_ne_zero {w : EuclideanSpace ℂ I} (hw : w ≠ 0) :
    ‖unitNormalize w‖ = 1 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [unitNormalize, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']
private lemma smul_norm_unitNormalize (w : EuclideanSpace ℂ I) :
    (‖w‖ : ℂ) • unitNormalize w = w := by
  by_cases hw : w = 0
  · simp [hw, unitNormalize_zero]
  · rw [unitNormalize, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'), one_smul]
private lemma span_singleton_unitNormalize (w : EuclideanSpace ℂ I) :
    (ℂ ∙ unitNormalize w) = (ℂ ∙ w) := by
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  · rw [Submodule.span_singleton_le_iff_mem]
    have hmem : (‖w‖ : ℂ) • unitNormalize w ∈ ℂ ∙ unitNormalize w :=
      Submodule.smul_mem _ (‖w‖ : ℂ) (Submodule.mem_span_singleton_self (unitNormalize w))
    rwa [smul_norm_unitNormalize] at hmem
end UnitNormalizeHelpers

section FlexibleGMRESMap
variable {I : Type*} [Fintype I] [DecidableEq I]

private noncomputable def fgmresBasisPrefix (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) :
    (j : ℕ) → Fin (j + 1) → EuclideanSpace ℂ I
  | 0 => fun _ ↦ unitNormalize r₀
  | j + 1 =>
    let prev := fgmresBasisPrefix A r₀ P_right j
    let vk := prev (Fin.last j)
    let wk := A.toEuclideanLin (if vk = 0 then 0 else P_right vk)
    Fin.snoc prev (unitNormalize (wk - ∑ i : Fin (j + 1), ⟪prev i, wk⟫_ℂ • prev i))

private lemma fgmresBasisPrefix_castSucc (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) (k : Fin (m + 1)) :
    fgmresBasisPrefix A r₀ P_right (m + 1) k.castSucc = fgmresBasisPrefix A r₀ P_right m k := by
  simp [fgmresBasisPrefix]

private lemma fgmresBasisPrefix_mono (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) {j m : ℕ} (hjm : j ≤ m)
    (i : Fin (j + 1)) :
    fgmresBasisPrefix A r₀ P_right m (Fin.castLE (Nat.succ_le_succ hjm) i) =
      fgmresBasisPrefix A r₀ P_right j i := by
  induction m, hjm using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hcast : Fin.castLE (Nat.succ_le_succ (Nat.le_succ_of_le hjm)) i =
        (Fin.castLE (Nat.succ_le_succ hjm) i).castSucc := rfl
    rw [hcast, fgmresBasisPrefix_castSucc, ih]

/-- The `j`-th flexible Arnoldi Gram–Schmidt basis vector `v_j : EuclideanSpace ℂ I`. -/
noncomputable def fgmresBasisVec (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (j : ℕ) : EuclideanSpace ℂ I :=
  fgmresBasisPrefix A r₀ P_right j (Fin.last j)

theorem fgmresBasisVec_zero (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) :
    fgmresBasisVec A r₀ P_right 0 = ((‖r₀‖ : ℂ)⁻¹) • r₀ := by rfl

private lemma fgmresBasisPrefix_eq_fgmresBasisVec (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) (i : Fin (m + 1)) :
    fgmresBasisPrefix A r₀ P_right m i = fgmresBasisVec A r₀ P_right i.val := by
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  rw [fgmresBasisVec, ← fgmresBasisPrefix_mono A r₀ P_right hi (Fin.last i.val),
    show Fin.castLE (Nat.succ_le_succ hi) (Fin.last i.val) = i from Fin.ext rfl]

/-- Exact Gram–Schmidt recurrence for `fgmresBasisVec`. -/
theorem fgmresBasisVec_succ (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (j : ℕ) :
    let vj := fgmresBasisVec A r₀ P_right j
    let zj := if vj = 0 then 0 else P_right vj
    let wj := A.toEuclideanLin zj
    let uj := wj - ∑ i ∈ Finset.range (j + 1), ⟪fgmresBasisVec A r₀ P_right i, wj⟫_ℂ •
      fgmresBasisVec A r₀ P_right i
    fgmresBasisVec A r₀ P_right (j + 1) = ((‖uj‖ : ℂ)⁻¹) • uj := by
  dsimp only; rw [fgmresBasisVec, fgmresBasisPrefix, Fin.snoc_last]
  have hvj : fgmresBasisPrefix A r₀ P_right j (Fin.last j) = fgmresBasisVec A r₀ P_right j := rfl
  have hsum : ∀ w : EuclideanSpace ℂ I,
      (∑ i : Fin (j + 1), ⟪fgmresBasisPrefix A r₀ P_right j i, w⟫_ℂ •
        fgmresBasisPrefix A r₀ P_right j i) =
      ∑ i ∈ Finset.range (j + 1), ⟪fgmresBasisVec A r₀ P_right i, w⟫_ℂ •
        fgmresBasisVec A r₀ P_right i := fun w ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [fgmresBasisPrefix_eq_fgmresBasisVec]
  rw [hvj, hsum]; rfl

@[simp, grind =] theorem fgmresBasisVec_zero_residual (A : Matrix I I ℂ)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (j : ℕ) :
    fgmresBasisVec A 0 P_right j = 0 := by
  induction j with
  | zero => simp [fgmresBasisVec_zero]
  | succ j ih => rw [fgmresBasisVec_succ]; simp [ih]

/-- Gram–Schmidt normalization and pairwise orthogonality of `fgmresBasisVec`. -/
theorem fgmresBasisVec_norm_and_orthogonal (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) :
    (∀ j : ℕ, fgmresBasisVec A r₀ P_right j = 0 ∨ ‖fgmresBasisVec A r₀ P_right j‖ = 1) ∧
      (∀ a b : ℕ, a ≠ b →
        ⟪fgmresBasisVec A r₀ P_right a, fgmresBasisVec A r₀ P_right b⟫_ℂ = 0) := by
  suffices hstrong : ∀ n : ℕ,
      (∀ j ≤ n, fgmresBasisVec A r₀ P_right j = 0 ∨ ‖fgmresBasisVec A r₀ P_right j‖ = 1) ∧
      (∀ a ≤ n, ∀ b ≤ n, a < b →
        ⟪fgmresBasisVec A r₀ P_right a, fgmresBasisVec A r₀ P_right b⟫_ℂ = 0) by
    refine ⟨fun j ↦ (hstrong j).1 j le_rfl, fun a b hab ↦ ?_⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact (hstrong b).2 a hlt.le b le_rfl hlt
    · exact (hab rfl).elim
    · rw [← inner_conj_symm, (hstrong a).2 b hgt.le a le_rfl hgt, map_zero]
  intro n; induction n with
  | zero =>
    refine ⟨fun j hj ↦ ?_, fun _ _ _ _ hlt ↦ by omega⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    by_cases hr₀ : r₀ = 0
    · exact Or.inl (by simp [hr₀])
    · exact Or.inr (norm_unitNormalize_of_ne_zero hr₀)
  | succ n ih =>
    rcases ih with ⟨hnorm, horth⟩
    have horth_symm : ∀ i ≤ n, ∀ k ≤ n, i ≠ k →
        ⟪fgmresBasisVec A r₀ P_right i, fgmresBasisVec A r₀ P_right k⟫_ℂ = 0 := by
      intro i hi k hk hik; rcases lt_trichotomy i k with hlt | rfl | hgt
      · exact horth i hi k hk hlt
      · exact (hik rfl).elim
      · rw [← inner_conj_symm, horth k hk i hi hgt, map_zero]
    let vn := fgmresBasisVec A r₀ P_right n
    let wn := A.toEuclideanLin (if vn = 0 then 0 else P_right vn)
    let un := wn - ∑ i ∈ Finset.range (n + 1),
      ⟪fgmresBasisVec A r₀ P_right i, wn⟫_ℂ • fgmresBasisVec A r₀ P_right i
    have hv_succ : fgmresBasisVec A r₀ P_right (n + 1) = unitNormalize un :=
      fgmresBasisVec_succ A r₀ P_right n
    refine ⟨fun j hj ↦ ?_, fun a _ b hb hlt ↦ ?_⟩
    · rcases Nat.of_le_succ hj with hjn | rfl
      · exact hnorm j hjn
      · rw [hv_succ]
        by_cases hun : un = 0
        · exact Or.inl (by simp [hun, unitNormalize_zero])
        · exact Or.inr (norm_unitNormalize_of_ne_zero hun)
    · rcases Nat.of_le_succ hb with hbn | rfl
      · exact horth a (hlt.le.trans hbn) b hbn hlt
      · have han : a ≤ n := Nat.lt_succ_iff.mp hlt
        rw [hv_succ, unitNormalize, inner_smul_right]
        suffices h0 : ⟪fgmresBasisVec A r₀ P_right a, un⟫_ℂ = 0 by rw [h0, mul_zero]
        dsimp only [un]; rw [inner_sub_right, inner_sum, Finset.sum_eq_single a]
        · rw [inner_smul_right]
          rcases hnorm a han with ha0 | ha1
          · simp [ha0]
          · rw [inner_self_eq_norm_sq_to_K, ha1]; simp
        · intro i hi hia
          rw [inner_smul_right,
            horth_symm a han i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hia.symm, mul_zero]
        · intro ha_not; exact (ha_not (Finset.mem_range.mpr (Nat.lt_succ_of_le han))).elim

/-- The `m`-column search-direction matrix `Z : Matrix I (Fin m) ℂ`. -/
noncomputable def fgmresSearchMatrix (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) : Matrix I (Fin m) ℂ :=
  Matrix.of fun i (j : Fin m) ↦
    let vj := fgmresBasisVec A r₀ P_right j.val
    (if vj = 0 then (0 : EuclideanSpace ℂ I) else P_right vj).ofLp i

theorem fgmresSearchMatrix_def (A : Matrix I I ℂ) (r₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) :
    fgmresSearchMatrix A r₀ P_right m = Matrix.of fun i (j : Fin m) ↦
      let vj := fgmresBasisVec A r₀ P_right j.val
      (if vj = 0 then (0 : EuclideanSpace ℂ I) else P_right vj).ofLp i := by rfl

@[simp, grind =] theorem fgmresSearchMatrix_zero_residual (A : Matrix I I ℂ)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) :
    fgmresSearchMatrix A 0 P_right m = 0 := by ext i j; simp [fgmresSearchMatrix_def]

/-- Saad's (1993) `m`-step flexible GMRES approximation `x_m = x₀ + Z ((A Z)⁺ (b - A x₀))`. -/
noncomputable def fgmresApprox (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) : EuclideanSpace ℂ I :=
  let r₀ := b - A.toEuclideanLin x₀
  let Z := fgmresSearchMatrix A r₀ P_right m
  x₀ + Z.toEuclideanLin ((A * Z).pinv.toEuclideanLin r₀)

theorem fgmresApprox_def (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) :
    fgmresApprox A b x₀ P_right m =
      let r₀ := b - A.toEuclideanLin x₀
      let Z := fgmresSearchMatrix A r₀ P_right m
      x₀ + Z.toEuclideanLin ((A * Z).pinv.toEuclideanLin r₀) := by rfl

@[simp, grind =] theorem fgmresApprox_zero_steps (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) :
    fgmresApprox A b x₀ P_right 0 = x₀ := by
  rw [fgmresApprox_def]; dsimp only
  set y0 : EuclideanSpace ℂ (Fin 0) :=
    (A * fgmresSearchMatrix A (b - A.toEuclideanLin x₀) P_right 0).pinv.toEuclideanLin
      (b - A.toEuclideanLin x₀)
  rw [Subsingleton.elim y0 0, map_zero, add_zero]

theorem fgmresApprox_of_residual_eq_zero {A : Matrix I I ℂ} {b x₀ : EuclideanSpace ℂ I}
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ)
    (hr₀ : b - A.toEuclideanLin x₀ = 0) : fgmresApprox A b x₀ P_right m = x₀ := by
  simp [fgmresApprox_def, hr₀]

@[simp, grind =] theorem fgmresApprox_zero (A : Matrix I I ℂ)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) :
    fgmresApprox A 0 0 P_right m = 0 := fgmresApprox_of_residual_eq_zero P_right m (by simp)

private lemma residual_add_search_eq (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I)
    {m : ℕ} (Z : Matrix I (Fin m) ℂ) (y : EuclideanSpace ℂ (Fin m)) :
    b - A.toEuclideanLin (x₀ + Z.toEuclideanLin y) =
      (b - A.toEuclideanLin x₀) - (A * Z).toEuclideanLin y := by
  rw [map_add, show A.toEuclideanLin (Z.toEuclideanLin y) = (A * Z).toEuclideanLin y by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], sub_add_eq_sub_sub]

/-- **Euclidean least-squares optimality over `x₀ + range(Z)`**. -/
theorem isLeast_norm_sub_fgmresApprox (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    let Z := fgmresSearchMatrix A r₀ P_right m
    IsLeast (Set.range fun y : EuclideanSpace ℂ (Fin m) ↦
      ‖b - A.toEuclideanLin (x₀ + Z.toEuclideanLin y)‖)
      ‖b - A.toEuclideanLin (fgmresApprox A b x₀ P_right m)‖ := by
  intro r₀ Z; refine ⟨⟨(A * Z).pinv.toEuclideanLin r₀, by rw [fgmresApprox_def]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩; dsimp only
  rw [fgmresApprox_def, residual_add_search_eq, residual_add_search_eq, norm_sub_rev,
    norm_sub_rev r₀]
  exact Matrix.isLeastSquaresSol_pinv (A * Z) r₀ y

/-- **Unconditional Euclidean residual monotonicity** of `fgmresApprox`. -/
theorem norm_sub_fgmresApprox_le (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) (m : ℕ) :
    ‖b - A.toEuclideanLin (fgmresApprox A b x₀ P_right m)‖ ≤ ‖b - A.toEuclideanLin x₀‖ := by
  simpa using (isLeast_norm_sub_fgmresApprox A b x₀ P_right m).2 ⟨0, rfl⟩

/-- **Inner-step residual monotonicity** (`k ≤ m`) of `fgmresApprox`. -/
theorem norm_sub_fgmresApprox_le_of_le (A : Matrix I I ℂ) (b x₀ : EuclideanSpace ℂ I)
    (P_right : EuclideanSpace ℂ I → EuclideanSpace ℂ I) {k m : ℕ} (hkm : k ≤ m) :
    ‖b - A.toEuclideanLin (fgmresApprox A b x₀ P_right m)‖ ≤
      ‖b - A.toEuclideanLin (fgmresApprox A b x₀ P_right k)‖ := by
  let r₀ := b - A.toEuclideanLin x₀
  let Zk := fgmresSearchMatrix A r₀ P_right k
  let Zm := fgmresSearchMatrix A r₀ P_right m
  let yk := (A * Zk).pinv.toEuclideanLin r₀
  let y_pad : EuclideanSpace ℂ (Fin m) :=
    WithLp.toLp 2 fun j : Fin m ↦ if hj : j.val < k then yk.ofLp ⟨j.val, hj⟩ else 0
  have hZpad : Zm.toEuclideanLin y_pad = Zk.toEuclideanLin yk := by
    apply WithLp.ofLp_injective 2; ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, y_pad, Zm, Zk,
      fgmresSearchMatrix_def, Matrix.of_apply]
    symm; refine Finset.sum_of_injOn (Fin.castLE hkm)
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun j _ hj ↦ ?_) (fun j _ ↦ by simp [j.isLt])
    have hnot : ¬ j.val < k := fun hlt ↦ hj ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [hnot]
  have hmin := (isLeast_norm_sub_fgmresApprox A b x₀ P_right m).2 ⟨y_pad, rfl⟩
  dsimp only at hmin; rwa [hZpad, ← fgmresApprox_def] at hmin

private lemma sup_span_singleton_sub_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ V) (y : V) {s : V} (hs : s ∈ W) :
    W ⊔ (ℂ ∙ (y - s)) = W ⊔ (ℂ ∙ y) := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
      (Submodule.mem_sup_left hs)
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    have hmem : (y - s) + s ∈ W ⊔ (ℂ ∙ (y - s)) :=
      Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (y - s)))
        (Submodule.mem_sup_left hs)
    rwa [sub_add_cancel] at hmem

private lemma map_krylovSubspace_le_succ {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (r₀ : V) (k : ℕ) :
    (f.krylovSubspace r₀ k).map f ≤ f.krylovSubspace r₀ (k + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩; change f ((f ^ j) r₀) ∈ f.krylovSubspace r₀ (k + 1)
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact f.pow_apply_mem_krylovSubspace r₀ (Nat.succ_lt_succ hj)

/-- **Krylov subspace identity for linear right preconditioning**: the first `k` flexible Arnoldi
vectors with `M.toEuclideanLin` span `Module.End.krylovSubspace (A * M).toEuclideanLin r₀ k`. -/
theorem span_fgmresBasisVec_linear_eq_krylovSubspace (A M : Matrix I I ℂ)
    (r₀ : EuclideanSpace ℂ I) (k : ℕ) :
    Submodule.span ℂ (fgmresBasisVec A r₀ M.toEuclideanLin '' Set.Iio k) =
      Module.End.krylovSubspace (A * M).toEuclideanLin r₀ k := by
  let v := fgmresBasisVec A r₀ M.toEuclideanLin
  let f : Module.End ℂ (EuclideanSpace ℂ I) := (A * M).toEuclideanLin
  have hv_span_succ : ∀ j : ℕ, Submodule.span ℂ (v '' Set.Iio (j + 1)) =
      Submodule.span ℂ (v '' Set.Iio j) ⊔ (ℂ ∙ v j) := fun j ↦ by
    rw [show Set.Iio (j + 1) = Set.Iio j ∪ {j} by
      ext x; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]; omega,
      Set.image_union, Submodule.span_union, Set.image_singleton]
  suffices hpair : ∀ n : ℕ, Submodule.span ℂ (v '' Set.Iio n) = f.krylovSubspace r₀ n ∧
      Submodule.span ℂ (v '' Set.Iio (n + 1)) = f.krylovSubspace r₀ (n + 1) from (hpair k).1
  intro n; induction n with
  | zero =>
    have hIio0 : Set.Iio (0 : ℕ) = ∅ := by ext x; simp
    refine ⟨by rw [hIio0]; simp, ?_⟩
    rw [hv_span_succ 0, hIio0, Set.image_empty, Submodule.span_empty, bot_sup_eq,
      Module.End.krylovSubspace_one]
    change (ℂ ∙ fgmresBasisVec A r₀ M.toEuclideanLin 0) = (ℂ ∙ r₀)
    rw [fgmresBasisVec_zero]; exact span_singleton_unitNormalize r₀
  | succ k ih =>
    rcases ih with ⟨ih_k, ih_succ⟩; refine ⟨ih_succ, ?_⟩; rw [hv_span_succ (k + 1)]
    have hw_lin : A.toEuclideanLin (if v k = 0 then 0 else M.toEuclideanLin (v k)) = f (v k) := by
      rw [show (if v k = 0 then 0 else M.toEuclideanLin (v k)) = M.toEuclideanLin (v k) by
        split_ifs with h0 <;> simp [h0]]
      simp [f, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    let s_k : EuclideanSpace ℂ I := ∑ i ∈ Finset.range (k + 1), ⟪v i, f (v k)⟫_ℂ • v i
    have hs_mem : s_k ∈ Submodule.span ℂ (v '' Set.Iio (k + 1)) :=
      Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.mp hi, rfl⟩)
    have hvk1 : v (k + 1) = unitNormalize (f (v k) - s_k) := by
      simpa [v, hw_lin, s_k, unitNormalize] using fgmresBasisVec_succ A r₀ M.toEuclideanLin k
    rw [hvk1, span_singleton_unitNormalize, sup_span_singleton_sub_mem _ (f (v k)) hs_mem]
    apply le_antisymm
    · refine sup_le (ih_succ.trans_le (f.krylovSubspace_mono r₀ (Nat.le_succ (k + 1)))) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact map_krylovSubspace_le_succ f r₀ (k + 1)
        ⟨v k, ih_succ ▸ Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩, rfl⟩
    · rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
      rcases (show j < k + 1 ∨ j = k + 1 by have hlt : j < k + 2 := hj; omega) with hjk1 | rfl
      · exact Submodule.mem_sup_left (ih_succ.symm ▸ f.pow_apply_mem_krylovSubspace r₀ hjk1)
      · have hfk_mem : (f ^ k) r₀ ∈ Submodule.span ℂ (v '' Set.Iio k) ⊔ (ℂ ∙ v k) := by
          rw [← hv_span_succ k, ih_succ]
          exact f.pow_apply_mem_krylovSubspace r₀ (Nat.lt_succ_self k)
        rcases Submodule.mem_sup.mp hfk_mem with ⟨y, hy, z, hz, hyz⟩
        rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
        have hfy : f y ∈ Submodule.span ℂ (v '' Set.Iio (k + 1)) := by
          rw [ih_succ]; exact map_krylovSubspace_le_succ f r₀ k ⟨y, ih_k ▸ hy, rfl⟩
        have hpow_succ : (f ^ (k + 1)) r₀ = f y + c • f (v k) := by
          rw [pow_succ', mul_apply_eq_comp, ← hyz, map_add, map_smul]
        dsimp only; rw [hpow_succ]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hfy)
          (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))

private lemma range_mul_fgmresSearchMatrix_linear (A M : Matrix I I ℂ)
    (r₀ : EuclideanSpace ℂ I) (m : ℕ) :
    LinearMap.range (A * fgmresSearchMatrix A r₀ M.toEuclideanLin m).toEuclideanLin =
      (Module.End.krylovSubspace (A * M).toEuclideanLin r₀ m).map (A * M).toEuclideanLin := by
  let v := fgmresBasisVec A r₀ M.toEuclideanLin
  let Z := fgmresSearchMatrix A r₀ M.toEuclideanLin m
  have hcol : ∀ (j : Fin m) (i : I), Z i j = (M.toEuclideanLin (v j.val)).ofLp i := fun j i ↦ by
    simp only [Z, fgmresSearchMatrix_def, Matrix.of_apply]; split_ifs with h0 <;> simp [v, h0]
  have hZ_apply : ∀ y : EuclideanSpace ℂ (Fin m),
      Z.toEuclideanLin y = M.toEuclideanLin (∑ j : Fin m, y.ofLp j • v j.val) := fun y ↦ by
    rw [map_sum]; apply WithLp.ofLp_injective 2; ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum,
      Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcol]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let φ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ I :=
    { toFun := fun y ↦ ∑ j : Fin m, y.ofLp j • v j.val
      map_add' := fun _ _ ↦ by
        simp_rw [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          RingHom.id_apply] }
  have hrange_eq : Submodule.span ℂ (v '' Set.Iio m) = LinearMap.range φ := by
    rw [show v '' Set.Iio m = Set.range (fun j : Fin m ↦ v j.val) by
      ext w; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
      exact ⟨fun ⟨j, hj, hw⟩ ↦ ⟨⟨j, hj⟩, hw⟩, fun ⟨j, hw⟩ ↦ ⟨j.val, j.isLt, hw⟩⟩]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      exact ⟨EuclideanSpace.single j 1, by simp [φ, EuclideanSpace.single]⟩
    · rintro _ ⟨y, rfl⟩; change ∑ j : Fin m, y.ofLp j • v j.val ∈ _
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (R := ℂ) ⟨j, rfl⟩)
  rw [← span_fgmresBasisVec_linear_eq_krylovSubspace A M r₀ m, hrange_eq]
  ext w; simp only [LinearMap.mem_range, Submodule.mem_map]
  have hAZ : ∀ y, (A * Z).toEuclideanLin y = (A * M).toEuclideanLin (φ y) := fun y ↦ by
    rw [show (A * Z).toEuclideanLin y = A.toEuclideanLin (Z.toEuclideanLin y) by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same], hZ_apply]
    simp [φ, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨φ y, ⟨y, rfl⟩, (hAZ y).symm.trans hy⟩,
    fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y, (hAZ y).trans hy⟩⟩

/-- **Exact equivalence with `Matrix.gmresIterate` for nonsingular linear preconditioners**. -/
theorem norm_sub_fgmresApprox_linear_eq_gmresIterate {A M : Matrix I I ℂ}
    (hA : IsUnit A) (hM : IsUnit M) (b x₀ : EuclideanSpace ℂ I) (m : ℕ) :
    ‖b - A.toEuclideanLin (fgmresApprox A b x₀ M.toEuclideanLin m)‖ =
      ‖(b - A.toEuclideanLin x₀) -
        (A * M).toEuclideanLin ((A * M).gmresIterate (b - A.toEuclideanLin x₀) 0 m)‖ := by
  let r₀ := b - A.toEuclideanLin x₀; let Z := fgmresSearchMatrix A r₀ M.toEuclideanLin m
  have hleast1 := isLeast_norm_sub_fgmresApprox A b x₀ M.toEuclideanLin m
  have hleast2 := Matrix.isLeast_norm_sub_gmresIterate (hA.mul hM) r₀ 0 m
  dsimp only at hleast1 hleast2
  have hset_eq : (Set.range fun y : EuclideanSpace ℂ (Fin m) ↦
      ‖b - A.toEuclideanLin (x₀ + Z.toEuclideanLin y)‖) =
      {t : ℝ | ∃ x : EuclideanSpace ℂ I,
        x - 0 ∈ Module.End.krylovSubspace (A * M).toEuclideanLin (r₀ - (A * M).toEuclideanLin 0) m ∧
          t = ‖r₀ - (A * M).toEuclideanLin x‖} := by
    have hrange := range_mul_fgmresSearchMatrix_linear A M r₀ m
    ext t; simp only [Set.mem_range, Set.mem_ofPred_eq, sub_zero, map_zero]
    constructor
    · rintro ⟨y, rfl⟩; rw [residual_add_search_eq]
      have hmem : (A * Z).toEuclideanLin y ∈
          (Module.End.krylovSubspace (A * M).toEuclideanLin r₀ m).map (A * M).toEuclideanLin := by
        rw [← hrange]; exact ⟨y, rfl⟩
      rcases Submodule.mem_map.mp hmem with ⟨x, hx, hx_eq⟩; exact ⟨x, hx, by rw [hx_eq]⟩
    · rintro ⟨x, hx, rfl⟩
      have hmem : (A * M).toEuclideanLin x ∈ LinearMap.range (A * Z).toEuclideanLin := by
        rw [hrange]; exact Submodule.mem_map_of_mem hx
      rcases hmem with ⟨y, hy⟩; exact ⟨y, by rw [residual_add_search_eq, hy]⟩
  rw [hset_eq] at hleast1; simpa [r₀] using hleast1.unique hleast2

/-- **Finite termination of right-preconditioned `fgmresApprox` in `|I|` steps**, independent of
`M` and `x₀`. -/
theorem fgmresApprox_linear_eq_inv_of_card_le {A M : Matrix I I ℂ}
    (hA : IsUnit A) (hM : IsUnit M) (b x₀ : EuclideanSpace ℂ I) {m : ℕ}
    (hm : Fintype.card I ≤ m) :
    b - A.toEuclideanLin (fgmresApprox A b x₀ M.toEuclideanLin m) = 0 ∧
      fgmresApprox A b x₀ M.toEuclideanLin m = A⁻¹.toEuclideanLin b := by
  have hnorm := norm_sub_fgmresApprox_linear_eq_gmresIterate hA hM b x₀ m
  rw [Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le (hA.mul hM)
      (b - A.toEuclideanLin x₀) 0 hm, norm_zero] at hnorm
  have hres : b - A.toEuclideanLin (fgmresApprox A b x₀ M.toEuclideanLin m) = 0 :=
    norm_eq_zero.mp hnorm
  refine ⟨hres, ?_⟩
  have hAx : A.toEuclideanLin (fgmresApprox A b x₀ M.toEuclideanLin m) = b :=
    (sub_eq_zero.mp hres).symm
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  calc fgmresApprox A b x₀ M.toEuclideanLin m
      = (A⁻¹ * A).toEuclideanLin (fgmresApprox A b x₀ M.toEuclideanLin m) := by
        rw [Matrix.nonsing_inv_mul A hdet]; simp [Matrix.toEuclideanLin]
    _ = A⁻¹.toEuclideanLin (A.toEuclideanLin (fgmresApprox A b x₀ M.toEuclideanLin m)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = A⁻¹.toEuclideanLin b := by rw [hAx]

end FlexibleGMRESMap

/-! ### 6. GMRES–Jacobi smoother, shifted V-cycle, three-grid preconditioner, and outer FGMRES -/

section ThreeGridSolver

/-- Fixed-work right-preconditioned GMRES–Jacobi smoother `𝒢_ℓ(L, g; x₀)`. -/
noncomputable def gmresJacobiSmoother {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν m : ℕ) (g x₀ : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  fgmresApprox L g x₀ (dampedJacobiApproxInv L ωJ ν).toEuclideanLin m

theorem gmresJacobiSmoother_def {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν m : ℕ) (g x₀ : EuclideanSpace ℂ I) :
    gmresJacobiSmoother L ωJ ν m g x₀ =
      fgmresApprox L g x₀ (dampedJacobiApproxInv L ωJ ν).toEuclideanLin m := by rfl

@[simp, grind =] theorem gmresJacobiSmoother_zero_steps {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν : ℕ) (g x₀ : EuclideanSpace ℂ I) :
    gmresJacobiSmoother L ωJ ν 0 g x₀ = x₀ := fgmresApprox_zero_steps L g x₀ _
@[simp, grind =] theorem gmresJacobiSmoother_zero {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν m : ℕ) : gmresJacobiSmoother L ωJ ν m 0 0 = 0 :=
  fgmresApprox_zero L _ m

theorem norm_sub_gmresJacobiSmoother_le {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℂ) (ωJ : ℝ) (ν m : ℕ) (g x₀ : EuclideanSpace ℂ I) :
    ‖g - L.toEuclideanLin (gmresJacobiSmoother L ωJ ν m g x₀)‖ ≤ ‖g - L.toEuclideanLin x₀‖ :=
  norm_sub_fgmresApprox_le L g x₀ _ m

theorem gmresJacobiSmoother_eq_inv_of_card_le {I : Type*} [Fintype I] [DecidableEq I]
    {L : Matrix I I ℂ} {ωJ : ℝ} {ν m : ℕ} (hL : IsUnit L)
    (hJ : IsUnit (dampedJacobiApproxInv L ωJ ν)) (g x₀ : EuclideanSpace ℂ I)
    (hm : Fintype.card I ≤ m) : gmresJacobiSmoother L ωJ ν m g x₀ = L⁻¹.toEuclideanLin g :=
  (fgmresApprox_linear_eq_inv_of_card_le hL hJ g x₀ hm).2

/-- Shifted `2h`–`4h` auxiliary V-cycle map `𝒱_{2h}^σ(q_{2h})` on `(B₂h, B₄h)`. -/
noncomputable def shiftedVCycle {I₂h I₄h : Type*} [Fintype I₂h] [DecidableEq I₂h]
    [Fintype I₄h] [DecidableEq I₄h] (B₂h : Matrix I₂h I₂h ℂ) (B₄h : Matrix I₄h I₄h ℂ)
    (P₂h : Matrix I₂h I₄h ℂ) (ω₂h ω₄h : ℝ) (ν₂h m₂h ν₄h m₄h : ℕ)
    (q₂h : EuclideanSpace ℂ I₂h) : EuclideanSpace ℂ I₂h :=
  let y₂h := gmresJacobiSmoother B₂h ω₂h ν₂h m₂h q₂h 0
  let q₄h := P₂hᴴ.toEuclideanLin (q₂h - B₂h.toEuclideanLin y₂h)
  gmresJacobiSmoother B₂h ω₂h ν₂h m₂h q₂h
    (y₂h + P₂h.toEuclideanLin (gmresJacobiSmoother B₄h ω₄h ν₄h m₄h q₄h 0))

theorem shiftedVCycle_def {I₂h I₄h : Type*} [Fintype I₂h] [DecidableEq I₂h]
    [Fintype I₄h] [DecidableEq I₄h] (B₂h : Matrix I₂h I₂h ℂ) (B₄h : Matrix I₄h I₄h ℂ)
    (P₂h : Matrix I₂h I₄h ℂ) (ω₂h ω₄h : ℝ) (ν₂h m₂h ν₄h m₄h : ℕ)
    (q₂h : EuclideanSpace ℂ I₂h) : shiftedVCycle B₂h B₄h P₂h ω₂h ω₄h ν₂h m₂h ν₄h m₄h q₂h =
      let y₂h := gmresJacobiSmoother B₂h ω₂h ν₂h m₂h q₂h 0
      let q₄h := P₂hᴴ.toEuclideanLin (q₂h - B₂h.toEuclideanLin y₂h)
      gmresJacobiSmoother B₂h ω₂h ν₂h m₂h q₂h
        (y₂h + P₂h.toEuclideanLin (gmresJacobiSmoother B₄h ω₄h ν₄h m₄h q₄h 0)) := by rfl

@[simp, grind =] theorem shiftedVCycle_zero {I₂h I₄h : Type*} [Fintype I₂h] [DecidableEq I₂h]
    [Fintype I₄h] [DecidableEq I₄h] (B₂h : Matrix I₂h I₂h ℂ) (B₄h : Matrix I₄h I₄h ℂ)
    (P₂h : Matrix I₂h I₄h ℂ) (ω₂h ω₄h : ℝ) (ν₂h m₂h ν₄h m₄h : ℕ) :
    shiftedVCycle B₂h B₄h P₂h ω₂h ω₄h ν₂h m₂h ν₄h m₄h 0 = 0 := by simp [shiftedVCycle_def]

/-- Inner FGMRES `2h` correction `𝒦_{2h}(A_{2h}, r_{2h}; 𝒱_{2h}^σ)` preconditioned by
`shiftedVCycle`. -/
noncomputable def middleKrylovCorrection {I₂h I₄h : Type*} [Fintype I₂h] [DecidableEq I₂h]
    [Fintype I₄h] [DecidableEq I₄h] (A₂h B₂h : Matrix I₂h I₂h ℂ) (B₄h : Matrix I₄h I₄h ℂ)
    (P₂h : Matrix I₂h I₄h ℂ) (ω₂h ω₄h : ℝ) (ν₂h m₂h ν₄h m₄h m_mid : ℕ)
    (r₂h : EuclideanSpace ℂ I₂h) : EuclideanSpace ℂ I₂h :=
  fgmresApprox A₂h r₂h 0 (shiftedVCycle B₂h B₄h P₂h ω₂h ω₄h ν₂h m₂h ν₄h m₄h) m_mid

theorem middleKrylovCorrection_def {I₂h I₄h : Type*} [Fintype I₂h] [DecidableEq I₂h]
    [Fintype I₄h] [DecidableEq I₄h] (A₂h B₂h : Matrix I₂h I₂h ℂ) (B₄h : Matrix I₄h I₄h ℂ)
    (P₂h : Matrix I₂h I₄h ℂ) (ω₂h ω₄h : ℝ) (ν₂h m₂h ν₄h m₄h m_mid : ℕ)
    (r₂h : EuclideanSpace ℂ I₂h) :
    middleKrylovCorrection A₂h B₂h B₄h P₂h ω₂h ω₄h ν₂h m₂h ν₄h m₄h m_mid r₂h =
      fgmresApprox A₂h r₂h 0 (shiftedVCycle B₂h B₄h P₂h ω₂h ω₄h ν₂h m₂h ν₄h m₄h) m_mid := by rfl

@[simp, grind =] theorem middleKrylovCorrection_zero {I₂h I₄h : Type*}
    [Fintype I₂h] [DecidableEq I₂h] [Fintype I₄h] [DecidableEq I₄h]
    (A₂h B₂h : Matrix I₂h I₂h ℂ) (B₄h : Matrix I₄h I₄h ℂ) (P₂h : Matrix I₂h I₄h ℂ)
    (ω₂h ω₄h : ℝ) (ν₂h m₂h ν₄h m₄h m_mid : ℕ) :
    middleKrylovCorrection A₂h B₂h B₄h P₂h ω₂h ω₄h ν₂h m₂h ν₄h m₄h m_mid 0 = 0 :=
  fgmresApprox_zero A₂h _ m_mid

theorem norm_sub_middleKrylovCorrection_le {I₂h I₄h : Type*} [Fintype I₂h] [DecidableEq I₂h]
    [Fintype I₄h] [DecidableEq I₄h] (A₂h B₂h : Matrix I₂h I₂h ℂ) (B₄h : Matrix I₄h I₄h ℂ)
    (P₂h : Matrix I₂h I₄h ℂ) (ω₂h ω₄h : ℝ) (ν₂h m₂h ν₄h m₄h m_mid : ℕ)
    (r₂h : EuclideanSpace ℂ I₂h) :
    ‖r₂h - A₂h.toEuclideanLin
      (middleKrylovCorrection A₂h B₂h B₄h P₂h ω₂h ω₄h ν₂h m₂h ν₄h m₄h m_mid r₂h)‖ ≤ ‖r₂h‖ := by
  simpa [middleKrylovCorrection_def] using
    norm_sub_fgmresApprox_le A₂h r₂h 0 (shiftedVCycle B₂h B₄h P₂h ω₂h ω₄h ν₂h m₂h ν₄h m₄h) m_mid

/-- Bundled solver relaxation and budget schedule for the three-grid Maxwell preconditioner. -/
@[ext] structure ThreeGridSchedule where
  /-- Auxiliary shift parameter $\sigma > 0$. -/ σ : ℝ
  /-- Fine-grid Jacobi damping factor $\omega_h^{\mathrm{J}}$. -/ ω_h : ℝ
  /-- Intermediate-grid Jacobi damping factor $\omega_{2h}^{\mathrm{J}}$. -/ ω_2h : ℝ
  /-- Coarsest-grid Jacobi damping factor $\omega_{4h}^{\mathrm{J}}$. -/ ω_4h : ℝ
  /-- Fine-grid GMRES smoother step count $m_h$. -/ m_h : ℕ
  /-- Fine-grid Jacobi sweep count $\nu_h$. -/ ν_h : ℕ
  /-- Inner FGMRES step count $m_{\mathrm{mid}}$ on $A_{2h}$. -/ m_mid : ℕ
  /-- Intermediate-grid GMRES smoother step count $m_{2h}$. -/ m_2h : ℕ
  /-- Intermediate-grid Jacobi sweep count $\nu_{2h}$. -/ ν_2h : ℕ
  /-- Bottom-grid GMRES smoother step count $m_{4h}$. -/ m_4h : ℕ
  /-- Bottom-grid Jacobi sweep count $\nu_{4h}$. -/ ν_4h : ℕ

/-- Uniform experimental three-grid parameters (`σ = 0.4`, `ω = (0.55, 0.55, 0.4)`, work counts
`m_h = 4`, `ν_h = 2`, `m_mid = 4`, `m_2h = 4`, `ν_2h = 2`, `m_4h = 10`, `ν_4h = 2`). -/
noncomputable def benchmarkThreeGridSchedule : ThreeGridSchedule where
  σ := 0.4; ω_h := 0.55; ω_2h := 0.55; ω_4h := 0.4
  m_h := 4; ν_h := 2; m_mid := 4; m_2h := 4; ν_2h := 2; m_4h := 10; ν_4h := 2

/-- Five-step matrix-free three-grid Maxwell preconditioner `z_h = ℳ_h⁻¹(r_h)`. -/
noncomputable def threeGridPreconditioner {I_h I_2h I_4h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    [Fintype I_4h] [DecidableEq I_4h]
    (A_h : Matrix I_h I_h ℂ) (A_2h B_2h : Matrix I_2h I_2h ℂ) (B_4h : Matrix I_4h I_4h ℂ)
    (P_h : Matrix I_h I_2h ℂ) (P_2h : Matrix I_2h I_4h ℂ) (p : ThreeGridSchedule)
    (r_h : EuclideanSpace ℂ I_h) : EuclideanSpace ℂ I_h :=
  let z_pre := gmresJacobiSmoother A_h p.ω_h p.ν_h p.m_h r_h 0
  let r_2h := P_hᴴ.toEuclideanLin (r_h - A_h.toEuclideanLin z_pre)
  let e_2h := middleKrylovCorrection A_2h B_2h B_4h P_2h p.ω_2h p.ω_4h p.ν_2h p.m_2h p.ν_4h
    p.m_4h p.m_mid r_2h
  gmresJacobiSmoother A_h p.ω_h p.ν_h p.m_h r_h (z_pre + P_h.toEuclideanLin e_2h)

theorem threeGridPreconditioner_def {I_h I_2h I_4h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    [Fintype I_4h] [DecidableEq I_4h]
    (A_h : Matrix I_h I_h ℂ) (A_2h B_2h : Matrix I_2h I_2h ℂ) (B_4h : Matrix I_4h I_4h ℂ)
    (P_h : Matrix I_h I_2h ℂ) (P_2h : Matrix I_2h I_4h ℂ) (p : ThreeGridSchedule)
    (r_h : EuclideanSpace ℂ I_h) :
    threeGridPreconditioner A_h A_2h B_2h B_4h P_h P_2h p r_h =
      let z_pre := gmresJacobiSmoother A_h p.ω_h p.ν_h p.m_h r_h 0
      let r_2h := P_hᴴ.toEuclideanLin (r_h - A_h.toEuclideanLin z_pre)
      let e_2h := middleKrylovCorrection A_2h B_2h B_4h P_2h p.ω_2h p.ω_4h p.ν_2h p.m_2h p.ν_4h
        p.m_4h p.m_mid r_2h
      gmresJacobiSmoother A_h p.ω_h p.ν_h p.m_h r_h (z_pre + P_h.toEuclideanLin e_2h) := by rfl

@[simp, grind =] theorem threeGridPreconditioner_zero {I_h I_2h I_4h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    [Fintype I_4h] [DecidableEq I_4h]
    (A_h : Matrix I_h I_h ℂ) (A_2h B_2h : Matrix I_2h I_2h ℂ) (B_4h : Matrix I_4h I_4h ℂ)
    (P_h : Matrix I_h I_2h ℂ) (P_2h : Matrix I_2h I_4h ℂ) (p : ThreeGridSchedule) :
    threeGridPreconditioner A_h A_2h B_2h B_4h P_h P_2h p 0 = 0 := by
  simp [threeGridPreconditioner_def]

/-- Outer restarted FGMRES(`m_out`) iterate after `q` cycles on `A_h U_h = F_h`. -/
noncomputable def outerFgmresCycle {I_h : Type*} [Fintype I_h] [DecidableEq I_h]
    (A_h : Matrix I_h I_h ℂ) (F_h x₀ : EuclideanSpace ℂ I_h)
    (M_inv : EuclideanSpace ℂ I_h → EuclideanSpace ℂ I_h) (m_out q : ℕ) :
    EuclideanSpace ℂ I_h :=
  (fun x ↦ fgmresApprox A_h F_h x M_inv m_out)^[q] x₀

theorem outerFgmresCycle_def {I_h : Type*} [Fintype I_h] [DecidableEq I_h]
    (A_h : Matrix I_h I_h ℂ) (F_h x₀ : EuclideanSpace ℂ I_h)
    (M_inv : EuclideanSpace ℂ I_h → EuclideanSpace ℂ I_h) (m_out q : ℕ) :
    outerFgmresCycle A_h F_h x₀ M_inv m_out q =
      (fun x ↦ fgmresApprox A_h F_h x M_inv m_out)^[q] x₀ := by rfl

@[simp, grind =] theorem outerFgmresCycle_zero {I_h : Type*} [Fintype I_h] [DecidableEq I_h]
    (A_h : Matrix I_h I_h ℂ) (F_h x₀ : EuclideanSpace ℂ I_h)
    (M_inv : EuclideanSpace ℂ I_h → EuclideanSpace ℂ I_h) (m_out : ℕ) :
    outerFgmresCycle A_h F_h x₀ M_inv m_out 0 = x₀ := by rfl

theorem outerFgmresCycle_succ {I_h : Type*} [Fintype I_h] [DecidableEq I_h]
    (A_h : Matrix I_h I_h ℂ) (F_h x₀ : EuclideanSpace ℂ I_h)
    (M_inv : EuclideanSpace ℂ I_h → EuclideanSpace ℂ I_h) (m_out q : ℕ) :
    outerFgmresCycle A_h F_h x₀ M_inv m_out (q + 1) =
      fgmresApprox A_h F_h (outerFgmresCycle A_h F_h x₀ M_inv m_out q) M_inv m_out :=
  Function.iterate_succ_apply' _ q x₀

/-- Exact solutions `A_h *ᵥ U_h = F_h` are fixed points of `outerFgmresCycle` for all `q`, `m_out`,
and `M_inv` (independent of any coarse shift `σ`). -/
theorem outerFgmresCycle_eq_of_mulVec_eq {I_h : Type*} [Fintype I_h] [DecidableEq I_h]
    {A_h : Matrix I_h I_h ℂ} {F_h U_h : EuclideanSpace ℂ I_h}
    (hsol : A_h *ᵥ U_h.ofLp = F_h.ofLp)
    (M_inv : EuclideanSpace ℂ I_h → EuclideanSpace ℂ I_h) (m_out q : ℕ) :
    outerFgmresCycle A_h F_h U_h M_inv m_out q = U_h := by
  have hres : F_h - A_h.toEuclideanLin U_h = 0 :=
    sub_eq_zero.mpr (WithLp.ofLp_injective 2 hsol.symm)
  induction q with
  | zero => rw [outerFgmresCycle_zero]
  | succ q ih => rw [outerFgmresCycle_succ, ih, fgmresApprox_of_residual_eq_zero M_inv m_out hres]

theorem antitone_norm_sub_outerFgmresCycle {I_h : Type*} [Fintype I_h] [DecidableEq I_h]
    (A_h : Matrix I_h I_h ℂ) (F_h x₀ : EuclideanSpace ℂ I_h)
    (M_inv : EuclideanSpace ℂ I_h → EuclideanSpace ℂ I_h) (m_out : ℕ) :
    Antitone fun q ↦ ‖F_h - A_h.toEuclideanLin (outerFgmresCycle A_h F_h x₀ M_inv m_out q)‖ :=
  antitone_nat_of_succ_le fun q ↦ by
    rw [outerFgmresCycle_succ]; exact norm_sub_fgmresApprox_le A_h F_h _ M_inv m_out

/-- Unshifted outer residual monotonicity for the shifted three-grid Maxwell hierarchy for any
`p.σ : ℝ`. -/
theorem antitone_norm_sub_outerFgmresCycle_threeGrid {I_h I_2h I_4h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    [Fintype I_4h] [DecidableEq I_4h]
    (C_h M_h : Matrix I_h I_h ℂ) (C_2h M_2h : Matrix I_2h I_2h ℂ)
    (C_4h M_4h : Matrix I_4h I_4h ℂ) (P_h : Matrix I_h I_2h ℂ) (P_2h : Matrix I_2h I_4h ℂ)
    (k₀ : ℝ) (p : ThreeGridSchedule) (F_h x₀ : EuclideanSpace ℂ I_h) (m_out : ℕ) :
    let A_h := physicalLevelMatrix C_h M_h k₀
    let A_2h := physicalLevelMatrix C_2h M_2h k₀
    let B_2h := shiftedLevelMatrix C_2h M_2h k₀ p.σ
    let B_4h := shiftedLevelMatrix C_4h M_4h k₀ p.σ
    Antitone fun q ↦ ‖F_h - A_h.toEuclideanLin
      (outerFgmresCycle A_h F_h x₀
        (threeGridPreconditioner A_h A_2h B_2h B_4h P_h P_2h p) m_out q)‖ :=
  antitone_norm_sub_outerFgmresCycle _ F_h x₀ _ m_out

end ThreeGridSolver

/-! ### 7. General two-grid step and exact stationary Jacobi / coarse-inverse error propagation -/

section TwoGridBridge

/-- General five-step two-grid update for `A_h *ᵥ u = g` from initial guess `x₀`. -/
def generalTwoGridStep {I_h I_2h : Type*} [Fintype I_h] [Fintype I_2h]
    (A_h : Matrix I_h I_h ℂ) (P_h : Matrix I_h I_2h ℂ)
    (preSmooth postSmooth : (I_h → ℂ) → (I_h → ℂ) → (I_h → ℂ))
    (coarseSolve : (I_2h → ℂ) → (I_2h → ℂ)) (g x₀ : I_h → ℂ) : I_h → ℂ :=
  let x_pre := preSmooth g x₀
  postSmooth g (x_pre + P_h *ᵥ coarseSolve (P_hᴴ *ᵥ (g - A_h *ᵥ x_pre)))

theorem generalTwoGridStep_def {I_h I_2h : Type*} [Fintype I_h] [Fintype I_2h]
    (A_h : Matrix I_h I_h ℂ) (P_h : Matrix I_h I_2h ℂ)
    (preSmooth postSmooth : (I_h → ℂ) → (I_h → ℂ) → (I_h → ℂ))
    (coarseSolve : (I_2h → ℂ) → (I_2h → ℂ)) (g x₀ : I_h → ℂ) :
    generalTwoGridStep A_h P_h preSmooth postSmooth coarseSolve g x₀ =
      let x_pre := preSmooth g x₀
      postSmooth g (x_pre + P_h *ᵥ coarseSolve (P_hᴴ *ᵥ (g - A_h *ᵥ x_pre))) := by rfl

theorem threeGridPreconditioner_eq_generalTwoGridStep {I_h I_2h I_4h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    [Fintype I_4h] [DecidableEq I_4h]
    (A_h : Matrix I_h I_h ℂ) (A_2h B_2h : Matrix I_2h I_2h ℂ) (B_4h : Matrix I_4h I_4h ℂ)
    (P_h : Matrix I_h I_2h ℂ) (P_2h : Matrix I_2h I_4h ℂ) (p : ThreeGridSchedule)
    (r_h : EuclideanSpace ℂ I_h) :
    (threeGridPreconditioner A_h A_2h B_2h B_4h P_h P_2h p r_h).ofLp =
      generalTwoGridStep A_h P_h
        (fun g x ↦ (gmresJacobiSmoother A_h p.ω_h p.ν_h p.m_h
          (WithLp.toLp 2 g) (WithLp.toLp 2 x)).ofLp)
        (fun g x ↦ (gmresJacobiSmoother A_h p.ω_h p.ν_h p.m_h
          (WithLp.toLp 2 g) (WithLp.toLp 2 x)).ofLp)
        (fun r ↦ (middleKrylovCorrection A_2h B_2h B_4h P_2h p.ω_2h p.ω_4h p.ν_2h p.m_2h
          p.ν_4h p.m_4h p.m_mid (WithLp.toLp 2 r)).ofLp) r_h.ofLp 0 := by
  simp [threeGridPreconditioner_def, generalTwoGridStep_def, Matrix.toLpLin_apply]

/-- Linear approximate inverse `Φ_h⁻¹` of the stationary two-grid preconditioner. -/
noncomputable def stationaryTwoGridPrecondInv {I_h I_2h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    (A_h : Matrix I_h I_h ℂ) (A₂h : Matrix I_2h I_2h ℂ) (P_h : Matrix I_h I_2h ℂ)
    (ω_h : ℝ) (ν_h : ℕ) : Matrix I_h I_h ℂ :=
  let S := dampedJacobiApproxInv A_h ω_h ν_h
  let C_pre := S + P_h * A₂h⁻¹ * P_hᴴ * (1 - A_h * S)
  C_pre + S * (1 - A_h * C_pre)

theorem stationaryTwoGridPrecondInv_def {I_h I_2h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    (A_h : Matrix I_h I_h ℂ) (A₂h : Matrix I_2h I_2h ℂ) (P_h : Matrix I_h I_2h ℂ)
    (ω_h : ℝ) (ν_h : ℕ) : stationaryTwoGridPrecondInv A_h A₂h P_h ω_h ν_h =
      let S := dampedJacobiApproxInv A_h ω_h ν_h
      let C_pre := S + P_h * A₂h⁻¹ * P_hᴴ * (1 - A_h * S)
      C_pre + S * (1 - A_h * C_pre) := by rfl

theorem generalTwoGridStep_stationary_eq {I_h I_2h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    (A_h : Matrix I_h I_h ℂ) (A₂h : Matrix I_2h I_2h ℂ) (P_h : Matrix I_h I_2h ℂ)
    (ω_h : ℝ) (ν_h : ℕ) (g x₀ : I_h → ℂ) :
    generalTwoGridStep A_h P_h
      (stationaryJacobiSweeps A_h ω_h ν_h) (stationaryJacobiSweeps A_h ω_h ν_h)
      (fun r ↦ A₂h⁻¹ *ᵥ r) g x₀ =
      x₀ + stationaryTwoGridPrecondInv A_h A₂h P_h ω_h ν_h *ᵥ (g - A_h *ᵥ x₀) := by
  let S := dampedJacobiApproxInv A_h ω_h ν_h
  let C_pre := S + P_h * A₂h⁻¹ * P_hᴴ * (1 - A_h * S)
  set r₀ := g - A_h *ᵥ x₀
  rw [generalTwoGridStep_def, stationaryTwoGridPrecondInv_def]
  simp only [stationaryJacobiSweeps_eq_add_approxInv]
  have hr_pre : g - A_h *ᵥ (x₀ + S *ᵥ r₀) = (1 - A_h * S) *ᵥ r₀ := by
    rw [Matrix.mulVec_add, sub_add_eq_sub_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
  have htilde : (x₀ + S *ᵥ r₀) + P_h *ᵥ (A₂h⁻¹ *ᵥ (P_hᴴ *ᵥ ((1 - A_h * S) *ᵥ r₀))) =
      x₀ + C_pre *ᵥ r₀ := by
    simp only [C_pre, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, add_assoc]
  have hr_tilde : g - A_h *ᵥ (x₀ + C_pre *ᵥ r₀) = (1 - A_h * C_pre) *ᵥ r₀ := by
    rw [Matrix.mulVec_add, sub_add_eq_sub_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
  change (x₀ + S *ᵥ r₀ + P_h *ᵥ (A₂h⁻¹ *ᵥ (P_hᴴ *ᵥ (g - A_h *ᵥ (x₀ + S *ᵥ r₀))))) +
      S *ᵥ (g - A_h *ᵥ (x₀ + S *ᵥ r₀ + P_h *ᵥ (A₂h⁻¹ *ᵥ (P_hᴴ *ᵥ (g - A_h *ᵥ (x₀ + S *ᵥ r₀)))))) =
    x₀ + (C_pre + S * (1 - A_h * C_pre)) *ᵥ r₀
  rw [hr_pre, htilde, hr_tilde, Matrix.mulVec_mulVec, add_assoc, ← Matrix.add_mulVec]

/-- **Exact two-grid error propagation factorization**: `1 - Φ_h⁻¹ A_h = J_h^{ν_h} (1 - P_h A₂h⁻¹
P_hᴴ A_h) J_h^{ν_h}`. -/
theorem one_sub_stationaryTwoGridPrecondInv_mul {I_h I_2h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    (A_h : Matrix I_h I_h ℂ) (A₂h : Matrix I_2h I_2h ℂ) (P_h : Matrix I_h I_2h ℂ)
    (ω_h : ℝ) (ν_h : ℕ) :
    1 - stationaryTwoGridPrecondInv A_h A₂h P_h ω_h ν_h * A_h =
      dampedJacobiIterMatrix A_h ω_h ^ ν_h * (1 - P_h * A₂h⁻¹ * P_hᴴ * A_h) *
        dampedJacobiIterMatrix A_h ω_h ^ ν_h := by
  let S := dampedJacobiApproxInv A_h ω_h ν_h; let K := P_h * A₂h⁻¹ * P_hᴴ
  let C_pre := S + K * (1 - A_h * S)
  have hSA : 1 - S * A_h = dampedJacobiIterMatrix A_h ω_h ^ ν_h := by
    rw [show S = dampedJacobiApproxInv A_h ω_h ν_h from rfl, dampedJacobiApproxInv_mul,
      sub_sub_cancel]
  have hinter : ∀ M : Matrix I_h I_h ℂ, (1 - A_h * M) * A_h = A_h * (1 - M * A_h) := fun M ↦ by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hCpre : 1 - C_pre * A_h = (1 - K * A_h) * (1 - S * A_h) := by
    change 1 - (S + K * (1 - A_h * S)) * A_h = (1 - K * A_h) * (1 - S * A_h)
    rw [Matrix.add_mul, Matrix.mul_assoc K (1 - A_h * S) A_h, hinter S, ← Matrix.mul_assoc K A_h,
      Matrix.sub_mul, Matrix.one_mul, sub_add_eq_sub_sub]
  calc 1 - stationaryTwoGridPrecondInv A_h A₂h P_h ω_h ν_h * A_h
      = (1 - C_pre * A_h) - S * ((1 - A_h * C_pre) * A_h) := by
        change 1 - (C_pre + S * (1 - A_h * C_pre)) * A_h =
          (1 - C_pre * A_h) - S * ((1 - A_h * C_pre) * A_h)
        rw [Matrix.add_mul, Matrix.mul_assoc S, sub_add_eq_sub_sub]
    _ = (1 - S * A_h) * ((1 - K * A_h) * (1 - S * A_h)) := by
        rw [hinter C_pre, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hCpre]
    _ = dampedJacobiIterMatrix A_h ω_h ^ ν_h * (1 - P_h * A₂h⁻¹ * P_hᴴ * A_h) *
          dampedJacobiIterMatrix A_h ω_h ^ ν_h := by dsimp only [K]; rw [hSA, ← Matrix.mul_assoc]

theorem spectrum_stationaryTwoGridPrecondInv_mul_eq {I_h I_2h : Type*}
    [Fintype I_h] [DecidableEq I_h] [Fintype I_2h] [DecidableEq I_2h]
    (A_h : Matrix I_h I_h ℂ) (A₂h : Matrix I_2h I_2h ℂ) (P_h : Matrix I_h I_2h ℂ)
    (ω_h : ℝ) (ν_h : ℕ) (hΦ : IsUnit (stationaryTwoGridPrecondInv A_h A₂h P_h ω_h ν_h)) :
    spectrum ℂ (stationaryTwoGridPrecondInv A_h A₂h P_h ω_h ν_h * A_h) =
      spectrum ℂ (A_h * stationaryTwoGridPrecondInv A_h A₂h P_h ω_h ν_h) := by
  let Φ_inv := stationaryTwoGridPrecondInv A_h A₂h P_h ω_h ν_h
  simpa [Φ_inv, Matrix.nonsing_inv_nonsing_inv Φ_inv (Φ_inv.isUnit_iff_isUnit_det.mp hΦ)] using
    Matrix.spectrum_leftPrecond_eq_rightPrecond (A := A_h) (Matrix.isUnit_nonsing_inv_iff.mpr hΦ)
end TwoGridBridge

/-! ### 8. Concrete intended-domain non-vacuity on the 3D nested hexahedral edge hierarchy -/

section NonVacuity
/-- Concrete non-vacuity on the nested 3D periodic hexahedral edge hierarchy `(8, 8, 8) ← (4, 4, 4)
← (2, 2, 2)` (`1536 ← 192 ← 24` complex edge unknowns) with `benchmarkThreeGridSchedule`. -/
theorem exists_threeGrid_nested_edge_hierarchy_witness :
    Fintype.card (PeriodicEdgeIdx (4 * 2) (4 * 2) (4 * 2)) = 1536 ∧
      Fintype.card (PeriodicEdgeIdx (2 * 2) (2 * 2) (2 * 2)) = 192 ∧
      Fintype.card (PeriodicEdgeIdx 2 2 2) = 24 ∧
      Function.Injective (cellEdgeToGlobal (0 : ZMod 2) (0 : ZMod 2) (0 : ZMod 2)) ∧
      midToFineProlongation 2 2 2 ≠ 0 ∧
      ∃ (C_h M_h : Matrix (PeriodicEdgeIdx (4 * 2) (4 * 2) (4 * 2))
          (PeriodicEdgeIdx (4 * 2) (4 * 2) (4 * 2)) ℂ)
        (C_2h M_2h : Matrix (PeriodicEdgeIdx (2 * 2) (2 * 2) (2 * 2))
          (PeriodicEdgeIdx (2 * 2) (2 * 2) (2 * 2)) ℂ)
        (C_4h M_4h : Matrix (PeriodicEdgeIdx 2 2 2) (PeriodicEdgeIdx 2 2 2) ℂ)
        (F_h : EuclideanSpace ℂ (PeriodicEdgeIdx (4 * 2) (4 * 2) (4 * 2))),
        C_h.IsSymm ∧ M_h.IsSymm ∧ F_h ≠ 0 ∧
          shiftedLevelMatrix C_2h M_2h 1 benchmarkThreeGridSchedule.σ ≠
            physicalLevelMatrix C_2h M_2h 1 ∧
          Antitone (fun q ↦ ‖F_h - (physicalLevelMatrix C_h M_h 1).toEuclideanLin
            (outerFgmresCycle (physicalLevelMatrix C_h M_h 1) F_h 0
              (threeGridPreconditioner (physicalLevelMatrix C_h M_h 1)
                (physicalLevelMatrix C_2h M_2h 1)
                (shiftedLevelMatrix C_2h M_2h 1 benchmarkThreeGridSchedule.σ)
                (shiftedLevelMatrix C_4h M_4h 1 benchmarkThreeGridSchedule.σ)
                (midToFineProlongation 2 2 2) (coarseToMidProlongation 2 2 2)
                benchmarkThreeGridSchedule) 4 q)‖) := by
  refine ⟨by rw [card_periodicEdgeIdx], by rw [card_periodicEdgeIdx],
    by rw [card_periodicEdgeIdx], cellEdgeToGlobal_injective le_rfl le_rfl le_rfl 0 0 0, ?_, ?_⟩
  · intro h0; have hconst := midToFineProlongation_mulVec_const 2 2 2 (fun _ ↦ (1 : ℂ))
    rw [h0, Matrix.zero_mulVec] at hconst; exact zero_ne_one (congr_fun hconst (0, 0, 0, 0))
  · let idx₀ : PeriodicEdgeIdx (4 * 2) (4 * 2) (4 * 2) := (0, 0, 0, 0)
    let F_h : EuclideanSpace ℂ (PeriodicEdgeIdx (4 * 2) (4 * 2) (4 * 2)) :=
      EuclideanSpace.single idx₀ 1
    refine ⟨(2 : ℂ) • 1, 1, (2 : ℂ) • 1, 1, (2 : ℂ) • 1, 1, F_h, Matrix.isSymm_one.smul (2 : ℂ),
      Matrix.isSymm_one, fun hF ↦ by simpa [F_h] using congr_fun (congr_arg WithLp.ofLp hF) idx₀,
      ?_, antitone_norm_sub_outerFgmresCycle_threeGrid _ _ _ _ _ _ _ _ 1
        benchmarkThreeGridSchedule F_h 0 4⟩
    intro hEq; have him := congrArg Complex.im (congrFun (congrFun hEq (0, 0, 0, 0)) (0, 0, 0, 0))
    have hσ : benchmarkThreeGridSchedule.σ = (2 / 5 : ℝ) := by norm_num [benchmarkThreeGridSchedule]
    simp only [shiftedLevelMatrix_apply, physicalLevelMatrix_apply, hσ, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, one_pow, Complex.ofReal_one] at him
    norm_num at him
end NonVacuity
end Papers.arxiv_2608_22903
