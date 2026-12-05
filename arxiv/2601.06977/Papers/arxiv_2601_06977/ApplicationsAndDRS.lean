/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengjie Xiong, Yangyang Xu, "Alternating
   Direction Method of Multipliers for nonlinear constrained convex problems and applications to
   distributed resource allocation and constrained machine learning", arXiv:2601.06977 (v2),
   https://arxiv.org/abs/2601.06977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06977.ProblemAndAlgorithm

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Distributed Applications, Concrete Convex Models, and DRS Derivation

Formalizes the motivating distributed optimization models from Section 1.1, the closed-form server
projection and subproblem structure from Section 1.2.1, convexity and Slater feasibility of the
concrete quadratic and logistic models from Section 4, and the Douglas--Rachford Splitting (DRS)
dual derivation and variable rescaling from Appendix A of Xiong and Xu (`arXiv:2601.06977v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06977.zeroSumSet`, `Papers.arxiv_2601_06977.resourceAllocationProblem`,
  `Papers.arxiv_2601_06977.resourceAllocation_feasible_iff`,
  `Papers.arxiv_2601_06977.resourceAllocation_xSubproblemObj_eq`,
  `Papers.arxiv_2601_06977.resourceAllocation_x_update_iff`,
  `Papers.arxiv_2601_06977.resourceAllocation_s_update_apply`,
  `Papers.arxiv_2601_06977.resourceAllocation_y_update_closed_form`,
  `Papers.arxiv_2601_06977.resourceAllocation_u1_update_apply`: distributed resource
  allocation reformulation and
  blockwise distributed implementation (--
  ).
* `Papers.arxiv_2601_06977.consensusMLProblem`,
  `Papers.arxiv_2601_06977.consensusML_feasible_iff`,
  `Papers.arxiv_2601_06977.consensusML_isFeasible_iff`,
  `Papers.arxiv_2601_06977.consensusML_y_update_closed_form`: distributed empirical risk
  minimization consensus reformulation and closed-form server `y`- and `x₀`-averaging update.
* `Papers.arxiv_2601_06977.quadFormPlusShift`,
  `Papers.arxiv_2601_06977.quadFormPlusShiftConvex`,
  `Papers.arxiv_2601_06977.quadFormPlusShift_add_indBox_isProperConvexEReal`,
  `Papers.arxiv_2601_06977.quadFormPlusShift_slater_at_zero`,
  `Papers.arxiv_2601_06977.logisticLoss`, `Papers.arxiv_2601_06977.logisticLossConvex`,
  `Papers.arxiv_2601_06977.mlLogisticObjConvex`,
  `Papers.arxiv_2601_06977.mlLogisticConstraintConvex`: convexity and Slater feasibility of
  the Section 4.1 quadratic and Section 4.2 logistic test problems.
* `Papers.arxiv_2601_06977.consensusM0`,
  `Papers.arxiv_2601_06977.mem_ker_transpose_consensusM0_iff`,
  `Papers.arxiv_2601_06977.dualInf_zeroSumSet_iff`,
  `Papers.arxiv_2601_06977.dualInf_linearM0_iff`,
  `Papers.arxiv_2601_06977.drsResolventDg`,
  `Papers.arxiv_2601_06977.drsResolventDg_consensusV`,
  `Papers.arxiv_2601_06977.drsInnerMinClosedForm`, `Papers.arxiv_2601_06977.drsInnerMinValue`,
  `Papers.arxiv_2601_06977.drsObjectiveSimplification`,
  `Papers.arxiv_2601_06977.drsUpdateAlgebraicIdentity`,
  `Papers.arxiv_2601_06977.drsRescaling_resourceAllocation_iff`,
  `Papers.arxiv_2601_06977.drsRescaling_consensus_iff`: Appendix A dual formulation, resolvents,
  and rescaling
  equivalence.

## Source correspondence

Read against `applications.tex` and `main.tex`
(`arXiv:2601.06977v2`):

* Distributed resource allocation (`applications.tex:17-42`, ,
  ): `zeroSumSet`, `resourceAllocationProblem`,
  `resourceAllocation_constraint_iff`, `resourceAllocation_feasible_iff`.
* Distributed implementation (`main.tex:177-206`, --
  ): `projZeroSum`,
  `resourceAllocation_xSubproblemObj_eq`, `resourceAllocation_x_update_iff`,
  `resourceAllocation_s_update_apply`, `resourceAllocation_y_update_closed_form`,
  `resourceAllocation_u1_update_apply`, `consensusML_y_update_closed_form`.
* Distributed machine learning (`applications.tex:49-164`, ,
  , , ):
  `consensusMLProblem`, `consensusML_feasible_iff`, `consensusML_isFeasible_iff`.
* Section 4 concrete models (`main.tex:1565-1577`, `1821-1833`): `quadFormPlusShiftConvex`,
  `quadFormPlusShift_add_indBox_isProperConvexEReal`, `quadFormPlusShift_slater_at_zero`,
  `logisticLossConvex`, `mlLogisticObjConvex`, `mlLogisticConstraintConvex`.
* Appendix A DRS derivation (`main.tex:2165-2394`, , ,
  , , , ,
  ): `consensusM0`, `mulVecE_consensusM0`,
  `mem_ker_transpose_consensusM0_iff`, `dualInf_zeroSumSet_iff`, `dualInf_linearM0_iff`,
  `drsResolventDg`, `drsResolventDg_consensusV`, `drsInnerMinClosedForm`, `drsInnerMinValue`,
  `drsObjectiveSimplification`, `drsUpdateAlgebraicIdentity`,
  `drsRescaling_resourceAllocation_iff`, `drsRescaling_consensus_iff`.
-/

public section
noncomputable section

open Filter Set Topology BigOperators
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2601_06977

/-! ### Block Stacking and Basic Euclidean Helpers -/

section BlockHelpers

/-- Pack `p` blocks in `EuclideanSpace ℝ (Fin d)` into `EuclideanSpace ℝ (Fin (p * d))`. -/
def packBlocks {p d : ℕ} (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (p * d)) :=
  WithLp.toLp 2 (fun k : Fin (p * d) ↦
    let idx := finProdFinEquiv.symm k
    x idx.1 idx.2)

@[simp]
theorem packBlocks_apply {p d : ℕ} (x : Fin p → EuclideanSpace ℝ (Fin d))
    (k : Fin (p * d)) :
    packBlocks x k = x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  dsimp only [packBlocks]

/-- Extract the `j`-th `d`-dimensional block from `X : EuclideanSpace ℝ (Fin (p * d))`. -/
def unpackBlock {p d : ℕ} (X : EuclideanSpace ℝ (Fin (p * d))) (j : Fin p) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ X (finProdFinEquiv (j, i)))

@[simp]
theorem unpackBlock_apply {p d : ℕ} (X : EuclideanSpace ℝ (Fin (p * d)))
    (j : Fin p) (i : Fin d) :
    unpackBlock X j i = X (finProdFinEquiv (j, i)) := by
  dsimp only [unpackBlock]

@[simp]
theorem unpackBlock_packBlocks {p d : ℕ} (x : Fin p → EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    unpackBlock (packBlocks x) j = x j := by
  ext i
  simp [unpackBlock_apply, packBlocks_apply]

@[simp]
theorem packBlocks_unpackBlock {p d : ℕ} (X : EuclideanSpace ℝ (Fin (p * d))) :
    packBlocks (unpackBlock X) = X := by
  ext k
  rw [packBlocks_apply, unpackBlock_apply]
  exact congrArg X.ofLp (finProdFinEquiv.apply_symm_apply k)

@[simp]
theorem mulVecE_one {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    mulVecE (1 : Matrix (Fin n) (Fin n) ℝ) y = y := by
  ext i
  simp [mulVecE_apply, Matrix.one_apply]

theorem posPart_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (v : EuclideanSpace ℝ (Fin n)) :
    posPart (c • v) = c • posPart v := by
  ext i
  simp only [posPart_apply, PiLp.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

theorem norm_sq_packBlocks {p d : ℕ} (z : Fin p → EuclideanSpace ℝ (Fin d)) :
    ‖packBlocks z‖ ^ 2 = ∑ j : Fin p, ‖z j‖ ^ 2 := by
  rw [norm_sq_eq_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [packBlocks_apply]

end BlockHelpers

/-! ### Section 1.1.1 & 1.2.1: Distributed Resource Allocation -/

section ResourceAllocation

/-- Zero-sum subspace `𝒴 = {y ∈ ℝ^p : ∑_{j=1}^p y_j = 0}` (`applications.tex:30`). -/
def zeroSumSet (p : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {y | ∑ j : Fin p, y j = 0}

@[simp]
theorem mem_zeroSumSet_iff (p : ℕ) (y : EuclideanSpace ℝ (Fin p)) :
    y ∈ zeroSumSet p ↔ ∑ j : Fin p, y j = 0 := Iff.rfl

theorem zero_mem_zeroSumSet (p : ℕ) :
    (0 : EuclideanSpace ℝ (Fin p)) ∈ zeroSumSet p := by
  simp [mem_zeroSumSet_iff]

theorem convex_zeroSumSet (p : ℕ) : Convex ℝ (zeroSumSet p) := by
  intro y₁ hy₁ y₂ hy₂ a b _ _ _
  simp only [mem_zeroSumSet_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy₁, hy₂]
  ring

/-- The all-ones vector `𝟏 ∈ ℝ^p`. -/
def onesVec (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ))

@[simp]
theorem onesVec_apply (p : ℕ) (j : Fin p) : onesVec p j = 1 := by
  dsimp only [onesVec]

theorem inner_onesVec_eq_sum {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ⟪onesVec p, v⟫ = ∑ j : Fin p, v j := by
  rw [inner_eq_sum]
  simp [onesVec_apply]

/-- Orthogonal projection `v - (1/p) 𝟏 𝟏ᵀ v` onto the zero-sum hyperplane `zeroSumSet p`
(, `main.tex:186`). -/
def projZeroSum {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  v - ((p : ℝ)⁻¹ * ∑ j : Fin p, v j) • onesVec p

@[simp]
theorem projZeroSum_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    projZeroSum v j = v j - (p : ℝ)⁻¹ * ∑ i : Fin p, v i := by
  simp [projZeroSum, onesVec_apply]

theorem projZeroSum_mem {p : ℕ} (hp : 0 < p) (v : EuclideanSpace ℝ (Fin p)) :
    projZeroSum v ∈ zeroSumSet p := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp only [mem_zeroSumSet_iff, projZeroSum_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hp_ne]
  ring

/-- Formulation of the distributed resource allocation problem (,
`applications.tex:27-42`) as an instance of `(P)` with `A = 0`, `B = I`, `C = 0`, `d = 0`. -/
def resourceAllocationProblem {p d : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ) :
    NLConstrainedConvexProblem (p * d) p p 0 where
  f := fun X ↦ ∑ j : Fin p, f j (unpackBlock X j)
  g := indEReal (zeroSumSet p)
  h := fun X ↦ WithLp.toLp 2 (fun j : Fin p ↦ h j (unpackBlock X j))
  A := 0
  B := 1
  C := 0
  d := 0

/-- Exact equivalence between the global coupling constraint `∑_{j=1}^p h_j(x_j) ≤ 0` and the
zero-sum slack splitting `h_j(x_j) ≤ y_j`
(`applications.tex:22`). -/
theorem resourceAllocation_constraint_iff {p d : ℕ}
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin p, h j (x j) ≤ 0) ↔
      ∃ y ∈ zeroSumSet p, ∀ j : Fin p, h j (x j) ≤ y j := by
  constructor
  · intro hsum
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · refine ⟨0, zero_mem_zeroSumSet 0, fun j ↦ Fin.elim0 j⟩
    · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      let slack : ℝ := -((p : ℝ)⁻¹ * ∑ j : Fin p, h j (x j))
      have hslack : 0 ≤ slack := by
        dsimp only [slack]
        have hp_inv : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
        nlinarith
      refine ⟨WithLp.toLp 2 (fun j : Fin p ↦ h j (x j) + slack), ?_, fun j ↦ ?_⟩
      · simp only [mem_zeroSumSet_iff, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [slack]
        field_simp [hp_ne]
        ring
      · change h j (x j) ≤ h j (x j) + slack
        linarith
  · rintro ⟨y, hy, hle⟩
    calc ∑ j : Fin p, h j (x j)
      _ ≤ ∑ j : Fin p, y j := Finset.sum_le_sum fun j _ ↦ hle j
      _ = 0 := hy

/-- Equivalence of feasibility between `\eqref{Resource_allocation}` and
`\eqref{eq:resource_allocation}` (`applications.tex:32-42`). -/
theorem resourceAllocation_feasible_iff {p d : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    ((∑ j : Fin p, h j (x j) ≤ 0) ∧ (∑ j : Fin p, f j (x j)) ≠ ⊤) ↔
      ∃ y : EuclideanSpace ℝ (Fin p),
        IsFeasible (resourceAllocationProblem f h) (packBlocks x) y := by
  constructor
  · rintro ⟨hsum, hf⟩
    obtain ⟨y, hy, hle⟩ := (resourceAllocation_constraint_iff h x).mp hsum
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · intro j
      simpa [resourceAllocationProblem] using hle j
    · simp [resourceAllocationProblem]
    · simpa [resourceAllocationProblem] using hf
    · exact (indEReal_ne_top_iff (zeroSumSet p) y).mpr hy
  · rintro ⟨y, hle, _, hf, hg⟩
    have hy : y ∈ zeroSumSet p := (indEReal_ne_top_iff (zeroSumSet p) y).mp hg
    have hle' : ∀ j : Fin p, h j (x j) ≤ y j := by
      intro j
      simpa [resourceAllocationProblem] using hle j
    refine ⟨(resourceAllocation_constraint_iff h x).mpr ⟨y, hy, hle'⟩, ?_⟩
    simpa [resourceAllocationProblem] using hf

/-- Closed-form server update `y^{k+1} = v - (1/p) 𝟏 𝟏ᵀ v`
(, `main.tex:183-186`) minimizing
`ι_{𝒴}(y) + (β₁ / 2) ‖v - y‖²`. -/
theorem resourceAllocation_y_update_closed_form {p : ℕ} (hp : 0 < p)
    {β₁ : ℝ} (hβ₁ : 0 < β₁) (v : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (fun y ↦ indEReal (zeroSumSet p) y +
      (((β₁ / 2) * ‖v - y‖ ^ 2 : ℝ) : EReal)) Set.univ (projZeroSum v) := by
  intro y _
  change indEReal (zeroSumSet p) (projZeroSum v) +
      (((β₁ / 2) * ‖v - projZeroSum v‖ ^ 2 : ℝ) : EReal) ≤
    indEReal (zeroSumSet p) y + (((β₁ / 2) * ‖v - y‖ ^ 2 : ℝ) : EReal)
  rw [indEReal_of_mem (projZeroSum_mem hp v), zero_add]
  by_cases hy : y ∈ zeroSumSet p
  · rw [indEReal_of_mem hy, zero_add, EReal.coe_le_coe_iff]
    have horth : ⟪v - projZeroSum v, projZeroSum v - y⟫ = 0 := by
      have hdiff : v - projZeroSum v = ((p : ℝ)⁻¹ * ∑ j : Fin p, v j) • onesVec p := by
        simp only [projZeroSum, sub_sub_cancel]
      rw [hdiff, real_inner_smul_left, inner_onesVec_eq_sum]
      have hsum : ∑ j : Fin p, (projZeroSum v - y) j = 0 := by
        simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
        rw [projZeroSum_mem hp v, hy, sub_self]
      rw [hsum, mul_zero]
    have hpyth : ‖v - y‖ ^ 2 = ‖v - projZeroSum v‖ ^ 2 + ‖projZeroSum v - y‖ ^ 2 := by
      have hsplit : v - y = (v - projZeroSum v) + (projZeroSum v - y) := by abel
      rw [hsplit, norm_add_sq_real, horth]
      ring
    nlinarith [sq_nonneg ‖projZeroSum v - y‖]
  · rw [indEReal_of_notMem hy, EReal.top_add_coe]
    exact le_top

theorem resourceAllocationProblem_f_packBlocks {p d : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    (resourceAllocationProblem f h).f (packBlocks x) = ∑ j : Fin p, f j (x j) := by
  simp [resourceAllocationProblem]

theorem resourceAllocationProblem_h_packBlocks {p d : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    (resourceAllocationProblem f h).h (packBlocks x) j = h j (x j) := by
  simp [resourceAllocationProblem]

private theorem sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {φ : ι → EReal}
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) : ∑ i ∈ s, φ i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hφ a (Finset.mem_insert_self a t), ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)⟩

private theorem sum_ereal_ne_top {ι : Type*} (s : Finset ι) {φ : ι → EReal}
    (hφ : ∀ i ∈ s, φ i ≠ ⊤) : ∑ i ∈ s, φ i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top
      (hφ a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

/-- Blockwise separable form of the `x`-subproblem objective for distributed resource
allocation (`\eqref{distributed_implementation_1_x}`, `main.tex:180`). -/
theorem resourceAllocation_xSubproblemObj_eq {p d : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (β₁ β₂ : ℝ) (y u₁ : EuclideanSpace ℝ (Fin p))
    (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    xSubproblemObj (resourceAllocationProblem f h) β₁ β₂ y u₁ 0 (packBlocks x) =
      ∑ j : Fin p,
        (f j (x j) + (((β₁ / 2) * (max (h j (x j) - y j + u₁ j) 0) ^ 2 : ℝ) : EReal)) := by
  let P := resourceAllocationProblem f h
  have hlin : mulVecE P.A (packBlocks x) + mulVecE P.C y - P.d + 0 = 0 := by
    simp [P, resourceAllocationProblem]
  have hnorm : ‖posPart (P.h (packBlocks x) - mulVecE P.B y + u₁)‖ ^ 2 =
      ∑ j : Fin p, (max (h j (x j) - y j + u₁ j) 0) ^ 2 := by
    rw [norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [P, resourceAllocationProblem, posPart_apply]
  have hcoe : ((∑ j : Fin p, (β₁ / 2) * (max (h j (x j) - y j + u₁ j) 0) ^ 2 : ℝ) : EReal) =
      ∑ j : Fin p, (((β₁ / 2) * (max (h j (x j) - y j + u₁ j) 0) ^ 2 : ℝ) : EReal) :=
    map_sum Real.toERealAddHom _ _
  rw [xSubproblemObj_def, hlin, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    resourceAllocationProblem_f_packBlocks, hnorm, Finset.mul_sum, hcoe, ← Finset.sum_add_distrib]

/-- Blockwise decoupling of the `x`-update (`\eqref{distributed_implementation_1_x}`,
`main.tex:180`) for distributed resource allocation. -/
theorem resourceAllocation_x_update_iff {p d : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_bot : ∀ j xj, f j xj ≠ ⊥) (hf_top : ∀ j, ∃ x₀, f j x₀ ≠ ⊤)
    (β₁ β₂ : ℝ) (y u₁ : EuclideanSpace ℝ (Fin p))
    (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    IsMinOn (xSubproblemObj (resourceAllocationProblem f h) β₁ β₂ y u₁ 0) Set.univ
        (packBlocks x) ↔
      ∀ j : Fin p, IsMinOn (fun xj ↦
        f j xj + (((β₁ / 2) * (max (h j xj - y j + u₁ j) 0) ^ 2 : ℝ) : EReal))
        Set.univ (x j) := by
  let g : Fin p → EuclideanSpace ℝ (Fin d) → EReal := fun j xj ↦
    f j xj + (((β₁ / 2) * (max (h j xj - y j + u₁ j) 0) ^ 2 : ℝ) : EReal)
  have hg_bot : ∀ j z, g j z ≠ ⊥ := fun j z ↦
    EReal.add_ne_bot_iff.mpr ⟨hf_bot j z, EReal.coe_ne_bot _⟩
  constructor
  · intro hmin j xj _
    classical
    let x₀ : Fin p → EuclideanSpace ℝ (Fin d) := fun i ↦ Classical.choose (hf_top i)
    have hx₀_top : ∑ i : Fin p, g i (x₀ i) ≠ ⊤ := sum_ereal_ne_top _ fun i _ ↦
      EReal.add_ne_top (Classical.choose_spec (hf_top i)) (EReal.coe_ne_top _)
    have hx_le : ∑ i : Fin p, g i (x i) ≤ ∑ i : Fin p, g i (x₀ i) := by
      have h' : xSubproblemObj (resourceAllocationProblem f h) β₁ β₂ y u₁ 0 (packBlocks x) ≤
          xSubproblemObj (resourceAllocationProblem f h) β₁ β₂ y u₁ 0 (packBlocks x₀) :=
        hmin (Set.mem_univ (packBlocks x₀))
      rwa [resourceAllocation_xSubproblemObj_eq, resourceAllocation_xSubproblemObj_eq] at h'
    have hx_sum_top : ∑ i : Fin p, g i (x i) ≠ ⊤ := fun htop ↦
      hx₀_top (top_le_iff.mp (htop ▸ hx_le))
    have hx_top : ∀ i : Fin p, g i (x i) ≠ ⊤ := fun i htop ↦ by
      have hsplit := (Finset.add_sum_erase Finset.univ (fun k ↦ g k (x k))
        (Finset.mem_univ i)).symm
      rw [hsplit, htop, EReal.top_add_of_ne_bot
        (sum_ereal_ne_bot _ fun k _ ↦ hg_bot k (x k))] at hx_sum_top
      exact hx_sum_top rfl
    let x' : Fin p → EuclideanSpace ℝ (Fin d) := Function.update x j xj
    have hle : ∑ i : Fin p, g i (x i) ≤ ∑ i : Fin p, g i (x' i) := by
      have h' : xSubproblemObj (resourceAllocationProblem f h) β₁ β₂ y u₁ 0 (packBlocks x) ≤
          xSubproblemObj (resourceAllocationProblem f h) β₁ β₂ y u₁ 0 (packBlocks x') :=
        hmin (Set.mem_univ (packBlocks x'))
      rwa [resourceAllocation_xSubproblemObj_eq, resourceAllocation_xSubproblemObj_eq] at h'
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ g i (x i)) (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ g i (x' i)) (Finset.mem_univ j)] at hle
    have hrest_eq : ∑ i ∈ Finset.univ.erase j, g i (x' i) =
        ∑ i ∈ Finset.univ.erase j, g i (x i) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [x',
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    let S : EReal := ∑ i ∈ Finset.univ.erase j, g i (x i)
    have hS_coe : S = (S.toReal : EReal) := (EReal.coe_toReal
      (sum_ereal_ne_top _ fun i _ ↦ hx_top i) (sum_ereal_ne_bot _ fun i _ ↦ hg_bot i (x i))).symm
    rw [hrest_eq, show g j (x' j) = g j xj by simp [x']] at hle
    change g j (x j) + S ≤ g j xj + S at hle
    rw [hS_coe] at hle
    exact (EReal.addLECancellable_coe S.toReal).add_le_add_iff_right.mp hle
  · intro hx X _
    change xSubproblemObj (resourceAllocationProblem f h) β₁ β₂ y u₁ 0 (packBlocks x) ≤
      xSubproblemObj (resourceAllocationProblem f h) β₁ β₂ y u₁ 0 X
    rw [← packBlocks_unpackBlock X, resourceAllocation_xSubproblemObj_eq,
      resourceAllocation_xSubproblemObj_eq]
    exact Finset.sum_le_sum fun j _ ↦ hx j (Set.mem_univ _)

/-- Blockwise `s`-update formula (`\eqref{distributed_implementation_1_s}`, `main.tex:182`) for
distributed resource allocation. -/
theorem resourceAllocation_s_update_apply {p d : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin d))
    (y u₁ : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    let P := resourceAllocationProblem f h
    posPart (-P.h (packBlocks x) + mulVecE P.B y - u₁) j =
      max (-h j (x j) + y j - u₁ j) 0 := by
  simp [resourceAllocationProblem]

/-- Blockwise dual `u₁`-update formula (`\eqref{distributed_implementation_1_u}`, `main.tex:187`)
for distributed resource allocation. -/
theorem resourceAllocation_u1_update_apply {p d : ℕ}
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ₁ : ℝ) (x : Fin p → EuclideanSpace ℝ (Fin d))
    (s y u₁ : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    let P := resourceAllocationProblem f h
    (u₁ + γ₁ • (P.h (packBlocks x) + s - mulVecE P.B y)) j =
      u₁ j + γ₁ * (h j (x j) + s j - y j) := by
  simp [resourceAllocationProblem]

end ResourceAllocation

/-! ### Section 1.1.2: Distributed Machine Learning Consensus Reformulation -/

section ConsensusML

/-- Pack `(y, x₀) ∈ ℝ^p × ℝ^d` into `ỹ = [y; x₀] ∈ ℝ^{p + d}` (`applications.tex:143`). -/
def packConsensusY {p d : ℕ} (y : EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (p + d)) :=
  WithLp.toLp 2 (fun k : Fin (p + d) ↦
    Sum.elim (fun j ↦ y j) (fun i ↦ x₀ i) (finSumFinEquiv.symm k))

theorem packConsensusY_inl {p d : ℕ} (y : EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    packConsensusY y x₀ (finSumFinEquiv (Sum.inl j)) = y j := by
  have h : finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)) = Sum.inl j :=
    Equiv.symm_apply_apply (finSumFinEquiv (m := p) (n := d)) (Sum.inl j)
  dsimp only [packConsensusY]
  rw [h]
  rfl

theorem packConsensusY_inr {p d : ℕ} (y : EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    packConsensusY y x₀ (finSumFinEquiv (Sum.inr i)) = x₀ i := by
  have h : finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)) = Sum.inr i :=
    Equiv.symm_apply_apply (finSumFinEquiv (m := p) (n := d)) (Sum.inr i)
  dsimp only [packConsensusY]
  rw [h]
  rfl

/-- Block matrix `B = [I_p  0_{p × d}]` (`applications.tex:162`). -/
def consensusB (p d : ℕ) : Matrix (Fin p) (Fin (p + d)) ℝ :=
  Matrix.of fun j k ↦
    Sum.elim (fun j' ↦ if j = j' then (1 : ℝ) else 0) (fun _ ↦ 0) (finSumFinEquiv.symm k)

/-- Block matrix `C = [0_{pd × p}  -𝟏_p ⊗ I_d]` (`applications.tex:163`). -/
def consensusC (p d : ℕ) : Matrix (Fin (p * d)) (Fin (p + d)) ℝ :=
  Matrix.of fun r k ↦
    let idx := finProdFinEquiv.symm r
    Sum.elim (fun _ ↦ 0) (fun i ↦ if idx.2 = i then (-1 : ℝ) else 0) (finSumFinEquiv.symm k)

theorem mulVecE_consensusB_packConsensusY {p d : ℕ}
    (y : EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    mulVecE (consensusB p d) (packConsensusY y x₀) = y := by
  ext j
  rw [mulVecE_apply, ← Equiv.sum_comp finSumFinEquiv]
  simp only [consensusB, Matrix.of_apply, Fintype.sum_sum_type, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, packConsensusY_inl, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]

theorem mulVecE_consensusC_packConsensusY {p d : ℕ}
    (y : EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    mulVecE (consensusC p d) (packConsensusY y x₀) = -packBlocks (fun _ : Fin p ↦ x₀) := by
  ext r
  rw [mulVecE_apply, ← Equiv.sum_comp finSumFinEquiv]
  simp only [consensusC, Matrix.of_apply, Fintype.sum_sum_type, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, packConsensusY_inr, ite_mul, zero_mul,
    Finset.sum_const_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    PiLp.neg_apply, packBlocks_apply, neg_one_mul]

private theorem sum_ereal_coe_mul {ι : Type*} {c : ℝ} (hc : 0 < c)
    (s : Finset ι) (g : ι → EReal) :
    ∑ i ∈ s, (c : EReal) * g i = (c : EReal) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]
    cases g a <;> cases ∑ i ∈ t, g i <;>
      simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc,
        ← EReal.coe_add, ← EReal.coe_mul, mul_add]

/-- Consensus reformulation (, `applications.tex:149-163`) of distributed
empirical risk minimization as an instance of `(P)`. -/
def consensusMLProblem {N M d p : ℕ}
    (A_part : Fin p → Finset (Fin N)) (B_part : Fin p → Finset (Fin M))
    (f_sample : EuclideanSpace ℝ (Fin d) → Fin N → EReal)
    (h_sample : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (r : ℝ) :
    NLConstrainedConvexProblem (p * d) (p + d) p (p * d) where
  f := fun X ↦ ∑ j : Fin p, (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ i ∈ A_part j, f_sample (unpackBlock X j) i
  g := fun yt ↦ indEReal (zeroSumSet p)
    (WithLp.toLp 2 (fun j : Fin p ↦ yt (finSumFinEquiv (Sum.inl j))))
  h := fun X ↦ WithLp.toLp 2 (fun j : Fin p ↦
    (M : ℝ)⁻¹ * ∑ i ∈ B_part j, h_sample (unpackBlock X j) i - r / (p : ℝ))
  A := 1
  B := consensusB p d
  C := consensusC p d
  d := 0

/-- Exact equivalence between the global constrained empirical risk minimization feasibility
`\eqref{eq:ml_base}` and the distributed local-copy consensus + zero-sum slack feasibility
`\eqref{eq:consensus}` (`applications.tex:49-160`), together with equality of objectives. -/
theorem consensusML_feasible_iff {N M d p : ℕ} (hp : 0 < p) (hN : 0 < N)
    (A_part : Fin p → Finset (Fin N))
    (hA_disj : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → Disjoint (A_part j₁) (A_part j₂))
    (hA_cover : Finset.univ.biUnion A_part = Finset.univ)
    (B_part : Fin p → Finset (Fin M))
    (hB_disj : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → Disjoint (B_part j₁) (B_part j₂))
    (hB_cover : Finset.univ.biUnion B_part = Finset.univ)
    (f_sample : EuclideanSpace ℝ (Fin d) → Fin N → EReal)
    (h_sample : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (r : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let f_loc : Fin p → EuclideanSpace ℝ (Fin d) → EReal :=
      fun j xj ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ i ∈ A_part j, f_sample xj i
    let h_loc : Fin p → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun j xj ↦ (M : ℝ)⁻¹ * ∑ i ∈ B_part j, h_sample xj i - r / (p : ℝ)
    ((M : ℝ)⁻¹ * ∑ i : Fin M, h_sample x₀ i ≤ r ↔
      ∃ (x : Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin p)),
        (∀ j : Fin p, x j = x₀) ∧ (∑ j : Fin p, y j = 0) ∧
          (∀ j : Fin p, h_loc j (x j) ≤ y j)) ∧
    (∀ x : Fin p → EuclideanSpace ℝ (Fin d), (∀ j : Fin p, x j = x₀) →
      ∑ j : Fin p, f_loc j (x j) =
        (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ i : Fin N, f_sample x₀ i) := by
  intro f_loc h_loc
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have h_sum_eq : ∑ j : Fin p, h_loc j x₀ = (M : ℝ)⁻¹ * ∑ i : Fin M, h_sample x₀ i - r := by
    dsimp only [h_loc]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hB_sum : ∑ j : Fin p, ∑ i ∈ B_part j, h_sample x₀ i = ∑ i : Fin M, h_sample x₀ i := by
      rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ hB_disj j₁ j₂ hne), hB_cover]
    rw [hB_sum]
    field_simp [hp_ne]
  refine ⟨?_, ?_⟩
  · constructor
    · intro hglob
      have hsum_le : ∑ j : Fin p, h_loc j x₀ ≤ 0 := by linarith
      obtain ⟨y, hy, hle⟩ := (resourceAllocation_constraint_iff h_loc (fun _ ↦ x₀)).mp hsum_le
      exact ⟨fun _ ↦ x₀, y, fun _ ↦ rfl, hy, hle⟩
    · rintro ⟨x, y, hx, hy, hle⟩
      have hsum_le : ∑ j : Fin p, h_loc j x₀ ≤ 0 := by
        refine (resourceAllocation_constraint_iff h_loc (fun _ ↦ x₀)).mpr ⟨y, hy, fun j ↦ ?_⟩
        rw [← hx j]
        exact hle j
      linarith
  · intro x hx
    dsimp only [f_loc]
    have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin p)),
        (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ i ∈ A_part j, f_sample (x j) i =
          (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ i ∈ A_part j, f_sample x₀ i := by
      intro j _
      rw [hx j]
    have hN_inv : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
    rw [Finset.sum_congr rfl hcongr,
      sum_ereal_coe_mul hN_inv Finset.univ (fun j ↦ ∑ i ∈ A_part j, f_sample x₀ i)]
    congr 1
    rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ hA_disj j₁ j₂ hne), hA_cover]

/-- Equivalence between the consensus constraints `\eqref{eq:consensus}` and `IsFeasible`
for `consensusMLProblem` (`applications.tex:156-163`). -/
theorem consensusML_isFeasible_iff {N M d p : ℕ}
    (A_part : Fin p → Finset (Fin N)) (B_part : Fin p → Finset (Fin M))
    (f_sample : EuclideanSpace ℝ (Fin d) → Fin N → EReal)
    (h_sample : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (r : ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsFeasible (consensusMLProblem A_part B_part f_sample h_sample r)
      (packBlocks x) (packConsensusY y x₀) ↔
      (∀ j : Fin p,
        (M : ℝ)⁻¹ * ∑ i ∈ B_part j, h_sample (x j) i - r / (p : ℝ) ≤ y j) ∧
      (∀ j : Fin p, x j = x₀) ∧
      (∑ j : Fin p, (((N : ℝ)⁻¹ : ℝ) : EReal) * ∑ i ∈ A_part j, f_sample (x j) i) ≠ ⊤ ∧
      y ∈ zeroSumSet p := by
  let P := consensusMLProblem A_part B_part f_sample h_sample r
  have hB : mulVecE P.B (packConsensusY y x₀) = y :=
    mulVecE_consensusB_packConsensusY y x₀
  have hAC : mulVecE P.A (packBlocks x) + mulVecE P.C (packConsensusY y x₀) = 0 ↔
      ∀ j : Fin p, x j = x₀ := by
    have h1 : mulVecE P.A (packBlocks x) = packBlocks x := mulVecE_one (packBlocks x)
    have h2 : mulVecE P.C (packConsensusY y x₀) = -packBlocks (fun _ : Fin p ↦ x₀) :=
      mulVecE_consensusC_packConsensusY y x₀
    rw [h1, h2, ← sub_eq_add_neg, sub_eq_zero]
    constructor
    · intro heq j
      simpa using congrArg (fun X ↦ unpackBlock X j) heq
    · intro hforall
      ext k
      simp [packBlocks_apply, hforall _]
  have hg : P.g (packConsensusY y x₀) ≠ ⊤ ↔ y ∈ zeroSumSet p := by
    have hy_unpack : WithLp.toLp 2 (fun j : Fin p ↦
        packConsensusY y x₀ (finSumFinEquiv (Sum.inl j))) = y := by
      ext j; exact packConsensusY_inl y x₀ j
    simp only [P, consensusMLProblem, hy_unpack, indEReal_ne_top_iff]
  change VecLe (P.h (packBlocks x)) (mulVecE P.B (packConsensusY y x₀)) ∧
      mulVecE P.A (packBlocks x) + mulVecE P.C (packConsensusY y x₀) = P.d ∧
      P.f (packBlocks x) ≠ ⊤ ∧ P.g (packConsensusY y x₀) ≠ ⊤ ↔ _
  have hd : P.d = 0 := rfl
  rw [hB, hd, hAC, hg]
  simp only [P, consensusMLProblem, unpackBlock_packBlocks, vecLe_iff]

private theorem consensusMLProblem_g_packConsensusY {N M d p : ℕ}
    (A_part : Fin p → Finset (Fin N)) (B_part : Fin p → Finset (Fin M))
    (f_sample : EuclideanSpace ℝ (Fin d) → Fin N → EReal)
    (h_sample : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (consensusMLProblem A_part B_part f_sample h_sample r).g (packConsensusY y x₀) =
      indEReal (zeroSumSet p) y := by
  have h_inl : WithLp.toLp 2 (fun j : Fin p ↦
      packConsensusY y x₀ (finSumFinEquiv (Sum.inl j))) = y := by
    ext j; exact packConsensusY_inl y x₀ j
  simp only [consensusMLProblem, h_inl]

theorem packConsensusY_unpack {p d : ℕ} (yt : EuclideanSpace ℝ (Fin (p + d))) :
    packConsensusY (WithLp.toLp 2 (fun j : Fin p ↦ yt (finSumFinEquiv (Sum.inl j))))
      (WithLp.toLp 2 (fun i : Fin d ↦ yt (finSumFinEquiv (Sum.inr i)))) = yt := by
  ext k; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  cases s with | inl j => exact packConsensusY_inl _ _ j | inr i => exact packConsensusY_inr _ _ i

theorem consensusMLProblem_h_packBlocks {N M d p : ℕ}
    (A_part : Fin p → Finset (Fin N)) (B_part : Fin p → Finset (Fin M))
    (f_sample : EuclideanSpace ℝ (Fin d) → Fin N → EReal)
    (h_sample : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (r : ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    (consensusMLProblem A_part B_part f_sample h_sample r).h (packBlocks x) =
      WithLp.toLp 2 (fun j : Fin p ↦
        (M : ℝ)⁻¹ * ∑ i ∈ B_part j, h_sample (x j) i - r / (p : ℝ)) := by
  simp [consensusMLProblem]

/-- Closed-form server update `(yOpt, x₀Opt)` for the consensus machine learning `y`-subproblem
(`main.tex:206`): zero-sum projection for the slack `y` and worker averaging for `x₀`. -/
theorem consensusML_y_update_closed_form {N M d p : ℕ} (hp : 0 < p)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (A_part : Fin p → Finset (Fin N)) (B_part : Fin p → Finset (Fin M))
    (f_sample : EuclideanSpace ℝ (Fin d) → Fin N → EReal)
    (h_sample : EuclideanSpace ℝ (Fin d) → Fin M → ℝ) (r : ℝ)
    (x : Fin p → EuclideanSpace ℝ (Fin d))
    (s u₁ : EuclideanSpace ℝ (Fin p)) (u₂ : EuclideanSpace ℝ (Fin (p * d))) :
    let P := consensusMLProblem A_part B_part f_sample h_sample r
    let v₁ : EuclideanSpace ℝ (Fin p) := P.h (packBlocks x) + s + u₁
    let v₂ : Fin p → EuclideanSpace ℝ (Fin d) := fun j ↦ x j + unpackBlock u₂ j
    let yOpt := projZeroSum v₁
    let x₀Opt : EuclideanSpace ℝ (Fin d) := (p : ℝ)⁻¹ • ∑ j : Fin p, v₂ j
    IsMinOn (ySubproblemObj P β₁ β₂ (packBlocks x) s u₁ u₂) Set.univ
      (packConsensusY yOpt x₀Opt) := by
  intro P v₁ v₂ yOpt x₀Opt yt _
  let y : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun j : Fin p ↦ yt (finSumFinEquiv (Sum.inl j)))
  let x₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ yt (finSumFinEquiv (Sum.inr i)))
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hB_eq : ∀ y' x₀',
      P.h (packBlocks x) + s - mulVecE P.B (packConsensusY y' x₀') + u₁ = v₁ - y' := fun y' x₀' ↦ by
    rw [show P.B = consensusB p d from rfl, mulVecE_consensusB_packConsensusY]
    dsimp only [v₁]; abel
  have hC_eq : ∀ y' x₀',
      mulVecE P.A (packBlocks x) + mulVecE P.C (packConsensusY y' x₀') - P.d + u₂ =
        packBlocks (fun j ↦ v₂ j - x₀') := fun y' x₀' ↦ by
    rw [show P.A = 1 from rfl, mulVecE_one, show P.C = consensusC p d from rfl,
      mulVecE_consensusC_packConsensusY, show P.d = 0 from rfl]
    ext k
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply, packBlocks_apply,
      unpackBlock_apply, v₂, finProdFinEquiv.apply_symm_apply]
    ring
  change ySubproblemObj P β₁ β₂ (packBlocks x) s u₁ u₂ (packConsensusY yOpt x₀Opt) ≤
    ySubproblemObj P β₁ β₂ (packBlocks x) s u₁ u₂ yt
  rw [← packConsensusY_unpack yt, ySubproblemObj_def, ySubproblemObj_def,
    consensusMLProblem_g_packConsensusY, consensusMLProblem_g_packConsensusY,
    indEReal_of_mem (projZeroSum_mem hp v₁), zero_add, hB_eq, hB_eq, hC_eq, hC_eq,
    norm_sq_packBlocks, norm_sq_packBlocks]
  by_cases hy : y ∈ zeroSumSet p
  · rw [indEReal_of_mem hy, zero_add, EReal.coe_le_coe_iff]
    have hy_opt : (β₁ / 2) * ‖v₁ - yOpt‖ ^ 2 ≤ (β₁ / 2) * ‖v₁ - y‖ ^ 2 := by
      have hmin := resourceAllocation_y_update_closed_form hp hβ₁ v₁ (Set.mem_univ y)
      change indEReal (zeroSumSet p) yOpt + (((β₁ / 2) * ‖v₁ - yOpt‖ ^ 2 : ℝ) : EReal) ≤
        indEReal (zeroSumSet p) y + (((β₁ / 2) * ‖v₁ - y‖ ^ 2 : ℝ) : EReal) at hmin
      rwa [indEReal_of_mem (projZeroSum_mem hp v₁), indEReal_of_mem hy, zero_add, zero_add,
        EReal.coe_le_coe_iff] at hmin
    have hx_orth : ∑ j : Fin p, ⟪v₂ j - x₀Opt, x₀Opt - x₀⟫ = 0 := by
      rw [← sum_inner]
      have hsum : ∑ j : Fin p, (v₂ j - x₀Opt) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [x₀Opt]
        rw [← Nat.cast_smul_eq_nsmul ℝ p, smul_smul, mul_inv_cancel₀ hp_ne, one_smul, sub_self]
      rw [hsum, inner_zero_left]
    have hx_sum : ∑ j : Fin p, ‖v₂ j - x₀‖ ^ 2 =
        ∑ j : Fin p, ‖v₂ j - x₀Opt‖ ^ 2 + (p : ℝ) * ‖x₀Opt - x₀‖ ^ 2 := by
      have hpt : ∀ j : Fin p, ‖v₂ j - x₀‖ ^ 2 =
          ‖v₂ j - x₀Opt‖ ^ 2 + 2 * ⟪v₂ j - x₀Opt, x₀Opt - x₀⟫ + ‖x₀Opt - x₀‖ ^ 2 := fun j ↦ by
        rw [show v₂ j - x₀ = (v₂ j - x₀Opt) + (x₀Opt - x₀) by abel, norm_add_sq_real]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hx_orth, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hx_le : (β₂ / 2) * ∑ j : Fin p, ‖v₂ j - x₀Opt‖ ^ 2 ≤
        (β₂ / 2) * ∑ j : Fin p, ‖v₂ j - x₀‖ ^ 2 := by
      rw [hx_sum]; nlinarith [mul_nonneg (Nat.cast_nonneg p) (sq_nonneg ‖x₀Opt - x₀‖)]
    linarith
  · rw [indEReal_of_notMem hy, EReal.top_add_coe]; exact le_top

end ConsensusML

/-! ### Section 4: Convexity and Slater Feasibility of Concrete Models -/

section ConcreteModels

/-- Quadratic objective/constraint function `(1/2) xᵀ (Rᵀ R + μ I) x + bᵀ x + c`
(`main.tex:1567-1575`). -/
def quadFormPlusShift {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ⟪x, mulVecE (Rᵀ * R + μ • 1) x⟫ + ⟪b, x⟫ + c

/-- Decomposition `xᵀ (Rᵀ R + μ I) x = ‖R x‖² + μ ‖x‖²`. -/
theorem inner_quadForm_eq {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, mulVecE (Rᵀ * R + μ • 1) x⟫ = ‖mulVecE R x‖ ^ 2 + μ * ‖x‖ ^ 2 := by
  have hmul : mulVecE (Rᵀ * R + μ • 1) x = mulVecE Rᵀ (mulVecE R x) + μ • x := by
    ext i
    simp only [mulVecE_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · simp
  rw [hmul, inner_add_right, ← inner_mulVecE_eq_inner_transpose, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private theorem convexOn_univ_norm_sq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have ha2 : a * ‖u‖ ^ 2 - (a * ‖u‖) ^ 2 = a * (1 - a) * ‖u‖ ^ 2 := by ring
    have hb2 : b * ‖v‖ ^ 2 - (b * ‖v‖) ^ 2 = b * (1 - b) * ‖v‖ ^ 2 := by ring
    have h1a : 1 - a = b := by linarith
    have h1b : 1 - b = a := by linarith
    rw [h1a] at ha2
    rw [h1b] at hb2
    linarith
  have hnonneg : 0 ≤ a * b * ‖u - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private theorem convexOn_univ_norm_sq_mulVecE {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖mulVecE R x‖ ^ 2) := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := mulVecE R
      map_add' := mulVecE_add R
      map_smul' := mulVecE_smul R }
  exact convexOn_univ_norm_sq_inner.comp_linearMap L

/-- Convexity of the Section 4.1 quadratic model `(1/2) xᵀ (Rᵀ R + μ I) x + bᵀ x + c` for `μ ≥ 0`
(`main.tex:1567-1575`). -/
theorem quadFormPlusShiftConvex {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (b : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ConvexOn ℝ Set.univ (quadFormPlusShift R μ b c) := by
  have h_eq : quadFormPlusShift R μ b c =
      fun x ↦ ((1 / 2 : ℝ) * ‖mulVecE R x‖ ^ 2 + (1 / 2 * μ) * ‖x‖ ^ 2) +
        (⟪b, x⟫ + c) := by
    ext x
    simp only [quadFormPlusShift, inner_quadForm_eq]
    ring
  rw [h_eq]
  have h1 : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖mulVecE R x‖ ^ 2) := by
    simpa [smul_eq_mul] using (convexOn_univ_norm_sq_mulVecE R).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 * μ) * ‖x‖ ^ 2) := by
    simpa [smul_eq_mul] using convexOn_univ_norm_sq_inner.smul (by linarith : (0 : ℝ) ≤ 1 / 2 * μ)
  have hlin : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪b, x⟫) :=
    (innerSL ℝ b).toLinearMap.convexOn convex_univ
  have h3 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪b, x⟫ + c) :=
    hlin.add_const c
  exact (h1.add h2).add h3

/-- Box constraint set `[l, u]^d` (`main.tex:1577`). -/
def boxSet {d : ℕ} (l u : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, l ≤ x i ∧ x i ≤ u}

theorem zero_mem_boxSet {d : ℕ} {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ boxSet l u :=
  fun _ ↦ ⟨hl, hu⟩

theorem convex_boxSet {d : ℕ} (l u : ℝ) : Convex ℝ (boxSet (d := d) l u) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · calc l = (a + b) * l := by rw [hab, one_mul]
      _ = a * l + b * l := by ring
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha) (mul_le_mul_of_nonneg_left (hy i).1 hb)
  · calc a * x i + b * y i ≤ a * u + b * u :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = (a + b) * u := by ring
      _ = u := by rw [hab, one_mul]

/-- Properness and convexity of the Section 4.1 local objective `f_j + ι_{[l, u]^d}` when `μ ≥ 0`
and `l ≤ 0 ≤ u` (`main.tex:1567`, `1577`). -/
theorem quadFormPlusShift_add_indBox_isProperConvexEReal {d : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (b : EuclideanSpace ℝ (Fin d)) {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u) :
    IsProperConvexEReal (fun x : EuclideanSpace ℝ (Fin d) ↦
      (quadFormPlusShift R μ b 0 x : EReal) + indEReal (boxSet l u) x) := by
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · dsimp only
    by_cases hx : x ∈ boxSet l u
    · rw [indEReal_of_mem hx, add_zero]
      exact EReal.coe_ne_bot _
    · rw [indEReal_of_notMem hx, EReal.coe_add_top]
      simp
  · refine ⟨0, ?_⟩
    dsimp only
    rw [indEReal_of_mem (zero_mem_boxSet hl hu), add_zero]
    exact EReal.coe_ne_top _
  · intro p hp q hq a b' ha hb' hab
    dsimp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp hq ⊢
    have hpS : p.1 ∈ boxSet l u := by
      by_contra hnot
      rw [indEReal_of_notMem hnot, EReal.coe_add_top] at hp
      exact absurd hp (not_le.mpr (EReal.coe_lt_top _))
    have hqS : q.1 ∈ boxSet l u := by
      by_contra hnot
      rw [indEReal_of_notMem hnot, EReal.coe_add_top] at hq
      exact absurd hq (not_le.mpr (EReal.coe_lt_top _))
    rw [indEReal_of_mem hpS, add_zero, EReal.coe_le_coe_iff] at hp
    rw [indEReal_of_mem hqS, add_zero, EReal.coe_le_coe_iff] at hq
    have hcombS : a • p.1 + b' • q.1 ∈ boxSet l u := convex_boxSet l u hpS hqS ha hb' hab
    change ((quadFormPlusShift R μ b 0 (a • p.1 + b' • q.1) : EReal) +
      indEReal (boxSet l u) (a • p.1 + b' • q.1)) ≤ ((a * p.2 + b' * q.2 : ℝ) : EReal)
    rw [indEReal_of_mem hcombS, add_zero, EReal.coe_le_coe_iff]
    have hconv := (quadFormPlusShiftConvex R hμ b 0).2 (Set.mem_univ p.1) (Set.mem_univ q.1)
      ha hb' hab
    simp only [smul_eq_mul] at hconv
    linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb']

/-- Slater feasibility at the origin `x = 0` for the Section 4.1 quadratic model when `c < 0` and
`l ≤ 0 ≤ u` (`main.tex:1574-1577`). -/
theorem quadFormPlusShift_slater_at_zero {d : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) (b : EuclideanSpace ℝ (Fin d))
    {c l u : ℝ} (hc : c < 0) (hl : l ≤ 0) (hu : 0 ≤ u) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ boxSet l u ∧
      quadFormPlusShift R μ b c 0 < 0 := by
  refine ⟨zero_mem_boxSet hl hu, ?_⟩
  simp [quadFormPlusShift, hc]

/-- Scalar logistic loss `t ↦ log(1 + exp t)` (`main.tex:1823-1827`). -/
def logisticLoss (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp t)

private theorem hasDerivAt_logisticLoss (t : ℝ) :
    HasDerivAt logisticLoss (Real.exp t / (1 + Real.exp t)) t := by
  have hpos : 1 + Real.exp t ≠ 0 := by linarith [Real.exp_pos t]
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  exact h1.log hpos

private theorem hasDerivAt_deriv_logisticLoss (t : ℝ) :
    HasDerivAt (deriv logisticLoss) (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have hderiv_eq : deriv logisticLoss = fun s : ℝ ↦ Real.exp s / (1 + Real.exp s) := by
    ext s
    exact (hasDerivAt_logisticLoss s).deriv
  rw [hderiv_eq]
  have hpos : 1 + Real.exp t ≠ 0 := by linarith [Real.exp_pos t]
  have hnum : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
    simpa using hnum.const_add 1
  have hdiv := hnum.div hden hpos
  convert hdiv using 1
  ring

/-- Convexity of the scalar logistic loss `t ↦ log(1 + exp t)` via nonnegativity of its second
derivative `exp t / (1 + exp t)² ≥ 0`. -/
theorem logisticLossConvex : ConvexOn ℝ Set.univ logisticLoss := by
  have hdiff1 : Differentiable ℝ logisticLoss :=
    fun t ↦ (hasDerivAt_logisticLoss t).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv logisticLoss) :=
    fun t ↦ (hasDerivAt_deriv_logisticLoss t).differentiableAt
  refine convexOn_of_deriv2_nonneg convex_univ hdiff1.continuous.continuousOn
    hdiff1.differentiableOn hdiff2.differentiableOn ?_
  intro t _
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [(hasDerivAt_deriv_logisticLoss t).deriv]
  exact div_nonneg (Real.exp_pos t).le (sq_nonneg _)

/-- Section 4.2 local `ℓ₂`-regularized logistic objective (`main.tex:1822-1824`). -/
def mlLogisticObj {N d p : ℕ} (A_j : Finset (Fin N))
    (ξ₁ : Fin N → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ A_j, logisticLoss (-⟪ξ₁ i, x⟫) +
    (c / (2 * (p : ℝ))) * ‖x‖ ^ 2

/-- Section 4.2 local logistic constraint function (`main.tex:1826-1827`). -/
def mlLogisticConstraint {M d p : ℕ} (B_j : Finset (Fin M))
    (ξ₂ : Fin M → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i ∈ B_j, logisticLoss ⟪ξ₂ i, x⟫ - r / (p : ℝ)

private theorem convexOn_sum_logisticLoss {ι d : ℕ} (s : Finset (Fin ι))
    (L : Fin ι → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, logisticLoss (L i x)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (convexOn_const (0 : ℝ) convex_univ)
  | @insert a t ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a t, logisticLoss (L i x)) =
        (fun x ↦ logisticLoss (L a x)) + (fun x ↦ ∑ i ∈ t, logisticLoss (L i x)) := by
      ext x; simp [Finset.sum_insert ha]
    rw [h_eq]
    exact (logisticLossConvex.comp_linearMap (L a)).add ih

/-- Convexity of the Section 4.2 local `ℓ₂`-regularized logistic objective `f_j` for `c ≥ 0`
(`main.tex:1822-1824`). -/
theorem mlLogisticObjConvex {N d p : ℕ} (A_j : Finset (Fin N))
    (ξ₁ : Fin N → EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (mlLogisticObj (p := p) A_j ξ₁ c) := by
  have hloss : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (N : ℝ)⁻¹ * ∑ i ∈ A_j, logisticLoss (-⟪ξ₁ i, x⟫)) := by
    simpa [smul_eq_mul] using
      (convexOn_sum_logisticLoss A_j (fun i ↦ -(innerSL ℝ (ξ₁ i)).toLinearMap)).smul
        (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hreg : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (c / (2 * (p : ℝ))) * ‖x‖ ^ 2) := by
    have hcoeff : 0 ≤ c / (2 * (p : ℝ)) :=
      div_nonneg hc (mul_nonneg (by norm_num) (Nat.cast_nonneg p))
    simpa [smul_eq_mul] using convexOn_univ_norm_sq_inner.smul hcoeff
  exact hloss.add hreg

/-- Convexity of the Section 4.2 local logistic constraint function `h_j`
(`main.tex:1826-1827`). -/
theorem mlLogisticConstraintConvex {M d p : ℕ} (B_j : Finset (Fin M))
    (ξ₂ : Fin M → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ConvexOn ℝ Set.univ (mlLogisticConstraint (p := p) B_j ξ₂ r) := by
  have hloss : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (M : ℝ)⁻¹ * ∑ i ∈ B_j, logisticLoss ⟪ξ₂ i, x⟫) := by
    simpa [smul_eq_mul] using
      (convexOn_sum_logisticLoss B_j (fun i ↦ (innerSL ℝ (ξ₂ i)).toLinearMap)).smul
        (inv_nonneg.mpr (Nat.cast_nonneg M))
  have hshift := hloss.add_const (-(r / (p : ℝ)))
  convert hshift using 1
  ext x
  simp [mlLogisticConstraint, sub_eq_add_neg]

end ConcreteModels

/-! ### Appendix A: DRS Dual Derivation and Rescaling Equivalence -/

section AppendixADRS

/-- Constant-vector subspace `𝒰 = {u ∈ ℝ^p : u = α 𝟏, α ∈ ℝ}` (`main.tex:2214`). -/
def constSubspace (p : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {u | ∃ α : ℝ, ∀ j : Fin p, u j = α}

/-- Orthogonal projection `(1/p) 𝟏 𝟏ᵀ w_u` onto `constSubspace p` (,
`main.tex:2263`). -/
def projZeroMean {p : ℕ} (w_u : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ((p : ℝ)⁻¹ * ∑ j : Fin p, w_u j) • onesVec p

@[simp]
theorem projZeroMean_apply {p : ℕ} (w_u : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    projZeroMean w_u j = (p : ℝ)⁻¹ * ∑ i : Fin p, w_u i := by
  simp [projZeroMean, onesVec_apply]

theorem projZeroMean_mem {p : ℕ} (w_u : EuclideanSpace ℝ (Fin p)) :
    projZeroMean w_u ∈ constSubspace p :=
  ⟨(p : ℝ)⁻¹ * ∑ i : Fin p, w_u i, fun _ ↦ projZeroMean_apply w_u _⟩

/-- Closed-form resolvent `J_{β ∂ d_g}` on the `u`-block (, `main.tex:2261-2264`):
`u = (1/p) 𝟏 𝟏ᵀ w_u` minimizes `(1 / (2β)) ‖u - w_u‖²` over `constSubspace p`. -/
theorem drsResolventDg {p : ℕ} (hp : 0 < p) {β : ℝ} (hβ : 0 < β)
    (w_u : EuclideanSpace ℝ (Fin p)) :
    IsMinOn (fun u ↦ (1 / (2 * β)) * ‖u - w_u‖ ^ 2)
      (constSubspace p) (projZeroMean w_u) := by
  rintro u ⟨α, hu⟩
  change (1 / (2 * β)) * ‖projZeroMean w_u - w_u‖ ^ 2 ≤ (1 / (2 * β)) * ‖u - w_u‖ ^ 2
  have horth : ⟪projZeroMean w_u - w_u, u - projZeroMean w_u⟫ = 0 := by
    have hdiff : u - projZeroMean w_u =
        (α - (p : ℝ)⁻¹ * ∑ j : Fin p, w_u j) • onesVec p := by
      ext j
      simp [hu j, projZeroMean_apply, onesVec_apply]
    have hres : projZeroMean w_u - w_u = -projZeroSum w_u := by
      simp only [projZeroSum, projZeroMean]
      abel
    rw [hdiff, hres, real_inner_smul_right, inner_neg_left, real_inner_comm,
      inner_onesVec_eq_sum, projZeroSum_mem hp w_u]
    ring
  have hpyth : ‖u - w_u‖ ^ 2 =
      ‖projZeroMean w_u - w_u‖ ^ 2 + ‖u - projZeroMean w_u‖ ^ 2 := by
    have hsplit : u - w_u = (projZeroMean w_u - w_u) + (u - projZeroMean w_u) := by abel
    rw [hsplit, norm_add_sq_real, horth]
    ring
  have hcoeff : 0 ≤ 1 / (2 * β) := by positivity
  nlinarith [sq_nonneg ‖u - projZeroMean w_u‖]

private theorem piLp_sum_apply {ι : Type*} {d : ℕ} (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ j ∈ s, v j) i = ∑ j ∈ s, v j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-- Consensus linear operator `M₀ = -(𝟏_p ⊗ I_d)` (`main.tex:2176`). -/
def consensusM0 (p d : ℕ) : Matrix (Fin (p * d)) (Fin d) ℝ :=
  Matrix.of fun r i ↦ if (finProdFinEquiv.symm r).2 = i then (-1 : ℝ) else 0

theorem mulVecE_consensusM0 {p d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    mulVecE (consensusM0 p d) x₀ = -packBlocks (fun _ : Fin p ↦ x₀) := by
  ext r
  simp only [mulVecE_apply, consensusM0, Matrix.of_apply, ite_mul, neg_one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.neg_apply, packBlocks_apply]

theorem mulVecE_transpose_consensusM0 {p d : ℕ} (v : EuclideanSpace ℝ (Fin (p * d))) :
    mulVecE (consensusM0 p d)ᵀ v = -∑ j : Fin p, unpackBlock v j := by
  ext i
  rw [mulVecE_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
    PiLp.neg_apply, piLp_sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [consensusM0, Matrix.transpose_apply, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
    ite_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    unpackBlock_apply]

theorem mem_ker_transpose_consensusM0_iff {p d : ℕ} (v : EuclideanSpace ℝ (Fin (p * d))) :
    mulVecE (consensusM0 p d)ᵀ v = 0 ↔ ∑ j : Fin p, unpackBlock v j = 0 := by
  rw [mulVecE_transpose_consensusM0, neg_eq_zero]

/-- Unboundedness below of `ι_𝒴(y) - ⟨u, y⟩` when `u ∉ constSubspace p` (`main.tex:2192-2197`). -/
theorem dualInf_zeroSumSet_unbounded {p : ℕ} {u : EuclideanSpace ℝ (Fin p)}
    (hu : u ∉ constSubspace p) (R : ℝ) :
    ∃ y ∈ zeroSumSet p, -⟪u, y⟫ < R := by
  have hp : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := Nat.eq_zero_of_not_pos hp0
    subst hpz; exact hu ⟨0, fun j ↦ Fin.elim0 j⟩
  have hproj_ne : projZeroSum u ≠ 0 := fun h0 ↦
    hu ⟨(p : ℝ)⁻¹ * ∑ i : Fin p, u i, fun j ↦ by
      have hj : projZeroSum u j = 0 := by rw [h0]; rfl
      rwa [projZeroSum_apply, sub_eq_zero] at hj⟩
  have hnorm_pos : 0 < ‖projZeroSum u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hproj_ne)
  let t : ℝ := (|R| + 1) / ‖projZeroSum u‖ ^ 2
  refine ⟨t • projZeroSum u, ?_, ?_⟩
  · rw [mem_zeroSumSet_iff]
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show (∑ i : Fin p, projZeroSum u i) = 0 from projZeroSum_mem hp u, mul_zero]
  · have hdecomp : u = projZeroSum u + ((p : ℝ)⁻¹ * ∑ j : Fin p, u j) • onesVec p := by
      simp only [projZeroSum, sub_add_cancel]
    have horth : ⟪((p : ℝ)⁻¹ * ∑ j : Fin p, u j) • onesVec p, projZeroSum u⟫ = 0 := by
      rw [real_inner_smul_left, inner_onesVec_eq_sum, projZeroSum_mem hp u, mul_zero]
    have hinner : ⟪u, projZeroSum u⟫ = ‖projZeroSum u‖ ^ 2 := by
      calc ⟪u, projZeroSum u⟫
        _ = ⟪projZeroSum u + ((p : ℝ)⁻¹ * ∑ j : Fin p, u j) • onesVec p, projZeroSum u⟫ := by
            rw [← hdecomp]
        _ = ⟪projZeroSum u, projZeroSum u⟫ +
              ⟪((p : ℝ)⁻¹ * ∑ j : Fin p, u j) • onesVec p, projZeroSum u⟫ :=
            inner_add_left _ _ _
        _ = ‖projZeroSum u‖ ^ 2 := by rw [horth, add_zero, real_inner_self_eq_norm_sq]
    rw [real_inner_smul_right, hinner,
      show -(t * ‖projZeroSum u‖ ^ 2) = -(|R| + 1) by dsimp only [t]; field_simp [hnorm_pos.ne']]
    linarith [neg_abs_le R]

/-- Nonnegativity of `-⟨u, y⟩` on `zeroSumSet p` iff `u ∈ constSubspace p`
(`main.tex:2192-2197`). -/
theorem dualInf_zeroSumSet_iff {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    (∀ y ∈ zeroSumSet p, 0 ≤ -⟪u, y⟫) ↔ u ∈ constSubspace p := by
  constructor
  · intro h; by_contra hu
    obtain ⟨y, hy, hlt⟩ := dualInf_zeroSumSet_unbounded hu 0
    exact absurd (h y hy) (not_le.mpr hlt)
  · rintro ⟨α, hu⟩ y hy
    have h_u : u = α • onesVec p := by ext j; simp [hu j, onesVec_apply]
    rw [h_u, real_inner_smul_left, inner_onesVec_eq_sum, hy, mul_zero, neg_zero]

/-- Unboundedness below of `⟨v, M₀ x₀⟩` when `M₀ᵀ v ≠ 0` (`main.tex:2200-2206`). -/
theorem dualInf_linearM0_unbounded {m₂ n₀ : ℕ} (M₀ : Matrix (Fin m₂) (Fin n₀) ℝ)
    {v : EuclideanSpace ℝ (Fin m₂)} (hv : mulVecE M₀ᵀ v ≠ 0) (R : ℝ) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n₀), ⟪v, mulVecE M₀ x₀⟫ < R := by
  have hnorm_pos : 0 < ‖mulVecE M₀ᵀ v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  let t : ℝ := (|R| + 1) / ‖mulVecE M₀ᵀ v‖ ^ 2
  refine ⟨-(t • mulVecE M₀ᵀ v), ?_⟩
  rw [real_inner_comm, inner_mulVecE_eq_inner_transpose, inner_neg_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq,
    show -(t * ‖mulVecE M₀ᵀ v‖ ^ 2) = -(|R| + 1) by dsimp only [t]; field_simp [hnorm_pos.ne']]
  linarith [neg_abs_le R]

/-- Nonnegativity of `⟨v, M₀ x₀⟩` over all `x₀` iff `M₀ᵀ v = 0` (`main.tex:2200-2206`). -/
theorem dualInf_linearM0_iff {m₂ n₀ : ℕ} (M₀ : Matrix (Fin m₂) (Fin n₀) ℝ)
    (v : EuclideanSpace ℝ (Fin m₂)) :
    (∀ x₀ : EuclideanSpace ℝ (Fin n₀), 0 ≤ ⟪v, mulVecE M₀ x₀⟫) ↔ mulVecE M₀ᵀ v = 0 := by
  constructor
  · intro h; by_contra hv
    obtain ⟨x₀, hlt⟩ := dualInf_linearM0_unbounded M₀ hv 0
    exact absurd (h x₀) (not_le.mpr hlt)
  · intro hv x₀
    rw [real_inner_comm, inner_mulVecE_eq_inner_transpose, hv, inner_zero_right]

/-- Closed-form resolvent `J_{β ∂ d_g}` on the consensus `v`-block (,
`main.tex:2263`, `2346-2350`): `vOpt = w_v - (𝟏_p ⊗ I_d) w̄_v` belongs to `ker M₀ᵀ` and
minimizes `(1 / (2β)) ‖v - w_v‖²` over `{v | M₀ᵀ v = 0}`. -/
theorem drsResolventDg_consensusV {p d : ℕ} (hp : 0 < p) {β : ℝ} (hβ : 0 < β)
    (w_v : EuclideanSpace ℝ (Fin (p * d))) :
    let vOpt : EuclideanSpace ℝ (Fin (p * d)) :=
      packBlocks (fun j : Fin p ↦ unpackBlock w_v j - (p : ℝ)⁻¹ • ∑ i : Fin p, unpackBlock w_v i)
    mulVecE (consensusM0 p d)ᵀ vOpt = 0 ∧
      IsMinOn (fun v ↦ (1 / (2 * β)) * ‖v - w_v‖ ^ 2)
        {v | mulVecE (consensusM0 p d)ᵀ v = 0} vOpt := by
  intro vOpt
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let mean : EuclideanSpace ℝ (Fin d) := (p : ℝ)⁻¹ • ∑ i : Fin p, unpackBlock w_v i
  have hv_mem : mulVecE (consensusM0 p d)ᵀ vOpt = 0 := by
    rw [mem_ker_transpose_consensusM0_iff]
    rw [Finset.sum_congr rfl fun j _ ↦ unpackBlock_packBlocks _ j, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ p, smul_smul, mul_inv_cancel₀ hp_ne, one_smul, sub_self]
  refine ⟨hv_mem, fun v hv ↦ ?_⟩
  change (1 / (2 * β)) * ‖vOpt - w_v‖ ^ 2 ≤ (1 / (2 * β)) * ‖v - w_v‖ ^ 2
  have hres : vOpt - w_v = mulVecE (consensusM0 p d) mean := by
    rw [mulVecE_consensusM0]; ext k
    simp only [vOpt, PiLp.sub_apply, PiLp.neg_apply, packBlocks_apply, unpackBlock_apply,
      finProdFinEquiv.apply_symm_apply]
    change w_v k - mean (finProdFinEquiv.symm k).2 - w_v k = -mean (finProdFinEquiv.symm k).2
    ring
  have horth : ⟪vOpt - w_v, v - vOpt⟫ = 0 := by
    have hv' : mulVecE (consensusM0 p d)ᵀ v = 0 := hv
    rw [hres, inner_mulVecE_eq_inner_transpose, mulVecE_sub, hv', hv_mem, sub_self,
      inner_zero_right]
  have hpyth : ‖v - w_v‖ ^ 2 = ‖vOpt - w_v‖ ^ 2 + ‖v - vOpt‖ ^ 2 := by
    rw [show v - w_v = (vOpt - w_v) + (v - vOpt) by abel, norm_add_sq_real, horth]; ring
  have hcoeff : 0 ≤ 1 / (2 * β) := by positivity
  nlinarith [sq_nonneg ‖v - vOpt‖]

/-- Inner minimization objective in `J_{β ∂ d_f}` (, `main.tex:2283`). -/
def drsInnerObj {m₁ m₂ : ℕ} (β : ℝ)
    (q_u h_x : EuclideanSpace ℝ (Fin m₁))
    (q_v M₁_x : EuclideanSpace ℝ (Fin m₂))
    (t : EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) : ℝ :=
  -⟪t.1, h_x⟫ - ⟪t.2, M₁_x⟫ +
    (1 / (2 * β)) * ‖t.1 - q_u‖ ^ 2 + (1 / (2 * β)) * ‖t.2 - q_v‖ ^ 2

private theorem drs_square_complete {n : ℕ} {β : ℝ} (hβ : 0 < β)
    (t q z : EuclideanSpace ℝ (Fin n)) :
    -⟪t, z⟫ + (1 / (2 * β)) * ‖t - q‖ ^ 2 =
      (1 / (2 * β)) * ‖t - (q + β • z)‖ ^ 2 - (β / 2) * ‖z‖ ^ 2 - ⟪q, z⟫ := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  symm
  calc (1 / (2 * β)) * ‖t - (q + β • z)‖ ^ 2 - (β / 2) * ‖z‖ ^ 2 - ⟪q, z⟫
    _ = (1 / (2 * β)) * ‖(t - q) - β • z‖ ^ 2 - (β / 2) * ‖z‖ ^ 2 - ⟪q, z⟫ := by
        congr 2; abel_nf
    _ = (1 / (2 * β)) * (‖t - q‖ ^ 2 - 2 * ⟪t - q, β • z⟫ + ‖β • z‖ ^ 2) -
          (β / 2) * ‖z‖ ^ 2 - ⟪q, z⟫ := by
        rw [norm_sub_sq_real]
    _ = -⟪t, z⟫ + (1 / (2 * β)) * ‖t - q‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ, real_inner_smul_right, inner_sub_left]
        field_simp [hβ_ne]
        ring

private theorem drsInnerObj_eq {m₁ m₂ : ℕ} {β : ℝ} (hβ : 0 < β)
    (q_u h_x : EuclideanSpace ℝ (Fin m₁))
    (q_v M₁_x : EuclideanSpace ℝ (Fin m₂))
    (t_u : EuclideanSpace ℝ (Fin m₁)) (t_v : EuclideanSpace ℝ (Fin m₂)) :
    drsInnerObj β q_u h_x q_v M₁_x (t_u, t_v) =
      (1 / (2 * β)) * ‖t_u - (q_u + β • h_x)‖ ^ 2 - (β / 2) * ‖h_x‖ ^ 2 - ⟪q_u, h_x⟫ +
        (1 / (2 * β)) * ‖t_v - (q_v + β • M₁_x)‖ ^ 2 - (β / 2) * ‖M₁_x‖ ^ 2 - ⟪q_v, M₁_x⟫ := by
  dsimp only [drsInnerObj]
  have h1 := drs_square_complete hβ t_u q_u h_x
  have h2 := drs_square_complete hβ t_v q_v M₁_x
  linarith

/-- Closed-form inner minimizer `(t_u*, t_v*) = ([q_u + β h(x)]_+, q_v + β M₁ x)`
(, `main.tex:2291-2293`). -/
theorem drsInnerMinClosedForm {m₁ m₂ : ℕ} {β : ℝ} (hβ : 0 < β)
    (q_u h_x : EuclideanSpace ℝ (Fin m₁))
    (q_v M₁_x : EuclideanSpace ℝ (Fin m₂)) :
    IsMinOn (drsInnerObj β q_u h_x q_v M₁_x)
      ({t_u | NonnegVec t_u} ×ˢ Set.univ)
      (posPart (q_u + β • h_x), q_v + β • M₁_x) := by
  rintro ⟨t_u, t_v⟩ ⟨ht_u, _⟩
  change drsInnerObj β q_u h_x q_v M₁_x (posPart (q_u + β • h_x), q_v + β • M₁_x) ≤
    drsInnerObj β q_u h_x q_v M₁_x (t_u, t_v)
  rw [drsInnerObj_eq hβ, drsInnerObj_eq hβ, sub_self, norm_zero, zero_pow two_ne_zero]
  have hproj : ‖posPart (q_u + β • h_x) - (q_u + β • h_x)‖ ^ 2 ≤
      ‖t_u - (q_u + β • h_x)‖ ^ 2 := by
    let a := q_u + β • h_x
    change ‖posPart a - a‖ ^ 2 ≤ ‖t_u - a‖ ^ 2
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, posPart_apply]
    have hti : 0 ≤ t_u i := ht_u i
    rcases le_total (a i) 0 with hai | hai
    · rw [max_eq_right hai]; nlinarith
    · rw [max_eq_left hai, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  have hcoeff : 0 ≤ 1 / (2 * β) := by positivity
  have hv_nonneg : 0 ≤ (1 / (2 * β)) * ‖t_v - (q_v + β • M₁_x)‖ ^ 2 :=
    mul_nonneg hcoeff (sq_nonneg _)
  nlinarith

/-- Negated optimal inner value in `\eqref{DRS_x}` (`main.tex:2299`):
`- min drsInnerObj = -(1/(2β))‖[-q_u - β h(x)]_+‖² + (β/2)‖h(x)‖² + ⟨q_u, h(x)⟩`
`+ (β/2)‖M₁ x‖² + ⟨q_v, M₁ x⟩`. -/
theorem drsInnerMinValue {m₁ m₂ : ℕ} {β : ℝ} (hβ : 0 < β)
    (q_u h_x : EuclideanSpace ℝ (Fin m₁))
    (q_v M₁_x : EuclideanSpace ℝ (Fin m₂)) :
    -drsInnerObj β q_u h_x q_v M₁_x (posPart (q_u + β • h_x), q_v + β • M₁_x) =
      -(1 / (2 * β)) * ‖posPart (-q_u - β • h_x)‖ ^ 2 +
        (β / 2) * ‖h_x‖ ^ 2 + ⟪q_u, h_x⟫ +
        (β / 2) * ‖M₁_x‖ ^ 2 + ⟪q_v, M₁_x⟫ := by
  rw [drsInnerObj_eq hβ, sub_self, norm_zero, zero_pow two_ne_zero]
  have hpos_eq : posPart (q_u + β • h_x) - (q_u + β • h_x) = posPart (-q_u - β • h_x) := by
    have hneg : -q_u - β • h_x = -(q_u + β • h_x) := by abel
    rw [hneg, ← self_add_posPart_neg (q_u + β • h_x)]
    abel
  rw [hpos_eq]
  ring

/-- Simplification of the `h`-penalty terms in `\eqref{DRS_x}` (`main.tex:2331`):
`-(1/(2β))‖[-q - β h]_+‖² + (β/2)‖h‖² + ⟨q, h⟩ = (β/2)‖[h + β⁻¹ • q]_+‖² - (1/(2β))‖q‖²`. -/
theorem drsObjectiveSimplification {m₁ : ℕ} {β : ℝ} (hβ : 0 < β)
    (q h_x : EuclideanSpace ℝ (Fin m₁)) :
    -(1 / (2 * β)) * ‖posPart (-q - β • h_x)‖ ^ 2 +
        (β / 2) * ‖h_x‖ ^ 2 + ⟪q, h_x⟫ =
      (β / 2) * ‖posPart (h_x + β⁻¹ • q)‖ ^ 2 - (1 / (2 * β)) * ‖q‖ ^ 2 := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  rw [norm_sq_eq_sum, norm_sq_eq_sum, norm_sq_eq_sum, norm_sq_eq_sum, inner_eq_sum]
  have hlin : -(1 / (2 * β)) * ∑ i : Fin m₁, (posPart (-q - β • h_x) i) ^ 2 +
      (β / 2) * ∑ i : Fin m₁, (h_x i) ^ 2 + ∑ i : Fin m₁, q i * h_x i -
      ((β / 2) * ∑ i : Fin m₁, (posPart (h_x + β⁻¹ • q) i) ^ 2 -
        (1 / (2 * β)) * ∑ i : Fin m₁, (q i) ^ 2) =
      ∑ i : Fin m₁, (-(1 / (2 * β)) * (posPart (-q - β • h_x) i) ^ 2 +
        (β / 2) * (h_x i) ^ 2 + q i * h_x i -
        ((β / 2) * (posPart (h_x + β⁻¹ • q) i) ^ 2 - (1 / (2 * β)) * (q i) ^ 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hzero : ∑ i : Fin m₁, (-(1 / (2 * β)) * (posPart (-q - β • h_x) i) ^ 2 +
      (β / 2) * (h_x i) ^ 2 + q i * h_x i -
      ((β / 2) * (posPart (h_x + β⁻¹ • q) i) ^ 2 - (1 / (2 * β)) * (q i) ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [posPart_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rcases le_total (q i + β * h_x i) 0 with hle | hge
    · have h1 : -q i - β * h_x i ≥ 0 := by linarith
      have h2 : h_x i + β⁻¹ * q i ≤ 0 := by
        have hdiv : (q i + β * h_x i) / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hβ.le
        have hid : h_x i + β⁻¹ * q i = (q i + β * h_x i) / β := by
          field_simp [hβ_ne]; ring
        linarith
      rw [max_eq_left h1, max_eq_right h2]
      field_simp [hβ_ne]
      ring
    · have h1 : -q i - β * h_x i ≤ 0 := by linarith
      have h2 : 0 ≤ h_x i + β⁻¹ * q i := by
        have hdiv : 0 ≤ (q i + β * h_x i) / β := div_nonneg hge hβ.le
        have hid : h_x i + β⁻¹ * q i = (q i + β * h_x i) / β := by
          field_simp [hβ_ne]; ring
        linarith
      rw [max_eq_right h1, max_eq_left h2]
      field_simp [hβ_ne]
      ring
  linarith

/-- Algebraic simplification of the relaxed DRS update  (`main.tex:2316-2322`):
`(1 - η) w + η (2 t - (2 u - w)) = w + 2 η (t - u)`. -/
theorem drsUpdateAlgebraicIdentity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (w u t : E) :
    (1 - η) • w + η • (2 • t - (2 • u - w)) = w + (2 * η) • (t - u) := by
  module

private theorem inv_smul_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {β : ℝ} (hβ : β ≠ 0) (a b : E) :
    a = b ↔ β⁻¹ • a = β⁻¹ • b :=
  ⟨fun h ↦ by rw [h], fun h ↦ by
    have := congrArg (β • ·) h
    simpa [smul_smul, mul_inv_cancel₀ hβ] using this⟩

private theorem projZeroMean_inv_smul {p : ℕ} (β : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    β⁻¹ • projZeroMean w = projZeroMean (β⁻¹ • w) := by
  ext j
  simp only [projZeroMean_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private theorem posPart_inv_smul_add {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (q hx : EuclideanSpace ℝ (Fin p)) :
    β⁻¹ • posPart (q + β • hx) = posPart (β⁻¹ • q + hx) := by
  have harg : β⁻¹ • q + hx = β⁻¹ • (q + β • hx) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
  rw [harg, posPart_smul_of_nonneg (inv_nonneg.mpr hβ.le)]

/-- Rescaling equivalence (`main.tex:2343`) transforming the unscaled DRS updates
(`\eqref{eq:drs-1-u}`–`\eqref{eq:drs-1-w}`) into the scaled updates
under `(w', u', q', t') = β⁻¹ • (w, u, q, t)` for `β > 0`. -/
theorem drsRescaling_resourceAllocation_iff {p d : ℕ} {β : ℝ} (hβ : 0 < β) (η : ℝ)
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (w u q t w_next : EuclideanSpace ℝ (Fin p))
    (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    let w' := β⁻¹ • w
    let u' := β⁻¹ • u
    let q' := β⁻¹ • q
    let t' := β⁻¹ • t
    let w'_next := β⁻¹ • w_next
    let hx : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun j ↦ h j (x j))
    (u = projZeroMean w ∧
      q = 2 • u - w ∧
      (∀ j : Fin p, IsMinOn (fun xj ↦ f j xj +
        (((β / 2) * (max (h j xj + β⁻¹ * q j) 0) ^ 2 : ℝ) : EReal)) Set.univ (x j)) ∧
      t = posPart (q + β • hx) ∧
      w_next = w + (2 * η) • (t - u)) ↔
    (u' = projZeroMean w' ∧
      q' = 2 • u' - w' ∧
      (∀ j : Fin p, IsMinOn (fun xj ↦ f j xj +
        (((β / 2) * (max (h j xj + q' j) 0) ^ 2 : ℝ) : EReal)) Set.univ (x j)) ∧
      t' = posPart (q' + hx) ∧
      w'_next = w' + (2 * η) • (t' - u')) := by
  intro w' u' q' t' w'_next hx
  have hβ_ne : β ≠ 0 := hβ.ne'
  have h_u : u = projZeroMean w ↔ u' = projZeroMean w' := by
    rw [inv_smul_eq_iff hβ_ne u _, projZeroMean_inv_smul]
  have h_q : q = 2 • u - w ↔ q' = 2 • u' - w' := by
    rw [inv_smul_eq_iff hβ_ne q _,
      show β⁻¹ • (2 • u - w) = 2 • u' - w' by dsimp only [u', w']; module]
  have h_x : (∀ j : Fin p, IsMinOn (fun xj ↦ f j xj +
      (((β / 2) * (max (h j xj + β⁻¹ * q j) 0) ^ 2 : ℝ) : EReal)) Set.univ (x j)) ↔
      (∀ j : Fin p, IsMinOn (fun xj ↦ f j xj +
      (((β / 2) * (max (h j xj + q' j) 0) ^ 2 : ℝ) : EReal)) Set.univ (x j)) := by
    simp [q', PiLp.smul_apply, smul_eq_mul]
  have h_t : t = posPart (q + β • hx) ↔ t' = posPart (q' + hx) := by
    rw [inv_smul_eq_iff hβ_ne t _, posPart_inv_smul_add hβ]
  have h_w : w_next = w + (2 * η) • (t - u) ↔ w'_next = w' + (2 * η) • (t' - u') := by
    rw [inv_smul_eq_iff hβ_ne w_next _,
      show β⁻¹ • (w + (2 * η) • (t - u)) = w' + (2 * η) • (t' - u') by
        dsimp only [w', t', u']; module]
  rw [h_u, h_q, h_x, h_t, h_w]

/-- Rescaling equivalence (`main.tex:2394`) transforming the unscaled consensus DRS updates
(`main.tex:2384-2392`) into the scaled updates (, `main.tex:1843-1892`)
under division by `β > 0`. -/
theorem drsRescaling_consensus_iff {p d : ℕ} {β : ℝ} (hβ : 0 < β) (η : ℝ)
    (f : Fin p → EuclideanSpace ℝ (Fin d) → EReal)
    (h : Fin p → EuclideanSpace ℝ (Fin d) → ℝ)
    (w_u u q_u t_u w_u_next : EuclideanSpace ℝ (Fin p))
    (w_v v q_v t_v w_v_next : Fin p → EuclideanSpace ℝ (Fin d))
    (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    let w_u' := β⁻¹ • w_u
    let u' := β⁻¹ • u
    let q_u' := β⁻¹ • q_u
    let t_u' := β⁻¹ • t_u
    let w_u'_next := β⁻¹ • w_u_next
    let w_v' := fun j ↦ β⁻¹ • w_v j
    let v' := fun j ↦ β⁻¹ • v j
    let q_v' := fun j ↦ β⁻¹ • q_v j
    let t_v' := fun j ↦ β⁻¹ • t_v j
    let w_v'_next := fun j ↦ β⁻¹ • w_v_next j
    let hx : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun j ↦ h j (x j))
    (u = projZeroMean w_u ∧
      (∀ j : Fin p, v j = w_v j - (p : ℝ)⁻¹ • ∑ i : Fin p, w_v i) ∧
      q_u = 2 • u - w_u ∧
      (∀ j : Fin p, q_v j = 2 • v j - w_v j) ∧
      (∀ j : Fin p, IsMinOn (fun xj ↦ f j xj +
        (((β / 2) * (max (h j xj + β⁻¹ * q_u j) 0) ^ 2 +
          (β / 2) * ‖xj + β⁻¹ • q_v j‖ ^ 2 : ℝ) : EReal)) Set.univ (x j)) ∧
      t_u = posPart (q_u + β • hx) ∧
      (∀ j : Fin p, t_v j = q_v j + β • x j) ∧
      w_u_next = w_u + (2 * η) • (t_u - u) ∧
      (∀ j : Fin p, w_v_next j = w_v j + (2 * η) • (t_v j - v j))) ↔
    (u' = projZeroMean w_u' ∧
      (∀ j : Fin p, v' j = w_v' j - (p : ℝ)⁻¹ • ∑ i : Fin p, w_v' i) ∧
      q_u' = 2 • u' - w_u' ∧
      (∀ j : Fin p, q_v' j = 2 • v' j - w_v' j) ∧
      (∀ j : Fin p, IsMinOn (fun xj ↦ f j xj +
        (((β / 2) * (max (h j xj + q_u' j) 0) ^ 2 +
          (β / 2) * ‖xj + q_v' j‖ ^ 2 : ℝ) : EReal)) Set.univ (x j)) ∧
      t_u' = posPart (q_u' + hx) ∧
      (∀ j : Fin p, t_v' j = q_v' j + x j) ∧
      w_u'_next = w_u' + (2 * η) • (t_u' - u') ∧
      (∀ j : Fin p, w_v'_next j = w_v' j + (2 * η) • (t_v' j - v' j))) := by
  intro w_u' u' q_u' t_u' w_u'_next w_v' v' q_v' t_v' w_v'_next hx
  have hβ_ne : β ≠ 0 := hβ.ne'
  have h_u : u = projZeroMean w_u ↔ u' = projZeroMean w_u' := by
    rw [inv_smul_eq_iff hβ_ne u _, projZeroMean_inv_smul]
  have h_v : (∀ j : Fin p, v j = w_v j - (p : ℝ)⁻¹ • ∑ i : Fin p, w_v i) ↔
      (∀ j : Fin p, v' j = w_v' j - (p : ℝ)⁻¹ • ∑ i : Fin p, w_v' i) := by
    refine forall_congr' fun j ↦ ?_
    rw [inv_smul_eq_iff hβ_ne (v j) _, show β⁻¹ • (w_v j - (p : ℝ)⁻¹ • ∑ i : Fin p, w_v i) =
      w_v' j - (p : ℝ)⁻¹ • ∑ i : Fin p, w_v' i by
        dsimp only [w_v']
        rw [smul_sub, ← Finset.smul_sum, smul_smul, mul_comm β⁻¹ (p : ℝ)⁻¹, ← smul_smul]]
  have h_qu : q_u = 2 • u - w_u ↔ q_u' = 2 • u' - w_u' := by
    rw [inv_smul_eq_iff hβ_ne q_u _,
      show β⁻¹ • (2 • u - w_u) = 2 • u' - w_u' by dsimp only [u', w_u']; module]
  have h_qv : (∀ j : Fin p, q_v j = 2 • v j - w_v j) ↔
      (∀ j : Fin p, q_v' j = 2 • v' j - w_v' j) := by
    refine forall_congr' fun j ↦ ?_
    rw [inv_smul_eq_iff hβ_ne (q_v j) _,
      show β⁻¹ • (2 • v j - w_v j) = 2 • v' j - w_v' j by dsimp only [v', w_v']; module]
  have h_x : (∀ j : Fin p, IsMinOn (fun xj ↦ f j xj +
      (((β / 2) * (max (h j xj + β⁻¹ * q_u j) 0) ^ 2 +
        (β / 2) * ‖xj + β⁻¹ • q_v j‖ ^ 2 : ℝ) : EReal)) Set.univ (x j)) ↔
      (∀ j : Fin p, IsMinOn (fun xj ↦ f j xj +
      (((β / 2) * (max (h j xj + q_u' j) 0) ^ 2 +
        (β / 2) * ‖xj + q_v' j‖ ^ 2 : ℝ) : EReal)) Set.univ (x j)) := by
    simp [q_u', q_v', PiLp.smul_apply, smul_eq_mul]
  have h_tu : t_u = posPart (q_u + β • hx) ↔ t_u' = posPart (q_u' + hx) := by
    rw [inv_smul_eq_iff hβ_ne t_u _, posPart_inv_smul_add hβ]
  have h_tv : (∀ j : Fin p, t_v j = q_v j + β • x j) ↔
      (∀ j : Fin p, t_v' j = q_v' j + x j) := by
    refine forall_congr' fun j ↦ ?_
    rw [inv_smul_eq_iff hβ_ne (t_v j) _, show β⁻¹ • (q_v j + β • x j) = q_v' j + x j by
      dsimp only [q_v']; rw [smul_add, smul_smul, inv_mul_cancel₀ hβ_ne, one_smul]]
  have h_wu : w_u_next = w_u + (2 * η) • (t_u - u) ↔
      w_u'_next = w_u' + (2 * η) • (t_u' - u') := by
    rw [inv_smul_eq_iff hβ_ne w_u_next _,
      show β⁻¹ • (w_u + (2 * η) • (t_u - u)) = w_u' + (2 * η) • (t_u' - u') by
        dsimp only [w_u', t_u', u']; module]
  have h_wv : (∀ j : Fin p, w_v_next j = w_v j + (2 * η) • (t_v j - v j)) ↔
      (∀ j : Fin p, w_v'_next j = w_v' j + (2 * η) • (t_v' j - v' j)) := by
    refine forall_congr' fun j ↦ ?_
    rw [inv_smul_eq_iff hβ_ne (w_v_next j) _,
      show β⁻¹ • (w_v j + (2 * η) • (t_v j - v j)) = w_v' j + (2 * η) • (t_v' j - v' j) by
        dsimp only [w_v', t_v', v']; module]
  rw [h_u, h_v, h_qu, h_qv, h_x, h_tu, h_tv, h_wu, h_wv]

end AppendixADRS

end Papers.arxiv_2601_06977
