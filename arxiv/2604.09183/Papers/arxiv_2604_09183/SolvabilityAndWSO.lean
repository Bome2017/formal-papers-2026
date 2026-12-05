module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Maria Cavallazzi, Miguel Pérez
   Cuadrado, Alfredo Pinelli, "Restoring Convergence Order in Explicit Runge-Kutta Integration
   of Hyperbolic PDE with Time-Dependent Boundary Conditions", arXiv:2604.09183 (v1),
   https://arxiv.org/abs/2604.09183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09183.GeneralTruncation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spatial Order-Restoration Solvability and Weak-Stage-Order Analysis

This module formalizes the spatial order-restoration solvability analysis and weak-stage-order
(WSO-2) boundary truncation theory of Cavallazzi, Pérez Cuadrado, and Pinelli (`arXiv:2604.09183v1`)
under standard Lean axioms:

* Necessary and sufficient solvability characterization for the literal four-equation affine moment
  system on `consistencyAffineSubspace` (`solvable_paper_affine_system_iff`), showing it is solvable
  if and only if `coeffR T ≠ 0 ∨ coeffQ T = 0`.
* Counterexample via Heun's 2-stage classical order-2 Runge–Kutta method (`heunTableau`) showing
  that spatial order restoration at the near-boundary nodes `m ∈ {1, 2}` on
  `consistencyAffineSubspace` does not require `coeffR T ≠ 0`
  (`heun_order_restoration_solvable_despite_coeffR_zero`,
  `heun_order_restoration_localTruncationError_isBigO`).
* Universal CFL-independent consistent near-boundary closures (`universalThreeStageClosure1`,
  `universalThreeStageClosure2`) achieving `truncationQuadFactor T … lam m = 0` and cubic local
  truncation error `=O[𝓝[>] 0] (fun Δt ↦ Δt ^ 3)` at `m ∈ {1, 2}` for every Butcher tableau `T` of
  classical order `p ≥ 2` satisfying `∀ r ≥ 2, alphaCoeff T r = 0` (including every explicit
  node-consistent `s ≤ 3` tableau, regardless of `coeffR T`)
  (`exists_universal_order_restoring_closures_of_alphaCoeff_ge_two_zero`,
  `universal_order_restoring_closures_threeStage_isBigO`).
* Weak-stage-order-2 orthogonality predicate (`IsWeakStageOrderTwo`, equivalent to
  `∀ r, alphaCoeff T r = 0`), an explicit 4-stage classical order-3 WSO-2 tableau
  (`wsoOrder3Tableau`) with strictly positive weights and distinct nodes refuting `coeffR = 0` on
  order-3 WSO-2 schemes (`wsoOrder3Tableau_coeffR_ne_zero`), the sharp repaired WSO-2 truncation
  under vanishing second moments (`wso2_truncationQuadFactor_eq_zero_of_secondMoment_zero`,
  `wso2_localTruncationError_isBigO_of_secondMoment_zero`), and the exact nonzero quadratic
  truncation error explaining the low-order numerical convergence observed with standard closures
  (`wsoOrder3Tableau_standard_truncation_ne_zero`).

## Main declarations

* `Papers.«arxiv-2604.09183».solvable_paper_affine_system_iff`
* `Papers.«arxiv-2604.09183».heun_order_restoration_solvable_despite_coeffR_zero`,
  `Papers.«arxiv-2604.09183».heun_order_restoration_localTruncationError_isBigO`
* `Papers.«arxiv-2604.09183».universalThreeStageClosure1`,
  `Papers.«arxiv-2604.09183».universalThreeStageClosure2`,
  `Papers.«arxiv-2604.09183».exists_universal_order_restoring_closures_of_alphaCoeff_ge_two_zero`,
  `Papers.«arxiv-2604.09183».universal_order_restoring_closures_threeStage_isBigO`
* `Papers.«arxiv-2604.09183».IsWeakStageOrderTwo`,
  `Papers.«arxiv-2604.09183».wsoOrder3Tableau`,
  `Papers.«arxiv-2604.09183».wsoOrder3Tableau_coeffR_ne_zero`,
  `Papers.«arxiv-2604.09183».wso2_truncationQuadFactor_eq_zero_of_secondMoment_zero`,
  `Papers.«arxiv-2604.09183».wso2_localTruncationError_isBigO_of_secondMoment_zero`,
  `Papers.«arxiv-2604.09183».wsoOrder3Tableau_standard_truncation_ne_zero`

## Source correspondence

* `\label{eq:G1}`–`\label{eq:G4}`, `\label{prop:solvability}`, `\label{eq:solvability-cond}`
  (`main.tex` lines 214–251):
  `solvable_paper_affine_system_iff`, `heun_order_restoration_solvable_despite_coeffR_zero`,
  `universalThreeStageClosure1`, `universalThreeStageClosure2`,
  `exists_universal_order_restoring_closures_of_alphaCoeff_ge_two_zero`.
* `\label{cor:wso}` (lines 255–268): `IsWeakStageOrderTwo`, `wsoOrder3Tableau`,
  `wsoOrder3Tableau_coeffR_ne_zero`, `wso2_truncationQuadFactor_eq_zero_of_secondMoment_zero`,
  `wso2_localTruncationError_isBigO_of_secondMoment_zero`,
  `wsoOrder3Tableau_standard_truncation_ne_zero`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2604_09183

private theorem fin4_vals :
    (0 : Fin 4).1 = 0 ∧ (1 : Fin 4).1 = 1 ∧ (2 : Fin 4).1 = 2 ∧ (3 : Fin 4).1 = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem fin5_vals :
    (0 : Fin 5).1 = 0 ∧ (1 : Fin 5).1 = 1 ∧ (2 : Fin 5).1 = 2 ∧
      (3 : Fin 5).1 = 3 ∧ (4 : Fin 5).1 = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### 1. Affine Moment-System Solvability, Heun Counterexample, and Universal Restoration -/

/-- Exact solvability characterization for the literal four-equation affine moment system on
`consistencyAffineSubspace`: solvable if and only if `coeffR T ≠ 0 ∨ coeffQ T = 0`, hence
equivalent to `coeffR T ≠ 0` whenever `coeffQ T ≠ 0`. -/
theorem solvable_paper_affine_system_iff {s : ℕ} (T : ButcherTableau s)
    (f₁ : ℝ) (h f₂ : ℝ → ℝ) :
    (∃ p ∈ consistencyAffineSubspace,
      coeffR T * p.1 0 = -coeffQ T ∧
        (∑ j : Fin 5, ((j.1 : ℝ) - 1) ^ 2 * p.1 j) = f₁ ∧
        p.2 0 = h (p.1 0) ∧
        (∑ j : Fin 5, ((j.1 : ℝ) - 2) ^ 2 * p.2 j) = f₂ (p.1 0)) ↔
      (coeffR T ≠ 0 ∨ coeffQ T = 0) := by
  constructor
  · rintro ⟨p, -, hG1, -, -, -⟩
    by_cases hR : coeffR T = 0
    · right; linarith [show coeffR T * p.1 0 = 0 by rw [hR, zero_mul]]
    · exact Or.inl hR
  · intro hRQ
    obtain ⟨w₁0, hw₁0⟩ : ∃ w₁0 : ℝ, coeffR T * w₁0 = -coeffQ T := by
      rcases hRQ with hR | hQ
      · exact ⟨-coeffQ T / coeffR T, by field_simp [hR]⟩
      · exact ⟨0, by rw [hQ]; ring⟩
    let w₁ := makeConsistentStencil 1 w₁0 (f₁ / 2) 0
    let w₂ := makeConsistentStencil 2 (h w₁0) (f₂ w₁0 / 2) 0
    refine ⟨(w₁, w₂), ⟨isConsistentBoundaryStencil_makeConsistentStencil 1 _ _ _,
      isConsistentBoundaryStencil_makeConsistentStencil 2 _ _ _⟩, ?_, ?_, ?_, ?_⟩
    · simpa [w₁] using hw₁0
    · have hm := secondMomentCoeff_makeConsistentStencil 1 w₁0 (f₁ / 2) 0
      rw [secondMomentCoeff_def] at hm; dsimp [w₁]; linarith
    · simp [w₁, w₂]
    · have hm := secondMomentCoeff_makeConsistentStencil 2 (h w₁0) (f₂ w₁0 / 2) 0
      rw [secondMomentCoeff_def] at hm; dsimp [w₁, w₂]; linarith

/-- Counterexample showing that spatial order restoration at the near-boundary nodes `m ∈ {1, 2}`
on `consistencyAffineSubspace` does not require `coeffR T ≠ 0`: Heun's method (`heunTableau`)
satisfies `coeffR heunTableau = 0` and `coeffQ heunTableau = 1 / 4` (so
`coeffR * w₁ 0 = -coeffQ` has no solution), yet `(makeConsistentStencil 1 0 0 0, centered2Stencil2)`
makes `truncationQuadFactor` vanish identically at `m ∈ {1, 2}` for every CFL `lam : ℝ`. -/
theorem heun_order_restoration_solvable_despite_coeffR_zero :
    heunTableau.IsExplicit ∧ heunTableau.IsNodeConsistent ∧ heunTableau.IsOrderTwo ∧
      coeffR heunTableau = 0 ∧ coeffQ heunTableau = 1 / 4 ∧
      ¬ (∃ p ∈ consistencyAffineSubspace, coeffR heunTableau * p.1 0 = -coeffQ heunTableau) ∧
      (makeConsistentStencil 1 0 0 0, centered2Stencil2) ∈ consistencyAffineSubspace ∧
      ∀ (lam : ℝ) (m : ℕ), m ∈ ({1, 2} : Set ℕ) →
        truncationQuadFactor heunTableau (makeConsistentStencil 1 0 0 0) centered2Stencil2
          lam m = 0 := by
  have hExp := heunTableau_isExplicit
  have hNode := heunTableau_isNodeConsistent
  have hOrd2 := heunTableau_isOrderTwo
  have hR : coeffR heunTableau = 0 := by
    simp only [coeffR_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, heunTableau_weights_apply,
      heunTableau_matrix_one_zero, heunTableau_nodes_zero]
    norm_num
  have hQ : coeffQ heunTableau = 1 / 4 := by
    simp only [coeffQ_def, Fin.sum_univ_two, heunTableau_weights_apply, heunTableau_nodes_zero,
      heunTableau_nodes_one]
    norm_num
  have hnoG1 : ¬ (∃ p ∈ consistencyAffineSubspace,
      coeffR heunTableau * p.1 0 = -coeffQ heunTableau) := by
    rintro ⟨p, -, hp⟩; rw [hR, hQ] at hp; norm_num at hp
  let w₁ := makeConsistentStencil 1 0 0 0
  let w₂ := centered2Stencil2
  have hc2_0 : centered2Stencil2 0 = 0 := rfl
  have hp_mem : (w₁, w₂) ∈ consistencyAffineSubspace :=
    ⟨isConsistentBoundaryStencil_makeConsistentStencil 1 0 0 0,
      isConsistentBoundaryStencil_centered2Stencil2⟩
  have hσ0 : secondMomentVec w₁ w₂ = fun _ ↦ 0 := by
    ext j; rcases j with _ | _ | _ | k <;> simp [w₁, w₂]
  have ha1 : alphaCoeff heunTableau 1 = 0 := by
    rw [alphaCoeff_one]
    have hS : coeffS heunTableau = 0 := by
      simp only [coeffS_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, heunTableau_weights_apply,
        heunTableau_matrix_one_zero, heunTableau_nodes_zero]
      norm_num
    rw [hS]; simp only [strictMatrixMulVec_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      heunTableau_weights_apply, heunTableau_matrix_one_zero, heunTableau_nodes_zero]
    norm_num
  refine ⟨hExp, hNode, hOrd2, hR, hQ, hnoG1, hp_mem, fun lam m hm ↦ ?_⟩
  rw [truncationQuadFactor_def, coeffP_eq_zero_of_isOrderTwo hOrd2, hσ0, Finset.sum_range_succ,
    Finset.sum_range_one, ha1]
  simp only [interiorStencilOp_iterate_zero, mul_zero, zero_mul, add_zero, sub_zero, neg_zero]
  rcases hm with rfl | rfl
  · rw [Function.iterate_one, interiorStencilOp_const_one_at_one _ hp_mem.1.1]
    simp [w₁]
  · rw [Function.iterate_one, interiorStencilOp_const_one_at_two _ hp_mem.2.1]
    dsimp [w₂]; rw [hc2_0]; ring

/-- On any $C^3$ advection solution `u`, Heun's 2-stage method (`heunTableau`, `coeffR = 0`) paired
with `(makeConsistentStencil 1 0 0 0, centered2Stencil2)` achieves $\mathcal{O}(\Delta t^3)$
one-step local truncation error at both near-boundary nodes `m ∈ {1, 2}` for every `c > 0` and
`lam > 0`. -/
theorem heun_order_restoration_localTruncationError_isBigO {c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hpde : ∀ x t : ℝ, deriv (fun τ ↦ u (x, τ)) t + c * deriv (fun ξ ↦ u (ξ, t)) x = 0)
    (tₙ : ℝ) {m : ℕ} (hm : m ∈ ({1, 2} : Set ℕ)) :
    (fun Δt ↦ localTruncationError heunTableau c (makeConsistentStencil 1 0 0 0)
      centered2Stencil2 (c * Δt / lam) Δt u tₙ m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3) := by
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
  obtain ⟨hExp, hNode, hOrd2, -, -, -, hp, hquad⟩ :=
    heun_order_restoration_solvable_despite_coeffR_zero
  have hbigO := general_rk_boundary_truncation_isBigO hExp hNode hOrd2.isOrderOne hc hlam hp hu
    hpde tₙ hm1
  have hlead : leadingTruncationCoeff heunTableau (makeConsistentStencil 1 0 0 0)
      centered2Stencil2 lam m = 0 := by
    rw [leadingTruncationCoeff_def, hquad lam m hm, mul_zero]
  simpa [hlead] using hbigO

/-- Universal CFL-independent consistent node-`1` closure `[0, -4/3, 3/2, 0, -1/6]`. -/
noncomputable def universalThreeStageClosure1 : Fin 5 → ℝ := makeConsistentStencil 1 0 0 (-1 / 6)

theorem universalThreeStageClosure1_def :
    universalThreeStageClosure1 = makeConsistentStencil 1 0 0 (-1 / 6) := rfl

/-- Universal CFL-independent consistent node-`2` closure `[0, -2/3, 1/2, 0, 1/6]`. -/
noncomputable def universalThreeStageClosure2 : Fin 5 → ℝ := makeConsistentStencil 2 0 0 (1 / 6)

theorem universalThreeStageClosure2_def :
    universalThreeStageClosure2 = makeConsistentStencil 2 0 0 (1 / 6) := rfl

/-- `(universalThreeStageClosure1, universalThreeStageClosure2)` lies in
`consistencyAffineSubspace`, has zero second moments, and satisfies
`((interiorStencilOp …)^[r + 1] 1) m = 0` for `r ∈ {0, 1}` and `m ∈ {1, 2}`. -/
theorem universalThreeStageClosure_props :
    (universalThreeStageClosure1, universalThreeStageClosure2) ∈ consistencyAffineSubspace ∧
      secondMomentVec universalThreeStageClosure1 universalThreeStageClosure2 = (fun _ ↦ 0) ∧
      ∀ m ∈ ({1, 2} : Set ℕ),
        interiorStencilOp universalThreeStageClosure1 universalThreeStageClosure2
          (fun _ ↦ 1) m = 0 ∧
        ((interiorStencilOp universalThreeStageClosure1 universalThreeStageClosure2)^[2]
          (fun _ ↦ 1)) m = 0 := by
  let w₁ := universalThreeStageClosure1
  let w₂ := universalThreeStageClosure2
  have hp : (w₁, w₂) ∈ consistencyAffineSubspace :=
    ⟨isConsistentBoundaryStencil_makeConsistentStencil 1 0 0 (-1 / 6),
      isConsistentBoundaryStencil_makeConsistentStencil 2 0 0 (1 / 6)⟩
  have hσ0 : secondMomentVec w₁ w₂ = fun _ ↦ 0 := by
    ext j; rcases j with _ | _ | _ | k <;> simp [w₁, w₂, universalThreeStageClosure1,
      universalThreeStageClosure2]
  have hd1 : interiorStencilOp w₁ w₂ (fun _ ↦ 1) 1 = 0 := by
    rw [interiorStencilOp_const_one_at_one _ hp.1.1]; simp [w₁, universalThreeStageClosure1]
  have hd2 : interiorStencilOp w₁ w₂ (fun _ ↦ 1) 2 = 0 := by
    rw [interiorStencilOp_const_one_at_two _ hp.2.1]; simp [w₂, universalThreeStageClosure2]
  obtain ⟨hd3, hd4⟩ := interiorStencilOp_const_one_at_three_four w₁ w₂
  have hd2_1 : ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ (1 : ℝ))) 1 = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one,
      interiorStencilOp_def _ _ (interiorStencilOp _ _ _), dimensionlessDeriv_one,
      boundaryStencilRaw_def, Fin.sum_univ_five]
    simp only [fin5_vals, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [hd1, hd2, hd3, hd4]
    simp only [w₁, universalThreeStageClosure1, makeConsistentStencil_zero,
      makeConsistentStencil_one, makeConsistentStencil_two, makeConsistentStencil_three,
      makeConsistentStencil_four]
    norm_num
  have hd2_2 : ((interiorStencilOp w₁ w₂)^[2] (fun _ ↦ (1 : ℝ))) 2 = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one,
      interiorStencilOp_def _ _ (interiorStencilOp _ _ _), dimensionlessDeriv_two,
      boundaryStencilRaw_def, Fin.sum_univ_five]
    simp only [fin5_vals, Nat.one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [hd1, hd2, hd3, hd4]
    simp only [w₂, universalThreeStageClosure2, makeConsistentStencil_zero,
      makeConsistentStencil_one, makeConsistentStencil_two, makeConsistentStencil_three,
      makeConsistentStencil_four]
    norm_num
  refine ⟨hp, hσ0, fun m hm ↦ ?_⟩
  rcases hm with rfl | rfl
  · exact ⟨hd1, hd2_1⟩
  · exact ⟨hd2, hd2_2⟩

/-- For every Butcher tableau `T` of classical order `p ≥ 2` satisfying
`∀ r ≥ 2, alphaCoeff T r = 0` (in particular every explicit node-consistent `s ≤ 3` tableau,
regardless of whether `coeffR T = 0`), `(universalThreeStageClosure1, universalThreeStageClosure2)`
achieves `truncationQuadFactor T … lam m = 0` at `m ∈ {1, 2}` for all `lam : ℝ`. -/
theorem exists_universal_order_restoring_closures_of_alphaCoeff_ge_two_zero {s : ℕ}
    {T : ButcherTableau s} (hOrd2 : T.IsOrderTwo) (hα : ∀ r ≥ 2, alphaCoeff T r = 0) :
    (universalThreeStageClosure1, universalThreeStageClosure2) ∈ consistencyAffineSubspace ∧
      ∀ (lam : ℝ), ∀ m ∈ ({1, 2} : Set ℕ),
        truncationQuadFactor T universalThreeStageClosure1 universalThreeStageClosure2 lam m =
          0 := by
  obtain ⟨hp, hσ0, hD⟩ := universalThreeStageClosure_props
  refine ⟨hp, fun lam m hm ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := hD m hm
  rw [truncationQuadFactor_def, coeffP_eq_zero_of_isOrderTwo hOrd2, hσ0]
  simp only [interiorStencilOp_iterate_zero, mul_zero, zero_mul, sub_zero, neg_zero, zero_add]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rcases r with _ | _ | r'
  · simp [hd1]
  · rw [show 1 + 1 = 2 from rfl, hd2, mul_zero]
  · rw [hα (r' + 2) (by omega), zero_mul, zero_mul]

/-- Universal spatial order restoration on $C^3$ advection solutions for every explicit
node-consistent classical order-2 (`p ≥ 2`) Butcher tableau with `s ≤ 3` stages (regardless of
`coeffR T`): `(universalThreeStageClosure1, universalThreeStageClosure2)` yields
$\mathcal{O}(\Delta t^3)$ local truncation error at `m ∈ {1, 2}` for every `c > 0` and `lam > 0`. -/
theorem universal_order_restoring_closures_threeStage_isBigO {s : ℕ} {T : ButcherTableau s}
    (hs : s ≤ 3) (hExp : T.IsExplicit) (hNode : T.IsNodeConsistent) (hOrd2 : T.IsOrderTwo)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hpde : ∀ x t : ℝ, deriv (fun τ ↦ u (x, τ)) t + c * deriv (fun ξ ↦ u (ξ, t)) x = 0)
    (tₙ : ℝ) {m : ℕ} (hm : m ∈ ({1, 2} : Set ℕ)) :
    (fun Δt ↦ localTruncationError T c universalThreeStageClosure1 universalThreeStageClosure2
      (c * Δt / lam) Δt u tₙ m) =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3) := by
  have hm1 : 1 ≤ m := by rcases hm with rfl | rfl <;> omega
  obtain ⟨hp, hquad⟩ := exists_universal_order_restoring_closures_of_alphaCoeff_ge_two_zero hOrd2
    fun r hr ↦ alphaCoeff_eq_zero_of_le_three hs hExp hNode hr
  have hbigO := general_rk_boundary_truncation_isBigO hExp hNode hOrd2.isOrderOne hc hlam hp hu
    hpde tₙ hm1
  have hlead : leadingTruncationCoeff T universalThreeStageClosure1 universalThreeStageClosure2
      lam m = 0 := by rw [leadingTruncationCoeff_def, hquad lam m hm, mul_zero]
  simpa [hlead] using hbigO

/-! ### 2. Weak Stage Order 2, `coeffR = 1/6` Counterexample, and Repaired WSO-2 Theorem -/

/-- Weak-stage-order-2 (WSO-2) orthogonality predicate: every iterate `(A_{<})^r d^{(2)}` of the
stage-order-2 defect vector is orthogonal to the quadrature weight vector `T.weights`. -/
def IsWeakStageOrderTwo {s : ℕ} (T : ButcherTableau s) : Prop :=
  ∀ r : ℕ, (∑ k : Fin s, T.weights k * ((strictMatrixMulVec T)^[r] (stageDefect2 T) k)) = 0

theorem isWeakStageOrderTwo_def {s : ℕ} (T : ButcherTableau s) :
    IsWeakStageOrderTwo T ↔
      ∀ r : ℕ, (∑ k : Fin s, T.weights k * ((strictMatrixMulVec T)^[r] (stageDefect2 T) k)) = 0 :=
  Iff.rfl

/-- `IsWeakStageOrderTwo T` holds if and only if `∀ r, alphaCoeff T r = 0`. -/
@[simp, grind =]
theorem isWeakStageOrderTwo_iff_alphaCoeff_eq_zero {s : ℕ} (T : ButcherTableau s) :
    IsWeakStageOrderTwo T ↔ ∀ r : ℕ, alphaCoeff T r = 0 := by
  refine ⟨fun h r ↦ by rw [alphaCoeff_def, h r, mul_zero], fun h r ↦ ?_⟩
  have hr := h r
  rw [alphaCoeff_def, mul_eq_zero] at hr
  exact hr.resolve_left (pow_ne_zero _ (by norm_num))

/-- Explicit 4-stage classical order-3 Butcher tableau with strictly positive weights
`![1/8, 3/8, 3/8, 1/8]` and distinct nodes `![0, 1/3, 2/3, 1]` satisfying `IsWeakStageOrderTwo`
(`stageDefect2 = ![0, -1/18, -2/9, 5/6]` is orthogonal to `b` and mapped to `0` by
`strictMatrixMulVec`), while having `coeffR wsoOrder3Tableau = 1 / 6 ≠ 0`. -/
noncomputable def wsoOrder3Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 3 | 2, 0 => 2 / 3 | 3, 0 => -5 | 3, 1 => 8 | 3, 2 => -2 | _, _ => 0
  weights := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
  nodes := ![0, 1 / 3, 2 / 3, 1]

theorem wsoOrder3Tableau_isExplicit : wsoOrder3Tableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [wsoOrder3Tableau]

theorem wsoOrder3Tableau_isNodeConsistent : wsoOrder3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_four]
  fin_cases i <;> (simp only [wsoOrder3Tableau, Matrix.of_apply, fin4_vals]; norm_num)

theorem wsoOrder3Tableau_isOrderThree : wsoOrder3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four, wsoOrder3Tableau, Matrix.of_apply, fin4_vals]; norm_num

/-- `wsoOrder3Tableau` satisfies `IsWeakStageOrderTwo`, yet is not classical stage-order-2
(`stageDefect2` is nonzero at stage `1`). -/
theorem wsoOrder3Tableau_isWeakStageOrderTwo :
    IsWeakStageOrderTwo wsoOrder3Tableau ∧ ¬ wsoOrder3Tableau.HasStageOrder 2 := by
  have hd : stageDefect2 wsoOrder3Tableau = ![0, -1 / 18, -2 / 9, 5 / 6] := by
    ext k; fin_cases k <;>
      (simp only [stageDefect2_def, strictMatrixMulVec_def, Fin.sum_univ_four, fin4_vals,
         wsoOrder3Tableau, Matrix.of_apply]
       norm_num)
  have ha1 : strictMatrixMulVec wsoOrder3Tableau (stageDefect2 wsoOrder3Tableau) = 0 := by
    ext k; rw [hd]; fin_cases k <;>
      (simp only [strictMatrixMulVec_def, Fin.sum_univ_four, fin4_vals, Pi.zero_apply,
         wsoOrder3Tableau, Matrix.of_apply]
       norm_num)
  have hiter_pos : ∀ n : ℕ,
      (strictMatrixMulVec wsoOrder3Tableau)^[n + 1] (stageDefect2 wsoOrder3Tableau) = 0 := by
    intro n; induction n with
    | zero => simpa using ha1
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext k; simp [strictMatrixMulVec_def]
  refine ⟨(isWeakStageOrderTwo_iff_alphaCoeff_eq_zero _).mpr fun r ↦ ?_, fun hso ↦ ?_⟩
  · rcases r with _ | r'
    · rw [alphaCoeff_zero, coeffQ_eq_one_sixth_of_isOrderThree wsoOrder3Tableau_isOrderThree,
        coeffR_eq_one_sixth_of_isExplicit_isOrderThree wsoOrder3Tableau_isExplicit
          wsoOrder3Tableau_isOrderThree, sub_self]
    · rw [alphaCoeff_def, hiter_pos r']; simp
  · have h1 := hso 1 2 (by omega) le_rfl
    rw [Fin.sum_univ_four] at h1
    simp only [wsoOrder3Tableau, Matrix.of_apply, fin4_vals] at h1
    norm_num at h1

/-- Counterexample refuting the claim `coeffR = 0` on classical order-3 WSO-2 tableaux:
`wsoOrder3Tableau` is explicit, node-consistent, classical order 3, and WSO-2, yet satisfies
`coeffR wsoOrder3Tableau = 1 / 6 ≠ 0`. -/
theorem wsoOrder3Tableau_coeffR_ne_zero :
    wsoOrder3Tableau.IsExplicit ∧ wsoOrder3Tableau.IsNodeConsistent ∧
      wsoOrder3Tableau.IsOrderThree ∧ IsWeakStageOrderTwo wsoOrder3Tableau ∧
      coeffR wsoOrder3Tableau = 1 / 6 ∧ coeffR wsoOrder3Tableau ≠ 0 :=
  ⟨wsoOrder3Tableau_isExplicit, wsoOrder3Tableau_isNodeConsistent, wsoOrder3Tableau_isOrderThree,
    wsoOrder3Tableau_isWeakStageOrderTwo.1,
    coeffR_eq_one_sixth_of_isExplicit_isOrderThree wsoOrder3Tableau_isExplicit
      wsoOrder3Tableau_isOrderThree,
    by rw [coeffR_eq_one_sixth_of_isExplicit_isOrderThree wsoOrder3Tableau_isExplicit
      wsoOrder3Tableau_isOrderThree]; norm_num⟩

/-- **Repaired WSO-2 Truncation Theorem**: for every `T` of classical order `p ≥ 2` satisfying
`IsWeakStageOrderTwo T`, if `secondMomentCoeff 1 w₁ = 0` and `secondMomentCoeff 2 w₂ = 0`, then
`truncationQuadFactor T w₁ w₂ lam m = 0` identically for all `lam : ℝ` and `m : ℕ` (for arbitrary
boundary weights `w₁ 0, w₂ 0`). -/
theorem wso2_truncationQuadFactor_eq_zero_of_secondMoment_zero {s : ℕ} {T : ButcherTableau s}
    (hOrd2 : T.IsOrderTwo) (hWSO : IsWeakStageOrderTwo T) {w₁ w₂ : Fin 5 → ℝ}
    (hσ1 : secondMomentCoeff 1 w₁ = 0) (hσ2 : secondMomentCoeff 2 w₂ = 0)
    (lam : ℝ) (m : ℕ) :
    truncationQuadFactor T w₁ w₂ lam m = 0 := by
  have hσ0 : secondMomentVec w₁ w₂ = fun _ ↦ 0 := by
    ext j; rcases j with _ | _ | _ | k <;> simp [hσ1, hσ2]
  have hα := (isWeakStageOrderTwo_iff_alphaCoeff_eq_zero T).mp hWSO
  rw [truncationQuadFactor_def, coeffP_eq_zero_of_isOrderTwo hOrd2, hσ0]
  simp [interiorStencilOp_iterate_zero, hα]

/-- Asymptotic $\mathcal{O}(\Delta t^3)$ local truncation error corollary for explicit
node-consistent classical order-2 (`p ≥ 2`) WSO-2 schemes paired with any consistent closures
`(w₁, w₂)` having vanishing second moments (`secondMomentCoeff 1 w₁ = 0`,
`secondMomentCoeff 2 w₂ = 0`), at every grid node `1 ≤ m`. -/
theorem wso2_localTruncationError_isBigO_of_secondMoment_zero {s : ℕ} {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hNode : T.IsNodeConsistent) (hOrd2 : T.IsOrderTwo)
    (hWSO : IsWeakStageOrderTwo T) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {w₁ w₂ : Fin 5 → ℝ} (hw : IsConsistentClosurePair w₁ w₂)
    (hσ1 : secondMomentCoeff 1 w₁ = 0) (hσ2 : secondMomentCoeff 2 w₂ = 0)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hpde : ∀ x t : ℝ, deriv (fun τ ↦ u (x, τ)) t + c * deriv (fun ξ ↦ u (ξ, t)) x = 0)
    (tₙ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (fun Δt ↦ localTruncationError T c w₁ w₂ (c * Δt / lam) Δt u tₙ m)
      =O[𝓝[>] (0 : ℝ)] (fun Δt ↦ Δt ^ 3) := by
  have hbigO := general_rk_boundary_truncation_isBigO hExp hNode hOrd2.isOrderOne hc hlam hw hu
    hpde tₙ hm
  have hlead : leadingTruncationCoeff T w₁ w₂ lam m = 0 := by
    rw [leadingTruncationCoeff_def,
      wso2_truncationQuadFactor_eq_zero_of_secondMoment_zero hOrd2 hWSO hσ1 hσ2 lam m, mul_zero]
  simpa [hlead] using hbigO

/-- Explaining the low-order numerical convergence observed for WSO-2 methods with standard
closures: because `secondMomentCoeff 1 standardStencil1 = -1 ≠ 0`, `wsoOrder3Tableau` paired with
`(standardStencil1, standardStencil2)` has nonzero `truncationQuadFactor` (`11 / 32 ≠ 0`) and
nonzero `leadingTruncationCoeff` (`11 / 8 ≠ 0`) at `lam = 1 / 2` and `m = 1`. -/
theorem wsoOrder3Tableau_standard_truncation_ne_zero :
    secondMomentCoeff 1 standardStencil1 = -1 ∧
      truncationQuadFactor wsoOrder3Tableau standardStencil1 standardStencil2 (1 / 2) 1 =
        11 / 32 ∧
      leadingTruncationCoeff wsoOrder3Tableau standardStencil1 standardStencil2 (1 / 2) 1 =
        11 / 8 ∧
      leadingTruncationCoeff wsoOrder3Tableau standardStencil1 standardStencil2 (1 / 2) 1 ≠ 0 := by
  have hσ1 : secondMomentCoeff 1 standardStencil1 = -1 := secondMomentCoeff_standardStencil1
  obtain ⟨hd1, -, hiter2, -⟩ := interiorStencilOp_standard_secondMomentVec
  have hα := (isWeakStageOrderTwo_iff_alphaCoeff_eq_zero _).mp
    wsoOrder3Tableau_isWeakStageOrderTwo.1
  have hb0 : betaCoeff wsoOrder3Tableau 0 = 1 / 2 := by
    rw [betaCoeff_def, Function.iterate_zero_apply]
    simp only [Fin.sum_univ_four]; norm_num [wsoOrder3Tableau]
  have hb1 : betaCoeff wsoOrder3Tableau 1 = -1 / 6 := by
    rw [betaCoeff_def, Function.iterate_one]
    simp only [strictMatrixMulVec_def, Fin.sum_univ_four, fin4_vals, wsoOrder3Tableau,
      Matrix.of_apply]
    norm_num
  have hA2c : (strictMatrixMulVec wsoOrder3Tableau)^[2] wsoOrder3Tableau.nodes = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    ext k; fin_cases k <;>
      (simp only [strictMatrixMulVec_def, Fin.sum_univ_four, fin4_vals, Pi.zero_apply,
         wsoOrder3Tableau, Matrix.of_apply]
       norm_num)
  have hb2 : betaCoeff wsoOrder3Tableau 2 = 0 := by rw [betaCoeff_def, hA2c]; simp
  have hb3 : betaCoeff wsoOrder3Tableau 3 = 0 := by
    rw [betaCoeff_def, Function.iterate_succ_apply' _ 2, hA2c]
    simp [strictMatrixMulVec_def]
  have hquad : truncationQuadFactor wsoOrder3Tableau standardStencil1 standardStencil2 (1 / 2) 1 =
      11 / 32 := by
    rw [truncationQuadFactor_def, coeffP_eq_zero_of_isOrderTwo
        wsoOrder3Tableau_isOrderThree.isOrderTwo,
      ButcherTableau.isOrderOne_iff.mp wsoOrder3Tableau_isOrderThree.isOrderOne,
      secondMomentVec_one, hσ1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hb0, hb1, hb2, hb3]
    simp only [hα, show 0 + 1 = 1 from rfl, show 1 + 1 = 2 from rfl, Function.iterate_one,
      hd1, hiter2, zero_mul, add_zero]
    norm_num
  have hlead : leadingTruncationCoeff wsoOrder3Tableau standardStencil1 standardStencil2 (1 / 2) 1 =
      11 / 8 := by
    rw [leadingTruncationCoeff_def, hquad]; norm_num
  exact ⟨hσ1, hquad, hlead, by rw [hlead]; norm_num⟩

end Papers.arxiv_2604_09183
