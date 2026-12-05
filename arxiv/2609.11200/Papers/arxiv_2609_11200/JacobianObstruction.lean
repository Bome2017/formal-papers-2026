module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Chang, QuanYu Tang, "Obstructions to
   Jacobi-Finiteness of Quivers with Potentials", arXiv:2609.11200,
   https://arxiv.org/abs/2609.11200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.CompletedPath.Potential
public import Papers.arxiv_2609_11200.CoarseMinimality
public import Papers.arxiv_2609_11200.MatrixGS

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Completed Jacobian Algebras, Potential-Order Estimates, and Return-Distance Obstructions

This module formalizes Section 4 (`sec:jacobian`) of Chang and Tang (`arXiv:2609.11200v1`),
specializing the completed matrix Golod--Shafarevich--Vinberg inequality from
`Papers.arxiv_2609_11200.MatrixGS` to completed Jacobian algebras of potentials on finite
`2`-acyclic quivers. All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_11200.potentialOrderMatrix`,
  `Papers.arxiv_2609_11200.potentialOrderMatrix_def`,
  `Papers.arxiv_2609_11200.potentialOrderMatrix_apply`,
  `Papers.arxiv_2609_11200.potentialOrderMatrix_nonneg`: the potential-order matrix
  `D_W(ρ)` of a potential `W`.
- `Papers.arxiv_2609_11200.relationIdealAlg_nonzeroCyclicDerivative_eq_jacobianIdealAlg`,
  `Papers.arxiv_2609_11200.relationIdeal_nonzeroCyclicDerivative_eq_jacobianIdeal`,
  `Papers.arxiv_2609_11200.relationOrderMatrix_nonzeroCyclicDerivative_eq_potentialOrderMatrix`:
  identification of the Jacobian ideal and `D_W(ρ)` with the relation ideal and relation-order
  matrix of the nonzero cyclic derivatives.
- `Papers.arxiv_2609_11200.potential_order`: the potential-dependent matrix inequality
  `1 ≤ (I - ρ Mᵀ + D_W(ρ)) H` for finite-dimensional completed Jacobian algebras.
- `Papers.arxiv_2609_11200.potentialOrderMatrix_le_pow_smul_arrowAdjMatrix`,
  `Papers.arxiv_2609_11200.potentialOrderMatrix_eq_pow_smul_arrowAdjMatrix`: the
  homogeneous-potential specialization `D_W(ρ) ≤ ρ ^ (d - 1) • M` (with equality when every cyclic
  derivative has exact order `d - 1`).
- `Papers.arxiv_2609_11200.potential_order_obstruction`,
  `Papers.arxiv_2609_11200.infinite_of_potential_order_obstruction`: potential-dependent
  obstruction to Jacobi-finiteness.
- `Papers.arxiv_2609_11200.return_order_le`,
  `Papers.arxiv_2609_11200.potentialOrderMatrix_le_returnMatrix`,
  `Papers.arxiv_2609_11200.vecMul_potentialOrderMatrix_le_returnObstructionMatrix`: the
  return-distance lower bound `ℓ_Q(a) ≤ ord_𝔪(∂_a W)` and entrywise dominance `D_W(ρ) ≤ C_Q(ρ)`.
- `Papers.arxiv_2609_11200.return_obstruction`,
  `Papers.arxiv_2609_11200.infinite_of_return_obstruction`: the potential-independent
  return-distance obstruction.
- `Papers.arxiv_2609_11200.coarse_obstruction`,
  `Papers.arxiv_2609_11200.infinite_of_coarse_obstruction`: the coarse quadratic obstruction.
- `Papers.arxiv_2609_11200.triCycle_potential_order_witness`,
  `Papers.arxiv_2609_11200.return_obstruction_witness_nine_three`: concrete `[Nontrivial]`
  non-vacuity witnesses on `Quiver.CirculantStepQuiver 3 1` and `Quiver.CirculantStepQuiver 9 3`.

## Source correspondence

- `20260910.tex` (`arXiv:2609.11200v1`):
   (lines 765--924), including ,
  , ,
  , ,
  , , and
  .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11200

open Quiver Quiver.CompletedPathAlgebra
open scoped Matrix

universe u v w

/-! ### Potential-order matrix and identification with nonzero cyclic relations -/

section PotentialOrderMatrix

/-- The potential-order matrix `D_W(ρ)` associated to a locally finite quiver `Q` and a potential
`W : CompletedPathAlgebra K Q`, with `(i, j)`-entry `∑ a : i ⟶ j, ρ ^ ord_𝔪(∂_a W)`. -/
noncomputable def potentialOrderMatrix (K : Type w) {Q : Type u} [Ring K] [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (W : CompletedPathAlgebra K Q) (ρ : ℝ) : Matrix Q Q ℝ :=
  Matrix.of fun i j ↦ ∑ a : i ⟶ j, Quiver.rhoPow ρ (mAdicOrder (cyclicDerivative a W))

/-- Definitional formula for `Papers.arxiv_2609_11200.potentialOrderMatrix`. -/
theorem potentialOrderMatrix_def (K : Type w) {Q : Type u} [Ring K] [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (W : CompletedPathAlgebra K Q) (ρ : ℝ) :
    potentialOrderMatrix K W ρ =
      Matrix.of fun i j ↦ ∑ a : i ⟶ j, Quiver.rhoPow ρ (mAdicOrder (cyclicDerivative a W)) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2609_11200.potentialOrderMatrix`. -/
@[simp, grind =]
theorem potentialOrderMatrix_apply (K : Type w) {Q : Type u} [Ring K] [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (W : CompletedPathAlgebra K Q) (ρ : ℝ) (i j : Q) :
    potentialOrderMatrix K W ρ i j =
      ∑ a : i ⟶ j, Quiver.rhoPow ρ (mAdicOrder (cyclicDerivative a W)) := by
  rw [potentialOrderMatrix_def, Matrix.of_apply]

/-- For `0 ≤ ρ`, every entry of `Papers.arxiv_2609_11200.potentialOrderMatrix` is nonnegative. -/
theorem potentialOrderMatrix_nonneg {K : Type w} {Q : Type u} [Ring K] [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (W : CompletedPathAlgebra K Q) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (i j : Q) : 0 ≤ potentialOrderMatrix K W ρ i j := by
  rw [potentialOrderMatrix_apply]
  exact Finset.sum_nonneg fun a _ ↦ Quiver.rhoPow_nonneg hρ _

/-- Discarding vanishing cyclic derivatives leaves the algebraic Jacobian ideal unchanged. -/
theorem relationIdealAlg_nonzeroCyclicDerivative_eq_jacobianIdealAlg
    {K : Type w} {Q : Type u} [Ring K] [Quiver.{v} Q] (W : CompletedPathAlgebra K Q) :
    relationIdealAlg K
        (fun a : {a : Σ i j : Q, i ⟶ j // cyclicDerivative a.2.2 W ≠ 0} ↦
          cyclicDerivative a.1.2.2 W) =
      jacobianIdealAlg K Q W := by
  let r : {a : Σ i j : Q, i ⟶ j // cyclicDerivative a.2.2 W ≠ 0} → CompletedPathAlgebra K Q :=
    fun a ↦ cyclicDerivative a.1.2.2 W
  refine le_antisymm
    ((relationIdealAlg_le_iff r (jacobianIdealAlg K Q W)).mpr fun a ↦
      cyclicDerivative_mem_jacobianIdealAlg a.1.2.2) ?_
  intro f hf
  change f ∈ (TwoSidedIdeal.span (Set.range fun a : Σ i j : Q, i ⟶ j ↦
    (cyclicDerivative a.2.2 W : CompletedPathAlgebra K Q))).asIdeal at hf
  rw [TwoSidedIdeal.mem_asIdeal] at hf
  induction hf using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    dsimp only
    by_cases h0 : cyclicDerivative a.2.2 W = 0
    · rw [h0]
      exact (relationIdealAlg K r).zero_mem
    · exact mem_relationIdealAlg r ⟨a, h0⟩
  | zero => exact (relationIdealAlg K r).zero_mem
  | add _ _ _ _ hx hy => exact (relationIdealAlg K r).add_mem hx hy
  | neg _ _ hx => exact (relationIdealAlg K r).neg_mem hx
  | left_absorb c _ _ hx => exact (relationIdealAlg K r).mul_mem_left c hx
  | right_absorb c _ _ hx => exact (relationIdealAlg K r).mul_mem_right c hx

/-- Discarding vanishing cyclic derivatives leaves the completed Jacobian ideal unchanged. -/
theorem relationIdeal_nonzeroCyclicDerivative_eq_jacobianIdeal
    {K : Type w} {Q : Type u} [Ring K] [Quiver.{v} Q] (W : CompletedPathAlgebra K Q) :
    relationIdeal K
        (fun a : {a : Σ i j : Q, i ⟶ j // cyclicDerivative a.2.2 W ≠ 0} ↦
          cyclicDerivative a.1.2.2 W) =
      jacobianIdeal K Q W := by
  rw [relationIdeal_def]
  exact congrArg Ideal.closure (relationIdealAlg_nonzeroCyclicDerivative_eq_jacobianIdealAlg W)

private lemma sum_subtype_eq_sum_ite {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] [Fintype {a : α // P a}] (f : α → M) :
    ∑ a : {a : α // P a}, f a.1 = ∑ a : α, if P a then f a else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ by simp [a.2]) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

/-- With `ρ ^ ⊤ = 0`, the relation-order matrix of the nonzero cyclic derivatives equals
`Papers.arxiv_2609_11200.potentialOrderMatrix`. -/
theorem relationOrderMatrix_nonzeroCyclicDerivative_eq_potentialOrderMatrix
    {K : Type w} {Q : Type u} [Ring K] [Quiver.{v} Q] [Finite Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (W : CompletedPathAlgebra K Q) (ρ : ℝ)
    [Fintype {a : Σ i j : Q, i ⟶ j // cyclicDerivative a.2.2 W ≠ 0}] :
    relationOrderMatrix K
        (fun a : {a : Σ i j : Q, i ⟶ j // cyclicDerivative a.2.2 W ≠ 0} ↦
          cyclicDerivative a.1.2.2 W)
        (fun a ↦ a.1.1) (fun a ↦ a.1.2.1) ρ =
      potentialOrderMatrix K W ρ := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  ext i j
  rw [relationOrderMatrix_apply, potentialOrderMatrix_apply,
    sum_subtype_eq_sum_ite (fun a : Σ i j : Q, i ⟶ j ↦ cyclicDerivative a.2.2 W ≠ 0)
      (fun a ↦ if a.1 = i ∧ a.2.1 = j then
        Quiver.rhoPow ρ (mAdicOrder (cyclicDerivative a.2.2 W)) else 0)]
  have hdrop :
      ∀ a : Σ i j : Q, i ⟶ j,
        (if cyclicDerivative a.2.2 W ≠ 0 then
          if a.1 = i ∧ a.2.1 = j then
            Quiver.rhoPow ρ (mAdicOrder (cyclicDerivative a.2.2 W))
          else 0
        else 0) =
        if a.1 = i ∧ a.2.1 = j then
          Quiver.rhoPow ρ (mAdicOrder (cyclicDerivative a.2.2 W))
        else 0 := by
    intro a
    by_cases h0 : cyclicDerivative a.2.2 W = 0
    · simp [h0, mAdicOrder_zero, Quiver.rhoPow_top]
    · simp [h0]
  simp_rw [hdrop, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end PotentialOrderMatrix

/-! ### Potential-dependent matrix inequality and obstruction -/

section PotentialOrder

/-- **Theorem (`theorem:potential-order` / `eq:potential-order`)**: if `Q` is a finite `2`-acyclic
quiver and `CompletedJacobianAlgebra K Q W` is finite-dimensional over `K`, then for every
`0 < ρ < 1` there exists `H : Q → ℝ` with `∀ i, 1 ≤ H i` and
`∀ i, 1 ≤ ((1 - ρ • Mᵀ + D_W(ρ)) *ᵥ H) i`. -/
theorem potential_order {K : Type w} {Q : Type u} [Field K] [Quiver.{v} Q] [Fintype Q]
    [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)] (hQ : Quiver.IsTwoAcyclic Q)
    (W : CompletedPathAlgebra K Q) [FiniteDimensional K (CompletedJacobianAlgebra K Q W)]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ H : Q → ℝ, (∀ i, 1 ≤ H i) ∧
      ∀ i, 1 ≤ ((1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + potentialOrderMatrix K W ρ) *ᵥ H) i := by
  classical
  let Λ := {a : Σ i j : Q, i ⟶ j // cyclicDerivative a.2.2 W ≠ 0}
  let r : Λ → CompletedPathAlgebra K Q := fun a ↦ cyclicDerivative a.1.2.2 W
  let iEnd : Λ → Q := fun a ↦ a.1.1
  let jEnd : Λ → Q := fun a ↦ a.1.2.1
  have hrel : relationIdeal K r = jacobianIdeal K Q W :=
    relationIdeal_nonzeroCyclicDerivative_eq_jacobianIdeal W
  have hfd : FiniteDimensional K (CompletedPathAlgebra K Q ⧸ relationIdeal K r) :=
    Module.Finite.equiv (Ideal.quotientEquivAlgOfEq K hrel.symm).toLinearEquiv
  have hgs := completed_matrix_gs (K := K) (Q := Q) (r := r) (iEnd := iEnd) (jEnd := jEnd)
    (fun a ↦ cyclicDerivative_mem_arrowIdealPow_two_of_isTwoAcyclic hQ a.1.2.2 W)
    (fun a ↦ a.2)
    (fun a ↦ by
      change vertexIdempotent K a.1.1 * cyclicDerivative a.1.2.2 W *
        vertexIdempotent K a.1.2.1 = cyclicDerivative a.1.2.2 W
      rw [vertexIdempotent_mul_cyclicDerivative, cyclicDerivative_mul_vertexIdempotent])
    hρ0 hρ1
  rwa [relationOrderMatrix_nonzeroCyclicDerivative_eq_potentialOrderMatrix W ρ] at hgs

/-- Homogeneous-potential upper bound: if every cyclic derivative of `W` lies in
`arrowIdealPow K Q (d - 1)`, then `D_W(ρ) ≤ ρ ^ (d - 1) • M` entrywise for `0 ≤ ρ ≤ 1`. -/
theorem potentialOrderMatrix_le_pow_smul_arrowAdjMatrix {K : Type w} {Q : Type u} [Ring K]
    [Quiver.{v} Q] [∀ i j : Q, Fintype (i ⟶ j)] {W : CompletedPathAlgebra K Q} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {d : ℕ}
    (hW : ∀ {i j : Q} (a : i ⟶ j), cyclicDerivative a W ∈ arrowIdealPow K Q (d - 1))
    (i j : Q) :
    potentialOrderMatrix K W ρ i j ≤ (ρ ^ (d - 1) • Quiver.arrowAdjMatrix Q ℝ) i j := by
  rw [potentialOrderMatrix_apply, Matrix.smul_apply, Quiver.arrowAdjMatrix_apply, smul_eq_mul]
  calc
    ∑ a : i ⟶ j, Quiver.rhoPow ρ (mAdicOrder (cyclicDerivative a W))
        ≤ ∑ _a : i ⟶ j, Quiver.rhoPow ρ ((d - 1 : ℕ) : ℕ∞) :=
          Finset.sum_le_sum fun a _ ↦
            Quiver.rhoPow_antitone hρ0 hρ1 (natCast_le_mAdicOrder_iff.mpr (hW a))
    _ = ρ ^ (d - 1) * (Fintype.card (i ⟶ j) : ℝ) := by
          rw [Quiver.rhoPow_coe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Homogeneous-potential equality: if every cyclic derivative of `W` has exact `𝔪`-adic order
`d - 1`, then `D_W(ρ) = ρ ^ (d - 1) • M`. -/
theorem potentialOrderMatrix_eq_pow_smul_arrowAdjMatrix {K : Type w} {Q : Type u} [Ring K]
    [Quiver.{v} Q] [∀ i j : Q, Fintype (i ⟶ j)] {W : CompletedPathAlgebra K Q} {d : ℕ}
    (hW : ∀ {i j : Q} (a : i ⟶ j), mAdicOrder (cyclicDerivative a W) = ((d - 1 : ℕ) : ℕ∞))
    (ρ : ℝ) :
    potentialOrderMatrix K W ρ = ρ ^ (d - 1) • Quiver.arrowAdjMatrix Q ℝ := by
  ext i j
  rw [potentialOrderMatrix_apply, Matrix.smul_apply, Quiver.arrowAdjMatrix_apply, smul_eq_mul]
  simp only [hW, Quiver.rhoPow_coe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Corollary (`corollary:potential-order-obstruction`)**: if `Q` is a nonempty finite
`2`-acyclic quiver and there exist `0 < ρ < 1` and a strictly positive vector `u : Q → ℝ` with
`u ᵥ* (1 - ρ • Mᵀ + D_W(ρ)) ≤ 0`, then `CompletedJacobianAlgebra K Q W` is not
finite-dimensional over `K`. -/
theorem potential_order_obstruction {K : Type w} {Q : Type u} [Field K] [Quiver.{v} Q] [Fintype Q]
    [Nonempty Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)] (hQ : Quiver.IsTwoAcyclic Q)
    (W : CompletedPathAlgebra K Q) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : Q → ℝ}
    (hu : ∀ i, 0 < u i)
    (hle : Matrix.vecMul u
      (1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + potentialOrderMatrix K W ρ) ≤ 0) :
    ¬ FiniteDimensional K (CompletedJacobianAlgebra K Q W) := by
  intro _
  obtain ⟨H, hH1, hHM⟩ := potential_order hQ W hρ0 hρ1
  have hdot :
      u ⬝ᵥ ((1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + potentialOrderMatrix K W ρ) *ᵥ H) ≤ 0 :=
    Matrix.dotProduct_mulVec u _ H ▸ Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hle j) (by linarith [hH1 j])
  change ∑ i, u i *
      ((1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + potentialOrderMatrix K W ρ) *ᵥ H) i ≤ 0 at hdot
  linarith [Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty,
    Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ le_mul_of_one_le_right (hu i).le (hHM i)]

/-- Infinitude form of `Papers.arxiv_2609_11200.potential_order_obstruction`. -/
theorem infinite_of_potential_order_obstruction {K : Type w} {Q : Type u} [Field K] [Quiver.{v} Q]
    [Fintype Q] [Nonempty Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (hQ : Quiver.IsTwoAcyclic Q) (W : CompletedPathAlgebra K Q) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {u : Q → ℝ} (hu : ∀ i, 0 < u i)
    (hle : Matrix.vecMul u
      (1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + potentialOrderMatrix K W ρ) ≤ 0) :
    Infinite (CompletedJacobianAlgebra K Q W) := by
  refine not_finite_iff_infinite.mp fun _ ↦
    potential_order_obstruction hQ W hρ0 hρ1 hu hle ?_
  let _ := Fintype.ofFinite (CompletedJacobianAlgebra K Q W)
  exact (Module.Finite.iff_fg.mpr ⟨Finset.univ, by simp⟩).equiv Submodule.topEquiv

end PotentialOrder

/-! ### Return-distance and coarse quadratic obstructions -/

section ReturnAndCoarseObstruction

/-- **Lemma (`lemma:return-order`)**: for every arrow `a` and every potential `W`, the directed
return distance bounds the `𝔪`-adic order of the cyclic derivative from below:
`Quiver.returnDist a ≤ mAdicOrder (cyclicDerivative a W)`. -/
theorem return_order_le {K : Type w} {Q : Type u} [Ring K] [Quiver.{v} Q] {i j : Q}
    (a : i ⟶ j) (W : CompletedPathAlgebra K Q) :
    Quiver.returnDist a ≤ mAdicOrder (cyclicDerivative a W) :=
  returnDist_le_mAdicOrder_cyclicDerivative a W

/-- Entrywise comparison `D_W(ρ) ≤ C_Q(ρ)` for `0 ≤ ρ ≤ 1`. -/
theorem potentialOrderMatrix_le_returnMatrix {K : Type w} {Q : Type u} [Ring K] [Quiver.{v} Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (W : CompletedPathAlgebra K Q) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (i j : Q) :
    potentialOrderMatrix K W ρ i j ≤ Quiver.returnMatrix Q ρ i j := by
  rw [potentialOrderMatrix_apply, Quiver.returnMatrix_apply]
  exact Finset.sum_le_sum fun a _ ↦ Quiver.rhoPow_antitone hρ0 hρ1 (return_order_le a W)

/-- Left multiplication by a nonnegative vector preserves the entrywise dominance
`1 - ρ • Mᵀ + D_W(ρ) ≤ returnObstructionMatrix Q ρ` for `0 ≤ ρ ≤ 1`. -/
theorem vecMul_potentialOrderMatrix_le_returnObstructionMatrix {K : Type w} {Q : Type u} [Ring K]
    [Quiver.{v} Q] [Fintype Q] [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (W : CompletedPathAlgebra K Q) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {u : Q → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    Matrix.vecMul u (1 - ρ • (Quiver.arrowAdjMatrix Q ℝ)ᵀ + potentialOrderMatrix K W ρ) ≤
      Matrix.vecMul u (returnObstructionMatrix Q ρ) := by
  intro j
  simp only [Matrix.vecMul_apply_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hu i)
  rw [returnObstructionMatrix_def]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  linarith [potentialOrderMatrix_le_returnMatrix W hρ0 hρ1 i j]

/-- **Theorem (`theorem:return-obstruction` / `eq:return-obstruction`)**: if `Q` is a nonempty
finite `2`-acyclic quiver and there exist `0 < ρ < 1` and a strictly positive vector `u : Q → ℝ`
with `u ᵥ* returnObstructionMatrix Q ρ ≤ 0`, then `CompletedJacobianAlgebra K Q W` is not
finite-dimensional over `K` for every field `K` and every potential `W`. -/
theorem return_obstruction {Q : Type u} [Quiver.{v} Q] [Fintype Q] [Nonempty Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (hQ : Quiver.IsTwoAcyclic Q) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {u : Q → ℝ} (hu : ∀ i, 0 < u i)
    (hle : Matrix.vecMul u (returnObstructionMatrix Q ρ) ≤ 0)
    (K : Type w) [Field K] (W : CompletedPathAlgebra K Q) :
    ¬ FiniteDimensional K (CompletedJacobianAlgebra K Q W) :=
  potential_order_obstruction hQ W hρ0 hρ1 hu
    ((vecMul_potentialOrderMatrix_le_returnObstructionMatrix W hρ0.le hρ1.le
      fun i ↦ (hu i).le).trans hle)

/-- Infinitude form of `Papers.arxiv_2609_11200.return_obstruction`. -/
theorem infinite_of_return_obstruction {Q : Type u} [Quiver.{v} Q] [Fintype Q] [Nonempty Q]
    [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)] (hQ : Quiver.IsTwoAcyclic Q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : Q → ℝ} (hu : ∀ i, 0 < u i)
    (hle : Matrix.vecMul u (returnObstructionMatrix Q ρ) ≤ 0)
    (K : Type w) [Field K] (W : CompletedPathAlgebra K Q) :
    Infinite (CompletedJacobianAlgebra K Q W) :=
  infinite_of_potential_order_obstruction hQ W hρ0 hρ1 hu
    ((vecMul_potentialOrderMatrix_le_returnObstructionMatrix W hρ0.le hρ1.le
      fun i ↦ (hu i).le).trans hle)

/-- **Corollary (`corollary:coarse-obstruction` / `eq:coarse-obstruction`)**: if `Q` is a nonempty
finite `2`-acyclic quiver and there exist `0 < ρ < 1` and a strictly positive vector `u : Q → ℝ`
with `u ᵥ* coarseObstructionMatrix Q ρ ≤ 0`, then `CompletedJacobianAlgebra K Q W` is not
finite-dimensional over `K` for every field `K` and every potential `W`. -/
theorem coarse_obstruction {Q : Type u} [Quiver.{v} Q] [Fintype Q] [Nonempty Q] [DecidableEq Q]
    [∀ i j : Q, Fintype (i ⟶ j)] (hQ : Quiver.IsTwoAcyclic Q) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {u : Q → ℝ} (hu : ∀ i, 0 < u i)
    (hle : Matrix.vecMul u (coarseObstructionMatrix Q ρ) ≤ 0)
    (K : Type w) [Field K] (W : CompletedPathAlgebra K Q) :
    ¬ FiniteDimensional K (CompletedJacobianAlgebra K Q W) :=
  return_obstruction hQ hρ0 hρ1 hu
    ((vecMul_returnObstructionMatrix_le_coarseObstructionMatrix hQ hρ0.le hρ1.le
      fun i ↦ (hu i).le).trans hle) K W

/-- Infinitude form of `Papers.arxiv_2609_11200.coarse_obstruction`. -/
theorem infinite_of_coarse_obstruction {Q : Type u} [Quiver.{v} Q] [Fintype Q] [Nonempty Q]
    [DecidableEq Q] [∀ i j : Q, Fintype (i ⟶ j)] (hQ : Quiver.IsTwoAcyclic Q) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : Q → ℝ} (hu : ∀ i, 0 < u i)
    (hle : Matrix.vecMul u (coarseObstructionMatrix Q ρ) ≤ 0)
    (K : Type w) [Field K] (W : CompletedPathAlgebra K Q) :
    Infinite (CompletedJacobianAlgebra K Q W) :=
  infinite_of_return_obstruction hQ hρ0 hρ1 hu
    ((vecMul_returnObstructionMatrix_le_coarseObstructionMatrix hQ hρ0.le hρ1.le
      fun i ↦ (hu i).le).trans hle) K W

end ReturnAndCoarseObstruction

/-! ### Concrete `[Nontrivial]` non-vacuity witnesses -/

section Witnesses

private lemma triCycle_hom_target_eq {i j : CirculantStepQuiver 3 1} (e : i ⟶ j) :
    j = ⟨⟨(i.val.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩⟩ := by
  have he := e.2
  have hs : e.1.1 = 0 := by omega
  ext
  dsimp only
  omega

private lemma triCycle_hom_subsingleton {i j : CirculantStepQuiver 3 1} (e₁ e₂ : i ⟶ j) :
    e₁ = e₂ :=
  (Quiver.isSimplyLaced_circulantStepQuiver (n := 3) (k := 1) (by omega) i j).elim e₁ e₂

private lemma triCycle_path_length_two_eq {v₁ v₂ v₀ : CirculantStepQuiver 3 1}
    (e₁ : v₁ ⟶ v₂) (e₂ : v₂ ⟶ v₀) (r : _root_.Quiver.Path v₁ v₀) (hr : r.length = 2) :
    r = e₁.toPath.comp e₂.toPath := by
  cases r with
  | nil => simp at hr
  | @cons m _ p d₂ =>
    cases p with
    | nil => simp at hr
    | @cons m' _ q d₁ =>
      cases q with
      | nil =>
        have hm : m = v₂ := (triCycle_hom_target_eq d₁).trans (triCycle_hom_target_eq e₁).symm
        subst hm
        obtain rfl : d₁ = e₁ := triCycle_hom_subsingleton d₁ e₁
        obtain rfl : d₂ = e₂ := triCycle_hom_subsingleton d₂ e₂
        rfl
      | cons _ _ =>
        simp at hr

private lemma triCycle_cyclicDerivative_eq {v₀ v₁ v₂ : CirculantStepQuiver 3 1}
    (h10 : v₁ ≠ v₀) (h20 : v₂ ≠ v₀) (e₀ : v₀ ⟶ v₁) (e₁ : v₁ ⟶ v₂) (e₂ : v₂ ⟶ v₀) :
    cyclicDerivative e₀
        (ofPath ⟨v₀, v₀, (e₀.toPath.comp e₁.toPath).comp e₂.toPath⟩ :
          CompletedPathAlgebra ℚ (CirculantStepQuiver 3 1)) =
      ofPath ⟨v₁, v₀, e₁.toPath.comp e₂.toPath⟩ := by
  let W : CompletedPathAlgebra ℚ (CirculantStepQuiver 3 1) :=
    ofPath ⟨v₀, v₀, (e₀.toPath.comp e₁.toPath).comp e₂.toPath⟩
  change cyclicDerivative e₀ W = ofPath ⟨v₁, v₀, e₁.toPath.comp e₂.toPath⟩
  ext y
  by_cases hy1 : y.1 = v₁
  · by_cases hy2 : y.2.1 = v₀
    · obtain ⟨s, t, r⟩ := y
      dsimp only at hy1 hy2
      obtain rfl := hy1.symm
      obtain rfl := hy2.symm
      rw [coeff_cyclicDerivative_of_endpoints]
      by_cases hlen : r.length = 2
      · obtain rfl := triCycle_path_length_two_eq e₁ e₂ r hlen
        rw [ofPath_eq_single, coeff_single_same]
        have hsplit : ∀ m : Fin ((e₁.toPath.comp e₂.toPath).length + 1),
            coeff ⟨((e₁.toPath.comp e₂.toPath).splitRight m.1 (Nat.lt_succ_iff.mp m.2)).1,
                ((e₁.toPath.comp e₂.toPath).splitRight m.1 (Nat.lt_succ_iff.mp m.2)).1,
                ((e₁.toPath.comp e₂.toPath).splitRight m.1 (Nat.lt_succ_iff.mp m.2)).2.2.comp
                  (e₀.toPath.comp ((e₁.toPath.comp e₂.toPath).splitRight m.1
                    (Nat.lt_succ_iff.mp m.2)).2.1)⟩ W =
              if m = ⟨0, Nat.succ_pos _⟩ then (1 : ℚ) else 0 := by
          intro m
          rcases m with ⟨m, hm⟩
          have hm_le : m ≤ 2 := by simp at hm; omega
          interval_cases m
          · simp only [↓reduceIte]
            rw [_root_.Quiver.Path.splitRight_zero]
            dsimp only
            rw [_root_.Quiver.Path.nil_comp, ← _root_.Quiver.Path.comp_assoc,
              show W = ofPath ⟨v₀, v₀, (e₀.toPath.comp e₁.toPath).comp e₂.toPath⟩ from rfl,
              ofPath_eq_single, coeff_single_same]
          · simp only [Fin.mk.injEq, Nat.one_ne_zero, ↓reduceIte]
            rw [show W = ofPath ⟨v₀, v₀, (e₀.toPath.comp e₁.toPath).comp e₂.toPath⟩ from rfl,
              ofPath_eq_single, coeff_single_of_ne]
            intro heq
            have hfst := congrArg Sigma.fst heq
            dsimp only at hfst
            have hs := _root_.Quiver.Path.splitRight_comp e₁.toPath e₂.toPath
              (by rw [_root_.Quiver.Path.length_comp]; exact Nat.le_add_left _ _)
            have h1 : ((e₁.toPath.comp e₂.toPath).splitRight 1 (by simp)).1 = v₂ := by
              simpa only [_root_.Quiver.Path.length_toPath] using congrArg Sigma.fst hs
            exact h20 (h1.symm.trans hfst)
          · simp only [Fin.mk.injEq, OfNat.ofNat_ne_zero, ↓reduceIte]
            rw [show W = ofPath ⟨v₀, v₀, (e₀.toPath.comp e₁.toPath).comp e₂.toPath⟩ from rfl,
              ofPath_eq_single, coeff_single_of_ne]
            intro heq
            have hfst := congrArg Sigma.fst heq
            dsimp only at hfst
            have h2' : ((e₁.toPath.comp e₂.toPath).splitRight 2 (by simp)).1 = v₁ := by
              simpa only [show (e₁.toPath.comp e₂.toPath).length = 2 by simp] using
                congrArg Sigma.fst
                  (_root_.Quiver.Path.splitRight_self (e₁.toPath.comp e₂.toPath) le_rfl)
            exact h10 (h2'.symm.trans hfst)
        simp only [hsplit, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [ofPath_eq_single, coeff_single_of_ne]
        · refine Finset.sum_eq_zero fun m _ ↦ ?_
          dsimp only
          rw [show W = ofPath ⟨v₀, v₀, (e₀.toPath.comp e₁.toPath).comp e₂.toPath⟩ from rfl,
            ofPath_eq_single, coeff_single_of_ne]
          intro heq
          have hlen' :=
            congrArg (fun z : TauCeti.Quiver.TotalPath (CirculantStepQuiver 3 1) ↦ z.2.2.length)
              heq
          simp only [_root_.Quiver.Path.length_comp, _root_.Quiver.Path.length_toPath,
            _root_.Quiver.Path.length_splitRight_snd, _root_.Quiver.Path.length_splitRight_fst]
            at hlen'
          have hm := Nat.lt_succ_iff.mp m.2
          omega
        · intro heq
          have hlen' :=
            congrArg (fun z : TauCeti.Quiver.TotalPath (CirculantStepQuiver 3 1) ↦ z.2.2.length)
              heq
          exact hlen (by simpa using hlen')
    · rw [coeff_cyclicDerivative_of_snd_ne e₀ W hy2, ofPath_eq_single, coeff_single_of_ne]
      intro heq
      exact hy2 (congrArg (fun z : TauCeti.Quiver.TotalPath (CirculantStepQuiver 3 1) ↦ z.2.1) heq)
  · rw [coeff_cyclicDerivative_of_fst_ne e₀ W hy1, ofPath_eq_single, coeff_single_of_ne]
    intro heq
    exact hy1 (congrArg Sigma.fst heq)

private lemma finiteDimensional_quotient_of_arrowIdealPow_two_le
    {Q : Type u} [Quiver.{v} Q] [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    {I : Ideal (CompletedPathAlgebra ℚ Q)} [I.IsTwoSided] (hI : arrowIdealPow ℚ Q 2 ≤ I) :
    FiniteDimensional ℚ (CompletedPathAlgebra ℚ Q ⧸ I) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : ∀ i j : Q, Fintype (i ⟶ j) := fun i j ↦ Fintype.ofFinite (i ⟶ j)
  let π := Ideal.Quotient.mk I
  let sV : Finset (CompletedPathAlgebra ℚ Q ⧸ I) :=
    Finset.univ.image fun v : Q ↦ π (vertexIdempotent ℚ v)
  let sA : Finset (CompletedPathAlgebra ℚ Q ⧸ I) :=
    Finset.univ.image fun a : Σ i j : Q, i ⟶ j ↦ π (ofArrow a.2.2)
  refine (Module.Finite.iff_fg.mpr ⟨sV ∪ sA, eq_top_iff.mpr fun x _ ↦ ?_⟩).equiv Submodule.topEquiv
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  let f₀ : CompletedPathAlgebra ℚ Q :=
    ∑ v : Q, coeff ⟨v, v, _root_.Quiver.Path.nil⟩ f • vertexIdempotent ℚ v
  let f₁ : CompletedPathAlgebra ℚ Q :=
    ∑ a : Σ i j : Q, i ⟶ j, coeff ⟨a.1, a.2.1, a.2.2.toPath⟩ f • ofArrow a.2.2
  have hmem : f - (f₀ + f₁) ∈ arrowIdealPow ℚ Q 2 := by
    rw [mem_arrowIdealPow_iff]
    intro p hp
    rw [coeff_sub, coeff_add, sub_eq_zero]
    rcases show p.2.2.length = 0 ∨ p.2.2.length = 1 by omega with h0 | h1
    · obtain ⟨s, t, r⟩ := p
      dsimp only at h0
      cases r with
      | nil =>
        have hf0 : coeff ⟨s, s, _root_.Quiver.Path.nil⟩ f₀ =
            coeff ⟨s, s, _root_.Quiver.Path.nil⟩ f := by
          simp only [f₀, coeff_sum, coeff_smul, vertexIdempotent_eq_single]
          rw [Finset.sum_eq_single s]
          · simp
          · intro v _ hvs
            rw [coeff_single_of_ne (fun h ↦ hvs (congrArg Sigma.fst h).symm), smul_zero]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        have hf1 : coeff ⟨s, s, _root_.Quiver.Path.nil⟩ f₁ = 0 := by
          simp only [f₁, coeff_sum, coeff_smul, ofArrow_eq_ofPath, ofPath_eq_single]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [coeff_single_of_ne (fun h ↦ by
            have := congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.2.length) h
            simp at this), smul_zero]
        rw [hf0, hf1, add_zero]
      | cons _ _ => simp at h0
    · obtain ⟨s, t, r⟩ := p
      dsimp only at h1
      cases r with
      | nil => simp at h1
      | @cons m _ q e =>
        cases q with
        | nil =>
          have hf0 : coeff ⟨s, t, _root_.Quiver.Path.nil.cons e⟩ f₀ = 0 := by
            simp only [f₀, coeff_sum, coeff_smul, vertexIdempotent_eq_single]
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            rw [coeff_single_of_ne (fun h ↦ by
              have := congrArg (fun z : TauCeti.Quiver.TotalPath Q ↦ z.2.2.length) h
              simp at this), smul_zero]
          have hf1 : coeff ⟨s, t, _root_.Quiver.Path.nil.cons e⟩ f₁ =
              coeff ⟨s, t, _root_.Quiver.Path.nil.cons e⟩ f := by
            simp only [f₁, coeff_sum, coeff_smul, ofArrow_eq_ofPath, ofPath_eq_single]
            rw [Finset.sum_eq_single (⟨s, t, e⟩ : Σ i j : Q, i ⟶ j)]
            · simp [_root_.Quiver.Hom.toPath]
            · intro a _ hne
              rw [coeff_single_of_ne (fun h ↦ hne (by
                obtain ⟨i, j, b⟩ := a
                obtain ⟨rfl, hrest⟩ := Sigma.mk.inj h
                obtain ⟨rfl, hp'⟩ := Sigma.mk.inj (eq_of_heq hrest)
                have hpath : _root_.Quiver.Path.nil.cons e = b.toPath := eq_of_heq hp'
                have hbe : e = b := eq_of_heq (_root_.Quiver.Path.hom_heq_of_cons_eq_cons hpath)
                subst hbe
                rfl)), smul_zero]
            · intro ha; exact absurd (Finset.mem_univ _) ha
          rw [hf0, hf1, zero_add]
        | cons _ _ => simp at h1
  have hmk_eq : π f =
      (∑ v : Q, coeff ⟨v, v, _root_.Quiver.Path.nil⟩ f • π (vertexIdempotent ℚ v)) +
      (∑ a : Σ i j : Q, i ⟶ j, coeff ⟨a.1, a.2.1, a.2.2.toPath⟩ f • π (ofArrow a.2.2)) := by
    have hq : π f = π (f₀ + f₁) :=
      sub_eq_zero.mp ((map_sub π f (f₀ + f₁)).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hI hmem)))
    have hsmul : ∀ (c : ℚ) (g : CompletedPathAlgebra ℚ Q), π (c • g) = c • π g := fun c g ↦ by
      change (Ideal.Quotient.mkₐ ℚ I) (c • g) = c • (Ideal.Quotient.mkₐ ℚ I) g
      exact map_smul (Ideal.Quotient.mkₐ ℚ I) c g
    rw [hq, map_add, map_sum, map_sum]
    simp_rw [hsmul]
  rw [hmk_eq]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ v))))))
    (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))

/-- Concrete `[Nontrivial]` non-vacuity witness for `Papers.arxiv_2609_11200.potential_order`:
on the `2`-acyclic oriented `3`-cycle `Quiver.CirculantStepQuiver 3 1` over `ℚ` with the cubic
`3`-cycle potential `W`, the completed Jacobian algebra is nontrivial and finite-dimensional over
`ℚ`, and satisfies the conclusion of `Papers.arxiv_2609_11200.potential_order` at `ρ = 1 / 2`. -/
theorem triCycle_potential_order_witness :
    let Q := Quiver.CirculantStepQuiver 3 1
    let a₀ : (⟨0⟩ : Q) ⟶ ⟨1⟩ := ⟨⟨0, by decide⟩, by decide⟩
    let a₁ : (⟨1⟩ : Q) ⟶ ⟨2⟩ := ⟨⟨0, by decide⟩, by decide⟩
    let a₂ : (⟨2⟩ : Q) ⟶ ⟨0⟩ := ⟨⟨0, by decide⟩, by decide⟩
    let W : CompletedPathAlgebra ℚ Q :=
      ofPath ⟨⟨0⟩, ⟨0⟩, (a₀.toPath.comp a₁.toPath).comp a₂.toPath⟩
    Nontrivial (CompletedJacobianAlgebra ℚ Q W) ∧
      FiniteDimensional ℚ (CompletedJacobianAlgebra ℚ Q W) ∧
      ∃ H : Q → ℝ, (∀ i, 1 ≤ H i) ∧
        ∀ i, 1 ≤ ((1 - (1 / 2 : ℝ) • (Quiver.arrowAdjMatrix Q ℝ)ᵀ +
          potentialOrderMatrix ℚ W (1 / 2)) *ᵥ H) i := by
  dsimp only
  set Q := Quiver.CirculantStepQuiver 3 1
  set a₀ : (⟨0⟩ : Q) ⟶ ⟨1⟩ := ⟨⟨0, by decide⟩, by decide⟩
  set a₁ : (⟨1⟩ : Q) ⟶ ⟨2⟩ := ⟨⟨0, by decide⟩, by decide⟩
  set a₂ : (⟨2⟩ : Q) ⟶ ⟨0⟩ := ⟨⟨0, by decide⟩, by decide⟩
  set W : CompletedPathAlgebra ℚ Q :=
    ofPath ⟨⟨0⟩, ⟨0⟩, (a₀.toPath.comp a₁.toPath).comp a₂.toPath⟩
  have h2 : Quiver.IsTwoAcyclic Q := Quiver.isTwoAcyclic_circulantStepQuiver (by omega)
  have hd₀ : cyclicDerivative a₀ W = ofPath ⟨⟨1⟩, ⟨0⟩, a₁.toPath.comp a₂.toPath⟩ :=
    triCycle_cyclicDerivative_eq (by decide) (by decide) a₀ a₁ a₂
  have hW_rot₁ : ∀ {i j : Q} (a : i ⟶ j),
      cyclicDerivative a W =
        cyclicDerivative a
          (ofPath ⟨⟨1⟩, ⟨1⟩, (a₁.toPath.comp a₂.toPath).comp a₀.toPath⟩ :
            CompletedPathAlgebra ℚ Q) := by
    intro i j a
    have hW1 : W = (ofPath ⟨⟨1⟩, ⟨0⟩, a₁.toPath.comp a₂.toPath⟩ : CompletedPathAlgebra ℚ Q) *
        ofArrow a₀ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp, ← _root_.Quiver.Path.comp_assoc]
    have hW2 : (ofPath ⟨⟨1⟩, ⟨1⟩, (a₁.toPath.comp a₂.toPath).comp a₀.toPath⟩ :
        CompletedPathAlgebra ℚ Q) =
        ofArrow a₀ * ofPath ⟨⟨1⟩, ⟨0⟩, a₁.toPath.comp a₂.toPath⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    rw [hW1, hW2, cyclicDerivative_ofArrow_mul_ofPath_comm]
  have hd₁ : cyclicDerivative a₁ W = ofPath ⟨⟨2⟩, ⟨1⟩, a₂.toPath.comp a₀.toPath⟩ := by
    rw [hW_rot₁ a₁]
    exact triCycle_cyclicDerivative_eq (by decide) (by decide) a₁ a₂ a₀
  have hd₂ : cyclicDerivative a₂ W = ofPath ⟨⟨0⟩, ⟨2⟩, a₀.toPath.comp a₁.toPath⟩ := by
    rw [hW_rot₁ a₂]
    have h1 : (ofPath ⟨⟨1⟩, ⟨1⟩, (a₁.toPath.comp a₂.toPath).comp a₀.toPath⟩ :
        CompletedPathAlgebra ℚ Q) =
        ofPath ⟨⟨2⟩, ⟨1⟩, a₂.toPath.comp a₀.toPath⟩ * ofArrow a₁ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp, ← _root_.Quiver.Path.comp_assoc]
    have h2' : (ofPath ⟨⟨2⟩, ⟨2⟩, (a₂.toPath.comp a₀.toPath).comp a₁.toPath⟩ :
        CompletedPathAlgebra ℚ Q) =
        ofArrow a₁ * ofPath ⟨⟨2⟩, ⟨1⟩, a₂.toPath.comp a₀.toPath⟩ := by
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    rw [h1, ← cyclicDerivative_ofArrow_mul_ofPath_comm, ← h2']
    exact triCycle_cyclicDerivative_eq (by decide) (by decide) a₂ a₀ a₁
  have hmul_mem : ∀ (a b : Σ i j : Q, i ⟶ j),
      (ofArrow a.2.2 : CompletedPathAlgebra ℚ Q) * ofArrow b.2.2 ∈ jacobianIdeal ℚ Q W := by
    rintro ⟨i, j, e⟩ ⟨i', j', e'⟩
    by_cases hcomp : j' = i
    · subst hcomp
      have hi : j' = ⟨⟨(i'.val.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩⟩ :=
        triCycle_hom_target_eq e'
      have hj : j = ⟨⟨(j'.val.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩⟩ :=
        triCycle_hom_target_eq e
      rcases i' with ⟨⟨k, hk⟩⟩
      interval_cases k
      · obtain rfl : j' = ⟨1⟩ := by simpa using hi
        obtain rfl : j = ⟨2⟩ := by simpa using hj
        obtain rfl : e' = a₀ := triCycle_hom_subsingleton e' a₀
        obtain rfl : e = a₁ := triCycle_hom_subsingleton e a₁
        rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
        exact hd₂ ▸ cyclicDerivative_mem_jacobianIdeal a₂
      · obtain rfl : j' = ⟨2⟩ := by simpa using hi
        obtain rfl : j = ⟨0⟩ := by simpa using hj
        obtain rfl : e' = a₁ := triCycle_hom_subsingleton e' a₁
        obtain rfl : e = a₂ := triCycle_hom_subsingleton e a₂
        rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
        exact hd₀ ▸ cyclicDerivative_mem_jacobianIdeal a₀
      · obtain rfl : j' = ⟨0⟩ := by simpa using hi
        obtain rfl : j = ⟨1⟩ := by simpa using hj
        obtain rfl : e' = a₂ := triCycle_hom_subsingleton e' a₂
        obtain rfl : e = a₀ := triCycle_hom_subsingleton e a₀
        rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
        exact hd₁ ▸ cyclicDerivative_mem_jacobianIdeal a₁
    · rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable hcomp]
      exact (jacobianIdeal ℚ Q W).zero_mem
  have hpow2 : arrowIdealPow ℚ Q 2 ≤ jacobianIdeal ℚ Q W := by
    intro f hf
    have hf1 : f ∈ arrowIdeal ℚ Q := arrowIdealPow_le_arrowIdealPow (by omega : 1 ≤ 2) hf
    rw [eq_sum_ofArrow_mul_tailArrow hf1]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    have hta : tailArrow a.2.2 f ∈ arrowIdeal ℚ Q :=
      tailArrow_mem_arrowIdealPow_of_mem_succ a.2.2 hf
    rw [eq_sum_ofArrow_mul_tailArrow hta, Finset.mul_sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [← mul_assoc]
    exact (jacobianIdeal ℚ Q W).mul_mem_right _ (hmul_mem a b)
  have hnt : Nontrivial (CompletedJacobianAlgebra ℚ Q W) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    have h1 : (1 : CompletedPathAlgebra ℚ Q) ∈ arrowIdealPow ℚ Q 2 :=
      jacobianIdeal_le_arrowIdealPow_two_of_isTwoAcyclic h2 W (Submodule.eq_top_iff'.mp htop 1)
    have h0 := mem_arrowIdealPow_iff.mp h1 ⟨⟨0⟩, ⟨0⟩, _root_.Quiver.Path.nil⟩ (by simp)
    simp [coeff_one] at h0
  have hfd : FiniteDimensional ℚ (CompletedJacobianAlgebra ℚ Q W) :=
    finiteDimensional_quotient_of_arrowIdealPow_two_le hpow2
  exact ⟨hnt, hfd, potential_order h2 W (by norm_num) (by norm_num)⟩

/-- Concrete `[Nontrivial]` non-vacuity witness for `Papers.arxiv_2609_11200.return_obstruction`
and `Papers.arxiv_2609_11200.infinite_of_return_obstruction` on the sparse `9`-vertex quiver
`Quiver.CirculantStepQuiver 9 3`. -/
theorem return_obstruction_witness_nine_three (K : Type w) [Field K]
    (W : CompletedPathAlgebra K (Quiver.CirculantStepQuiver 9 3)) :
    Nontrivial (Quiver.CirculantStepQuiver 9 3) ∧
      Nontrivial (CompletedJacobianAlgebra K (Quiver.CirculantStepQuiver 9 3) W) ∧
      ¬ FiniteDimensional K (CompletedJacobianAlgebra K (Quiver.CirculantStepQuiver 9 3) W) ∧
      Infinite (CompletedJacobianAlgebra K (Quiver.CirculantStepQuiver 9 3) W) := by
  have : Nonempty (Quiver.CirculantStepQuiver 9 3) := ⟨⟨0⟩⟩
  have h2 : Quiver.IsTwoAcyclic (Quiver.CirculantStepQuiver 9 3) :=
    Quiver.isTwoAcyclic_circulantStepQuiver (by omega)
  have hle : Matrix.vecMul (fun _ : Quiver.CirculantStepQuiver 9 3 ↦ (1 : ℝ))
      (returnObstructionMatrix (Quiver.CirculantStepQuiver 9 3) (1 / 2)) ≤ 0 := by
    rw [vecMul_one_returnObstructionMatrix_circulantStepQuiver_nine_three]
  have hntA : Nontrivial (CompletedJacobianAlgebra K (Quiver.CirculantStepQuiver 9 3) W) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    have h1 := jacobianIdeal_le_arrowIdealPow_two_of_isTwoAcyclic h2 W
      (Submodule.eq_top_iff'.mp htop 1)
    have h0 := mem_arrowIdealPow_iff.mp h1 ⟨⟨0⟩, ⟨0⟩, _root_.Quiver.Path.nil⟩ (by simp)
    simp [coeff_one] at h0
  exact ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, hntA,
    return_obstruction h2 (by norm_num) (by norm_num) (fun _ ↦ one_pos) hle K W,
    infinite_of_return_obstruction h2 (by norm_num) (by norm_num) (fun _ ↦ one_pos) hle K W⟩

end Witnesses

end Papers.arxiv_2609_11200
