module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Qian Qin, Guanyang Wang,
   "Spectral Gap for the Binary Fixed-Margin Swap Chain", arXiv:2606.22636,
   https://arxiv.org/abs/2606.22636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22636.Defs
public import Papers.arxiv_2606_22636.CountSector
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.GibbsAveraging

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Row Reduced Model and Identification of the Count Chain

Formalization of Section 5.1 and Lemma 5.4 (`lem:count-id`) of Weibo Fu, Qian Qin, and
Guanyang Wang, *Spectral Gap for the Binary Fixed-Margin Swap Chain*, `arXiv:2606.22636`:

- `ThreeRowState`, `partA`, `partB`, `countA`, `countB`: reduced three-row state space `(P, Q, d)`.
- `threeRowProj`, `threeRowSumOp`, `threeRowKernel`: conditional expectation projections `P_i`
  and three-row heat-bath kernel `K_3 = (1 / 3) (P_0 + P_1 + P_2)`.
- `fixedMarginThreeRowEquiv`, `reindex_heatBathMatrix_threeRow`,
  `spectralGap_heatBathMatrix_threeRow_eq`: equivalence with `FixedMarginSpace r c` for `m = 3`.
- `countShiftTotal`, `countShift`, `card_orderedPartition3`, `card_countShift_fibre`,
  `countShift_surjective`, `blockMass_uniformDist_countShift`, `l2Inner_comp_countShift`,
  `threeRowProj_mulVec_comp_countShift`, `threeRowKernel_mulVec_comp_countShift`,
  `threeRowKernel_l2Inner_le_of_countDependent`: Lemma 5.4 count-chain identification.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_22636

open Finset Matrix ProbabilityTheory

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

private lemma fin3_sum_cyclic_nat (f : Fin 3 → ℕ) (i : Fin 3) :
    f i + f (i + 1) + f (i + 2) = f 0 + f 1 + f 2 := by
  rcases fin3_cases i with rfl | rfl | rfl <;> simp <;> omega

/-! ## Part 1: Three-Row Reduced Model `(P, Q, d)` -/

/-- The reduced three-row state space of ordered 3-partitions of `P` and `Q` satisfying
`|A_i| - |B_i| = d i` for every `i : Fin 3`. -/
abbrev ThreeRowState (P Q : Type*) [Fintype P] [Fintype Q]
    (d : Fin 3 → ℤ) : Type _ :=
  {ω : (P → Fin 3) × (Q → Fin 3) // ∀ i : Fin 3,
    ((Finset.univ.filter (fun u ↦ ω.1 u = i)).card : ℤ) -
      ((Finset.univ.filter (fun v ↦ ω.2 v = i)).card : ℤ) = d i}

section ReducedModelParts

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- The `i`-th part `A_i ⊆ P` of a three-row state `ω`. -/
def partA {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) : Finset P :=
  Finset.univ.filter (fun u ↦ ω.1.1 u = i)

/-- Definitional equation for `partA`. -/
theorem partA_def {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) :
    partA ω = fun i ↦ Finset.univ.filter (fun u ↦ ω.1.1 u = i) := by rfl

/-- The `i`-th part `B_i ⊆ Q` of a three-row state `ω`. -/
def partB {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) : Finset Q :=
  Finset.univ.filter (fun v ↦ ω.1.2 v = i)

/-- Definitional equation for `partB`. -/
theorem partB_def {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) :
    partB ω = fun i ↦ Finset.univ.filter (fun v ↦ ω.1.2 v = i) := by rfl

/-- The cardinality `a_i = |A_i|` of the `i`-th part of `P`. -/
def countA {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) : ℕ := (partA ω i).card

/-- Definitional equation for `countA`. -/
theorem countA_def {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) :
    countA ω = fun i ↦ (partA ω i).card := by rfl

/-- The cardinality `b_i = |B_i|` of the `i`-th part of `Q`. -/
def countB {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) : ℕ := (partB ω i).card

/-- Definitional equation for `countB`. -/
theorem countB_def {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) :
    countB ω = fun i ↦ (partB ω i).card := by rfl

/-- Membership characterization for `partA`. -/
@[simp] theorem mem_partA_iff {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) (u : P) :
    u ∈ partA ω i ↔ ω.1.1 u = i := by simp [partA]

/-- Membership characterization for `partB`. -/
@[simp] theorem mem_partB_iff {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) (v : Q) :
    v ∈ partB ω i ↔ ω.1.2 v = i := by simp [partB]

/-- Distinct parts `A_i` and `A_j` are disjoint. -/
theorem disjoint_partA {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (partA ω i) (partA ω j) :=
  Finset.disjoint_left.mpr fun u hui huj ↦
    h ((mem_partA_iff ω i u).mp hui ▸ (mem_partA_iff ω j u).mp huj)

/-- Distinct parts `B_i` and `B_j` are disjoint. -/
theorem disjoint_partB {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (partB ω i) (partB ω j) :=
  Finset.disjoint_left.mpr fun v hvi hvj ↦
    h ((mem_partB_iff ω i v).mp hvi ▸ (mem_partB_iff ω j v).mp hvj)

/-- The constraint `|A_i| - |B_i| = d i` for every `ω : ThreeRowState P Q d`. -/
theorem countA_sub_countB {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) :
    (countA ω i : ℤ) - (countB ω i : ℤ) = d i := ω.2 i

/-- The cardinalities `countA ω i` sum to `|P|`. -/
theorem sum_countA {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) :
    ∑ i : Fin 3, countA ω i = Fintype.card P := by
  classical
  rw [← Finset.card_univ, show (Finset.univ : Finset P) = Finset.univ.biUnion (partA ω) by
    ext u; simp [mem_partA_iff], Finset.card_biUnion fun _ _ _ _ hij ↦ disjoint_partA ω hij]; rfl

/-- The cardinalities `countB ω i` sum to `|Q|`. -/
theorem sum_countB {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) :
    ∑ i : Fin 3, countB ω i = Fintype.card Q := by
  classical
  rw [← Finset.card_univ, show (Finset.univ : Finset Q) = Finset.univ.biUnion (partB ω) by
    ext v; simp [mem_partB_iff], Finset.card_biUnion fun _ _ _ _ hij ↦ disjoint_partB ω hij]; rfl

/-- Whenever `ThreeRowState P Q d` is nonempty, `∑ i, d i = |P| - |Q|`. -/
theorem sum_d_eq_of_nonempty {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)] :
    ∑ i : Fin 3, d i = (Fintype.card P : ℤ) - (Fintype.card Q : ℤ) := by
  obtain ⟨ω⟩ := ‹Nonempty (ThreeRowState P Q d)›
  rw [show ∑ i : Fin 3, d i = (∑ i, (countA ω i : ℤ)) - ∑ i, (countB ω i : ℤ) by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (countA_sub_countB ω i).symm,
    ← Nat.cast_sum, ← Nat.cast_sum, sum_countA ω, sum_countB ω]

end ReducedModelParts

/-! ## Conditional Expectation Projections and Three-Row Heat-Bath Kernel -/

/-- The conditional expectation projection `P_i = E[· | A_i, B_i]` on `ThreeRowState P Q d`. -/
noncomputable def threeRowProj (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) (i : Fin 3) :
    Matrix (ThreeRowState P Q d) (ThreeRowState P Q d) ℝ :=
  ProbabilityTheory.gibbsKernel (uniformDist (ThreeRowState P Q d))
    (fun ω ↦ (partA ω i, partB ω i))

/-- Definitional equation for `threeRowProj`. -/
theorem threeRowProj_def (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) (i : Fin 3) :
    threeRowProj P Q d i = ProbabilityTheory.gibbsKernel
      (uniformDist (ThreeRowState P Q d)) (fun ω ↦ (partA ω i, partB ω i)) := by rfl

/-- Entrywise evaluation of `threeRowProj`. -/
theorem threeRowProj_apply (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) (i : Fin 3)
    (ω₁ ω₂ : ThreeRowState P Q d) :
    threeRowProj P Q d i ω₁ ω₂ =
      if (partA ω₂ i, partB ω₂ i) = (partA ω₁ i, partB ω₁ i) then
        uniformDist (ThreeRowState P Q d) ω₂ / blockMass (uniformDist (ThreeRowState P Q d))
          (fun ω ↦ (partA ω i, partB ω i)) (partA ω₁ i, partB ω₁ i)
      else 0 := ProbabilityTheory.gibbsKernel_apply _ _ ω₁ ω₂

/-- The sum operator `P_0 + P_1 + P_2` on `ThreeRowState P Q d`. -/
noncomputable def threeRowSumOp (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) :
    Matrix (ThreeRowState P Q d) (ThreeRowState P Q d) ℝ :=
  ∑ i : Fin 3, threeRowProj P Q d i

/-- Definitional equation for `threeRowSumOp`. -/
theorem threeRowSumOp_def (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) :
    threeRowSumOp P Q d = ∑ i : Fin 3, threeRowProj P Q d i := by rfl

/-- The three-row heat-bath kernel `K_3 = (1 / 3) (P_0 + P_1 + P_2)`. -/
noncomputable def threeRowKernel (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) :
    Matrix (ThreeRowState P Q d) (ThreeRowState P Q d) ℝ :=
  (1 / 3 : ℝ) • threeRowSumOp P Q d

/-- Definitional equation for `threeRowKernel`. -/
theorem threeRowKernel_def (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) :
    threeRowKernel P Q d = (1 / 3 : ℝ) • threeRowSumOp P Q d := by rfl

/-- Entrywise evaluation of `threeRowKernel`. -/
theorem threeRowKernel_apply (P Q : Type*) [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] (d : Fin 3 → ℤ) (ω₁ ω₂ : ThreeRowState P Q d) :
    threeRowKernel P Q d ω₁ ω₂ = (1 / 3 : ℝ) * ∑ i : Fin 3, threeRowProj P Q d i ω₁ ω₂ := by
  simp [threeRowKernel_def, threeRowSumOp_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

section ReducedModelOperators

variable {P Q : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- Each projection `threeRowProj P Q d i` is row-stochastic. -/
theorem isStochasticMatrix_threeRowProj (d : Fin 3 → ℤ) [Nonempty (ThreeRowState P Q d)]
    (i : Fin 3) : IsStochasticMatrix (threeRowProj P Q d i) :=
  ProbabilityTheory.isStochasticMatrix_gibbsKernel (uniformDist_pos (ThreeRowState P Q d)) _

/-- Each projection `threeRowProj P Q d i` is reversible with respect to the uniform law. -/
theorem isReversibleMeasure_threeRowProj (d : Fin 3 → ℤ) (i : Fin 3) :
    IsReversibleMeasure (threeRowProj P Q d i) (uniformDist (ThreeRowState P Q d)) :=
  ProbabilityTheory.isReversibleMeasure_gibbsKernel (uniformDist (ThreeRowState P Q d)) _

/-- Each projection `threeRowProj P Q d i` is idempotent. -/
theorem threeRowProj_mul_self (d : Fin 3 → ℤ) [Nonempty (ThreeRowState P Q d)] (i : Fin 3) :
    threeRowProj P Q d i * threeRowProj P Q d i = threeRowProj P Q d i :=
  ProbabilityTheory.gibbsKernel_mul_self (uniformDist_pos (ThreeRowState P Q d)) _

/-- Each projection `threeRowProj P Q d i` is self-adjoint in `L^2(π)`. -/
theorem l2Inner_threeRowProj_mulVec (d : Fin 3 → ℤ) (i : Fin 3)
    (f g : ThreeRowState P Q d → ℝ) :
    l2Inner (uniformDist (ThreeRowState P Q d)) (threeRowProj P Q d i *ᵥ f) g =
      l2Inner (uniformDist (ThreeRowState P Q d)) f (threeRowProj P Q d i *ᵥ g) :=
  ProbabilityTheory.l2Inner_gibbsKernel_mulVec (uniformDist (ThreeRowState P Q d)) _ f g

/-- Idempotence and self-adjointness give `⟪f, P_i f⟫ = ⟪P_i f, P_i f⟫`. -/
theorem l2Inner_self_threeRowProj_eq (d : Fin 3 → ℤ) [Nonempty (ThreeRowState P Q d)]
    (i : Fin 3) (f : ThreeRowState P Q d → ℝ) :
    l2Inner (uniformDist (ThreeRowState P Q d)) f (threeRowProj P Q d i *ᵥ f) =
      l2Inner (uniformDist (ThreeRowState P Q d))
        (threeRowProj P Q d i *ᵥ f) (threeRowProj P Q d i *ᵥ f) := by
  conv_lhs => rw [← threeRowProj_mul_self d i, ← Matrix.mulVec_mulVec]
  rw [← l2Inner_threeRowProj_mulVec]

/-- The three-row heat-bath kernel `threeRowKernel` is row-stochastic. -/
theorem isStochasticMatrix_threeRowKernel (d : Fin 3 → ℤ) [Nonempty (ThreeRowState P Q d)] :
    IsStochasticMatrix (threeRowKernel P Q d) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun ω₁ ω₂ ↦ by
    rw [threeRowKernel_apply]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      (isStochasticMatrix_threeRowProj d i).nonneg ω₁ ω₂), fun ω₁ ↦ by
    simp only [threeRowKernel_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp [fun i ↦ (isStochasticMatrix_threeRowProj d i).row_sum ω₁]⟩

/-- The three-row heat-bath kernel `threeRowKernel` is reversible for the uniform law. -/
theorem isReversibleMeasure_threeRowKernel (d : Fin 3 → ℤ) :
    IsReversibleMeasure (threeRowKernel P Q d) (uniformDist (ThreeRowState P Q d)) := by
  rw [isReversibleMeasure_iff]; intro ω₁ ω₂
  rw [threeRowKernel_apply, threeRowKernel_apply, mul_left_comm _ (1 / 3 : ℝ),
    mul_left_comm _ (1 / 3 : ℝ)]
  congr 1; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (isReversibleMeasure_iff _ _).mp (isReversibleMeasure_threeRowProj d i) ω₁ ω₂

/-- The sum operator `threeRowSumOp` is self-adjoint in `L^2(π)`. -/
theorem l2Inner_threeRowSumOp_mulVec (d : Fin 3 → ℤ) (f g : ThreeRowState P Q d → ℝ) :
    l2Inner (uniformDist (ThreeRowState P Q d)) (threeRowSumOp P Q d *ᵥ f) g =
      l2Inner (uniformDist (ThreeRowState P Q d)) f (threeRowSumOp P Q d *ᵥ g) := by
  refine l2Inner_mulVec_eq ((isReversibleMeasure_iff _ _).mpr fun ω₁ ω₂ ↦ ?_) f g
  simp only [threeRowSumOp_def, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (isReversibleMeasure_iff _ _).mp (isReversibleMeasure_threeRowProj d i) ω₁ ω₂

/-- The three-row heat-bath kernel `threeRowKernel` is self-adjoint in `L^2(π)`. -/
theorem l2Inner_threeRowKernel_mulVec (d : Fin 3 → ℤ) (f g : ThreeRowState P Q d → ℝ) :
    l2Inner (uniformDist (ThreeRowState P Q d)) (threeRowKernel P Q d *ᵥ f) g =
      l2Inner (uniformDist (ThreeRowState P Q d)) f (threeRowKernel P Q d *ᵥ g) :=
  l2Inner_mulVec_eq (isReversibleMeasure_threeRowKernel d) f g

/-- Quadratic form identity `⟪f, K_3 f⟫ = (1 / 3) ∑_i ⟪P_i f, P_i f⟫`. -/
theorem l2Inner_threeRowKernel_eq_third_sum (d : Fin 3 → ℤ)
    [Nonempty (ThreeRowState P Q d)] (f : ThreeRowState P Q d → ℝ) :
    l2Inner (uniformDist (ThreeRowState P Q d)) f (threeRowKernel P Q d *ᵥ f) =
      (1 / 3 : ℝ) * ∑ i : Fin 3,
        l2Inner (uniformDist (ThreeRowState P Q d))
          (threeRowProj P Q d i *ᵥ f) (threeRowProj P Q d i *ᵥ f) := by
  rw [threeRowKernel_def, threeRowSumOp_def, Matrix.smul_mulVec, Matrix.sum_mulVec,
    l2Inner_comm, l2Inner_smul_left]
  congr 1
  rw [show l2Inner (uniformDist (ThreeRowState P Q d)) (∑ i : Fin 3, threeRowProj P Q d i *ᵥ f) f =
      ∑ i : Fin 3, l2Inner (uniformDist (ThreeRowState P Q d)) (threeRowProj P Q d i *ᵥ f) f by
    simp only [l2Inner_def, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [l2Inner_comm, l2Inner_self_threeRowProj_eq]

end ReducedModelOperators

/-! ## Equivalence with `FixedMarginSpace r c` for `m = 3` -/

section FixedMarginEquiv

/-- The set `P` of columns with column sum `1`. -/
abbrev ColSumOne {n : ℕ} (c : Fin n → ℕ) : Type := {j : Fin n // c j = 1}

/-- The set `Q` of columns with column sum `2`. -/
abbrev ColSumTwo {n : ℕ} (c : Fin n → ℕ) : Type := {j : Fin n // c j = 2}

/-- The reduced row difference `d_i = r_i - |{j | c_j = 3}| - |{j | c_j = 2}|`. -/
def threeRowDiff {n : ℕ} (r : Fin 3 → ℕ) (c : Fin n → ℕ) (i : Fin 3) : ℤ :=
  (r i : ℤ) - ((Finset.univ.filter (fun j ↦ c j = 3)).card : ℤ) -
    ((Finset.univ.filter (fun j ↦ c j = 2)).card : ℤ)

/-- Definitional equation for `threeRowDiff`. -/
theorem threeRowDiff_def {n : ℕ} (r : Fin 3 → ℕ) (c : Fin n → ℕ) :
    threeRowDiff r c = fun i ↦ (r i : ℤ) - ((Finset.univ.filter (fun j ↦ c j = 3)).card : ℤ) -
      ((Finset.univ.filter (fun j ↦ c j = 2)).card : ℤ) := by rfl

/-- Evaluation of `threeRowDiff` at a row index. -/
theorem threeRowDiff_apply {n : ℕ} (r : Fin 3 → ℕ) (c : Fin n → ℕ) (i : Fin 3) :
    threeRowDiff r c i = (r i : ℤ) - ((Finset.univ.filter (fun j ↦ c j = 3)).card : ℤ) -
      ((Finset.univ.filter (fun j ↦ c j = 2)).card : ℤ) := by rfl

private lemma colSum_le_three {n : ℕ} (X : Matrix (Fin 3) (Fin n) Bool) (j : Fin n) :
    colSum X j ≤ 3 := by
  rw [colSum_apply, Fin.sum_univ_three]; cases X 0 j <;> cases X 1 j <;> cases X 2 j <;> decide

private lemma colSum_zero_eq_false {n : ℕ} {X : Matrix (Fin 3) (Fin n) Bool} {j : Fin n}
    (h : colSum X j = 0) (i : Fin 3) : X i j = false := by
  rw [colSum_apply, Fin.sum_univ_three] at h
  fin_cases i <;> cases h0 : X 0 j <;> cases h1 : X 1 j <;> cases h2 : X 2 j <;> simp_all

private lemma colSum_three_eq_true {n : ℕ} {X : Matrix (Fin 3) (Fin n) Bool} {j : Fin n}
    (h : colSum X j = 3) (i : Fin 3) : X i j = true := by
  rw [colSum_apply, Fin.sum_univ_three] at h
  fin_cases i <;> cases h0 : X 0 j <;> cases h1 : X 1 j <;> cases h2 : X 2 j <;> simp_all

private def uniqueTrueRow {n : ℕ} (X : Matrix (Fin 3) (Fin n) Bool) (j : Fin n) : Fin 3 :=
  if X 0 j then 0 else if X 1 j then 1 else 2

private lemma uniqueTrueRow_eq_iff {n : ℕ} {X : Matrix (Fin 3) (Fin n) Bool} {j : Fin n}
    (h : colSum X j = 1) (i : Fin 3) : uniqueTrueRow X j = i ↔ X i j = true := by
  rw [colSum_apply, Fin.sum_univ_three] at h; rw [uniqueTrueRow]
  fin_cases i <;> cases h0 : X 0 j <;> cases h1 : X 1 j <;> cases h2 : X 2 j <;> simp_all

private def uniqueFalseRow {n : ℕ} (X : Matrix (Fin 3) (Fin n) Bool) (j : Fin n) : Fin 3 :=
  if !X 0 j then 0 else if !X 1 j then 1 else 2

private lemma uniqueFalseRow_eq_iff {n : ℕ} {X : Matrix (Fin 3) (Fin n) Bool} {j : Fin n}
    (h : colSum X j = 2) (i : Fin 3) : uniqueFalseRow X j = i ↔ X i j = false := by
  rw [colSum_apply, Fin.sum_univ_three] at h; rw [uniqueFalseRow]
  fin_cases i <;> cases h0 : X 0 j <;> cases h1 : X 1 j <;> cases h2 : X 2 j <;> simp_all

private lemma card_subtype_filter_eq_sum {n : ℕ} {p q : Fin n → Prop}
    [DecidablePred p] [DecidablePred q] (f : {j : Fin n // p j} → Prop) [DecidablePred f]
    (hiff : ∀ j : {j : Fin n // p j}, f j ↔ q j.1) :
    ((Finset.univ.filter f).card : ℤ) = ∑ j : Fin n, if p j ∧ q j then (1 : ℤ) else 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
  refine Finset.sum_nbij Subtype.val
    (fun u hu ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, u.2, (hiff u).mp (Finset.mem_filter.mp hu).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2.1⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hiff ⟨j, _⟩).mpr (Finset.mem_filter.mp hj).2.2⟩, rfl⟩)
    (fun _ _ ↦ by simp)

private lemma rowSum_three_decomp {n : ℕ} {c : Fin n → ℕ}
    (X : Matrix (Fin 3) (Fin n) Bool) (hcol : ∀ j : Fin n, colSum X j = c j) (i : Fin 3) :
    (rowSum X i : ℤ) =
      ((Finset.univ.filter (fun u : ColSumOne c ↦ uniqueTrueRow X u.1 = i)).card : ℤ) -
        ((Finset.univ.filter (fun v : ColSumTwo c ↦ uniqueFalseRow X v.1 = i)).card : ℤ) +
        ((Finset.univ.filter (fun j : Fin n ↦ c j = 2)).card : ℤ) +
        ((Finset.univ.filter (fun j : Fin n ↦ c j = 3)).card : ℤ) := by
  have h1 := card_subtype_filter_eq_sum (p := fun j ↦ c j = 1) (q := fun j ↦ X i j = true)
    (fun u ↦ uniqueTrueRow X u.1 = i) (fun u ↦ uniqueTrueRow_eq_iff ((hcol u.1).trans u.2) i)
  have h2 := card_subtype_filter_eq_sum (p := fun j ↦ c j = 2) (q := fun j ↦ X i j = false)
    (fun v ↦ uniqueFalseRow X v.1 = i) (fun v ↦ uniqueFalseRow_eq_iff ((hcol v.1).trans v.2) i)
  have hcard : ∀ k : ℕ, ((Finset.univ.filter (fun j : Fin n ↦ c j = k)).card : ℤ) =
      ∑ j : Fin n, if c j = k then (1 : ℤ) else 0 := fun k ↦ by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp
  rw [show (rowSum X i : ℤ) = ∑ j : Fin n, if X i j then (1 : ℤ) else 0 by
      rw [rowSum_apply, Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp,
    h1, h2, hcard 2, hcard 3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcj : c j ≤ 3 := (hcol j).symm ▸ colSum_le_three X j
  rcases (show c j = 0 ∨ c j = 1 ∨ c j = 2 ∨ c j = 3 by omega) with h0 | h1' | h2' | h3'
  · simp [h0, colSum_zero_eq_false ((hcol j).trans h0) i]
  · cases X i j <;> simp [h1']
  · cases X i j <;> simp [h2']
  · simp [h3', colSum_three_eq_true ((hcol j).trans h3') i]

private def threeRowToMatrix {n : ℕ} {r : Fin 3 → ℕ} {c : Fin n → ℕ}
    (ω : ThreeRowState (ColSumOne c) (ColSumTwo c) (threeRowDiff r c)) :
    Matrix (Fin 3) (Fin n) Bool :=
  Matrix.of fun i j ↦
    if h1 : c j = 1 then decide (ω.1.1 ⟨j, h1⟩ = i)
    else if h2 : c j = 2 then decide (ω.1.2 ⟨j, h2⟩ ≠ i) else decide (c j = 3)

private lemma colSum_threeRowToMatrix {n : ℕ} {r : Fin 3 → ℕ} {c : Fin n → ℕ}
    (hc : ∀ j : Fin n, c j ≤ 3)
    (ω : ThreeRowState (ColSumOne c) (ColSumTwo c) (threeRowDiff r c)) (j : Fin n) :
    colSum (threeRowToMatrix ω) j = c j := by
  rw [colSum_apply, Fin.sum_univ_three]
  rcases (show c j = 0 ∨ c j = 1 ∨ c j = 2 ∨ c j = 3 by have := hc j; omega) with
    h0 | h1 | h2 | h3
  · simp [threeRowToMatrix, h0]
  · simp only [threeRowToMatrix, Matrix.of_apply, h1, ↓reduceDIte]
    rcases fin3_cases (ω.1.1 ⟨j, h1⟩) with h | h | h <;> simp [h]
  · simp only [threeRowToMatrix, Matrix.of_apply, h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
    rcases fin3_cases (ω.1.2 ⟨j, h2⟩) with h | h | h <;> simp [h]
  · simp [threeRowToMatrix, h3]

private lemma uniqueTrueRow_threeRowToMatrix {n : ℕ} {r : Fin 3 → ℕ} {c : Fin n → ℕ}
    (hc : ∀ j : Fin n, c j ≤ 3)
    (ω : ThreeRowState (ColSumOne c) (ColSumTwo c) (threeRowDiff r c)) (u : ColSumOne c) :
    uniqueTrueRow (threeRowToMatrix ω) u.1 = ω.1.1 u :=
  (uniqueTrueRow_eq_iff ((colSum_threeRowToMatrix hc ω u.1).trans u.2) _).mpr
    (by simp [threeRowToMatrix, u.2])

private lemma uniqueFalseRow_threeRowToMatrix {n : ℕ} {r : Fin 3 → ℕ} {c : Fin n → ℕ}
    (hc : ∀ j : Fin n, c j ≤ 3)
    (ω : ThreeRowState (ColSumOne c) (ColSumTwo c) (threeRowDiff r c)) (v : ColSumTwo c) :
    uniqueFalseRow (threeRowToMatrix ω) v.1 = ω.1.2 v :=
  (uniqueFalseRow_eq_iff ((colSum_threeRowToMatrix hc ω v.1).trans v.2) _).mpr
    (by simp [threeRowToMatrix, v.2])

/-- Equivalence between `FixedMarginSpace r c` (for `m = 3`) and the reduced three-row state
space `ThreeRowState (ColSumOne c) (ColSumTwo c) (threeRowDiff r c)`. -/
noncomputable def fixedMarginThreeRowEquiv {n : ℕ} (r : Fin 3 → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] :
    FixedMarginSpace r c ≃ ThreeRowState (ColSumOne c) (ColSumTwo c) (threeRowDiff r c) where
  toFun X :=
    ⟨(fun u ↦ uniqueTrueRow X.1 u.1, fun v ↦ uniqueFalseRow X.1 v.1), fun i ↦ by
      have h := rowSum_three_decomp X.1 X.2.2 i
      rw [X.2.1 i] at h; rw [threeRowDiff_apply]; linarith⟩
  invFun ω :=
    have hc : ∀ j : Fin n, c j ≤ 3 :=
      let ⟨X₀⟩ := ‹Nonempty (FixedMarginSpace r c)›
      fun j ↦ (X₀.2.2 j).symm ▸ colSum_le_three X₀.1 j
    ⟨threeRowToMatrix ω, fun i ↦ by
      have h := rowSum_three_decomp (threeRowToMatrix ω) (colSum_threeRowToMatrix hc ω) i
      simp_rw [uniqueTrueRow_threeRowToMatrix hc ω, uniqueFalseRow_threeRowToMatrix hc ω] at h
      have hdiff := ω.2 i; rw [threeRowDiff_apply] at hdiff
      exact_mod_cast (show (rowSum (threeRowToMatrix ω) i : ℤ) = (r i : ℤ) by linarith),
      colSum_threeRowToMatrix hc ω⟩
  left_inv X := by
    apply Subtype.ext; ext i j
    have hcj : c j ≤ 3 := (X.2.2 j).symm ▸ colSum_le_three X.1 j
    rcases (show c j = 0 ∨ c j = 1 ∨ c j = 2 ∨ c j = 3 by omega) with h0 | h1 | h2 | h3
    · simp [threeRowToMatrix, h0, colSum_zero_eq_false ((X.2.2 j).trans h0) i]
    · simp only [threeRowToMatrix, Matrix.of_apply, h1, ↓reduceDIte]
      have := uniqueTrueRow_eq_iff ((X.2.2 j).trans h1) i; cases hX : X.1 i j <;> simp_all
    · simp only [threeRowToMatrix, Matrix.of_apply, h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceDIte]
      have := uniqueFalseRow_eq_iff ((X.2.2 j).trans h2) i; cases hX : X.1 i j <;> simp_all
    · simp [threeRowToMatrix, h3, colSum_three_eq_true ((X.2.2 j).trans h3) i]
  right_inv ω :=
    let ⟨X₀⟩ := ‹Nonempty (FixedMarginSpace r c)›
    have hc : ∀ j : Fin n, c j ≤ 3 := fun j ↦ (X₀.2.2 j).symm ▸ colSum_le_three X₀.1 j
    Subtype.ext <| Prod.ext (funext <| uniqueTrueRow_threeRowToMatrix hc ω)
      (funext <| uniqueFalseRow_threeRowToMatrix hc ω)

private def indexPairThreeEquiv : Fin 3 ≃ IndexPair 3 where
  toFun i := ⟨Finset.univ.erase i, by simp⟩
  invFun θ := if (0 : Fin 3) ∉ θ.1 then 0 else if (1 : Fin 3) ∉ θ.1 then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv θ := by
    obtain ⟨a, b, hab, hθ⟩ := exists_eq_pair θ
    apply Subtype.ext; dsimp only; rw [hθ]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma reindex_gibbsKernel_uniform {S T I J : Type*}
    [Fintype S] [Fintype T] [DecidableEq I] [DecidableEq J] (e : S ≃ T) (bS : S → I) (bT : T → J)
    (heq : ∀ x y : S, bS x = bS y ↔ bT (e x) = bT (e y)) :
    Matrix.reindex e e (ProbabilityTheory.gibbsKernel (uniformDist S) bS) =
      ProbabilityTheory.gibbsKernel (uniformDist T) bT := by
  classical
  have hcard : Fintype.card S = Fintype.card T := Fintype.card_congr e
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    ProbabilityTheory.gibbsKernel_apply, ProbabilityTheory.gibbsKernel_apply]
  have hiff : bS (e.symm v) = bS (e.symm u) ↔ bT v = bT u := by
    simpa using heq (e.symm v) (e.symm u)
  by_cases huv : bT v = bT u
  · simp only [hiff.mpr huv, huv, ↓reduceIte, uniformDist_apply, hcard]
    congr 1; rw [ProbabilityTheory.blockMass_def, ProbabilityTheory.blockMass_def]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    have hx : bS x = bS (e.symm u) ↔ bT (e x) = bT u := by simpa using heq x (e.symm u)
    by_cases hxu : bT (e x) = bT u <;> simp [hx, hxu, uniformDist_apply, hcard]
  · simp [mt hiff.mp huv, huv]

private lemma outsideRows_eq_iff_parts_eq {n : ℕ} (r : Fin 3 → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] (i : Fin 3) (X Y : FixedMarginSpace r c) :
    outsideRows (indexPairThreeEquiv i).1 X = outsideRows (indexPairThreeEquiv i).1 Y ↔
      (partA (fixedMarginThreeRowEquiv r c X) i, partB (fixedMarginThreeRowEquiv r c X) i) =
        (partA (fixedMarginThreeRowEquiv r c Y) i, partB (fixedMarginThreeRowEquiv r c Y) i) := by
  have hmem : ∀ k : Fin 3, k ∉ (indexPairThreeEquiv i).1 ↔ k = i := fun k ↦ by
    simp [indexPairThreeEquiv]
  have hout : outsideRows (indexPairThreeEquiv i).1 X = outsideRows (indexPairThreeEquiv i).1 Y ↔
      ∀ j : Fin n, X.1 i j = Y.1 i j :=
    ⟨fun h j ↦ by simpa [outsideRows_apply] using congrFun (congrFun h ⟨i, (hmem i).mpr rfl⟩) j,
      fun h ↦ by funext k j; simp [outsideRows_apply, (hmem k.1).mp k.2, h j]⟩
  rw [hout, Prod.mk.injEq, Finset.ext_iff, Finset.ext_iff]; simp only [mem_partA_iff, mem_partB_iff]
  constructor
  · intro h
    refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
    · change uniqueTrueRow X.1 u.1 = i ↔ uniqueTrueRow Y.1 u.1 = i
      rw [uniqueTrueRow_eq_iff ((X.2.2 u.1).trans u.2) i,
        uniqueTrueRow_eq_iff ((Y.2.2 u.1).trans u.2) i, h u.1]
    · change uniqueFalseRow X.1 v.1 = i ↔ uniqueFalseRow Y.1 v.1 = i
      rw [uniqueFalseRow_eq_iff ((X.2.2 v.1).trans v.2) i,
        uniqueFalseRow_eq_iff ((Y.2.2 v.1).trans v.2) i, h v.1]
  · rintro ⟨hA, hB⟩ j
    have hX := congrArg (fun Z : FixedMarginSpace r c ↦ Z.1 i j)
      ((fixedMarginThreeRowEquiv r c).symm_apply_apply X)
    have hY := congrArg (fun Z : FixedMarginSpace r c ↦ Z.1 i j)
      ((fixedMarginThreeRowEquiv r c).symm_apply_apply Y)
    rw [← hX, ← hY]
    change threeRowToMatrix (fixedMarginThreeRowEquiv r c X) i j =
      threeRowToMatrix (fixedMarginThreeRowEquiv r c Y) i j
    simp only [threeRowToMatrix, Matrix.of_apply]
    split_ifs with h1 h2
    · exact decide_eq_decide.mpr (hA ⟨j, h1⟩)
    · exact decide_eq_decide.mpr (not_congr (hB ⟨j, h2⟩))
    · rfl

/-- Reindexing the three-row heat-bath matrix `heatBathMatrix r c` via `fixedMarginThreeRowEquiv`
yields `threeRowKernel (ColSumOne c) (ColSumTwo c) (threeRowDiff r c)`. -/
theorem reindex_heatBathMatrix_threeRow {n : ℕ} (r : Fin 3 → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] :
    Matrix.reindex (fixedMarginThreeRowEquiv r c) (fixedMarginThreeRowEquiv r c)
        (heatBathMatrix r c) =
      threeRowKernel (ColSumOne c) (ColSumTwo c) (threeRowDiff r c) := by
  ext ω₁ ω₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, heatBathMatrix_apply, threeRowKernel_apply,
    show ((3 : ℕ).choose 2 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num]
  congr 1
  refine (Fintype.sum_equiv indexPairThreeEquiv _ _ fun i ↦ ?_).symm
  have hproj := reindex_gibbsKernel_uniform (fixedMarginThreeRowEquiv r c)
    (outsideRows (indexPairThreeEquiv i).1) (fun ω ↦ (partA ω i, partB ω i))
    (outsideRows_eq_iff_parts_eq r c i)
  rw [← rowPairProj_def, ← threeRowProj_def] at hproj
  simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using (congrFun (congrFun hproj ω₁) ω₂).symm

/-- The spectral gap of `heatBathMatrix r c` for `m = 3` equals the spectral gap of the
reduced three-row heat-bath kernel `threeRowKernel`. -/
theorem spectralGap_heatBathMatrix_threeRow_eq {n : ℕ} (r : Fin 3 → ℕ) (c : Fin n → ℕ)
    [Nonempty (FixedMarginSpace r c)] :
    (heatBathMatrix r c).spectralGap =
      (threeRowKernel (ColSumOne c) (ColSumTwo c) (threeRowDiff r c)).spectralGap := by
  rw [← reindex_heatBathMatrix_threeRow r c, Matrix.spectralGap_reindex]

end FixedMarginEquiv

/-! ## Part 2: Lemma 5.4 (`lem:count-id`) — Identification of the Count Chain -/

/-- The conserved simplex total `N = (|P| + |Q| - ∑_i |d_i|) / 2` for shifted counts. -/
def countShiftTotal (P Q : Type*) [Fintype P] [Fintype Q] (d : Fin 3 → ℤ) : ℕ :=
  (Fintype.card P + Fintype.card Q - ∑ i : Fin 3, (d i).natAbs) / 2

/-- Definitional equation for `countShiftTotal`. -/
theorem countShiftTotal_def (P Q : Type*) [Fintype P] [Fintype Q] (d : Fin 3 → ℤ) :
    countShiftTotal P Q d =
      (Fintype.card P + Fintype.card Q - ∑ i : Fin 3, (d i).natAbs) / 2 := by rfl

section CountIdentification

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- The shifted count map `ω ↦ (min(|A_i|, |B_i|))_{i=0}^2 ∈ Simplex3 (countShiftTotal P Q d)`. -/
def countShift {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) :
    Simplex3 (countShiftTotal P Q d) :=
  ⟨fun i ↦ min (countA ω i) (countB ω i), by
    have hA := sum_countA ω; have hB := sum_countB ω
    have h0 := countA_sub_countB ω 0; have h1 := countA_sub_countB ω 1
    have h2 := countA_sub_countB ω 2
    rw [Fin.sum_univ_three] at hA hB; rw [countShiftTotal_def, Fin.sum_univ_three]
    dsimp only; omega⟩

/-- Definitional equation for `countShift`. -/
theorem countShift_def {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) :
    (countShift ω).1 = fun i ↦ min (countA ω i) (countB ω i) := by rfl

/-- Coordinate evaluation of `countShift`. -/
@[simp] theorem countShift_apply {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) :
    (countShift ω).1 i = min (countA ω i) (countB ω i) := by rfl

private def targetA {N : ℕ} (d : Fin 3 → ℤ) (x : Simplex3 N) (i : Fin 3) : ℕ := x.1 i + (d i).toNat
private def targetB {N : ℕ} (d : Fin 3 → ℤ) (x : Simplex3 N) (i : Fin 3) : ℕ := x.1 i + (-d i).toNat

private lemma countA_eq_targetA {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) :
    countA ω i = targetA d (countShift ω) i := by
  have := countA_sub_countB ω i; simp only [targetA, countShift_apply]; omega

private lemma countB_eq_targetB {d : Fin 3 → ℤ} (ω : ThreeRowState P Q d) (i : Fin 3) :
    countB ω i = targetB d (countShift ω) i := by
  have := countA_sub_countB ω i; simp only [targetB, countShift_apply]; omega

private lemma targetA_sub_targetB {N : ℕ} (d : Fin 3 → ℤ) (x : Simplex3 N) (i : Fin 3) :
    (targetA d x i : ℤ) - (targetB d x i : ℤ) = d i := by simp only [targetA, targetB]; omega

private lemma min_targetA_targetB {N : ℕ} (d : Fin 3 → ℤ) (x : Simplex3 N) (i : Fin 3) :
    min (targetA d x i) (targetB d x i) = x.1 i := by simp only [targetA, targetB]; omega

private lemma sum_targetA_eq {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (x : Simplex3 (countShiftTotal P Q d)) :
    targetA d x 0 + targetA d x 1 + targetA d x 2 = Fintype.card P := by
  obtain ⟨ω₀⟩ := ‹Nonempty (ThreeRowState P Q d)›
  have hA := sum_countA ω₀
  rw [Fin.sum_univ_three, countA_eq_targetA, countA_eq_targetA, countA_eq_targetA] at hA
  have := x.2; have := (countShift ω₀).2; simp only [targetA] at hA ⊢; omega

private lemma sum_targetB_eq {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (x : Simplex3 (countShiftTotal P Q d)) :
    targetB d x 0 + targetB d x 1 + targetB d x 2 = Fintype.card Q := by
  obtain ⟨ω₀⟩ := ‹Nonempty (ThreeRowState P Q d)›
  have hB := sum_countB ω₀
  rw [Fin.sum_univ_three, countB_eq_targetB, countB_eq_targetB, countB_eq_targetB] at hB
  have := x.2; have := (countShift ω₀).2; simp only [targetB] at hB ⊢; omega

private lemma div_target_mul_div_target_eq {N : ℕ} (d : Fin 3 → ℤ) (x : Simplex3 N) (a b : ℝ) :
    (a / ((targetA d x 0).factorial * (targetA d x 1).factorial * (targetA d x 2).factorial : ℝ)) *
      (b / ((targetB d x 0).factorial * (targetB d x 1).factorial *
        (targetB d x 2).factorial : ℝ)) =
      (a * b) * besselWeight (fun i ↦ (d i).natAbs) x := by
  have hfac : ∀ i : Fin 3, (targetA d x i).factorial * (targetB d x i).factorial =
      (x.1 i).factorial * (x.1 i + (d i).natAbs).factorial := fun i ↦ by
    simp only [targetA, targetB]; by_cases h : 0 ≤ d i
    · rw [show (d i).toNat = (d i).natAbs by omega, show (-d i).toNat = 0 by omega,
        Nat.add_zero, mul_comm]
    · rw [show (d i).toNat = 0 by omega, show (-d i).toNat = (d i).natAbs by omega, Nat.add_zero]
  have hden :
      (((targetA d x 0).factorial * (targetA d x 1).factorial * (targetA d x 2).factorial : ℝ) *
        ((targetB d x 0).factorial * (targetB d x 1).factorial * (targetB d x 2).factorial : ℝ)) =
        ∏ i : Fin 3, (((x.1 i).factorial * (x.1 i + (d i).natAbs).factorial : ℕ) : ℝ) := by
    rw [Fin.prod_univ_three]
    exact_mod_cast (by rw [← hfac 0, ← hfac 1, ← hfac 2]; ring :
      ((targetA d x 0).factorial * (targetA d x 1).factorial * (targetA d x 2).factorial) *
        ((targetB d x 0).factorial * (targetB d x 1).factorial * (targetB d x 2).factorial) =
      ((x.1 0).factorial * (x.1 0 + (d 0).natAbs).factorial) *
        ((x.1 1).factorial * (x.1 1 + (d 1).natAbs).factorial) *
        ((x.1 2).factorial * (x.1 2 + (d 2).natAbs).factorial))
  rw [besselWeight_def, div_mul_div_comm, hden, div_eq_mul_inv, Finset.prod_inv_distrib]

private lemma card_orderedPartition3_fixed {E : Type*} [Fintype E] [DecidableEq E]
    (i : Fin 3) (A₀ : Finset E) (k : Fin 3 → ℕ)
    (hA₀ : A₀.card = k i) (hk : k 0 + k 1 + k 2 = Fintype.card E) :
    (Fintype.card {f : E → Fin 3 //
        Finset.univ.filter (fun e ↦ f e = i) = A₀ ∧
          ∀ m : Fin 3, (Finset.univ.filter (fun e ↦ f e = m)).card = k m} : ℝ) =
      ((Fintype.card E - k i).factorial * (k i).factorial : ℝ) /
        ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) := by
  let S := {f : E → Fin 3 // Finset.univ.filter (fun e ↦ f e = i) = A₀ ∧
    ∀ m : Fin 3, (Finset.univ.filter (fun e ↦ f e = m)).card = k m}
  let T := Finset.powersetCard (k (i + 1)) ((Finset.univ : Finset E) \ A₀)
  have ⟨hi1, hi2, h12⟩ : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by fin_cases i <;> decide
  have hcyc : ∀ m : Fin 3, m = i ∨ m = i + 1 ∨ m = i + 2 := by
    fin_cases i <;> intro m <;> fin_cases m <;> decide
  have hk_cyc : k i + k (i + 1) + k (i + 2) = Fintype.card E := by
    rw [fin3_sum_cyclic_nat k i, hk]
  let mkFun (B : Finset E) : E → Fin 3 := fun x ↦
    if x ∈ A₀ then i else if x ∈ B then i + 1 else i + 2
  have hfil : ∀ B ⊆ (Finset.univ : Finset E) \ A₀,
      Finset.univ.filter (fun x ↦ mkFun B x = i) = A₀ ∧
      Finset.univ.filter (fun x ↦ mkFun B x = i + 1) = B ∧
      Finset.univ.filter (fun x ↦ mkFun B x = i + 2) = (Finset.univ \ A₀) \ B := fun B hB ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;> dsimp only [mkFun] <;>
      by_cases hxA : x ∈ A₀ <;> by_cases hxB : x ∈ B <;>
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, hxA, hxB,
        ↓reduceIte, hi1, hi2, h12, hi1.symm, hi2.symm, h12.symm, not_true_eq_false,
        not_false_eq_true, and_true, and_false, iff_self, iff_true]
    exact absurd hxA (Finset.mem_sdiff.mp (hB hxB)).2
  let e : S ≃ T :=
    { toFun := fun f ↦ ⟨Finset.univ.filter (fun x ↦ f.1 x = i + 1),
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hxA; rw [← f.2.1] at hxA
          exact hi1 ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hxA).2),
          f.2.2 (i + 1)⟩⟩
      invFun := fun B ↦
        have hB_sub := (Finset.mem_powersetCard.mp B.2).1
        have hB_fil := hfil B.1 hB_sub
        ⟨mkFun B.1, hB_fil.1, fun m ↦ by
          rcases hcyc m with rfl | rfl | rfl
          · rw [hB_fil.1, hA₀]
          · rw [hB_fil.2.1, (Finset.mem_powersetCard.mp B.2).2]
          · rw [hB_fil.2.2, Finset.card_sdiff, Finset.inter_eq_left.mpr hB_sub, Finset.card_sdiff,
              Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hA₀,
              (Finset.mem_powersetCard.mp B.2).2]; omega⟩
      left_inv := fun f ↦ by
        apply Subtype.ext; funext x; dsimp only [mkFun]
        have hxA : x ∈ A₀ ↔ f.1 x = i := by simpa using (congrArg (x ∈ ·) f.2.1).symm
        rcases hcyc (f.1 x) with h | h | h
        · simp [hxA.mpr h, h]
        · simp [show x ∉ A₀ from fun hx ↦ hi1 (h.symm.trans (hxA.mp hx)), h]
        · simp [show x ∉ A₀ from fun hx ↦ hi2 (h.symm.trans (hxA.mp hx)), h, h12]
      right_inv := fun B ↦ Subtype.ext (hfil B.1 (Finset.mem_powersetCard.mp B.2).1).2.1 }
  have hcard : Fintype.card S = (Fintype.card E - k i).choose (k (i + 1)) := by
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, hA₀]
  have hprod : (k 0).factorial * (k 1).factorial * (k 2).factorial =
      ((k (i + 1)).factorial * (k (i + 2)).factorial) * (k i).factorial := by
    fin_cases i <;> dsimp <;> ring
  have hch := Nat.choose_mul_factorial_mul_factorial
    (n := Fintype.card E - k i) (k := k (i + 1)) (by omega)
  rw [show Fintype.card E - k i - k (i + 1) = k (i + 2) by omega] at hch
  rw [eq_div_iff (by positivity : ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) ≠ 0)]
  exact_mod_cast (show Fintype.card S * ((k 0).factorial * (k 1).factorial * (k 2).factorial) =
      (Fintype.card E - k i).factorial * (k i).factorial by
    rw [hcard, hprod, ← mul_assoc, ← mul_assoc, hch])

/-- Multinomial counting formula for ordered 3-partitions of a finite type `E` with prescribed
part sizes `k 0, k 1, k 2` summing to `Fintype.card E`. -/
theorem card_orderedPartition3 {E : Type*} [Fintype E] [DecidableEq E]
    (k : Fin 3 → ℕ) (hk : k 0 + k 1 + k 2 = Fintype.card E) :
    (Fintype.card {f : E → Fin 3 //
        ∀ i : Fin 3, (Finset.univ.filter (fun e ↦ f e = i)).card = k i} : ℝ) =
      ((Fintype.card E).factorial : ℝ) /
        ((k 0).factorial * (k 1).factorial * (k 2).factorial : ℝ) := by
  let S := {f : E → Fin 3 // ∀ i : Fin 3, (Finset.univ.filter (fun e ↦ f e = i)).card = k i}
  let T := Σ A : Finset.powersetCard (k 0) (Finset.univ : Finset E),
    {f : E → Fin 3 // Finset.univ.filter (fun e ↦ f e = 0) = A.1 ∧
      ∀ m : Fin 3, (Finset.univ.filter (fun e ↦ f e = m)).card = k m}
  let e : S ≃ T :=
    { toFun := fun f ↦ ⟨⟨Finset.univ.filter (fun e ↦ f.1 e = 0),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.2 0⟩⟩, ⟨f.1, rfl, f.2⟩⟩
      invFun := fun ⟨_, f⟩ ↦ ⟨f.1, f.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, h0, _⟩⟩ ↦ by dsimp only at h0 ⊢; cases h0; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  simp_rw [fun A : Finset.powersetCard (k 0) (Finset.univ : Finset E) ↦
    card_orderedPartition3_fixed 0 A.1 k (Finset.mem_powersetCard.mp A.2).2 hk]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul, mul_div_assoc']
  congr 1
  exact_mod_cast (by
    rw [mul_comm (Fintype.card E - k 0).factorial, ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega) :
    (Fintype.card E).choose (k 0) * ((Fintype.card E - k 0).factorial * (k 0).factorial) =
      (Fintype.card E).factorial)

variable [DecidableEq P] [DecidableEq Q]

/-- Exact cardinality of the fibre `{ω : ThreeRowState P Q d // countShift ω = x}` in terms of
`besselWeight`. -/
theorem card_countShift_fibre {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (x : Simplex3 (countShiftTotal P Q d)) :
    (Fintype.card {ω : ThreeRowState P Q d // countShift ω = x} : ℝ) =
      ((Fintype.card P).factorial * (Fintype.card Q).factorial : ℝ) *
        besselWeight (fun i ↦ (d i).natAbs) x := by
  let SA := {f : P → Fin 3 //
    ∀ i : Fin 3, (Finset.univ.filter (fun u ↦ f u = i)).card = targetA d x i}
  let SB := {g : Q → Fin 3 //
    ∀ i : Fin 3, (Finset.univ.filter (fun v ↦ g v = i)).card = targetB d x i}
  let e : {ω : ThreeRowState P Q d // countShift ω = x} ≃ SA × SB :=
    { toFun := fun ω ↦
        (⟨ω.1.1.1, fun i ↦ (countA_eq_targetA ω.1 i).trans (congrArg (targetA d · i) ω.2)⟩,
         ⟨ω.1.1.2, fun i ↦ (countB_eq_targetB ω.1 i).trans (congrArg (targetB d · i) ω.2)⟩)
      invFun := fun fg ↦
        ⟨⟨(fg.1.1, fg.2.1), fun i ↦ by rw [fg.1.2 i, fg.2.2 i]; exact targetA_sub_targetB d x i⟩,
          Subtype.ext <| funext fun i ↦ by
            simp only [countShift_apply, countA, countB, partA, partB, fg.1.2 i, fg.2.2 i]
            exact min_targetA_targetB d x i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
    card_orderedPartition3 (targetA d x) (sum_targetA_eq x),
    card_orderedPartition3 (targetB d x) (sum_targetB_eq x), div_target_mul_div_target_eq]

omit [DecidableEq P] [DecidableEq Q] in
/-- Every shifted count vector `x ∈ Simplex3 (countShiftTotal P Q d)` is realized whenever
`ThreeRowState P Q d` is nonempty. -/
theorem countShift_surjective {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)] :
    Function.Surjective (countShift (P := P) (Q := Q) (d := d)) := fun x ↦ by
  classical
  have hpos : (0 : ℝ) < (Fintype.card {ω : ThreeRowState P Q d // countShift ω = x} : ℝ) := by
    rw [card_countShift_fibre x]; exact mul_pos (by positivity) (besselWeight_pos _ x)
  obtain ⟨⟨ω, hω⟩⟩ := Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
  exact ⟨ω, hω⟩

/-- The pushforward of the uniform distribution on `ThreeRowState P Q d` under `countShift` is
`besselDist`. -/
theorem blockMass_uniformDist_countShift {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (x : Simplex3 (countShiftTotal P Q d)) :
    ProbabilityTheory.blockMass (uniformDist (ThreeRowState P Q d)) countShift x =
      besselDist (countShiftTotal P Q d) (fun i ↦ (d i).natAbs) x := by
  have hfib : ∀ y : Simplex3 (countShiftTotal P Q d),
      (∑ ω : ThreeRowState P Q d, if countShift ω = y then (1 : ℝ) else 0) =
        (Fintype.card {ω : ThreeRowState P Q d // countShift ω = y} : ℝ) := fun y ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]
  have htot : (Fintype.card (ThreeRowState P Q d) : ℝ) =
      ((Fintype.card P).factorial * (Fintype.card Q).factorial : ℝ) *
        ∑ y : Simplex3 (countShiftTotal P Q d), besselWeight (fun i ↦ (d i).natAbs) y := by
    rw [show (Fintype.card (ThreeRowState P Q d) : ℝ) =
      ∑ y, ∑ ω : ThreeRowState P Q d, if countShift ω = y then (1 : ℝ) else 0 by
        rw [Finset.sum_comm]; simp]
    simp_rw [hfib, card_countShift_fibre, ← Finset.mul_sum]
  rw [ProbabilityTheory.blockMass_def, besselDist_apply,
    show (∑ ω : ThreeRowState P Q d, if countShift ω = x then
        uniformDist (ThreeRowState P Q d) ω else 0) =
      (Fintype.card {ω : ThreeRowState P Q d // countShift ω = x} : ℝ) /
        (Fintype.card (ThreeRowState P Q d) : ℝ) by
      rw [← hfib x, div_eq_inv_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp [uniformDist_apply],
    card_countShift_fibre x, htot]
  exact mul_div_mul_left _ _ (by positivity :
    ((Fintype.card P).factorial * (Fintype.card Q).factorial : ℝ) ≠ 0)

/-- Pulling back observables along `countShift` is an `L^2` isometry from `besselDist` to the
uniform distribution on `ThreeRowState P Q d`. -/
theorem l2Inner_comp_countShift {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (g₁ g₂ : Simplex3 (countShiftTotal P Q d) → ℝ) :
    ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
        (g₁ ∘ countShift) (g₂ ∘ countShift) =
      ProbabilityTheory.l2Inner
        (besselDist (countShiftTotal P Q d) (fun i ↦ (d i).natAbs)) g₁ g₂ := by
  rw [l2Inner_def, l2Inner_def]; simp only [Function.comp_apply]
  rw [show ∑ ω : ThreeRowState P Q d,
      uniformDist (ThreeRowState P Q d) ω * (g₁ (countShift ω) * g₂ (countShift ω)) =
      ∑ x, ∑ ω : ThreeRowState P Q d,
        if countShift ω = x then uniformDist (ThreeRowState P Q d) ω * (g₁ x * g₂ x) else 0 by
    rw [Finset.sum_comm]; simp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← blockMass_uniformDist_countShift x, ProbabilityTheory.blockMass_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp

private lemma card_slice_countShift_eq {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (i : Fin 3) (ω : ThreeRowState P Q d) (y : Simplex3 (countShiftTotal P Q d))
    (hyi : y.1 i = (countShift ω).1 i) :
    (∑ ω' : ThreeRowState P Q d,
        if (partA ω' i, partB ω' i) = (partA ω i, partB ω i) ∧ countShift ω' = y then
          (1 : ℝ) else 0) =
      (((Fintype.card P - countA ω i).factorial * (countA ω i).factorial : ℝ) *
        ((Fintype.card Q - countB ω i).factorial * (countB ω i).factorial : ℝ)) *
        besselWeight (fun j ↦ (d j).natAbs) y := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
  have hA : targetA d y i = countA ω i := by rw [countA_eq_targetA ω i]; simp [targetA, hyi]
  have hB : targetB d y i = countB ω i := by rw [countB_eq_targetB ω i]; simp [targetB, hyi]
  let SA := {f : P → Fin 3 // Finset.univ.filter (fun u ↦ f u = i) = partA ω i ∧
    ∀ m : Fin 3, (Finset.univ.filter (fun u ↦ f u = m)).card = targetA d y m}
  let SB := {g : Q → Fin 3 // Finset.univ.filter (fun v ↦ g v = i) = partB ω i ∧
    ∀ m : Fin 3, (Finset.univ.filter (fun v ↦ g v = m)).card = targetB d y m}
  let e : {ω' : ThreeRowState P Q d //
      (partA ω' i, partB ω' i) = (partA ω i, partB ω i) ∧ countShift ω' = y} ≃ SA × SB :=
    { toFun := fun ω' ↦
        (⟨ω'.1.1.1, (Prod.mk.inj ω'.2.1).1, fun m ↦
            (countA_eq_targetA ω'.1 m).trans (congrArg (targetA d · m) ω'.2.2)⟩,
         ⟨ω'.1.1.2, (Prod.mk.inj ω'.2.1).2, fun m ↦
            (countB_eq_targetB ω'.1 m).trans (congrArg (targetB d · m) ω'.2.2)⟩)
      invFun := fun fg ↦
        ⟨⟨(fg.1.1, fg.2.1), fun m ↦ by
            rw [fg.1.2.2 m, fg.2.2.2 m]; exact targetA_sub_targetB d y m⟩,
         ⟨Prod.ext fg.1.2.1 fg.2.2.1, Subtype.ext <| funext fun m ↦ by
            simp only [countShift_apply, countA, countB, partA, partB, fg.1.2.2 m, fg.2.2.2 m]
            exact min_targetA_targetB d y m⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
    card_orderedPartition3_fixed i (partA ω i) (targetA d y) hA.symm (sum_targetA_eq y),
    card_orderedPartition3_fixed i (partB ω i) (targetB d y) hB.symm (sum_targetB_eq y),
    hA, hB, div_target_mul_div_target_eq]

/-- **Lemma 5.4 (Identification of the count chain — coordinate projections).**
Conditioning a count-dependent function on `(A_i, B_i)` agrees with applying the coordinate
Gibbs projection `besselCoordProj` on `Simplex3`. -/
theorem threeRowProj_mulVec_comp_countShift {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (i : Fin 3) (g : Simplex3 (countShiftTotal P Q d) → ℝ) :
    threeRowProj P Q d i *ᵥ (g ∘ countShift) =
      (besselCoordProj (countShiftTotal P Q d) (fun j ↦ (d j).natAbs) i *ᵥ g) ∘ countShift := by
  let N := countShiftTotal P Q d
  let δ : Fin 3 → ℕ := fun j ↦ (d j).natAbs
  funext ω
  simp only [Function.comp_apply, threeRowProj_def, besselCoordProj_def,
    ProbabilityTheory.gibbsKernel_mulVec, ProbabilityTheory.blockMass_def]
  let C : ℝ := ((Fintype.card P - countA ω i).factorial * (countA ω i).factorial : ℝ) *
    ((Fintype.card Q - countB ω i).factorial * (countB ω i).factorial : ℝ)
  have hL : ∀ h : Simplex3 N → ℝ,
      (∑ ω' : ThreeRowState P Q d,
        if (partA ω' i, partB ω' i) = (partA ω i, partB ω i) then
          uniformDist (ThreeRowState P Q d) ω' * h (countShift ω') else 0) =
      (Fintype.card (ThreeRowState P Q d) : ℝ)⁻¹ * (C * ∑ y : Simplex3 N,
        if y.1 i = (countShift ω).1 i then besselWeight δ y * h y else 0) := fun h ↦ by
    have h1 : (∑ ω' : ThreeRowState P Q d,
        if (partA ω' i, partB ω' i) = (partA ω i, partB ω i) then
          uniformDist (ThreeRowState P Q d) ω' * h (countShift ω') else 0) =
        (Fintype.card (ThreeRowState P Q d) : ℝ)⁻¹ * ∑ y : Simplex3 N,
          (∑ ω' : ThreeRowState P Q d,
            if (partA ω' i, partB ω' i) = (partA ω i, partB ω i) ∧ countShift ω' = y then
              (1 : ℝ) else 0) * h y := by
      conv_rhs => rw [Finset.mul_sum]; arg 2; ext y; rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω' _ ↦ by
        by_cases hAB : (partA ω' i, partB ω' i) = (partA ω i, partB ω i) <;>
          simp [hAB, uniformDist_apply]
    rw [h1]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyi : y.1 i = (countShift ω).1 i
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hyi h'), card_slice_countShift_eq i ω y hyi]
      dsimp only [C, δ]; ring
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hyi), mul_zero,
        Finset.sum_eq_zero fun ω' _ ↦ by
          split_ifs with hc
          · exfalso; apply hyi
            rw [← hc.2, countShift_apply, countShift_apply, countA, countB, countA, countB,
              (Prod.mk.inj hc.1).1, (Prod.mk.inj hc.1).2]
          · rfl, zero_mul]
  have hR : ∀ h : Simplex3 N → ℝ,
      (∑ y : Simplex3 N, if y.1 i = (countShift ω).1 i then besselDist N δ y * h y else 0) =
      (∑ z : Simplex3 N, besselWeight δ z)⁻¹ *
        ∑ y : Simplex3 N, if y.1 i = (countShift ω).1 i then besselWeight δ y * h y else 0 :=
    fun h ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        split_ifs <;> simp [besselDist_apply, div_eq_inv_mul, mul_assoc]
  have hC_pos : 0 < C := by positivity
  have hu_pos : (0 : ℝ) < (Fintype.card (ThreeRowState P Q d) : ℝ)⁻¹ := by
    simpa [uniformDist_apply] using uniformDist_pos (ThreeRowState P Q d) ω
  have hZ_pos : 0 < ∑ z : Simplex3 N, besselWeight δ z :=
    let ⟨z₀⟩ := nonempty_simplex3 N
    Finset.sum_pos (fun z _ ↦ besselWeight_pos δ z) ⟨z₀, Finset.mem_univ z₀⟩
  have hS_pos : 0 < ∑ y : Simplex3 N, if y.1 i = (countShift ω).1 i then besselWeight δ y else 0 :=
    Finset.sum_pos' (fun y _ ↦ by
        split_ifs
        · exact (besselWeight_pos δ y).le
        · exact le_rfl)
      ⟨countShift ω, Finset.mem_univ _, by simp [besselWeight_pos]⟩
  have hL1 := hL (fun _ ↦ 1); have hR1 := hR (fun _ ↦ 1)
  simp only [mul_one] at hL1 hR1
  rw [hL g, hL1, hR g, hR1]
  field_simp [hu_pos.ne', hC_pos.ne', hZ_pos.ne', hS_pos.ne']

/-- **Lemma 5.4 (Identification of the count chain — kernel intertwining).**
The three-row heat-bath kernel `K_3` restricted to count-dependent functions is `besselChain`. -/
theorem threeRowKernel_mulVec_comp_countShift {d : Fin 3 → ℤ} [Nonempty (ThreeRowState P Q d)]
    (g : Simplex3 (countShiftTotal P Q d) → ℝ) :
    threeRowKernel P Q d *ᵥ (g ∘ countShift) =
      (besselChain (countShiftTotal P Q d) (fun j ↦ (d j).natAbs) *ᵥ g) ∘ countShift := by
  rw [threeRowKernel_def, threeRowSumOp_def, besselChain_def,
    Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
  funext ω
  simp only [Function.comp_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (threeRowProj_mulVec_comp_countShift i g) ω

/-- **Lemma 5.4 + Lemma 5.3 (Quadratic-form bound on the scalar count sector).**
For any mean-zero count-dependent observable `g ∘ countShift`,
`⟪g ∘ countShift, K_3 (g ∘ countShift)⟫ ≤ (2 / 3) ⟪g ∘ countShift, g ∘ countShift⟫`. -/
theorem threeRowKernel_l2Inner_le_of_countDependent {d : Fin 3 → ℤ}
    [Nonempty (ThreeRowState P Q d)] (g : Simplex3 (countShiftTotal P Q d) → ℝ)
    (h0 : ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
      (g ∘ countShift) (fun _ ↦ 1) = 0) :
    ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
        (g ∘ countShift) (threeRowKernel P Q d *ᵥ (g ∘ countShift)) ≤
      (2 / 3 : ℝ) * ProbabilityTheory.l2Inner (uniformDist (ThreeRowState P Q d))
        (g ∘ countShift) (g ∘ countShift) := by
  have h0' : ProbabilityTheory.l2Inner
      (besselDist (countShiftTotal P Q d) (fun i ↦ (d i).natAbs)) g (fun _ ↦ 1) = 0 := by
    rw [← l2Inner_comp_countShift g (fun _ ↦ 1)]; exact h0
  rw [threeRowKernel_mulVec_comp_countShift g, l2Inner_comp_countShift, l2Inner_comp_countShift]
  exact besselChain_l2Inner_le (countShiftTotal P Q d) (fun i ↦ (d i).natAbs) g h0'

end CountIdentification

end Papers.arxiv_2606_22636
