module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02528.TransformerRollout
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition

import TauCeti.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity of Incumbent Improvement and Expressivity of Autoregressive Parametrization

This module formalizes Section 4.2 and Section 4.3 (and Appendices A.3--A.5) of Ouns El Harzli
and Yudong Cao, *Autoregressive Differentiable Method for Integer Programming*
(`arXiv:2610.02528v1`), under standard Lean axioms (see `ComplexityPolyTime` for the polynomial-time
Turing-machine compilation of `posPartitionToQKPImprovement` and $\mathrm{NP}$-hardness):

1. **Theorem 1 (`\label{thm:incumbent-hardness}`, Appendix `\label{incumbent-hardness}`)**:
   - Integer Quadratic Knapsack Problem (QKP) instances (`IntQKPInstance`) with integer objective
     matrix $Q \in \mathbb{Z}^{n \times n}$, strictly positive integer weights
     $w \in \mathbb{Z}_{>0}^n$, and positive integer capacity $C \in \mathbb{Z}_{>0}$, together
     with QKP decision instances (`IntQKPDecisionInstance`) and QKP incumbent-improvement
     instances (`IntQKPImprovementInstance`).
   - Exact capacity-saturating gadget reduction `qkpDecisionToImprovement` introducing one extra
     variable of weight $C$ and diagonal profit $K - 1$ with incumbent $x^{\mathrm{inc}} =
     (0, \ldots, 0, 1)$, proving `qkpDecisionToImprovement_mem_iff`.
   - Canonical raw tuple bridge `IntQKPImprovementInstance.toRaw_mem_qkpImprovementRawLanguage_iff`
     and reduction `posPartitionToQKPImprovement` from positive `Partition`
     (`Computability.posPartitionLanguage`) to `qkpImprovementRawLanguage`, proving
     `posPartitionToQKPImprovement_mem_iff`.
2. **Proposition 1 (`\label{prop:sequence-surjectivity}`, Appendix
   `\label{sequence-surjectivity}`)**:
   - Universal approximation property `HasUniversalSequenceApprox` for arbitrary continuous
     sequence-to-sequence maps on compact domains $\mathcal{K}$, yielding
     `exists_param_norm_sub_lt_of_universalApprox` and `surjective_hardDecode_of_universalApprox`
     via the constant continuous map $f_{x^\star}(z) = x^\star$ (see `SequenceTransformerUAP` for a
     constructive realization on causal `SequenceTransformer`s).
   - Direct constructive realization on `NeuralNetwork.SequenceTransformer`
     (`sequenceTransformerRollout`, `exists_sequenceTransformer_rollout_approx`,
     `surjective_sequenceTransformer_hardDecode`).
3. **Corollary 1 (`\label{cor:theta-hardness}`, Appendix `\label{theta-hardness}`)**:
   - Exact equivalence between strict-threshold BQIP feasibility over $\{0, 1\}^n$ and global
     optimization over hard-decoded transformer parameters (`exists_param_bqip_gt_iff`,
     `exists_sequenceTransformer_bqip_gt_iff`).

## Main declarations

- `IntQKPInstance`, `IntQKPDecisionInstance`, `IntQKPImprovementInstance`: integer QKP data
  structures with positivity and feasibility invariants.
- `qkpDecisionToImprovement`, `qkpDecisionToImprovement_mem_iff`: capacity-saturating gadget
  reduction of Theorem 1.
- `qkpImprovementRawLanguage`, `IntQKPImprovementInstance.toRaw`,
  `IntQKPImprovementInstance.toRaw_mem_qkpImprovementRawLanguage_iff`,
  `encodeQKPImprovementRaw`, `posPartitionToQKPImprovement`,
  `posPartitionToQKPImprovement_mem_iff`: raw language, bridge, and exact reduction equivalence.
- `HasUniversalSequenceApprox`, `exists_param_norm_sub_lt_of_universalApprox`,
  `surjective_hardDecode_of_universalApprox`, `sequenceTransformerRollout`,
  `exists_sequenceTransformer_rollout_approx`, `surjective_sequenceTransformer_hardDecode`:
  Proposition 1.
- `exists_param_bqip_gt_iff`, `exists_sequenceTransformer_bqip_gt_iff`:
  Corollary 1.

## Source correspondence

- `iclr2027_conference.tex`:
  `qkpDecisionToImprovement`, `qkpDecisionToImprovement_mem_iff`,
  `IntQKPImprovementInstance.toRaw_mem_qkpImprovementRawLanguage_iff`,
  `posPartitionToQKPImprovement_mem_iff`.
- `iclr2027_conference.tex`:
  `HasUniversalSequenceApprox`, `exists_param_norm_sub_lt_of_universalApprox`,
  `surjective_hardDecode_of_universalApprox`,
  `exists_sequenceTransformer_rollout_approx`, `surjective_sequenceTransformer_hardDecode`.
- `iclr2027_conference.tex`:
  `exists_param_bqip_gt_iff`, `exists_sequenceTransformer_bqip_gt_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix Optimization PaperLib.Optimization Real Set Computability NeuralNetwork
open scoped BigOperators

/-! ### Section 1: Integer Quadratic Knapsack and Incumbent Improvement -/

section IncumbentHardness

/-- Integer-valued Quadratic Knapsack Problem (QKP) instance with dimension `n`, integer objective
matrix `Q : Matrix (Fin n) (Fin n) ℤ`, strictly positive integer weights `w : Fin n → ℕ`
(`1 ≤ w i`), and strictly positive integer capacity `C : ℕ` (`1 ≤ C`). -/
structure IntQKPInstance where
  /-- Number of binary decision variables. -/
  dim : ℕ
  /-- Integer-valued quadratic objective matrix $Q \in \mathbb{Z}^{n \times n}$. -/
  objMat : Matrix (Fin dim) (Fin dim) ℤ
  /-- Integer item weights $w \in \mathbb{Z}_{>0}^n$. -/
  weights : Fin dim → ℕ
  /-- Strictly positive weight guarantee `1 ≤ w i`. -/
  weights_pos : ∀ i : Fin dim, 1 ≤ weights i
  /-- Integer knapsack capacity $C \in \mathbb{Z}_{>0}$. -/
  capacity : ℕ
  /-- Strictly positive capacity guarantee `1 ≤ C`. -/
  capacity_pos : 1 ≤ capacity

namespace IntQKPInstance

/-- Real-cast objective matrix `Q.map Int.cast`. -/
def realObjMat (I : IntQKPInstance) : Matrix (Fin I.dim) (Fin I.dim) ℝ :=
  I.objMat.map (Int.cast : ℤ → ℝ)

/-- Real-cast weight vector `fun i ↦ (I.weights i : ℝ)`. -/
def realWeights (I : IntQKPInstance) : Fin I.dim → ℝ :=
  fun i ↦ (I.weights i : ℝ)

/-- Integer quadratic objective $x^\top Q x$ for a Boolean selection `b : Fin I.dim → Bool`. -/
def intObjBool (I : IntQKPInstance) (b : Fin I.dim → Bool) : ℤ :=
  ∑ i : Fin I.dim, ∑ j : Fin I.dim,
    I.objMat i j * ((if b i then (1 : ℤ) else 0) * (if b j then (1 : ℤ) else 0))

/-- Total integer weight $w^\top x$ for a Boolean selection `b : Fin I.dim → Bool`. -/
def natWeightBool (I : IntQKPInstance) (b : Fin I.dim → Bool) : ℕ :=
  ∑ i : Fin I.dim, if b i then I.weights i else 0

/-- Boolean knapsack feasibility `natWeightBool I b ≤ I.capacity`. -/
def IsBoolFeasible (I : IntQKPInstance) (b : Fin I.dim → Bool) : Prop :=
  I.natWeightBool b ≤ I.capacity

/-- Real-vector QKP feasibility of `boolToBinaryVec b` coincides with `I.IsBoolFeasible b`. -/
theorem isQKPFeasible_boolToBinaryVec_iff (I : IntQKPInstance) (b : Fin I.dim → Bool) :
    IsQKPFeasible I.realWeights (I.capacity : ℝ) (boolToBinaryVec b) ↔ I.IsBoolFeasible b := by
  rw [isQKPFeasible_iff]
  refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun hw ↦ ⟨isBinaryVec_boolToBinaryVec b, ?_⟩⟩
  · have hcast : (I.natWeightBool b : ℝ) ≤ (I.capacity : ℝ) := by
      simpa [natWeightBool, realWeights, dotProduct, boolToBinaryVec_def] using hw
    exact Nat.cast_le.mp hcast
  · have hcast : (I.natWeightBool b : ℝ) ≤ (I.capacity : ℝ) := Nat.cast_le.mpr hw
    simpa [natWeightBool, realWeights, dotProduct, boolToBinaryVec_def] using hcast

/-- Real quadratic objective `bqipObj I.realObjMat (boolToBinaryVec b)` equals
`(I.intObjBool b : ℝ)`. -/
theorem bqipObj_boolToBinaryVec_eq_cast (I : IntQKPInstance) (b : Fin I.dim → Bool) :
    bqipObj I.realObjMat (boolToBinaryVec b) = (I.intObjBool b : ℝ) := by
  rw [bqipObj_eq_sum]
  simp only [intObjBool, realObjMat, Matrix.map_apply, boolToBinaryVec_def, Int.cast_sum,
    Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- Any real binary vector `x` (`IsBinaryVec x`) is `boolToBinaryVec (binaryVecToBool x)`. -/
theorem exists_boolToBinaryVec_of_isBinaryVec {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryVec x) :
    ∃ b : Fin n → Bool, boolToBinaryVec b = x := by
  refine ⟨binaryVecToBool x, ?_⟩
  exact boolToBinaryVec_binaryVecToBool hx

end IntQKPInstance

/-- QKP decision instance: an integer QKP instance together with an integer target threshold
$K \ge 1$ (`\label{incumbent-hardness}`, Eq. 633-637). -/
structure IntQKPDecisionInstance where
  /-- Underlying integer QKP instance. -/
  inst : IntQKPInstance
  /-- Target objective threshold $K \in \mathbb{Z}$. -/
  threshold : ℤ
  /-- Hypothesis $K \ge 1$ in the QKP decision problem. -/
  one_le_threshold : 1 ≤ threshold

/-- Acceptance predicate for QKP decision: there exists a feasible $x \in \{0, 1\}^n$ with
$x^\top Q x \ge K$. -/
def IntQKPDecisionInstance.IsYes (D : IntQKPDecisionInstance) : Prop :=
  ∃ x : Fin D.inst.dim → ℝ,
    IsQKPFeasible D.inst.realWeights (D.inst.capacity : ℝ) x ∧
      (D.threshold : ℝ) ≤ bqipObj D.inst.realObjMat x

/-- Boolean characterization of `IntQKPDecisionInstance.IsYes`. -/
theorem IntQKPDecisionInstance.isYes_iff_bool (D : IntQKPDecisionInstance) :
    D.IsYes ↔
      ∃ b : Fin D.inst.dim → Bool, D.inst.IsBoolFeasible b ∧ D.threshold ≤ D.inst.intObjBool b := by
  constructor
  · rintro ⟨x, hfeas, hobj⟩
    obtain ⟨b, rfl⟩ := IntQKPInstance.exists_boolToBinaryVec_of_isBinaryVec
      ((isQKPFeasible_iff.mp hfeas).1)
    refine ⟨b, (D.inst.isQKPFeasible_boolToBinaryVec_iff b).mp hfeas, ?_⟩
    rw [D.inst.bqipObj_boolToBinaryVec_eq_cast b] at hobj
    exact Int.cast_le.mp hobj
  · rintro ⟨b, hfeas, hobj⟩
    refine ⟨boolToBinaryVec b, (D.inst.isQKPFeasible_boolToBinaryVec_iff b).mpr hfeas, ?_⟩
    rw [D.inst.bqipObj_boolToBinaryVec_eq_cast b]
    exact Int.cast_le.mpr hobj

/-- QKP incumbent-improvement instance: an integer QKP instance
together with a feasible binary incumbent $x^{\mathrm{inc}} \in \{0, 1\}^n$. -/
structure IntQKPImprovementInstance where
  /-- Underlying integer QKP instance. -/
  inst : IntQKPInstance
  /-- Feasible incumbent Boolean selection. -/
  incumbentBool : Fin inst.dim → Bool
  /-- Feasibility of `incumbentBool` in `inst`. -/
  incumbent_feasible : inst.IsBoolFeasible incumbentBool

/-- Real binary incumbent vector $x^{\mathrm{inc}} \in \{0, 1\}^n$. -/
def IntQKPImprovementInstance.incumbentVec (P : IntQKPImprovementInstance) : Fin P.inst.dim → ℝ :=
  boolToBinaryVec P.incumbentBool

/-- The incumbent vector of an `IntQKPImprovementInstance` is QKP-feasible. -/
theorem IntQKPImprovementInstance.isQKPFeasible_incumbentVec (P : IntQKPImprovementInstance) :
    IsQKPFeasible P.inst.realWeights (P.inst.capacity : ℝ) P.incumbentVec :=
  (P.inst.isQKPFeasible_boolToBinaryVec_iff P.incumbentBool).mpr P.incumbent_feasible

/-- Acceptance predicate for QKP incumbent improvement:
there exists a feasible $x \in \{0, 1\}^n$ with
$x^\top Q x > (x^{\mathrm{inc}})^\top Q x^{\mathrm{inc}}$. -/
def IntQKPImprovementInstance.HasStrictImprovement (P : IntQKPImprovementInstance) : Prop :=
  ∃ x : Fin P.inst.dim → ℝ,
    IsQKPFeasible P.inst.realWeights (P.inst.capacity : ℝ) x ∧
      bqipObj P.inst.realObjMat P.incumbentVec < bqipObj P.inst.realObjMat x

/-- Boolean characterization of `IntQKPImprovementInstance.HasStrictImprovement`. -/
theorem IntQKPImprovementInstance.hasStrictImprovement_iff_bool (P : IntQKPImprovementInstance) :
    P.HasStrictImprovement ↔
      ∃ b : Fin P.inst.dim → Bool,
        P.inst.IsBoolFeasible b ∧ P.inst.intObjBool P.incumbentBool < P.inst.intObjBool b := by
  constructor
  · rintro ⟨x, hfeas, hobj⟩
    obtain ⟨b, rfl⟩ := IntQKPInstance.exists_boolToBinaryVec_of_isBinaryVec
      ((isQKPFeasible_iff.mp hfeas).1)
    refine ⟨b, (P.inst.isQKPFeasible_boolToBinaryVec_iff b).mp hfeas, ?_⟩
    rw [incumbentVec, P.inst.bqipObj_boolToBinaryVec_eq_cast,
      P.inst.bqipObj_boolToBinaryVec_eq_cast] at hobj
    exact Int.cast_lt.mp hobj
  · rintro ⟨b, hfeas, hobj⟩
    refine ⟨boolToBinaryVec b, (P.inst.isQKPFeasible_boolToBinaryVec_iff b).mpr hfeas, ?_⟩
    rw [incumbentVec, P.inst.bqipObj_boolToBinaryVec_eq_cast,
      P.inst.bqipObj_boolToBinaryVec_eq_cast]
    exact Int.cast_lt.mpr hobj

/-! #### Capacity-Saturating Gadget Reduction -/

private def augmentedObjMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (K : ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (K - 1) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ Q i' j') j)
      i

private def augmentedWeights {n : ℕ} (w : Fin n → ℕ) (C : ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc w C

private def satIncumbentBool (n : ℕ) : Fin (n + 1) → Bool :=
  Fin.snoc (fun _ ↦ false) true

private lemma augmentedWeights_pos {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {C : ℕ} (hC : 1 ≤ C) (i : Fin (n + 1)) : 1 ≤ augmentedWeights w C i := by
  refine Fin.lastCases ?_ ?_ i
  · simpa [augmentedWeights] using hC
  · intro i'
    simpa [augmentedWeights] using hw i'

private lemma augmented_natWeightBool_snoc {n : ℕ} (w : Fin n → ℕ) (C : ℕ)
    (b : Fin n → Bool) (z : Bool) :
    (∑ i : Fin (n + 1),
      if (Fin.snoc b z : Fin (n + 1) → Bool) i = true then augmentedWeights w C i else 0) =
      (∑ i : Fin n, if b i = true then w i else 0) + (if z = true then C else 0) := by
  rw [Fin.sum_univ_castSucc]
  simp [augmentedWeights]

private lemma augmented_intObjBool_snoc {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (K : ℤ)
    (b : Fin n → Bool) (z : Bool) :
    (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      augmentedObjMat Q K i j *
        ((if (Fin.snoc b z : Fin (n + 1) → Bool) i = true then (1 : ℤ) else 0) *
          (if (Fin.snoc b z : Fin (n + 1) → Bool) j = true then (1 : ℤ) else 0))) =
      (∑ i : Fin n, ∑ j : Fin n,
        Q i j * ((if b i = true then (1 : ℤ) else 0) * (if b j = true then (1 : ℤ) else 0))) +
        (K - 1) * ((if z = true then (1 : ℤ) else 0) * (if z = true then (1 : ℤ) else 0)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, augmentedObjMat, Matrix.of_apply, Fin.lastCases_castSucc,
    Fin.lastCases_last, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero,
    Finset.sum_const_zero, zero_add]

/-- Polynomial-time capacity-saturating gadget reduction (`\label{incumbent-hardness}`, Eq. 642-661)
mapping a QKP decision instance `(Q, w, C, K)` to an `(n + 1)`-variable QKP incumbent-improvement
instance with `Q' = diag(Q, K - 1)`, `w' = (w, C)`, `C' = C`, and `x^{inc} = (0, ..., 0, 1)`. -/
def qkpDecisionToImprovement (D : IntQKPDecisionInstance) : IntQKPImprovementInstance where
  inst :=
    { dim := D.inst.dim + 1
      objMat := augmentedObjMat D.inst.objMat D.threshold
      weights := augmentedWeights D.inst.weights D.inst.capacity
      weights_pos := augmentedWeights_pos D.inst.weights_pos D.inst.capacity_pos
      capacity := D.inst.capacity
      capacity_pos := D.inst.capacity_pos }
  incumbentBool := satIncumbentBool D.inst.dim
  incumbent_feasible := by
    change (∑ i : Fin (D.inst.dim + 1),
      if (Fin.snoc (fun _ ↦ false) true : Fin (D.inst.dim + 1) → Bool) i = true then
        augmentedWeights D.inst.weights D.inst.capacity i else 0) ≤ D.inst.capacity
    rw [augmented_natWeightBool_snoc]
    simp

/-- Objective value of the capacity-saturating incumbent `x^{inc} = (0, ..., 0, 1)` equals `K - 1`
(Eq. 662). -/
theorem qkpDecisionToImprovement_incumbent_obj (D : IntQKPDecisionInstance) :
    (qkpDecisionToImprovement D).inst.intObjBool (qkpDecisionToImprovement D).incumbentBool =
      D.threshold - 1 := by
  change (∑ i : Fin (D.inst.dim + 1), ∑ j : Fin (D.inst.dim + 1),
    augmentedObjMat D.inst.objMat D.threshold i j *
      ((if (Fin.snoc (fun _ ↦ false) true : Fin (D.inst.dim + 1) → Bool) i = true then (1 : ℤ)
          else 0) *
        (if (Fin.snoc (fun _ ↦ false) true : Fin (D.inst.dim + 1) → Bool) j = true then (1 : ℤ)
          else 0))) = D.threshold - 1
  rw [augmented_intObjBool_snoc]
  simp

/-- **Theorem 1 gadget equivalence**:
the augmented instance `qkpDecisionToImprovement D` admits a feasible strict improvement over
`x^{inc} = (0, ..., 0, 1)` if and only if `D` is a YES instance (`x^\top Q x \ge K`). -/
theorem qkpDecisionToImprovement_mem_iff (D : IntQKPDecisionInstance) :
    (qkpDecisionToImprovement D).HasStrictImprovement ↔ D.IsYes := by
  rw [IntQKPImprovementInstance.hasStrictImprovement_iff_bool,
    IntQKPDecisionInstance.isYes_iff_bool, qkpDecisionToImprovement_incumbent_obj]
  constructor
  · rintro ⟨b', hfeas', hobj'⟩
    have hsplit : b' = Fin.snoc (Fin.init b') (b' (Fin.last D.inst.dim)) :=
      (Fin.snoc_init_self b').symm
    have hfeas'' : (∑ i : Fin (D.inst.dim + 1),
        if b' i = true then augmentedWeights D.inst.weights D.inst.capacity i else 0) ≤
        D.inst.capacity := hfeas'
    have hobj'' : D.threshold - 1 <
        ∑ i : Fin (D.inst.dim + 1), ∑ j : Fin (D.inst.dim + 1),
          augmentedObjMat D.inst.objMat D.threshold i j *
            ((if b' i = true then (1 : ℤ) else 0) *
              (if b' j = true then (1 : ℤ) else 0)) := hobj'
    rw [hsplit] at hfeas'' hobj''
    rw [augmented_natWeightBool_snoc] at hfeas''
    rw [augmented_intObjBool_snoc] at hobj''
    cases hz : b' (Fin.last D.inst.dim)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero] at hfeas'' hobj''
      exact ⟨Fin.init b', hfeas'', by
        have : D.threshold ≤ ∑ i : Fin D.inst.dim, ∑ j : Fin D.inst.dim,
            D.inst.objMat i j * ((if Fin.init b' i = true then (1 : ℤ) else 0) *
              (if Fin.init b' j = true then (1 : ℤ) else 0)) := by omega
        exact this⟩
    · simp only [hz, ↓reduceIte, mul_one] at hfeas'' hobj''
      have hw0 : (∑ i : Fin D.inst.dim,
          if Fin.init b' i = true then D.inst.weights i else 0) = 0 := by
        omega
      have hb0 : ∀ i : Fin D.inst.dim, Fin.init b' i = false := by
        intro i
        by_contra hbi
        have hbi' : Fin.init b' i = true := Bool.eq_true_of_not_eq_false hbi
        have hpos : 1 ≤ ∑ j : Fin D.inst.dim,
            if Fin.init b' j = true then D.inst.weights j else 0 := by
          calc
            1 ≤ D.inst.weights i := D.inst.weights_pos i
            _ = (if Fin.init b' i = true then D.inst.weights i else 0) := by simp [hbi']
            _ ≤ ∑ j : Fin D.inst.dim, if Fin.init b' j = true then D.inst.weights j else 0 :=
              Finset.single_le_sum
                (f := fun j : Fin D.inst.dim ↦
                  if Fin.init b' j = true then D.inst.weights j else 0)
                (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hzero : (∑ i : Fin D.inst.dim, ∑ j : Fin D.inst.dim,
          D.inst.objMat i j *
            ((if Fin.init b' i = true then (1 : ℤ) else 0) *
              (if Fin.init b' j = true then (1 : ℤ) else 0))) = 0 := by
        simp [hb0]
      omega
  · rintro ⟨b, hfeas, hobj⟩
    refine ⟨Fin.snoc b false, ?_, ?_⟩
    · change (∑ i : Fin (D.inst.dim + 1),
          if (Fin.snoc b false : Fin (D.inst.dim + 1) → Bool) i = true then
            augmentedWeights D.inst.weights D.inst.capacity i else 0) ≤ D.inst.capacity
      rw [augmented_natWeightBool_snoc]
      simpa [IntQKPInstance.IsBoolFeasible, IntQKPInstance.natWeightBool] using hfeas
    · change D.threshold - 1 <
          ∑ i : Fin (D.inst.dim + 1), ∑ j : Fin (D.inst.dim + 1),
            augmentedObjMat D.inst.objMat D.threshold i j *
              ((if (Fin.snoc b false : Fin (D.inst.dim + 1) → Bool) i = true then (1 : ℤ) else 0) *
                (if (Fin.snoc b false : Fin (D.inst.dim + 1) → Bool) j = true then (1 : ℤ)
                  else 0))
      rw [augmented_intObjBool_snoc]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      have hobj' : D.threshold ≤ ∑ i : Fin D.inst.dim, ∑ j : Fin D.inst.dim,
          D.inst.objMat i j * ((if b i = true then (1 : ℤ) else 0) *
            (if b j = true then (1 : ℤ) else 0)) := hobj
      exact Int.sub_one_lt_iff.mpr hobj'

/-! #### Raw Complexity Language and Partition Reduction -/

/-- Canonical flat representation of an integer QKP incumbent-improvement instance
`((w, C), (Q_flat, xInc_bits))` for Turing-machine complexity classes. -/
def qkpImprovementRawLanguage : Set ((List ℕ × ℕ) × (List ℤ × List Bool)) :=
  {p | (∀ w ∈ p.1.1, 1 ≤ w) ∧
    1 ≤ p.1.2 ∧
    p.2.1.length = p.1.1.length * p.1.1.length ∧
    p.2.2.length = p.1.1.length ∧
    (∑ i : Fin p.1.1.length, if p.2.2.getD i.1 false then p.1.1[i] else 0) ≤ p.1.2 ∧
    ∃ b : List Bool, b.length = p.1.1.length ∧
      (∑ i : Fin p.1.1.length, if b.getD i.1 false then p.1.1[i] else 0) ≤ p.1.2 ∧
      (∑ i : Fin p.1.1.length, ∑ j : Fin p.1.1.length,
        p.2.1.getD (i.1 * p.1.1.length + j.1) 0 *
          ((if p.2.2.getD i.1 false then (1 : ℤ) else 0) *
            (if p.2.2.getD j.1 false then (1 : ℤ) else 0))) <
      (∑ i : Fin p.1.1.length, ∑ j : Fin p.1.1.length,
        p.2.1.getD (i.1 * p.1.1.length + j.1) 0 *
          ((if b.getD i.1 false then (1 : ℤ) else 0) *
            (if b.getD j.1 false then (1 : ℤ) else 0)))}

/-- Definitional unfolding of `qkpImprovementRawLanguage`. -/
lemma qkpImprovementRawLanguage_def :
    qkpImprovementRawLanguage =
      {p : (List ℕ × ℕ) × (List ℤ × List Bool) | (∀ w ∈ p.1.1, 1 ≤ w) ∧
        1 ≤ p.1.2 ∧
        p.2.1.length = p.1.1.length * p.1.1.length ∧
        p.2.2.length = p.1.1.length ∧
        (∑ i : Fin p.1.1.length, if p.2.2.getD i.1 false then p.1.1[i] else 0) ≤ p.1.2 ∧
        ∃ b : List Bool, b.length = p.1.1.length ∧
          (∑ i : Fin p.1.1.length, if b.getD i.1 false then p.1.1[i] else 0) ≤ p.1.2 ∧
          (∑ i : Fin p.1.1.length, ∑ j : Fin p.1.1.length,
            p.2.1.getD (i.1 * p.1.1.length + j.1) 0 *
              ((if p.2.2.getD i.1 false then (1 : ℤ) else 0) *
                (if p.2.2.getD j.1 false then (1 : ℤ) else 0))) <
          (∑ i : Fin p.1.1.length, ∑ j : Fin p.1.1.length,
            p.2.1.getD (i.1 * p.1.1.length + j.1) 0 *
              ((if b.getD i.1 false then (1 : ℤ) else 0) *
                (if b.getD j.1 false then (1 : ℤ) else 0)))} := by
  rfl

/-- Convert a structured `IntQKPImprovementInstance` into its canonical raw tuple representation
for `qkpImprovementRawLanguage`. -/
def IntQKPImprovementInstance.toRaw (P : IntQKPImprovementInstance) :
    (List ℕ × ℕ) × (List ℤ × List Bool) :=
  let n := P.inst.dim
  let wList : List ℕ := List.ofFn P.inst.weights
  let qFlat : List ℤ :=
    (List.range (n * n)).map fun idx ↦
      if h : idx < n * n then
        have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
        P.inst.objMat ⟨idx / n, Nat.div_lt_of_lt_mul h⟩ ⟨idx % n, Nat.mod_lt idx hn⟩
      else 0
  let xList : List Bool := List.ofFn P.incumbentBool
  ((wList, P.inst.capacity), (qFlat, xList))

/-- Definitional unfolding of `IntQKPImprovementInstance.toRaw`. -/
lemma IntQKPImprovementInstance.toRaw_def (P : IntQKPImprovementInstance) :
    P.toRaw =
      let n := P.inst.dim
      let wList : List ℕ := List.ofFn P.inst.weights
      let qFlat : List ℤ :=
        (List.range (n * n)).map fun idx ↦
          if h : idx < n * n then
            have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
            P.inst.objMat ⟨idx / n, Nat.div_lt_of_lt_mul h⟩ ⟨idx % n, Nat.mod_lt idx hn⟩
          else 0
      let xList : List Bool := List.ofFn P.incumbentBool
      ((wList, P.inst.capacity), (qFlat, xList)) := by
  rfl

private lemma getD_ofFn_bool {n : ℕ} (f : Fin n → Bool) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k false = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk),
    Option.getD_some, List.getElem_ofFn]

/-- A structured `IntQKPImprovementInstance` admits a strict improvement if and only if its raw
tuple representation `P.toRaw` belongs to `qkpImprovementRawLanguage`. -/
theorem IntQKPImprovementInstance.toRaw_mem_qkpImprovementRawLanguage_iff
    (P : IntQKPImprovementInstance) :
    P.toRaw ∈ qkpImprovementRawLanguage ↔ P.HasStrictImprovement := by
  rw [qkpImprovementRawLanguage_def, Set.mem_ofPred_eq, P.hasStrictImprovement_iff_bool]
  have hw_eq : P.toRaw.1.1 = List.ofFn P.inst.weights := rfl
  have hx_eq : P.toRaw.2.2 = List.ofFn P.incumbentBool := rfl
  have hc_eq : P.toRaw.1.2 = P.inst.capacity := rfl
  have hwlen : P.toRaw.1.1.length = P.inst.dim := by rw [hw_eq, List.length_ofFn]
  have hqlen : P.toRaw.2.1.length = P.toRaw.1.1.length * P.toRaw.1.1.length := by
    rw [hwlen]; simp [toRaw_def]
  have hxlen : P.toRaw.2.2.length = P.toRaw.1.1.length := by
    rw [hwlen, hx_eq, List.length_ofFn]
  have hwpos : ∀ w ∈ P.toRaw.1.1, 1 ≤ w := by
    intro w hw
    rw [hw_eq, List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    exact P.inst.weights_pos i
  have hgetW : ∀ i : Fin P.toRaw.1.1.length,
      P.toRaw.1.1[i] = P.inst.weights (finCongr hwlen i) := by
    intro i
    change (List.ofFn P.inst.weights)[i.1]'(by rw [List.length_ofFn, ← hwlen]; exact i.2) =
      P.inst.weights ⟨i.1, hwlen ▸ i.2⟩
    rw [List.getElem_ofFn]
  have hgetX : ∀ i : Fin P.toRaw.1.1.length,
      P.toRaw.2.2.getD i.1 false = P.incumbentBool (finCongr hwlen i) := by
    intro i
    rw [hx_eq]
    exact getD_ofFn_bool P.incumbentBool (finCongr hwlen i).2
  have hgetQ : ∀ i j : Fin P.toRaw.1.1.length,
      P.toRaw.2.1.getD (i.1 * P.toRaw.1.1.length + j.1) 0 =
        P.inst.objMat (finCongr hwlen i) (finCongr hwlen j) := by
    intro i j
    have hi : i.1 < P.inst.dim := (finCongr hwlen i).2
    have hj : j.1 < P.inst.dim := (finCongr hwlen j).2
    have hn : 0 < P.inst.dim := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    have hidx : i.1 * P.inst.dim + j.1 < P.inst.dim * P.inst.dim := by nlinarith
    have hdiv : (i.1 * P.inst.dim + j.1) / P.inst.dim = i.1 := by
      rw [mul_comm i.1 P.inst.dim, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
    have hmod : (i.1 * P.inst.dim + j.1) % P.inst.dim = j.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    have hidx_eq : i.1 * P.toRaw.1.1.length + j.1 = i.1 * P.inst.dim + j.1 :=
      congrArg (fun m ↦ i.1 * m + j.1) hwlen
    change (List.map _ (List.range (P.inst.dim * P.inst.dim))).getD
      (i.1 * P.toRaw.1.1.length + j.1) 0 = _
    rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    simp only [Option.map_some, Option.getD_some, hidx, ↓reduceDIte]
    congr 1 <;> exact Fin.ext (by simp [hdiv, hmod])
  have hxwt :
      (∑ i : Fin P.toRaw.1.1.length,
        if P.toRaw.2.2.getD i.1 false then P.toRaw.1.1[i] else 0) ≤ P.toRaw.1.2 := by
    rw [hc_eq]
    have hsum :
        (∑ i : Fin P.toRaw.1.1.length,
          if P.toRaw.2.2.getD i.1 false then P.toRaw.1.1[i] else 0) =
        P.inst.natWeightBool P.incumbentBool := by
      simp_rw [hgetX, hgetW]
      exact Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun _ _ ↦ rfl
    rw [hsum]
    exact P.incumbent_feasible
  have hxobj :
      (∑ i : Fin P.toRaw.1.1.length, ∑ j : Fin P.toRaw.1.1.length,
        P.toRaw.2.1.getD (i.1 * P.toRaw.1.1.length + j.1) 0 *
          ((if P.toRaw.2.2.getD i.1 false then (1 : ℤ) else 0) *
            (if P.toRaw.2.2.getD j.1 false then (1 : ℤ) else 0))) =
      P.inst.intObjBool P.incumbentBool := by
    simp_rw [hgetQ, hgetX]
    refine Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun i _ ↦ ?_
    exact Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun _ _ ↦ rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_, _, _, _, _, b, _, hbwt, hbobj⟩
    let bf : Fin P.inst.dim → Bool := fun i ↦ b.getD i.1 false
    refine ⟨bf, ?_, ?_⟩
    · have hsum :
          (∑ i : Fin P.toRaw.1.1.length, if b.getD i.1 false then P.toRaw.1.1[i] else 0) =
          P.inst.natWeightBool bf := by
        simp_rw [hgetW]
        exact Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun _ _ ↦ rfl
      change P.inst.natWeightBool bf ≤ P.inst.capacity
      rw [← hsum]
      exact hbwt
    · have hsum :
          (∑ i : Fin P.toRaw.1.1.length, ∑ j : Fin P.toRaw.1.1.length,
            P.toRaw.2.1.getD (i.1 * P.toRaw.1.1.length + j.1) 0 *
              ((if b.getD i.1 false then (1 : ℤ) else 0) *
                (if b.getD j.1 false then (1 : ℤ) else 0))) =
          P.inst.intObjBool bf := by
        simp_rw [hgetQ]
        refine Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun i _ ↦ ?_
        exact Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun _ _ ↦ rfl
      rw [← hxobj, ← hsum]
      exact hbobj
  · rcases h with ⟨bf, hbwt, hbobj⟩
    refine ⟨hwpos, P.inst.capacity_pos, hqlen, hxlen, hxwt,
      List.ofFn bf, by rw [hwlen, List.length_ofFn], ?_, ?_⟩
    · have hgetb : ∀ i : Fin P.toRaw.1.1.length,
          (List.ofFn bf).getD i.1 false = bf (finCongr hwlen i) := fun i ↦
        getD_ofFn_bool bf (finCongr hwlen i).2
      have hsum :
          (∑ i : Fin P.toRaw.1.1.length,
            if (List.ofFn bf).getD i.1 false then P.toRaw.1.1[i] else 0) =
          P.inst.natWeightBool bf := by
        simp_rw [hgetb, hgetW]
        exact Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun _ _ ↦ rfl
      rw [hc_eq, hsum]
      exact hbwt
    · have hgetb : ∀ i : Fin P.toRaw.1.1.length,
          (List.ofFn bf).getD i.1 false = bf (finCongr hwlen i) := fun i ↦
        getD_ofFn_bool bf (finCongr hwlen i).2
      have hsum :
          (∑ i : Fin P.toRaw.1.1.length, ∑ j : Fin P.toRaw.1.1.length,
            P.toRaw.2.1.getD (i.1 * P.toRaw.1.1.length + j.1) 0 *
              ((if (List.ofFn bf).getD i.1 false then (1 : ℤ) else 0) *
                (if (List.ofFn bf).getD j.1 false then (1 : ℤ) else 0))) =
          P.inst.intObjBool bf := by
        simp_rw [hgetQ, hgetb]
        refine Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun i _ ↦ ?_
        exact Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun _ _ ↦ rfl
      rw [hxobj, hsum]
      exact hbobj

/-- Zig-zag natural-number encoding of an integer `z : ℤ`. -/
def encodeZigZagInt (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- Definitional unfolding of `encodeZigZagInt`. -/
lemma encodeZigZagInt_def (z : ℤ) :
    encodeZigZagInt z = if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1 := by rfl

/-- On natural-number casts `(n : ℤ)`, `encodeZigZagInt` doubles `n`. -/
@[simp, grind =]
lemma encodeZigZagInt_natCast (n : ℕ) : encodeZigZagInt (n : ℤ) = 2 * n := by
  simp [encodeZigZagInt_def]

/-- Prefix-free Boolean encoding of `List ℤ`. -/
def encodeIntList (zs : List ℤ) : List Bool :=
  encodeBinaryNatList (zs.map encodeZigZagInt)

/-- Definitional unfolding of `encodeIntList`. -/
lemma encodeIntList_def (zs : List ℤ) :
    encodeIntList zs = encodeBinaryNatList (zs.map encodeZigZagInt) := by rfl

/-- Prefix-free encoding of raw QKP incumbent-improvement instances into product tape symbols. -/
def encodeQKPImprovementRaw :
    (List ℕ × ℕ) × (List ℤ × List Bool) →
      List ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) :=
  encodeProdList
    (encodeProdList encodeBinaryNatList encodeBinaryNat)
    (encodeProdList encodeIntList (id : List Bool → List Bool))

/-- Definitional unfolding of `encodeQKPImprovementRaw`. -/
lemma encodeQKPImprovementRaw_def :
    encodeQKPImprovementRaw =
      encodeProdList
        (encodeProdList encodeBinaryNatList encodeBinaryNat)
        (encodeProdList encodeIntList (id : List Bool → List Bool)) := by
  rfl

/-- Reduction from `Computability.posPartitionLanguage` (`ds = [d₁, ..., dₙ]`, `n ≥ 2`, `dᵢ ≥ 1`)
to QKP incumbent improvement via QKP decision (`Q = diag(2d₁, ..., 2dₙ)`, `w = 2d`,
`C = K = ∑ dᵢ`) composed with the capacity-saturating gadget
`(Q', w', C, x^{inc} = (0, ..., 0, 1))`. -/
def posPartitionToQKPImprovement (ds : List ℕ) : (List ℕ × ℕ) × (List ℤ × List Bool) :=
  let n := ds.length
  let cap := ds.sum
  let w' := ds.map (2 * ·) ++ [cap]
  let n' := n + 1
  let qFlat : List ℤ :=
    (List.range (n' * n')).map fun idx ↦
      let r := idx / n'
      let c := idx % n'
      if r = c then
        if r < n then (2 * (ds.getD r 0 : ℤ)) else (cap : ℤ) - 1
      else 0
  let xInc : List Bool := List.replicate n false ++ [true]
  ((w', cap), (qFlat, xInc))

/-- Definitional unfolding of `posPartitionToQKPImprovement`. -/
lemma posPartitionToQKPImprovement_def (ds : List ℕ) :
    posPartitionToQKPImprovement ds =
      let n := ds.length
      let cap := ds.sum
      let w' := ds.map (2 * ·) ++ [cap]
      let n' := n + 1
      let qFlat : List ℤ :=
        (List.range (n' * n')).map fun idx ↦
          let r := idx / n'
          let c := idx % n'
          if r = c then
            if r < n then (2 * (ds.getD r 0 : ℤ)) else (cap : ℤ) - 1
          else 0
      let xInc : List Bool := List.replicate n false ++ [true]
      ((w', cap), (qFlat, xInc)) := by
  rfl

private lemma getD_posPartitionToQKPImprovement_qFlat (ds : List ℕ) (i j : Fin (ds.length + 1)) :
    (posPartitionToQKPImprovement ds).2.1.getD (i.1 * (ds.length + 1) + j.1) 0 =
      if i = j then
        if h : i.1 < ds.length then (2 * (ds[i.1]'h : ℤ)) else (ds.sum : ℤ) - 1
      else 0 := by
  have hi := i.2
  have hj := j.2
  have hidx : i.1 * (ds.length + 1) + j.1 < (ds.length + 1) * (ds.length + 1) := by nlinarith
  have hdiv : (i.1 * (ds.length + 1) + j.1) / (ds.length + 1) = i.1 := by
    rw [mul_comm i.1 (ds.length + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  have hmod : (i.1 * (ds.length + 1) + j.1) % (ds.length + 1) = j.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [posPartitionToQKPImprovement, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some, hdiv, hmod]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    split_ifs with hlt
    · simp [List.getElem?_eq_getElem hlt]
    · rfl
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp only [hij, hne, ↓reduceIte]

private lemma sum_fin_list_eq_sum (ds : List ℕ) :
    (∑ i : Fin ds.length, ds[i]) = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hs : (∑ i : Fin (d :: ds).length, (d :: ds)[i]) =
        (d :: ds)[0] + ∑ i : Fin ds.length, (d :: ds)[i.succ] :=
      Fin.sum_univ_succ (n := ds.length) (fun i : Fin (ds.length + 1) ↦ (d :: ds)[i])
    rw [hs]
    simp [List.sum_cons]

private lemma maskedSum_eq_sum_fin_getD (ds : List ℕ) (mask : List Bool) (side : Bool)
    (h : mask.length = ds.length) :
    maskedSum ds mask side =
      ∑ i : Fin ds.length, if mask.getD i.1 false = side then ds[i] else 0 := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at h
    | cons b bs =>
      have hs :
          (∑ i : Fin (d :: ds).length,
            if (b :: bs).getD i.1 false = side then (d :: ds)[i] else 0) =
          (if b = side then d else 0) +
            ∑ i : Fin ds.length, if bs.getD i.1 false = side then ds[i] else 0 :=
        Fin.sum_univ_succ (n := ds.length) (fun i : Fin (ds.length + 1) ↦
          if (b :: bs).getD i.1 false = side then (d :: ds)[i] else 0)
      rw [maskedSum_cons, hs, ih bs (by simpa using h)]

/-- Exact soundness and completeness of `posPartitionToQKPImprovement` from
`Computability.posPartitionLanguage` to `qkpImprovementRawLanguage`. -/
theorem posPartitionToQKPImprovement_mem_iff (ds : List ℕ) :
    posPartitionToQKPImprovement ds ∈ qkpImprovementRawLanguage ↔ ds ∈ posPartitionLanguage := by
  rw [mem_posPartitionLanguage_iff, mem_partitionLanguage_iff, qkpImprovementRawLanguage,
    Set.mem_ofPred_eq]
  set n := ds.length
  set cap := ds.sum
  have hwlen : (posPartitionToQKPImprovement ds).1.1.length = n + 1 := by
    simp [posPartitionToQKPImprovement, n]
  have hqlen : (posPartitionToQKPImprovement ds).2.1.length = (n + 1) * (n + 1) := by
    simp [posPartitionToQKPImprovement, n]
  have hxlen : (posPartitionToQKPImprovement ds).2.2.length = n + 1 := by
    simp [posPartitionToQKPImprovement, n]
  have heval : ∀ (v : List Bool),
      (∑ i : Fin (posPartitionToQKPImprovement ds).1.1.length,
        if v.getD i.1 false then (posPartitionToQKPImprovement ds).1.1[i] else 0) =
      (∑ i : Fin n, if v.getD i.1 false then 2 * ds[i] else 0) +
        (if v.getD n false then cap else 0) := by
    intro v
    have hcongr :
        (∑ i : Fin (posPartitionToQKPImprovement ds).1.1.length,
          if v.getD i.1 false then (posPartitionToQKPImprovement ds).1.1[i] else 0) =
        ∑ i : Fin (n + 1),
          if v.getD i.1 false then
            (ds.map (2 * ·) ++ [cap])[i.1]'(by simpa [n] using i.2) else 0 := by
      refine Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun i _ ↦ ?_
      simp only [posPartitionToQKPImprovement, cap]
      rfl
    rw [hcongr, Fin.sum_univ_castSucc
      (f := fun i : Fin (n + 1) ↦
        if v.getD i.1 false then
          (ds.map (2 * ·) ++ [cap])[i.1]'(by simpa [n] using i.2) else 0)]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.getElem_append_left (by simp [n])]
      simp
    · rw [List.getElem_append_right (by simp [n])]
      simp [n]
  have hqeval : ∀ (v : List Bool),
      (∑ i : Fin (posPartitionToQKPImprovement ds).1.1.length,
        ∑ j : Fin (posPartitionToQKPImprovement ds).1.1.length,
          (posPartitionToQKPImprovement ds).2.1.getD
            (i.1 * (posPartitionToQKPImprovement ds).1.1.length + j.1) 0 *
            ((if v.getD i.1 false then (1 : ℤ) else 0) *
              (if v.getD j.1 false then (1 : ℤ) else 0))) =
      (∑ i : Fin n, if v.getD i.1 false then 2 * (ds[i] : ℤ) else 0) +
        (if v.getD n false then (cap : ℤ) - 1 else 0) := by
    intro v
    have hcongr :
        (∑ i : Fin (posPartitionToQKPImprovement ds).1.1.length,
          ∑ j : Fin (posPartitionToQKPImprovement ds).1.1.length,
            (posPartitionToQKPImprovement ds).2.1.getD
              (i.1 * (posPartitionToQKPImprovement ds).1.1.length + j.1) 0 *
              ((if v.getD i.1 false then (1 : ℤ) else 0) *
                (if v.getD j.1 false then (1 : ℤ) else 0))) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (posPartitionToQKPImprovement ds).2.1.getD (i.1 * (n + 1) + j.1) 0 *
            ((if v.getD i.1 false then (1 : ℤ) else 0) *
              (if v.getD j.1 false then (1 : ℤ) else 0)) := by
      refine Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun i _ ↦ ?_
      refine Finset.sum_equiv (finCongr hwlen) (fun _ ↦ by simp) fun j _ ↦ ?_
      simp [hwlen]
    rw [hcongr]
    have hdiag :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (posPartitionToQKPImprovement ds).2.1.getD (i.1 * (n + 1) + j.1) 0 *
            ((if v.getD i.1 false then (1 : ℤ) else 0) *
              (if v.getD j.1 false then (1 : ℤ) else 0))) =
        ∑ i : Fin (n + 1),
          (posPartitionToQKPImprovement ds).2.1.getD (i.1 * (n + 1) + i.1) 0 *
            (if v.getD i.1 false then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · cases v.getD i.1 false <;> simp
      · intro j _ hji
        rw [getD_posPartitionToQKPImprovement_qFlat]
        simp [Ne.symm hji]
      · intro hi'
        exact False.elim (hi' (Finset.mem_univ i))
    rw [hdiag, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (posPartitionToQKPImprovement ds).2.1.getD
          ((Fin.castSucc i).1 * (n + 1) + (Fin.castSucc i).1) 0 *
        (if v.getD i.1 false then (1 : ℤ) else 0) =
        if v.getD i.1 false then 2 * (ds[i] : ℤ) else 0
      rw [getD_posPartitionToQKPImprovement_qFlat]
      simp only [↓reduceIte, Fin.val_castSucc, show i.1 < ds.length from i.2, ↓reduceDIte]
      cases v.getD i.1 false <;> simp
    · change (posPartitionToQKPImprovement ds).2.1.getD
          ((Fin.last n).1 * (n + 1) + (Fin.last n).1) 0 *
        (if v.getD n false then (1 : ℤ) else 0) = if v.getD n false then (cap : ℤ) - 1 else 0
      rw [getD_posPartitionToQKPImprovement_qFlat]
      simp only [↓reduceIte, Fin.val_last, show ¬n < ds.length from lt_irrefl ds.length,
        ↓reduceDIte]
      cases v.getD n false <;> simp [cap]
  have hxinc_get :
      ∀ k ≤ n, (posPartitionToQKPImprovement ds).2.2.getD k false = decide (k = n) := by
    intro k hk
    simp only [posPartitionToQKPImprovement, List.getD_eq_getElem?_getD]
    by_cases hkn : k = n
    · subst hkn
      rw [List.getElem?_append_right (by simp [n])]
      simp [n]
    · have hlt : k < n := by omega
      rw [List.getElem?_append_left (by simp [n, hlt])]
      simp [hkn]
  have hxinc_wt :
      (∑ i : Fin (posPartitionToQKPImprovement ds).1.1.length,
        if (posPartitionToQKPImprovement ds).2.2.getD i.1 false then
          (posPartitionToQKPImprovement ds).1.1[i] else 0) ≤
      (posPartitionToQKPImprovement ds).1.2 := by
    rw [heval]
    have hz : (∑ i : Fin n, if (posPartitionToQKPImprovement ds).2.2.getD i.1 false then
        2 * ds[i] else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hxinc_get i.1 i.2.le]
      simp [Nat.ne_of_lt i.2]
    rw [hz, hxinc_get n le_rfl]
    simp [posPartitionToQKPImprovement, cap]
  have hxinc_obj :
      (∑ i : Fin (posPartitionToQKPImprovement ds).1.1.length,
        ∑ j : Fin (posPartitionToQKPImprovement ds).1.1.length,
          (posPartitionToQKPImprovement ds).2.1.getD
            (i.1 * (posPartitionToQKPImprovement ds).1.1.length + j.1) 0 *
            ((if (posPartitionToQKPImprovement ds).2.2.getD i.1 false then (1 : ℤ) else 0) *
              (if (posPartitionToQKPImprovement ds).2.2.getD j.1 false then (1 : ℤ) else 0))) =
      (cap : ℤ) - 1 := by
    rw [hqeval]
    have hz : (∑ i : Fin n, if (posPartitionToQKPImprovement ds).2.2.getD i.1 false then
        2 * (ds[i] : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hxinc_get i.1 i.2.le]
      simp [Nat.ne_of_lt i.2]
    rw [hz, hxinc_get n le_rfl]
    simp
  constructor
  · rintro ⟨hwpos, hcap, _, _, _, b, hblen, hbwt, hbobj⟩
    have hn2 : 2 ≤ n := by
      by_contra hlt
      cases ds with
      | nil =>
        simp only [posPartitionToQKPImprovement, List.sum_nil] at hcap
        omega
      | cons d ds' =>
        cases ds' with
        | nil =>
          rw [heval] at hbwt
          rw [hxinc_obj, hqeval] at hbobj
          have hd1 : 1 ≤ d := by
            simpa [posPartitionToQKPImprovement] using hcap
          have hwt1 : (if b.getD 0 false = true then 2 * d else 0) +
              (if b.getD 1 false = true then d else 0) ≤ d := by
            have h := hbwt
            change (∑ i : Fin 1, if b.getD i.1 false = true then 2 * [d][i] else 0) +
              (if b.getD 1 false = true then d + 0 else 0) ≤ d + 0 at h
            rw [Fin.sum_univ_one] at h
            have h' : (if b.getD 0 false = true then 2 * d else 0) +
                (if b.getD 1 false = true then d else 0) ≤ d := by
              simpa [Fin.val_zero, Nat.add_zero] using h
            exact h'
          have hobj1 : (d : ℤ) - 1 <
              (if b.getD 0 false = true then 2 * (d : ℤ) else 0) +
                (if b.getD 1 false = true then (d : ℤ) - 1 else 0) := by
            have h := hbobj
            change ((d + 0 : ℕ) : ℤ) - 1 <
              (∑ i : Fin 1, if b.getD i.1 false = true then 2 * ([d][i] : ℤ) else 0) +
                (if b.getD 1 false = true then ((d + 0 : ℕ) : ℤ) - 1 else 0) at h
            rw [Fin.sum_univ_one] at h
            have h' : (d : ℤ) - 1 <
                (if b.getD 0 false = true then 2 * (d : ℤ) else 0) +
                  (if b.getD 1 false = true then (d : ℤ) - 1 else 0) := by
              simpa [Fin.val_zero, Nat.add_zero] using h
            exact h'
          cases hb0 : b.getD 0 false <;> cases hb1 : b.getD 1 false <;>
            simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte] at hwt1 hobj1 <;> omega
        | cons _ _ => simp [n] at hlt
    have hdpos : ∀ d ∈ ds, 1 ≤ d := by
      intro d hd
      have h2d := hwpos (2 * d) (by simp [posPartitionToQKPImprovement, hd])
      omega
    rw [heval] at hbwt
    rw [hxinc_obj, hqeval] at hbobj
    simp only [posPartitionToQKPImprovement] at hbwt
    have hbn : b.getD n false = false := by
      by_contra hbn'
      have hbnt : b.getD n false = true := Bool.eq_true_of_not_eq_false hbn'
      simp only [hbnt, ↓reduceIte] at hbwt hbobj
      have hsum0 : (∑ i : Fin n, if b.getD i.1 false then 2 * ds[i] else 0) = 0 := by omega
      have hbi0 : ∀ i : Fin n, b.getD i.1 false = false := by
        intro i
        by_contra hbi
        have hbit : b.getD i.1 false = true := Bool.eq_true_of_not_eq_false hbi
        have h1 : 1 ≤ ∑ j : Fin n, if b.getD j.1 false then 2 * ds[j] else 0 := by
          calc
            1 ≤ 2 * ds[i] := by have := hdpos ds[i] (List.getElem_mem i.2); omega
            _ = (if b.getD i.1 false then 2 * ds[i] else 0) := by rw [hbit]; rfl
            _ ≤ ∑ j : Fin n, if b.getD j.1 false then 2 * ds[j] else 0 :=
              Finset.single_le_sum (f := fun j : Fin n ↦ if b.getD j.1 false then 2 * ds[j] else 0)
                (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hz0 : (∑ i : Fin n, if b.getD i.1 false then 2 * (ds[i] : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hbi0 i]
        simp
      omega
    simp only [hbn, Bool.false_eq_true, ↓reduceIte, add_zero] at hbwt hbobj
    have hsum_nat : (∑ i : Fin n, if b.getD i.1 false then 2 * ds[i] else 0) = cap := by
      have hge : cap ≤ ∑ i : Fin n, if b.getD i.1 false then 2 * ds[i] else 0 := by
        have hcast : ((cap : ℤ)) ≤
            ∑ i : Fin n, if b.getD i.1 false then 2 * (ds[i] : ℤ) else 0 := by
          omega
        exact Int.ofNat_le.mp (by simpa using hcast)
      omega
    let mask : List Bool := (List.finRange n).map fun i ↦ b.getD i.1 false
    have hmlen : mask.length = ds.length := by simp [mask, n]
    have hgetm : ∀ i : Fin ds.length, mask.getD i.1 false = b.getD i.1 false := by
      intro i
      simp [mask, n, List.getD_eq_getElem?_getD]
    have hT : 2 * maskedSum ds mask true = cap := by
      rw [maskedSum_eq_sum_fin_getD ds mask true hmlen, Finset.mul_sum]
      have hcongr :
          (∑ i : Fin ds.length, 2 * if mask.getD i.1 false = true then ds[i] else 0) =
          ∑ i : Fin n, if b.getD i.1 false then 2 * ds[i] else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hgetm i]
        cases b.getD i.1 false <;> simp
      exact hcongr.trans hsum_nat
    have htot := maskedSum_true_add_false ds mask hmlen
    have hcap_def : cap = ds.sum := rfl
    exact ⟨hn2, hdpos, mask, hmlen, by omega⟩
  · rintro ⟨hn2, hdpos, mask, hmlen, heq⟩
    have htot := maskedSum_true_add_false ds mask hmlen
    have hsum_ge2 : 2 ≤ ds.sum := by
      rw [← sum_fin_list_eq_sum]
      let i0 : Fin ds.length := ⟨0, by omega⟩
      let i1 : Fin ds.length := ⟨1, by omega⟩
      have hne : i0 ≠ i1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
      calc
        2 = 1 + 1 := rfl
        _ ≤ ds[i0] + ds[i1] := Nat.add_le_add (hdpos _ (List.getElem_mem i0.2))
            (hdpos _ (List.getElem_mem i1.2))
        _ ≤ ∑ i : Fin ds.length, ds[i] :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
            (Finset.mem_univ i1) hne
    have hcap_pos : 1 ≤ cap := by omega
    have h2T_cap : 2 * maskedSum ds mask true = cap := by omega
    let b : List Bool := mask ++ [false]
    have hblen : b.length = (posPartitionToQKPImprovement ds).1.1.length := by
      simp [b, hmlen, hwlen, n]
    have hb_get : ∀ i : Fin n, b.getD i.1 false = mask.getD i.1 false := by
      intro i
      simp [b, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : i.1 < mask.length)]
    have hbn : b.getD n false = false := by
      simp [b, hmlen, n, List.getD_eq_getElem?_getD]
    have hsum_b : (∑ i : Fin n, if b.getD i.1 false then 2 * ds[i] else 0) = cap := by
      rw [← h2T_cap, maskedSum_eq_sum_fin_getD ds mask true hmlen, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb_get i]
      cases mask.getD i.1 false <;> simp
    refine ⟨?_, ?_, by rw [hwlen]; exact hqlen, by rw [hwlen]; exact hxlen,
      hxinc_wt, b, hblen, ?_, ?_⟩
    · intro w hw
      simp only [posPartitionToQKPImprovement, List.mem_append, List.mem_map,
        List.mem_singleton] at hw
      rcases hw with ⟨d, hd, rfl⟩ | rfl
      · have := hdpos d hd; omega
      · exact hcap_pos
    · simpa [posPartitionToQKPImprovement, cap] using hcap_pos
    · rw [heval, hbn, hsum_b]
      simp [posPartitionToQKPImprovement, cap]
    · rw [hxinc_obj, hqeval]
      have hcast :
          (∑ i : Fin n, if b.getD i.1 false then 2 * (ds[i] : ℤ) else 0) = (cap : ℤ) := by
        exact_mod_cast hsum_b
      simp only [hbn, Bool.false_eq_true, ↓reduceIte, add_zero, hcast]
      omega

end IncumbentHardness

/-! ### Section 2: Expressivity of the Autoregressive Parametrization -/

section Expressivity

/-- Universal approximation property of a sequence-to-sequence transformer family
`evalMap : Θ → (Fin n → ℝ) → (Fin n → ℝ)` on an input domain `K : Set (Fin n → ℝ)`: whenever
`K` is compact, every continuous sequence-to-sequence map `f : K → ℝ^n` can be uniformly
approximated to arbitrary tolerance `ε > 0` (`\label{prop:sequence-surjectivity}`,
Yun et al., 2020). -/
def HasUniversalSequenceApprox {n : ℕ} {Θ : Type*}
    (evalMap : Θ → (Fin n → ℝ) → (Fin n → ℝ)) (K : Set (Fin n → ℝ)) : Prop :=
  IsCompact K →
    ∀ (f : (Fin n → ℝ) → (Fin n → ℝ)), ContinuousOn f K → ∀ {ε : ℝ}, 0 < ε →
      ∃ θ : Θ, ∀ z ∈ K, ∀ i : Fin n, |evalMap θ z i - f z i| < ε

/-- Coordinatewise `1/2`-neighborhood implies exact agreement under threshold decoding
`hardDecodeVec` (Eq. 693-705). -/
theorem hardDecodeVec_eq_of_coord_lt_half {n : ℕ} {xStar xTil : Fin n → ℝ}
    (hxStar : IsBinaryVec xStar) (hclose : ∀ i : Fin n, |xTil i - xStar i| < (1 : ℝ) / 2) :
    hardDecodeVec xTil = xStar := by
  ext i
  rw [hardDecodeVec_apply, hardDecodeBit_def]
  have hi := hclose i
  rw [abs_lt] at hi
  rcases hxStar i with h0 | h1
  · rw [h0] at hi ⊢
    split_ifs with hgt
    · linarith
    · rfl
  · rw [h1] at hi ⊢
    split_ifs with hng
    · rfl
    · linarith

/-- **Proposition 1 (Part 1)**:
for every $x^\star \in \{0, 1\}^n$ and $\varepsilon \in (0, 1/2)$, a transformer class satisfying
the universal approximation property on a compact domain `K` admits parameters $\theta \in \Theta$
whose rollout $\tilde{x}_\theta = \mathrm{evalMap}(\theta, z_0)$ satisfies
$\|\tilde{x}_\theta - x^\star\|_\infty < \varepsilon$ (by continuity of the constant map
$f_{x^\star}(z) = x^\star$). -/
theorem exists_param_norm_sub_lt_of_universalApprox {n : ℕ} {Θ : Type*}
    {evalMap : Θ → (Fin n → ℝ) → (Fin n → ℝ)} {K : Set (Fin n → ℝ)}
    (hU : HasUniversalSequenceApprox evalMap K) (hK : IsCompact K)
    {z₀ : Fin n → ℝ} (hz₀ : z₀ ∈ K)
    {xStar : Fin n → ℝ} (hxStar : IsBinaryVec xStar) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ θ : Θ, (∀ i : Fin n, |evalMap θ z₀ i - xStar i| < ε) ∧
      hardDecodeVec (evalMap θ z₀) = xStar := by
  obtain ⟨θ, hθ⟩ := hU hK (fun _ ↦ xStar) continuousOn_const hε.1
  exact ⟨θ, hθ z₀ hz₀, hardDecodeVec_eq_of_coord_lt_half hxStar fun i ↦
    (hθ z₀ hz₀ i).trans hε.2⟩

/-- **Proposition 1 (Part 2)**:
threshold decoding at $1/2$ (`hardDecodeVec`) maps the parameter space $\Theta$ surjectively onto
the entire binary hypercube $\{0, 1\}^n$. -/
theorem surjective_hardDecode_of_universalApprox {n : ℕ} {Θ : Type*}
    {evalMap : Θ → (Fin n → ℝ) → (Fin n → ℝ)} {K : Set (Fin n → ℝ)}
    (hU : HasUniversalSequenceApprox evalMap K) (hK : IsCompact K)
    {z₀ : Fin n → ℝ} (hz₀ : z₀ ∈ K) :
    Set.range (fun θ : Θ ↦ hardDecodeVec (evalMap θ z₀)) = {x : Fin n → ℝ | IsBinaryVec x} := by
  ext xStar
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, rfl⟩
    exact isBinaryVec_hardDecodeVec _
  · intro hxStar
    obtain ⟨θ, _, hdec⟩ := exists_param_norm_sub_lt_of_universalApprox hU hK hz₀ hxStar
      (ε := (1 : ℝ) / 4) ⟨by norm_num, by norm_num⟩
    exact ⟨θ, hdec⟩

/-- Continuous autoregressive rollout $\tilde{x}_T \in (0, 1)^n$ generated by
`T : SequenceTransformer 1 1 1 1 1 1 1 n n` conditioned on input `X` (defined directly via
`autoregressiveRollout` at `g = 0` and `τ = 1`). -/
noncomputable def sequenceTransformerRollout {n : ℕ} (act : ℝ → ℝ) (eps : ℝ)
    (T : SequenceTransformer 1 1 1 1 1 1 1 n n) (X : Fin n → Fin 1 → ℝ) : Fin n → ℝ :=
  autoregressiveRollout T act eps X 0 1

/-- Definitional unfolding of `sequenceTransformerRollout` in terms of `autoregressiveRollout`. -/
lemma sequenceTransformerRollout_def {n : ℕ} (act : ℝ → ℝ) (eps : ℝ)
    (T : SequenceTransformer 1 1 1 1 1 1 1 n n) (X : Fin n → Fin 1 → ℝ) :
    sequenceTransformerRollout act eps T X = autoregressiveRollout T act eps X 0 1 := by rfl

/-- At coordinate `i : Fin n`, `sequenceTransformerRollout` equals the step-`i` causal
`evalSigmoid` prediction. -/
theorem sequenceTransformerRollout_apply {n : ℕ} (act : ℝ → ℝ) (eps : ℝ)
    (T : SequenceTransformer 1 1 1 1 1 1 1 n n) (X : Fin n → Fin 1 → ℝ) (i : Fin n) :
    sequenceTransformerRollout act eps T X i =
      T.evalSigmoid act eps X
        (prefixTargetSeq n (autoregressivePrefix T act eps X 0 1 i.1 i.2.le)) i 0 :=
  autoregressiveRollout_zero_one_apply T act eps X i

private noncomputable def binaryTargetTransformer {n : ℕ} (xStar : Fin n → ℝ) (c : ℝ) :
    SequenceTransformer 1 1 1 1 1 1 1 n n where
  inEmbed := ⟨0, 0⟩
  outEmbed := ⟨0, 0⟩
  posEncIn := fun _ _ ↦ 0
  posEncOut := fun i _ ↦ if xStar i = 1 then c else -c
  encoder := []
  decoder := []
  outProj := ⟨1, 0⟩

private lemma binaryTargetTransformer_evalSigmoid {n : ℕ} (act : ℝ → ℝ) (eps : ℝ)
    (xStar : Fin n → ℝ) (c : ℝ) (X Y : Fin n → Fin 1 → ℝ) (i : Fin n) :
    (binaryTargetTransformer xStar c).evalSigmoid act eps X Y i 0 =
      if xStar i = 1 then Real.sigmoid c else Real.sigmoid (-c) := by
  have hlin : (binaryTargetTransformer xStar c).eval act eps X Y i 0 =
      if xStar i = 1 then c else -c := by
    simp [binaryTargetTransformer, SequenceTransformer.eval_apply,
      SequenceTransformer.decode_def, SequenceTransformer.encode_def,
      TransformerEncoderLayer.evalStack_nil, TransformerDecoderLayer.evalStack_nil,
      SequenceTransformer.embedOut_apply, AffineLayer.eval_apply]
  rw [SequenceTransformer.evalSigmoid_apply, hlin]
  exact apply_ite Real.sigmoid (xStar i = 1) c (-c)

/-- **Constructive Proposition 1 (Part 1)**:
for every sequence length `n`, binary target $x^\star \in \{0, 1\}^n$, and
$\varepsilon \in (0, 1/2)$, there exists an explicit
`SequenceTransformer 1 1 1 1 1 1 1 n n` whose continuous autoregressive rollout satisfies
$\|\tilde{x}_T - x^\star\|_\infty < \varepsilon$. -/
theorem exists_sequenceTransformer_rollout_approx {n : ℕ} (act : ℝ → ℝ) (eps : ℝ)
    (X : Fin n → Fin 1 → ℝ) {xStar : Fin n → ℝ} (hxStar : IsBinaryVec xStar)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ T : SequenceTransformer 1 1 1 1 1 1 1 n n,
      ∀ i : Fin n, |sequenceTransformerRollout act eps T X i - xStar i| < ε := by
  have hhalf_pos : 0 < ε / 2 := by linarith [hε.1]
  let p : ℝ := 1 - ε / 2
  have hp_pos : 0 < p := by dsimp only [p]; linarith [hε.2]
  have hp_lt : p < 1 := by dsimp only [p]; linarith [hε.1]
  let c : ℝ := Real.log (p / (1 - p))
  refine ⟨binaryTargetTransformer xStar c, fun i ↦ ?_⟩
  rw [sequenceTransformerRollout_apply, binaryTargetTransformer_evalSigmoid]
  have hsig_pos : Real.sigmoid c = p := Real.sigmoid_log_div_one_sub hp_pos hp_lt
  have hsig_neg : Real.sigmoid (-c) = ε / 2 := by
    rw [Real.sigmoid_neg, hsig_pos]
    dsimp only [p]
    ring
  rcases hxStar i with h0 | h1
  · rw [h0]
    simp only [zero_ne_one, ↓reduceIte, hsig_neg, sub_zero, abs_of_pos hhalf_pos]
    linarith [hε.1]
  · rw [h1]
    simp only [↓reduceIte, hsig_pos]
    have habs : |p - 1| = ε / 2 := by
      have : p - 1 = -(ε / 2) := by dsimp only [p]; ring
      rw [this, abs_neg, abs_of_pos hhalf_pos]
    rw [habs]
    linarith [hε.1]

/-- **Constructive Proposition 1 (Part 2)**:
threshold decoding at $1/2$ maps `SequenceTransformer 1 1 1 1 1 1 1 n n` surjectively onto the
entire binary hypercube $\{0, 1\}^n$. -/
theorem surjective_sequenceTransformer_hardDecode {n : ℕ} (act : ℝ → ℝ) (eps : ℝ)
    (X : Fin n → Fin 1 → ℝ) :
    Set.range (fun T : SequenceTransformer 1 1 1 1 1 1 1 n n ↦
      hardDecodeVec (sequenceTransformerRollout act eps T X)) =
      {x : Fin n → ℝ | IsBinaryVec x} := by
  ext xStar
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨T, rfl⟩
    exact isBinaryVec_hardDecodeVec _
  · intro hxStar
    obtain ⟨T, hT⟩ := exists_sequenceTransformer_rollout_approx act eps X hxStar
      (ε := (1 : ℝ) / 4) ⟨by norm_num, by norm_num⟩
    exact ⟨T, hardDecodeVec_eq_of_coord_lt_half hxStar fun i ↦
      (hT i).trans_le (by norm_num)⟩

/-- **Corollary 1 (`\label{cor:theta-hardness}`, Appendix `\label{theta-hardness}`)**:
whenever hard-decoded transformer parameters cover $\{0, 1\}^n$ (`hsurj`), deciding whether there
exists $\theta \in \Theta$ whose decoded vector $\hat{x}_\theta$ is BQIP-feasible
($A\hat{x}_\theta \le b$) and achieves $\hat{x}_\theta^\top Q \hat{x}_\theta > M$ is equivalent to
the corresponding binary quadratic decision problem over $x \in \{0, 1\}^n$. -/
theorem exists_param_bqip_gt_iff {m n : ℕ} {Θ : Type*}
    {hardRollout : Θ → Fin n → ℝ}
    (hsurj : Set.range hardRollout = {x : Fin n → ℝ | IsBinaryVec x})
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : ℝ) :
    (∃ θ : Θ, IsBQIPFeasible A b (hardRollout θ) ∧ M < bqipObj Q (hardRollout θ)) ↔
      (∃ x : Fin n → ℝ, IsBQIPFeasible A b x ∧ M < bqipObj Q x) := by
  constructor
  · rintro ⟨θ, hfeas, hobj⟩
    exact ⟨hardRollout θ, hfeas, hobj⟩
  · rintro ⟨x, hfeas, hobj⟩
    have hxbin : x ∈ Set.range hardRollout := by
      rw [hsurj]
      exact (isBQIPFeasible_iff.mp hfeas).1
    obtain ⟨θ, rfl⟩ := hxbin
    exact ⟨θ, hfeas, hobj⟩

/-- **Constructive Corollary 1**: specialization of
`exists_param_bqip_gt_iff` to `SequenceTransformer 1 1 1 1 1 1 1 n n`. -/
theorem exists_sequenceTransformer_bqip_gt_iff {m n : ℕ} (act : ℝ → ℝ) (eps : ℝ)
    (X : Fin n → Fin 1 → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : ℝ) :
    (∃ T : SequenceTransformer 1 1 1 1 1 1 1 n n,
      IsBQIPFeasible A b (hardDecodeVec (sequenceTransformerRollout act eps T X)) ∧
      M < bqipObj Q (hardDecodeVec (sequenceTransformerRollout act eps T X))) ↔
      (∃ x : Fin n → ℝ, IsBQIPFeasible A b x ∧ M < bqipObj Q x) :=
  exists_param_bqip_gt_iff (surjective_sequenceTransformer_hardDecode act eps X) Q A b M

end Expressivity

end Papers.arxiv_2610_02528
