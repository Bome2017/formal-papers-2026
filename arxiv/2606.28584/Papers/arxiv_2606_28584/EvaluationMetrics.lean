module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Amaral, Geovani N. Grapiglia, Cassio
   M. Oishi, "Robust Sparse Identification of Nonlinear Dynamics via Least Trimmed Squares",
   arXiv:2606.28584, https://arxiv.org/abs/2606.28584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.SymmDiff

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation Metrics and Stencil Contamination Analysis for ILTS-SINDy

This module formalizes the sparse-recovery evaluation metrics, multi-trial aggregation measures,
outlier-detection recall under deliberate outlier overestimation, and 3-point finite-difference
stencil contamination bounds for Iterative Least Trimmed Squares SINDy (ILTS-SINDy), proved in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_28584.truePositives`, `Papers.arxiv_2606_28584.trueNegatives`,
  `Papers.arxiv_2606_28584.falsePositives`, `Papers.arxiv_2606_28584.falseNegatives`:
  binary classification confusion counts for comparing ground-truth and estimated supports, with
  partition identity `confusion_sum_eq_card` and symmetric-difference identity
  `falsePositives_add_falseNegatives_eq_card_symmDiff`.
* `Papers.arxiv_2606_28584.supportAccuracy`, `Papers.arxiv_2606_28584.vecSupport`,
  `Papers.arxiv_2606_28584.coeffSupport`: support recovery accuracy and active-term supports for
  vectors and SINDy coefficient matrices, together with exact recovery characterizations
  `supportAccuracy_eq_one_iff` and `supportAccuracy_coeffSupport_eq_one_iff`.
* `Papers.arxiv_2606_28584.meanSupportAccuracy`, `Papers.arxiv_2606_28584.exactRecoveryRate`:
  multi-trial mean support recovery accuracy and exact recovery rate, ordering inequality
  `exactRecoveryRate_le_meanSupportAccuracy`, unit-value equivalence
  `meanSupportAccuracy_eq_one_iff_exactRecoveryRate_eq_one`, and strict separation witness
  `exists_high_meanAccuracy_zero_exactRecoveryRate` on 100 trials of the 48-feature Lorenz space.
* `Papers.arxiv_2606_28584.outlierRecall`: anomaly-detection recall on trajectory snapshots,
  exact coverage characterization `outlierRecall_eq_one_iff`, and false-positive invariance vs.
  accuracy suppression (`outlierRecall_insert_of_notMem`, `supportAccuracy_insert_lt_of_notMem`).
* `Papers.arxiv_2606_28584.outlierCount`, `Papers.arxiv_2606_28584.targetInlierCount`,
  `Papers.arxiv_2606_28584.stencilNeighborhood`: corrupted snapshot count, ILTS target inlier
  budget, and 3-point central finite-difference contamination neighborhood, with tight factor-3
  bound `card_stencilNeighborhood_le_three_mul`, interior sharpness theorems
  `card_stencilNeighborhood_singleton_interior` and
  `card_stencilNeighborhood_eq_three_mul_of_separated`, and uncorrupted-budget corollaries
  `targetInlierCount_three_le_uncorrupted_of_le_floor` and
  `targetInlierCount_three_le_uncorrupted_of_eq_card`.

## Source correspondence

* Section 3.1 (`\label{sec:num_results}` in `arxiv_version.tex`):
  corrupted snapshot cardinality `outlierCount`, support recovery accuracy `\label{eq:accuracy}`
  (`supportAccuracy`), multi-trial mean accuracy (`meanSupportAccuracy`), exact recovery rate
  (`exactRecoveryRate`), central-difference target inlier count `p = (m + 1) - ⌊3 q (m + 1)⌋`
  (`targetInlierCount`), and Section 3.2 separation between high mean support accuracy and zero
  exact recovery rate (`exists_high_meanAccuracy_zero_exactRecoveryRate`).
* Appendix A (`\label{app:ablation}` in `arxiv_version.tex`):
  outlier detection recall `\label{eq:recall}` (`outlierRecall`), accuracy suppression vs. recall
  preservation under false-positive inflation (`outlierRecall_insert_of_notMem`,
  `supportAccuracy_insert_lt_of_notMem`), general multiplier target inlier formula
  `\label{eq:inlier_count}` (`targetInlierCount`), and 3-point stencil spread factor 3
  (`stencilNeighborhood`, `card_stencilNeighborhood_le_three_mul`,
  `card_stencilNeighborhood_eq_three_mul_of_separated`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_28584

/-! ### 1. Confusion Counts and Support Recovery Accuracy -/

section ConfusionDecidable

variable {U : Type*} [DecidableEq U]

/-- Number of true positives (`\mathrm{TP}`): elements belonging to both the ground-truth support
`S_true` and the estimated support `S_est`. -/
def truePositives (S_true S_est : Finset U) : ℕ := (S_true ∩ S_est).card

/-- Number of false positives (`\mathrm{FP}`): elements in the estimated support `S_est` that do
not belong to the ground-truth support `S_true`. -/
def falsePositives (S_true S_est : Finset U) : ℕ := (S_est \ S_true).card

/-- Number of false negatives (`\mathrm{FN}`): elements in the ground-truth support `S_true`
missed by the estimated support `S_est`. -/
def falseNegatives (S_true S_est : Finset U) : ℕ := (S_true \ S_est).card

theorem truePositives_def (S_true S_est : Finset U) :
    truePositives S_true S_est = (S_true ∩ S_est).card := rfl

theorem falsePositives_def (S_true S_est : Finset U) :
    falsePositives S_true S_est = (S_est \ S_true).card := rfl

theorem falseNegatives_def (S_true S_est : Finset U) :
    falseNegatives S_true S_est = (S_true \ S_est).card := rfl

@[simp, grind =]
theorem truePositives_self (S : Finset U) : truePositives S S = S.card := by simp [truePositives]

@[simp, grind =]
theorem truePositives_empty_left (S : Finset U) : truePositives ∅ S = 0 := by simp [truePositives]

@[simp, grind =]
theorem truePositives_empty_right (S : Finset U) : truePositives S ∅ = 0 := by simp [truePositives]

@[simp, grind =]
theorem falsePositives_self (S : Finset U) : falsePositives S S = 0 := by simp [falsePositives]

@[simp, grind =]
theorem falsePositives_empty_left (S : Finset U) : falsePositives ∅ S = S.card := by
  simp [falsePositives]

@[simp, grind =]
theorem falsePositives_empty_right (S : Finset U) : falsePositives S ∅ = 0 := by
  simp [falsePositives]

@[simp, grind =]
theorem falseNegatives_self (S : Finset U) : falseNegatives S S = 0 := by simp [falseNegatives]

@[simp, grind =]
theorem falseNegatives_empty_left (S : Finset U) : falseNegatives ∅ S = 0 := by
  simp [falseNegatives]

@[simp, grind =]
theorem falseNegatives_empty_right (S : Finset U) : falseNegatives S ∅ = S.card := by
  simp [falseNegatives]

/-- True positives are symmetric in the ground-truth and estimated supports. -/
theorem truePositives_symm (S_true S_est : Finset U) :
    truePositives S_true S_est = truePositives S_est S_true := by
  simp only [truePositives, Finset.inter_comm]

/-- Swapping ground-truth and estimated supports exchanges false positives and false negatives. -/
theorem falsePositives_eq_falseNegatives (S_true S_est : Finset U) :
    falsePositives S_true S_est = falseNegatives S_est S_true := rfl

/-- Swapping ground-truth and estimated supports exchanges false negatives and false positives. -/
theorem falseNegatives_eq_falsePositives (S_true S_est : Finset U) :
    falseNegatives S_true S_est = falsePositives S_est S_true := rfl

/-- True positives and false negatives partition the ground-truth support `S_true`. -/
theorem truePositives_add_falseNegatives_eq_card (S_true S_est : Finset U) :
    truePositives S_true S_est + falseNegatives S_true S_est = S_true.card :=
  Finset.card_inter_add_card_sdiff S_true S_est

/-- True positives and false positives partition the estimated support `S_est`. -/
theorem truePositives_add_falsePositives_eq_card (S_true S_est : Finset U) :
    truePositives S_true S_est + falsePositives S_true S_est = S_est.card := by
  rw [truePositives_symm]
  exact Finset.card_inter_add_card_sdiff S_est S_true

/-- The total number of misclassified elements (`\mathrm{FP} + \mathrm{FN}`) equals the
cardinality of the symmetric difference `symmDiff S_true S_est`. -/
theorem falsePositives_add_falseNegatives_eq_card_symmDiff (S_true S_est : Finset U) :
    falsePositives S_true S_est + falseNegatives S_true S_est =
      (symmDiff S_true S_est).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.add_comm]
  rfl

private theorem truePositives_insert_of_notMem {S_true S_est : Finset U} {x : U}
    (hx : x ∉ S_true) :
    truePositives S_true (insert x S_est) = truePositives S_true S_est := by
  unfold truePositives
  congr 1
  ext y
  simp only [Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨hy, h⟩ ↦ ⟨hy, h.resolve_left fun hxy ↦ hx (hxy ▸ hy)⟩,
    fun ⟨hy, hy'⟩ ↦ ⟨hy, Or.inr hy'⟩⟩

private theorem falseNegatives_insert_of_notMem {S_true S_est : Finset U} {x : U}
    (hx : x ∉ S_true) :
    falseNegatives S_true (insert x S_est) = falseNegatives S_true S_est := by
  unfold falseNegatives
  congr 1
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
  exact ⟨fun ⟨hy, _, hy'⟩ ↦ ⟨hy, hy'⟩,
    fun ⟨hy, hy'⟩ ↦ ⟨hy, fun hxy ↦ hx (hxy ▸ hy), hy'⟩⟩

end ConfusionDecidable

section ConfusionFintype

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Number of true negatives (`\mathrm{TN}`): elements of the ambient finite universe `U`
belonging to neither `S_true` nor `S_est`. -/
def trueNegatives (S_true S_est : Finset U) : ℕ :=
  ((Finset.univ \ S_true) ∩ (Finset.univ \ S_est)).card

theorem trueNegatives_def (S_true S_est : Finset U) :
    trueNegatives S_true S_est = ((Finset.univ \ S_true) ∩ (Finset.univ \ S_est)).card := rfl

@[simp, grind =]
theorem trueNegatives_self (S : Finset U) : trueNegatives S S = Fintype.card U - S.card := by
  simp [trueNegatives, Finset.card_sdiff]

@[simp, grind =]
theorem trueNegatives_empty_left (S : Finset U) :
    trueNegatives ∅ S = Fintype.card U - S.card := by
  simp [trueNegatives, Finset.card_sdiff]

@[simp, grind =]
theorem trueNegatives_empty_right (S : Finset U) :
    trueNegatives S ∅ = Fintype.card U - S.card := by
  simp [trueNegatives, Finset.card_sdiff]

/-- True negatives are symmetric in the ground-truth and estimated supports. -/
theorem trueNegatives_symm (S_true S_est : Finset U) :
    trueNegatives S_true S_est = trueNegatives S_est S_true := by
  simp only [trueNegatives, Finset.inter_comm]

/-- True negatives and false positives partition the ground-truth complement
`Finset.univ \ S_true`. -/
theorem trueNegatives_add_falsePositives_eq_card_compl (S_true S_est : Finset U) :
    trueNegatives S_true S_est + falsePositives S_true S_est =
      (Finset.univ \ S_true).card := by
  have hinter : (Finset.univ \ S_true) ∩ S_est = S_est \ S_true := by ext x; simp [and_comm]
  have hsdiff : (Finset.univ \ S_true) \ S_est =
      (Finset.univ \ S_true) ∩ (Finset.univ \ S_est) := by ext x; simp
  have hpart := Finset.card_inter_add_card_sdiff (Finset.univ \ S_true) S_est
  rw [hinter, hsdiff, Nat.add_comm] at hpart
  exact hpart

/-- Exact partition identity: true positives, true negatives, false positives, and false negatives
sum to the cardinality of the ambient finite universe `U`. -/
theorem confusion_sum_eq_card (S_true S_est : Finset U) :
    truePositives S_true S_est + trueNegatives S_true S_est +
      falsePositives S_true S_est + falseNegatives S_true S_est = Fintype.card U := by
  have h1 := truePositives_add_falseNegatives_eq_card S_true S_est
  have h2 := trueNegatives_add_falsePositives_eq_card_compl S_true S_est
  have h3 : S_true.card + (Finset.univ \ S_true).card = Fintype.card U := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S_true), Finset.card_univ]
    exact Nat.add_sub_of_le (Finset.card_le_univ S_true)
  omega

/-- Correctly classified elements (`\mathrm{TP} + \mathrm{TN}`) together with the symmetric
difference (`\mathrm{FP} + \mathrm{FN}`) exhaust `U`. -/
theorem truePositives_add_trueNegatives_add_card_symmDiff (S_true S_est : Finset U) :
    truePositives S_true S_est + trueNegatives S_true S_est +
      (symmDiff S_true S_est).card = Fintype.card U := by
  rw [← falsePositives_add_falseNegatives_eq_card_symmDiff]
  have h := confusion_sum_eq_card S_true S_est
  omega

private theorem trueNegatives_insert_add_one_of_notMem {S_true S_est : Finset U} {x : U}
    (hx_true : x ∉ S_true) (hx_est : x ∉ S_est) :
    trueNegatives S_true (insert x S_est) + 1 = trueNegatives S_true S_est := by
  unfold trueNegatives
  have hmem : x ∈ (Finset.univ \ S_true) ∩ (Finset.univ \ S_est) := by simp [hx_true, hx_est]
  have heq : (Finset.univ \ S_true) ∩ (Finset.univ \ insert x S_est) =
      ((Finset.univ \ S_true) ∩ (Finset.univ \ S_est)).erase x := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or, Finset.mem_erase]
    tauto
  rw [heq]
  exact Finset.card_erase_add_one hmem

/-- Support recovery accuracy `\mathrm{Acc} = (\mathrm{TP} + \mathrm{TN}) /
(\mathrm{TP} + \mathrm{TN} + \mathrm{FP} + \mathrm{FN})` for comparing an estimated support `S_est`
with a ground-truth support `S_true` in `U`. -/
noncomputable def supportAccuracy (S_true S_est : Finset U) : ℝ :=
  ((truePositives S_true S_est + trueNegatives S_true S_est : ℕ) : ℝ) /
    ((truePositives S_true S_est + trueNegatives S_true S_est +
      falsePositives S_true S_est + falseNegatives S_true S_est : ℕ) : ℝ)

theorem supportAccuracy_def (S_true S_est : Finset U) :
    supportAccuracy S_true S_est =
      ((truePositives S_true S_est + trueNegatives S_true S_est : ℕ) : ℝ) /
        ((truePositives S_true S_est + trueNegatives S_true S_est +
          falsePositives S_true S_est + falseNegatives S_true S_est : ℕ) : ℝ) := rfl

/-- Support recovery accuracy equals `(\mathrm{TP} + \mathrm{TN}) / |U|`. -/
theorem supportAccuracy_eq_div_card (S_true S_est : Finset U) :
    supportAccuracy S_true S_est =
      ((truePositives S_true S_est + trueNegatives S_true S_est : ℕ) : ℝ) /
        (Fintype.card U : ℝ) := by
  rw [supportAccuracy_def, confusion_sum_eq_card]

/-- Support recovery accuracy is nonnegative. -/
theorem supportAccuracy_nonneg (S_true S_est : Finset U) :
    0 ≤ supportAccuracy S_true S_est := by
  rw [supportAccuracy_eq_div_card]
  positivity

/-- Support recovery accuracy is bounded above by `1`. -/
theorem supportAccuracy_le_one (S_true S_est : Finset U) :
    supportAccuracy S_true S_est ≤ 1 := by
  rw [supportAccuracy_eq_div_card]
  have hle : truePositives S_true S_est + trueNegatives S_true S_est ≤ Fintype.card U := by
    have h := confusion_sum_eq_card S_true S_est
    omega
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)

/-- Support recovery accuracy is symmetric in its two support arguments. -/
theorem supportAccuracy_symm (S_true S_est : Finset U) :
    supportAccuracy S_true S_est = supportAccuracy S_est S_true := by
  rw [supportAccuracy_eq_div_card, supportAccuracy_eq_div_card,
    truePositives_symm, trueNegatives_symm]

/-- On a nonempty feature universe `U`, perfect support agreement achieves accuracy `1`. -/
@[simp, grind =]
theorem supportAccuracy_self [Nonempty U] (S : Finset U) :
    supportAccuracy S S = 1 := by
  rw [supportAccuracy_eq_div_card]
  have hsum := confusion_sum_eq_card S S
  simp only [falsePositives_self, falseNegatives_self, add_zero] at hsum
  rw [hsum]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- On a nonempty universe `U`, support recovery accuracy equals `1 - |S_true ∆ S_est| / |U|`. -/
theorem supportAccuracy_eq_one_sub_symmDiff_div [Nonempty U] (S_true S_est : Finset U) :
    supportAccuracy S_true S_est =
      1 - ((symmDiff S_true S_est).card : ℝ) / (Fintype.card U : ℝ) := by
  rw [supportAccuracy_eq_div_card]
  have hpos : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ((truePositives S_true S_est + trueNegatives S_true S_est : ℕ) : ℝ) =
      (Fintype.card U : ℝ) - ((symmDiff S_true S_est).card : ℝ) := by
    have hcast : ((truePositives S_true S_est + trueNegatives S_true S_est +
        (symmDiff S_true S_est).card : ℕ) : ℝ) = (Fintype.card U : ℝ) := by
      exact_mod_cast truePositives_add_trueNegatives_add_card_symmDiff S_true S_est
    push_cast at hcast ⊢
    linarith
  rw [hsum, sub_div, div_self hpos]

/-- Exact support recovery characterization: on a nonempty feature universe `U`,
`supportAccuracy S_true S_est = 1` if and only if `S_est = S_true`. -/
theorem supportAccuracy_eq_one_iff [Nonempty U] (S_true S_est : Finset U) :
    supportAccuracy S_true S_est = 1 ↔ S_est = S_true := by
  rw [supportAccuracy_eq_one_sub_symmDiff_div]
  have hpos : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro h
    have hdiv : ((symmDiff S_true S_est).card : ℝ) / (Fintype.card U : ℝ) = 0 := by linarith
    have hcard : (symmDiff S_true S_est).card = 0 :=
      Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hpos)
    exact (symmDiff_eq_bot.mp (Finset.card_eq_zero.mp hcard)).symm
  · rintro rfl
    simp

end ConfusionFintype

section CoefficientSupports

/-- Active feature support `{j : α j ≠ 0}` of a coefficient vector `α : Fin d → ℝ`. -/
noncomputable def vecSupport {d : ℕ} (α : Fin d → ℝ) : Finset (Fin d) :=
  @Finset.filter (Fin d) (fun j ↦ α j ≠ 0) (Classical.decPred _) Finset.univ

theorem vecSupport_def {d : ℕ} (α : Fin d → ℝ) :
    vecSupport α =
      @Finset.filter (Fin d) (fun j ↦ α j ≠ 0) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_vecSupport {d : ℕ} {α : Fin d → ℝ} {j : Fin d} :
    j ∈ vecSupport α ↔ α j ≠ 0 := by simp [vecSupport]

@[simp, grind =]
theorem vecSupport_zero {d : ℕ} : vecSupport (0 : Fin d → ℝ) = ∅ := by ext j; simp

/-- Unit support recovery accuracy for coefficient vectors of positive dimension characterizes
exact agreement of their active supports. -/
theorem supportAccuracy_vecSupport_eq_one_iff {d : ℕ} (hd : 0 < d)
    (α_true α_est : Fin d → ℝ) :
    supportAccuracy (vecSupport α_true) (vecSupport α_est) = 1 ↔
      vecSupport α_est = vecSupport α_true := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact supportAccuracy_eq_one_iff (vecSupport α_true) (vecSupport α_est)

/-- Active library-feature support `{(i, j) : α i j ≠ 0}` of an `N × d` SINDy coefficient matrix
`α : Matrix (Fin N) (Fin d) ℝ`. -/
noncomputable def coeffSupport {N d : ℕ}
    (α : Matrix (Fin N) (Fin d) ℝ) : Finset (Fin N × Fin d) :=
  @Finset.filter (Fin N × Fin d) (fun p ↦ α p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ

theorem coeffSupport_def {N d : ℕ} (α : Matrix (Fin N) (Fin d) ℝ) :
    coeffSupport α =
      @Finset.filter (Fin N × Fin d) (fun p ↦ α p.1 p.2 ≠ 0) (Classical.decPred _)
        Finset.univ := rfl

@[simp, grind =]
theorem mem_coeffSupport {N d : ℕ} {α : Matrix (Fin N) (Fin d) ℝ} {p : Fin N × Fin d} :
    p ∈ coeffSupport α ↔ α p.1 p.2 ≠ 0 := by simp [coeffSupport]

@[simp, grind =]
theorem coeffSupport_zero {N d : ℕ} : coeffSupport (0 : Matrix (Fin N) (Fin d) ℝ) = ∅ := by
  ext p; simp

/-- Exact support recovery characterization for SINDy coefficient matrices with `0 < N` states
and `0 < d` candidate library functions. -/
theorem supportAccuracy_coeffSupport_eq_one_iff {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (α_true α_est : Matrix (Fin N) (Fin d) ℝ) :
    supportAccuracy (coeffSupport α_true) (coeffSupport α_est) = 1 ↔
      coeffSupport α_est = coeffSupport α_true := by
  have : Nonempty (Fin N × Fin d) := ⟨(⟨0, hN⟩, ⟨0, hd⟩)⟩
  exact supportAccuracy_eq_one_iff (coeffSupport α_true) (coeffSupport α_est)

end CoefficientSupports

/-! ### 2. Multi-Trial Mean Support Recovery Accuracy and Exact Recovery Rate -/

section MultiTrialMetrics

/-- Mean support recovery accuracy `(1 / S) * ∑ s, acc s` across `S` independent trials. -/
noncomputable def meanSupportAccuracy {S : ℕ} (acc : Fin S → ℝ) : ℝ :=
  (1 / (S : ℝ)) * ∑ s : Fin S, acc s

/-- Exact support recovery rate `(1 / S) * ∑ s, 1_{acc s = 1}` measuring the fraction of trials
in which the ground-truth sparsity pattern is recovered without error. -/
noncomputable def exactRecoveryRate {S : ℕ} (acc : Fin S → ℝ) : ℝ :=
  (1 / (S : ℝ)) *
    ∑ s : Fin S, @ite ℝ (acc s = 1) (Classical.propDecidable _) (1 : ℝ) 0

theorem meanSupportAccuracy_def {S : ℕ} (acc : Fin S → ℝ) :
    meanSupportAccuracy acc = (1 / (S : ℝ)) * ∑ s : Fin S, acc s := rfl

theorem exactRecoveryRate_def {S : ℕ} (acc : Fin S → ℝ) :
    exactRecoveryRate acc =
      (1 / (S : ℝ)) *
        ∑ s : Fin S, @ite ℝ (acc s = 1) (Classical.propDecidable _) (1 : ℝ) 0 := rfl

/-- Exact recovery rate is always nonnegative. -/
theorem exactRecoveryRate_nonneg {S : ℕ} (acc : Fin S → ℝ) :
    0 ≤ exactRecoveryRate acc := by
  classical
  rw [exactRecoveryRate_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun s _ ↦ by split_ifs <;> norm_num)

/-- Mean support recovery accuracy is nonnegative when every trial accuracy lies in `[0, 1]`. -/
theorem meanSupportAccuracy_nonneg {S : ℕ} {acc : Fin S → ℝ}
    (hacc : ∀ s : Fin S, 0 ≤ acc s ∧ acc s ≤ 1) :
    0 ≤ meanSupportAccuracy acc := by
  rw [meanSupportAccuracy_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ (hacc s).1)

/-- Exact recovery rate never exceeds mean support recovery accuracy for `[0, 1]`-valued trial
accuracies. -/
theorem exactRecoveryRate_le_meanSupportAccuracy {S : ℕ} {acc : Fin S → ℝ}
    (hacc : ∀ s : Fin S, 0 ≤ acc s ∧ acc s ≤ 1) :
    exactRecoveryRate acc ≤ meanSupportAccuracy acc := by
  classical
  rw [exactRecoveryRate_def, meanSupportAccuracy_def]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun s _ ↦ ?_
  split_ifs with hs
  · linarith
  · exact (hacc s).1

/-- Mean support recovery accuracy is bounded above by `1` for `[0, 1]`-valued trial accuracies. -/
theorem meanSupportAccuracy_le_one {S : ℕ} {acc : Fin S → ℝ}
    (hacc : ∀ s : Fin S, 0 ≤ acc s ∧ acc s ≤ 1) :
    meanSupportAccuracy acc ≤ 1 := by
  rw [meanSupportAccuracy_def]
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hsum : ∑ s : Fin S, acc s ≤ (S : ℝ) := by
      calc
        ∑ s : Fin S, acc s ≤ ∑ _s : Fin S, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ (hacc s).2
        _ = (S : ℝ) := by simp
    rwa [one_div, inv_mul_le_iff₀ hS_pos, mul_one]

/-- Exact recovery rate is bounded above by `1`. -/
theorem exactRecoveryRate_le_one {S : ℕ} (acc : Fin S → ℝ) :
    exactRecoveryRate acc ≤ 1 := by
  classical
  have heq : exactRecoveryRate acc =
      (1 / (S : ℝ)) * ∑ s : Fin S, if acc s = 1 then (1 : ℝ) else 0 := by
    rw [exactRecoveryRate_def]
  rw [heq]
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hsum : ∑ s : Fin S, (if acc s = 1 then (1 : ℝ) else 0) ≤ (S : ℝ) := by
      calc
        ∑ s : Fin S, (if acc s = 1 then (1 : ℝ) else 0) ≤ ∑ _s : Fin S, (1 : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ by split_ifs <;> norm_num
        _ = (S : ℝ) := by simp
    rwa [one_div, inv_mul_le_iff₀ hS_pos, mul_one]

/-- Over `S > 0` trials with `[0, 1]`-valued accuracies, mean support recovery accuracy equals `1`
if and only if every trial achieves accuracy `1`. -/
theorem meanSupportAccuracy_eq_one_iff_forall {S : ℕ} (hS : 0 < S) {acc : Fin S → ℝ}
    (hacc : ∀ s : Fin S, 0 ≤ acc s ∧ acc s ≤ 1) :
    meanSupportAccuracy acc = 1 ↔ ∀ s : Fin S, acc s = 1 := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  constructor
  · intro hmean s
    rw [meanSupportAccuracy_def, one_div] at hmean
    have hsum_eq : ∑ t : Fin S, acc t = (S : ℝ) := by
      have := congr_arg ((S : ℝ) * ·) hmean
      rwa [← mul_assoc, mul_inv_cancel₀ hS_ne, one_mul, mul_one] at this
    have hdiff_zero : ∑ t : Fin S, (1 - acc t) = 0 := by
      rw [Finset.sum_sub_distrib]; simp [hsum_eq]
    have hnonneg : ∀ t ∈ (Finset.univ : Finset (Fin S)), 0 ≤ 1 - acc t := fun t _ ↦
      sub_nonneg.mpr (hacc t).2
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero s (Finset.mem_univ s)
    linarith
  · intro hall
    rw [meanSupportAccuracy_def]
    simp [hall, hS_ne]

/-- Over `S > 0` trials, exact recovery rate equals `1` if and only if every trial achieves
accuracy `1`. -/
theorem exactRecoveryRate_eq_one_iff_forall {S : ℕ} (hS : 0 < S) (acc : Fin S → ℝ) :
    exactRecoveryRate acc = 1 ↔ ∀ s : Fin S, acc s = 1 := by
  classical
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  constructor
  · intro hexact s
    have hexact' : (1 / (S : ℝ)) * ∑ t : Fin S, (if acc t = 1 then (1 : ℝ) else 0) = 1 := by
      simpa [exactRecoveryRate_def] using hexact
    have hsum_eq : ∑ t : Fin S, (if acc t = 1 then (1 : ℝ) else 0) = (S : ℝ) := by
      rw [one_div] at hexact'
      have := congr_arg ((S : ℝ) * ·) hexact'
      rwa [← mul_assoc, mul_inv_cancel₀ hS_ne, one_mul, mul_one] at this
    have hdiff_zero : ∑ t : Fin S, (1 - if acc t = 1 then (1 : ℝ) else 0) = 0 := by
      rw [Finset.sum_sub_distrib]; simp [hsum_eq]
    have hnonneg : ∀ t ∈ (Finset.univ : Finset (Fin S)),
        0 ≤ 1 - (if acc t = 1 then (1 : ℝ) else 0) := fun t _ ↦ by split_ifs <;> norm_num
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero s (Finset.mem_univ s)
    by_contra hs
    simp [hs] at hall
  · intro hall
    have heq : exactRecoveryRate acc = (1 / (S : ℝ)) * ∑ _s : Fin S, (1 : ℝ) := by
      rw [exactRecoveryRate_def]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ by simp [hall s]
    rw [heq]
    simp [hS_ne]

/-- Over `S > 0` trials with `[0, 1]`-valued accuracies, unit mean support recovery accuracy is
equivalent to unit exact recovery rate. -/
theorem meanSupportAccuracy_eq_one_iff_exactRecoveryRate_eq_one {S : ℕ} (hS : 0 < S)
    {acc : Fin S → ℝ} (hacc : ∀ s : Fin S, 0 ≤ acc s ∧ acc s ≤ 1) :
    meanSupportAccuracy acc = 1 ↔ exactRecoveryRate acc = 1 := by
  rw [meanSupportAccuracy_eq_one_iff_forall hS hacc, exactRecoveryRate_eq_one_iff_forall hS]

/-- Strict separation between high mean support recovery accuracy and exact model recovery across
`S = 100` trials on the `3 × 16` (48-feature) cubic Lorenz library space: a single spurious
library term per trial yields `meanSupportAccuracy = 47 / 48 > 95 / 100` while
`exactRecoveryRate = 0`. -/
theorem exists_high_meanAccuracy_zero_exactRecoveryRate :
    ∃ (S_true : Finset (Fin 3 × Fin 16)) (S_est : Fin 100 → Finset (Fin 3 × Fin 16)),
      meanSupportAccuracy (fun s ↦ supportAccuracy S_true (S_est s)) > 95 / 100 ∧
        exactRecoveryRate (fun s ↦ supportAccuracy S_true (S_est s)) = 0 := by
  classical
  let S_true : Finset (Fin 3 × Fin 16) :=
    {(0, 0), (0, 1), (1, 0), (1, 1), (1, 5), (2, 2), (2, 4)}
  let p_spurious : Fin 3 × Fin 16 := (0, 3)
  have hp_notMem : p_spurious ∉ S_true := by decide
  have hacc_val : supportAccuracy S_true (insert p_spurious S_true) = 47 / 48 := by
    rw [supportAccuracy_eq_one_sub_symmDiff_div]
    have hsymm : symmDiff S_true (insert p_spurious S_true) = {p_spurious} := by
      ext q
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun ⟨hq1, hq2⟩ ↦ (hq2 (Or.inr hq1)).elim)
          (fun ⟨hq1, hq2⟩ ↦ hq1.resolve_right fun hq ↦ (hq2 hq).elim),
        by rintro rfl; exact Or.inr ⟨Or.inl rfl, hp_notMem⟩⟩
    have hcardU : Fintype.card (Fin 3 × Fin 16) = 48 := by simp
    rw [hsymm, Finset.card_singleton, hcardU]
    norm_num
  refine ⟨S_true, fun _ ↦ insert p_spurious S_true, ?_, ?_⟩
  · rw [meanSupportAccuracy_def]
    simp only [hacc_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · have hacc_ne_one : supportAccuracy S_true (insert p_spurious S_true) ≠ 1 := by
      rw [hacc_val]; norm_num
    have hexact_zero :
        exactRecoveryRate (fun _ : Fin 100 ↦ supportAccuracy S_true (insert p_spurious S_true)) =
          (1 / (100 : ℝ)) * ∑ _s : Fin 100, (0 : ℝ) := by
      rw [exactRecoveryRate_def]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ by simp [hacc_ne_one]
    rw [hexact_zero]
    simp

end MultiTrialMetrics

/-! ### 3. Outlier Detection Recall and False-Positive Inflation Analysis -/

section OutlierRecall

/-- Outlier detection recall `\mathrm{Recall} = \mathrm{TP} / (\mathrm{TP} + \mathrm{FN})`
evaluating how many ground-truth outlier indices `I_true` are captured by the predicted outlier
set `I_pred` across `m + 1` snapshots. -/
noncomputable def outlierRecall {m : ℕ} (I_true I_pred : Finset (Fin (m + 1))) : ℝ :=
  ((truePositives I_true I_pred : ℕ) : ℝ) /
    ((truePositives I_true I_pred + falseNegatives I_true I_pred : ℕ) : ℝ)

theorem outlierRecall_def {m : ℕ} (I_true I_pred : Finset (Fin (m + 1))) :
    outlierRecall I_true I_pred =
      ((truePositives I_true I_pred : ℕ) : ℝ) /
        ((truePositives I_true I_pred + falseNegatives I_true I_pred : ℕ) : ℝ) := rfl

/-- Outlier detection recall equals `|I_true ∩ I_pred| / |I_true|`. -/
theorem outlierRecall_eq_card_inter_div {m : ℕ} (I_true I_pred : Finset (Fin (m + 1))) :
    outlierRecall I_true I_pred =
      ((I_true ∩ I_pred).card : ℝ) / (I_true.card : ℝ) := by
  rw [outlierRecall_def, truePositives_add_falseNegatives_eq_card, truePositives_def]

/-- Outlier detection recall is nonnegative. -/
theorem outlierRecall_nonneg {m : ℕ} (I_true I_pred : Finset (Fin (m + 1))) :
    0 ≤ outlierRecall I_true I_pred := by
  rw [outlierRecall_eq_card_inter_div]
  positivity

/-- Outlier detection recall never exceeds `1`. -/
theorem outlierRecall_le_one {m : ℕ} (I_true I_pred : Finset (Fin (m + 1))) :
    outlierRecall I_true I_pred ≤ 1 := by
  rw [outlierRecall_eq_card_inter_div]
  exact div_le_one_of_le₀
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (Nat.cast_nonneg _)

/-- Enlarging the predicted outlier set `I_pred` monotonically increases or preserves recall. -/
theorem outlierRecall_mono_right {m : ℕ} (I_true : Finset (Fin (m + 1)))
    {I₁ I₂ : Finset (Fin (m + 1))} (hsub : I₁ ⊆ I₂) :
    outlierRecall I_true I₁ ≤ outlierRecall I_true I₂ := by
  rw [outlierRecall_eq_card_inter_div, outlierRecall_eq_card_inter_div]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hsub)))
    (Nat.cast_nonneg _)

@[simp, grind =]
theorem outlierRecall_self {m : ℕ} {I_true : Finset (Fin (m + 1))} (hI : I_true.Nonempty) :
    outlierRecall I_true I_true = 1 := by
  rw [outlierRecall_eq_card_inter_div, Finset.inter_self]
  exact div_self (Nat.cast_ne_zero.mpr hI.card_pos.ne')

/-- For a nonempty true outlier set `I_true`, unit recall holds if and only if `I_true ⊆ I_pred`
(every genuine anomaly is captured by `I_pred`). -/
theorem outlierRecall_eq_one_iff {m : ℕ} {I_true : Finset (Fin (m + 1))}
    (hI : I_true.Nonempty) (I_pred : Finset (Fin (m + 1))) :
    outlierRecall I_true I_pred = 1 ↔ I_true ⊆ I_pred := by
  rw [outlierRecall_eq_card_inter_div]
  have hne : (I_true.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_pos.ne'
  rw [div_eq_one_iff_eq hne, Nat.cast_inj]
  exact ⟨fun hcard ↦ Finset.inter_eq_left.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard.ge),
    fun hsub ↦ by rw [Finset.inter_eq_left.mpr hsub]⟩

/-- Adding an uncorrupted snapshot `x ∉ I_true` to the predicted outlier set `I_pred` leaves
outlier detection recall completely unchanged. -/
theorem outlierRecall_insert_of_notMem {m : ℕ} {I_true I_pred : Finset (Fin (m + 1))}
    {x : Fin (m + 1)} (hx_true : x ∉ I_true) :
    outlierRecall I_true (insert x I_pred) = outlierRecall I_true I_pred := by
  rw [outlierRecall_def, outlierRecall_def,
    truePositives_insert_of_notMem hx_true, falseNegatives_insert_of_notMem hx_true]

/-- Adding a new false positive `x ∉ I_true` with `x ∉ I_pred` strictly decreases standard
classification accuracy (`supportAccuracy`), explaining why deliberate outlier overestimation
artificially suppresses accuracy while preserving recall. -/
theorem supportAccuracy_insert_lt_of_notMem {m : ℕ} {I_true I_pred : Finset (Fin (m + 1))}
    {x : Fin (m + 1)} (hx_true : x ∉ I_true) (hx_pred : x ∉ I_pred) :
    supportAccuracy I_true (insert x I_pred) < supportAccuracy I_true I_pred := by
  rw [supportAccuracy_eq_div_card, supportAccuracy_eq_div_card]
  have htp := truePositives_insert_of_notMem (S_est := I_pred) hx_true
  have htn := trueNegatives_insert_add_one_of_notMem hx_true hx_pred
  have hlt_nat :
      truePositives I_true (insert x I_pred) + trueNegatives I_true (insert x I_pred) <
        truePositives I_true I_pred + trueNegatives I_true I_pred := by omega
  have hpos : (0 : ℝ) < (Fintype.card (Fin (m + 1)) : ℝ) := by
    simp only [Fintype.card_fin]; positivity
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt_nat) hpos

/-- Combined overestimation trade-off: flagging an additional uncorrupted index `x ∉ I_true` not
yet in `I_pred` preserves `outlierRecall` while strictly reducing `supportAccuracy`. -/
theorem outlierRecall_eq_and_supportAccuracy_lt_of_insert {m : ℕ}
    {I_true I_pred : Finset (Fin (m + 1))} {x : Fin (m + 1)}
    (hx_true : x ∉ I_true) (hx_pred : x ∉ I_pred) :
    outlierRecall I_true (insert x I_pred) = outlierRecall I_true I_pred ∧
      supportAccuracy I_true (insert x I_pred) < supportAccuracy I_true I_pred :=
  ⟨outlierRecall_insert_of_notMem hx_true, supportAccuracy_insert_lt_of_notMem hx_true hx_pred⟩

end OutlierRecall

/-! ### 4. Outlier Count, Target Inlier Count, and 3-Point Stencil Neighborhood -/

section InlierBudgetAndStencil

/-- Number of corrupted snapshots `|\mathcal{I}| = ⌈q (m + 1)⌉` generated at outlier fraction `q`
over `m + 1` sampled time points `{0, …, m}`. -/
noncomputable def outlierCount (m : ℕ) (q : ℝ) : ℕ := ⌈q * (m + 1 : ℝ)⌉₊

/-- Target number of trusted inliers `p = (m + 1) - ⌊ρ q (m + 1)⌋` retained by ILTS for multiplier
factor `ρ` and outlier fraction `q` over `m + 1` sampled time points. -/
noncomputable def targetInlierCount (m : ℕ) (ρ q : ℝ) : ℕ := (m + 1) - ⌊ρ * q * (m + 1 : ℝ)⌋₊

theorem outlierCount_def (m : ℕ) (q : ℝ) : outlierCount m q = ⌈q * (m + 1 : ℝ)⌉₊ := rfl

theorem targetInlierCount_def (m : ℕ) (ρ q : ℝ) :
    targetInlierCount m ρ q = (m + 1) - ⌊ρ * q * (m + 1 : ℝ)⌋₊ := rfl

@[simp, grind =]
theorem outlierCount_zero (m : ℕ) : outlierCount m 0 = 0 := by simp [outlierCount]

/-- Any positive outlier fraction `0 < q` produces at least one corrupted snapshot. -/
theorem outlierCount_pos {m : ℕ} {q : ℝ} (hq : 0 < q) : 0 < outlierCount m q :=
  Nat.ceil_pos.mpr (by positivity)

/-- For `q ≤ 1`, the corrupted snapshot count never exceeds `m + 1`. -/
theorem outlierCount_le (m : ℕ) {q : ℝ} (hq : q ≤ 1) : outlierCount m q ≤ m + 1 := by
  rw [outlierCount_def]
  exact Nat.ceil_le.mpr (by push_cast; nlinarith)

/-- The corrupted snapshot count is monotone in the outlier fraction `q`. -/
theorem outlierCount_mono (m : ℕ) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    outlierCount m q₁ ≤ outlierCount m q₂ :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_right hq (by positivity))

@[simp, grind =]
theorem targetInlierCount_zero_left (m : ℕ) (q : ℝ) : targetInlierCount m 0 q = m + 1 := by
  simp [targetInlierCount]

@[simp, grind =]
theorem targetInlierCount_zero_right (m : ℕ) (ρ : ℝ) : targetInlierCount m ρ 0 = m + 1 := by
  simp [targetInlierCount]

/-- The target inlier count never exceeds the total snapshot count `m + 1`. -/
theorem targetInlierCount_le (m : ℕ) (ρ q : ℝ) : targetInlierCount m ρ q ≤ m + 1 :=
  Nat.sub_le _ _

/-- The target inlier count is antitone in the multiplier factor `ρ` for `0 ≤ q`. -/
theorem targetInlierCount_anti_left (m : ℕ) {ρ₁ ρ₂ q : ℝ} (hq : 0 ≤ q) (hρ : ρ₁ ≤ ρ₂) :
    targetInlierCount m ρ₂ q ≤ targetInlierCount m ρ₁ q :=
  Nat.sub_le_sub_left
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ hq) (by positivity)))
    (m + 1)

/-- The target inlier count is antitone in the outlier fraction `q` for `0 ≤ ρ`. -/
theorem targetInlierCount_anti_right (m : ℕ) {ρ q₁ q₂ : ℝ} (hρ : 0 ≤ ρ) (hq : q₁ ≤ q₂) :
    targetInlierCount m ρ q₂ ≤ targetInlierCount m ρ q₁ :=
  Nat.sub_le_sub_left
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hρ) (by positivity)))
    (m + 1)

/-- Whenever `ρ * q < 1`, the ILTS target inlier count is strictly positive (`0 < p`). -/
theorem pos_targetInlierCount {m : ℕ} {ρ q : ℝ} (hρq : ρ * q < 1) :
    0 < targetInlierCount m ρ q := by
  rw [targetInlierCount_def]
  apply Nat.sub_pos_of_lt
  rcases lt_or_ge (ρ * q * (m + 1 : ℝ)) 0 with hneg | hnonneg
  · rw [Nat.floor_of_nonpos hneg.le]
    exact Nat.succ_pos m
  · rw [Nat.floor_lt hnonneg]
    calc
      ρ * q * (m + 1 : ℝ) < 1 * (m + 1 : ℝ) := mul_lt_mul_of_pos_right hρq (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) := by push_cast; ring

/-- When at least one outlier is budgeted (`1 ≤ ⌊ρ q (m + 1)⌋₊`), `targetInlierCount m ρ q ≤ m`. -/
theorem targetInlierCount_le_m {m : ℕ} {ρ q : ℝ}
    (h : 1 ≤ ⌊ρ * q * (m + 1 : ℝ)⌋₊) :
    targetInlierCount m ρ q ≤ m := by
  rw [targetInlierCount_def]; omega

/-- When `0 < m` and at least two corrupted snapshots are budgeted (`2 ≤ ⌊ρ q (m + 1)⌋₊`), the
target inlier count satisfies the strict trimming condition `p < m`. -/
theorem targetInlierCount_lt_m {m : ℕ} {ρ q : ℝ} (hm : 0 < m)
    (h : 2 ≤ ⌊ρ * q * (m + 1 : ℝ)⌋₊) :
    targetInlierCount m ρ q < m := by
  rw [targetInlierCount_def]; omega

/-- Set of snapshot indices whose 3-point central finite-difference derivative stencil is
contaminated by at least one outlier index in `I` (each outlier `s ∈ I` affects `s - 1`, `s`,
and `s + 1` within `{0, …, m}`). -/
def stencilNeighborhood {m : ℕ} (I : Finset (Fin (m + 1))) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun ℓ ↦ ∃ s ∈ I, (ℓ.val : ℤ) - (s.val : ℤ) ∈ Set.Icc (-1 : ℤ) 1

theorem stencilNeighborhood_def {m : ℕ} (I : Finset (Fin (m + 1))) :
    stencilNeighborhood I =
      Finset.univ.filter fun ℓ ↦ ∃ s ∈ I, (ℓ.val : ℤ) - (s.val : ℤ) ∈ Set.Icc (-1 : ℤ) 1 := rfl

@[simp, grind =]
theorem mem_stencilNeighborhood {m : ℕ} {I : Finset (Fin (m + 1))} {ℓ : Fin (m + 1)} :
    ℓ ∈ stencilNeighborhood I ↔ ∃ s ∈ I, |(ℓ.val : ℤ) - (s.val : ℤ)| ≤ 1 := by
  simp only [stencilNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc,
    abs_le]

@[simp, grind =]
theorem stencilNeighborhood_empty {m : ℕ} :
    stencilNeighborhood (∅ : Finset (Fin (m + 1))) = ∅ := by ext ℓ; simp

/-- Every outlier index belongs to its own 3-point stencil neighborhood. -/
theorem subset_stencilNeighborhood {m : ℕ} (I : Finset (Fin (m + 1))) :
    I ⊆ stencilNeighborhood I := fun s hs ↦ mem_stencilNeighborhood.mpr ⟨s, hs, by simp⟩

/-- Stencil contamination neighborhoods are monotone with respect to outlier set inclusion. -/
theorem stencilNeighborhood_mono {m : ℕ} {I₁ I₂ : Finset (Fin (m + 1))} (h : I₁ ⊆ I₂) :
    stencilNeighborhood I₁ ⊆ stencilNeighborhood I₂ := fun _ hℓ ↦
  let ⟨s, hs, hdist⟩ := mem_stencilNeighborhood.mp hℓ
  mem_stencilNeighborhood.mpr ⟨s, h hs, hdist⟩

/-- Stencil neighborhood distributes over finite unions of outlier sets. -/
theorem stencilNeighborhood_union {m : ℕ} (I₁ I₂ : Finset (Fin (m + 1))) :
    stencilNeighborhood (I₁ ∪ I₂) = stencilNeighborhood I₁ ∪ stencilNeighborhood I₂ := by
  ext ℓ
  simp only [mem_stencilNeighborhood, Finset.mem_union, or_and_right, exists_or]

private theorem stencilNeighborhood_eq_biUnion {m : ℕ} (I : Finset (Fin (m + 1))) :
    stencilNeighborhood I = I.biUnion fun s ↦ stencilNeighborhood {s} := by
  ext ℓ; simp [mem_stencilNeighborhood]

/-- A single outlier index contaminates at most `3` snapshots under a 3-point stencil. -/
theorem card_stencilNeighborhood_singleton_le {m : ℕ} (s : Fin (m + 1)) :
    (stencilNeighborhood {s}).card ≤ 3 := by
  let f : Fin (m + 1) → ℤ := fun ℓ ↦ (ℓ.val : ℤ)
  have hf : Function.Injective f := fun a b hab ↦ Fin.ext (Int.ofNat.inj hab)
  have hsub : (stencilNeighborhood {s}).image f ⊆
      ({(s.val : ℤ) - 1, (s.val : ℤ), (s.val : ℤ) + 1} : Finset ℤ) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨ℓ, hℓ, rfl⟩
    rcases mem_stencilNeighborhood.mp hℓ with ⟨t, ht, hdist⟩
    rw [Finset.mem_singleton] at ht; subst ht
    rw [abs_le] at hdist
    simp only [Finset.mem_insert, Finset.mem_singleton, f]
    omega
  calc
    (stencilNeighborhood {s}).card = ((stencilNeighborhood {s}).image f).card :=
      (Finset.card_image_of_injective _ hf).symm
    _ ≤ ({(s.val : ℤ) - 1, (s.val : ℤ), (s.val : ℤ) + 1} : Finset ℤ).card :=
      Finset.card_le_card hsub
    _ ≤ 3 := Finset.card_le_three

/-- Factor-3 stencil contamination upper bound: `|stencilNeighborhood I| ≤ 3 * |I|` for any
outlier subset `I ⊆ Fin (m + 1)`. -/
theorem card_stencilNeighborhood_le_three_mul {m : ℕ} (I : Finset (Fin (m + 1))) :
    (stencilNeighborhood I).card ≤ 3 * I.card := by
  rw [stencilNeighborhood_eq_biUnion]
  calc
    (I.biUnion fun s ↦ stencilNeighborhood {s}).card ≤
        ∑ s ∈ I, (stencilNeighborhood {s}).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ I, 3 := Finset.sum_le_sum fun s _ ↦ card_stencilNeighborhood_singleton_le s
    _ = 3 * I.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Tightness for a single interior outlier: any `s : Fin (m + 1)` with `0 < s.val` and `s.val < m`
contaminates exactly `3` snapshots (`s - 1`, `s`, and `s + 1`). -/
theorem card_stencilNeighborhood_singleton_interior {m : ℕ} {s : Fin (m + 1)}
    (hs0 : 0 < s.val) (hsm : s.val < m) :
    (stencilNeighborhood {s}).card = 3 := by
  let sPrev : Fin (m + 1) := ⟨s.val - 1, by omega⟩
  let sNext : Fin (m + 1) := ⟨s.val + 1, by omega⟩
  have heq : stencilNeighborhood {s} = {sPrev, s, sNext} := by
    ext ℓ
    rw [mem_stencilNeighborhood]
    simp only [Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff, sPrev, sNext]
    exact ⟨fun ⟨t, ht, hdist⟩ ↦ by rw [abs_le] at hdist; omega,
      fun h ↦ ⟨s, rfl, by rw [abs_le]; omega⟩⟩
  have hne12 : sPrev ≠ s := fun h ↦ by have := congr_arg Fin.val h; dsimp [sPrev] at this; omega
  have hne13 : sPrev ≠ sNext := fun h ↦ by
    have := congr_arg Fin.val h; dsimp [sPrev, sNext] at this; omega
  have hne23 : s ≠ sNext := fun h ↦ by have := congr_arg Fin.val h; dsimp [sNext] at this; omega
  rw [heq, Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

/-- Boundary behavior: for `0 < m`, an endpoint outlier at `0` contaminates exactly `2` snapshots
(`0` and `1`), illustrating why boundary anomalies reduce the exact contamination multiplier below
`3` on finite grids. -/
theorem card_stencilNeighborhood_singleton_zero {m : ℕ} (hm : 0 < m) :
    (stencilNeighborhood ({0} : Finset (Fin (m + 1)))).card = 2 := by
  let s1 : Fin (m + 1) := ⟨1, by omega⟩
  have heq : stencilNeighborhood ({0} : Finset (Fin (m + 1))) = {0, s1} := by
    ext ℓ
    rw [mem_stencilNeighborhood]
    simp only [Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff, Fin.val_zero, s1]
    exact ⟨fun ⟨t, ht, hdist⟩ ↦ by rw [abs_le] at hdist; omega,
      fun h ↦ ⟨0, rfl, by rw [Fin.val_zero, abs_le]; omega⟩⟩
  have hne : (0 : Fin (m + 1)) ≠ s1 := fun h ↦ by
    have := congr_arg Fin.val h; simp [s1] at this
  rw [heq, Finset.card_pair hne]

/-- Exact factor-3 sharpness for separated interior outliers: if every `s ∈ I` lies strictly in
the interior (`0 < s.val` and `s.val < m`) and distinct outliers in `I` are separated by at least
`3` time steps, then `(stencilNeighborhood I).card = 3 * I.card`. -/
theorem card_stencilNeighborhood_eq_three_mul_of_separated {m : ℕ}
    {I : Finset (Fin (m + 1))}
    (hint : ∀ s ∈ I, 0 < s.val ∧ s.val < m)
    (hsep : ∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≠ s₂ → 3 ≤ |(s₁.val : ℤ) - (s₂.val : ℤ)|) :
    (stencilNeighborhood I).card = 3 * I.card := by
  rw [stencilNeighborhood_eq_biUnion]
  have hdisj : (I : Set (Fin (m + 1))).PairwiseDisjoint (fun s ↦ stencilNeighborhood {s}) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint (stencilNeighborhood {s₁}) (stencilNeighborhood {s₂})
    rw [Finset.disjoint_left]
    intro ℓ hℓ₁ hℓ₂
    rcases mem_stencilNeighborhood.mp hℓ₁ with ⟨t₁, ht₁, hd₁⟩
    rcases mem_stencilNeighborhood.mp hℓ₂ with ⟨t₂, ht₂, hd₂⟩
    rw [Finset.mem_singleton] at ht₁ ht₂
    rw [ht₁, abs_le] at hd₁
    rw [ht₂, abs_le] at hd₂
    rcases le_abs.mp (hsep s₁ hs₁ s₂ hs₂ hne) with hle | hle <;> omega
  rw [Finset.card_biUnion hdisj]
  have hcard : ∀ s ∈ I, (stencilNeighborhood {s}).card = 3 := fun s hs ↦
    card_stencilNeighborhood_singleton_interior (hint s hs).1 (hint s hs).2
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Number of snapshots completely uncorrupted by `stencilNeighborhood I`. -/
theorem card_sdiff_stencilNeighborhood {m : ℕ} (I : Finset (Fin (m + 1))) :
    (Finset.univ \ stencilNeighborhood I).card = (m + 1) - (stencilNeighborhood I).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- Inlier-budget safety guarantee for `ρ = 3`: whenever `3 * |I| ≤ ⌊3 q (m + 1)⌋₊`, the ILTS
target inlier count `targetInlierCount m 3 q` never exceeds the true number of stencil-uncorrupted
snapshots `(m + 1) - (stencilNeighborhood I).card`. -/
theorem targetInlierCount_three_le_uncorrupted_of_le_floor {m : ℕ}
    (I : Finset (Fin (m + 1))) {q : ℝ}
    (hq : 3 * I.card ≤ ⌊3 * q * (m + 1 : ℝ)⌋₊) :
    targetInlierCount m 3 q ≤ (m + 1) - (stencilNeighborhood I).card :=
  Nat.sub_le_sub_left ((card_stencilNeighborhood_le_three_mul I).trans hq) (m + 1)

/-- In particular, whenever `|I| ≤ q (m + 1)` (and hence whenever `q * (m + 1) = |I|`), the
`ρ = 3` target inlier count `targetInlierCount m 3 q` is bounded above by the number of
stencil-uncorrupted snapshots `(m + 1) - (stencilNeighborhood I).card`. -/
theorem targetInlierCount_three_le_uncorrupted_of_card_le {m : ℕ}
    (I : Finset (Fin (m + 1))) {q : ℝ}
    (hq : (I.card : ℝ) ≤ q * (m + 1 : ℝ)) :
    targetInlierCount m 3 q ≤ (m + 1) - (stencilNeighborhood I).card :=
  targetInlierCount_three_le_uncorrupted_of_le_floor I (Nat.le_floor (by push_cast; linarith))

/-- Exact-fraction specialization: when `q * (m + 1) = |I|`, `targetInlierCount m 3 q` never
exceeds the uncorrupted snapshot count `(m + 1) - (stencilNeighborhood I).card`. -/
theorem targetInlierCount_three_le_uncorrupted_of_eq_card {m : ℕ}
    (I : Finset (Fin (m + 1))) {q : ℝ}
    (hq : q * (m + 1 : ℝ) = (I.card : ℝ)) :
    targetInlierCount m 3 q ≤ (m + 1) - (stencilNeighborhood I).card :=
  targetInlierCount_three_le_uncorrupted_of_card_le I hq.symm.le

end InlierBudgetAndStencil

end Papers.arxiv_2606_28584
