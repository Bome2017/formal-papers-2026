module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kebande, "Neural Stringology Based
   Cryptanalysis of EChaCha20", arXiv:2604.13289, https://arxiv.org/abs/2604.13289. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Classification Metrics and Empirical Balanced Accuracy-Advantage Bridge

Formalizes the confusion-matrix evaluation metrics from Section VII.F (`main.tex:454-463`) and the
ROC true-positive / false-positive rates from Figure 2 (`main.tex:504-549`) of `arXiv:2604.13289`.

## Main definitions

- `ConfusionMatrix`: true positive (`tp`), true negative (`tn`), false positive (`fp`), and false
  negative (`fn`) counts.
- `ConfusionMatrix.accuracy`, `ConfusionMatrix.precision`, `ConfusionMatrix.tpr`,
  `ConfusionMatrix.fpr`, `ConfusionMatrix.f1Score`: standard binary classification metrics.
- `ConfusionMatrix.ofSamples`: empirical confusion matrix induced by a labeled dataset and binary
  classifier.

## Main results

- `ConfusionMatrix.accuracy_nonneg`, `ConfusionMatrix.accuracy_le_one`,
  `ConfusionMatrix.precision_le_one`, `ConfusionMatrix.tpr_le_one`, `ConfusionMatrix.fpr_le_one`,
  `ConfusionMatrix.f1Score_le_one`: unit-interval bounds under positive denominators.
- `ConfusionMatrix.f1Score_eq_harmonic_mean`: equivalence between `2 TP / (2 TP + FP + FN)` and the
  harmonic mean of precision and recall (`tpr`) when `TP > 0`.
- `ConfusionMatrix.accuracy_eq_of_balanced`,
  `ConfusionMatrix.abs_tpr_sub_fpr_eq_two_mul_abs_accuracy_sub_half`: on a balanced evaluation set
  (`TP + FN = TN + FP > 0`, as in `main.tex:400, 470`), empirical accuracy equals
  `1 / 2 + (TPR - FPR) / 2`, so `|TPR - FPR| = 2 * |Accuracy - 1 / 2|`.
- `ConfusionMatrix.ofSamples_total`, `ConfusionMatrix.ofSamples_correct`: sample-count identities
  connecting finite datasets to `ConfusionMatrix`.
-/

public section

namespace Papers.arxiv_2604_13289

/-- Binary classification confusion matrix `(TP, TN, FP, FN)` (`main.tex:456`). -/
@[ext]
structure ConfusionMatrix where
  /-- True positives (`TP`). -/
  tp : ℕ
  /-- True negatives (`TN`). -/
  tn : ℕ
  /-- False positives (`FP`). -/
  fp : ℕ
  /-- False negatives (`FN`). -/
  fn : ℕ
deriving DecidableEq

namespace ConfusionMatrix

/-- Total number of evaluated samples `TP + TN + FP + FN`. -/
def total (c : ConfusionMatrix) : ℕ :=
  c.tp + c.tn + c.fp + c.fn

/-- Total number of actual positive (cipher) samples `TP + FN`. -/
def positives (c : ConfusionMatrix) : ℕ :=
  c.tp + c.fn

/-- Total number of actual negative (random) samples `TN + FP`. -/
def negatives (c : ConfusionMatrix) : ℕ :=
  c.tn + c.fp

/-- Total number of predicted positive samples `TP + FP`. -/
def predictedPositives (c : ConfusionMatrix) : ℕ :=
  c.tp + c.fp

/-- Total sample count equals actual positives plus actual negatives. -/
theorem total_eq_positives_add_negatives (c : ConfusionMatrix) :
    c.total = c.positives + c.negatives := by
  dsimp only [total, positives, negatives]
  omega

/-- Classification accuracy `(TP + TN) / (TP + TN + FP + FN)` (`main.tex:459`). -/
noncomputable def accuracy (c : ConfusionMatrix) : ℝ :=
  ((c.tp + c.tn : ℕ) : ℝ) / (c.total : ℝ)

/-- Precision `TP / (TP + FP)` (`main.tex:462`). -/
noncomputable def precision (c : ConfusionMatrix) : ℝ :=
  (c.tp : ℝ) / (c.predictedPositives : ℝ)

/-- Recall / True Positive Rate `TP / (TP + FN)` (`main.tex:462, 509`). -/
noncomputable def tpr (c : ConfusionMatrix) : ℝ :=
  (c.tp : ℝ) / (c.positives : ℝ)

/-- False Positive Rate `FP / (TN + FP)` (`main.tex:508`). -/
noncomputable def fpr (c : ConfusionMatrix) : ℝ :=
  (c.fp : ℝ) / (c.negatives : ℝ)

/-- `F₁` score `2 TP / (2 TP + FP + FN)` (`main.tex:462`). -/
noncomputable def f1Score (c : ConfusionMatrix) : ℝ :=
  (2 * (c.tp : ℝ)) / (2 * (c.tp : ℝ) + (c.fp : ℝ) + (c.fn : ℝ))

/-- Classification accuracy is nonnegative. -/
theorem accuracy_nonneg (c : ConfusionMatrix) : 0 ≤ c.accuracy := by
  dsimp only [accuracy]
  positivity

/-- Classification accuracy is at most `1` whenever at least one sample is evaluated. -/
theorem accuracy_le_one (c : ConfusionMatrix) (ht : 0 < c.total) : c.accuracy ≤ 1 := by
  dsimp only [accuracy]
  have hpos : (0 : ℝ) < (c.total : ℝ) := by exact_mod_cast ht
  rw [div_le_one hpos]
  have hle : c.tp + c.tn ≤ c.total := by dsimp only [total]; omega
  exact_mod_cast hle

/-- Precision lies in `[0, 1]` whenever at least one positive prediction occurs. -/
theorem precision_le_one (c : ConfusionMatrix) (hp : 0 < c.predictedPositives) :
    c.precision ≤ 1 := by
  dsimp only [precision]
  have hpos : (0 : ℝ) < (c.predictedPositives : ℝ) := by exact_mod_cast hp
  rw [div_le_one hpos]
  have hle : c.tp ≤ c.predictedPositives := by dsimp only [predictedPositives]; omega
  exact_mod_cast hle

/-- Recall (`tpr`) lies in `[0, 1]` whenever at least one actual positive sample exists. -/
theorem tpr_le_one (c : ConfusionMatrix) (hp : 0 < c.positives) : c.tpr ≤ 1 := by
  dsimp only [tpr]
  have hpos : (0 : ℝ) < (c.positives : ℝ) := by exact_mod_cast hp
  rw [div_le_one hpos]
  have hle : c.tp ≤ c.positives := by dsimp only [positives]; omega
  exact_mod_cast hle

/-- False Positive Rate lies in `[0, 1]` whenever at least one actual negative sample exists. -/
theorem fpr_le_one (c : ConfusionMatrix) (hn : 0 < c.negatives) : c.fpr ≤ 1 := by
  dsimp only [fpr]
  have hpos : (0 : ℝ) < (c.negatives : ℝ) := by exact_mod_cast hn
  rw [div_le_one hpos]
  have hle : c.fp ≤ c.negatives := by dsimp only [negatives]; omega
  exact_mod_cast hle

/-- `F₁` score is nonnegative. -/
theorem f1Score_nonneg (c : ConfusionMatrix) : 0 ≤ c.f1Score := by
  dsimp only [f1Score]
  positivity

/-- `F₁` score is at most `1` whenever `2 TP + FP + FN > 0`. -/
theorem f1Score_le_one (c : ConfusionMatrix) (h : 0 < 2 * c.tp + c.fp + c.fn) :
    c.f1Score ≤ 1 := by
  dsimp only [f1Score]
  have hpos : (0 : ℝ) < 2 * (c.tp : ℝ) + (c.fp : ℝ) + (c.fn : ℝ) := by
    have : (0 : ℝ) < ((2 * c.tp + c.fp + c.fn : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  rw [div_le_one hpos]
  have hfp : (0 : ℝ) ≤ c.fp := Nat.cast_nonneg _
  have hfn : (0 : ℝ) ≤ c.fn := Nat.cast_nonneg _
  linarith

/-- Whenever `TP > 0`, `F₁` equals the harmonic mean
`2 * Precision * Recall / (Precision + Recall)` (`main.tex:462`). -/
theorem f1Score_eq_harmonic_mean (c : ConfusionMatrix) (htp : 0 < c.tp) :
    c.f1Score = 2 * c.precision * c.tpr / (c.precision + c.tpr) := by
  dsimp only [f1Score, precision, tpr, predictedPositives, positives]
  have htpR : (0 : ℝ) < c.tp := by exact_mod_cast htp
  have hfpR : (0 : ℝ) ≤ c.fp := Nat.cast_nonneg _
  have hfnR : (0 : ℝ) ≤ c.fn := Nat.cast_nonneg _
  have h1 : ((c.tp + c.fp : ℕ) : ℝ) = (c.tp : ℝ) + (c.fp : ℝ) := Nat.cast_add _ _
  have h2 : ((c.tp + c.fn : ℕ) : ℝ) = (c.tp : ℝ) + (c.fn : ℝ) := Nat.cast_add _ _
  rw [h1, h2]
  have hden1 : (c.tp : ℝ) + (c.fp : ℝ) ≠ 0 := by linarith
  have hden2 : (c.tp : ℝ) + (c.fn : ℝ) ≠ 0 := by linarith
  have hden3 : 2 * (c.tp : ℝ) + (c.fp : ℝ) + (c.fn : ℝ) ≠ 0 := by linarith
  field_simp [hden1, hden2, hden3]
  ring

/-- Empirical accuracy on a balanced evaluation set (`TP + FN = TN + FP > 0`, as in
`main.tex:400, 470`) equals `1 / 2 + (TPR - FPR) / 2`. -/
theorem accuracy_eq_of_balanced (c : ConfusionMatrix) (hbal : c.positives = c.negatives)
    (hpos : 0 < c.positives) :
    c.accuracy = 1 / 2 + (c.tpr - c.fpr) / 2 := by
  dsimp only [accuracy, tpr, fpr]
  have htot : c.total = 2 * c.positives := by
    rw [total_eq_positives_add_negatives, hbal]
    omega
  have hposR : (0 : ℝ) < (c.positives : ℝ) := by exact_mod_cast hpos
  have hnegEq : (c.negatives : ℝ) = (c.positives : ℝ) := by exact_mod_cast hbal.symm
  have htn : (c.tn : ℝ) = (c.positives : ℝ) - (c.fp : ℝ) := by
    have hnat : c.tn + c.fp = c.positives := by
      rw [hbal]; rfl
    have hcast : (c.tn : ℝ) + (c.fp : ℝ) = (c.positives : ℝ) := by exact_mod_cast hnat
    linarith
  rw [htot, hnegEq]
  push_cast
  rw [htn]
  field_simp [hposR.ne']
  ring

/-- Empirical balanced accuracy-advantage identity: when `TP + FN = TN + FP > 0`, the ROC vertical
separation `|TPR - FPR|` equals `2 * |Accuracy - 1 / 2|`. -/
theorem abs_tpr_sub_fpr_eq_two_mul_abs_accuracy_sub_half (c : ConfusionMatrix)
    (hbal : c.positives = c.negatives) (hpos : 0 < c.positives) :
    |c.tpr - c.fpr| = 2 * |c.accuracy - 1 / 2| := by
  rw [accuracy_eq_of_balanced c hbal hpos]
  have hsub : 1 / 2 + (c.tpr - c.fpr) / 2 - 1 / 2 = (c.tpr - c.fpr) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Empirical confusion matrix induced by a finite labeled dataset `samples : Fin N → α × Bool`
and a classifier `predict : α → Bool`. -/
def ofSamples {α : Type*} {N : ℕ} (samples : Fin N → α × Bool)
    (predict : α → Bool) : ConfusionMatrix where
  tp := (Finset.univ.filter fun i => (samples i).2 = true ∧ predict (samples i).1 = true).card
  tn := (Finset.univ.filter fun i => (samples i).2 = false ∧ predict (samples i).1 = false).card
  fp := (Finset.univ.filter fun i => (samples i).2 = false ∧ predict (samples i).1 = true).card
  fn := (Finset.univ.filter fun i => (samples i).2 = true ∧ predict (samples i).1 = false).card

/-- The total sample count of `ofSamples` equals the dataset size `N`. -/
theorem ofSamples_total {α : Type*} {N : ℕ} (samples : Fin N → α × Bool)
    (predict : α → Bool) :
    (ofSamples samples predict).total = N := by
  classical
  dsimp only [total, ofSamples]
  have hpos :
      (Finset.univ.filter fun i : Fin N =>
        (samples i).2 = true ∧ predict (samples i).1 = true).card +
      (Finset.univ.filter fun i : Fin N =>
        (samples i).2 = true ∧ predict (samples i).1 = false).card =
      (Finset.univ.filter fun i : Fin N => (samples i).2 = true).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases predict (samples i).1 <;> simp
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact Bool.noConfusion (h1.2.symm.trans h2.2)
  have hneg :
      (Finset.univ.filter fun i : Fin N =>
        (samples i).2 = false ∧ predict (samples i).1 = false).card +
      (Finset.univ.filter fun i : Fin N =>
        (samples i).2 = false ∧ predict (samples i).1 = true).card =
      (Finset.univ.filter fun i : Fin N => (samples i).2 = false).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases predict (samples i).1 <;> simp
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact Bool.noConfusion (h1.2.symm.trans h2.2)
  have hall :
      (Finset.univ.filter fun i : Fin N => (samples i).2 = true).card +
      (Finset.univ.filter fun i : Fin N => (samples i).2 = false).card = N := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          (Finset.univ.filter fun i : Fin N => (samples i).2 = true) ∪
          (Finset.univ.filter fun i : Fin N => (samples i).2 = false) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases (samples i).2 <;> simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact Bool.noConfusion (h1.symm.trans h2)
  omega

/-- True positives plus true negatives of `ofSamples` equals the number of correctly classified
samples. -/
theorem ofSamples_correct {α : Type*} {N : ℕ} (samples : Fin N → α × Bool)
    (predict : α → Bool) :
    (ofSamples samples predict).tp + (ofSamples samples predict).tn =
      (Finset.univ.filter fun i => predict (samples i).1 = (samples i).2).card := by
  classical
  dsimp only [ofSamples]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (samples i).2 <;> cases predict (samples i).1 <;> simp
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact Bool.noConfusion (h1.1.symm.trans h2.1)

/-- Non-degenerate balanced confusion-matrix witness verifying `accuracy`, `tpr`, `fpr`,
`precision`, and `f1Score` together. -/
theorem balanced_metrics_witness :
    let c : ConfusionMatrix := ⟨87, 85, 15, 13⟩
    c.positives = c.negatives ∧ 0 < c.positives ∧
      c.accuracy = 86 / 100 ∧
      |c.tpr - c.fpr| = 72 / 100 ∧
      c.f1Score = 2 * c.precision * c.tpr / (c.precision + c.tpr) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · dsimp only [accuracy, total]
    norm_num
  · rw [abs_tpr_sub_fpr_eq_two_mul_abs_accuracy_sub_half _ (by decide) (by decide)]
    dsimp only [accuracy, total]
    norm_num
  · exact f1Score_eq_harmonic_mean ⟨87, 85, 15, 13⟩ (by decide)

end ConfusionMatrix

end Papers.arxiv_2604_13289
