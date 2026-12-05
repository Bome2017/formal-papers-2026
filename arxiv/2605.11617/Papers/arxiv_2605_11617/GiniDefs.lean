module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phu-Hoa Pham, Chi-Nguyen Tran, Nguyen Lam
   Phu Quy, Dao Sy Duy Minh, Huynh Trung Kiet, Long Tran-Thanh, "MIST: Reliable Streaming
   Decision Trees for Online Class-Incremental Learning via McDiarmid Bound", arXiv:2605.11617
   (v3), https://arxiv.org/abs/2605.11617. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gini Impurity and Gini Split Gain

Defines empirical class counts, child-routing counts, Gini impurity $G$, Gini split gain $F$,
count-level and population Gini split gains for `arXiv:2605.11617v3`, and proves algebraic
identities, nonnegativity, boundedness, and measurability on finite sample products.

## Main declarations

- `Papers.arxiv_2605_11617.classCount`, `Papers.arxiv_2605_11617.leftClassCount`,
  `Papers.arxiv_2605_11617.rightClassCount`: empirical class and child-routing counts.
- `Papers.arxiv_2605_11617.purityTerm`, `Papers.arxiv_2605_11617.countGiniImpurity`,
  `Papers.arxiv_2605_11617.countGiniGain`, `Papers.arxiv_2605_11617.giniImpurity`,
  `Papers.arxiv_2605_11617.giniSplitGain`, `Papers.arxiv_2605_11617.popGiniGain`:
  Gini impurity and split gain at count, sample, and population levels.
- `Papers.arxiv_2605_11617.measurable_giniSplitGain`: measurability on finite sample products.

## Source correspondence

`arXiv:2605.11617v3`:
- `sections/preliminaries.tex:17-23`: `giniImpurity`, `giniSplitGain`.
- `sections/framework.tex:152-160`: `thresholdPred`.

## Source notes

None for the declarations in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11617

/-! ### Empirical class and routing counts -/

section Counts

variable {n : ℕ} {X C : Type*}

private lemma card_filter_update_eq {α : Type*} [DecidableEq α]
    (f : Fin n → α) (i : Fin n) (y c : α) :
    (Finset.univ.filter fun j ↦ Function.update f i y j = c).card =
      (Finset.univ.filter fun j ↦ f j = c).card +
        (if y = c then 1 else 0) - (if f i = c then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ if f j = c then 1 else 0) (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i, if Function.update f i y j = c then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, if f j = c then 1 else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, Function.update_self]
  omega

/-- Empirical count of samples in `S` with class label `c`. -/
def classCount [DecidableEq C] (S : Fin n → X × C) (c : C) : ℕ :=
  (Finset.univ.filter fun i ↦ (S i).2 = c).card

theorem classCount_def [DecidableEq C] (S : Fin n → X × C) (c : C) :
    classCount S c = (Finset.univ.filter fun i ↦ (S i).2 = c).card := by
  rfl

/-- Empirical count of samples in `S` routed left by `isLeft` with class label `c`. -/
def leftClassCount [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) (c : C) : ℕ :=
  (Finset.univ.filter fun i ↦ isLeft (S i).1 = true ∧ (S i).2 = c).card

theorem leftClassCount_def [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) (c : C) :
    leftClassCount isLeft S c =
      (Finset.univ.filter fun i ↦ isLeft (S i).1 = true ∧ (S i).2 = c).card := by
  rfl

/-- Empirical count of samples in `S` routed right by `isLeft` with class label `c`. -/
def rightClassCount [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) (c : C) : ℕ :=
  (Finset.univ.filter fun i ↦ isLeft (S i).1 = false ∧ (S i).2 = c).card

theorem rightClassCount_def [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) (c : C) :
    rightClassCount isLeft S c =
      (Finset.univ.filter fun i ↦ isLeft (S i).1 = false ∧ (S i).2 = c).card := by
  rfl

/-- Total number of samples in `S` routed left by `isLeft`. -/
def leftTotal (isLeft : X → Bool) (S : Fin n → X × C) : ℕ :=
  (Finset.univ.filter fun i ↦ isLeft (S i).1 = true).card

theorem leftTotal_def (isLeft : X → Bool) (S : Fin n → X × C) :
    leftTotal isLeft S = (Finset.univ.filter fun i ↦ isLeft (S i).1 = true).card := by
  rfl

/-- Total number of samples in `S` routed right by `isLeft`. -/
def rightTotal (isLeft : X → Bool) (S : Fin n → X × C) : ℕ :=
  (Finset.univ.filter fun i ↦ isLeft (S i).1 = false).card

theorem rightTotal_def (isLeft : X → Bool) (S : Fin n → X × C) :
    rightTotal isLeft S = (Finset.univ.filter fun i ↦ isLeft (S i).1 = false).card := by
  rfl

theorem leftClassCount_add_rightClassCount [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (c : C) :
    leftClassCount isLeft S c + rightClassCount isLeft S c = classCount S c := by
  classical
  rw [leftClassCount_def, rightClassCount_def, classCount_def]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases isLeft (S i).1 <;> simp
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1.1] at h2
    exact Bool.noConfusion h2.1

theorem leftTotal_add_rightTotal (isLeft : X → Bool) (S : Fin n → X × C) :
    leftTotal isLeft S + rightTotal isLeft S = n := by
  rw [leftTotal_def, rightTotal_def, ← Finset.card_union_of_disjoint]
  · convert Finset.card_fin n
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases isLeft (S i).1 <;> simp
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2

theorem sum_classCount_eq [Fintype C] [DecidableEq C] (S : Fin n → X × C) :
    ∑ c : C, classCount S c = n := by
  simp only [classCount_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem sum_leftClassCount [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) :
    ∑ c : C, leftClassCount isLeft S c = leftTotal isLeft S := by
  simp only [leftClassCount_def, leftTotal_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hL : isLeft (S i).1 = true
  · simp [hL]
  · simp [hL]

theorem sum_rightClassCount [Fintype C] [DecidableEq C] (isLeft : X → Bool) (S : Fin n → X × C) :
    ∑ c : C, rightClassCount isLeft S c = rightTotal isLeft S := by
  simp only [rightClassCount_def, rightTotal_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hR : isLeft (S i).1 = false
  · simp [hR]
  · simp [hR]

theorem classCount_le [DecidableEq C] (S : Fin n → X × C) (c : C) : classCount S c ≤ n := by
  simpa [classCount_def] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ (S i).2 = c)

theorem leftClassCount_le_leftTotal [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (c : C) :
    leftClassCount isLeft S c ≤ leftTotal isLeft S := by
  rw [leftClassCount_def, leftTotal_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1

theorem rightClassCount_le_rightTotal [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) (c : C) :
    rightClassCount isLeft S c ≤ rightTotal isLeft S := by
  rw [rightClassCount_def, rightTotal_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1

theorem leftClassCount_pos_of_label [DecidableEq C] {isLeft : X → Bool}
    {S : Fin n → X × C} {i : Fin n} (hL : isLeft (S i).1 = true) :
    1 ≤ leftClassCount isLeft S (S i).2 := by
  rw [leftClassCount_def, Finset.one_le_card]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hL, rfl⟩⟩

theorem rightClassCount_pos_of_label [DecidableEq C] {isLeft : X → Bool}
    {S : Fin n → X × C} {i : Fin n} (hR : isLeft (S i).1 = false) :
    1 ≤ rightClassCount isLeft S (S i).2 := by
  rw [rightClassCount_def, Finset.one_le_card]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hR, rfl⟩⟩

theorem classCount_pos_of_mem [DecidableEq C] (S : Fin n → X × C) (i : Fin n) :
    1 ≤ classCount S (S i).2 := by
  rw [classCount_def, Finset.one_le_card]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

theorem classCount_update_eq_of_eq [DecidableEq C] (S : Fin n → X × C) (i : Fin n) (z' : X × C)
    (h : z'.2 = (S i).2) :
    ∀ c, classCount (Function.update S i z') c = classCount S c := by
  intro c
  simp only [classCount_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j = i
  · subst hj
    simp [h]
  · simp [hj]

theorem classCount_update_of_ne [DecidableEq C] (S : Fin n → X × C) (i : Fin n) (z' : X × C)
    (hne : z'.2 ≠ (S i).2) :
    classCount (Function.update S i z') (S i).2 = classCount S (S i).2 - 1 ∧
      classCount (Function.update S i z') z'.2 = classCount S z'.2 + 1 ∧
      ∀ c, c ≠ (S i).2 → c ≠ z'.2 → classCount (Function.update S i z') c = classCount S c := by
  have hcard : ∀ c, classCount (Function.update S i z') c =
      classCount S c + (if z'.2 = c then 1 else 0) - (if (S i).2 = c then 1 else 0) := by
    intro c
    have hfilt : (Finset.univ.filter fun j ↦ (Function.update S i z' j).2 = c) =
        Finset.univ.filter fun j ↦ Function.update (fun k ↦ (S k).2) i z'.2 j = c := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j = i <;> simp [hj]
    rw [classCount_def, classCount_def, hfilt]
    exact card_filter_update_eq (fun k ↦ (S k).2) i z'.2 c
  refine ⟨?_, ?_, ?_⟩
  · have h := hcard (S i).2
    simp only [hne, ↓reduceIte, add_zero] at h
    exact h
  · have h := hcard z'.2
    simp only [↓reduceIte, hne.symm, Nat.sub_zero] at h
    exact h
  · intro c hc1 hc2
    have h := hcard c
    simp only [hc2.symm, ↓reduceIte, add_zero, hc1.symm, Nat.sub_zero] at h
    exact h

end Counts

/-! ### Gini impurity and split gain on count vectors, samples, and populations -/

section GiniFormulas

variable {C : Type*} [Fintype C]

/-- Weighted purity term $(\sum_c a_c^2) / (\sum_c a_c)$ for a class-count vector `cnt`,
evaluating to `0` when the total mass is zero. -/
def purityTerm (cnt : C → ℝ) : ℝ :=
  if ∑ c, cnt c = 0 then 0 else (∑ c, cnt c ^ 2) / ∑ c, cnt c

theorem purityTerm_def (cnt : C → ℝ) :
    purityTerm cnt = if ∑ c, cnt c = 0 then 0 else (∑ c, cnt c ^ 2) / ∑ c, cnt c := by
  rfl

@[simp]
theorem purityTerm_of_sum_eq_zero {cnt : C → ℝ} (h : ∑ c, cnt c = 0) : purityTerm cnt = 0 := by
  simp [purityTerm_def, h]

theorem purityTerm_of_sum_ne_zero {cnt : C → ℝ} (h : ∑ c, cnt c ≠ 0) :
    purityTerm cnt = (∑ c, cnt c ^ 2) / ∑ c, cnt c := by
  simp [purityTerm_def, h]

theorem purityTerm_nonneg {cnt : C → ℝ} (hcnt : ∀ c, 0 ≤ cnt c) : 0 ≤ purityTerm cnt := by
  rw [purityTerm_def]
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < ∑ c, cnt c :=
      lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ hcnt c) (Ne.symm h)
    exact div_nonneg (Finset.sum_nonneg fun c _ ↦ sq_nonneg _) hpos.le

theorem purityTerm_le_sum {cnt : C → ℝ} (hcnt : ∀ c, 0 ≤ cnt c) :
    purityTerm cnt ≤ ∑ c, cnt c := by
  rw [purityTerm_def]
  split_ifs with h
  · rw [h]
  · have hpos : 0 < ∑ c, cnt c :=
      lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ hcnt c) (Ne.symm h)
    rw [div_le_iff₀ hpos, ← sq, sq, Finset.sum_mul_sum]
    calc
      ∑ c, cnt c ^ 2 = ∑ c, cnt c * cnt c := by simp [sq]
      _ ≤ ∑ c, ∑ d, cnt c * cnt d := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        exact Finset.single_le_sum (fun d _ ↦ mul_nonneg (hcnt c) (hcnt d)) (Finset.mem_univ c)

/-- Gini impurity $G(\mathrm{cnt}) = 1 - \sum_c (\mathrm{cnt}_c / m)^2$ where
$m = \sum_c \mathrm{cnt}_c$, evaluating to `0` when `m = 0`. -/
def countGiniImpurity (cnt : C → ℝ) : ℝ :=
  if ∑ c, cnt c = 0 then 0 else 1 - ∑ c, (cnt c / ∑ c', cnt c') ^ 2

theorem countGiniImpurity_def (cnt : C → ℝ) :
    countGiniImpurity cnt =
      if ∑ c, cnt c = 0 then 0 else 1 - ∑ c, (cnt c / ∑ c', cnt c') ^ 2 := by
  rfl

@[simp]
theorem countGiniImpurity_of_sum_eq_zero {cnt : C → ℝ} (h : ∑ c, cnt c = 0) :
    countGiniImpurity cnt = 0 := by
  simp [countGiniImpurity_def, h]

theorem countGiniImpurity_of_sum_ne_zero {cnt : C → ℝ} (h : ∑ c, cnt c ≠ 0) :
    countGiniImpurity cnt = 1 - ∑ c, (cnt c / ∑ c', cnt c') ^ 2 := by
  simp [countGiniImpurity_def, h]

theorem sum_mul_countGiniImpurity {cnt : C → ℝ} :
    (∑ c, cnt c) * countGiniImpurity cnt = (∑ c, cnt c) - purityTerm cnt := by
  by_cases h : ∑ c, cnt c = 0
  · rw [countGiniImpurity_of_sum_eq_zero h, purityTerm_of_sum_eq_zero h, h, mul_zero, sub_zero]
  · rw [countGiniImpurity_of_sum_ne_zero h, purityTerm_of_sum_ne_zero h]
    have hsum : ∑ c, (cnt c / ∑ c', cnt c') ^ 2 = (∑ c, cnt c ^ 2) / (∑ c', cnt c') ^ 2 := by
      simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum]
    field_simp [h]

theorem countGiniImpurity_eq_one_sub_purityTerm_div {cnt : C → ℝ} (h : ∑ c, cnt c ≠ 0) :
    countGiniImpurity cnt = 1 - purityTerm cnt / ∑ c, cnt c := by
  rw [countGiniImpurity_of_sum_ne_zero h, purityTerm_of_sum_ne_zero h, div_div, ← sq]
  simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]

theorem countGiniImpurity_nonneg {cnt : C → ℝ} (hcnt : ∀ c, 0 ≤ cnt c) :
    0 ≤ countGiniImpurity cnt := by
  by_cases h : ∑ c, cnt c = 0
  · simp [h]
  · have hpos : 0 < ∑ c, cnt c :=
      lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ hcnt c) (Ne.symm h)
    rw [← mul_nonneg_iff_of_pos_left hpos, sum_mul_countGiniImpurity]
    exact sub_nonneg.mpr (purityTerm_le_sum hcnt)

theorem countGiniImpurity_lt_one {cnt : C → ℝ} (hcnt : ∀ c, 0 ≤ cnt c) :
    countGiniImpurity cnt < 1 := by
  by_cases h : ∑ c, cnt c = 0
  · simp [h]
  · have hpos : 0 < ∑ c, cnt c :=
      lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ hcnt c) (Ne.symm h)
    have hex : ∃ c, 0 < cnt c := by
      by_contra hno
      push Not at hno
      have h0 : ∑ c, cnt c = 0 := Finset.sum_eq_zero fun c _ ↦ le_antisymm (hno c) (hcnt c)
      exact h h0
    rcases hex with ⟨c₀, hc₀⟩
    have hsq_pos : 0 < ∑ c, (cnt c / ∑ c', cnt c') ^ 2 := by
      refine lt_of_lt_of_le (sq_pos_of_pos (div_pos hc₀ hpos)) ?_
      exact Finset.single_le_sum (fun c _ ↦ sq_nonneg (cnt c / ∑ c', cnt c')) (Finset.mem_univ c₀)
    rw [countGiniImpurity_of_sum_ne_zero h]
    linarith

theorem countGiniImpurity_le_one {cnt : C → ℝ} (hcnt : ∀ c, 0 ≤ cnt c) :
    countGiniImpurity cnt ≤ 1 :=
  (countGiniImpurity_lt_one hcnt).le

/-- Count-level Gini split gain $F = G(L+R) - \frac{n_L}{n} G(L) - \frac{n_R}{n} G(R)$,
evaluating to `0` when the combined total mass is zero. -/
def countGiniGain (cntL cntR : C → ℝ) : ℝ :=
  let nL := ∑ c, cntL c
  let nR := ∑ c, cntR c
  let n := nL + nR
  if n = 0 then 0
  else countGiniImpurity (cntL + cntR) - (nL / n) * countGiniImpurity cntL -
    (nR / n) * countGiniImpurity cntR

theorem countGiniGain_def (cntL cntR : C → ℝ) :
    countGiniGain cntL cntR =
      let nL := ∑ c, cntL c
      let nR := ∑ c, cntR c
      let n := nL + nR
      if n = 0 then 0
      else countGiniImpurity (cntL + cntR) - (nL / n) * countGiniImpurity cntL -
        (nR / n) * countGiniImpurity cntR := by
  rfl

theorem sum_mul_countGiniGain {cntL cntR : C → ℝ}
    (hL : ∀ c, 0 ≤ cntL c) (hR : ∀ c, 0 ≤ cntR c) :
    (∑ c, cntL c + ∑ c, cntR c) * countGiniGain cntL cntR =
      purityTerm cntL + purityTerm cntR - purityTerm (cntL + cntR) := by
  set nL := ∑ c, cntL c
  set nR := ∑ c, cntR c
  set n := nL + nR
  have hsumLR : ∑ c, (cntL + cntR) c = n := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rfl
  rw [countGiniGain_def]
  dsimp only
  split_ifs with hn
  · have hnL0 : nL = 0 := le_antisymm
      (by linarith [Finset.sum_nonneg (s := Finset.univ) fun c _ ↦ hR c])
      (Finset.sum_nonneg fun c _ ↦ hL c)
    have hnR0 : nR = 0 := by linarith
    have hsumLR0 : ∑ c, (cntL + cntR) c = 0 := by linarith
    rw [mul_zero, purityTerm_of_sum_eq_zero hnL0, purityTerm_of_sum_eq_zero hnR0,
      purityTerm_of_sum_eq_zero hsumLR0]
    ring
  · have hmP := sum_mul_countGiniImpurity (cnt := cntL + cntR)
    rw [hsumLR] at hmP
    have hmL := sum_mul_countGiniImpurity (cnt := cntL)
    have hmR := sum_mul_countGiniImpurity (cnt := cntR)
    have hmul : n * (countGiniImpurity (cntL + cntR) -
        (nL / n) * countGiniImpurity cntL - (nR / n) * countGiniImpurity cntR) =
        n * countGiniImpurity (cntL + cntR) - nL * countGiniImpurity cntL -
          nR * countGiniImpurity cntR := by
      calc
        n * (countGiniImpurity (cntL + cntR) -
            (nL / n) * countGiniImpurity cntL - (nR / n) * countGiniImpurity cntR)
          = n * countGiniImpurity (cntL + cntR) - (n * (nL / n)) * countGiniImpurity cntL -
              (n * (nR / n)) * countGiniImpurity cntR := by ring
        _ = n * countGiniImpurity (cntL + cntR) - nL * countGiniImpurity cntL -
              nR * countGiniImpurity cntR := by
            rw [mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn]
    rw [hmul, hmP, hmL, hmR]
    dsimp only [n, nL, nR]
    ring

theorem countGiniGain_eq_sum_sq_div {cntL cntR : C → ℝ}
    (hL : ∀ c, 0 ≤ cntL c) (hR : ∀ c, 0 ≤ cntR c)
    (hnL : 0 < ∑ c, cntL c) (hnR : 0 < ∑ c, cntR c) :
    (∑ c, cntL c + ∑ c, cntR c) * countGiniGain cntL cntR =
      (∑ c, (cntL c * ∑ c', cntR c' - cntR c * ∑ c', cntL c') ^ 2) /
        ((∑ c, cntL c) * (∑ c, cntR c) * (∑ c, cntL c + ∑ c, cntR c)) := by
  set nL := ∑ c, cntL c
  set nR := ∑ c, cntR c
  set n := nL + nR
  have hn : 0 < n := add_pos hnL hnR
  have hsumLR : ∑ c, (cntL + cntR) c = n := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rfl
  rw [sum_mul_countGiniGain hL hR,
    purityTerm_of_sum_ne_zero hnL.ne', purityTerm_of_sum_ne_zero hnR.ne',
    purityTerm_of_sum_ne_zero (hsumLR ▸ hn.ne'), hsumLR]
  change (∑ c, cntL c ^ 2) / nL + (∑ c, cntR c ^ 2) / nR - (∑ c, (cntL + cntR) c ^ 2) / n =
    (∑ c, (cntL c * nR - cntR c * nL) ^ 2) / (nL * nR * n)
  have hL0 : nL ≠ 0 := hnL.ne'
  have hR0 : nR ≠ 0 := hnR.ne'
  have hn0 : n ≠ 0 := hn.ne'
  have hden : nL * nR * n ≠ 0 := mul_ne_zero (mul_ne_zero hL0 hR0) hn0
  rw [eq_div_iff hden]
  have hmulL : (∑ c, cntL c ^ 2) / nL * (nL * nR * n) = (∑ c, cntL c ^ 2) * (nR * n) := by
    field_simp [hL0]
  have hmulR : (∑ c, cntR c ^ 2) / nR * (nL * nR * n) = (∑ c, cntR c ^ 2) * (nL * n) := by
    field_simp [hR0]
  have hmulP : (∑ c, (cntL + cntR) c ^ 2) / n * (nL * nR * n) =
      (∑ c, (cntL c + cntR c) ^ 2) * (nL * nR) := by
    simp only [Pi.add_apply]
    field_simp [hn0]
  rw [sub_mul, add_mul, hmulL, hmulR, hmulP]
  have hsq : ∑ c, (cntL c * nR - cntR c * nL) ^ 2 =
      (∑ c, cntL c ^ 2) * (nR * n) + (∑ c, cntR c ^ 2) * (nL * n) -
        (∑ c, (cntL c + cntR c) ^ 2) * (nL * nR) := by
    have hterm : ∀ c, (cntL c * nR - cntR c * nL) ^ 2 =
        cntL c ^ 2 * (nR ^ 2) + cntR c ^ 2 * (nL ^ 2) - 2 * nL * nR * (cntL c * cntR c) :=
      fun c ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    have hadd : ∑ c, (cntL c + cntR c) ^ 2 =
        ∑ c, cntL c ^ 2 + ∑ c, cntR c ^ 2 + 2 * ∑ c, cntL c * cntR c := by
      simp_rw [add_sq, Finset.sum_add_distrib, show ∀ c, 2 * cntL c * cntR c =
        2 * (cntL c * cntR c) from fun c ↦ by ring, ← Finset.mul_sum]
      ring
    rw [hadd]
    dsimp only [n]
    ring
  exact hsq.symm

theorem countGiniGain_nonneg {cntL cntR : C → ℝ}
    (hL : ∀ c, 0 ≤ cntL c) (hR : ∀ c, 0 ≤ cntR c) :
    0 ≤ countGiniGain cntL cntR := by
  set nL := ∑ c, cntL c
  set nR := ∑ c, cntR c
  set n := nL + nR
  by_cases hn : n = 0
  · rw [countGiniGain_def]
    dsimp only
    split_ifs <;> linarith
  have hnL_nn : 0 ≤ nL := Finset.sum_nonneg fun c _ ↦ hL c
  have hnR_nn : 0 ≤ nR := Finset.sum_nonneg fun c _ ↦ hR c
  have hn_pos : 0 < n := lt_of_le_of_ne (add_nonneg hnL_nn hnR_nn) (Ne.symm hn)
  rw [← mul_nonneg_iff_of_pos_left hn_pos]
  by_cases hnL0 : nL = 0
  · have hcntL0 : ∀ c, cntL c = 0 := fun c ↦
      le_antisymm
        ((Finset.single_le_sum (fun d _ ↦ hL d) (Finset.mem_univ c)).trans hnL0.le)
        (hL c)
    have heq : cntL + cntR = cntR := by ext c; simp [hcntL0 c]
    rw [sum_mul_countGiniGain hL hR, heq, purityTerm_of_sum_eq_zero hnL0, zero_add, sub_self]
  · by_cases hnR0 : nR = 0
    · have hcntR0 : ∀ c, cntR c = 0 := fun c ↦
        le_antisymm
          ((Finset.single_le_sum (fun d _ ↦ hR d) (Finset.mem_univ c)).trans hnR0.le)
          (hR c)
      have heq : cntL + cntR = cntL := by ext c; simp [hcntR0 c]
      rw [sum_mul_countGiniGain hL hR, heq, purityTerm_of_sum_eq_zero hnR0, add_zero, sub_self]
    · have hnL_pos : 0 < nL := lt_of_le_of_ne hnL_nn (Ne.symm hnL0)
      have hnR_pos : 0 < nR := lt_of_le_of_ne hnR_nn (Ne.symm hnR0)
      rw [countGiniGain_eq_sum_sq_div hL hR hnL_pos hnR_pos]
      positivity

theorem countGiniGain_le_countGiniImpurity_add {cntL cntR : C → ℝ}
    (hL : ∀ c, 0 ≤ cntL c) (hR : ∀ c, 0 ≤ cntR c) :
    countGiniGain cntL cntR ≤ countGiniImpurity (cntL + cntR) := by
  set nL := ∑ c, cntL c
  set nR := ∑ c, cntR c
  set n := nL + nR
  rw [countGiniGain_def]
  dsimp only
  split_ifs with hn
  · exact countGiniImpurity_nonneg fun c ↦ add_nonneg (hL c) (hR c)
  · have hn_pos : 0 < n := lt_of_le_of_ne
      (add_nonneg (Finset.sum_nonneg fun c _ ↦ hL c) (Finset.sum_nonneg fun c _ ↦ hR c))
      (Ne.symm hn)
    have h1 : 0 ≤ (nL / n) * countGiniImpurity cntL :=
      mul_nonneg (div_nonneg (Finset.sum_nonneg fun c _ ↦ hL c) hn_pos.le)
        (countGiniImpurity_nonneg hL)
    have h2 : 0 ≤ (nR / n) * countGiniImpurity cntR :=
      mul_nonneg (div_nonneg (Finset.sum_nonneg fun c _ ↦ hR c) hn_pos.le)
        (countGiniImpurity_nonneg hR)
    linarith

theorem countGiniGain_le_one {cntL cntR : C → ℝ}
    (hL : ∀ c, 0 ≤ cntL c) (hR : ∀ c, 0 ≤ cntR c) :
    countGiniGain cntL cntR ≤ 1 :=
  (countGiniGain_le_countGiniImpurity_add hL hR).trans
    (countGiniImpurity_le_one fun c ↦ add_nonneg (hL c) (hR c))

@[simp]
theorem countGiniGain_zero_left (cntR : C → ℝ) : countGiniGain 0 cntR = 0 := by
  rw [countGiniGain_def]
  dsimp only
  split_ifs with hn
  · rfl
  · have hsum0 : ∑ c : C, (0 : C → ℝ) c = 0 := by simp
    rw [hsum0] at hn ⊢
    simp only [zero_add] at hn ⊢
    rw [zero_div, zero_mul, sub_zero, div_self hn, one_mul, sub_self]

@[simp]
theorem countGiniGain_zero_right (cntL : C → ℝ) : countGiniGain cntL 0 = 0 := by
  rw [countGiniGain_def]
  dsimp only
  split_ifs with hn
  · rfl
  · have hsum0 : ∑ c : C, (0 : C → ℝ) c = 0 := by simp
    rw [hsum0] at hn ⊢
    simp only [add_zero] at hn ⊢
    rw [zero_div, zero_mul, sub_zero, div_self hn, one_mul, sub_self]

/-- Empirical Gini impurity $G(S) = 1 - \sum_c (n_c / n)^2$ of a sample sequence `S`. -/
def giniImpurity {n : ℕ} {X : Type*} [DecidableEq C] (S : Fin n → X × C) : ℝ :=
  countGiniImpurity fun c ↦ (classCount S c : ℝ)

theorem giniImpurity_def {n : ℕ} {X : Type*} [DecidableEq C] (S : Fin n → X × C) :
    giniImpurity S = countGiniImpurity fun c ↦ (classCount S c : ℝ) := by
  rfl

theorem giniImpurity_eq_one_sub {n : ℕ} (hn : 0 < n) {X : Type*} [DecidableEq C]
    (S : Fin n → X × C) :
    giniImpurity S = 1 - ∑ c : C, ((classCount S c : ℝ) / n) ^ 2 := by
  have hsum : (∑ c : C, (classCount S c : ℝ)) = n := by
    exact_mod_cast sum_classCount_eq S
  have hne : (∑ c : C, (classCount S c : ℝ)) ≠ 0 := by
    rw [hsum]
    exact Nat.cast_ne_zero.mpr hn.ne'
  rw [giniImpurity_def, countGiniImpurity_of_sum_ne_zero hne, hsum]

theorem giniImpurity_nonneg {n : ℕ} {X : Type*} [DecidableEq C] (S : Fin n → X × C) :
    0 ≤ giniImpurity S :=
  countGiniImpurity_nonneg fun _ ↦ Nat.cast_nonneg _

theorem giniImpurity_lt_one {n : ℕ} {X : Type*} [DecidableEq C] (S : Fin n → X × C) :
    giniImpurity S < 1 :=
  countGiniImpurity_lt_one fun _ ↦ Nat.cast_nonneg _

/-- Empirical Gini split gain $F(S) = G(S) - \frac{n_L}{n} G(S_L) - \frac{n_R}{n} G(S_R)$ for
partition predicate `isLeft`. -/
def giniSplitGain {n : ℕ} {X : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) : ℝ :=
  countGiniGain
    (fun c ↦ (leftClassCount isLeft S c : ℝ))
    (fun c ↦ (rightClassCount isLeft S c : ℝ))

theorem giniSplitGain_def {n : ℕ} {X : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) :
    giniSplitGain isLeft S =
      countGiniGain
        (fun c ↦ (leftClassCount isLeft S c : ℝ))
        (fun c ↦ (rightClassCount isLeft S c : ℝ)) := by
  rfl

theorem giniSplitGain_eq_formula {n : ℕ} (hn : 0 < n) {X : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) :
    giniSplitGain isLeft S =
      giniImpurity S
        - ((leftTotal isLeft S : ℝ) / n) *
            countGiniImpurity (fun c ↦ (leftClassCount isLeft S c : ℝ))
        - ((rightTotal isLeft S : ℝ) / n) *
            countGiniImpurity (fun c ↦ (rightClassCount isLeft S c : ℝ)) := by
  have hsumL : (∑ c : C, (leftClassCount isLeft S c : ℝ)) = leftTotal isLeft S := by
    exact_mod_cast sum_leftClassCount isLeft S
  have hsumR : (∑ c : C, (rightClassCount isLeft S c : ℝ)) = rightTotal isLeft S := by
    exact_mod_cast sum_rightClassCount isLeft S
  have htot : (leftTotal isLeft S : ℝ) + rightTotal isLeft S = n := by
    exact_mod_cast leftTotal_add_rightTotal isLeft S
  have hcnt : (fun c : C ↦ (leftClassCount isLeft S c : ℝ)) +
      (fun c : C ↦ (rightClassCount isLeft S c : ℝ)) = fun c : C ↦ (classCount S c : ℝ) := by
    ext c
    simp only [Pi.add_apply]
    exact_mod_cast leftClassCount_add_rightClassCount isLeft S c
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [giniSplitGain_def, countGiniGain_def, giniImpurity_def]
  dsimp only
  rw [hsumL, hsumR, htot, hcnt]
  split_ifs with h
  · exact absurd h hne
  · rfl

theorem nat_mul_giniSplitGain {n : ℕ} {X : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) :
    (n : ℝ) * giniSplitGain isLeft S =
      purityTerm (fun c ↦ (leftClassCount isLeft S c : ℝ))
        + purityTerm (fun c ↦ (rightClassCount isLeft S c : ℝ))
        - purityTerm (fun c ↦ (classCount S c : ℝ)) := by
  have hsumL : (∑ c : C, (leftClassCount isLeft S c : ℝ)) = leftTotal isLeft S := by
    exact_mod_cast sum_leftClassCount isLeft S
  have hsumR : (∑ c : C, (rightClassCount isLeft S c : ℝ)) = rightTotal isLeft S := by
    exact_mod_cast sum_rightClassCount isLeft S
  have htot : (leftTotal isLeft S : ℝ) + rightTotal isLeft S = n := by
    exact_mod_cast leftTotal_add_rightTotal isLeft S
  have hcnt : (fun c : C ↦ (leftClassCount isLeft S c : ℝ)) +
      (fun c : C ↦ (rightClassCount isLeft S c : ℝ)) = fun c : C ↦ (classCount S c : ℝ) := by
    ext c
    simp only [Pi.add_apply]
    exact_mod_cast leftClassCount_add_rightClassCount isLeft S c
  have h := sum_mul_countGiniGain
    (fun _ : C ↦ Nat.cast_nonneg _) (fun _ : C ↦ Nat.cast_nonneg _)
    (cntL := fun c ↦ (leftClassCount isLeft S c : ℝ))
    (cntR := fun c ↦ (rightClassCount isLeft S c : ℝ))
  rw [hsumL, hsumR, htot, hcnt] at h
  exact h

theorem giniSplitGain_nonneg {n : ℕ} {X : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) :
    0 ≤ giniSplitGain isLeft S :=
  countGiniGain_nonneg (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)

theorem giniSplitGain_le_one {n : ℕ} {X : Type*} [DecidableEq C]
    (isLeft : X → Bool) (S : Fin n → X × C) :
    giniSplitGain isLeft S ≤ 1 :=
  countGiniGain_le_one (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)

/-- Population Gini split gain $F^* = G(\pi) - q_L G(q_L/q_L(\cdot)) - q_R G(q_R/q_R(\cdot))$
for class priors `π` and left-routed class probability masses `qL`. -/
def popGiniGain (π qL : C → ℝ) : ℝ :=
  countGiniGain qL (π - qL)

theorem popGiniGain_def (π qL : C → ℝ) :
    popGiniGain π qL = countGiniGain qL (π - qL) := by
  rfl

theorem popGiniGain_nonneg {π qL : C → ℝ} (hqL : ∀ c, 0 ≤ qL c) (hle : ∀ c, qL c ≤ π c) :
    0 ≤ popGiniGain π qL :=
  countGiniGain_nonneg hqL fun c ↦ sub_nonneg.mpr (hle c)

theorem popGiniGain_le_one {π qL : C → ℝ} (hqL : ∀ c, 0 ≤ qL c) (hle : ∀ c, qL c ≤ π c) :
    popGiniGain π qL ≤ 1 :=
  countGiniGain_le_one hqL fun c ↦ sub_nonneg.mpr (hle c)

/-- Threshold split predicate `x_j(x) ≤ v` on a real-valued feature map `feat : X → ℝ`. -/
def thresholdPred {X : Type*} (feat : X → ℝ) (v : ℝ) : X → Bool :=
  fun x ↦ decide (feat x ≤ v)

theorem thresholdPred_apply {X : Type*} (feat : X → ℝ) (v : ℝ) (x : X) :
    thresholdPred feat v x = decide (feat x ≤ v) := by
  rfl

end GiniFormulas

/-! ### Measurability of empirical Gini split gain -/

section Measurability

private lemma measurable_countGiniImpurity {C : Type*} [Fintype C] {Ω : Type*}
    [MeasurableSpace Ω] {f : C → Ω → ℝ} (hf : ∀ c, Measurable (f c)) :
    Measurable fun ω ↦ countGiniImpurity (fun c ↦ f c ω) := by
  have heq : (fun ω ↦ countGiniImpurity (fun c ↦ f c ω)) = fun ω ↦
      if ∑ c, f c ω = 0 then 0 else 1 - ∑ c, (f c ω / ∑ c', f c' ω) ^ 2 := by
    ext ω
    exact countGiniImpurity_def _
  rw [heq]
  have hsum : Measurable fun ω ↦ ∑ c : C, f c ω :=
    Finset.measurable_sum Finset.univ fun c _ ↦ hf c
  refine Measurable.ite (measurableSet_eq_fun hsum measurable_const) measurable_const ?_
  refine measurable_const.sub (Finset.measurable_sum Finset.univ fun c _ ↦ ?_)
  exact ((hf c).div hsum).pow_const 2

/-- Empirical Gini split gain is measurable on product sample spaces whenever `isLeft` is
measurable. -/
theorem measurable_giniSplitGain {n : ℕ} {X C : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace X] [MeasurableSpace C] [MeasurableSingletonClass C]
    {isLeft : X → Bool} (hleft : Measurable isLeft) :
    Measurable fun S : Fin n → X × C ↦ giniSplitGain isLeft S := by
  let L : C → (Fin n → X × C) → ℝ := fun c S ↦ (leftClassCount isLeft S c : ℝ)
  let R : C → (Fin n → X × C) → ℝ := fun c S ↦ (rightClassCount isLeft S c : ℝ)
  have hL : ∀ c : C, Measurable (L c) := by
    intro c
    have heq : L c = fun S ↦ ∑ i : Fin n,
        if isLeft (S i).1 = true ∧ (S i).2 = c then (1 : ℝ) else 0 := by
      ext S
      simp only [L, leftClassCount_def, Finset.card_filter]
      push_cast
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : MeasurableSet {S : Fin n → X × C | isLeft (S i).1 = true} :=
      (measurableSet_singleton true).preimage
        (hleft.comp (measurable_fst.comp (measurable_pi_apply i)))
    have h2 : MeasurableSet {S : Fin n → X × C | (S i).2 = c} :=
      (measurableSet_singleton c).preimage (measurable_snd.comp (measurable_pi_apply i))
    simpa only [Set.ofPred_and] using h1.inter h2
  have hR : ∀ c : C, Measurable (R c) := by
    intro c
    have heq : R c = fun S ↦ ∑ i : Fin n,
        if isLeft (S i).1 = false ∧ (S i).2 = c then (1 : ℝ) else 0 := by
      ext S
      simp only [R, rightClassCount_def, Finset.card_filter]
      push_cast
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : MeasurableSet {S : Fin n → X × C | isLeft (S i).1 = false} :=
      (measurableSet_singleton false).preimage
        (hleft.comp (measurable_fst.comp (measurable_pi_apply i)))
    have h2 : MeasurableSet {S : Fin n → X × C | (S i).2 = c} :=
      (measurableSet_singleton c).preimage (measurable_snd.comp (measurable_pi_apply i))
    simpa only [Set.ofPred_and] using h1.inter h2
  have hgain : (fun S : Fin n → X × C ↦ giniSplitGain isLeft S) = fun S ↦
      if (∑ c, L c S) + (∑ c, R c S) = 0 then 0
      else countGiniImpurity (fun c ↦ L c S + R c S)
        - ((∑ c, L c S) / ((∑ c, L c S) + (∑ c, R c S))) * countGiniImpurity (fun c ↦ L c S)
        - ((∑ c, R c S) / ((∑ c, L c S) + (∑ c, R c S))) * countGiniImpurity (fun c ↦ R c S) := by
    ext S
    rw [giniSplitGain_def, countGiniGain_def]
    rfl
  rw [hgain]
  have hnL : Measurable fun S ↦ ∑ c : C, L c S :=
    Finset.measurable_sum Finset.univ fun c _ ↦ hL c
  have hnR : Measurable fun S ↦ ∑ c : C, R c S :=
    Finset.measurable_sum Finset.univ fun c _ ↦ hR c
  have hm : Measurable fun S ↦ (∑ c : C, L c S) + ∑ c : C, R c S := hnL.add hnR
  refine Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const ?_
  have hgP := measurable_countGiniImpurity fun c ↦ (hL c).add (hR c)
  have hgL := measurable_countGiniImpurity hL
  have hgR := measurable_countGiniImpurity hR
  exact (hgP.sub ((hnL.div hm).mul hgL)).sub ((hnR.div hm).mul hgR)

end Measurability

end Papers.arxiv_2605_11617
