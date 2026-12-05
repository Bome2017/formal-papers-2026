module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Roy
Cerqueti, Marco Ventura, "Manipulation testing based on Benford's Law for discrete scores",
arXiv:2607.13564 (v1), https://arxiv.org/abs/2607.13564. Original paper copyright (c) 2026
Roy Cerqueti, Marco Ventura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
theorems, and counterexamples formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2607_13564.EmpiricalApplications
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Level Self-Similar 34-Point Benford Hierarchy Model

Constructs `Papers.arxiv_2607_13564.hierarchicalBenfordDist`, a concrete non-degenerate $34$-point
symmetric discrete score distribution around cutoff $C = 0$, together with an explicit $N = 2$
`Papers.arxiv_2607_13564.BenfordBandwidthHierarchy`
(`Papers.arxiv_2607_13564.hierarchicalBenfordHierarchy2`) exercising both base
(`left_zero`, `right_zero`) and inductive (`left_succ`, `right_succ`) nested Benford threshold
conditions, active window shrinking $[-10, 10) \supsetneq [-1, 1)$, exact geometric probability
decay $\gamma_2^{(\pm)} = \frac{1}{2} B_1$, and optimal bandwidth selection
`optimalBandwidthIndex 2 ... = some 2` for every $\alpha > 0$.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2607_13564

section HierarchicalModels

/-- Support points for the concrete $N = 2$ two-level self-similar $34$-point Benford
distribution around $C = 0$: outer points $\pm (j + 3/2)$ ($j = 0, \dots, 7$) and inner points
$\pm (2j + 1)/20$ ($j = 0, \dots, 8$). -/
noncomputable def hierBenfordPts : (Fin 8 ⊕ Fin 9) ⊕ (Fin 9 ⊕ Fin 8) → ℝ
  | Sum.inl (Sum.inl j) => -((j.1 : ℝ) + 3 / 2)
  | Sum.inl (Sum.inr j) => -(((2 * j.1 + 1 : ℝ)) / 20)
  | Sum.inr (Sum.inl j) => ((2 * j.1 + 1 : ℝ)) / 20
  | Sum.inr (Sum.inr j) => (j.1 : ℝ) + 3 / 2

private lemma hierBenfordPts_inl_inl_lt (j : Fin 8) :
    hierBenfordPts (Sum.inl (Sum.inl j)) < -1 := by
  simp only [hierBenfordPts]
  have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  linarith

private lemma hierBenfordPts_inl_inr_mem (j : Fin 9) :
    -1 < hierBenfordPts (Sum.inl (Sum.inr j)) ∧
      hierBenfordPts (Sum.inl (Sum.inr j)) < 0 := by
  simp only [hierBenfordPts]
  have h0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have h8 : (j.1 : ℝ) ≤ 8 := Nat.cast_le.mpr (Fin.is_le j)
  exact ⟨by linarith, by linarith⟩

private lemma hierBenfordPts_inr_inl_mem (j : Fin 9) :
    0 < hierBenfordPts (Sum.inr (Sum.inl j)) ∧
      hierBenfordPts (Sum.inr (Sum.inl j)) < 1 := by
  simp only [hierBenfordPts]
  have h0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have h8 : (j.1 : ℝ) ≤ 8 := Nat.cast_le.mpr (Fin.is_le j)
  exact ⟨by linarith, by linarith⟩

private lemma hierBenfordPts_inr_inr_gt (j : Fin 8) :
    1 < hierBenfordPts (Sum.inr (Sum.inr j)) ∧
      hierBenfordPts (Sum.inr (Sum.inr j)) < 10 := by
  simp only [hierBenfordPts]
  have h0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
  have h7 : (j.1 : ℝ) ≤ 7 := Nat.cast_le.mpr (Fin.is_le j)
  exact ⟨by linarith, by linarith⟩

/-- Injectivity of `hierBenfordPts`. -/
theorem hierBenfordPts_injective : Function.Injective hierBenfordPts := by
  intro a b hab
  rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b)
  · simp only [hierBenfordPts] at hab
    exact congrArg (fun x ↦ Sum.inl (Sum.inl x))
      (Fin.ext (Nat.cast_injective (by linarith : (a.1 : ℝ) = (b.1 : ℝ))))
  · linarith [hierBenfordPts_inl_inl_lt a, (hierBenfordPts_inl_inr_mem b).1]
  · linarith [hierBenfordPts_inl_inl_lt a, (hierBenfordPts_inr_inl_mem b).1]
  · linarith [hierBenfordPts_inl_inl_lt a, (hierBenfordPts_inr_inr_gt b).1]
  · linarith [(hierBenfordPts_inl_inr_mem a).1, hierBenfordPts_inl_inl_lt b]
  · simp only [hierBenfordPts] at hab
    exact congrArg (fun x ↦ Sum.inl (Sum.inr x))
      (Fin.ext (Nat.cast_injective (by linarith : (a.1 : ℝ) = (b.1 : ℝ))))
  · linarith [(hierBenfordPts_inl_inr_mem a).2, (hierBenfordPts_inr_inl_mem b).1]
  · linarith [(hierBenfordPts_inl_inr_mem a).2, (hierBenfordPts_inr_inr_gt b).1]
  · linarith [(hierBenfordPts_inr_inl_mem a).1, hierBenfordPts_inl_inl_lt b]
  · linarith [(hierBenfordPts_inr_inl_mem a).1, (hierBenfordPts_inl_inr_mem b).2]
  · simp only [hierBenfordPts] at hab
    exact congrArg (fun x ↦ Sum.inr (Sum.inl x))
      (Fin.ext (Nat.cast_injective (by linarith : (a.1 : ℝ) = (b.1 : ℝ))))
  · linarith [(hierBenfordPts_inr_inl_mem a).2, (hierBenfordPts_inr_inr_gt b).1]
  · linarith [(hierBenfordPts_inr_inr_gt a).1, hierBenfordPts_inl_inl_lt b]
  · linarith [(hierBenfordPts_inr_inr_gt a).1, (hierBenfordPts_inl_inr_mem b).2]
  · linarith [(hierBenfordPts_inr_inr_gt a).1, (hierBenfordPts_inr_inl_mem b).2]
  · simp only [hierBenfordPts] at hab
    exact congrArg (fun x ↦ Sum.inr (Sum.inr x))
      (Fin.ext (Nat.cast_injective (by linarith : (a.1 : ℝ) = (b.1 : ℝ))))

/-- Self-similar $2$-level Benford probability weights on `(Fin 8 ⊕ Fin 9) ⊕ (Fin 9 ⊕ Fin 8)`:
$B_{j+2}/2$ on outer points and $B_1 B_{j+1}/2$ on inner points. -/
noncomputable def hierBenfordWeights : (Fin 8 ⊕ Fin 9) ⊕ (Fin 9 ⊕ Fin 8) → ℝ
  | Sum.inl (Sum.inl j) => benfordFirstDigit j.succ / 2
  | Sum.inl (Sum.inr j) => benfordFirstDigit 0 * benfordFirstDigit j / 2
  | Sum.inr (Sum.inl j) => benfordFirstDigit 0 * benfordFirstDigit j / 2
  | Sum.inr (Sum.inr j) => benfordFirstDigit j.succ / 2

/-- Nonnegativity of `hierBenfordWeights`. -/
theorem hierBenfordWeights_nonneg (i : (Fin 8 ⊕ Fin 9) ⊕ (Fin 9 ⊕ Fin 8)) :
    0 ≤ hierBenfordWeights i := by
  rcases i with (j | j) | (j | j) <;> simp only [hierBenfordWeights]
  · exact div_nonneg (benfordFirstDigit_pos j.succ).le (by norm_num)
  · exact div_nonneg (mul_nonneg (benfordFirstDigit_pos 0).le (benfordFirstDigit_pos j).le)
      (by norm_num)
  · exact div_nonneg (mul_nonneg (benfordFirstDigit_pos 0).le (benfordFirstDigit_pos j).le)
      (by norm_num)
  · exact div_nonneg (benfordFirstDigit_pos j.succ).le (by norm_num)

private lemma sum_fin8_benfordFirstDigit_succ :
    ∑ j : Fin 8, benfordFirstDigit j.succ = 1 - benfordFirstDigit 0 := by
  have h := sum_benfordFirstDigit
  rw [Fin.sum_univ_succ] at h
  linarith

/-- Unit sum of `hierBenfordWeights`. -/
theorem sum_hierBenfordWeights : ∑ i, hierBenfordWeights i = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hinner :
      (∑ j : Fin 9, benfordFirstDigit 0 * benfordFirstDigit j / 2) = benfordFirstDigit 0 / 2 := by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum, sum_benfordFirstDigit, mul_one]
  have houter :
      (∑ j : Fin 8, benfordFirstDigit j.succ / 2) = (1 - benfordFirstDigit 0) / 2 := by
    simp_rw [← Finset.sum_div, sum_fin8_benfordFirstDigit_succ]
  simp only [hierBenfordWeights]
  rw [hinner, houter]
  ring

/-- Concrete non-degenerate $N = 2$ two-level self-similar $34$-point symmetric discrete score
distribution around cutoff $C = 0$: outer points $\pm 3/2, \dots, \pm 17/2$ carry weights
$B_2/2, \dots, B_9/2$, and inner points $\pm (2j + 1)/20$ ($j = 0, \dots, 8$) carry self-similar
weights $B_1 B_{j+1}/2$ inside $(-1, 1)$. -/
noncomputable def hierarchicalBenfordDist : DiscreteScoreDist :=
  weightedPointDist hierBenfordPts hierBenfordPts_injective hierBenfordWeights
    hierBenfordWeights_nonneg sum_hierBenfordWeights

/-- Symmetry of `hierarchicalBenfordDist` around $C = 0$. -/
theorem isSymmetricAt_zero_hierarchicalBenfordDist :
    hierarchicalBenfordDist.IsSymmetricAt 0 := by
  rw [DiscreteScoreDist.isSymmetricAt_iff]
  intro x
  rw [two_mul, add_zero, zero_sub]
  by_cases hx : ∃ i, hierBenfordPts i = x
  · obtain ⟨i, rfl⟩ := hx
    rcases i with (j | j) | (j | j)
    · have hneg : -hierBenfordPts (Sum.inl (Sum.inl j)) =
          hierBenfordPts (Sum.inr (Sum.inr j)) := by
        simp [hierBenfordPts]
      rw [hneg, hierarchicalBenfordDist, weightedPointDist_pmf_apply,
        weightedPointDist_pmf_apply]
      rfl
    · have hneg : -hierBenfordPts (Sum.inl (Sum.inr j)) =
          hierBenfordPts (Sum.inr (Sum.inl j)) := by
        simp [hierBenfordPts]
      rw [hneg, hierarchicalBenfordDist, weightedPointDist_pmf_apply,
        weightedPointDist_pmf_apply]
      rfl
    · have hneg : -hierBenfordPts (Sum.inr (Sum.inl j)) =
          hierBenfordPts (Sum.inl (Sum.inr j)) := by
        simp [hierBenfordPts]
      rw [hneg, hierarchicalBenfordDist, weightedPointDist_pmf_apply,
        weightedPointDist_pmf_apply]
      rfl
    · have hneg : -hierBenfordPts (Sum.inr (Sum.inr j)) =
          hierBenfordPts (Sum.inl (Sum.inl j)) := by
        simp [hierBenfordPts]
      rw [hneg, hierarchicalBenfordDist, weightedPointDist_pmf_apply,
        weightedPointDist_pmf_apply]
      rfl
  · have hnx : ∀ i, hierBenfordPts i ≠ x := fun i hi ↦ hx ⟨i, hi⟩
    have hnneg : ∀ i, hierBenfordPts i ≠ -x := fun i hi ↦ by
      rcases i with (j | j) | (j | j)
      · exact hx ⟨Sum.inr (Sum.inr j), by simp [hierBenfordPts] at hi ⊢; linarith⟩
      · exact hx ⟨Sum.inr (Sum.inl j), by simp [hierBenfordPts] at hi ⊢; linarith⟩
      · exact hx ⟨Sum.inl (Sum.inr j), by simp [hierBenfordPts] at hi ⊢; linarith⟩
      · exact hx ⟨Sum.inl (Sum.inl j), by simp [hierBenfordPts] at hi ⊢; linarith⟩
    rw [hierarchicalBenfordDist,
      weightedPointDist_pmf_of_not_mem_range _ _ _ _ _ hnneg,
      weightedPointDist_pmf_of_not_mem_range _ _ _ _ _ hnx]

/-- Vanishing of `hierarchicalBenfordDist` at $C = 0$. -/
theorem hierarchicalBenfordDist_pmf_zero : hierarchicalBenfordDist.pmf 0 = 0 := by
  rw [hierarchicalBenfordDist]
  refine weightedPointDist_pmf_of_not_mem_range _ _ _ _ _ fun i hi ↦ ?_
  rcases i with (j | j) | (j | j)
  · linarith [hierBenfordPts_inl_inl_lt j]
  · linarith [(hierBenfordPts_inl_inr_mem j).2]
  · linarith [(hierBenfordPts_inr_inl_mem j).1]
  · linarith [(hierBenfordPts_inr_inr_gt j).1]

/-- Every positive support point of `hierarchicalBenfordDist` lies strictly below $10$. -/
theorem hierarchicalBenfordDist_pos_support_lt_ten :
    ∀ x ∈ hierarchicalBenfordDist.support, 0 < x → x < 10 := by
  intro x hx hxpos
  change x ∈ pointSupport hierBenfordPts at hx
  rw [mem_pointSupport_iff] at hx
  obtain ⟨i, rfl⟩ := hx
  rcases i with (j | j) | (j | j)
  · linarith [hierBenfordPts_inl_inl_lt j]
  · linarith [(hierBenfordPts_inl_inr_mem j).2]
  · linarith [(hierBenfordPts_inr_inl_mem j).2]
  · exact (hierBenfordPts_inr_inr_gt j).2

/-- Step-1 right thresholds $1, 2, \dots, 8$ for `hierarchicalBenfordDist` on $[0, 10)$. -/
noncomputable def hierRightThresh0 (i : Fin 8) : ℝ :=
  (i.1 : ℝ) + 1

/-- Step-2 right thresholds $1/10, 2/10, \dots, 8/10$ for `hierarchicalBenfordDist` on $[0, 1)$. -/
noncomputable def hierRightThresh1 (i : Fin 8) : ℝ :=
  ((i.1 : ℝ) + 1) / 10

@[simp, grind =]
theorem hierRightThresh0_apply (i : Fin 8) : hierRightThresh0 i = (i.1 : ℝ) + 1 :=
  rfl

@[simp, grind =]
theorem hierRightThresh1_apply (i : Fin 8) : hierRightThresh1 i = ((i.1 : ℝ) + 1) / 10 :=
  rfl

private def hierGridScaled (k : Fin 10) : ℕ :=
  if k.1 = 9 then 20 else 2 * k.1

private lemma hierGridScaled_castSucc (j : Fin 9) :
    hierGridScaled j.castSucc = 2 * j.1 := by
  have hj9 : (j.castSucc : Fin 10).1 ≠ 9 := by simp; omega
  rw [hierGridScaled, ite_eq_right_iff.mpr fun h ↦ absurd h hj9, Fin.val_castSucc]

private lemma hierGridScaled_succ (j : Fin 9) :
    hierGridScaled j.succ = if j.1 = 8 then 20 else 2 * j.1 + 2 := by
  by_cases hj8 : j.1 = 8
  · have hj9 : (j.succ : Fin 10).1 = 9 := by simp [hj8]
    rw [hierGridScaled, ite_eq_left_iff.mpr fun h ↦ absurd hj9 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hj8 h]
  · have hj9 : (j.succ : Fin 10).1 ≠ 9 := by simp; omega
    rw [hierGridScaled, ite_eq_right_iff.mpr fun h ↦ absurd h hj9,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj8, Fin.val_succ]
    ring

private lemma nat_le_of_div_le {a b : ℕ} {c : ℝ} (hc : 0 < c)
    (h : (a : ℝ) / c ≤ (b : ℝ) / c) : a ≤ b :=
  Nat.cast_le.mp ((div_le_div_iff_of_pos_right hc).mp h)

private lemma nat_lt_of_div_lt {a b : ℕ} {c : ℝ} (hc : 0 < c)
    (h : (a : ℝ) / c < (b : ℝ) / c) : a < b :=
  Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hc).mp h)

private lemma hierGrid1_eq (k : Fin 10) :
    rightGridPoint 0 hierRightThresh0 10 k = (hierGridScaled k : ℝ) / 2 := by
  fin_cases k <;>
    simp [rightGridPoint_eq, hierRightThresh0, hierGridScaled] <;>
    norm_num

private lemma hierGrid2_eq (k : Fin 10) :
    rightGridPoint 0 hierRightThresh1 (hierRightThresh0 0) k =
      (hierGridScaled k : ℝ) / 20 := by
  fin_cases k <;>
    simp [rightGridPoint_eq, hierRightThresh0, hierRightThresh1, hierGridScaled] <;>
    norm_num

private lemma hier_nat_outer_right_iff (j : Fin 9) (i : Fin 8) :
    (hierGridScaled j.castSucc ≤ 2 * i.1 + 3 ∧
      2 * i.1 + 3 < hierGridScaled j.succ) ↔ i.1 + 1 = j.1 := by
  rw [hierGridScaled_castSucc, hierGridScaled_succ]
  split_ifs <;> omega

private lemma hier_nat_inner_right_iff (j i : Fin 9) :
    (hierGridScaled j.castSucc ≤ 2 * i.1 + 1 ∧
      2 * i.1 + 1 < hierGridScaled j.succ) ↔ i = j := by
  rw [Fin.ext_iff, hierGridScaled_castSucc, hierGridScaled_succ]
  split_ifs <;> omega

/-- Total outer right-window mass `hierarchicalBenfordDist.intervalProb 0 10 = 1 / 2`. -/
theorem hierarchicalBenfordDist_intervalProb_zero_ten :
    hierarchicalBenfordDist.intervalProb 0 10 = 1 / 2 := by
  rw [hierarchicalBenfordDist, weightedPointDist_intervalProb, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 :
      (∑ i : Fin 8,
        if (0 : ℝ) ≤ hierBenfordPts (Sum.inl (Sum.inl i)) ∧
            hierBenfordPts (Sum.inl (Sum.inl i)) < 10 then
          hierBenfordWeights (Sum.inl (Sum.inl i)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦
      absurd h.1 (not_le.mpr (by linarith [hierBenfordPts_inl_inl_lt i]))
  have h2 :
      (∑ i : Fin 9,
        if (0 : ℝ) ≤ hierBenfordPts (Sum.inl (Sum.inr i)) ∧
            hierBenfordPts (Sum.inl (Sum.inr i)) < 10 then
          hierBenfordWeights (Sum.inl (Sum.inr i)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦
      absurd h.1 (not_le.mpr (hierBenfordPts_inl_inr_mem i).2)
  have h3 :
      (∑ i : Fin 9,
        if (0 : ℝ) ≤ hierBenfordPts (Sum.inr (Sum.inl i)) ∧
            hierBenfordPts (Sum.inr (Sum.inl i)) < 10 then
          hierBenfordWeights (Sum.inr (Sum.inl i)) else 0) =
        benfordFirstDigit 0 / 2 := by
    have hterm : ∀ i : Fin 9,
        (if (0 : ℝ) ≤ hierBenfordPts (Sum.inr (Sum.inl i)) ∧
            hierBenfordPts (Sum.inr (Sum.inl i)) < 10 then
          hierBenfordWeights (Sum.inr (Sum.inl i)) else 0) =
          benfordFirstDigit 0 * benfordFirstDigit i / 2 := fun i ↦ by
      have hm := hierBenfordPts_inr_inl_mem i
      exact ite_eq_left_iff.mpr fun nh ↦ absurd ⟨hm.1.le, by linarith [hm.2]⟩ nh
    simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, sum_benfordFirstDigit, mul_one]
  have h4 :
      (∑ i : Fin 8,
        if (0 : ℝ) ≤ hierBenfordPts (Sum.inr (Sum.inr i)) ∧
            hierBenfordPts (Sum.inr (Sum.inr i)) < 10 then
          hierBenfordWeights (Sum.inr (Sum.inr i)) else 0) =
        (1 - benfordFirstDigit 0) / 2 := by
    have hterm : ∀ i : Fin 8,
        (if (0 : ℝ) ≤ hierBenfordPts (Sum.inr (Sum.inr i)) ∧
            hierBenfordPts (Sum.inr (Sum.inr i)) < 10 then
          hierBenfordWeights (Sum.inr (Sum.inr i)) else 0) =
          benfordFirstDigit i.succ / 2 := fun i ↦ by
      have hm := hierBenfordPts_inr_inr_gt i
      exact ite_eq_left_iff.mpr fun nh ↦ absurd ⟨by linarith [hm.1], hm.2⟩ nh
    simp_rw [hterm, ← Finset.sum_div, sum_fin8_benfordFirstDigit_succ]
  rw [h1, h2, h3, h4]
  ring

/-- Inner right-window mass `hierarchicalBenfordDist.intervalProb 0 1 = benfordFirstDigit 0 / 2`. -/
theorem hierarchicalBenfordDist_intervalProb_zero_one :
    hierarchicalBenfordDist.intervalProb 0 1 = benfordFirstDigit 0 / 2 := by
  rw [hierarchicalBenfordDist, weightedPointDist_intervalProb, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 :
      (∑ i : Fin 8,
        if (0 : ℝ) ≤ hierBenfordPts (Sum.inl (Sum.inl i)) ∧
            hierBenfordPts (Sum.inl (Sum.inl i)) < 1 then
          hierBenfordWeights (Sum.inl (Sum.inl i)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦
      absurd h.1 (not_le.mpr (by linarith [hierBenfordPts_inl_inl_lt i]))
  have h2 :
      (∑ i : Fin 9,
        if (0 : ℝ) ≤ hierBenfordPts (Sum.inl (Sum.inr i)) ∧
            hierBenfordPts (Sum.inl (Sum.inr i)) < 1 then
          hierBenfordWeights (Sum.inl (Sum.inr i)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦
      absurd h.1 (not_le.mpr (hierBenfordPts_inl_inr_mem i).2)
  have h3 :
      (∑ i : Fin 9,
        if (0 : ℝ) ≤ hierBenfordPts (Sum.inr (Sum.inl i)) ∧
            hierBenfordPts (Sum.inr (Sum.inl i)) < 1 then
          hierBenfordWeights (Sum.inr (Sum.inl i)) else 0) =
        benfordFirstDigit 0 / 2 := by
    have hterm : ∀ i : Fin 9,
        (if (0 : ℝ) ≤ hierBenfordPts (Sum.inr (Sum.inl i)) ∧
            hierBenfordPts (Sum.inr (Sum.inl i)) < 1 then
          hierBenfordWeights (Sum.inr (Sum.inl i)) else 0) =
          benfordFirstDigit 0 * benfordFirstDigit i / 2 := fun i ↦ by
      have hm := hierBenfordPts_inr_inl_mem i
      exact ite_eq_left_iff.mpr fun nh ↦ absurd ⟨hm.1.le, hm.2⟩ nh
    simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, sum_benfordFirstDigit, mul_one]
  have h4 :
      (∑ i : Fin 8,
        if (0 : ℝ) ≤ hierBenfordPts (Sum.inr (Sum.inr i)) ∧
            hierBenfordPts (Sum.inr (Sum.inr i)) < 1 then
          hierBenfordWeights (Sum.inr (Sum.inr i)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr (hierBenfordPts_inr_inr_gt i).1.le)
  rw [h1, h2, h3, h4]
  ring

private lemma hierRightThresh0_rightBenford :
    IsRightBenfordThresholds hierarchicalBenfordDist 0 10 hierRightThresh0 := by
  rw [isRightBenfordThresholds_iff]
  refine ⟨strictMono_rightGridPoint_iff.mpr ⟨?_, ?_, ?_⟩, fun j ↦ ?_⟩
  · simp only [hierRightThresh0]
    norm_num
  · intro a b hab
    simp only [hierRightThresh0]
    exact add_lt_add_left (Nat.cast_lt.mpr hab) 1
  · simp only [hierRightThresh0]
    norm_num
  · rw [hierarchicalBenfordDist_intervalProb_zero_ten, hierarchicalBenfordDist,
      weightedPointDist_intervalProb, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have hlo_nn : (0 : ℝ) ≤ rightGridPoint 0 hierRightThresh0 10 j.castSucc := by
      rw [hierGrid1_eq]
      positivity
    have h1 :
        (∑ i : Fin 8,
          if rightGridPoint 0 hierRightThresh0 10 j.castSucc ≤
              hierBenfordPts (Sum.inl (Sum.inl i)) ∧
            hierBenfordPts (Sum.inl (Sum.inl i)) <
              rightGridPoint 0 hierRightThresh0 10 j.succ then
            hierBenfordWeights (Sum.inl (Sum.inl i)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦
        absurd (hlo_nn.trans h.1) (not_le.mpr (by linarith [hierBenfordPts_inl_inl_lt i]))
    have h2 :
        (∑ i : Fin 9,
          if rightGridPoint 0 hierRightThresh0 10 j.castSucc ≤
              hierBenfordPts (Sum.inl (Sum.inr i)) ∧
            hierBenfordPts (Sum.inl (Sum.inr i)) <
              rightGridPoint 0 hierRightThresh0 10 j.succ then
            hierBenfordWeights (Sum.inl (Sum.inr i)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦
        absurd (hlo_nn.trans h.1) (not_le.mpr (hierBenfordPts_inl_inr_mem i).2)
    have h3 :
        (∑ i : Fin 9,
          if rightGridPoint 0 hierRightThresh0 10 j.castSucc ≤
              hierBenfordPts (Sum.inr (Sum.inl i)) ∧
            hierBenfordPts (Sum.inr (Sum.inl i)) <
              rightGridPoint 0 hierRightThresh0 10 j.succ then
            hierBenfordWeights (Sum.inr (Sum.inl i)) else 0) =
          if j.1 = 0 then benfordFirstDigit 0 / 2 else 0 := by
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = 0 := Fin.ext hj0
        subst hj_eq
        have hcast0 : rightGridPoint 0 hierRightThresh0 10 (0 : Fin 9).castSucc = 0 := by
          rw [hierGrid1_eq]
          simp [hierGridScaled]
        have hsucc0 : rightGridPoint 0 hierRightThresh0 10 (0 : Fin 9).succ = 1 := by
          rw [hierGrid1_eq]
          norm_num [hierGridScaled]
        rw [hcast0, hsucc0]
        simp only [Fin.val_zero, ↓reduceIte]
        have hterm : ∀ i : Fin 9,
            (if (0 : ℝ) ≤ hierBenfordPts (Sum.inr (Sum.inl i)) ∧
                hierBenfordPts (Sum.inr (Sum.inl i)) < 1 then
              hierBenfordWeights (Sum.inr (Sum.inl i)) else 0) =
              benfordFirstDigit 0 * benfordFirstDigit i / 2 := fun i ↦ by
          have hm := hierBenfordPts_inr_inl_mem i
          exact ite_eq_left_iff.mpr fun nh ↦ absurd ⟨hm.1.le, hm.2⟩ nh
        simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, sum_benfordFirstDigit, mul_one]
      · simp only [hj0, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hcast_ge : (1 : ℝ) ≤ rightGridPoint 0 hierRightThresh0 10 j.castSucc := by
          rw [hierGrid1_eq, hierGridScaled_castSucc]
          have hj1 : (2 : ℝ) ≤ ((2 * j.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * j.1)
          linarith
        exact ite_eq_right_iff.mpr fun h ↦
          absurd (hcast_ge.trans h.1) (not_le.mpr (hierBenfordPts_inr_inl_mem i).2)
    have h4 :
        (∑ i : Fin 8,
          if rightGridPoint 0 hierRightThresh0 10 j.castSucc ≤
              hierBenfordPts (Sum.inr (Sum.inr i)) ∧
            hierBenfordPts (Sum.inr (Sum.inr i)) <
              rightGridPoint 0 hierRightThresh0 10 j.succ then
            hierBenfordWeights (Sum.inr (Sum.inr i)) else 0) =
          if j.1 = 0 then 0 else benfordFirstDigit j / 2 := by
      simp_rw [hierGrid1_eq]
      have hpts : ∀ i : Fin 8,
          hierBenfordPts (Sum.inr (Sum.inr i)) = ((2 * i.1 + 3 : ℕ) : ℝ) / 2 := fun i ↦ by
        simp only [hierBenfordPts]
        push_cast
        ring
      simp_rw [hpts]
      have hP : ∀ i : Fin 8,
          (((hierGridScaled j.castSucc : ℕ) : ℝ) / 2 ≤ ((2 * i.1 + 3 : ℕ) : ℝ) / 2 ∧
            ((2 * i.1 + 3 : ℕ) : ℝ) / 2 < ((hierGridScaled j.succ : ℕ) : ℝ) / 2) ↔
            i.1 + 1 = j.1 := fun i ↦ by
        rw [← hier_nat_outer_right_iff j i]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨nat_le_of_div_le (by norm_num) h1, nat_lt_of_div_lt (by norm_num) h2⟩
        · rintro ⟨h1, h2⟩
          have h1' : ((hierGridScaled j.castSucc : ℕ) : ℝ) ≤ ((2 * i.1 + 3 : ℕ) : ℝ) :=
            Nat.cast_le.mpr h1
          have h2' : ((2 * i.1 + 3 : ℕ) : ℝ) < ((hierGridScaled j.succ : ℕ) : ℝ) :=
            Nat.cast_lt.mpr h2
          exact ⟨by linarith, by linarith⟩
      simp_rw [hP]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      · simp only [hj0, ↓reduceIte]
        let i₀ : Fin 8 := ⟨j.1 - 1, by have := Fin.is_le j; omega⟩
        rw [Fintype.sum_eq_single i₀ fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simp [i₀]; omega)) hi]
        have hi0 : i₀.1 + 1 = j.1 := by simp [i₀]; omega
        rw [ite_eq_left_iff.mpr fun nh ↦ absurd hi0 nh]
        have hisucc : i₀.succ = j := Fin.ext hi0
        simp [hierBenfordWeights, hisucc]
    rw [h1, h2, h3, h4]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      simp
      ring
    · simp [hj0]
      ring

private lemma hierRightThresh0_noatom (k : Fin 10) :
    hierarchicalBenfordDist.pmf (rightGridPoint 0 hierRightThresh0 10 k) = 0 := by
  rw [hierarchicalBenfordDist]
  refine weightedPointDist_pmf_of_not_mem_range _ _ _ _ _ fun i hi ↦ ?_
  rw [hierGrid1_eq] at hi
  rcases i with (j | j) | (j | j)
  · have hnn : (0 : ℝ) ≤ (hierGridScaled k : ℝ) := Nat.cast_nonneg _
    linarith [hierBenfordPts_inl_inl_lt j]
  · have hnn : (0 : ℝ) ≤ (hierGridScaled k : ℝ) := Nat.cast_nonneg _
    linarith [(hierBenfordPts_inl_inr_mem j).2]
  · have hm := hierBenfordPts_inr_inl_mem j
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      simp [hierGridScaled] at hi
      linarith [hm.1]
    · have hk_ge : 2 ≤ hierGridScaled k := by
        by_cases hk9 : k.1 = 9
        · simp [hierGridScaled, hk9]
        · simp [hierGridScaled, hk9]
          omega
      have hk_r : (2 : ℝ) ≤ (hierGridScaled k : ℝ) := Nat.cast_le.mpr hk_ge
      linarith [hm.2]
  · simp only [hierBenfordPts] at hi
    have h2 : ((hierGridScaled k : ℕ) : ℝ) = ((2 * j.1 + 3 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : hierGridScaled k = 2 * j.1 + 3 := Nat.cast_injective h2
    by_cases hk9 : k.1 = 9
    · simp [hierGridScaled, hk9] at hnat
      omega
    · simp [hierGridScaled, hk9] at hnat
      omega

private lemma hierRightThresh1_rightBenford :
    IsRightBenfordThresholds hierarchicalBenfordDist 0 (hierRightThresh0 0) hierRightThresh1 := by
  rw [isRightBenfordThresholds_iff]
  refine ⟨strictMono_rightGridPoint_iff.mpr ⟨?_, ?_, ?_⟩, fun j ↦ ?_⟩
  · simp only [hierRightThresh1]
    norm_num
  · intro a b hab
    simp only [hierRightThresh1]
    have hab' : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
    linarith
  · simp only [hierRightThresh0, hierRightThresh1]
    norm_num
  · have hwin0 : hierRightThresh0 0 = 1 := by
      simp [hierRightThresh0]
    rw [hwin0, hierarchicalBenfordDist_intervalProb_zero_one, hierarchicalBenfordDist,
      weightedPointDist_intervalProb, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have hlo_nn : (0 : ℝ) ≤ rightGridPoint 0 hierRightThresh1 1 j.castSucc := by
      rw [← hwin0, hierGrid2_eq]
      positivity
    have h1 :
        (∑ i : Fin 8,
          if rightGridPoint 0 hierRightThresh1 1 j.castSucc ≤
              hierBenfordPts (Sum.inl (Sum.inl i)) ∧
            hierBenfordPts (Sum.inl (Sum.inl i)) <
              rightGridPoint 0 hierRightThresh1 1 j.succ then
            hierBenfordWeights (Sum.inl (Sum.inl i)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦
        absurd (hlo_nn.trans h.1) (not_le.mpr (by linarith [hierBenfordPts_inl_inl_lt i]))
    have h2 :
        (∑ i : Fin 9,
          if rightGridPoint 0 hierRightThresh1 1 j.castSucc ≤
              hierBenfordPts (Sum.inl (Sum.inr i)) ∧
            hierBenfordPts (Sum.inl (Sum.inr i)) <
              rightGridPoint 0 hierRightThresh1 1 j.succ then
            hierBenfordWeights (Sum.inl (Sum.inr i)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦
        absurd (hlo_nn.trans h.1) (not_le.mpr (hierBenfordPts_inl_inr_mem i).2)
    have h4 :
        (∑ i : Fin 8,
          if rightGridPoint 0 hierRightThresh1 1 j.castSucc ≤
              hierBenfordPts (Sum.inr (Sum.inr i)) ∧
            hierBenfordPts (Sum.inr (Sum.inr i)) <
              rightGridPoint 0 hierRightThresh1 1 j.succ then
            hierBenfordWeights (Sum.inr (Sum.inr i)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hhi_le : rightGridPoint 0 hierRightThresh1 1 j.succ ≤ 1 := by
        rw [← hwin0, hierGrid2_eq, hierGridScaled_succ]
        have hsc : (if j.1 = 8 then 20 else 2 * j.1 + 2) ≤ 20 := by
          have hj8 : j.1 ≤ 8 := Fin.is_le j
          split_ifs <;> omega
        have hsc' : ((if j.1 = 8 then 20 else 2 * j.1 + 2 : ℕ) : ℝ) ≤ 20 :=
          Nat.cast_le.mpr hsc
        linarith
      exact ite_eq_right_iff.mpr fun h ↦
        absurd (h.2.trans_le hhi_le) (not_lt.mpr (hierBenfordPts_inr_inr_gt i).1.le)
    have h3 :
        (∑ i : Fin 9,
          if rightGridPoint 0 hierRightThresh1 1 j.castSucc ≤
              hierBenfordPts (Sum.inr (Sum.inl i)) ∧
            hierBenfordPts (Sum.inr (Sum.inl i)) <
              rightGridPoint 0 hierRightThresh1 1 j.succ then
            hierBenfordWeights (Sum.inr (Sum.inl i)) else 0) =
          benfordFirstDigit 0 * benfordFirstDigit j / 2 := by
      rw [← hwin0]
      simp_rw [hierGrid2_eq]
      have hpts : ∀ i : Fin 9,
          hierBenfordPts (Sum.inr (Sum.inl i)) = ((2 * i.1 + 1 : ℕ) : ℝ) / 20 := fun i ↦ by
        simp only [hierBenfordPts]
        push_cast
        ring
      simp_rw [hpts]
      have hP : ∀ i : Fin 9,
          (((hierGridScaled j.castSucc : ℕ) : ℝ) / 20 ≤ ((2 * i.1 + 1 : ℕ) : ℝ) / 20 ∧
            ((2 * i.1 + 1 : ℕ) : ℝ) / 20 < ((hierGridScaled j.succ : ℕ) : ℝ) / 20) ↔
            i = j := fun i ↦ by
        rw [← hier_nat_inner_right_iff j i]
        constructor
        · rintro ⟨hlo, hhi⟩
          exact ⟨nat_le_of_div_le (by norm_num) hlo, nat_lt_of_div_lt (by norm_num) hhi⟩
        · rintro ⟨hlo, hhi⟩
          have hlo' : ((hierGridScaled j.castSucc : ℕ) : ℝ) ≤ ((2 * i.1 + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr hlo
          have hhi' : ((2 * i.1 + 1 : ℕ) : ℝ) < ((hierGridScaled j.succ : ℕ) : ℝ) :=
            Nat.cast_lt.mpr hhi
          exact ⟨by linarith, by linarith⟩
      simp_rw [hP]
      rw [Fintype.sum_eq_single j fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      rw [ite_eq_left_iff.mpr fun nh ↦ absurd rfl nh]
      rfl
    rw [h1, h2, h3, h4]
    ring

private lemma hierRightThresh1_noatom (k : Fin 10) :
    hierarchicalBenfordDist.pmf
      (rightGridPoint 0 hierRightThresh1 (hierRightThresh0 0) k) = 0 := by
  rw [hierarchicalBenfordDist]
  refine weightedPointDist_pmf_of_not_mem_range _ _ _ _ _ fun i hi ↦ ?_
  rw [hierGrid2_eq] at hi
  rcases i with (j | j) | (j | j)
  · have hnn : (0 : ℝ) ≤ (hierGridScaled k : ℝ) := Nat.cast_nonneg _
    linarith [hierBenfordPts_inl_inl_lt j]
  · have hnn : (0 : ℝ) ≤ (hierGridScaled k : ℝ) := Nat.cast_nonneg _
    linarith [(hierBenfordPts_inl_inr_mem j).2]
  · simp only [hierBenfordPts] at hi
    have h2 : ((hierGridScaled k : ℕ) : ℝ) = ((2 * j.1 + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat : hierGridScaled k = 2 * j.1 + 1 := Nat.cast_injective h2
    by_cases hk9 : k.1 = 9
    · simp [hierGridScaled, hk9] at hnat
      omega
    · simp [hierGridScaled, hk9] at hnat
      omega
  · have hk_le : hierGridScaled k ≤ 20 := by
      have hk9' : k.1 ≤ 9 := Nat.lt_succ_iff.mp k.isLt
      by_cases hk9 : k.1 = 9
      · simp [hierGridScaled, hk9]
      · simp [hierGridScaled, hk9]
        omega
    have hk_r : (hierGridScaled k : ℝ) ≤ 20 := Nat.cast_le.mpr hk_le
    linarith [(hierBenfordPts_inr_inr_gt j).1]

/-- Concrete $N = 2$ `BenfordBandwidthHierarchy` witness on the two-level self-similar
$34$-point distribution `hierarchicalBenfordDist` around $C = 0$ with outer window $[-10, 10)$,
Step-1 thresholds $\pm 1, \dots, \pm 8$, and Step-2 thresholds $\pm 1/10, \dots, \pm 8/10$ on the
shrunk window $[-1, 1)$. -/
noncomputable def hierarchicalBenfordHierarchy2 :
    BenfordBandwidthHierarchy hierarchicalBenfordDist 0 (-10) 10 2 where
  leftThresh := fun k ↦
    if k.1 = 0 then fun i ↦ -hierRightThresh0 i else fun i ↦ -hierRightThresh1 i
  rightThresh := fun k ↦
    if k.1 = 0 then hierRightThresh0 else hierRightThresh1
  left_zero := fun _ ↦ by
    have hrefl := isLeftBenfordThresholds_reflect_of_isRight
      isSymmetricAt_zero_hierarchicalBenfordDist hierRightThresh0_noatom
      hierRightThresh0_rightBenford
    have hwin : (2 : ℝ) * 0 - 10 = -10 := by ring
    have hfn :
        (fun i : Fin 8 ↦ (2 : ℝ) * 0 - hierRightThresh0 i) =
          fun i ↦ -hierRightThresh0 i := by
      ext i
      ring
    rw [hwin, hfn] at hrefl
    simpa using hrefl
  right_zero := fun _ ↦ by
    simpa using hierRightThresh0_rightBenford
  left_succ := fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0
    have hrefl := isLeftBenfordThresholds_reflect_of_isRight
      isSymmetricAt_zero_hierarchicalBenfordDist hierRightThresh1_noatom
      hierRightThresh1_rightBenford
    have hwin : (2 : ℝ) * 0 - hierRightThresh0 0 = -hierRightThresh0 0 := by ring
    have hfn :
        (fun i : Fin 8 ↦ (2 : ℝ) * 0 - hierRightThresh1 i) =
          fun i ↦ -hierRightThresh1 i := by
      ext i
      ring
    rw [hwin, hfn] at hrefl
    simpa using hrefl
  right_succ := fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using hierRightThresh1_rightBenford

/-- Full $2$-step hierarchy diagnostic on `hierarchicalBenfordHierarchy2`:
- Step 1 active window $[-10, 10)$ shrinks to Step 2 active window $[-1, 1)$,
- Step 2 window mass decays by $B_1$: $\gamma_2^{(\pm)} = \frac{1}{2} B_1$,
- Both iterates $k \in \{0, 1\}$ have zero left/right MAD and `optimalBandwidthIndex` selects
  `some 2` for every acceptance threshold $\alpha > 0$. -/
theorem hierarchicalBenfordHierarchy2_diagnostic :
    hierarchicalBenfordHierarchy2.rightWindow 0 = 10 ∧
      hierarchicalBenfordHierarchy2.rightWindow 1 = 1 ∧
      hierarchicalBenfordHierarchy2.leftWindow 0 = -10 ∧
      hierarchicalBenfordHierarchy2.leftWindow 1 = -1 ∧
      hierarchicalBenfordDist.intervalProb 0 (hierarchicalBenfordHierarchy2.rightWindow 1) =
        (1 / 2) * benfordFirstDigit 0 ∧
      hierarchicalBenfordDist.intervalProb (hierarchicalBenfordHierarchy2.leftWindow 1) 0 =
        (1 / 2) * benfordFirstDigit 0 ∧
      ∀ α : ℝ, 0 < α →
        (∀ k : Fin 2,
          benfordMAD (leftSideBinShares hierarchicalBenfordDist
            (hierarchicalBenfordHierarchy2.leftWindow k) 0
            (hierarchicalBenfordHierarchy2.leftThresh k)) = 0 ∧
          benfordMAD (rightSideBinShares hierarchicalBenfordDist 0
            (hierarchicalBenfordHierarchy2.rightWindow k)
            (hierarchicalBenfordHierarchy2.rightThresh k)) = 0) ∧
          optimalBandwidthIndex 2 hierarchicalBenfordHierarchy2.stepMadMinus
            hierarchicalBenfordHierarchy2.stepMadPlus α = some 2 := by
  have hr0 : hierarchicalBenfordHierarchy2.rightWindow 0 = 10 := rfl
  have hr1 : hierarchicalBenfordHierarchy2.rightWindow 1 = 1 := by
    simpa [hierarchicalBenfordHierarchy2, hierRightThresh0] using
      BenfordBandwidthHierarchy.rightWindow_succ hierarchicalBenfordHierarchy2 0 (by omega)
  have hl0 : hierarchicalBenfordHierarchy2.leftWindow 0 = -10 := rfl
  have hl1 : hierarchicalBenfordHierarchy2.leftWindow 1 = -1 := by
    simpa [hierarchicalBenfordHierarchy2, hierRightThresh0] using
      BenfordBandwidthHierarchy.leftWindow_succ hierarchicalBenfordHierarchy2 0 (by omega)
  have hR_pos : 0 < hierarchicalBenfordDist.intervalProb 0 10 := by
    rw [hierarchicalBenfordDist_intervalProb_zero_ten]
    norm_num
  have hL_pos : 0 < hierarchicalBenfordDist.intervalProb (-10) 0 := by
    have hrefl := hierarchicalBenfordDist.intervalProb_reflect
      isSymmetricAt_zero_hierarchicalBenfordDist (by norm_num : (0 : ℝ) ≤ 10)
      (by simpa using hierRightThresh0_noatom 0)
      (by simpa using hierRightThresh0_noatom 9)
    rw [show (2 : ℝ) * 0 - 10 = -10 by ring, show (2 : ℝ) * 0 - 0 = 0 by ring] at hrefl
    exact hrefl ▸ hR_pos
  have hL_half : hierarchicalBenfordDist.intervalProb (-10) 0 = 1 / 2 := by
    have hrefl := hierarchicalBenfordDist.intervalProb_reflect
      isSymmetricAt_zero_hierarchicalBenfordDist (by norm_num : (0 : ℝ) ≤ 10)
      (by simpa using hierRightThresh0_noatom 0)
      (by simpa using hierRightThresh0_noatom 9)
    rw [show (2 : ℝ) * 0 - 10 = -10 by ring, show (2 : ℝ) * 0 - 0 = 0 by ring] at hrefl
    exact hrefl.trans hierarchicalBenfordDist_intervalProb_zero_ten
  have hdecayR :
      hierarchicalBenfordDist.intervalProb 0 (hierarchicalBenfordHierarchy2.rightWindow 1) =
        (1 / 2) * benfordFirstDigit 0 := by
    rw [hierarchicalBenfordHierarchy2.rightWindow_mass_eq_pow 1,
      hierarchicalBenfordDist_intervalProb_zero_ten, Fin.val_one, pow_one]
  have hdecayL :
      hierarchicalBenfordDist.intervalProb (hierarchicalBenfordHierarchy2.leftWindow 1) 0 =
        (1 / 2) * benfordFirstDigit 0 := by
    rw [hierarchicalBenfordHierarchy2.leftWindow_mass_eq_pow 1, hL_half, Fin.val_one, pow_one]
  refine ⟨hr0, hr1, hl0, hl1, hdecayR, hdecayL, fun α hα ↦ ?_⟩
  exact optimalBandwidthIndex_eq_of_hierarchy hierarchicalBenfordHierarchy2
    (by norm_num) hL_pos hR_pos hα

end HierarchicalModels

end Papers.arxiv_2607_13564
