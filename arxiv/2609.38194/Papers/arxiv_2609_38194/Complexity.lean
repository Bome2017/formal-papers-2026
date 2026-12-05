module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenxuanyin Zou, Jiayang Ren, Qiangqiang
   Mao, Jing Liu, Marcus Lai, Yankai Cao, "A Moving-Horizon Approximate Branch-and-Reduce Method
   for Deep Classification Trees", arXiv:2609.38194 (v1), https://arxiv.org/abs/2609.38194.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2609_38194.BranchAndReduce
public import Papers.arxiv_2609_38194.MovingHorizon

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity Analysis of `CART`, `BR`, `ABR`, and `MHABR`

This module formalizes the worst-case computational complexity bounds under repeated per-node
feature sorting for greedy misclassification `CART`, exact Branch-and-Reduce (`BR`), approximate
Branch-and-Reduce (`ABR`), and moving-horizon approximate Branch-and-Reduce (`MHABR`), together
with their `Asymptotics.IsBigO` consequences.

## Main declarations
- `Papers.arxiv_2609_38194.nLogCost`, `Papers.arxiv_2609_38194.sum_nLogCost_le`,
  `Papers.arxiv_2609_38194.nLogCost_child_add_le`,
  `Papers.arxiv_2609_38194.sum_nLogCost_reachedSamples_le`: partition logarithmic cost
  inequality $\sum_j n_j \log n_j \le n \log n$ and tree/child specializations.
- `Papers.arxiv_2609_38194.HasRepeatedSortBound`,
  `Papers.arxiv_2609_38194.canonicalSortWork`,
  `Papers.arxiv_2609_38194.canonicalSortWork_hasRepeatedSortBound`: repeated-sorting + sweep
  node-work model and canonical sort-and-sweep inhabitant.
- `Papers.arxiv_2609_38194.cartWork`, `Papers.arxiv_2609_38194.cartWork_le`,
  `Papers.arxiv_2609_38194.cartWork_isBigO`: `CART` work model and $\mathcal{O}(pnd \log n)$.
- `Papers.arxiv_2609_38194.allCandidateSplits`,
  `Papers.arxiv_2609_38194.exactBrRootSplits`, `Papers.arxiv_2609_38194.brWork`,
  `Papers.arxiv_2609_38194.brWork_le_geom`, `Papers.arxiv_2609_38194.brWork_le`,
  `Papers.arxiv_2609_38194.brWork_le_of_two_le`, `Papers.arxiv_2609_38194.brWork_coarse_le`,
  `Papers.arxiv_2609_38194.brWork_isBigO_of_two_le`,
  `Papers.arxiv_2609_38194.brWork_isBigO_fixed_depth`,
  `Papers.arxiv_2609_38194.brWork_coarse_isBigO_fixed_depth`: candidate traces, `BR` work, and
  $\mathcal{O}(pn\log n\,\tilde{n}^{d-1})$ / $\mathcal{O}((pn)^d \log n)$ bounds.
- `Papers.arxiv_2609_38194.abrWork`, `Papers.arxiv_2609_38194.abrWork_le`: single-call `ABR`
  work model and $\mathcal{O}(\tilde{n}pn(d_{\mathrm{sub}} - 1)\log n)$ bound.
- `Papers.arxiv_2609_38194.mhabrStateBefore`, `Papers.arxiv_2609_38194.mhabrTreeBefore`,
  `Papers.arxiv_2609_38194.mhabrReachedSamples`,
  `Papers.arxiv_2609_38194.disjoint_mhabrReachedSamples_of_mem_levelBranchNodes`,
  `Papers.arxiv_2609_38194.sum_nLogCost_mhabrReachedSamples_le`,
  `Papers.arxiv_2609_38194.mhabrWork`, `Papers.arxiv_2609_38194.mhabrWork_le`,
  `Papers.arxiv_2609_38194.mhabrWork_coarse_le`, `Papers.arxiv_2609_38194.mhabrWork_isBigO`,
  `Papers.arxiv_2609_38194.mhabrWork_coarse_isBigO`: `MHABR` level-disjointness and complexity.

## Source correspondence
Corresponds to `arXiv:2609.38194v1` (`main.tex`, lines 892–1017):
- `\label{cost_ineq}` (`main.tex:911-915`): `nLogCost`, `sum_nLogCost_le`,
  `nLogCost_child_add_le`, `sum_nLogCost_reachedSamples_le`.
- `\label{ABR_cost}` (`main.tex:978-993`): `abrWork`, `abrWork_le`.
- `\label{complexity}` (`main.tex:892-905, 917-1017`): `HasRepeatedSortBound`,
  `canonicalSortWork`, `canonicalSortWork_hasRepeatedSortBound`, `cartWork`, `cartWork_le`,
  `brWork`, `allCandidateSplits`, `exactBrRootSplits`, `brWork_le_geom`, `brWork_le`,
  `brWork_le_of_two_le`, `brWork_coarse_le`, `mhabrReachedSamples`,
  `disjoint_mhabrReachedSamples_of_mem_levelBranchNodes`, `sum_nLogCost_mhabrReachedSamples_le`,
  `mhabrWork`, `mhabrWork_le`, `mhabrWork_coarse_le`, `cartWork_isBigO`,
  `brWork_isBigO_of_two_le`, `brWork_isBigO_fixed_depth`, `brWork_coarse_isBigO_fixed_depth`,
  `mhabrWork_isBigO`, `mhabrWork_coarse_isBigO`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_38194

open BinaryDecisionTree

/-! ### Disjoint Partition Logarithmic Cost Inequality -/

section PartitionLogCost

/-- Guarded $m \log m$ sorting factor vanishing on terminal sample counts $m \le 1$. -/
noncomputable def nLogCost (m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else (m : ℝ) * Real.log (m : ℝ)

lemma nLogCost_def (m : ℕ) :
    nLogCost m = if m ≤ 1 then 0 else (m : ℝ) * Real.log (m : ℝ) := by rfl

@[simp] lemma nLogCost_zero : nLogCost 0 = 0 := by simp [nLogCost_def]

@[simp] lemma nLogCost_one : nLogCost 1 = 0 := by simp [nLogCost_def]

lemma nLogCost_of_le_one {m : ℕ} (hm : m ≤ 1) : nLogCost m = 0 := by
  simp [nLogCost_def, hm]

lemma nLogCost_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    nLogCost m = (m : ℝ) * Real.log (m : ℝ) := by
  simp only [nLogCost_def, show ¬ (m ≤ 1) by omega, ↓reduceIte]

lemma nLogCost_nonneg (m : ℕ) : 0 ≤ nLogCost m := by
  by_cases hm : m ≤ 1
  · rw [nLogCost_of_le_one hm]
  · rw [nLogCost_of_two_le (by omega)]
    exact mul_nonneg (Nat.cast_nonneg m) (Real.log_natCast_nonneg m)

lemma nLogCost_pos {m : ℕ} (hm : 2 ≤ m) : 0 < nLogCost m := by
  rw [nLogCost_of_two_le hm]
  exact mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))

/-- Monotonicity of `nLogCost` on `ℕ`. -/
lemma nLogCost_mono : Monotone nLogCost := by
  intro m₁ m₂ hle
  by_cases h₁ : m₁ ≤ 1
  · rw [nLogCost_of_le_one h₁]; exact nLogCost_nonneg m₂
  · have hm₁ : 2 ≤ m₁ := by omega
    rw [nLogCost_of_two_le hm₁, nLogCost_of_two_le (hm₁.trans hle)]
    exact mul_le_mul (Nat.cast_le.mpr hle)
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr hle))
      (Real.log_natCast_nonneg m₁) (Nat.cast_nonneg m₂)

/-- Partition logarithmic cost inequality: if $\sum_{j \in s} m_j \le n$, then
$\sum_{j \in s} \mathrm{nLogCost}(m_j) \le \mathrm{nLogCost}(n)$. -/
theorem sum_nLogCost_le {ι : Type*} (s : Finset ι) (m : ι → ℕ) {n : ℕ}
    (hsum : ∑ j ∈ s, m j ≤ n) : ∑ j ∈ s, nLogCost (m j) ≤ nLogCost n := by
  by_cases hn : n ≤ 1
  · have h0 : ∀ j ∈ s, nLogCost (m j) = 0 := fun j hj ↦ nLogCost_of_le_one
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj).trans hsum |>.trans hn)
    rw [Finset.sum_eq_zero h0, nLogCost_of_le_one hn]
  · have hn2 : 2 ≤ n := by omega
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hterm : ∀ j ∈ s, nLogCost (m j) ≤ (m j : ℝ) * Real.log (n : ℝ) := fun j hj ↦ by
      by_cases hm : m j ≤ 1
      · rw [nLogCost_of_le_one hm]; positivity
      · have hle : m j ≤ n :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj).trans hsum
        have hm0 : 0 < (m j : ℝ) := by exact_mod_cast (by omega : 0 < m j)
        rw [nLogCost_of_two_le (by omega)]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log hm0 (Nat.cast_le.mpr hle)) (Nat.cast_nonneg _)
    calc ∑ j ∈ s, nLogCost (m j)
        ≤ ∑ j ∈ s, (m j : ℝ) * Real.log (n : ℝ) := Finset.sum_le_sum hterm
      _ = ((∑ j ∈ s, m j : ℕ) : ℝ) * Real.log (n : ℝ) := by rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (n : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum) hlogn
      _ = nLogCost n := (nLogCost_of_two_le hn2).symm

/-- Child-split specialization of `sum_nLogCost_le` for `leftChildSamples` and
`rightChildSamples`. -/
theorem nLogCost_child_add_le {n p : ℕ} {Y : Type*} (D : Dataset n p Y) (I : Finset (Fin n))
    (a : Fin p) (k : ℕ) :
    nLogCost (leftChildSamples D I a k).card + nLogCost (rightChildSamples D I a k).card ≤
      nLogCost I.card := by
  have hu := Finset.card_union_of_disjoint (disjoint_leftChildSamples_rightChildSamples D I a k)
  rw [leftChildSamples_union_rightChildSamples] at hu
  let m : Bool → ℕ := fun b ↦
    if b then (leftChildSamples D I a k).card else (rightChildSamples D I a k).card
  have hs : ∑ b ∈ (Finset.univ : Finset Bool), m b ≤ I.card := by
    simp only [Fintype.sum_bool, m, ↓reduceIte, Bool.false_eq_true]; omega
  simpa [Fintype.sum_bool, m] using sum_nLogCost_le Finset.univ m hs

/-- Level-node specialization of `sum_nLogCost_le` across `levelBranchNodes ℓ` for tree `T`. -/
theorem sum_nLogCost_reachedSamples_le {n p : ℕ} {Y : Type*} (D : Dataset n p Y)
    (I : Finset (Fin n)) (T : AxisAlignedTree (Fin p) ℝ Y) (ℓ : ℕ) :
    ∑ u ∈ levelBranchNodes ℓ, nLogCost (reachedSamples D I T u).card ≤ nLogCost I.card := by
  refine sum_nLogCost_le (levelBranchNodes ℓ) (fun u ↦ (reachedSamples D I T u).card) ?_
  have hd : (levelBranchNodes ℓ : Set ℕ).PairwiseDisjoint (reachedSamples D I T) :=
    fun u₁ hu₁ u₂ hu₂ hne ↦ disjoint_reachedSamples_of_mem_levelBranchNodes D I T hu₁ hu₂ hne
  rw [← Finset.card_biUnion hd, biUnion_reachedSamples_levelBranchNodes]

end PartitionLogCost

/-! ### Repeated-Sorting Work Model and Canonical Inhabitant -/

section RepeatedSortModel

/-- Repeated-sorting and candidate-sweep node cost hypothesis: terminal nodes ($m \le 1$) incur
zero cost, all costs are nonnegative, and nodes with $m \ge 2$ samples cost at most
$C p m \log m$ across $p$ features. -/
def HasRepeatedSortBound (nodeCost : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧
  (∀ p m, m ≤ 1 → nodeCost p m = 0) ∧
  (∀ p m, 0 ≤ nodeCost p m) ∧
  (∀ p m, 2 ≤ m → nodeCost p m ≤ C * (p : ℝ) * nLogCost m)

lemma hasRepeatedSortBound_def (nodeCost : ℕ → ℕ → ℝ) (C : ℝ) :
    HasRepeatedSortBound nodeCost C =
      (0 ≤ C ∧ (∀ p m, m ≤ 1 → nodeCost p m = 0) ∧ (∀ p m, 0 ≤ nodeCost p m) ∧
        (∀ p m, 2 ≤ m → nodeCost p m ≤ C * (p : ℝ) * nLogCost m)) := by rfl

@[simp] lemma hasRepeatedSortBound_iff {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} :
    HasRepeatedSortBound nodeCost C ↔
      (0 ≤ C ∧ (∀ p m, m ≤ 1 → nodeCost p m = 0) ∧ (∀ p m, 0 ≤ nodeCost p m) ∧
        (∀ p m, 2 ≤ m → nodeCost p m ≤ C * (p : ℝ) * nLogCost m)) := by rfl

lemma nodeCost_le_of_hasRepeatedSortBound {nodeCost : ℕ → ℕ → ℝ} {C : ℝ}
    (hb : HasRepeatedSortBound nodeCost C) (p m : ℕ) :
    nodeCost p m ≤ C * (p : ℝ) * nLogCost m := by
  by_cases hm : m ≤ 1
  · rw [hb.2.1 p m hm, nLogCost_of_le_one hm, mul_zero]
  · exact hb.2.2.2 p m (by omega)

/-- Canonical sort-and-sweep node cost $p m \log m + p (m + 1)$ for $m \ge 2$ and $0$ for
$m \le 1$. -/
noncomputable def canonicalSortWork (p m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else (p : ℝ) * nLogCost m + (p : ℝ) * (m + 1 : ℕ)

lemma canonicalSortWork_def (p m : ℕ) :
    canonicalSortWork p m =
      if m ≤ 1 then 0 else (p : ℝ) * nLogCost m + (p : ℝ) * (m + 1 : ℕ) := by rfl

@[simp] lemma canonicalSortWork_of_le_one (p : ℕ) {m : ℕ} (hm : m ≤ 1) :
    canonicalSortWork p m = 0 := by simp [canonicalSortWork_def, hm]

lemma canonicalSortWork_of_two_le (p : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    canonicalSortWork p m = (p : ℝ) * nLogCost m + (p : ℝ) * (m + 1 : ℕ) := by
  simp only [canonicalSortWork_def, show ¬ (m ≤ 1) by omega, ↓reduceIte]

/-- The canonical sort-and-sweep cost function satisfies `HasRepeatedSortBound` with constant
$1 + 2 / \log 2$. -/
theorem canonicalSortWork_hasRepeatedSortBound :
    HasRepeatedSortBound canonicalSortWork (1 + 2 / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by positivity, fun p m hm ↦ canonicalSortWork_of_le_one p hm, fun p m ↦ ?_,
    fun p m hm ↦ ?_⟩
  · by_cases hm : m ≤ 1
    · rw [canonicalSortWork_of_le_one p hm]
    · rw [canonicalSortWork_of_two_le p (by omega)]
      have hn := nLogCost_nonneg m; positivity
  · rw [canonicalSortWork_of_two_le p hm]
    have hlog_le : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    have hm_real : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
    have hlin : ((m + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * nLogCost m := by
      rw [nLogCost_of_two_le hm]
      calc ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := hm_real
        _ = (2 / Real.log 2) * ((m : ℝ) * Real.log 2) := by field_simp
        _ ≤ (2 / Real.log 2) * ((m : ℝ) * Real.log (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg m))
              (by positivity)
    have hmul : (p : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (p : ℝ) * ((2 / Real.log 2) * nLogCost m) :=
      mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg p)
    linarith

end RepeatedSortModel

/-! ### `CART` Complexity Bound -/

section CartComplexity

variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]

/-- Execution work counter following the recursion of `cartTree D I d` under per-node work
function `nodeCost`. -/
noncomputable def cartWork (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y)
    (I : Finset (Fin n)) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    if I.card ≤ 1 ∨ leafOptimalLoss D I = 0 then 0
    else
      let ak := cartBestSplit D I
      nodeCost p I.card +
        cartWork nodeCost D (leftChildSamples D I ak.1 ak.2) d +
        cartWork nodeCost D (rightChildSamples D I ak.1 ak.2) d

lemma cartWork_def (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y) (I : Finset (Fin n)) (d : ℕ) :
    cartWork nodeCost D I d =
      match d with
      | 0 => 0
      | d + 1 =>
        if I.card ≤ 1 ∨ leafOptimalLoss D I = 0 then 0
        else
          let ak := cartBestSplit D I
          nodeCost p I.card +
            cartWork nodeCost D (leftChildSamples D I ak.1 ak.2) d +
            cartWork nodeCost D (rightChildSamples D I ak.1 ak.2) d := by cases d <;> rfl

@[simp] lemma cartWork_zero (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y) (I : Finset (Fin n)) :
    cartWork nodeCost D I 0 = 0 := by rfl

lemma cartWork_succ (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y) (I : Finset (Fin n)) (d : ℕ) :
    cartWork nodeCost D I (d + 1) =
      if I.card ≤ 1 ∨ leafOptimalLoss D I = 0 then 0
      else
        let ak := cartBestSplit D I
        nodeCost p I.card +
          cartWork nodeCost D (leftChildSamples D I ak.1 ak.2) d +
          cartWork nodeCost D (rightChildSamples D I ak.1 ak.2) d := by rfl

lemma cartWork_of_terminal (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y) {I : Finset (Fin n)}
    (d : ℕ) (h : I.card ≤ 1 ∨ leafOptimalLoss D I = 0) : cartWork nodeCost D I d = 0 := by
  cases d with | zero => rfl | succ d => simp [cartWork_succ, h]

lemma cartWork_nonneg {nodeCost : ℕ → ℕ → ℝ} (hpos : ∀ p m, 0 ≤ nodeCost p m)
    (D : Dataset n p Y) (I : Finset (Fin n)) (d : ℕ) : 0 ≤ cartWork nodeCost D I d := by
  induction d generalizing I with
  | zero => simp
  | succ d ih =>
    rw [cartWork_succ]; split_ifs
    · exact le_rfl
    · have := hpos p I.card; have := ih (leftChildSamples D I (cartBestSplit D I).1
        (cartBestSplit D I).2); have := ih (rightChildSamples D I (cartBestSplit D I).1
        (cartBestSplit D I).2); linarith

/-- Non-asymptotic `CART` complexity bound: under `HasRepeatedSortBound nodeCost C`, constructing a
depth-$d$ `CART` tree on $I$ incurs at most $C p d \, \mathrm{nLogCost}(|I|)$ work. -/
theorem cartWork_le {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (I : Finset (Fin n)) (d : ℕ) :
    cartWork nodeCost D I d ≤ C * (p : ℝ) * (d : ℝ) * nLogCost I.card := by
  have hC := hb.1
  induction d generalizing I with
  | zero => simp
  | succ d ih =>
    rw [cartWork_succ]; split_ifs
    · have hn := nLogCost_nonneg I.card; positivity
    · set ak := cartBestSplit D I
      have hnode := nodeCost_le_of_hasRepeatedSortBound hb p I.card
      have hL := ih (leftChildSamples D I ak.1 ak.2)
      have hR := ih (rightChildSamples D I ak.1 ak.2)
      have hch := mul_le_mul_of_nonneg_left (nLogCost_child_add_le D I ak.1 ak.2)
        (by positivity : 0 ≤ C * (p : ℝ) * (d : ℝ))
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith

/-- Dataset-level `CART` complexity bound in terms of $n$. -/
theorem cartWork_le_n {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (I : Finset (Fin n)) (d : ℕ) :
    cartWork nodeCost D I d ≤ C * (p : ℝ) * (d : ℝ) * nLogCost n := by
  have hC := hb.1
  have hle : I.card ≤ n := by simpa using Finset.card_le_univ I
  exact (cartWork_le hb D I d).trans (mul_le_mul_of_nonneg_left (nLogCost_mono hle) (by positivity))

end CartComplexity

/-! ### Candidate Split Traces and `BR` Complexity Bounds -/

section CandidateTraces

variable {n p : ℕ} {Y : Type*}

/-- Exhaustive list of all candidate splits $(a, k)$ ($a \in \mathrm{Fin}\,p$,
$k \in \mathcal{K}^a$) on sample subset $I$. -/
noncomputable def allCandidateSplits (D : Dataset n p Y) (I : Finset (Fin n)) :
    List (Fin p × ℕ) :=
  (List.finRange p).flatMap fun a ↦
    (List.range (numDistinctValues D I a + 1)).map fun k ↦ (a, k)

lemma allCandidateSplits_def (D : Dataset n p Y) (I : Finset (Fin n)) :
    allCandidateSplits D I = (List.finRange p).flatMap fun a ↦
      (List.range (numDistinctValues D I a + 1)).map fun k ↦ (a, k) := by rfl

lemma mem_allCandidateSplits_iff {D : Dataset n p Y} {I : Finset (Fin n)} {ak : Fin p × ℕ} :
    ak ∈ allCandidateSplits D I ↔ ak.2 ∈ candidateIndices D I ak.1 := by
  rw [allCandidateSplits_def, List.mem_flatMap]
  refine ⟨?_, fun hk ↦ ⟨ak.1, List.mem_finRange ak.1, List.mem_map.mpr
    ⟨ak.2, List.mem_range.mpr (Nat.lt_succ_iff.mpr (mem_candidateIndices_iff.mp hk)), rfl⟩⟩⟩
  rintro ⟨a, _, hak⟩; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hak
  exact mem_candidateIndices_iff.mpr (Nat.lt_succ_iff.mp (List.mem_range.mp hk))

private lemma list_sum_map_finRange (g : Fin p → ℕ) :
    ((List.finRange p).map g).sum = ∑ a : Fin p, g a := by
  have hs : ∀ (xs : List (Fin p)), xs.Nodup → (xs.map g).sum = xs.toFinset.sum g := fun xs h ↦ by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      obtain ⟨hx, hr⟩ := List.nodup_cons.mp h
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa using hx), ih hr]
  rw [hs _ (List.nodup_finRange p), show (List.finRange p).toFinset = Finset.univ by ext a; simp]

/-- Exact length of `allCandidateSplits D I` as $\sum_{a \in \mathrm{Fin}\,p} (n_a + 1)$. -/
theorem length_allCandidateSplits (D : Dataset n p Y) (I : Finset (Fin n)) :
    (allCandidateSplits D I).length = ∑ a : Fin p, (numDistinctValues D I a + 1) := by
  rw [allCandidateSplits_def, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  exact list_sum_map_finRange fun a ↦ numDistinctValues D I a + 1

/-- Cardinality bound `(allCandidateSplits D I).length ≤ p * (I.card + 1)`. -/
theorem length_allCandidateSplits_le_mul_card_succ (D : Dataset n p Y) (I : Finset (Fin n)) :
    (allCandidateSplits D I).length ≤ p * (I.card + 1) := by
  rw [length_allCandidateSplits]
  calc ∑ a : Fin p, (numDistinctValues D I a + 1)
      ≤ ∑ _a : Fin p, (I.card + 1) :=
        Finset.sum_le_sum fun a _ ↦ Nat.add_le_add_right (numDistinctValues_le_card D I a) 1
    _ = p * (I.card + 1) := by simp

/-- Coarse dataset bound `(allCandidateSplits D I).length ≤ p * (n + 1)`. -/
theorem length_allCandidateSplits_le_mul_succ (D : Dataset n p Y) (I : Finset (Fin n)) :
    (allCandidateSplits D I).length ≤ p * (n + 1) := by
  have hcard : I.card ≤ n := by simpa using Finset.card_le_univ I
  exact (length_allCandidateSplits_le_mul_card_succ D I).trans
    (Nat.mul_le_mul_left p (Nat.add_le_add_right hcard 1))

/-- At least one candidate split exists whenever $p \ge 1$. -/
theorem one_le_length_allCandidateSplits [NeZero p] (D : Dataset n p Y) (I : Finset (Fin n)) :
    1 ≤ (allCandidateSplits D I).length := by
  rw [length_allCandidateSplits]
  have hle := Finset.single_le_sum (fun a _ ↦ Nat.zero_le (numDistinctValues D I a + 1))
    (Finset.mem_univ (0 : Fin p))
  omega

private lemma sum_card_stepCandidateQueue_lt_local (ζ : ℕ → ℕ) {K : Finset ℕ} (hne : K.Nonempty)
    {kBar : ℕ} (hkBar : kBar ∈ K) (val U' : ℕ) (rest : List (Finset ℕ)) :
    ((stepCandidateQueue ζ K hne kBar val U' rest).map Finset.card).sum <
      ((K :: rest).map Finset.card).sum := by
  rw [stepCandidateQueue_def]; dsimp only; split_ifs
  · have := hne.card_pos; simp only [List.map_cons, List.sum_cons]; omega
  · rw [pushBranchedRegions_def]; dsimp only
    have hlt := card_branchLeftRegion_add_card_branchRightRegion_lt
      (reductionSet ζ K kBar (reductionRadius val U')) hkBar
    split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega

private lemma subset_of_mem_stepCandidateQueue_local (ζ : ℕ → ℕ) {K C : Finset ℕ}
    (hne : K.Nonempty) (kBar val U' : ℕ) {rest : List (Finset ℕ)} (hK : K ⊆ C)
    (hrest : ∀ K₀ ∈ rest, K₀ ⊆ C) {K₀ : Finset ℕ}
    (hK₀ : K₀ ∈ stepCandidateQueue ζ K hne kBar val U' rest) : K₀ ⊆ C := by
  rw [stepCandidateQueue_def] at hK₀; dsimp only at hK₀; split_ifs at hK₀
  · exact hrest K₀ hK₀
  · rw [pushBranchedRegions_def] at hK₀; dsimp only at hK₀
    set Δ := reductionSet ζ K kBar (reductionRadius val U')
    by_cases hL : (branchLeftRegion K Δ kBar).Nonempty <;>
        by_cases hR : (branchRightRegion K Δ kBar).Nonempty <;>
      simp only [hL, hR, ↓reduceIte, List.mem_cons] at hK₀
    · rcases hK₀ with rfl | rfl | h0
      exacts [(branchLeftRegion_subset K Δ kBar).trans hK,
        (branchRightRegion_subset K Δ kBar).trans hK, hrest K₀ h0]
    · rcases hK₀ with rfl | h0
      exacts [(branchLeftRegion_subset K Δ kBar).trans hK, hrest K₀ h0]
    · rcases hK₀ with rfl | h0
      exacts [(branchRightRegion_subset K Δ kBar).trans hK, hrest K₀ h0]
    · exact hrest K₀ hK₀

/-- Sequence of candidate splits `(a, kBar)` evaluated by `exactSplitSearch` over region list
`Ks`. -/
noncomputable def exactSplitSearchSplits [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
    (D : Dataset n p Y) (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) : List (Finset ℕ) → List (Fin p × ℕ)
  | [] => []
  | K :: rest =>
    if hne : K.Nonempty then
      let kBar := selectMidpoint K hne
      let resL := exactTreeSearch D (leftChildSamples D I a kBar) d
      let resR := exactTreeSearch D (rightChildSamples D I a kBar) d
      let state' := updateSplitIncumbent D I a kBar state resL resR
      (a, kBar) :: exactSplitSearchSplits D I a d state'
        (stepCandidateQueue (leftSampleCount D I a) K hne kBar (resL.1 + resR.1) state'.1 rest)
    else exactSplitSearchSplits D I a d state rest
termination_by Ks => ((Ks.map Finset.card).sum, Ks.length)
decreasing_by
  · exact Prod.Lex.left _ _
      (sum_card_stepCandidateQueue_lt_local _ hne (selectMidpoint_mem K hne) _ _ rest)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, List.map_cons, List.sum_cons,
      Finset.card_empty, zero_add, List.length_cons]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)

private lemma exactSplitSearchSplits_spec [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
    (D : Dataset n p Y) (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) (Ks : List (Finset ℕ))
    (hsub : ∀ K₀ ∈ Ks, K₀ ⊆ candidateIndices D I a) :
    (exactSplitSearchSplits D I a d state Ks).length = exactSplitSearchEvals D I a d state Ks ∧
      ∀ ak ∈ exactSplitSearchSplits D I a d state Ks, ak.2 ∈ candidateIndices D I ak.1 := by
  match Ks with
  | [] =>
    rw [exactSplitSearchSplits, exactSplitSearchEvals_nil, List.length_nil]
    exact ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | K :: rest =>
    if hne : K.Nonempty then
      have hstep : exactSplitSearchSplits D I a d state (K :: rest) =
          let kBar := selectMidpoint K hne
          let resL := exactTreeSearch D (leftChildSamples D I a kBar) d
          let resR := exactTreeSearch D (rightChildSamples D I a kBar) d
          let state' := updateSplitIncumbent D I a kBar state resL resR
          (a, kBar) :: exactSplitSearchSplits D I a d state'
            (stepCandidateQueue (leftSampleCount D I a) K hne kBar
              (resL.1 + resR.1) state'.1 rest) := by
        conv_lhs => rw [exactSplitSearchSplits]
        simp only [hne, ↓reduceDIte]
      rw [hstep, List.length_cons, exactSplitSearchEvals_cons_of_nonempty D I a d state hne rest]
      dsimp only
      set kBar := selectMidpoint K hne
      set resL := exactTreeSearch D (leftChildSamples D I a kBar) d
      set resR := exactTreeSearch D (rightChildSamples D I a kBar) d
      set state' := updateSplitIncumbent D I a kBar state resL resR
      set Ks' :=
        stepCandidateQueue (leftSampleCount D I a) K hne kBar (resL.1 + resR.1) state'.1 rest
      have ih := exactSplitSearchSplits_spec D I a d state' Ks' fun K₀ hK₀ ↦
        subset_of_mem_stepCandidateQueue_local (leftSampleCount D I a) hne kBar (resL.1 + resR.1)
          state'.1 (hsub K List.mem_cons_self)
          (fun K₁ hK₁ ↦ hsub K₁ (List.mem_cons_of_mem K hK₁)) hK₀
      refine ⟨by rw [ih.1]; omega, fun ak hak ↦ ?_⟩
      rcases List.mem_cons.mp hak with rfl | hak'
      · exact hsub K List.mem_cons_self (selectMidpoint_mem K hne)
      · exact ih.2 ak hak'
    else
      have hstep : exactSplitSearchSplits D I a d state (K :: rest) =
          exactSplitSearchSplits D I a d state rest := by
        conv_lhs => rw [exactSplitSearchSplits]
        simp only [hne, ↓reduceDIte]
      have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hev : exactSplitSearchEvals D I a d state (K :: rest) =
          exactSplitSearchEvals D I a d state rest := by
        rw [hemp]; exact exactSplitSearchEvals_cons_empty D I a d state rest
      rw [hstep, hev]
      exact exactSplitSearchSplits_spec D I a d state rest
        fun K₀ hK₀ ↦ hsub K₀ (List.mem_cons_of_mem K hK₀)
termination_by ((Ks.map Finset.card).sum, Ks.length)
decreasing_by
  · exact Prod.Lex.left _ _
      (sum_card_stepCandidateQueue_lt_local _ hne (selectMidpoint_mem K hne) _ _ rest)
  · have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    simpa using Prod.Lex.right _ (Nat.lt_succ_self rest.length)

/-- Exact list of root-level candidate splits $(a, \bar{k})$ evaluated by
`exactTreeSearch D I d`. -/
noncomputable def exactBrRootSplits [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
    (D : Dataset n p Y) (I : Finset (Fin n)) : ℕ → List (Fin p × ℕ)
  | 0 => []
  | d + 1 =>
    let init := (cartLoss D I (d + 1), cartTree D I (d + 1))
    ((List.finRange p).foldl
      (fun (acc : List (Fin p × ℕ) × (ℕ × AxisAlignedTree (Fin p) ℝ Y)) a ↦
        (acc.1 ++ exactSplitSearchSplits D I a d acc.2 [candidateIndices D I a],
          exactSplitSearch D I a d acc.2 [candidateIndices D I a]))
      ([], init)).1

lemma exactBrRootSplits_def [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
    (D : Dataset n p Y) (I : Finset (Fin n)) (d : ℕ) :
    exactBrRootSplits D I d = match d with
      | 0 => []
      | d + 1 =>
        let init := (cartLoss D I (d + 1), cartTree D I (d + 1))
        ((List.finRange p).foldl
          (fun (acc : List (Fin p × ℕ) × (ℕ × AxisAlignedTree (Fin p) ℝ Y)) a ↦
            (acc.1 ++ exactSplitSearchSplits D I a d acc.2 [candidateIndices D I a],
              exactSplitSearch D I a d acc.2 [candidateIndices D I a]))
          ([], init)).1 := by cases d <;> rfl

@[simp] lemma exactBrRootSplits_zero [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
    (D : Dataset n p Y) (I : Finset (Fin n)) : exactBrRootSplits D I 0 = [] := by rfl

private lemma foldl_exactBrRootSplits_spec [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
    (D : Dataset n p Y) (I : Finset (Fin n)) (d : ℕ) (xs : List (Fin p))
    (splits₀ : List (Fin p × ℕ)) (c₀ : ℕ) (s₀ : ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hlen : splits₀.length = c₀)
    (hmem : ∀ ak ∈ splits₀, ak.2 ∈ candidateIndices D I ak.1) :
    let res := xs.foldl
      (fun (acc : List (Fin p × ℕ) × (ℕ × AxisAlignedTree (Fin p) ℝ Y)) a ↦
        (acc.1 ++ exactSplitSearchSplits D I a d acc.2 [candidateIndices D I a],
          exactSplitSearch D I a d acc.2 [candidateIndices D I a]))
      (splits₀, s₀)
    res.1.length = (xs.foldl
      (fun (acc : ℕ × (ℕ × AxisAlignedTree (Fin p) ℝ Y)) a ↦
        (acc.1 + exactSplitSearchEvals D I a d acc.2 [candidateIndices D I a],
          exactSplitSearch D I a d acc.2 [candidateIndices D I a]))
      (c₀, s₀)).1 ∧ ∀ ak ∈ res.1, ak.2 ∈ candidateIndices D I ak.1 := by
  induction xs generalizing splits₀ c₀ s₀ with
  | nil => exact ⟨hlen, hmem⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hs := exactSplitSearchSplits_spec D I a d s₀ [candidateIndices D I a]
      fun K₀ hK₀ ↦ by simp only [List.mem_singleton] at hK₀; rw [hK₀]
    refine ih _ _ _ (by rw [List.length_append, hlen, hs.1]) fun ak hak ↦ ?_
    rcases List.mem_append.mp hak with h1 | h2
    exacts [hmem ak h1, hs.2 ak h2]

/-- At positive depth `d + 1`, the length of `exactBrRootSplits D I (d + 1)` equals the exact
root evaluation counter `exactSplitCandidateEvals D I d`. -/
theorem length_exactBrRootSplits_succ [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
    (D : Dataset n p Y) (I : Finset (Fin n)) (d : ℕ) :
    (exactBrRootSplits D I (d + 1)).length = exactSplitCandidateEvals D I d := by
  rw [exactBrRootSplits_def, exactSplitCandidateEvals_def]
  exact (foldl_exactBrRootSplits_spec D I d (List.finRange p) [] 0 _ rfl
    fun _ h ↦ False.elim (List.not_mem_nil h)).1

/-- Every split evaluated in `exactBrRootSplits D I d` belongs to `candidateIndices`. -/
theorem mem_candidateIndices_of_mem_exactBrRootSplits [NeZero p] [Fintype Y] [LinearOrder Y]
    [Nonempty Y] (D : Dataset n p Y) (I : Finset (Fin n)) {d : ℕ} {ak : Fin p × ℕ}
    (hak : ak ∈ exactBrRootSplits D I d) : ak.2 ∈ candidateIndices D I ak.1 := by
  cases d with
  | zero => simp at hak
  | succ d =>
    rw [exactBrRootSplits_def] at hak
    exact (foldl_exactBrRootSplits_spec D I d (List.finRange p) [] 0 _ rfl
      fun _ h ↦ False.elim (List.not_mem_nil h)).2 ak hak

/-- The actual `BR` root-search split trace has length at most $p (n + 1)$ at every depth. -/
theorem length_exactBrRootSplits_le_mul_succ [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
    (D : Dataset n p Y) (I : Finset (Fin n)) (d : ℕ) :
    (exactBrRootSplits D I d).length ≤ p * (n + 1) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [length_exactBrRootSplits_succ]
    exact exactSplitCandidateEvals_le_mul_succ D I d

end CandidateTraces

section BrComplexity

variable {n p : ℕ} {Y : Type*}

/-- Execution work counter for exact Branch-and-Reduce (`BR`) parameterized by per-node sort work
`nodeCost` and per-subproblem candidate split trace `evalSplits`. -/
noncomputable def brWork (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    if I.card ≤ 1 then 0
    else
      nodeCost p I.card +
        ((evalSplits I (d + 1)).map (fun ak ↦
          brWork nodeCost D evalSplits (leftChildSamples D I ak.1 ak.2) d +
            brWork nodeCost D evalSplits (rightChildSamples D I ak.1 ak.2) d)).sum

lemma brWork_def (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) (d : ℕ) :
    brWork nodeCost D evalSplits I d = match d with
      | 0 => 0
      | d + 1 =>
        if I.card ≤ 1 then 0
        else
          nodeCost p I.card +
            ((evalSplits I (d + 1)).map (fun ak ↦
              brWork nodeCost D evalSplits (leftChildSamples D I ak.1 ak.2) d +
                brWork nodeCost D evalSplits (rightChildSamples D I ak.1 ak.2) d)).sum := by
  cases d <;> rfl

@[simp] lemma brWork_zero (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) :
    brWork nodeCost D evalSplits I 0 = 0 := by rfl

lemma brWork_succ (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) (d : ℕ) :
    brWork nodeCost D evalSplits I (d + 1) =
      if I.card ≤ 1 then 0
      else
        nodeCost p I.card +
          ((evalSplits I (d + 1)).map (fun ak ↦
            brWork nodeCost D evalSplits (leftChildSamples D I ak.1 ak.2) d +
              brWork nodeCost D evalSplits (rightChildSamples D I ak.1 ak.2) d)).sum := by rfl

private lemma list_sum_map_le_mul {α : Type*} (xs : List α) (f : α → ℝ) {M : ℝ}
    (hf : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ (xs.length : ℝ) * M := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have hx := hf x List.mem_cons_self
    have hr := ih fun y hy ↦ hf y (List.mem_cons_of_mem x hy)
    push_cast; linarith

lemma brWork_nonneg {nodeCost : ℕ → ℕ → ℝ} (hpos : ∀ p m, 0 ≤ nodeCost p m)
    (D : Dataset n p Y) (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (I : Finset (Fin n)) (d : ℕ) : 0 ≤ brWork nodeCost D evalSplits I d := by
  induction d generalizing I with
  | zero => simp
  | succ d ih =>
    rw [brWork_succ]; split_ifs
    · exact le_rfl
    · refine add_nonneg (hpos p I.card) (List.sum_nonneg fun r hr ↦ ?_)
      obtain ⟨ak, _, rfl⟩ := List.mem_map.mp hr
      exact add_nonneg (ih _) (ih _)

/-- Exact geometric-series upper bound on `brWork` when every root search evaluates at most
`nTilde` candidate splits. -/
theorem brWork_le_geom {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) {nTilde : ℕ}
    (heval : ∀ J d', (evalSplits J d').length ≤ nTilde) (I : Finset (Fin n)) (d : ℕ) :
    brWork nodeCost D evalSplits I d ≤
      C * (p : ℝ) * nLogCost I.card * ∑ j ∈ Finset.range d, (nTilde : ℝ) ^ j := by
  have hC := hb.1
  induction d generalizing I with
  | zero => simp
  | succ d ih =>
    rw [brWork_succ]; split_ifs
    · have := nLogCost_nonneg I.card
      have hS1 : 0 ≤ ∑ j ∈ Finset.range (d + 1), (nTilde : ℝ) ^ j :=
        Finset.sum_nonneg fun j _ ↦ pow_nonneg (Nat.cast_nonneg nTilde) j
      positivity
    · set S := ∑ j ∈ Finset.range d, (nTilde : ℝ) ^ j
      set M := C * (p : ℝ) * nLogCost I.card * S
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ pow_nonneg (Nat.cast_nonneg nTilde) j
      have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg p))
        (nLogCost_nonneg I.card)) hS0
      have hterm : ∀ ak ∈ evalSplits I (d + 1),
          brWork nodeCost D evalSplits (leftChildSamples D I ak.1 ak.2) d +
            brWork nodeCost D evalSplits (rightChildSamples D I ak.1 ak.2) d ≤ M := by
        intro ak _
        have hL := ih (leftChildSamples D I ak.1 ak.2)
        have hR := ih (rightChildSamples D I ak.1 ak.2)
        have hch := mul_le_mul_of_nonneg_left (nLogCost_child_add_le D I ak.1 ak.2)
          (by positivity : 0 ≤ C * (p : ℝ) * S)
        linarith
      have hchildren : ((evalSplits I (d + 1)).map (fun ak ↦
            brWork nodeCost D evalSplits (leftChildSamples D I ak.1 ak.2) d +
              brWork nodeCost D evalSplits (rightChildSamples D I ak.1 ak.2) d)).sum ≤
          C * (p : ℝ) * nLogCost I.card * ∑ j ∈ Finset.range d, (nTilde : ℝ) ^ (j + 1) := by
        have h1 := (list_sum_map_le_mul _ _ hterm).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (heval I (d + 1))) hM0)
        have h2 : (nTilde : ℝ) * M =
            C * (p : ℝ) * nLogCost I.card * ∑ j ∈ Finset.range d, (nTilde : ℝ) ^ (j + 1) := by
          dsimp only [M, S]
          rw [← mul_assoc, mul_comm (nTilde : ℝ), mul_assoc, Finset.mul_sum]
          simp only [pow_succ']
        exact h1.trans_eq h2
      have hnode := nodeCost_le_of_hasRepeatedSortBound hb p I.card
      have hsum : (1 : ℝ) + ∑ j ∈ Finset.range d, (nTilde : ℝ) ^ (j + 1) =
          ∑ j ∈ Finset.range (d + 1), (nTilde : ℝ) ^ j := by
        rw [Finset.sum_range_succ', pow_zero]; ring
      calc nodeCost p I.card + ((evalSplits I (d + 1)).map (fun ak ↦
              brWork nodeCost D evalSplits (leftChildSamples D I ak.1 ak.2) d +
                brWork nodeCost D evalSplits (rightChildSamples D I ak.1 ak.2) d)).sum
          ≤ C * (p : ℝ) * nLogCost I.card *
              (1 + ∑ j ∈ Finset.range d, (nTilde : ℝ) ^ (j + 1)) := by linarith
        _ = C * (p : ℝ) * nLogCost I.card * ∑ j ∈ Finset.range (d + 1), (nTilde : ℝ) ^ j := by
            rw [hsum]

/-- General `BR` complexity bound for `1 ≤ nTilde`:
`brWork ≤ C * d * p * nLogCost I.card * nTilde ^ (d - 1)`. -/
theorem brWork_le {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) {nTilde : ℕ}
    (hnTilde : 1 ≤ nTilde) (heval : ∀ J d', (evalSplits J d').length ≤ nTilde)
    (I : Finset (Fin n)) (d : ℕ) :
    brWork nodeCost D evalSplits I d ≤
      C * (d : ℝ) * (p : ℝ) * nLogCost I.card * (nTilde : ℝ) ^ (d - 1) := by
  have hC := hb.1; have hn := nLogCost_nonneg I.card
  have hsum : ∑ j ∈ Finset.range d, (nTilde : ℝ) ^ j ≤ (d : ℝ) * (nTilde : ℝ) ^ (d - 1) := by
    calc ∑ j ∈ Finset.range d, (nTilde : ℝ) ^ j
        ≤ ∑ _j ∈ Finset.range d, (nTilde : ℝ) ^ (d - 1) := Finset.sum_le_sum fun j hj ↦
          pow_le_pow_right₀ (by exact_mod_cast hnTilde) (Nat.le_pred_of_lt (Finset.mem_range.mp hj))
      _ = (d : ℝ) * (nTilde : ℝ) ^ (d - 1) := by simp
  exact (brWork_le_geom hb D evalSplits heval I d).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

private lemma sum_pow_le_two_mul_pred {r : ℝ} (hr : 2 ≤ r) :
    ∀ {d : ℕ}, 1 ≤ d → ∑ j ∈ Finset.range d, r ^ j ≤ 2 * r ^ (d - 1)
  | 0, hd => by omega
  | 1, _ => by simp
  | d + 2, _ => by
    have ih := sum_pow_le_two_mul_pred hr (d := d + 1) (by omega)
    rw [Nat.add_sub_cancel] at ih
    change ∑ j ∈ Finset.range (d + 1 + 1), r ^ j ≤ 2 * r ^ (d + 1)
    rw [Finset.sum_range_succ]
    have hstep : 2 * r ^ d ≤ r * r ^ d :=
      mul_le_mul_of_nonneg_right hr (pow_nonneg (by linarith) d)
    have hpow : r * r ^ d = r ^ (d + 1) := (pow_succ' r d).symm
    linarith

/-- Uniform `BR` complexity bound when `2 ≤ nTilde` and `1 ≤ d`, removing the linear depth
factor. -/
theorem brWork_le_of_two_le {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) {nTilde : ℕ}
    (hnTilde : 2 ≤ nTilde) (heval : ∀ J d', (evalSplits J d').length ≤ nTilde)
    (I : Finset (Fin n)) {d : ℕ} (hd : 1 ≤ d) :
    brWork nodeCost D evalSplits I d ≤
      2 * C * (p : ℝ) * nLogCost I.card * (nTilde : ℝ) ^ (d - 1) := by
  have hC := hb.1; have hn := nLogCost_nonneg I.card
  exact (brWork_le_geom hb D evalSplits heval I d).trans
    ((mul_le_mul_of_nonneg_left (sum_pow_le_two_mul_pred (by exact_mod_cast hnTilde) hd)
      (by positivity)).trans_eq (by ring))

/-- Coarse `BR` bound in `(p * (n + 1))^(d - 1)` form. -/
theorem brWork_coarse_le_mul_succ {nodeCost : ℕ → ℕ → ℝ} {C : ℝ}
    (hb : HasRepeatedSortBound nodeCost C) (D : Dataset n p Y)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (heval : ∀ J d', (evalSplits J d').length ≤ p * (n + 1)) (hp : 1 ≤ p) (hn : 2 ≤ n)
    (I : Finset (Fin n)) {d : ℕ} (hd : 1 ≤ d) :
    brWork nodeCost D evalSplits I d ≤
      2 * C * (p : ℝ) * nLogCost n * ((p * (n + 1) : ℕ) : ℝ) ^ (d - 1) := by
  have hC := hb.1
  have hcard : I.card ≤ n := by simpa using Finset.card_le_univ I
  refine (brWork_le_of_two_le hb D evalSplits (by nlinarith) heval I hd).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (nLogCost_mono hcard) (by positivity)) (by positivity)

/-- Coarse worst-case `BR` complexity bound `2 * C * p ^ d * 2 ^ (d - 1) * n ^ d * Real.log n`. -/
theorem brWork_coarse_le {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (heval : ∀ J d', (evalSplits J d').length ≤ p * (n + 1)) (hp : 1 ≤ p) (hn : 2 ≤ n)
    (I : Finset (Fin n)) {d : ℕ} (hd : 1 ≤ d) :
    brWork nodeCost D evalSplits I d ≤
      2 * C * (p : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ d * Real.log (n : ℝ) := by
  have hC := hb.1; have hlogn := Real.log_natCast_nonneg n
  have hpow : ((p * (n + 1) : ℕ) : ℝ) ^ (d - 1) ≤ ((p : ℝ) * (2 * (n : ℝ))) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (Nat.mul_le_mul_left p (by omega : n + 1 ≤ 2 * n))) (d - 1)
  refine (brWork_coarse_le_mul_succ hb D evalSplits heval hp hn I hd).trans ?_
  rw [nLogCost_of_two_le hn]
  calc 2 * C * (p : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) * ((p * (n + 1) : ℕ) : ℝ) ^ (d - 1)
      ≤ 2 * C * (p : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) *
          ((p : ℝ) * (2 * (n : ℝ))) ^ (d - 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 * C * (p : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ d * Real.log (n : ℝ) := by
        rw [mul_pow, mul_pow]
        have h1 : (p : ℝ) * (p : ℝ) ^ (d - 1) = (p : ℝ) ^ d := by
          conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
        have h2 : (n : ℝ) * (n : ℝ) ^ (d - 1) = (n : ℝ) ^ d := by
          conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
        linear_combination (2 * C * (2 : ℝ) ^ (d - 1) * Real.log (n : ℝ) * (n : ℝ) ^ d) * h1 +
          (2 * C * (p : ℝ) * (p : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 1) * Real.log (n : ℝ)) * h2

/-- Coarse worst-case `BR` complexity bound instantiated on `exactBrRootSplits D`. -/
theorem brWork_exactBrRootSplits_coarse_le [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
    {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (hn : 2 ≤ n) (I : Finset (Fin n)) {d : ℕ} (hd : 1 ≤ d) :
    brWork nodeCost D (fun J d' ↦ exactBrRootSplits D J d') I d ≤
      2 * C * (p : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ d * Real.log (n : ℝ) :=
  brWork_coarse_le hb D (fun J d' ↦ exactBrRootSplits D J d')
    (fun J d' ↦ length_exactBrRootSplits_le_mul_succ D J d') (NeZero.pos p) hn I hd

end BrComplexity

/-! ### Single-Call `ABR` Complexity Bound -/

section AbrComplexity

variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]

/-- Execution work counter for a single `approxTreeSearch` (`ABR`) call at depth `dSub`. -/
noncomputable def abrWork (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) (dSub : ℕ) : ℝ :=
  if dSub = 0 then 0
  else
    cartWork nodeCost D I dSub + nodeCost p I.card +
      ((evalSplits I dSub).map (fun ak ↦
        cartWork nodeCost D (leftChildSamples D I ak.1 ak.2) (dSub - 1) +
          cartWork nodeCost D (rightChildSamples D I ak.1 ak.2) (dSub - 1))).sum

lemma abrWork_def (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) (dSub : ℕ) :
    abrWork nodeCost D evalSplits I dSub = if dSub = 0 then 0 else
      cartWork nodeCost D I dSub + nodeCost p I.card +
        ((evalSplits I dSub).map (fun ak ↦
          cartWork nodeCost D (leftChildSamples D I ak.1 ak.2) (dSub - 1) +
            cartWork nodeCost D (rightChildSamples D I ak.1 ak.2) (dSub - 1))).sum := by rfl

@[simp] lemma abrWork_zero (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) :
    abrWork nodeCost D evalSplits I 0 = 0 := by simp [abrWork_def]

lemma abrWork_nonneg {nodeCost : ℕ → ℕ → ℝ} (hpos : ∀ p m, 0 ≤ nodeCost p m)
    (D : Dataset n p Y) (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (I : Finset (Fin n)) (dSub : ℕ) : 0 ≤ abrWork nodeCost D evalSplits I dSub := by
  rw [abrWork_def]; split_ifs
  · exact le_rfl
  · refine add_nonneg (add_nonneg (cartWork_nonneg hpos D I dSub) (hpos p I.card))
      (List.sum_nonneg fun r hr ↦ ?_)
    obtain ⟨ak, _, rfl⟩ := List.mem_map.mp hr
    exact add_nonneg (cartWork_nonneg hpos D _ _) (cartWork_nonneg hpos D _ _)

/-- Single-call `ABR` complexity bound: for `2 ≤ dSub` and `1 ≤ nTilde`,
`abrWork ≤ 4 * C * nTilde * p * nLogCost I.card * (dSub - 1)`. -/
theorem abrWork_le {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) {nTilde : ℕ}
    (hnTilde : 1 ≤ nTilde) (heval : ∀ J d', (evalSplits J d').length ≤ nTilde)
    (I : Finset (Fin n)) {dSub : ℕ} (hd : 2 ≤ dSub) :
    abrWork nodeCost D evalSplits I dSub ≤
      4 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((dSub - 1 : ℕ) : ℝ) := by
  have hC := hb.1; have hn := nLogCost_nonneg I.card
  simp only [abrWork_def, show dSub ≠ 0 by omega, ↓reduceIte]
  have hnT : (1 : ℝ) ≤ (nTilde : ℝ) := by exact_mod_cast hnTilde
  have hd1 : (1 : ℝ) ≤ ((dSub - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ dSub - 1)
  have hd_le : (dSub : ℝ) ≤ 2 * ((dSub - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : dSub ≤ 2 * (dSub - 1))
  have hunit : C * (p : ℝ) * nLogCost I.card ≤
      C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((dSub - 1 : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ (nTilde : ℝ) *
      ((dSub - 1 : ℕ) : ℝ)) (by positivity : 0 ≤ C * (p : ℝ) * nLogCost I.card)
    linarith
  have hinit : cartWork nodeCost D I dSub ≤
      2 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((dSub - 1 : ℕ) : ℝ) := by
    have h1 := (cartWork_le hb D I dSub).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by positivity)) hn)
    have h2 := mul_le_mul_of_nonneg_left hnT
      (by positivity : 0 ≤ 2 * C * (p : ℝ) * nLogCost I.card * ((dSub - 1 : ℕ) : ℝ))
    linarith
  have hroot := (nodeCost_le_of_hasRepeatedSortBound hb p I.card).trans hunit
  set M := C * (p : ℝ) * ((dSub - 1 : ℕ) : ℝ) * nLogCost I.card
  have hterm : ∀ ak ∈ evalSplits I dSub,
      cartWork nodeCost D (leftChildSamples D I ak.1 ak.2) (dSub - 1) +
        cartWork nodeCost D (rightChildSamples D I ak.1 ak.2) (dSub - 1) ≤ M := fun ak _ ↦ by
    have := cartWork_le hb D (leftChildSamples D I ak.1 ak.2) (dSub - 1)
    have := cartWork_le hb D (rightChildSamples D I ak.1 ak.2) (dSub - 1)
    have := mul_le_mul_of_nonneg_left (nLogCost_child_add_le D I ak.1 ak.2)
      (by positivity : 0 ≤ C * (p : ℝ) * ((dSub - 1 : ℕ) : ℝ))
    dsimp only [M]; linarith
  have hcand : ((evalSplits I dSub).map (fun ak ↦
        cartWork nodeCost D (leftChildSamples D I ak.1 ak.2) (dSub - 1) +
          cartWork nodeCost D (rightChildSamples D I ak.1 ak.2) (dSub - 1))).sum ≤
      C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((dSub - 1 : ℕ) : ℝ) := by
    have h1 := (list_sum_map_le_mul _ _ hterm).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (heval I dSub)) (by positivity))
    exact h1.trans_eq (by dsimp only [M]; ring)
  linarith

end AbrComplexity

/-! ### `MHABR` Level-Node Reachability Disjointness and Complexity Bounds -/

section MhabrComplexity

variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]

/-- Running state `(U, T, acc)` of `mhabrRun` immediately before processing node `u`. -/
noncomputable def mhabrStateBefore (D : Dataset n p Y) (useReduction : Bool)
    (I : Finset (Fin n)) (d u : ℕ) : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ :=
  (List.range u).foldl (mhabrNodeStep D useReduction I d)
    (cartLoss D I d, cartTree D I d, [cartLoss D I d])

lemma mhabrStateBefore_def (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n))
    (d u : ℕ) :
    mhabrStateBefore D useReduction I d u = (List.range u).foldl
      (mhabrNodeStep D useReduction I d) (cartLoss D I d, cartTree D I d, [cartLoss D I d]) := by
  rfl

@[simp] lemma mhabrStateBefore_zero (D : Dataset n p Y) (useReduction : Bool)
    (I : Finset (Fin n)) (d : ℕ) :
    mhabrStateBefore D useReduction I d 0 =
      (cartLoss D I d, cartTree D I d, [cartLoss D I d]) := by rfl

lemma mhabrStateBefore_succ (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n))
    (d u : ℕ) :
    mhabrStateBefore D useReduction I d (u + 1) =
      mhabrNodeStep D useReduction I d (mhabrStateBefore D useReduction I d u) u := by
  rw [mhabrStateBefore_def, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    ← mhabrStateBefore_def]

/-- Active decision tree in `mhabrRun` immediately before visiting breadth-first node `u`. -/
noncomputable def mhabrTreeBefore (D : Dataset n p Y) (useReduction : Bool)
    (I : Finset (Fin n)) (d u : ℕ) : AxisAlignedTree (Fin p) ℝ Y :=
  (mhabrStateBefore D useReduction I d u).2.1

lemma mhabrTreeBefore_def (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n))
    (d u : ℕ) :
    mhabrTreeBefore D useReduction I d u = (mhabrStateBefore D useReduction I d u).2.1 := by rfl

/-- Sample subset $\mathcal{I}_u$ reaching node $u$ in `mhabrTreeBefore` when `mhabrRun` visits
node `u`. -/
noncomputable def mhabrReachedSamples (D : Dataset n p Y) (useReduction : Bool)
    (I : Finset (Fin n)) (d u : ℕ) : Finset (Fin n) :=
  reachedSamples D I (mhabrTreeBefore D useReduction I d u) u

lemma mhabrReachedSamples_def (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n))
    (d u : ℕ) :
    mhabrReachedSamples D useReduction I d u =
      reachedSamples D I (mhabrTreeBefore D useReduction I d u) u := by rfl

private lemma reachedSamples_mhabrTreeBefore_add_eq (D : Dataset n p Y) (useReduction : Bool)
    (I : Finset (Fin n)) (d s u k : ℕ) (hs : nodeDepth s ≤ nodeDepth u) :
    reachedSamples D I (mhabrTreeBefore D useReduction I d (u + k)) s =
      reachedSamples D I (mhabrTreeBefore D useReduction I d u) s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep_le : nodeDepth s ≤ nodeDepth (u + k) := hs.trans (Nat.log_mono_right (by omega))
    rw [← ih, ← Nat.add_assoc, mhabrTreeBefore_def, mhabrStateBefore_succ, mhabrNodeStep_def]
    dsimp only; split_ifs
    · exact reachedSamples_replaceSubtree_of_le_nodeDepth D I _ _ hstep_le
    · rfl
    · rfl

/-- All nodes at level $\ell$ see the exact same reached-sample sets as the anchor tree at level
entry `2 ^ ℓ - 1`. -/
theorem mhabrReachedSamples_eq_levelAnchor (D : Dataset n p Y) (useReduction : Bool)
    (I : Finset (Fin n)) (d : ℕ) {ℓ u : ℕ} (hu : u ∈ levelBranchNodes ℓ) :
    mhabrReachedSamples D useReduction I d u =
      reachedSamples D I (mhabrTreeBefore D useReduction I d (2 ^ ℓ - 1)) u := by
  have hmem0 : 2 ^ ℓ - 1 ∈ levelBranchNodes ℓ := by
    rw [mem_levelNodes]
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    have h2 : 2 ^ ℓ < 2 ^ (ℓ + 1) := by rw [pow_succ]; omega
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (mem_levelNodes.mp hu).1
  have htr := reachedSamples_mhabrTreeBefore_add_eq D useReduction I d u (2 ^ ℓ - 1) k
    (by rw [nodeDepth_eq_level hu, nodeDepth_eq_level hmem0])
  rw [← hk] at htr
  rwa [mhabrReachedSamples_def]

/-- Distinct nodes $u_1 \ne u_2$ at the same level $\ell$ receive pairwise disjoint sample sets in
`mhabrRun`. -/
theorem disjoint_mhabrReachedSamples_of_mem_levelBranchNodes (D : Dataset n p Y)
    (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) {ℓ u₁ u₂ : ℕ}
    (hu₁ : u₁ ∈ levelBranchNodes ℓ) (hu₂ : u₂ ∈ levelBranchNodes ℓ) (hne : u₁ ≠ u₂) :
    Disjoint (mhabrReachedSamples D useReduction I d u₁)
      (mhabrReachedSamples D useReduction I d u₂) := by
  rw [mhabrReachedSamples_eq_levelAnchor D useReduction I d hu₁,
    mhabrReachedSamples_eq_levelAnchor D useReduction I d hu₂]
  exact disjoint_reachedSamples_of_mem_levelBranchNodes D I _ hu₁ hu₂ hne

/-- Partition logarithmic cost inequality across `levelBranchNodes ℓ` in `mhabrRun`. -/
theorem sum_nLogCost_mhabrReachedSamples_le (D : Dataset n p Y) (useReduction : Bool)
    (I : Finset (Fin n)) (d ℓ : ℕ) :
    ∑ u ∈ levelBranchNodes ℓ, nLogCost (mhabrReachedSamples D useReduction I d u).card ≤
      nLogCost I.card := by
  have hc : ∑ u ∈ levelBranchNodes ℓ, nLogCost (mhabrReachedSamples D useReduction I d u).card =
      ∑ u ∈ levelBranchNodes ℓ,
        nLogCost (reachedSamples D I (mhabrTreeBefore D useReduction I d (2 ^ ℓ - 1)) u).card :=
    Finset.sum_congr rfl fun u hu ↦ by rw [mhabrReachedSamples_eq_levelAnchor D useReduction I d hu]
  rw [hc]
  exact sum_nLogCost_reachedSamples_le D I (mhabrTreeBefore D useReduction I d (2 ^ ℓ - 1)) ℓ

/-- Execution work counter for `mhabrRun` (`MHABR`), summing initial `CART` work and one `ABR`
call at each visited node $u < 2^{d-1} - 1$ with nonempty reached sample set. -/
noncomputable def mhabrWork (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y) (useReduction : Bool)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) (d : ℕ) : ℝ :=
  cartWork nodeCost D I d + ∑ u ∈ Finset.range (2 ^ (d - 1) - 1),
    if (mhabrReachedSamples D useReduction I d u).Nonempty then
      abrWork nodeCost D evalSplits (mhabrReachedSamples D useReduction I d u) (d - nodeDepth u)
    else 0

lemma mhabrWork_def (nodeCost : ℕ → ℕ → ℝ) (D : Dataset n p Y) (useReduction : Bool)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) (d : ℕ) :
    mhabrWork nodeCost D useReduction evalSplits I d =
      cartWork nodeCost D I d + ∑ u ∈ Finset.range (2 ^ (d - 1) - 1),
        if (mhabrReachedSamples D useReduction I d u).Nonempty then
          abrWork nodeCost D evalSplits (mhabrReachedSamples D useReduction I d u) (d - nodeDepth u)
        else 0 := by rfl

lemma mhabrWork_nonneg {nodeCost : ℕ → ℕ → ℝ} (hpos : ∀ p m, 0 ≤ nodeCost p m)
    (D : Dataset n p Y) (useReduction : Bool)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) (I : Finset (Fin n)) (d : ℕ) :
    0 ≤ mhabrWork nodeCost D useReduction evalSplits I d := by
  rw [mhabrWork_def]
  refine add_nonneg (cartWork_nonneg hpos D I d) (Finset.sum_nonneg fun u _ ↦ ?_)
  split_ifs
  · exact abrWork_nonneg hpos D evalSplits _ _
  · exact le_rfl

private lemma sum_range_sub_eq_tri (d : ℕ) :
    ∑ ℓ ∈ Finset.range (d - 1), (d - 1 - ℓ) = d * (d - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_range_succ']
      have hc : ∑ x ∈ Finset.range d, (d + 1 - (x + 1)) = ∑ x ∈ Finset.range d, (d - x) :=
        Finset.sum_congr rfl fun x _ ↦ by omega
      rw [hc, ih, Nat.sub_zero, show (d + 2) * (d + 1) = (d + 1) * d + 2 * (d + 1) by ring,
        Nat.add_mul_div_left _ _ (by omega)]

private lemma le_two_mul_tri_of_two_le {d : ℕ} (hd : 2 ≤ d) : d ≤ 2 * (d * (d - 1) / 2) := by
  have heven : 2 ∣ d * (d - 1) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
  rw [Nat.mul_div_cancel' heven]
  exact Nat.le_mul_of_pos_right d (by omega)

/-- Non-asymptotic `MHABR` complexity bound: for `2 ≤ d` and `1 ≤ nTilde`,
`mhabrWork ≤ 6 * C * nTilde * p * nLogCost I.card * (d * (d - 1) / 2)`. -/
theorem mhabrWork_le {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (useReduction : Bool)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ)) {nTilde : ℕ}
    (hnTilde : 1 ≤ nTilde) (heval : ∀ J d', (evalSplits J d').length ≤ nTilde)
    (I : Finset (Fin n)) {d : ℕ} (hd : 2 ≤ d) :
    mhabrWork nodeCost D useReduction evalSplits I d ≤
      6 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((d * (d - 1) / 2 : ℕ) : ℝ) := by
  have hC := hb.1; have hn := nLogCost_nonneg I.card
  have hnT : (1 : ℝ) ≤ (nTilde : ℝ) := by exact_mod_cast hnTilde
  rw [mhabrWork_def]
  have hcart : cartWork nodeCost D I d ≤
      2 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((d * (d - 1) / 2 : ℕ) : ℝ) := by
    have hd_tri : (d : ℝ) ≤ 2 * ((d * (d - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast le_two_mul_tri_of_two_le hd
    have h1 := (cartWork_le hb D I d).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_tri (by positivity)) hn)
    have h2 := mul_le_mul_of_nonneg_left hnT
      (by positivity : 0 ≤ 2 * C * (p : ℝ) * nLogCost I.card * ((d * (d - 1) / 2 : ℕ) : ℝ))
    linarith
  let f : ℕ → ℝ := fun u ↦ if (mhabrReachedSamples D useReduction I d u).Nonempty then
    abrWork nodeCost D evalSplits (mhabrReachedSamples D useReduction I d u) (d - nodeDepth u)
    else 0
  have hlevel : ∀ ℓ ∈ Finset.range (d - 1), ∑ u ∈ levelBranchNodes ℓ, f u ≤
      4 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((d - 1 - ℓ : ℕ) : ℝ) := fun ℓ hℓ ↦ by
    have hℓ_lt : ℓ < d - 1 := Finset.mem_range.mp hℓ
    have hnode : ∀ u ∈ levelBranchNodes ℓ, f u ≤ (4 * C * (nTilde : ℝ) * (p : ℝ) *
        ((d - 1 - ℓ : ℕ) : ℝ)) * nLogCost (mhabrReachedSamples D useReduction I d u).card := by
      intro u hu; dsimp only [f]; split_ifs
      · have habr := abrWork_le hb D evalSplits hnTilde heval
          (mhabrReachedSamples D useReduction I d u) (by omega : 2 ≤ d - ℓ)
        rw [nodeDepth_eq_level hu]
        rw [show d - ℓ - 1 = d - 1 - ℓ by omega] at habr
        exact habr.trans_eq (by ring)
      · have := nLogCost_nonneg (mhabrReachedSamples D useReduction I d u).card; positivity
    calc ∑ u ∈ levelBranchNodes ℓ, f u
        ≤ ∑ u ∈ levelBranchNodes ℓ, (4 * C * (nTilde : ℝ) * (p : ℝ) *
            ((d - 1 - ℓ : ℕ) : ℝ)) * nLogCost (mhabrReachedSamples D useReduction I d u).card :=
          Finset.sum_le_sum hnode
      _ = (4 * C * (nTilde : ℝ) * (p : ℝ) * ((d - 1 - ℓ : ℕ) : ℝ)) *
            ∑ u ∈ levelBranchNodes ℓ, nLogCost (mhabrReachedSamples D useReduction I d u).card :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * C * (nTilde : ℝ) * (p : ℝ) * ((d - 1 - ℓ : ℕ) : ℝ)) * nLogCost I.card :=
          mul_le_mul_of_nonneg_left (sum_nLogCost_mhabrReachedSamples_le D useReduction I d ℓ)
            (by positivity)
      _ = 4 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((d - 1 - ℓ : ℕ) : ℝ) := by ring
  have hloop : ∑ u ∈ Finset.range (2 ^ (d - 1) - 1), f u ≤
      4 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((d * (d - 1) / 2 : ℕ) : ℝ) := by
    calc ∑ u ∈ Finset.range (2 ^ (d - 1) - 1), f u
        = ∑ ℓ ∈ Finset.range (d - 1), ∑ u ∈ levelBranchNodes ℓ, f u := by
          rw [show Finset.range (2 ^ (d - 1) - 1) =
            (Finset.range (d - 1)).biUnion levelBranchNodes from (biUnion_sub_one d).symm,
            Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_levels hne]
      _ ≤ ∑ ℓ ∈ Finset.range (d - 1),
            (4 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card) * ((d - 1 - ℓ : ℕ) : ℝ) :=
          Finset.sum_le_sum fun ℓ hℓ ↦ (hlevel ℓ hℓ).trans_eq (by ring)
      _ = (4 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card) *
            ((∑ ℓ ∈ Finset.range (d - 1), (d - 1 - ℓ) : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
      _ = 4 * C * (nTilde : ℝ) * (p : ℝ) * nLogCost I.card * ((d * (d - 1) / 2 : ℕ) : ℝ) := by
          rw [sum_range_sub_eq_tri]
  linarith

/-- Coarse worst-case `MHABR` complexity bound:
`mhabrWork ≤ 9 * C * p ^ 2 * n ^ 2 * Real.log n * (d * (d - 1) / 2)`. -/
theorem mhabrWork_coarse_le {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : Dataset n p Y) (useReduction : Bool)
    (evalSplits : Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (heval : ∀ J d', (evalSplits J d').length ≤ p * (n + 1)) (hn : 2 ≤ n)
    (I : Finset (Fin n)) {d : ℕ} (hd : 2 ≤ d) :
    mhabrWork nodeCost D useReduction evalSplits I d ≤
      9 * C * (p : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * ((d * (d - 1) / 2 : ℕ) : ℝ) := by
  have hC := hb.1; have hlogn := Real.log_natCast_nonneg n
  have hcard : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hnLog : nLogCost I.card ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [← nLogCost_of_two_le hn]; exact nLogCost_mono hcard
  have hsucc : ((p * (n + 1) : ℕ) : ℝ) ≤ (p : ℝ) * ((3 / 2 : ℝ) * (n : ℝ)) := by
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      have : (2 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
        exact_mod_cast (by omega : 2 * (n + 1) ≤ 3 * n)
      linarith
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg p)
  refine (mhabrWork_le hb D useReduction evalSplits (Nat.mul_pos (NeZero.pos p) (by omega))
    heval I hd).trans ?_
  calc 6 * C * ((p * (n + 1) : ℕ) : ℝ) * (p : ℝ) * nLogCost I.card *
          ((d * (d - 1) / 2 : ℕ) : ℝ)
      ≤ 6 * C * ((p : ℝ) * ((3 / 2 : ℝ) * (n : ℝ))) * (p : ℝ) * ((n : ℝ) * Real.log (n : ℝ)) *
          ((d * (d - 1) / 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsucc (by positivity))
            (Nat.cast_nonneg p)) hnLog (nLogCost_nonneg I.card) (by positivity)) (by positivity)
    _ = 9 * C * (p : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) *
          ((d * (d - 1) / 2 : ℕ) : ℝ) := by ring

/-- Coarse worst-case `MHABR` bound instantiated on `allCandidateSplits D`. -/
theorem mhabrWork_allCandidateSplits_coarse_le {nodeCost : ℕ → ℕ → ℝ} {C : ℝ}
    (hb : HasRepeatedSortBound nodeCost C) (D : Dataset n p Y) (useReduction : Bool)
    (hn : 2 ≤ n) (I : Finset (Fin n)) {d : ℕ} (hd : 2 ≤ d) :
    mhabrWork nodeCost D useReduction (fun J _ ↦ allCandidateSplits D J) I d ≤
      9 * C * (p : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) * ((d * (d - 1) / 2 : ℕ) : ℝ) :=
  mhabrWork_coarse_le hb D useReduction (fun J _ ↦ allCandidateSplits D J)
    (fun J _ ↦ length_allCandidateSplits_le_mul_succ D J) hn I hd

end MhabrComplexity

/-! ### `Asymptotics.IsBigO` Corollaries -/

section BigOCorollaries

private lemma nLogCost_card_le_mul_log {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin n)) :
    nLogCost I.card ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rw [← nLogCost_of_two_le hn]
  exact nLogCost_mono (by simpa using Finset.card_le_univ I)

private lemma tri_cast_eq {d : ℕ} (hd : 2 ≤ d) :
    ((d * (d - 1) / 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  have heven : 2 ∣ d * (d - 1) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
  have hmul : ((d * (d - 1) / 2 : ℕ) : ℝ) * 2 = (d : ℝ) * ((d : ℝ) - 1) := by
    have h1 : ((d * (d - 1) / 2 : ℕ) : ℝ) * 2 = ((d * (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel heven
    rw [h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  linarith

/-- Asymptotic complexity of `CART`: $\mathcal{O}(p n d \log n)$ along $(n, p, d) \to \infty$. -/
theorem cartWork_isBigO {Y : Type*} [Fintype Y] [LinearOrder Y] [Nonempty Y]
    {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : ∀ n p : ℕ, Dataset n p Y) (I : ∀ n : ℕ, Finset (Fin n)) :
    (fun q : ℕ × ℕ × ℕ ↦
      if hp : q.2.1 = 0 then (0 : ℝ)
      else
        have : NeZero q.2.1 := ⟨hp⟩
        cartWork nodeCost (D q.1 q.2.1) (I q.1) q.2.2) =O[Filter.atTop]
      (fun q : ℕ × ℕ × ℕ ↦ (q.2.1 : ℝ) * (q.1 : ℝ) * (q.2.2 : ℝ) * Real.log (q.1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound C ((Filter.eventually_ge_atTop (2, 1, 0)).mono fun q hq ↦ ?_)
  rcases q with ⟨n, p, d⟩
  have hn : 2 ≤ n := hq.1; have hp : 1 ≤ p := hq.2.1; have hp0 : p ≠ 0 := by omega
  have : NeZero p := ⟨hp0⟩
  have hlogn := Real.log_natCast_nonneg n
  simp only [hp0, ↓reduceDIte, Real.norm_eq_abs,
    abs_of_nonneg (cartWork_nonneg hb.2.2.1 (D n p) (I n) d),
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) * (n : ℝ) * (d : ℝ) * Real.log (n : ℝ))]
  have hle := cartWork_le_n hb (D n p) (I n) d
  rw [nLogCost_of_two_le hn] at hle; linarith

/-- Uniform asymptotic complexity of `BR` when $\tilde{n} \ge 2$:
$\mathcal{O}(p n \log n \, \tilde{n}^{d-1})$ along $(n, p, d) \to \infty$. -/
theorem brWork_isBigO_of_two_le {Y : Type*} {nodeCost : ℕ → ℕ → ℝ} {C : ℝ}
    (hb : HasRepeatedSortBound nodeCost C) (D : ∀ n p : ℕ, Dataset n p Y)
    (evalSplits : ∀ n p : ℕ, Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (I : ∀ n : ℕ, Finset (Fin n)) (nTilde : ℕ → ℕ → ℕ)
    (hnTilde_ge : ∀ n p : ℕ, 2 ≤ n → 1 ≤ p → 2 ≤ nTilde n p)
    (heval : ∀ n p J d', (evalSplits n p J d').length ≤ nTilde n p) :
    (fun q : ℕ × ℕ × ℕ ↦
      brWork nodeCost (D q.1 q.2.1) (evalSplits q.1 q.2.1) (I q.1) q.2.2) =O[Filter.atTop]
      (fun q : ℕ × ℕ × ℕ ↦
        (q.2.1 : ℝ) * (q.1 : ℝ) * Real.log (q.1 : ℝ) * (nTilde q.1 q.2.1 : ℝ) ^ (q.2.2 - 1)) := by
  refine Asymptotics.IsBigO.of_bound (2 * C)
    ((Filter.eventually_ge_atTop (2, 1, 1)).mono fun q hq ↦ ?_)
  rcases q with ⟨n, p, d⟩
  have hn : 2 ≤ n := hq.1; have hp : 1 ≤ p := hq.2.1; have hd : 1 ≤ d := hq.2.2
  have hC := hb.1; have hlogn := Real.log_natCast_nonneg n
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (brWork_nonneg hb.2.2.1 (D n p) (evalSplits n p) (I n) d),
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) * (n : ℝ) * Real.log (n : ℝ) *
      (nTilde n p : ℝ) ^ (d - 1))]
  have hle := brWork_le_of_two_le hb (D n p) (evalSplits n p) (hnTilde_ge n p hn hp)
    (heval n p) (I n) hd
  exact (hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (nLogCost_card_le_mul_log hn (I n)) (by positivity)) (by positivity))).trans_eq (by ring)

/-- Fixed-depth asymptotic complexity of `BR` for `d ≥ 1` and `1 ≤ nTilde`:
$\mathcal{O}(p n \log n \, \tilde{n}^{d-1})$ along $(n, p) \to \infty$. -/
theorem brWork_isBigO_fixed_depth {Y : Type*} {nodeCost : ℕ → ℕ → ℝ} {C : ℝ}
    (hb : HasRepeatedSortBound nodeCost C) (D : ∀ n p : ℕ, Dataset n p Y)
    (evalSplits : ∀ n p : ℕ, Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (I : ∀ n : ℕ, Finset (Fin n)) (nTilde : ℕ → ℕ → ℕ)
    (hnTilde_pos : ∀ n p : ℕ, 2 ≤ n → 1 ≤ p → 1 ≤ nTilde n p)
    (heval : ∀ n p J d', (evalSplits n p J d').length ≤ nTilde n p) {d : ℕ} (hd : 1 ≤ d) :
    (fun q : ℕ × ℕ ↦ brWork nodeCost (D q.1 q.2) (evalSplits q.1 q.2) (I q.1) d) =O[Filter.atTop]
      (fun q : ℕ × ℕ ↦
        (q.2 : ℝ) * (q.1 : ℝ) * Real.log (q.1 : ℝ) * (nTilde q.1 q.2 : ℝ) ^ (d - 1)) := by
  refine Asymptotics.IsBigO.of_bound (C * (d : ℝ))
    ((Filter.eventually_ge_atTop (2, 1)).mono fun q hq ↦ ?_)
  rcases q with ⟨n, p⟩
  have hn : 2 ≤ n := hq.1; have hp : 1 ≤ p := hq.2
  have hC := hb.1; have hlogn := Real.log_natCast_nonneg n
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (brWork_nonneg hb.2.2.1 (D n p) (evalSplits n p) (I n) d),
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) * (n : ℝ) * Real.log (n : ℝ) *
      (nTilde n p : ℝ) ^ (d - 1))]
  have hle := brWork_le hb (D n p) (evalSplits n p) (hnTilde_pos n p hn hp) (heval n p) (I n) d
  exact (hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (nLogCost_card_le_mul_log hn (I n)) (by positivity)) (by positivity))).trans_eq (by ring)

/-- Coarse fixed-depth asymptotic complexity of `BR` for `d ≥ 1`:
$\mathcal{O}((pn)^d \log n)$ along $(n, p) \to \infty$. -/
theorem brWork_coarse_isBigO_fixed_depth {Y : Type*} {nodeCost : ℕ → ℕ → ℝ} {C : ℝ}
    (hb : HasRepeatedSortBound nodeCost C) (D : ∀ n p : ℕ, Dataset n p Y)
    (evalSplits : ∀ n p : ℕ, Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (I : ∀ n : ℕ, Finset (Fin n)) (heval : ∀ n p J d', (evalSplits n p J d').length ≤ p * (n + 1))
    {d : ℕ} (hd : 1 ≤ d) :
    (fun q : ℕ × ℕ ↦ brWork nodeCost (D q.1 q.2) (evalSplits q.1 q.2) (I q.1) d) =O[Filter.atTop]
      (fun q : ℕ × ℕ ↦ ((q.2 : ℝ) * (q.1 : ℝ)) ^ d * Real.log (q.1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 * C * (2 : ℝ) ^ (d - 1))
    ((Filter.eventually_ge_atTop (2, 1)).mono fun q hq ↦ ?_)
  rcases q with ⟨n, p⟩
  have hn : 2 ≤ n := hq.1; have hp : 1 ≤ p := hq.2; have hlogn := Real.log_natCast_nonneg n
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (brWork_nonneg hb.2.2.1 (D n p) (evalSplits n p) (I n) d),
    abs_of_nonneg (by positivity : 0 ≤ ((p : ℝ) * (n : ℝ)) ^ d * Real.log (n : ℝ))]
  exact (brWork_coarse_le hb (D n p) (evalSplits n p) (heval n p) hp hn (I n) hd).trans_eq
    (by rw [mul_pow]; ring)

/-- Asymptotic complexity of `MHABR`:
$\mathcal{O}(\tilde{n} p n \log n \, \frac{d(d-1)}{2})$ along $(n, p, d) \to \infty$. -/
theorem mhabrWork_isBigO {Y : Type*} [Fintype Y] [LinearOrder Y] [Nonempty Y]
    {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : ∀ n p : ℕ, Dataset n p Y) (useReduction : Bool)
    (evalSplits : ∀ n p : ℕ, Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (I : ∀ n : ℕ, Finset (Fin n)) (nTilde : ℕ → ℕ → ℕ)
    (hnTilde_pos : ∀ n p : ℕ, 2 ≤ n → 1 ≤ p → 1 ≤ nTilde n p)
    (heval : ∀ n p J d', (evalSplits n p J d').length ≤ nTilde n p) :
    (fun q : ℕ × ℕ × ℕ ↦
      if hp : q.2.1 = 0 then (0 : ℝ)
      else
        have : NeZero q.2.1 := ⟨hp⟩
        mhabrWork nodeCost (D q.1 q.2.1) useReduction (evalSplits q.1 q.2.1) (I q.1) q.2.2)
      =O[Filter.atTop]
      (fun q : ℕ × ℕ × ℕ ↦
        (nTilde q.1 q.2.1 : ℝ) * (q.2.1 : ℝ) * (q.1 : ℝ) * Real.log (q.1 : ℝ) *
          ((q.2.2 : ℝ) * ((q.2.2 : ℝ) - 1) / 2)) := by
  refine Asymptotics.IsBigO.of_bound (6 * C)
    ((Filter.eventually_ge_atTop (2, 1, 2)).mono fun q hq ↦ ?_)
  rcases q with ⟨n, p, d⟩
  have hn : 2 ≤ n := hq.1; have hp : 1 ≤ p := hq.2.1; have hd : 2 ≤ d := hq.2.2
  have hp0 : p ≠ 0 := by omega
  have : NeZero p := ⟨hp0⟩
  have hC := hb.1; have hlogn := Real.log_natCast_nonneg n
  have hd_sub : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  simp only [hp0, ↓reduceDIte, Real.norm_eq_abs,
    abs_of_nonneg (mhabrWork_nonneg hb.2.2.1 (D n p) useReduction (evalSplits n p) (I n) d),
    abs_of_nonneg (by positivity : 0 ≤ (nTilde n p : ℝ) * (p : ℝ) * (n : ℝ) * Real.log (n : ℝ) *
      ((d : ℝ) * ((d : ℝ) - 1) / 2))]
  have hle := mhabrWork_le hb (D n p) useReduction (evalSplits n p) (hnTilde_pos n p hn hp)
    (heval n p) (I n) hd
  exact (hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (nLogCost_card_le_mul_log hn (I n)) (by positivity)) (by positivity))).trans_eq
    (by rw [tri_cast_eq hd]; ring)

/-- Coarse worst-case asymptotic complexity of `MHABR`:
$\mathcal{O}(p^2 n^2 \log n \, \frac{d(d-1)}{2})$ along $(n, p, d) \to \infty$. -/
theorem mhabrWork_coarse_isBigO {Y : Type*} [Fintype Y] [LinearOrder Y] [Nonempty Y]
    {nodeCost : ℕ → ℕ → ℝ} {C : ℝ} (hb : HasRepeatedSortBound nodeCost C)
    (D : ∀ n p : ℕ, Dataset n p Y) (useReduction : Bool)
    (evalSplits : ∀ n p : ℕ, Finset (Fin n) → ℕ → List (Fin p × ℕ))
    (I : ∀ n : ℕ, Finset (Fin n)) (heval : ∀ n p J d', (evalSplits n p J d').length ≤ p * (n + 1)) :
    (fun q : ℕ × ℕ × ℕ ↦
      if hp : q.2.1 = 0 then (0 : ℝ)
      else
        have : NeZero q.2.1 := ⟨hp⟩
        mhabrWork nodeCost (D q.1 q.2.1) useReduction (evalSplits q.1 q.2.1) (I q.1) q.2.2)
      =O[Filter.atTop]
      (fun q : ℕ × ℕ × ℕ ↦
        (q.2.1 : ℝ) ^ 2 * (q.1 : ℝ) ^ 2 * Real.log (q.1 : ℝ) *
          ((q.2.2 : ℝ) * ((q.2.2 : ℝ) - 1) / 2)) := by
  refine Asymptotics.IsBigO.of_bound (9 * C)
    ((Filter.eventually_ge_atTop (2, 1, 2)).mono fun q hq ↦ ?_)
  rcases q with ⟨n, p, d⟩
  have hn : 2 ≤ n := hq.1; have hp : 1 ≤ p := hq.2.1; have hd : 2 ≤ d := hq.2.2
  have hp0 : p ≠ 0 := by omega
  have : NeZero p := ⟨hp0⟩
  have hlogn := Real.log_natCast_nonneg n
  have hd_sub : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  simp only [hp0, ↓reduceDIte, Real.norm_eq_abs,
    abs_of_nonneg (mhabrWork_nonneg hb.2.2.1 (D n p) useReduction (evalSplits n p) (I n) d),
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) *
      ((d : ℝ) * ((d : ℝ) - 1) / 2))]
  exact (mhabrWork_coarse_le hb (D n p) useReduction (evalSplits n p) (heval n p) hn (I n)
    hd).trans_eq (by rw [tri_cast_eq hd]; ring)

end BigOCorollaries

end Papers.arxiv_2609_38194
