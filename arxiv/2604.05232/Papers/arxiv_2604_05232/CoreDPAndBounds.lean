module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Thiago A. de Queiroz,
   Rafael C. S. Schouery, "Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A
   new state-of-the-art solver", arXiv:2604.05232, https://arxiv.org/abs/2604.05232. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2604_05232.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core-Based Dynamic Programming, Binary Decomposition, and Upper Bounds

Formalizes Sections 2, 3, and 4.1 of
*Solving Hard Instances from Knapsack and Bounded Knapsack Problems: A new state-of-the-art
solver* (`arXiv:2604.05232`, `main.tex`).

## Main definitions

* `Papers.arxiv_2604_05232.coreDP`: the core-based dynamic programming recurrence `dp_A(i, w)`
  over an arbitrary item permutation `A` (`main.tex:128-135`).
* `Papers.arxiv_2604_05232.binaryDecomposition`: binary bucket decomposition
  `M = {1, 2, ..., 2^h, a}` of an availability `d` (`main.tex:151-153`, Remark 2).
* `Papers.arxiv_2604_05232.BKPInstance.weakUpperBoundUnfixed`: constant-time Dembo–Hammer /
  Pisinger unfixed availability vector `u_i` using the corrected 2x2 determinant `det2`
  (`main.tex:241-247`, eq. (6)).

## Main results

* `Papers.arxiv_2604_05232.coreDP_complete` and `coreDP_sound`: for any permutation `A` and
  break item `b` with `ŵ ≤ W`, `dp_A(n, W)` equals the optimal BKP value (`main.tex:135`).
* `Papers.arxiv_2604_05232.binaryDecomposition_subset_sum` and `binaryDecomposition_length`:
  every `0 ≤ k ≤ d` is a subset sum of `binaryDecomposition d`, which has length `⌈log₂(d+1)⌉`
  for `d ≥ 1` (Remark 2, `main.tex:151-153`).
* `Papers.arxiv_2604_05232.BKPInstance.lpBreakSol_isFracFeasible` and `fracProfit_le_lpOptValue`:
  optimality of the fractional break solution `x^LP` for FBKP (`main.tex:225-231`, eq. (5)).
* `Papers.arxiv_2604_05232.BKPInstance.fracProfit_le_weakUpperBound_left`,
  `fracProfit_le_weakUpperBound_right`, and `weakUpperBoundUnfixed_validUnfixed`: validity of
  the weak upper bound `WB(i, e)` and determinant fixing formula (`main.tex:236-247`).
* `Papers.arxiv_2604_05232.completion_profit_le_stateLPBoundOpt`: soundness of the state-based
  LP upper bound `B(s)` (`main.tex:255-266`, eq. (7)).
* `Papers.arxiv_2604_05232.maxStateCapacity_valid` and `minStateProfit_valid`: soundness of the
  dynamic maximum state capacity `W_max` and minimum state profit bounds (`main.tex:294-298`).
-/

public section

namespace Papers.arxiv_2604_05232

/-! ### Section 2: Core-Based Dynamic Programming Recurrence (`main.tex:128-135`) -/

/-- Core-based dynamic programming recurrence `dp_A(i, w)` (`main.tex:128-135`).
Starting from the break solution `(p̂, ŵ)` at `i = 0` for all `ŵ ≤ w ≤ 2W`, step `i + 1`
processes item `A[i]` by choosing `0 ≤ k ≤ d_{A[i]}` copies with predecessor weight in
`[0, 2W]`. -/
noncomputable def coreDP {n : ℕ} (inst : BKPInstance n) (b : Fin n) (A : Equiv.Perm (Fin n)) :
    ℕ → ℕ → WithBot ℤ
  | 0, w =>
    if inst.breakWeight b ≤ w ∧ w ≤ 2 * inst.capacity then
      ((inst.breakProfit b : ℤ) : WithBot ℤ)
    else
      ⊥
  | i + 1, w =>
    if hi : i < n then
      let item := A ⟨i, hi⟩
      (Finset.range (inst.avail item + 1)).sup fun k ↦
        let prevW : ℤ := (w : ℤ) - (k : ℤ) * inst.modWeight b item
        if 0 ≤ prevW ∧ prevW ≤ (2 * inst.capacity : ℤ) then
          match coreDP inst b A i prevW.toNat with
          | ⊥ => ⊥
          | (v : ℤ) => ((v + (k : ℤ) * inst.modProfit b item : ℤ) : WithBot ℤ)
        else
          ⊥
    else
      coreDP inst b A i w

/-- A step-`i` choice `k` with valid predecessor weight gives a lower bound on `coreDP`. -/
private theorem coreDP_step_ge {n : ℕ} (inst : BKPInstance n) (b : Fin n)
    (A : Equiv.Perm (Fin n)) {i w k : ℕ} (hi : i < n) (hk : k ≤ inst.avail (A ⟨i, hi⟩))
    {prevW : ℤ} (hprev : prevW = (w : ℤ) - (k : ℤ) * inst.modWeight b (A ⟨i, hi⟩))
    (h0 : 0 ≤ prevW) (h2W : prevW ≤ (2 * inst.capacity : ℤ))
    {v : ℤ} (hv : (v : WithBot ℤ) ≤ coreDP inst b A i prevW.toNat) :
    ((v + (k : ℤ) * inst.modProfit b (A ⟨i, hi⟩) : ℤ) : WithBot ℤ) ≤
      coreDP inst b A (i + 1) w := by
  simp only [coreDP, hi, ↓reduceDIte]
  have hkMem : k ∈ Finset.range (inst.avail (A ⟨i, hi⟩) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  let f : ℕ → WithBot ℤ := fun k' ↦
    if 0 ≤ (w : ℤ) - (k' : ℤ) * inst.modWeight b (A ⟨i, hi⟩) ∧
        (w : ℤ) - (k' : ℤ) * inst.modWeight b (A ⟨i, hi⟩) ≤ (2 * inst.capacity : ℤ) then
      match coreDP inst b A i ((w : ℤ) - (k' : ℤ) * inst.modWeight b (A ⟨i, hi⟩)).toNat with
      | ⊥ => ⊥
      | (v' : ℤ) => ((v' + (k' : ℤ) * inst.modProfit b (A ⟨i, hi⟩) : ℤ) : WithBot ℤ)
    else ⊥
  refine le_trans ?_ (Finset.le_sup (f := f) hkMem)
  dsimp only [f]
  rw [← hprev]
  simp only [h0, h2W, and_self, ↓reduceIte]
  cases hval : coreDP inst b A i prevW.toNat with
  | bot =>
    rw [hval] at hv
    exact absurd hv (by simp)
  | coe v' =>
    rw [hval] at hv
    have hv' : v ≤ v' := WithBot.coe_le_coe.mp hv
    exact WithBot.coe_le_coe.mpr (by linarith)

/-- Partial integer sum over the first `m` indices of permutation `A`. -/
private def prefixSum {n : ℕ} (f : Fin n → ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m), f j

private theorem prefixSum_zero {n : ℕ} (f : Fin n → ℤ) : prefixSum f 0 = 0 := by
  simp [prefixSum]

private theorem prefixSum_succ {n : ℕ} (f : Fin n → ℤ) {m : ℕ} (hm : m < n) :
    prefixSum f (m + 1) = prefixSum f m + f ⟨m, hm⟩ := by
  unfold prefixSum
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin n ↦ j.val < m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < m) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem, add_comm]

private theorem prefixSum_full {n : ℕ} (f : Fin n → ℤ) : prefixSum f n = ∑ j : Fin n, f j := by
  unfold prefixSum
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j
    simp
  rw [hfilt]

/-- Helper identity decomposing `totalWeight x` relative to `breakWeight b` using `modWeight`. -/
private theorem totalWeight_eq_breakWeight_add_modWeight {n : ℕ} (inst : BKPInstance n)
    (b : Fin n) {x : Fin n → ℕ} (hx : ∀ i, x i ≤ inst.avail i) :
    (inst.totalWeight x : ℤ) = (inst.breakWeight b : ℤ) +
      ∑ i : Fin n,
        ((if i < b then inst.avail i - x i else x i : ℕ) : ℤ) * inst.modWeight b i := by
  rw [inst.totalWeight_eq_sum, inst.breakWeight_eq_sum, BKPInstance.leftItems_eq_filter]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)
    (fun i ↦ ((if i < b then inst.avail i - x i else x i : ℕ) : ℤ) * inst.modWeight b i)]
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)
    (fun i ↦ (inst.weight i : ℤ) * (x i : ℤ))]
  have hL : (∑ i ∈ Finset.univ.filter (· < b), (inst.weight i : ℤ) * (x i : ℤ)) =
      (∑ i ∈ Finset.univ.filter (· < b), (inst.avail i : ℤ) * (inst.weight i : ℤ)) +
      ∑ i ∈ Finset.univ.filter (· < b),
        (if i < b then ((inst.avail i - x i : ℕ) : ℤ) else (x i : ℤ)) * inst.modWeight b i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < b := (Finset.mem_filter.mp hi).2
    simp only [hlt, ↓reduceIte, inst.modWeight_of_lt hlt]
    have hsub : ((inst.avail i - x i : ℕ) : ℤ) = (inst.avail i : ℤ) - (x i : ℤ) :=
      Int.ofNat_sub (hx i)
    rw [hsub]
    ring
  have hR : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.weight i : ℤ) * (x i : ℤ)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b),
        (if i < b then ((inst.avail i - x i : ℕ) : ℤ) else (x i : ℤ)) * inst.modWeight b i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge : b ≤ i := not_lt.mp (Finset.mem_filter.mp hi).2
    have hnlt : ¬ i < b := not_lt.mpr hge
    simp only [hnlt, ↓reduceIte, inst.modWeight_of_ge hge]
    ring
  linarith

/-- Helper identity decomposing `totalProfit x` relative to `breakProfit b` using `modProfit`. -/
private theorem totalProfit_eq_breakProfit_add_modProfit {n : ℕ} (inst : BKPInstance n)
    (b : Fin n) {x : Fin n → ℕ} (hx : ∀ i, x i ≤ inst.avail i) :
    (inst.totalProfit x : ℤ) = (inst.breakProfit b : ℤ) +
      ∑ i : Fin n,
        ((if i < b then inst.avail i - x i else x i : ℕ) : ℤ) * inst.modProfit b i := by
  rw [inst.totalProfit_eq_sum, inst.breakProfit_eq_sum, BKPInstance.leftItems_eq_filter]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)
    (fun i ↦ ((if i < b then inst.avail i - x i else x i : ℕ) : ℤ) * inst.modProfit b i)]
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)
    (fun i ↦ (inst.profit i : ℤ) * (x i : ℤ))]
  have hL : (∑ i ∈ Finset.univ.filter (· < b), (inst.profit i : ℤ) * (x i : ℤ)) =
      (∑ i ∈ Finset.univ.filter (· < b), (inst.avail i : ℤ) * (inst.profit i : ℤ)) +
      ∑ i ∈ Finset.univ.filter (· < b),
        (if i < b then ((inst.avail i - x i : ℕ) : ℤ) else (x i : ℤ)) * inst.modProfit b i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < b := (Finset.mem_filter.mp hi).2
    simp only [hlt, ↓reduceIte, inst.modProfit_of_lt hlt]
    have hsub : ((inst.avail i - x i : ℕ) : ℤ) = (inst.avail i : ℤ) - (x i : ℤ) :=
      Int.ofNat_sub (hx i)
    rw [hsub]
    ring
  have hR : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.profit i : ℤ) * (x i : ℤ)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b),
        (if i < b then ((inst.avail i - x i : ℕ) : ℤ) else (x i : ℤ)) * inst.modProfit b i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge : b ≤ i := not_lt.mp (Finset.mem_filter.mp hi).2
    have hnlt : ¬ i < b := not_lt.mpr hge
    simp only [hnlt, ↓reduceIte, inst.modProfit_of_ge hge]
    ring
  linarith

/-- Completeness of the core-based DP recurrence (`main.tex:128-135`): for any permutation `A`
and any break item `b` with `ŵ ≤ W`, every feasible BKP solution `x` satisfies
`totalProfit x ≤ dp_A(n, W)`. -/
theorem coreDP_complete {n : ℕ} (inst : BKPInstance n) (b : Fin n)
    (hbw : inst.breakWeight b ≤ inst.capacity) (A : Equiv.Perm (Fin n))
    {x : Fin n → ℕ} (hx : inst.IsFeasible x) :
    ((inst.totalProfit x : ℤ) : WithBot ℤ) ≤ coreDP inst b A n inst.capacity := by
  let k : Fin n → ℕ := fun i ↦ if i < b then inst.avail i - x i else x i
  have hk_le : ∀ i, k i ≤ inst.avail i := fun i ↦ by
    dsimp [k]
    split_ifs
    · exact Nat.sub_le _ _
    · exact hx.1 i
  let w0 : ℕ := inst.breakWeight b + (inst.capacity - inst.totalWeight x)
  let dw : Fin n → ℤ := fun j ↦ (k (A j) : ℤ) * inst.modWeight b (A j)
  let dp : Fin n → ℤ := fun j ↦ (k (A j) : ℤ) * inst.modProfit b (A j)
  have htotW := totalWeight_eq_breakWeight_add_modWeight inst b hx.1
  have htotP := totalProfit_eq_breakProfit_add_modProfit inst b hx.1
  have hsum_dw : ∑ j : Fin n, dw j = ∑ i : Fin n, (k i : ℤ) * inst.modWeight b i :=
    Equiv.sum_comp A (fun i ↦ (k i : ℤ) * inst.modWeight b i)
  have hsum_dp : ∑ j : Fin n, dp j = ∑ i : Fin n, (k i : ℤ) * inst.modProfit b i :=
    Equiv.sum_comp A (fun i ↦ (k i : ℤ) * inst.modProfit b i)
  have hrem_bound : ∀ m ≤ n,
      0 ≤ (w0 : ℤ) + prefixSum dw m ∧ (w0 : ℤ) + prefixSum dw m ≤ (2 * inst.capacity : ℤ) := by
    intro m _
    let S := Finset.univ.filter (fun j : Fin n ↦ j.val < m)
    have hsplit : (w0 : ℤ) + prefixSum dw m = (inst.capacity : ℤ) -
        ∑ j ∈ Finset.univ \ S, dw j := by
      have hfull : prefixSum dw m + ∑ j ∈ Finset.univ \ S, dw j = ∑ j : Fin n, dw j := by
        unfold prefixSum
        exact Finset.sum_add_sum_compl S dw
      have hw0_eq : (w0 : ℤ) = (inst.breakWeight b : ℤ) + (inst.capacity : ℤ) -
          (inst.totalWeight x : ℤ) := by
        dsimp [w0]
        have hle : inst.totalWeight x ≤ inst.capacity := hx.2
        omega
      linarith
    have hlow : ∑ j ∈ Finset.univ \ S, dw j ≤ (inst.capacity : ℤ) := by
      calc ∑ j ∈ Finset.univ \ S, dw j
          ≤ ∑ j ∈ (Finset.univ \ S).filter (fun j ↦ b ≤ A j), dw j := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ \ S) (fun j ↦ b ≤ A j) dw]
            have hneg : ∑ j ∈ (Finset.univ \ S).filter (fun j ↦ ¬ b ≤ A j), dw j ≤ 0 := by
              refine Finset.sum_nonpos fun j hj ↦ ?_
              have hlt : A j < b := not_le.mp (Finset.mem_filter.mp hj).2
              dsimp [dw]
              rw [inst.modWeight_of_lt hlt]
              have h0 : (0 : ℤ) ≤ (k (A j) : ℤ) * (inst.weight (A j) : ℤ) := by positivity
              linarith
            linarith
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ b ≤ A j), dw j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
            · intro j hj _
              have hge : b ≤ A j := (Finset.mem_filter.mp hj).2
              dsimp [dw]
              rw [inst.modWeight_of_ge hge]
              positivity
        _ ≤ (inst.totalWeight x : ℤ) := by
            have hle_tot : (∑ j ∈ Finset.univ.filter (fun j ↦ b ≤ A j),
                ((inst.weight (A j) : ℤ) * (x (A j) : ℤ))) ≤
                ∑ j : Fin n, ((inst.weight (A j) : ℤ) * (x (A j) : ℤ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
              intro j _ _; positivity
            have heq1 : ∑ j ∈ Finset.univ.filter (fun j ↦ b ≤ A j), dw j =
                ∑ j ∈ Finset.univ.filter (fun j ↦ b ≤ A j),
                  ((inst.weight (A j) : ℤ) * (x (A j) : ℤ)) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hge : b ≤ A j := (Finset.mem_filter.mp hj).2
              have hnlt : ¬ A j < b := not_lt.mpr hge
              dsimp [dw, k]
              simp only [hnlt, ↓reduceIte, inst.modWeight_of_ge hge]
              ring
            have heq2 : ∑ j : Fin n, ((inst.weight (A j) : ℤ) * (x (A j) : ℤ)) =
                (inst.totalWeight x : ℤ) := by
              rw [Equiv.sum_comp A (fun i ↦ (inst.weight i : ℤ) * (x i : ℤ)),
                inst.totalWeight_eq_sum]
              push_cast
              rfl
            linarith
        _ ≤ (inst.capacity : ℤ) := Int.ofNat_le.mpr hx.2
    have hhigh : -(inst.capacity : ℤ) ≤ ∑ j ∈ Finset.univ \ S, dw j := by
      have hge_neg : -(inst.breakWeight b : ℤ) ≤ ∑ j ∈ Finset.univ \ S, dw j := by
        calc -(inst.breakWeight b : ℤ)
            ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ A j < b), dw j := by
              have hbw_eq : (inst.breakWeight b : ℤ) =
                  ∑ j ∈ Finset.univ.filter (fun j ↦ A j < b),
                    ((inst.avail (A j) : ℤ) * (inst.weight (A j) : ℤ)) := by
                rw [Finset.sum_filter]
                rw [Equiv.sum_comp A
                  (fun i ↦ if i < b then (inst.avail i : ℤ) * (inst.weight i : ℤ) else 0)]
                rw [← Finset.sum_filter, inst.breakWeight_eq_sum, BKPInstance.leftItems_eq_filter]
                push_cast
                rfl
              rw [hbw_eq, ← Finset.sum_neg_distrib]
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hlt : A j < b := (Finset.mem_filter.mp hj).2
              dsimp [dw]
              rw [inst.modWeight_of_lt hlt]
              have hk' : (k (A j) : ℤ) ≤ (inst.avail (A j) : ℤ) := Int.ofNat_le.mpr (hk_le (A j))
              have hw' : (0 : ℤ) ≤ (inst.weight (A j) : ℤ) := Int.natCast_nonneg _
              nlinarith
          _ ≤ ∑ j ∈ (Finset.univ \ S).filter (fun j ↦ A j < b), dw j := by
              rw [← Finset.sum_sdiff (s₁ := (Finset.univ \ S).filter (fun j ↦ A j < b))
                (s₂ := Finset.univ.filter (fun j ↦ A j < b))
                (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
              have hneg : ∑ j ∈ Finset.univ.filter (fun j ↦ A j < b) \
                  (Finset.univ \ S).filter (fun j ↦ A j < b), dw j ≤ 0 := by
                refine Finset.sum_nonpos fun j hj ↦ ?_
                have hlt : A j < b := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
                dsimp [dw]
                rw [inst.modWeight_of_lt hlt]
                have h0 : (0 : ℤ) ≤ (k (A j) : ℤ) * (inst.weight (A j) : ℤ) := by positivity
                linarith
              linarith
          _ ≤ ∑ j ∈ Finset.univ \ S, dw j := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ \ S) (fun j ↦ A j < b) dw]
              have hpos : 0 ≤ ∑ j ∈ (Finset.univ \ S).filter (fun j ↦ ¬ A j < b), dw j := by
                refine Finset.sum_nonneg fun j hj ↦ ?_
                have hge : b ≤ A j := not_lt.mp (Finset.mem_filter.mp hj).2
                dsimp [dw]
                rw [inst.modWeight_of_ge hge]
                positivity
              linarith
      have hbw_z : (inst.breakWeight b : ℤ) ≤ (inst.capacity : ℤ) := Int.ofNat_le.mpr hbw
      linarith
    constructor <;> linarith
  have hind : ∀ m ≤ n,
      (((inst.breakProfit b : ℤ) + prefixSum dp m : ℤ) : WithBot ℤ) ≤
        coreDP inst b A m ((w0 : ℤ) + prefixSum dw m).toNat := by
    intro m hm
    induction m with
    | zero =>
      simp only [prefixSum_zero, add_zero, Int.toNat_natCast, coreDP]
      have hw0_lo : inst.breakWeight b ≤ w0 := Nat.le_add_right _ _
      have hw0_hi : w0 ≤ 2 * inst.capacity := by dsimp [w0]; omega
      simp only [hw0_lo, hw0_hi, and_self, ↓reduceIte, le_rfl]
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      have ih' := ih (Nat.le_of_lt hm_lt)
      have hb_m := hrem_bound m (Nat.le_of_lt hm_lt)
      have hb_s := hrem_bound (m + 1) hm
      rw [prefixSum_succ dp hm_lt, prefixSum_succ dw hm_lt]
      have hcast_w : ((((w0 : ℤ) + (prefixSum dw m + dw ⟨m, hm_lt⟩)).toNat : ℕ) : ℤ) =
          (w0 : ℤ) + (prefixSum dw m + dw ⟨m, hm_lt⟩) := Int.toNat_of_nonneg (by
        rw [← prefixSum_succ dw hm_lt]; exact hb_s.1)
      have hprev : (w0 : ℤ) + prefixSum dw m =
          (((w0 : ℤ) + (prefixSum dw m + dw ⟨m, hm_lt⟩)).toNat : ℤ) - dw ⟨m, hm_lt⟩ := by
        linarith
      have hstep := coreDP_step_ge inst b A hm_lt (hk_le (A ⟨m, hm_lt⟩)) hprev hb_m.1 hb_m.2 ih'
      simpa only [dp, add_assoc] using hstep
  have hfinal := hind n le_rfl
  rw [prefixSum_full dp, prefixSum_full dw, hsum_dp, hsum_dw] at hfinal
  have hw_eq : ((w0 : ℤ) + ∑ i : Fin n, (k i : ℤ) * inst.modWeight b i).toNat = inst.capacity := by
    have hle : inst.totalWeight x ≤ inst.capacity := hx.2
    have hsum_eq : (w0 : ℤ) + ∑ i : Fin n, (k i : ℤ) * inst.modWeight b i =
        (inst.capacity : ℤ) := by
      dsimp only [w0, k]
      omega
    rw [hsum_eq]
    exact Int.toNat_natCast inst.capacity
  rw [hw_eq, ← htotP] at hfinal
  exact hfinal

/-- Soundness invariant of `coreDP`: any finite lower bound `v ≤ dp_A(m, w)` is witnessed by a
starting weight `w₀ ∈ [ŵ, 2W]` and item copy counts `k_j ≤ d_{A[j]}` for `j < m`. -/
private theorem coreDP_sound_aux {n : ℕ} (inst : BKPInstance n) (b : Fin n)
    (A : Equiv.Perm (Fin n)) :
    ∀ (m : ℕ) (_ : m ≤ n) (w : ℕ) (v : ℤ),
      (v : WithBot ℤ) ≤ coreDP inst b A m w →
      ∃ (w0 : ℕ) (k : Fin n → ℕ),
        inst.breakWeight b ≤ w0 ∧ w0 ≤ 2 * inst.capacity ∧
        (∀ j, k j ≤ inst.avail (A j)) ∧
        (w : ℤ) = (w0 : ℤ) + prefixSum (fun j ↦ (k j : ℤ) * inst.modWeight b (A j)) m ∧
        v ≤ (inst.breakProfit b : ℤ) +
          prefixSum (fun j ↦ (k j : ℤ) * inst.modProfit b (A j)) m := by
  intro m
  induction m with
  | zero =>
    intro _ w v hv
    simp only [coreDP] at hv
    split_ifs at hv with hw
    · refine ⟨w, fun _ ↦ 0, hw.1, hw.2, fun _ ↦ Nat.zero_le _, ?_, ?_⟩
      · simp [prefixSum_zero]
      · simp only [prefixSum_zero, add_zero]
        exact WithBot.coe_le_coe.mp hv
    · exact absurd hv (by simp)
  | succ m ih =>
    intro hm w v hv
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    simp only [coreDP, hm_lt, ↓reduceDIte] at hv
    have hne : (Finset.range (inst.avail (A ⟨m, hm_lt⟩) + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    let f : ℕ → WithBot ℤ := fun km ↦
      let prevW : ℤ := (w : ℤ) - (km : ℤ) * inst.modWeight b (A ⟨m, hm_lt⟩)
      if 0 ≤ prevW ∧ prevW ≤ (2 * inst.capacity : ℤ) then
        match coreDP inst b A m prevW.toNat with
        | ⊥ => ⊥
        | (v' : ℤ) => ((v' + (km : ℤ) * inst.modProfit b (A ⟨m, hm_lt⟩) : ℤ) : WithBot ℤ)
      else ⊥
    obtain ⟨km, hkm_mem, hmax⟩ :=
      Finset.exists_max_image (Finset.range (inst.avail (A ⟨m, hm_lt⟩) + 1)) f hne
    have hsup : (Finset.range (inst.avail (A ⟨m, hm_lt⟩) + 1)).sup f ≤ f km :=
      Finset.sup_le fun x hx ↦ hmax x hx
    have hkm_le : (v : WithBot ℤ) ≤ f km := le_trans hv hsup
    have hkm_le_avail : km ≤ inst.avail (A ⟨m, hm_lt⟩) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hkm_mem)
    dsimp only [f] at hkm_le
    split_ifs at hkm_le with hprev
    · cases hval : coreDP inst b A m
          ((w : ℤ) - (km : ℤ) * inst.modWeight b (A ⟨m, hm_lt⟩)).toNat with
      | bot =>
        rw [hval] at hkm_le
        exact absurd hkm_le (by simp)
      | coe v' =>
        rw [hval] at hkm_le
        have hv_le : v ≤ v' + (km : ℤ) * inst.modProfit b (A ⟨m, hm_lt⟩) :=
          WithBot.coe_le_coe.mp hkm_le
        obtain ⟨w0, k, hw0_lo, hw0_hi, hk_le, hprevW_eq, hv'_le⟩ :=
          ih (Nat.le_of_lt hm_lt)
            ((w : ℤ) - (km : ℤ) * inst.modWeight b (A ⟨m, hm_lt⟩)).toNat v' (by rw [hval])
        let k' : Fin n → ℕ := fun j ↦ if j = ⟨m, hm_lt⟩ then km else k j
        have hk'_le : ∀ j, k' j ≤ inst.avail (A j) := fun j ↦ by
          dsimp [k']
          split_ifs with hj
          · rw [hj]; exact hkm_le_avail
          · exact hk_le j
        have hprefW : prefixSum (fun j ↦ (k' j : ℤ) * inst.modWeight b (A j)) m =
            prefixSum (fun j ↦ (k j : ℤ) * inst.modWeight b (A j)) m := by
          unfold prefixSum
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne_j : j ≠ ⟨m, hm_lt⟩ := by
            intro h
            have hlt : j.val < m := (Finset.mem_filter.mp hj).2
            rw [h] at hlt
            exact lt_irrefl _ hlt
          simp [k', hne_j]
        have hprefP : prefixSum (fun j ↦ (k' j : ℤ) * inst.modProfit b (A j)) m =
            prefixSum (fun j ↦ (k j : ℤ) * inst.modProfit b (A j)) m := by
          unfold prefixSum
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne_j : j ≠ ⟨m, hm_lt⟩ := by
            intro h
            have hlt : j.val < m := (Finset.mem_filter.mp hj).2
            rw [h] at hlt
            exact lt_irrefl _ hlt
          simp [k', hne_j]
        refine ⟨w0, k', hw0_lo, hw0_hi, hk'_le, ?_, ?_⟩
        · rw [prefixSum_succ _ hm_lt, hprefW]
          have htoNat :
              ((((w : ℤ) - (km : ℤ) * inst.modWeight b (A ⟨m, hm_lt⟩)).toNat : ℕ) : ℤ) =
              (w : ℤ) - (km : ℤ) * inst.modWeight b (A ⟨m, hm_lt⟩) :=
            Int.toNat_of_nonneg hprev.1
          simp only [k', ↓reduceIte]
          linarith
        · rw [prefixSum_succ _ hm_lt, hprefP]
          simp only [k', ↓reduceIte]
          linarith
    · exact absurd hkm_le (by simp)

/-- Soundness of the core-based DP recurrence (`main.tex:128-135`): if `v ≤ dp_A(n, W)`, then
there exists a feasible BKP solution `x` with `v ≤ totalProfit x`. -/
theorem coreDP_sound {n : ℕ} (inst : BKPInstance n) (b : Fin n) (A : Equiv.Perm (Fin n))
    {v : ℤ} (hv : (v : WithBot ℤ) ≤ coreDP inst b A n inst.capacity) :
    ∃ x : Fin n → ℕ, inst.IsFeasible x ∧ v ≤ (inst.totalProfit x : ℤ) := by
  obtain ⟨w0, k, hw0_lo, _, hk_le, hw_eq, hv_le⟩ :=
    coreDP_sound_aux inst b A n le_rfl inst.capacity v hv
  let x : Fin n → ℕ := fun i ↦ if i < b then inst.avail i - k (A.symm i) else k (A.symm i)
  have hx_avail : ∀ i, x i ≤ inst.avail i := fun i ↦ by
    dsimp [x]
    split_ifs
    · exact Nat.sub_le _ _
    · simpa using hk_le (A.symm i)
  have hre : ∀ i, (if i < b then inst.avail i - x i else x i) = k (A.symm i) := fun i ↦ by
    dsimp [x]
    split_ifs with hi
    · exact Nat.sub_sub_self (by simpa using hk_le (A.symm i))
    · rfl
  have htotW := totalWeight_eq_breakWeight_add_modWeight inst b hx_avail
  have htotP := totalProfit_eq_breakProfit_add_modProfit inst b hx_avail
  have hsumW : prefixSum (fun j ↦ (k j : ℤ) * inst.modWeight b (A j)) n =
      ∑ i : Fin n, ((if i < b then inst.avail i - x i else x i : ℕ) : ℤ) * inst.modWeight b i := by
    rw [prefixSum_full]
    calc ∑ j : Fin n, (k j : ℤ) * inst.modWeight b (A j)
        = ∑ i : Fin n, (k (A.symm i) : ℤ) * inst.modWeight b i := by
          simpa using (Equiv.sum_comp A (fun i ↦ (k (A.symm i) : ℤ) * inst.modWeight b i))
      _ = ∑ i : Fin n,
            ((if i < b then inst.avail i - x i else x i : ℕ) : ℤ) * inst.modWeight b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hre i]
  have hsumP : prefixSum (fun j ↦ (k j : ℤ) * inst.modProfit b (A j)) n =
      ∑ i : Fin n, ((if i < b then inst.avail i - x i else x i : ℕ) : ℤ) * inst.modProfit b i := by
    rw [prefixSum_full]
    calc ∑ j : Fin n, (k j : ℤ) * inst.modProfit b (A j)
        = ∑ i : Fin n, (k (A.symm i) : ℤ) * inst.modProfit b i := by
          simpa using (Equiv.sum_comp A (fun i ↦ (k (A.symm i) : ℤ) * inst.modProfit b i))
      _ = ∑ i : Fin n,
            ((if i < b then inst.avail i - x i else x i : ℕ) : ℤ) * inst.modProfit b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hre i]
  refine ⟨x, ⟨hx_avail, ?_⟩, ?_⟩
  · have hW_le : (inst.totalWeight x : ℤ) ≤ (inst.capacity : ℤ) := by
      have hw0_z : (inst.breakWeight b : ℤ) ≤ (w0 : ℤ) := Int.ofNat_le.mpr hw0_lo
      linarith
    exact Int.ofNat_le.mp hW_le
  · linarith

/-! ### Remark 2: Binary Decomposition of Item Availability (`main.tex:151-153`) -/

/-- List of powers of two `[1, 2, 4, ..., 2^(m - 1)]`. -/
def powTwoBuckets (m : ℕ) : List ℕ :=
  (List.range m).map (fun r ↦ 2 ^ r)

/-- Sum of `[1, 2, ..., 2^(m - 1)]` equals `2^m - 1`. -/
theorem powTwoBuckets_sum (m : ℕ) : (powTwoBuckets m).sum = 2 ^ m - 1 := by
  induction m with
  | zero => simp [powTwoBuckets]
  | succ m ih =>
    unfold powTwoBuckets at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- Length of `powTwoBuckets m` is `m`. -/
@[simp]
theorem powTwoBuckets_length (m : ℕ) : (powTwoBuckets m).length = m := by
  simp [powTwoBuckets]

/-- The `k`-th bucket of `powTwoBuckets m` is `2 ^ k`. -/
@[simp]
theorem powTwoBuckets_getElem {m k : ℕ} (hk : k < (powTwoBuckets m).length) :
    (powTwoBuckets m)[k]'hk = 2 ^ k := by
  simp [powTwoBuckets]

/-- Every integer `0 ≤ k < 2^m` is a sublist sum of `powTwoBuckets m`. -/
theorem powTwoBuckets_subset_sum (m : ℕ) :
    ∀ k < 2 ^ m, ∃ s, List.Sublist s (powTwoBuckets m) ∧ s.sum = k := by
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    exact ⟨[], List.nil_sublist _, by simp [hk0]⟩
  | succ m ih =>
    intro k hk
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    unfold powTwoBuckets at ih ⊢
    rw [List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil]
    by_cases hlt : k < 2 ^ m
    · obtain ⟨s, hs, hsum⟩ := ih k hlt
      exact ⟨s, List.Sublist.trans hs (List.sublist_append_left _ _), hsum⟩
    · have hk' : k - 2 ^ m < 2 ^ m := by omega
      obtain ⟨s, hs, hsum⟩ := ih (k - 2 ^ m) hk'
      refine ⟨s ++ [2 ^ m], List.Sublist.append hs (List.Sublist.refl _), ?_⟩
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, hsum]
      omega

/-- Binary decomposition `M = {1, 2, ..., 2^h}` or `{1, 2, ..., 2^h, a}` of availability `d`
(`main.tex:151-153`, Remark 2), where `h + 1 = Nat.log 2 (d + 1)` so `2^(h+1) - 1 ≤ d < 2^(h+2) - 1`
and `a = d - (2^(h+1) - 1)`. -/
def binaryDecomposition (d : ℕ) : List ℕ :=
  let m := Nat.log 2 (d + 1)
  let a := d - (2 ^ m - 1)
  if a = 0 then powTwoBuckets m else powTwoBuckets m ++ [a]

/-- Sum of all buckets in `binaryDecomposition d` equals `d`. -/
theorem binaryDecomposition_sum (d : ℕ) : (binaryDecomposition d).sum = d := by
  unfold binaryDecomposition
  dsimp only
  have hle : 2 ^ Nat.log 2 (d + 1) ≤ d + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)
  have hpos : 1 ≤ 2 ^ Nat.log 2 (d + 1) := Nat.one_le_pow _ 2 (by decide)
  split_ifs with ha
  · rw [powTwoBuckets_sum]; omega
  · rw [List.sum_append, powTwoBuckets_sum]; simp only [List.sum_cons, List.sum_nil, add_zero]
    omega

/-- Every sublist sum of `binaryDecomposition d` is at most `d`. -/
theorem binaryDecomposition_sublist_sum_le {d : ℕ} {s : List ℕ}
    (hs : List.Sublist s (binaryDecomposition d)) : s.sum ≤ d := by
  calc s.sum ≤ (binaryDecomposition d).sum := List.Sublist.sum_le_sum hs (fun _ _ ↦ Nat.zero_le _)
    _ = d := binaryDecomposition_sum d

/-- Remark 2 (`rmk::decomposition`, `main.tex:151-153`): every integer `0 ≤ k ≤ d` can be
represented as a subset sum of `binaryDecomposition d`. -/
theorem binaryDecomposition_subset_sum (d : ℕ) :
    ∀ k ≤ d, ∃ s, List.Sublist s (binaryDecomposition d) ∧ s.sum = k := by
  intro k hk
  unfold binaryDecomposition
  dsimp only
  set m := Nat.log 2 (d + 1)
  set a := d - (2 ^ m - 1)
  have hle : 2 ^ m ≤ d + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)
  have hlt_next : d + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (d + 1)
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  split_ifs with ha
  · have hk' : k < 2 ^ m := by omega
    exact powTwoBuckets_subset_sum m k hk'
  · by_cases hkm : k < 2 ^ m
    · obtain ⟨s, hs, hsum⟩ := powTwoBuckets_subset_sum m k hkm
      exact ⟨s, List.Sublist.trans hs (List.sublist_append_left _ _), hsum⟩
    · have ha_le : a ≤ 2 ^ m := by omega
      have hk_sub : k - a < 2 ^ m := by omega
      obtain ⟨s, hs, hsum⟩ := powTwoBuckets_subset_sum m (k - a) hk_sub
      refine ⟨s ++ [a], List.Sublist.append hs (List.Sublist.refl _), ?_⟩
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, hsum]
      omega

/-- Remark 2 (`rmk::decomposition`, `main.tex:151-153`): the binary decomposition has exactly
`⌈log₂(d + 1)⌉ = Nat.clog 2 (d + 1)` buckets. -/
theorem binaryDecomposition_length (d : ℕ) :
    (binaryDecomposition d).length = Nat.clog 2 (d + 1) := by
  unfold binaryDecomposition
  dsimp only
  set m := Nat.log 2 (d + 1)
  have hle : 2 ^ m ≤ d + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero d)
  have hlt_next : d + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (d + 1)
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  split_ifs with ha
  · rw [powTwoBuckets_length]
    have heq : d + 1 = 2 ^ m := by omega
    rw [heq, Nat.clog_pow 2 m (by decide)]
  · rw [List.length_append, powTwoBuckets_length]
    simp only [List.length_cons, List.length_nil, zero_add]
    have hgt : 2 ^ m < d + 1 := by omega
    have hlo : m < Nat.clog 2 (d + 1) := by
      by_contra hnot
      have h1 : Nat.clog 2 (d + 1) ≤ m := not_lt.mp hnot
      have h2 : d + 1 ≤ 2 ^ m := (Nat.clog_le_iff_le_pow (by decide)).mp h1
      omega
    have hhi : Nat.clog 2 (d + 1) ≤ m + 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hlt_next)
    omega

/-- Every non-final bucket `k` (`k < Nat.log 2 (d + 1)`) of `binaryDecomposition d` has exact
multiplicity `2^k`. -/
theorem binaryDecomposition_getElem_of_lt_log {d k : ℕ} (hk : k < Nat.log 2 (d + 1))
    (hk_len : k < (binaryDecomposition d).length) :
    (binaryDecomposition d)[k]'hk_len = 2 ^ k := by
  unfold binaryDecomposition
  dsimp only
  split_ifs with ha
  · simp [powTwoBuckets]
  · rw [List.getElem_append_left (by simp [powTwoBuckets, hk])]
    simp [powTwoBuckets]

/-! ### Section 3.1 & 3.2: Fractional Relaxation (FBKP) and Weak Upper Bound (`main.tex:217-247`) -/

namespace BKPInstance

variable {n : ℕ}

/-- Eq. (5) (`main.tex:226-231`): the fractional break solution `x^LP` is FBKP-feasible. -/
theorem lpBreakSol_isFracFeasible {inst : BKPInstance n} {b : Fin n} (hb : inst.IsBreakItem b) :
    inst.IsFracFeasible (inst.lpBreakSol b) := by
  have hwb : (0 : ℝ) < inst.weight b := inst.weight_pos_real b
  have hbw : (inst.breakWeight b : ℝ) ≤ (inst.capacity : ℝ) := Nat.cast_le.mpr hb.1
  have hlt : (inst.capacity : ℝ) <
      (inst.breakWeight b : ℝ) + (inst.avail b : ℝ) * (inst.weight b : ℝ) := by
    exact_mod_cast hb.2
  refine ⟨fun i ↦ ?_, ?_⟩
  · rcases lt_trichotomy i b with h1 | rfl | h2
    · rw [inst.lpBreakSol_of_lt h1]
      exact ⟨Nat.cast_nonneg _, le_rfl⟩
    · rw [inst.lpBreakSol_self]
      refine ⟨div_nonneg (sub_nonneg.mpr hbw) (le_of_lt hwb), ?_⟩
      rw [div_le_iff₀ hwb]
      linarith
    · rw [inst.lpBreakSol_of_gt h2]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · have hsum : inst.fracWeight (inst.lpBreakSol b) = (inst.capacity : ℝ) := by
      rw [inst.fracWeight_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)]
      have hL : ∑ i ∈ Finset.univ.filter (· < b),
          (inst.weight i : ℝ) * inst.lpBreakSol b i = (inst.breakWeight b : ℝ) := by
        rw [inst.breakWeight_eq_sum, leftItems_eq_filter]
        push_cast
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [inst.lpBreakSol_of_lt (Finset.mem_filter.mp hi).2, mul_comm]
      have hR : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b),
          (inst.weight i : ℝ) * inst.lpBreakSol b i =
          (inst.capacity : ℝ) - (inst.breakWeight b : ℝ) := by
        have hbMem : b ∈ Finset.univ.filter (fun i ↦ ¬ i < b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩
        rw [Finset.sum_eq_single b]
        · rw [inst.lpBreakSol_self]
          exact mul_div_cancel₀ _ (ne_of_gt hwb)
        · intro i hi hne
          have hge : b ≤ i := not_lt.mp (Finset.mem_filter.mp hi).2
          have hgt : b < i := lt_of_le_of_ne hge (Ne.symm hne)
          rw [inst.lpBreakSol_of_gt hgt, mul_zero]
        · intro hnot; exact absurd hbMem hnot
      rw [hL, hR]
      ring
    linarith

/-- Eq. (5) (`main.tex:226-231`): the fractional profit of `x^LP` equals `lpOptValue b`. -/
theorem lpBreakSol_fracProfit (inst : BKPInstance n) (b : Fin n) :
    inst.fracProfit (inst.lpBreakSol b) = inst.lpOptValue b := by
  rw [inst.fracProfit_eq_sum, inst.lpOptValue_eq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)]
  have hL : ∑ i ∈ Finset.univ.filter (· < b),
      (inst.profit i : ℝ) * inst.lpBreakSol b i = (inst.breakProfit b : ℝ) := by
    rw [inst.breakProfit_eq_sum, leftItems_eq_filter]
    push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inst.lpBreakSol_of_lt (Finset.mem_filter.mp hi).2, mul_comm]
  have hR : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b),
      (inst.profit i : ℝ) * inst.lpBreakSol b i =
      ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ)) * inst.efficiency b := by
    have hbMem : b ∈ Finset.univ.filter (fun i ↦ ¬ i < b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩
    rw [Finset.sum_eq_single b]
    · rw [inst.lpBreakSol_self, inst.efficiency_eq_div]
      ring
    · intro i hi hne
      have hge : b ≤ i := not_lt.mp (Finset.mem_filter.mp hi).2
      have hgt : b < i := lt_of_le_of_ne hge (Ne.symm hne)
      rw [inst.lpBreakSol_of_gt hgt, mul_zero]
    · intro hnot; exact absurd hbMem hnot
  rw [hL, hR]

/-- Master LP dual inequality: for every FBKP-feasible solution `x`, the gap
`lpOptValue b - fracProfit x` is at least the sum of single-copy losses weighted by deviations
from the break solution. -/
theorem sum_singleCopyLoss_le_lpOptValue_sub_fracProfit {inst : BKPInstance n}
    {b : Fin n} {x : Fin n → ℝ} (hx : inst.IsFracFeasible x) :
    ∑ i : Fin n, inst.singleCopyLoss b i *
        (if i < b then (inst.avail i : ℝ) - x i else x i) ≤
      inst.lpOptValue b - inst.fracProfit x := by
  have he_nonneg : 0 ≤ inst.efficiency b := inst.efficiency_nonneg b
  have hbw_cast : (inst.breakWeight b : ℝ) =
      ∑ i ∈ leftItems b, (inst.avail i : ℝ) * (inst.weight i : ℝ) := by
    rw [inst.breakWeight_eq_sum]; push_cast; rfl
  have hbp_cast : (inst.breakProfit b : ℝ) =
      ∑ i ∈ leftItems b, (inst.avail i : ℝ) * (inst.profit i : ℝ) := by
    rw [inst.breakProfit_eq_sum]; push_cast; rfl
  have hsum_eq : ∑ i : Fin n, inst.singleCopyLoss b i *
        (if i < b then (inst.avail i : ℝ) - x i else x i) =
      ((inst.breakProfit b : ℝ) - inst.fracProfit x) +
      (inst.fracWeight x - (inst.breakWeight b : ℝ)) * inst.efficiency b := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < b)]
    have hL : ∑ i ∈ Finset.univ.filter (· < b),
        inst.singleCopyLoss b i * (if i < b then (inst.avail i : ℝ) - x i else x i) =
        ((inst.breakProfit b : ℝ) -
          ∑ i ∈ leftItems b, (inst.profit i : ℝ) * x i) +
        ((∑ i ∈ leftItems b, (inst.weight i : ℝ) * x i) - (inst.breakWeight b : ℝ)) *
          inst.efficiency b := by
      have h1 : ∑ i ∈ Finset.univ.filter (· < b),
          inst.singleCopyLoss b i * (if i < b then (inst.avail i : ℝ) - x i else x i) =
          ∑ i ∈ leftItems b,
            (((inst.avail i : ℝ) * (inst.profit i : ℝ) - (inst.profit i : ℝ) * x i) +
              ((inst.weight i : ℝ) * x i - (inst.avail i : ℝ) * (inst.weight i : ℝ)) *
                inst.efficiency b) := by
        rw [leftItems_eq_filter]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hlt : i < b := (Finset.mem_filter.mp hi).2
        simp only [hlt, ↓reduceIte, inst.singleCopyLoss_eq, inst.modWeight_of_lt hlt,
          inst.modProfit_of_lt hlt]
        push_cast
        ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_sub_distrib, hbp_cast, hbw_cast]
    have hR : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b),
        inst.singleCopyLoss b i * (if i < b then (inst.avail i : ℝ) - x i else x i) =
        (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.weight i : ℝ) * x i) *
          inst.efficiency b -
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.profit i : ℝ) * x i := by
      have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b),
          inst.singleCopyLoss b i * (if i < b then (inst.avail i : ℝ) - x i else x i) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b),
            ((inst.weight i : ℝ) * x i * inst.efficiency b - (inst.profit i : ℝ) * x i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hge : b ≤ i := not_lt.mp (Finset.mem_filter.mp hi).2
        have hnlt : ¬ i < b := not_lt.mpr hge
        simp only [hnlt, ↓reduceIte, inst.singleCopyLoss_eq, inst.modWeight_of_ge hge,
          inst.modProfit_of_ge hge]
        push_cast
        ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hL, hR]
    have hfp : inst.fracProfit x =
        (∑ i ∈ leftItems b, (inst.profit i : ℝ) * x i) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.profit i : ℝ) * x i := by
      rw [inst.fracProfit_eq_sum, leftItems_eq_filter]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· < b) _).symm
    have hfw : inst.fracWeight x =
        (∑ i ∈ leftItems b, (inst.weight i : ℝ) * x i) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < b), (inst.weight i : ℝ) * x i := by
      rw [inst.fracWeight_eq_sum, leftItems_eq_filter]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· < b) _).symm
    rw [hfp, hfw]
    ring
  rw [hsum_eq, inst.lpOptValue_eq]
  have hcap : inst.fracWeight x ≤ (inst.capacity : ℝ) := hx.2
  have hmul : (inst.fracWeight x - (inst.breakWeight b : ℝ)) * inst.efficiency b ≤
      ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ)) * inst.efficiency b :=
    mul_le_mul_of_nonneg_right (by linarith) he_nonneg
  linarith

/-- Every term in the master LP dual sum is nonnegative on a sorted instance. -/
private theorem singleCopyLoss_term_nonneg {inst : BKPInstance n}
    (hsort : inst.IsSortedByEfficiency) {b : Fin n} {x : Fin n → ℝ}
    (hx : inst.IsFracFeasible x) (i : Fin n) :
    0 ≤ inst.singleCopyLoss b i * (if i < b then (inst.avail i : ℝ) - x i else x i) := by
  refine mul_nonneg (inst.singleCopyLoss_nonneg hsort b i) ?_
  split_ifs
  · exact sub_nonneg.mpr (hx.1 i).2
  · exact (hx.1 i).1

/-- Optimality of `lpOptValue b` for FBKP (`main.tex:225-231`): every FBKP-feasible solution `x`
satisfies `fracProfit x ≤ lpOptValue b`. -/
theorem fracProfit_le_lpOptValue {inst : BKPInstance n} (hsort : inst.IsSortedByEfficiency)
    {b : Fin n} {x : Fin n → ℝ} (hx : inst.IsFracFeasible x) :
    inst.fracProfit x ≤ inst.lpOptValue b := by
  have hnonneg : 0 ≤ ∑ i : Fin n,
      inst.singleCopyLoss b i * (if i < b then (inst.avail i : ℝ) - x i else x i) :=
    Finset.sum_nonneg fun i _ ↦ singleCopyLoss_term_nonneg hsort hx i
  have hdual := sum_singleCopyLoss_le_lpOptValue_sub_fracProfit (b := b) hx
  linarith

/-- Validity of the weak upper bound `WB(i, e)` for a left item `i < b` (`main.tex:236-240`):
if `e` copies of `i` are removed (`x_i ≤ d_i - e`), then `fracProfit x ≤ WB(i, e)`. -/
theorem fracProfit_le_weakUpperBound_left {inst : BKPInstance n}
    (hsort : inst.IsSortedByEfficiency) {b i : Fin n} (hi : i < b) {e : ℝ}
    {x : Fin n → ℝ} (hx : inst.IsFracFeasible x) (hrem : e ≤ (inst.avail i : ℝ) - x i) :
    inst.fracProfit x ≤ inst.weakUpperBound b i e := by
  have hsingle : inst.singleCopyLoss b i * ((inst.avail i : ℝ) - x i) ≤
      ∑ j : Fin n, inst.singleCopyLoss b j *
        (if j < b then (inst.avail j : ℝ) - x j else x j) := by
    have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hle := Finset.single_le_sum (f := fun j ↦
      inst.singleCopyLoss b j * (if j < b then (inst.avail j : ℝ) - x j else x j))
      (fun j _ ↦ singleCopyLoss_term_nonneg hsort hx j) hmem
    simpa [hi] using hle
  have hdual := sum_singleCopyLoss_le_lpOptValue_sub_fracProfit (b := b) hx
  have hloss : 0 ≤ inst.singleCopyLoss b i := inst.singleCopyLoss_nonneg hsort b i
  have hmul : e * inst.singleCopyLoss b i ≤
      inst.singleCopyLoss b i * ((inst.avail i : ℝ) - x i) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hrem hloss
  rw [inst.weakUpperBound_eq_lpOptValue_sub]
  linarith

/-- Validity of the weak upper bound `WB(i, e)` for a right item `i ≥ b` (`main.tex:236-240`):
if `e` copies of `i` are added (`e ≤ x_i`), then `fracProfit x ≤ WB(i, e)`. -/
theorem fracProfit_le_weakUpperBound_right {inst : BKPInstance n}
    (hsort : inst.IsSortedByEfficiency) {b i : Fin n} (hi : b ≤ i) {e : ℝ}
    {x : Fin n → ℝ} (hx : inst.IsFracFeasible x) (hadd : e ≤ x i) :
    inst.fracProfit x ≤ inst.weakUpperBound b i e := by
  have hsingle : inst.singleCopyLoss b i * x i ≤
      ∑ j : Fin n, inst.singleCopyLoss b j *
        (if j < b then (inst.avail j : ℝ) - x j else x j) := by
    have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hle := Finset.single_le_sum (f := fun j ↦
      inst.singleCopyLoss b j * (if j < b then (inst.avail j : ℝ) - x j else x j))
      (fun j _ ↦ singleCopyLoss_term_nonneg hsort hx j) hmem
    simpa [not_lt.mpr hi] using hle
  have hdual := sum_singleCopyLoss_le_lpOptValue_sub_fracProfit (b := b) hx
  have hloss : 0 ≤ inst.singleCopyLoss b i := inst.singleCopyLoss_nonneg hsort b i
  have hmul : e * inst.singleCopyLoss b i ≤ inst.singleCopyLoss b i * x i := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hadd hloss
  rw [inst.weakUpperBound_eq_lpOptValue_sub]
  linarith

/-- Pairwise weak upper bound: if a fractional feasible solution removes at least one copy of
each of two distinct left items `i, i' < b`, its profit is at most `U - δ(i) - δ(i')`. -/
theorem fracProfit_le_lpOptValue_sub_two_losses {inst : BKPInstance n}
    (hsort : inst.IsSortedByEfficiency) {b i i' : Fin n} (hi : i < b) (hi' : i' < b)
    (hne : i ≠ i') {x : Fin n → ℝ} (hx : inst.IsFracFeasible x)
    (hrem : 1 ≤ (inst.avail i : ℝ) - x i) (hrem' : 1 ≤ (inst.avail i' : ℝ) - x i') :
    inst.fracProfit x ≤
      inst.lpOptValue b - inst.singleCopyLoss b i - inst.singleCopyLoss b i' := by
  let f : Fin n → ℝ := fun j ↦
    inst.singleCopyLoss b j * (if j < b then (inst.avail j : ℝ) - x j else x j)
  have hsub : ({i, i'} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hpair : f i + f i' ≤ ∑ j : Fin n, f j := by
    have hle : ∑ j ∈ ({i, i'} : Finset (Fin n)), f j ≤ ∑ j : Fin n, f j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ singleCopyLoss_term_nonneg hsort hx j)
    rw [Finset.sum_pair hne] at hle
    exact hle
  have hdual := sum_singleCopyLoss_le_lpOptValue_sub_fracProfit (b := b) hx
  have h1 : inst.singleCopyLoss b i ≤ f i := by
    dsimp [f]
    simp only [hi, ↓reduceIte]
    calc inst.singleCopyLoss b i = inst.singleCopyLoss b i * 1 := (mul_one _).symm
      _ ≤ inst.singleCopyLoss b i * ((inst.avail i : ℝ) - x i) :=
        mul_le_mul_of_nonneg_left hrem (inst.singleCopyLoss_nonneg hsort b i)
  have h2 : inst.singleCopyLoss b i' ≤ f i' := by
    dsimp [f]
    simp only [hi', ↓reduceIte]
    calc inst.singleCopyLoss b i' = inst.singleCopyLoss b i' * 1 := (mul_one _).symm
      _ ≤ inst.singleCopyLoss b i' * ((inst.avail i' : ℝ) - x i') :=
        mul_le_mul_of_nonneg_left hrem' (inst.singleCopyLoss_nonneg hsort b i')
  linarith

/-- `WB(i, e)` is non-increasing in `e` on a sorted instance (`main.tex:240`). -/
theorem weakUpperBound_antitone {inst : BKPInstance n} (hsort : inst.IsSortedByEfficiency)
    (b i : Fin n) {e₁ e₂ : ℝ} (he : e₁ ≤ e₂) :
    inst.weakUpperBound b i e₂ ≤ inst.weakUpperBound b i e₁ := by
  rw [inst.weakUpperBound_eq_lpOptValue_sub, inst.weakUpperBound_eq_lpOptValue_sub]
  have hloss : 0 ≤ inst.singleCopyLoss b i := inst.singleCopyLoss_nonneg hsort b i
  nlinarith

/-- Determinant denominator `Δ_i` in eq. (6) (`main.tex:242-246`) using the standard 2x2
determinant `det2 a₁ a₂ a₃ a₄ = a₁ a₄ - a₂ a₃`. -/
@[expose]
def detDelta (inst : BKPInstance n) (b i : Fin n) : ℤ :=
  if i < b then
    -det2 (inst.profit i) (inst.weight i) (inst.profit b) (inst.weight b)
  else
    det2 (inst.profit i) (inst.weight i) (inst.profit b) (inst.weight b)

/-- `Δ_i` equals `p̄_i w_b - w̄_i p_b`. -/
theorem detDelta_eq (inst : BKPInstance n) (b i : Fin n) :
    inst.detDelta b i =
      inst.modProfit b i * (inst.weight b : ℤ) - inst.modWeight b i * (inst.profit b : ℤ) := by
  unfold detDelta
  rw [det2_eq]
  by_cases hi : i < b
  · simp only [hi, ↓reduceIte, inst.modProfit_of_lt hi, inst.modWeight_of_lt hi]; ring
  · have hge : b ≤ i := not_lt.mp hi
    simp only [hi, ↓reduceIte, inst.modProfit_of_ge hge, inst.modWeight_of_ge hge]

/-- On a sorted instance, `Δ_i < 0` whenever `e_i ≠ e_b`. -/
theorem detDelta_neg_of_ne_eff {inst : BKPInstance n} (hsort : inst.IsSortedByEfficiency)
    (b i : Fin n) (hne : inst.efficiency i ≠ inst.efficiency b) :
    inst.detDelta b i < 0 := by
  have hloss : 0 ≤ inst.singleCopyLoss b i := inst.singleCopyLoss_nonneg hsort b i
  have hwb : (0 : ℝ) < inst.weight b := inst.weight_pos_real b
  have hrel : (inst.detDelta b i : ℝ) = -(inst.singleCopyLoss b i * (inst.weight b : ℝ)) := by
    rw [inst.detDelta_eq, inst.singleCopyLoss_eq]
    have hmul : (inst.weight b : ℝ) * inst.efficiency b = (inst.profit b : ℝ) :=
      inst.weight_mul_efficiency b
    push_cast
    linear_combination (inst.modWeight b i : ℝ) * hmul
  have hloss_ne : inst.singleCopyLoss b i ≠ 0 := by
    intro h0
    apply hne
    rw [inst.singleCopyLoss_eq] at h0
    by_cases hi : i < b
    · rw [inst.modWeight_of_lt hi, inst.modProfit_of_lt hi] at h0
      push_cast at h0
      have hwi := ne_of_gt (inst.weight_pos_real i)
      rw [inst.efficiency_eq_div, div_eq_iff hwi]
      linarith
    · have hge : b ≤ i := not_lt.mp hi
      rw [inst.modWeight_of_ge hge, inst.modProfit_of_ge hge] at h0
      push_cast at h0
      have hwi := ne_of_gt (inst.weight_pos_real i)
      rw [inst.efficiency_eq_div, div_eq_iff hwi]
      linarith
  have hpos : 0 < inst.singleCopyLoss b i := lt_of_le_of_ne hloss (Ne.symm hloss_ne)
  have hneg : (inst.detDelta b i : ℝ) < 0 := by
    rw [hrel]
    nlinarith
  exact_mod_cast hneg

/-- Exact integer characterization of `WB(i, e) ≥ z + 1` in terms of `det2` (`main.tex:241-246`). -/
theorem weakUpperBound_ge_iff_mul_detDelta {inst : BKPInstance n} (b i : Fin n) (z e : ℕ) :
    ((z + 1 : ℕ) : ℝ) ≤ inst.weakUpperBound b i (e : ℝ) ↔
      det2 ((z + 1 : ℤ) - (inst.breakProfit b : ℤ))
        ((inst.capacity : ℤ) - (inst.breakWeight b : ℤ))
        (inst.profit b) (inst.weight b) ≤ (e : ℤ) * inst.detDelta b i := by
  have hwb : (0 : ℝ) < inst.weight b := inst.weight_pos_real b
  have hmul : (inst.weight b : ℝ) * inst.efficiency b = (inst.profit b : ℝ) :=
    inst.weight_mul_efficiency b
  have hiff : ((z + 1 : ℕ) : ℝ) ≤ inst.weakUpperBound b i (e : ℝ) ↔
      ((z + 1 : ℕ) : ℝ) * (inst.weight b : ℝ) ≤
        inst.weakUpperBound b i (e : ℝ) * (inst.weight b : ℝ) :=
    (mul_le_mul_iff_left₀ hwb).symm
  rw [hiff]
  have hrew : inst.weakUpperBound b i (e : ℝ) * (inst.weight b : ℝ) =
      (inst.breakProfit b : ℝ) * (inst.weight b : ℝ) +
      (e : ℝ) * ((inst.modProfit b i : ℝ) * (inst.weight b : ℝ) -
        (inst.modWeight b i : ℝ) * (inst.profit b : ℝ)) +
      ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ)) * (inst.profit b : ℝ) := by
    rw [inst.weakUpperBound_eq]
    linear_combination
      ((inst.capacity : ℝ) - (inst.breakWeight b : ℝ) -
        (e : ℝ) * (inst.modWeight b i : ℝ)) * hmul
  rw [hrew]
  have hcast :
      (det2 ((z + 1 : ℤ) - (inst.breakProfit b : ℤ))
        ((inst.capacity : ℤ) - (inst.breakWeight b : ℤ))
        (inst.profit b) (inst.weight b) : ℝ) ≤ ((e : ℤ) * inst.detDelta b i : ℝ) ↔
      det2 ((z + 1 : ℤ) - (inst.breakProfit b : ℤ))
        ((inst.capacity : ℤ) - (inst.breakWeight b : ℤ))
        (inst.profit b) (inst.weight b) ≤ (e : ℤ) * inst.detDelta b i := by
    exact_mod_cast Iff.rfl
  rw [← hcast, det2_eq, inst.detDelta_eq]
  push_cast
  constructor <;> intro h <;> linarith

/-- Constant-time unfixed availability `u_i` computed via eq. (6) (`main.tex:241-247`), using the
corrected 2x2 determinant `det2`. -/
def weakUpperBoundUnfixed (inst : BKPInstance n) (b : Fin n) (z : ℕ) (i : Fin n) : ℕ :=
  let Δ := inst.detDelta b i
  if Δ < 0 then
    let num := det2 ((z + 1 : ℤ) - (inst.breakProfit b : ℤ))
      ((inst.capacity : ℤ) - (inst.breakWeight b : ℤ))
      (inst.profit b) (inst.weight b)
    if num ≤ 0 then
      min (inst.avail i) ((-num) / (-Δ)).toNat
    else
      0
  else
    inst.avail i

/-- Soundness of the weak upper bound reduction (`main.tex:240-247`): `weakUpperBoundUnfixed` is
a valid unfixed availability vector. -/
theorem weakUpperBoundUnfixed_validUnfixed {inst : BKPInstance n}
    (hsort : inst.IsSortedByEfficiency) (b : Fin n) (z : ℕ) :
    inst.ValidUnfixed b z (inst.weakUpperBoundUnfixed b z) := by
  refine ⟨fun i ↦ ?_, fun x hx ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · unfold weakUpperBoundUnfixed
    dsimp only
    split_ifs
    · exact min_le_left _ _
    · exact Nat.zero_le _
    · exact le_rfl
  · have hxi_le : x i ≤ inst.avail i := hx.1.1 i
    have hwb_ge : ((z + 1 : ℕ) : ℝ) ≤ inst.weakUpperBound b i ((inst.avail i - x i : ℕ) : ℝ) := by
      have hfr := fracProfit_le_weakUpperBound_left hsort hi hx.1.toFracFeasible
        (e := (inst.avail i - x i : ℕ)) (by rw [Nat.cast_sub hxi_le])
      rw [inst.fracProfit_natCast] at hfr
      exact le_trans (Nat.cast_le.mpr hx.2) hfr
    have hdet := (weakUpperBound_ge_iff_mul_detDelta b i z (inst.avail i - x i)).mp hwb_ge
    suffices hle : inst.avail i - x i ≤ inst.weakUpperBoundUnfixed b z i by omega
    unfold weakUpperBoundUnfixed
    dsimp only
    split_ifs with hΔ hnum
    · refine le_min (Nat.sub_le _ _) ?_
      have hpos : 0 < -inst.detDelta b i := by omega
      have hmul : ((inst.avail i - x i : ℕ) : ℤ) * (-inst.detDelta b i) ≤
          -det2 ((z + 1 : ℤ) - (inst.breakProfit b : ℤ))
            ((inst.capacity : ℤ) - (inst.breakWeight b : ℤ))
            (inst.profit b) (inst.weight b) := by linarith
      have hdiv : ((inst.avail i - x i : ℕ) : ℤ) ≤
          (-det2 ((z + 1 : ℤ) - (inst.breakProfit b : ℤ))
            ((inst.capacity : ℤ) - (inst.breakWeight b : ℤ))
            (inst.profit b) (inst.weight b)) / (-inst.detDelta b i) :=
        Int.le_ediv_of_mul_le hpos hmul
      omega
    · exfalso
      have hnonpos : ((inst.avail i - x i : ℕ) : ℤ) * inst.detDelta b i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (le_of_lt hΔ)
      omega
    · exact Nat.sub_le _ _
  · have hwb_ge : ((z + 1 : ℕ) : ℝ) ≤ inst.weakUpperBound b i (x i : ℝ) := by
      have hfr := fracProfit_le_weakUpperBound_right hsort hi hx.1.toFracFeasible
        (e := (x i : ℝ)) le_rfl
      rw [inst.fracProfit_natCast] at hfr
      exact le_trans (Nat.cast_le.mpr hx.2) hfr
    have hdet := (weakUpperBound_ge_iff_mul_detDelta b i z (x i)).mp hwb_ge
    unfold weakUpperBoundUnfixed
    dsimp only
    split_ifs with hΔ hnum
    · refine le_min (hx.1.1 i) ?_
      have hpos : 0 < -inst.detDelta b i := by omega
      have hmul : (x i : ℤ) * (-inst.detDelta b i) ≤
          -det2 ((z + 1 : ℤ) - (inst.breakProfit b : ℤ))
            ((inst.capacity : ℤ) - (inst.breakWeight b : ℤ))
            (inst.profit b) (inst.weight b) := by linarith
      have hdiv : (x i : ℤ) ≤
          (-det2 ((z + 1 : ℤ) - (inst.breakProfit b : ℤ))
            ((inst.capacity : ℤ) - (inst.breakWeight b : ℤ))
            (inst.profit b) (inst.weight b)) / (-inst.detDelta b i) :=
        Int.le_ediv_of_mul_le hpos hmul
      omega
    · exfalso
      have hnonpos : (x i : ℤ) * inst.detDelta b i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (le_of_lt hΔ)
      omega
    · exact hx.1.1 i

end BKPInstance

/-! ### Section 3.3 & 4.1: State-Based LP Bound, Max State Capacity, Min State Profit -/

/-- Soundness of the state-based LP bound `B(s)` (`main.tex:255-266`, eq. (7)): if a feasible
solution `(p_sol, w_sol)` with `w_sol ≤ W` is obtained from state `s` by removing copies of left
items (each of efficiency `≥ eL`, or none if `eL = none`) and adding copies of right items (each
of efficiency `≤ eR`), with `0 ≤ eR ≤ eL`, then `p_sol ≤ B(s)`. -/
theorem completion_profit_le_stateLPBoundOpt {n : ℕ} (inst : BKPInstance n)
    (s : DPState) (L R : Finset (Fin n)) (kL kR : Fin n → ℕ)
    (eL : Option ℝ) (eR : ℝ) (heR : 0 ≤ eR) (heLR : ∀ e, eL = some e → eR ≤ e)
    (hL_eff : ∀ i ∈ L, ∀ e, eL = some e → e ≤ inst.efficiency i)
    (hL_none : eL = none → ∀ i ∈ L, kL i = 0)
    (hR_eff : ∀ i ∈ R, inst.efficiency i ≤ eR)
    (hfeas : s.weight - ∑ i ∈ L, (kL i : ℤ) * (inst.weight i : ℤ) +
        ∑ i ∈ R, (kR i : ℤ) * (inst.weight i : ℤ) ≤ (inst.capacity : ℤ)) :
    (((s.profit - ∑ i ∈ L, (kL i : ℤ) * (inst.profit i : ℤ) +
        ∑ i ∈ R, (kR i : ℤ) * (inst.profit i : ℤ) : ℤ) : ℝ) : WithBot ℝ) ≤
      stateLPBoundOpt inst.capacity eL eR s := by
  let wL : ℝ := ∑ i ∈ L, (kL i : ℝ) * (inst.weight i : ℝ)
  let pL : ℝ := ∑ i ∈ L, (kL i : ℝ) * (inst.profit i : ℝ)
  let wR : ℝ := ∑ i ∈ R, (kR i : ℝ) * (inst.weight i : ℝ)
  let pR : ℝ := ∑ i ∈ R, (kR i : ℝ) * (inst.profit i : ℝ)
  have hwL_nonneg : 0 ≤ wL := Finset.sum_nonneg fun i _ ↦ by positivity
  have hwR_nonneg : 0 ≤ wR := Finset.sum_nonneg fun i _ ↦ by positivity
  have hpR_le : pR ≤ wR * eR := by
    dsimp [pR, wR]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have he := hR_eff i hi
    have hmul : (inst.profit i : ℝ) ≤ (inst.weight i : ℝ) * eR := by
      rw [← inst.weight_mul_efficiency i]
      exact mul_le_mul_of_nonneg_left he (le_of_lt (inst.weight_pos_real i))
    have hk : (0 : ℝ) ≤ (kR i : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hfeas_r : (s.weight : ℝ) - wL + wR ≤ (inst.capacity : ℝ) := by
    have h1 : ((s.weight - ∑ i ∈ L, (kL i : ℤ) * (inst.weight i : ℤ) +
        ∑ i ∈ R, (kR i : ℤ) * (inst.weight i : ℤ) : ℤ) : ℝ) ≤ (inst.capacity : ℝ) := by
      exact_mod_cast hfeas
    push_cast at h1
    exact h1
  have hprof_cast : (((s.profit - ∑ i ∈ L, (kL i : ℤ) * (inst.profit i : ℤ) +
      ∑ i ∈ R, (kR i : ℤ) * (inst.profit i : ℤ) : ℤ) : ℝ)) = (s.profit : ℝ) - pL + pR := by
    push_cast
    rfl
  rw [hprof_cast]
  cases eL with
  | none =>
    have hwL0 : wL = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hk0 : kL i = 0 := hL_none rfl i hi
      simp [hk0]
    have hpL0 : pL = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hk0 : kL i = 0 := hL_none rfl i hi
      simp [hk0]
    have hsw_le : s.weight ≤ (inst.capacity : ℤ) := by
      have hsr : (s.weight : ℝ) ≤ (inst.capacity : ℝ) := by linarith
      exact_mod_cast hsr
    rw [stateLPBoundOpt_of_le _ _ hsw_le]
    exact WithBot.coe_le_coe.mpr (by nlinarith)
  | some e =>
    have he_ge : eR ≤ e := heLR e rfl
    have he_nonneg : 0 ≤ e := le_trans heR he_ge
    have hpL_ge : wL * e ≤ pL := by
      dsimp [pL, wL]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have he : e ≤ inst.efficiency i := hL_eff i hi e rfl
      have hmul : (inst.weight i : ℝ) * e ≤ (inst.profit i : ℝ) := by
        rw [← inst.weight_mul_efficiency i]
        exact mul_le_mul_of_nonneg_left he (le_of_lt (inst.weight_pos_real i))
      have hk : (0 : ℝ) ≤ (kL i : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [stateLPBoundOpt_some, WithBot.coe_le_coe, stateLPBound_eq_min he_ge]
    exact le_min (by nlinarith) (by nlinarith)

/-- Soundness of the dynamic maximum state capacity `W_max` (`main.tex:295`, Section 4.1):
if `s.weight > W + ∑_{l ∈ L} u_l w_l`, then no removal of at most `u_l` copies of each `l ∈ L`
and nonnegative additions of right items `R` can yield a feasible weight `≤ W`. -/
theorem maxStateCapacity_valid {n : ℕ} (inst : BKPInstance n) (s : DPState)
    (L R : Finset (Fin n)) (u kL kR : Fin n → ℕ)
    (hkL : ∀ i ∈ L, kL i ≤ u i)
    (hgt : (inst.capacity : ℤ) + ∑ i ∈ L, (u i : ℤ) * (inst.weight i : ℤ) < s.weight) :
    (inst.capacity : ℤ) <
      s.weight - ∑ i ∈ L, (kL i : ℤ) * (inst.weight i : ℤ) +
        ∑ i ∈ R, (kR i : ℤ) * (inst.weight i : ℤ) := by
  have hL : ∑ i ∈ L, (kL i : ℤ) * (inst.weight i : ℤ) ≤
      ∑ i ∈ L, (u i : ℤ) * (inst.weight i : ℤ) :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hkL i hi)) (Int.natCast_nonneg _)
  have hR : 0 ≤ ∑ i ∈ R, (kR i : ℤ) * (inst.weight i : ℤ) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  linarith

/-- Soundness of the minimum state profit bound (`main.tex:297`, Section 4.1):
if `s.profit + ∑_{r ∈ R} u_r p_r ≤ z`, then no removal of left items `L` and addition of at most
`u_r` copies of each `r ∈ R` can achieve profit `≥ z + 1`. -/
theorem minStateProfit_valid {n : ℕ} (inst : BKPInstance n) (s : DPState)
    (L R : Finset (Fin n)) (u kL kR : Fin n → ℕ) (z : ℕ)
    (hkR : ∀ i ∈ R, kR i ≤ u i)
    (hle : s.profit + ∑ i ∈ R, (u i : ℤ) * (inst.profit i : ℤ) ≤ (z : ℤ)) :
    s.profit - ∑ i ∈ L, (kL i : ℤ) * (inst.profit i : ℤ) +
      ∑ i ∈ R, (kR i : ℤ) * (inst.profit i : ℤ) < ((z + 1 : ℕ) : ℤ) := by
  have hL : 0 ≤ ∑ i ∈ L, (kL i : ℤ) * (inst.profit i : ℤ) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hR : ∑ i ∈ R, (kR i : ℤ) * (inst.profit i : ℤ) ≤
      ∑ i ∈ R, (u i : ℤ) * (inst.profit i : ℤ) :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hkR i hi)) (Int.natCast_nonneg _)
  omega

end Papers.arxiv_2604_05232
