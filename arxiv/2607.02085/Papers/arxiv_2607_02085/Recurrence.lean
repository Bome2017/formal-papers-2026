module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2607_02085.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recurrence Relations and Special Evaluations (Section 2)

Formalization of Theorem 3 (`\label{thm_rcr1}`, `\eqref{recur1}`) and Example 2 (boundary cases
$r_2(n,0) = n!$, vanishing for $k > \lfloor n/m \rfloor$, and $r_m(mn, n) = (mn)! / (m!)^n$)
from Section 2 of Yu Chen and Wenxiang Zhu, *A Snail Race Problem*
(`arXiv:2607.02085`). See `Papers.arxiv_2607_02085.Example3` and
`Papers.arxiv_2607_02085.Table1` for Examples 4–5, Table 1, and Remark 6.

## Main declarations

- `Papers.arxiv_2607_02085.snailRaceCount_recurrence_zero`,
  `Papers.arxiv_2607_02085.snailRaceCount_recurrence_succ`,
  `Papers.arxiv_2607_02085.snailRaceCountInt_recurrence`: Theorem 3.
- `Papers.arxiv_2607_02085.snailRaceCount_two_zero`,
  `Papers.arxiv_2607_02085.mul_le_of_snailRaceCount_ne_zero`,
  `Papers.arxiv_2607_02085.snailRaceCount_eq_zero_of_div_lt`,
  `Papers.arxiv_2607_02085.snailRaceCount_eq_zero_of_floor_lt`,
  `Papers.arxiv_2607_02085.snailRaceCount_mul_eq_prod_choose`,
  `Papers.arxiv_2607_02085.snailRaceCount_mul_mul_factorial_pow`,
  `Papers.arxiv_2607_02085.snailRaceCount_mul_eq_div`: Example 2 (1)–(3).

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - Example 2 (`lines 87–106`): `snailRaceCount_two_zero`, `mul_le_of_snailRaceCount_ne_zero`,
    `snailRaceCount_eq_zero_of_div_lt`, `snailRaceCount_eq_zero_of_floor_lt`,
    `snailRaceCount_mul_eq_prod_choose`, `snailRaceCount_mul_mul_factorial_pow`,
    `snailRaceCount_mul_eq_div`.
  - Theorem 3 (`\label{thm_rcr1}`, `\eqref{recur1}`, `lines 110–130`):
    `snailRaceCount_recurrence_zero`, `snailRaceCount_recurrence_succ`,
    `snailRaceCountInt_recurrence`.

## Formalization notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2607_02085

/-! ### Recurrence Relation (Theorem 3) -/

section Recurrence

private lemma card_snailRaceOutcomes_eq_sum_powerset {α : Type*} [DecidableEq α]
    (m : ℕ) {S : Finset α} (hS : S.Nonempty) (k : ℕ) :
    #(snailRaceOutcomes m S k) =
      ∑ B ∈ S.powerset.erase ∅,
        (if #B < m then #(snailRaceOutcomes m (S \ B) k)
         else if k = 0 then 0 else #(snailRaceOutcomes m (S \ B) (k - 1))) := by
  let prepend (B : Finset α) (hB : B.Nonempty ∧ B ⊆ S)
      (Q : Combinatorics.OrderedSetPartition (S \ B)) : Combinatorics.OrderedSetPartition S :=
    Combinatorics.OrderedSetPartition.cons hB.1 hB.2 Q
  have hprep_inj : ∀ B hB, Function.Injective (prepend B hB) := by
    intro B hB Q₁ Q₂ hEq
    have hblocks := congrArg Combinatorics.OrderedSetPartition.blocks hEq
    simp only [prepend, Combinatorics.OrderedSetPartition.blocks_cons, List.cons.injEq,
      true_and] at hblocks
    exact Combinatorics.OrderedSetPartition.ext hblocks
  let step : Finset α → Finset (Combinatorics.OrderedSetPartition S) := fun B ↦
    if hB : B.Nonempty ∧ B ⊆ S then
      if #B < m then (snailRaceOutcomes m (S \ B) k).image (prepend B hB)
      else if k = 0 then ∅
      else (snailRaceOutcomes m (S \ B) (k - 1)).image (prepend B hB)
    else ∅
  have hdisj : (S.powerset.erase ∅ : Set (Finset α)).PairwiseDisjoint step := by
    intro B₁ _ B₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP₁ hP₂
    have extract : ∀ B P, P ∈ step B → P.blocks.head? = some B := by
      intro B P hP
      dsimp only [step] at hP
      split_ifs at hP
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hP; rfl
      · simp at hP
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hP; rfl
      · simp at hP
    have h1 := extract B₁ P hP₁
    have h2 := extract B₂ P hP₂
    rw [h1] at h2
    exact hne (Option.some.inj h2)
  have hset : snailRaceOutcomes m S k = (S.powerset.erase ∅).biUnion step := by
    ext P
    rw [mem_snailRaceOutcomes_iff, Finset.mem_biUnion]
    rcases hblocks : P.blocks with _ | ⟨B, rest⟩
    · constructor
      · intro _
        exact absurd (P.blocks_eq_nil_iff.mp hblocks) hS.ne_empty
      · rintro ⟨B, _, hP⟩
        dsimp only [step] at hP
        split_ifs at hP
        · obtain ⟨Q, _, hQ⟩ := Finset.mem_image.mp hP
          have hb := congrArg Combinatorics.OrderedSetPartition.blocks hQ
          simp [prepend, hblocks] at hb
        · simp at hP
        · obtain ⟨Q, _, hQ⟩ := Finset.mem_image.mp hP
          have hb := congrArg Combinatorics.OrderedSetPartition.blocks hQ
          simp [prepend, hblocks] at hb
        · simp at hP
    · have hBmem_blocks : B ∈ P.blocks := hblocks ▸ List.mem_cons_self
      have hBne : B.Nonempty := Finset.card_pos.mp (P.card_pos_of_mem_blocks hBmem_blocks)
      have hBsub : B ⊆ S := P.blocks_subset hBmem_blocks
      have hBmem : B ∈ S.powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨hBne.ne_empty, Finset.mem_powerset.mpr hBsub⟩
      let Q : Combinatorics.OrderedSetPartition (S \ B) := P.tailOfCons hblocks
      have hPQ : prepend B ⟨hBne, hBsub⟩ Q = P := by
        apply Combinatorics.OrderedSetPartition.ext
        rw [Combinatorics.OrderedSetPartition.blocks_cons,
          Combinatorics.OrderedSetPartition.blocks_tailOfCons, hblocks]
      constructor
      · intro hfilt
        refine ⟨B, hBmem, ?_⟩
        dsimp only [step]
        have hBpair : B.Nonempty ∧ B ⊆ S := ⟨hBne, hBsub⟩
        simp only [hBpair, and_self, ↓reduceDIte]
        by_cases hBm : #B < m
        · simp only [hBm, ↓reduceIte, Finset.mem_image]
          refine ⟨Q, mem_snailRaceOutcomes_iff.mpr ?_, hPQ⟩
          rw [Combinatorics.OrderedSetPartition.blocks_tailOfCons]
          rw [List.filter_cons, decide_eq_false (not_le.mpr hBm)] at hfilt
          exact hfilt
        · have hmB : m ≤ #B := not_lt.mp hBm
          simp only [hBm, ↓reduceIte]
          simp only [List.filter_cons, decide_eq_true hmB, ↓reduceIte, List.length_cons] at hfilt
          have hk0 : k ≠ 0 := by omega
          simp only [hk0, ↓reduceIte, Finset.mem_image]
          refine ⟨Q, mem_snailRaceOutcomes_iff.mpr ?_, hPQ⟩
          rw [Combinatorics.OrderedSetPartition.blocks_tailOfCons]
          omega
      · rintro ⟨B', hB', hmem⟩
        have hB'pair : B'.Nonempty ∧ B' ⊆ S := by
          rw [Finset.mem_erase, Finset.mem_powerset] at hB'
          exact ⟨Finset.nonempty_iff_ne_empty.mpr hB'.1, hB'.2⟩
        dsimp only [step] at hmem
        simp only [hB'pair, and_self, ↓reduceDIte] at hmem
        by_cases hBm' : #B' < m
        · simp only [hBm', ↓reduceIte, Finset.mem_image] at hmem
          obtain ⟨Q', hQ', rfl⟩ := hmem
          rw [mem_snailRaceOutcomes_iff] at hQ'
          rw [← hblocks, Combinatorics.OrderedSetPartition.blocks_cons, List.filter_cons,
            decide_eq_false (not_le.mpr hBm')]
          exact hQ'
        · simp only [hBm', ↓reduceIte] at hmem
          by_cases hk0 : k = 0
          · simp [hk0] at hmem
          · simp only [hk0, ↓reduceIte, Finset.mem_image] at hmem
            obtain ⟨Q', hQ', rfl⟩ := hmem
            rw [mem_snailRaceOutcomes_iff] at hQ'
            rw [← hblocks, Combinatorics.OrderedSetPartition.blocks_cons, List.filter_cons,
              decide_eq_true (not_lt.mp hBm')]
            simp only [↓reduceIte, List.length_cons]
            omega
  rw [hset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBpair : B.Nonempty ∧ B ⊆ S := by
    rw [Finset.mem_erase, Finset.mem_powerset] at hB
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hB.1, hB.2⟩
  dsimp only [step]
  simp only [hBpair, and_self, ↓reduceDIte]
  split_ifs
  · exact Finset.card_image_of_injective _ (hprep_inj B hBpair)
  · simp
  · exact Finset.card_image_of_injective _ (hprep_inj B hBpair)

private lemma sum_powerset_erase_empty_eq_sum_Icc {α : Type*} [DecidableEq α]
    (S : Finset α) (f : ℕ → ℕ) :
    ∑ B ∈ S.powerset.erase ∅, f (#B) = ∑ i ∈ Finset.Icc 1 (#S), (#S).choose i * f i := by
  have hmem : ∀ B ∈ S.powerset.erase ∅, #B ∈ Finset.Icc 1 (#S) := by
    intro B hB
    rw [Finset.mem_erase, Finset.mem_powerset] at hB
    exact Finset.mem_Icc.mpr
      ⟨(Finset.nonempty_iff_ne_empty.mpr hB.1).card_pos, Finset.card_le_card hB.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hconst : ∀ B ∈ (S.powerset.erase ∅).filter (fun B ↦ #B = i), f (#B) = f i := fun B hB ↦ by
    rw [(Finset.mem_filter.mp hB).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  have hpow : (S.powerset.erase ∅).filter (fun B ↦ #B = i) = S.powersetCard i := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hBS⟩, rfl⟩; exact ⟨hBS, rfl⟩
    · rintro ⟨hBS, rfl⟩
      refine ⟨⟨?_, hBS⟩, rfl⟩
      intro h0; subst h0; simp at hi
  rw [hpow, Finset.card_powersetCard]

private lemma snailRaceCount_recurrence_ite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℕ) :
    snailRaceCount m n k =
      ∑ i ∈ Finset.Icc 1 (m - 1), n.choose i * snailRaceCount m (n - i) k +
      (if k = 0 then 0 else
        ∑ i ∈ Finset.Icc m n, n.choose i * snailRaceCount m (n - i) (k - 1)) := by
  let S : Finset (Fin n) := Finset.univ
  have hS : S.Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hcardS : #S = n := Finset.card_fin n
  rw [snailRaceCount_def, card_snailRaceOutcomes_eq_sum_powerset m hS k]
  have hterm : ∀ B ∈ S.powerset.erase ∅,
      (if #B < m then #(snailRaceOutcomes m (S \ B) k)
       else if k = 0 then 0 else #(snailRaceOutcomes m (S \ B) (k - 1))) =
      (if #B < m then snailRaceCount m (n - #B) k
       else if k = 0 then 0 else snailRaceCount m (n - #B) (k - 1)) := by
    intro B hB
    rw [Finset.mem_erase, Finset.mem_powerset] at hB
    have hsdiff : #(S \ B) = n - #B := by
      rw [Finset.card_sdiff_of_subset hB.2, hcardS]
    split_ifs <;> first | rfl | rw [card_snailRaceOutcomes, hsdiff]
  rw [Finset.sum_congr rfl hterm,
    sum_powerset_erase_empty_eq_sum_Icc S (fun i ↦
      if i < m then snailRaceCount m (n - i) k
      else if k = 0 then 0 else snailRaceCount m (n - i) (k - 1)),
    hcardS]
  have hsplit : ∀ f g : ℕ → ℕ,
      (∑ i ∈ Finset.Icc 1 n, n.choose i * (if i < m then f i else g i)) =
        (∑ i ∈ Finset.Icc 1 (min (m - 1) n), n.choose i * f i) +
        (∑ i ∈ Finset.Icc m n, n.choose i * g i) := by
    intro f g
    by_cases hmn : m ≤ n
    · have hmin : min (m - 1) n = m - 1 := Nat.min_eq_left (by omega)
      rw [hmin]
      have hpart : Finset.Icc 1 n = Finset.Icc 1 (m - 1) ∪ Finset.Icc m n := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m n) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        simp [show i < m by omega]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        simp [show ¬ i < m by omega]
    · have hnm : n < m := not_le.mp hmn
      have hmin : min (m - 1) n = n := Nat.min_eq_right (by omega)
      have hempty : Finset.Icc m n = ∅ := by
        ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hmin, hempty, Finset.sum_empty, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      simp [show i < m by omega]
  rw [hsplit (fun i ↦ snailRaceCount m (n - i) k)
    (fun i ↦ if k = 0 then 0 else snailRaceCount m (n - i) (k - 1))]
  have hext :
      ∑ i ∈ Finset.Icc 1 (min (m - 1) n), n.choose i * snailRaceCount m (n - i) k =
        ∑ i ∈ Finset.Icc 1 (m - 1), n.choose i * snailRaceCount m (n - i) k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun i hi1 hi2 ↦ ?_
    rw [Finset.mem_Icc] at hi1 hi2
    have hni : n < i := by omega
    rw [Nat.choose_eq_zero_of_lt hni, zero_mul]
  rw [hext]
  congr 1
  by_cases hk0 : k = 0 <;> simp [hk0]

/-- Recurrence relation at $k = 0$: for $m, n \ge 1$,
$$r_m(n, 0) = \sum_{i=1}^{m-1} \binom{n}{i} r_m(n - i, 0).$$ -/
theorem snailRaceCount_recurrence_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    snailRaceCount m n 0 =
      ∑ i ∈ Finset.Icc 1 (m - 1), n.choose i * snailRaceCount m (n - i) 0 := by
  simpa using snailRaceCount_recurrence_ite hm hn 0

/-- Recurrence relation at $k + 1$: for $m, n \ge 1$ and $k \ge 0$,
$$r_m(n, k+1) = \sum_{i=1}^{m-1} \binom{n}{i} r_m(n-i, k+1) +
  \sum_{i=m}^n \binom{n}{i} r_m(n-i, k).$$ -/
theorem snailRaceCount_recurrence_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℕ) :
    snailRaceCount m n (k + 1) =
      ∑ i ∈ Finset.Icc 1 (m - 1), n.choose i * snailRaceCount m (n - i) (k + 1) +
      ∑ i ∈ Finset.Icc m n, n.choose i * snailRaceCount m (n - i) k := by
  simpa using snailRaceCount_recurrence_ite hm hn (k + 1)

/-- Recurrence relation in $\mathbb{Z}$-indexed form: for $m, n \ge 1$ and $k \ge 0$,
$$r_m(n, k) = \sum_{i=1}^{m-1} \binom{n}{i} r_m(n-i, k) +
  \sum_{i=m}^n \binom{n}{i} r_m(n-i, k-1).$$ -/
theorem snailRaceCountInt_recurrence {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (k : ℕ) :
    snailRaceCountInt m n k =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        n.choose i * snailRaceCountInt m ((n : ℤ) - i) (k : ℤ) +
      ∑ i ∈ Finset.Icc m n,
        n.choose i * snailRaceCountInt m ((n : ℤ) - i) ((k : ℤ) - 1) := by
  rw [snailRaceCountInt_natCast, snailRaceCount_recurrence_ite hm hn k]
  have h1 :
      ∑ i ∈ Finset.Icc 1 (m - 1), n.choose i * snailRaceCountInt m ((n : ℤ) - i) (k : ℤ) =
        ∑ i ∈ Finset.Icc 1 (m - 1), n.choose i * snailRaceCount m (n - i) k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hin : i ≤ n
    · have heq : ((n : ℤ) - (i : ℤ)) = ((n - i : ℕ) : ℤ) := by omega
      rw [heq, snailRaceCountInt_natCast]
    · have hni : n < i := not_le.mp hin
      rw [Nat.choose_eq_zero_of_lt hni, zero_mul, zero_mul]
  have h2 :
      (if k = 0 then 0 else ∑ i ∈ Finset.Icc m n, n.choose i * snailRaceCount m (n - i) (k - 1)) =
        ∑ i ∈ Finset.Icc m n, n.choose i * snailRaceCountInt m ((n : ℤ) - i) ((k : ℤ) - 1) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, CharP.cast_eq_zero, zero_sub]
      symm
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [snailRaceCountInt_of_neg_right m _ (by decide), mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have heq1 : ((n : ℤ) - (i : ℤ)) = ((n - i : ℕ) : ℤ) := by omega
      have heq2 : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
      rw [heq1, heq2, snailRaceCountInt_natCast]
  rw [h1, h2]

end Recurrence

/-! ### Boundary and Special Evaluations (Example 2) -/

section Example2

/-- When $m = 2$ and $k = 0$, $r_2(n, 0) = n!$ for all $n \ge 0$. -/
theorem snailRaceCount_two_zero (n : ℕ) : snailRaceCount 2 n 0 = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [snailRaceCount_recurrence_zero (by omega) (by omega)]
    simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, Nat.choose_one_right,
      Nat.add_sub_cancel, ih, Nat.factorial_succ]

/-- If $r_m(n, k) \ne 0$, then $k m \le n$. -/
theorem mul_le_of_snailRaceCount_ne_zero {m n k : ℕ} (h : snailRaceCount m n k ≠ 0) :
    k * m ≤ n :=
  Nat.le_of_not_lt fun hlt ↦ h (snailRaceCount_eq_zero_of_mul_lt hlt)

/-- If $m \ge 1$ and $k > \lfloor n / m \rfloor$ in $\mathbb{N}$, then $r_m(n, k) = 0$. -/
theorem snailRaceCount_eq_zero_of_div_lt {m n k : ℕ} (hm : 1 ≤ m) (h : n / m < k) :
    snailRaceCount m n k = 0 :=
  snailRaceCount_eq_zero_of_mul_lt ((Nat.div_lt_iff_lt_mul hm).mp h)

/-- If $m \ge 1$ and $k > \lfloor n / m \rfloor$ (with real floor), then $r_m(n, k) = 0$. -/
theorem snailRaceCount_eq_zero_of_floor_lt {m n k : ℕ} (hm : 1 ≤ m)
    (h : Int.floor ((n : ℝ) / m) < k) :
    snailRaceCount m n k = 0 := by
  have hreal : (n : ℝ) / (m : ℝ) < (k : ℝ) := by simpa using Int.floor_lt.mp h
  have hmul : (n : ℝ) < ((k * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hm)).mp hreal
  exact snailRaceCount_eq_zero_of_mul_lt (Nat.cast_lt.mp hmul)

/-- Product-of-binomials evaluation: for $m \ge 1$ and $n \ge 0$,
$r_m(mn, n) = \prod_{j=1}^n \binom{jm}{m}$. -/
theorem snailRaceCount_mul_eq_prod_choose {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    snailRaceCount m (m * n) n = ∏ j ∈ Finset.Icc 1 n, (j * m).choose m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : 1 ≤ m * (n + 1) := Nat.mul_pos hm (Nat.succ_pos n)
    rw [snailRaceCount_recurrence_succ hm hmul n]
    have hmul_comm : m * (n + 1) = (n + 1) * m := mul_comm _ _
    have h1 :
        ∑ i ∈ Finset.Icc 1 (m - 1), (m * (n + 1)).choose i * snailRaceCount m (m * (n + 1) - i)
          (n + 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [snailRaceCount_eq_zero_of_mul_lt (by omega), mul_zero]
    have h2 :
        ∑ i ∈ Finset.Icc m (m * (n + 1)),
            (m * (n + 1)).choose i * snailRaceCount m (m * (n + 1) - i) n =
          (m * (n + 1)).choose m * snailRaceCount m (m * n) n := by
      have hm_mem : m ∈ Finset.Icc m (m * (n + 1)) :=
        Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_mul_of_pos_right m (Nat.succ_pos n)⟩
      rw [Finset.sum_eq_single_of_mem m hm_mem]
      · have hsub : m * (n + 1) - m = m * n := by rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
        rw [hsub]
      · intro i hi hne
        rw [Finset.mem_Icc] at hi
        have hlt : m < i := Nat.lt_of_le_of_ne hi.1 hne.symm
        have hnm : m * (n + 1) = n * m + m := by rw [hmul_comm, Nat.succ_mul]
        rw [snailRaceCount_eq_zero_of_mul_lt (by omega), mul_zero]
    rw [h1, zero_add, h2, ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), hmul_comm]

/-- Multiplicative factorial identity: for $m \ge 1$ and $n \ge 0$,
$r_m(mn, n) \cdot (m!)^n = (mn)!$. -/
theorem snailRaceCount_mul_mul_factorial_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    snailRaceCount m (m * n) n * (m.factorial) ^ n = (m * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : snailRaceCount m (m * (n + 1)) (n + 1) =
        ((n + 1) * m).choose m * snailRaceCount m (m * n) n := by
      rw [snailRaceCount_mul_eq_prod_choose hm (n + 1), snailRaceCount_mul_eq_prod_choose hm n]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
    have hle : m ≤ m * (n + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos n)
    have hsub : m * (n + 1) - m = m * n := by rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]
    have hchoose : (m * (n + 1)).choose m * m.factorial * (m * n).factorial =
        (m * (n + 1)).factorial := by
      simpa [hsub] using Nat.choose_mul_factorial_mul_factorial hle
    calc
      snailRaceCount m (m * (n + 1)) (n + 1) * (m.factorial) ^ (n + 1)
          = (((n + 1) * m).choose m * snailRaceCount m (m * n) n) *
              ((m.factorial) ^ n * m.factorial) := by rw [hmul, pow_succ]
      _ = ((m * (n + 1)).choose m * m.factorial) *
            (snailRaceCount m (m * n) n * (m.factorial) ^ n) := by
          rw [mul_comm (n + 1) m]; ring
      _ = ((m * (n + 1)).choose m * m.factorial) * (m * n).factorial := by rw [ih]
      _ = (m * (n + 1)).factorial := hchoose

/-- Exact division form in $\mathbb{N}$: for $m \ge 1$ and $n \ge 0$,
$r_m(mn, n) = (mn)! / (m!)^n$. -/
theorem snailRaceCount_mul_eq_div {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    snailRaceCount m (m * n) n = (m * n).factorial / (m.factorial) ^ n := by
  have hpos : 0 < (m.factorial) ^ n := pow_pos (Nat.factorial_pos m) n
  rw [← snailRaceCount_mul_mul_factorial_pow hm n, Nat.mul_div_cancel _ hpos]

end Example2

end Papers.arxiv_2607_02085
