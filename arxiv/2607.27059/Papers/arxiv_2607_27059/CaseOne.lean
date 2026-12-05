module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tang and Wenjing He,
   "On a problem of minimal additive complements for not eventually periodic S-difference sets",
   arXiv:2607.27059 (v1), https://arxiv.org/abs/2607.27059v1. Original paper copyright (c) 2026
   Min Tang and Wenjing He, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27059.CaseOneBlocks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 1 (`s₁ = 1`) Construction for INEP S-Difference Sets

This module completes the formalization of Section 3.1 (Case 1: `1 ∈ S`) of `arXiv:2607.27059v1`
on top of the inductive tower and Step-1 bounds in `Papers.arxiv_2607_27059.CaseOneBlocks`.
Using the inductively constructed chain of finite sets `W_n`, negative witness targets `d_n`, and
complement elements `c_n`, we establish consecutive-difference preservation across Steps 2 and 3,
prove that the union `W : Set ℕ` is an infinite, not eventually periodic (INEP) `S`-difference set,
and verify that `C = Set.range c` is a minimal additive complement to `W` in `ℤ`.

## Main declarations

- `Papers.arxiv_2607_27059.CaseOne.WSeq_props`: nonemptiness, minimum `0`, maximum `-2 * c_n`,
  and `HasConsecutiveDiffsIn (WSeq S n) S` for every stage `n`.
- `Papers.arxiv_2607_27059.CaseOne.limitW`, `Papers.arxiv_2607_27059.CaseOne.compC`:
  limit `S`-difference set `W : Set ℕ` and minimal additive complement `C : Set ℤ`.
- `Papers.arxiv_2607_27059.CaseOne.isInepDiffSet_limitW`: proof that `limitW S` is an INEP
  `S`-difference set.
- `Papers.arxiv_2607_27059.CaseOne.isMinimalAddComplement_compC`: proof that `compC S` is a
  minimal additive complement to `((↑) : ℕ → ℤ) '' limitW S` in `ℤ`.
- `Papers.arxiv_2607_27059.exists_isInepDiffSet_and_hasMinimalAddComplement_of_one_mem`:
  existence of an INEP `S`-difference set admitting a minimal additive complement whenever
  `2 ≤ S.card`, `∀ s ∈ S, 0 < s`, and `1 ∈ S`.

## Source correspondence

Corresponds to Section 3.1 (Case 1: `s₁ = 1`) of `arXiv:2607.27059v1`, completing
`\label{eq3.3}`, and `\label{eeq2.14}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27059

namespace CaseOne

open scoped Pointwise

/-! ### 1. Step 2 (`V2`) and Step 3 (`V3`) block properties and gluing -/

private lemma brauerChain_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) {s₀ : ℕ} {rest : List ℕ} (a m : ℤ) (hm : (S.brauerPosBound : ℤ) < m)
    (hlist : (∀ s, s ∈ s₀ :: rest ↔ s ∈ S) ∧
      apChainSpan (brauerCoeff S m) (s₀ :: rest) =
        ∑ s ∈ S, (s : ℤ) * (brauerCoeff S m s : ℤ)) :
    ∃ hne : (apChain a (brauerCoeff S m) (s₀ :: rest)).Nonempty,
      (apChain a (brauerCoeff S m) (s₀ :: rest)).min' hne = a + (s₀ : ℤ) ∧
      (apChain a (brauerCoeff S m) (s₀ :: rest)).max' hne = a + m ∧
      HasConsecutiveDiffsIn (apChain a (brauerCoeff S m) (s₀ :: rest)) S := by
  obtain ⟨hcoeff_pos, hcoeff_sum⟩ := brauerCoeff_spec hcard hpos h1 hm
  obtain ⟨hne, hmin, hmax, hdiff⟩ := apChain_props (s₀ :: rest) a (List.cons_ne_nil _ _)
    (fun s hs ↦ (hlist.1 s).mp hs)
    (fun s hs ↦ hpos s ((hlist.1 s).mp hs))
    (fun s hs ↦ hcoeff_pos s ((hlist.1 s).mp hs))
  exact ⟨hne, hmin, by rw [hmax, hlist.2, hcoeff_sum], hdiff⟩

private lemma subBlock_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (cCurr : ℤ) (k : ℕ) :
    ∃ hne : (subBlock S (dSeq S) cCurr k).Nonempty,
      (subBlock S (dSeq S) cCurr k).min' hne = dSeq S (k + 1) - cCurr - 1 + (sMax S : ℤ) ∧
      (subBlock S (dSeq S) cCurr k).max' hne = dSeq S k - cCurr - 1 ∧
      HasConsecutiveDiffsIn (subBlock S (dSeq S) cCurr k) S := by
  have hstep := fact_one_dSeq_step hcard hpos h1 k
  have hsB2 : (2 : ℤ) ≤ (S.brauerPosBound : ℤ) := by
    exact_mod_cast two_le_brauerPosBound hcard hpos h1
  simp only [subBlock_def]
  obtain ⟨hne, hmin, hmax, hdiff⟩ := brauerChain_props hcard hpos h1
    (dSeq S (k + 1) - cCurr - 1) (dSeq S k - dSeq S (k + 1)) (by linarith)
    (sMaxFirst_props hcard _)
  exact ⟨hne, hmin, hmax.trans (by ring), hdiff⟩

private lemma appendSubBlocks_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (cCurr : ℤ) :
    ∀ (m : ℕ) (acc : Finset ℤ) (hne : acc.Nonempty),
      acc.max' hne = dSeq S m - cCurr - 1 →
      HasConsecutiveDiffsIn acc S →
      ∃ hne' : (appendSubBlocks S (dSeq S) cCurr m acc).Nonempty,
        (appendSubBlocks S (dSeq S) cCurr m acc).min' hne' = acc.min' hne ∧
        (appendSubBlocks S (dSeq S) cCurr m acc).max' hne' = dSeq S 0 - cCurr - 1 ∧
        HasConsecutiveDiffsIn (appendSubBlocks S (dSeq S) cCurr m acc) S
  | 0, acc, hne, hmax, hdiff => ⟨hne, rfl, hmax, hdiff⟩
  | k + 1, acc, hne, hmax, hdiff => by
    obtain ⟨hneB, hminB, hmaxB, hdiffB⟩ := subBlock_props hcard hpos h1 cCurr k
    obtain ⟨hneU, hminU, hmaxU, hdiffU⟩ := glue_blocks (sMax_mem hcard)
      (hpos _ (sMax_mem hcard)) hne hneB (by rw [hminB, hmax]) hdiff hdiffB
    obtain ⟨hne', hmin', hmax', hdiff'⟩ :=
      appendSubBlocks_props hcard hpos h1 cCurr k _ hneU (hmaxU.trans hmaxB) hdiffU
    exact ⟨hne', hmin'.trans hminU, hmax', hdiff'⟩

/-- Nonemptiness, minimum, maximum, and `HasConsecutiveDiffsIn` for `V2₀ S n`. -/
theorem V2₀_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) :
    ∃ hne : (V2₀ S n).Nonempty,
      (V2₀ S n).min' hne = dSeq S (n + 1) - cSeq S (n + 1) + 1 ∧
      (V2₀ S n).max' hne = dSeq S n - cSeq S (n + 1) - 1 ∧
      HasConsecutiveDiffsIn (V2₀ S n) S := by
  have hstep := fact_one_dSeq_step hcard hpos h1 n
  have hsB2 : (2 : ℤ) ≤ (S.brauerPosBound : ℤ) := by
    exact_mod_cast two_le_brauerPosBound hcard hpos h1
  simp only [V2₀_def, buildV2₀_def]
  obtain ⟨hne, hmin, hmax, hdiff⟩ := brauerChain_props hcard hpos h1
    (dSeq S (n + 1) - cSeq S (n + 1)) (dSeq S n - dSeq S (n + 1) - 1) (by linarith)
    (sAscFirst_props h1 _)
  exact ⟨hne, hmin.trans (by norm_num), hmax.trans (by ring), hdiff⟩

/-- Nonemptiness, minimum, maximum, and `HasConsecutiveDiffsIn` for `V2 S n`. -/
theorem V2_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) :
    ∃ hne : (V2 S n).Nonempty,
      (V2 S n).min' hne = dSeq S (n + 1) - cSeq S (n + 1) + 1 ∧
      (V2 S n).max' hne = dSeq S 0 - cSeq S (n + 1) - 1 ∧
      HasConsecutiveDiffsIn (V2 S n) S := by
  obtain ⟨hne₀, hmin₀, hmax₀, hdiff₀⟩ := V2₀_props hcard hpos h1 n
  simp only [V2_def, buildV2_def]
  obtain ⟨hne, hmin, hmax, hdiff⟩ :=
    appendSubBlocks_props hcard hpos h1 (cSeq S (n + 1)) n (V2₀ S n) hne₀ hmax₀ hdiff₀
  exact ⟨hne, hmin.trans hmin₀, hmax, hdiff⟩

/-- Nonemptiness, minimum, maximum, and `HasConsecutiveDiffsIn` for `V3 S n`. -/
theorem V3_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) :
    ∃ hne : (V3 S n).Nonempty,
      (V3 S n).min' hne = dSeq S 0 - cSeq S (n + 1) - 1 + (sMax S : ℤ) ∧
      (V3 S n).max' hne = -2 * cSeq S (n + 1) ∧
      HasConsecutiveDiffsIn (V3 S n) S := by
  have hc_bound := cSeq_le_bound S n
  have hsB2 : (2 : ℤ) ≤ (S.brauerPosBound : ℤ) := by
    exact_mod_cast two_le_brauerPosBound hcard hpos h1
  have hchain : ∃ hne : (buildV3Chain S (cSeq S n) (cSeq S (n + 1))).Nonempty,
      (buildV3Chain S (cSeq S n) (cSeq S (n + 1))).min' hne =
        -1 - cSeq S (n + 1) - 1 + (sMax S : ℤ) ∧
      (buildV3Chain S (cSeq S n) (cSeq S (n + 1))).max' hne =
        -1 - cSeq S (n + 1) - 1 + (-cSeq S n + 2) ∧
      HasConsecutiveDiffsIn (buildV3Chain S (cSeq S n) (cSeq S (n + 1))) S := by
    simp only [buildV3Chain_def]
    exact brauerChain_props hcard hpos h1
      (-1 - cSeq S (n + 1) - 1) (-cSeq S n + 2) (by linarith) (sDesc_props hcard _)
  obtain ⟨hneA, hminA, hmaxA, hdiffA⟩ := hchain
  let A := buildV3Chain S (cSeq S n) (cSeq S (n + 1))
  have hneA' : A.Nonempty := hneA
  have hmaxA' : A.max' hneA' = -cSeq S n - cSeq S (n + 1) := hmaxA.trans (by ring)
  have hminA' : A.min' hneA' = dSeq S 0 - cSeq S (n + 1) - 1 + (sMax S : ℤ) := by
    rw [dSeq_zero]; exact hminA
  have hlt_c : cSeq S (n + 1) < cSeq S n := cSeq_lt_pred S n
  have htail_nn : 0 ≤ -cSeq S (n + 1) + cSeq S n := by linarith
  let B := buildV3Tail (cSeq S n) (cSeq S (n + 1))
  have hneB : B.Nonempty := by
    simp only [B, buildV3Tail_def]
    exact apFinset_nonempty (Nat.zero_le _)
  have hminB : B.min' hneB = -cSeq S n - cSeq S (n + 1) := by
    simpa [B, buildV3Tail_def] using min'_apFinset (by norm_num) (Nat.zero_le _)
  have hmaxB : B.max' hneB = -2 * cSeq S (n + 1) := by
    simp only [B, buildV3Tail_def]
    rw [max'_apFinset (by norm_num) (Nat.zero_le _), Int.toNat_of_nonneg htail_nn]
    ring
  have hdiffB : HasConsecutiveDiffsIn B S := by
    simp only [B, buildV3Tail_def]
    exact hasConsecutiveDiffsIn_apFinset (by norm_num) ⟨1, h1, by norm_num⟩
  have heqAB : A.max' hneA' = B.min' hneB := hmaxA'.trans hminB.symm
  have hneAB : (A ∪ B).Nonempty := hneA'.mono Finset.subset_union_left
  have hminAB : (A ∪ B).min' hneAB = dSeq S 0 - cSeq S (n + 1) - 1 + (sMax S : ℤ) :=
    (min'_union_of_max'_le_min' hneA' hneB heqAB.le).trans hminA'
  have hmaxAB : (A ∪ B).max' hneAB = -2 * cSeq S (n + 1) :=
    (max'_union_of_max'_le_min' hneA' hneB heqAB.le).trans hmaxB
  have hdiffAB : HasConsecutiveDiffsIn (A ∪ B) S :=
    hdiffA.union_of_max_eq_min hdiffB hneA' hneB heqAB
  have hEq : V3 S n = A ∪ B := by rw [V3_def, buildV3_def]
  exact ⟨hEq ▸ hneAB, by simpa [hEq] using hminAB, by simpa [hEq] using hmaxAB, hEq ▸ hdiffAB⟩

/-- Nonemptiness, minimum `0`, maximum `-2 * c_n`, and `HasConsecutiveDiffsIn` for `WSeq S n`. -/
theorem WSeq_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) :
    ∀ n : ℕ, ∃ hne : (WSeq S n).Nonempty,
      (WSeq S n).min' hne = 0 ∧
      (WSeq S n).max' hne = -2 * cSeq S n ∧
      HasConsecutiveDiffsIn (WSeq S n) S
  | 0 => by
    have hne : (WSeq S 0).Nonempty := by
      rw [WSeq_zero]
      exact apFinset_nonempty (Nat.zero_le _)
    refine ⟨hne, ?_, ?_, ?_⟩
    · simpa [WSeq_zero] using min'_apFinset (by norm_num) (Nat.zero_le _)
    · simp only [WSeq_zero, cSeq_zero]
      rw [max'_apFinset (by norm_num) (Nat.zero_le _)]
      push_cast; ring
    · rw [WSeq_zero]
      exact hasConsecutiveDiffsIn_apFinset (by norm_num) ⟨1, h1, by norm_num⟩
  | n + 1 => by
    obtain ⟨hneW, hminW, hmaxW, hdiffW⟩ := WSeq_props hcard hpos h1 n
    obtain ⟨hne1, hmin1, hmax1, hdiff1⟩ := V1_props hcard hpos h1 n
    obtain ⟨hne2, hmin2, hmax2, hdiff2⟩ := V2_props hcard hpos h1 n
    obtain ⟨hne3, hmin3, hmax3, hdiff3⟩ := V3_props hcard hpos h1 n
    have hsM_pos : 0 < sMax S := hpos _ (sMax_mem hcard)
    obtain ⟨hneU1, hminU1, hmaxU1, hdiffU1⟩ := glue_blocks (sMax_mem hcard) hsM_pos hneW hne1
      (by rw [hmin1, hmaxW]) hdiffW hdiff1
    obtain ⟨hneU2, hminU2, hmaxU2, hdiffU2⟩ := glue_blocks h1 Nat.one_pos hneU1 hne2
      (by rw [hmin2, hmaxU1, hmax1]; norm_num) hdiffU1 hdiff2
    obtain ⟨hneU3, hminU3, hmaxU3, hdiffU3⟩ := glue_blocks (sMax_mem hcard) hsM_pos hneU2 hne3
      (by rw [hmin3, hmaxU2, hmax2]) hdiffU2 hdiff3
    have hEq : WSeq S (n + 1) = WSeq S n ∪ V1 S n ∪ V2 S n ∪ V3 S n := WSeq_succ S n
    exact ⟨hEq ▸ hneU3, by simpa [hEq] using hminU3.trans (hminU2.trans (hminU1.trans hminW)),
      by simpa [hEq] using hmaxU3.trans hmax3, hEq ▸ hdiffU3⟩

/-- `WSeq S n` is nonempty at every stage `n`. -/
theorem WSeq_nonempty {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) : (WSeq S n).Nonempty :=
  (WSeq_props hcard hpos h1 n).1

/-- Every element of `WSeq S n` is nonnegative. -/
theorem WSeq_nonneg {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) {x : ℤ} (hx : x ∈ WSeq S n) : 0 ≤ x := by
  obtain ⟨hne, hmin, _, _⟩ := WSeq_props hcard hpos h1 n
  exact hmin ▸ (WSeq S n).min'_le x hx

private lemma min_new_le_of_notMem_WSeq {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hpos : ∀ s ∈ S, 0 < s) (h1 : 1 ∈ S) {n : ℕ} {y : ℤ}
    (hy : y ∈ WSeq S (n + 1)) (hy_not : y ∉ WSeq S n) :
    -2 * cSeq S n + (sMax S : ℤ) ≤ y := by
  obtain ⟨hne1, hmin1, hmax1, _⟩ := V1_props hcard hpos h1 n
  obtain ⟨hne2, hmin2, hmax2, _⟩ := V2_props hcard hpos h1 n
  obtain ⟨hne3, hmin3, _, _⟩ := V3_props hcard hpos h1 n
  have h1_le_2 : (V1 S n).min' hne1 ≤ (V2 S n).min' hne2 := by
    rw [hmin1, hmin2]
    have hle := Finset.min'_le_max' (V1 S n) hne1
    rw [hmin1, hmax1] at hle
    linarith
  have h2_le_3 : (V2 S n).min' hne2 ≤ (V3 S n).min' hne3 := by
    have hle := Finset.min'_le_max' (V2 S n) hne2
    rw [hmax2] at hle
    have hsM_pos : (0 : ℤ) < (sMax S : ℤ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_sMax hcard hpos)
    rw [hmin3]
    linarith
  rw [WSeq_succ] at hy
  rcases Finset.mem_union.mp hy with hyU2 | hy3
  · rcases Finset.mem_union.mp hyU2 with hyU1 | hy2
    · rcases Finset.mem_union.mp hyU1 with hy0 | hy1
      · exact absurd hy0 hy_not
      · exact hmin1 ▸ (V1 S n).min'_le y hy1
    · exact hmin1 ▸ h1_le_2.trans ((V2 S n).min'_le y hy2)
  · exact hmin1 ▸ (h1_le_2.trans h2_le_3).trans ((V3 S n).min'_le y hy3)

private lemma WSeq_end_extension {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) {x y : ℤ} (hx : x ∈ WSeq S n) (hy : y ∈ WSeq S (n + 1))
    (hy_not : y ∉ WSeq S n) : x < y := by
  obtain ⟨hneW, _, hmaxW, _⟩ := WSeq_props hcard hpos h1 n
  have hx_le : x ≤ -2 * cSeq S n := hmaxW ▸ (WSeq S n).le_max' x hx
  have hy_ge : -2 * cSeq S n + (sMax S : ℤ) ≤ y :=
    min_new_le_of_notMem_WSeq hcard hpos h1 hy hy_not
  have hsM_pos : (0 : ℤ) < (sMax S : ℤ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (two_le_sMax hcard hpos)
  linarith

/-! ### 2. Proof that `limitW S` is an INEP `S`-difference set -/

/-- Limit subset `W = {w : ℕ | ∃ n, (w : ℤ) ∈ WSeq S n}` constructed in Case 1 (`1 ∈ S`). -/
noncomputable def limitW (S : Finset ℕ) : Set ℕ :=
  {w : ℕ | ∃ n, (w : ℤ) ∈ WSeq S n}

/-- Definitional unfolding of `limitW`. -/
theorem limitW_def (S : Finset ℕ) : limitW S = {w : ℕ | ∃ n, (w : ℤ) ∈ WSeq S n} := rfl

private lemma WSeq_subset_of_le (S : Finset ℕ) {m n : ℕ} (hmn : m ≤ n) :
    WSeq S m ⊆ WSeq S n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact Set.Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (WSeq_subset_succ S k)

private lemma mem_WSeq_succ_or_gt_V2₀_max {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hpos : ∀ s ∈ S, 0 < s) (h1 : 1 ∈ S) (n : ℕ) {z : ℤ} (hz : z ∈ WSeq S (n + 1)) :
    z ∈ WSeq S n ∪ V1 S n ∪ V2₀ S n ∨ dSeq S n - cSeq S (n + 1) - 1 < z := by
  have hsM_ge2 : (2 : ℤ) ≤ (sMax S : ℤ) := by exact_mod_cast two_le_sMax hcard hpos
  have hd_anti := (dSeq_strictAnti hcard hpos h1).antitone
  rw [WSeq_succ] at hz
  rcases Finset.mem_union.mp hz with hzU2 | hz3
  · rcases Finset.mem_union.mp hzU2 with hzU1 | hz2
    · exact Or.inl (Finset.mem_union_left _ hzU1)
    · simp only [V2_def, buildV2_def] at hz2
      rcases (mem_appendSubBlocks_iff S (dSeq S) (cSeq S (n + 1)) n (V2₀ S n)).mp hz2 with
        hz2₀ | ⟨j, hjn, hzj⟩
      · exact Or.inl (Finset.mem_union_right _ hz2₀)
      · obtain ⟨hneB, hminB, _, _⟩ := subBlock_props hcard hpos h1 (cSeq S (n + 1)) j
        have hz_ge : dSeq S (j + 1) - cSeq S (n + 1) - 1 + (sMax S : ℤ) ≤ z :=
          hminB ▸ (subBlock S (dSeq S) (cSeq S (n + 1)) j).min'_le z hzj
        have hd_le : dSeq S n ≤ dSeq S (j + 1) := hd_anti (Nat.succ_le_of_lt hjn)
        exact Or.inr (by linarith)
  · obtain ⟨hne3, hmin3, _, _⟩ := V3_props hcard hpos h1 n
    have hz_ge : dSeq S 0 - cSeq S (n + 1) - 1 + (sMax S : ℤ) ≤ z :=
      hmin3 ▸ (V3 S n).min'_le z hz3
    have hd_le : dSeq S n ≤ dSeq S 0 := hd_anti (Nat.zero_le n)
    exact Or.inr (by linarith)

private lemma WSeq_exists_consecutive_gap {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hpos : ∀ s ∈ S, 0 < s) (h1 : 1 ∈ S) {s : ℕ} (hs : s ∈ S) (n : ℕ) :
    ∃ x ∈ WSeq S (n + 1), ∃ y ∈ WSeq S (n + 1),
      (WSeq S n).max' (WSeq_nonempty hcard hpos h1 n) ≤ x ∧ x < y ∧
      (∀ z ∈ WSeq S (n + 1), x < z → y ≤ z) ∧ y - x = (s : ℤ) := by
  obtain ⟨hneW, _, hmaxW, _⟩ := WSeq_props hcard hpos h1 n
  obtain ⟨hne1, hmin1, hmax1, _⟩ := V1_props hcard hpos h1 n
  obtain ⟨hne2₀, _, hmax2₀, _⟩ := V2₀_props hcard hpos h1 n
  have hsM_ge2 : (2 : ℤ) ≤ (sMax S : ℤ) := by exact_mod_cast two_le_sMax hcard hpos
  have hle01 : (WSeq S n).max' hneW ≤ (V1 S n).min' hne1 := by rw [hmaxW, hmin1]; linarith
  let A := WSeq S n ∪ V1 S n
  have hneA : A.Nonempty := hneW.mono Finset.subset_union_left
  have hmaxA : A.max' hneA = dSeq S (n + 1) - cSeq S (n + 1) :=
    (max'_union_of_max'_le_min' hneW hne1 hle01).trans hmax1
  have hstep := fact_one_dSeq_step hcard hpos h1 n
  have hsB2 : (2 : ℤ) ≤ (S.brauerPosBound : ℤ) := by
    exact_mod_cast two_le_brauerPosBound hcard hpos h1
  have hgt : (S.brauerPosBound : ℤ) < dSeq S n - dSeq S (n + 1) - 1 := by linarith
  obtain ⟨hcoeff_pos, _⟩ := brauerCoeff_spec hcard hpos h1 hgt
  obtain ⟨hmem_list, _⟩ := sAscFirst_props h1 (brauerCoeff S (dSeq S n - dSeq S (n + 1) - 1))
  obtain ⟨x, hxP, y, hyP, hax, hxy, hconP, hdiff⟩ :=
    apChain_exists_consecutive_of_mem_union (sAscFirst S) hneA hmaxA
      (fun t ht ↦ hpos t ((hmem_list t).mp ht))
      (fun t ht ↦ hcoeff_pos t ((hmem_list t).mp ht)) s ((hmem_list s).mpr hs)
  have hP_eq : A ∪ apChain (dSeq S (n + 1) - cSeq S (n + 1))
      (brauerCoeff S (dSeq S n - dSeq S (n + 1) - 1)) (sAscFirst S) =
      WSeq S n ∪ V1 S n ∪ V2₀ S n := by
    simp only [A, V2₀_def, buildV2₀_def]
  rw [hP_eq] at hxP hyP hconP
  have hP_sub : WSeq S n ∪ V1 S n ∪ V2₀ S n ⊆ WSeq S (n + 1) := by
    intro z hz
    rw [WSeq_succ]
    rcases Finset.mem_union.mp hz with hzA | hz2₀
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzA)
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact (mem_appendSubBlocks_iff S (dSeq S) (cSeq S (n + 1)) n (V2₀ S n)).mpr (Or.inl hz2₀)
  have hy_le_max : y ≤ dSeq S n - cSeq S (n + 1) - 1 := by
    rcases Finset.mem_union.mp hyP with hyA | hy2₀
    · have hy_leA : y ≤ dSeq S (n + 1) - cSeq S (n + 1) := hmaxA ▸ A.le_max' y hyA
      linarith
    · exact hmax2₀ ▸ (V2₀ S n).le_max' y hy2₀
  have hmaxW_le_a : (WSeq S n).max' (WSeq_nonempty hcard hpos h1 n) ≤
      dSeq S (n + 1) - cSeq S (n + 1) := by
    have hle1 := Finset.min'_le_max' (V1 S n) hne1
    have hmaxW' : (WSeq S n).max' (WSeq_nonempty hcard hpos h1 n) = -2 * cSeq S n := hmaxW
    rw [hmaxW']
    rw [hmin1, hmax1] at hle1
    linarith
  refine ⟨x, hP_sub hxP, y, hP_sub hyP, hmaxW_le_a.trans hax, hxy, fun z hz hxz ↦ ?_, hdiff⟩
  rcases mem_WSeq_succ_or_gt_V2₀_max hcard hpos h1 n hz with hzP | hgt_max
  · exact hconP z hzP hxz
  · linarith

/-- `limitW S` is an `S`-difference set. -/
theorem isDiffSet_limitW {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) : IsDiffSet S (limitW S) := by
  refine isDiffSet_iUnion_of_chain (Finset.card_pos.mp (by omega)) (WSeq S)
    (WSeq_nonempty hcard hpos h1)
    (fun n x hx ↦ WSeq_nonneg hcard hpos h1 n hx)
    (WSeq_subset_succ S)
    (fun n x hx y hy hy_not ↦ WSeq_end_extension hcard hpos h1 n hx hy hy_not)
    (fun n ↦ (WSeq_props hcard hpos h1 n).2.2.2)
    (fun s hs n ↦ WSeq_exists_consecutive_gap hcard hpos h1 hs n)

/-- `limitW S` is an infinite, not eventually periodic (INEP) `S`-difference set. -/
theorem isInepDiffSet_limitW {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) : IsInepDiffSet S (limitW S) := by
  refine isInepDiffSet_of_unbounded_ap (isDiffSet_limitW hcard hpos h1)
    Nat.one_pos (sMax_mem hcard) (two_le_sMax hcard hpos) fun L N ↦ ?_
  let n := max L N
  let b_int : ℤ := -2 * cSeq S n + (sMax S : ℤ)
  have hc_le := cSeq_le_bound S n
  have hsB_nn : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
  have hsM_nn : (0 : ℤ) ≤ (sMax S : ℤ) := Int.natCast_nonneg _
  have hn_ge_N : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast le_max_right L N
  have hb_ge_N : (N : ℤ) ≤ b_int := by simp only [b_int]; linarith
  have hb_nn : 0 ≤ b_int := le_trans (Int.natCast_nonneg N) hb_ge_N
  refine ⟨b_int.toNat, by omega, fun t ht ↦ ?_⟩
  have ht_le_n : (t : ℤ) ≤ (n : ℤ) := by exact_mod_cast ht.trans (le_max_left L N)
  have hx_ge := xRun_ge_bound hcard hpos h1 n
  have ht_le_x : t ≤ (xRun S n).toNat := by omega
  have hmem_V1 : b_int + 1 * (t : ℤ) ∈ V1 S n := by
    rw [V1_def, buildV1_def, mem_apFinset_iff]
    exact ⟨t, Nat.zero_le t, ht_le_x, rfl⟩
  refine ⟨n + 1, ?_⟩
  have hcast : ((b_int.toNat + t * 1 : ℕ) : ℤ) = b_int + 1 * (t : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hb_nn]
    ring
  rw [hcast]
  exact V1_subset_WSeq_succ S n hmem_V1

/-! ### 3. Minimal additive complement verification -/

/-- Minimal additive complement `C = Set.range (cSeq S)` constructed in Case 1 (`1 ∈ S`). -/
noncomputable def compC (S : Finset ℕ) : Set ℤ :=
  Set.range (cSeq S)

/-- Definitional unfolding of `compC`. -/
theorem compC_def (S : Finset ℕ) : compC S = Set.range (cSeq S) := rfl

private lemma mem_image_limitW_iff {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) {x : ℤ} :
    x ∈ ((↑) : ℕ → ℤ) '' limitW S ↔ ∃ n, x ∈ WSeq S n := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [limitW_def] at hw
    exact hw
  · rintro ⟨n, hx⟩
    have hx_nn : 0 ≤ x := WSeq_nonneg hcard hpos h1 n hx
    refine ⟨x.toNat, ?_, Int.toNat_of_nonneg hx_nn⟩
    rw [limitW_def]
    refine ⟨n, ?_⟩
    simpa [Int.toNat_of_nonneg hx_nn] using hx

private lemma exists_interval_of_le_of_lt {f : ℕ → ℤ}
    {m : ℤ} (hm0 : f 0 ≤ m) {k : ℕ} (hmk : m < f k) :
    ∃ n, f n ≤ m ∧ m < f (n + 1) := by
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hmr : f r ≤ m
    · exact ⟨r, hmr, hmk⟩
    · exact ih (lt_of_not_ge hmr)

/-- `compC S` is an additive complement to `((↑) : ℕ → ℤ) '' limitW S` in `ℤ`. -/
theorem isAddComplement_compC {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) :
    Set.IsAddComplement (compC S) (((↑) : ℕ → ℤ) '' limitW S) := by
  rw [PaperLib.MinimalAddComplement.isAddComplement_iff]
  intro m
  by_cases hm_neg : m < 0
  · let n : ℕ := (-m).toNat
    have hd_le := dSeq_le_linear hcard hpos h1 (n + 1)
    have hsB_nn : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
    have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg _
    have hm_eq : -(n : ℤ) = m := by simp only [n]; omega
    have hd_lt : dSeq S (n + 1) < m := by push_cast at hd_le; nlinarith
    rw [dSeq_succ] at hd_lt
    obtain ⟨c, hc, w, hw, rfl⟩ := Finset.mem_add.mp (mem_of_nextD_lt hd_lt hm_neg)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨cSeq S j, ⟨j, rfl⟩, w, (mem_image_limitW_iff hcard hpos h1).mpr ⟨n, hw⟩, rfl⟩
  · push Not at hm_neg
    by_cases hm_low : m < -cSeq S 0
    · refine ⟨cSeq S 0, ⟨0, rfl⟩, m - cSeq S 0, ?_, by ring⟩
      rw [mem_image_limitW_iff hcard hpos h1]
      refine ⟨0, ?_⟩
      rw [WSeq_zero, mem_apFinset_iff]
      have hw_nn : 0 ≤ m - cSeq S 0 := by rw [cSeq_zero]; omega
      refine ⟨(m - cSeq S 0).toNat, Nat.zero_le _, ?_, by omega⟩
      rw [cSeq_zero] at hm_low ⊢
      omega
    · push Not at hm_low
      let k : ℕ := (m + 1).toNat
      have hc_le := cSeq_le_bound S k
      have hsB_nn : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
      have hmk : m < -cSeq S k := by simp only [k] at hc_le ⊢; omega
      obtain ⟨n, hlo, hhi⟩ :=
        exists_interval_of_le_of_lt (f := fun j ↦ -cSeq S j) hm_low hmk
      let w : ℤ := m - cSeq S (n + 1)
      have hw_tail : w ∈ buildV3Tail (cSeq S n) (cSeq S (n + 1)) := by
        simp only [buildV3Tail_def, mem_apFinset_iff]
        refine ⟨(w - (-cSeq S n - cSeq S (n + 1))).toNat, Nat.zero_le _, ?_, ?_⟩
        · simp only [w]; omega
        · simp only [w]; omega
      have hw_W : w ∈ WSeq S (n + 1) := by
        rw [WSeq_succ, V3_def, buildV3_def]
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hw_tail)
      exact ⟨cSeq S (n + 1), ⟨n + 1, rfl⟩, w,
        (mem_image_limitW_iff hcard hpos h1).mpr ⟨n + 1, hw_W⟩, by simp only [w]; ring⟩

private lemma notMem_WSeq_of_lt_min_new {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hpos : ∀ s ∈ S, 0 < s) (h1 : 1 ∈ S) {n : ℕ} {z : ℤ}
    (hz_not : z ∉ WSeq S n) (hz_lt : z < -2 * cSeq S n + (sMax S : ℤ)) (m : ℕ) :
    z ∉ WSeq S m := by
  induction m with
  | zero =>
    exact fun hz0 ↦ hz_not (WSeq_subset_of_le S (Nat.zero_le n) hz0)
  | succ k ih =>
    by_cases hkn : k + 1 ≤ n
    · exact fun hzk1 ↦ hz_not (WSeq_subset_of_le S hkn hzk1)
    · have hnk : n ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hkn)
      intro hzk1
      by_cases hzk : z ∈ WSeq S k
      · exact ih hzk
      · have hz_ge := min_new_le_of_notMem_WSeq hcard hpos h1 hzk1 hzk
        have hc_le : cSeq S k ≤ cSeq S n := (cSeq_strictAnti S).antitone hnk
        linarith

private lemma sub_notMem_WSeq_of_lt {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) {j n : ℕ} (hjn : j ≤ n) (m : ℕ) :
    dSeq S (n + 1) - cSeq S j ∉ WSeq S m := by
  have hz_not : dSeq S (n + 1) - cSeq S j ∉ WSeq S n := by
    intro hmem
    have hsum : dSeq S (n + 1) ∈ CSet S n + WSeq S n :=
      Finset.mem_add.mpr ⟨cSeq S j, cSeq_mem_CSet S hjn, _, hmem, by ring⟩
    rw [dSeq_succ] at hsum
    exact nextD_notMem _ hsum
  have hc_le : cSeq S n ≤ cSeq S j := (cSeq_strictAnti S).antitone hjn
  have hd_neg : dSeq S (n + 1) < 0 := dSeq_neg S (n + 1)
  have hc_neg : cSeq S n < 0 := cSeq_neg S n
  have hsM_nn : (0 : ℤ) ≤ (sMax S : ℤ) := Int.natCast_nonneg _
  have hz_lt : dSeq S (n + 1) - cSeq S j < -2 * cSeq S n + (sMax S : ℤ) := by linarith
  exact notMem_WSeq_of_lt_min_new hcard hpos h1 hz_not hz_lt m

private lemma sub_notMem_WSeq_of_gt {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) {i r : ℕ} (hir : i ≤ r) (m : ℕ) :
    dSeq S i - cSeq S (r + 1) ∉ WSeq S m := by
  let z : ℤ := dSeq S i - cSeq S (r + 1)
  have hd_strict := dSeq_strictAnti hcard hpos h1
  have hd_anti := hd_strict.antitone
  have hsM_ge2 : (2 : ℤ) ≤ (sMax S : ℤ) := by exact_mod_cast two_le_sMax hcard hpos
  have hz_not_r1 : z ∉ WSeq S (r + 1) := by
    rw [WSeq_succ]
    intro hz
    rcases Finset.mem_union.mp hz with hzU2 | hz3
    · rcases Finset.mem_union.mp hzU2 with hzU1 | hz2
      · rcases Finset.mem_union.mp hzU1 with hzr | hz1
        · obtain ⟨hneW, _, hmaxW, _⟩ := WSeq_props hcard hpos h1 r
          have hz_le : z ≤ -2 * cSeq S r := hmaxW ▸ (WSeq S r).le_max' z hzr
          have hd_gt : dSeq S (r + 1) < dSeq S i :=
            hd_strict (Nat.lt_succ_of_le hir)
          have hsB_nn : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
          simp only [z, cSeq_succ] at hz_le
          linarith
        · obtain ⟨hne1, _, hmax1, _⟩ := V1_props hcard hpos h1 r
          have hz_le : z ≤ dSeq S (r + 1) - cSeq S (r + 1) :=
            hmax1 ▸ (V1 S r).le_max' z hz1
          have hd_gt : dSeq S (r + 1) < dSeq S i :=
            hd_strict (Nat.lt_succ_of_le hir)
          simp only [z] at hz_le
          linarith
      · simp only [V2_def, buildV2_def] at hz2
        rcases (mem_appendSubBlocks_iff S (dSeq S) (cSeq S (r + 1)) r (V2₀ S r)).mp hz2 with
          hz2₀ | ⟨k, hkr, hzk⟩
        · obtain ⟨hne2₀, _, hmax2₀, _⟩ := V2₀_props hcard hpos h1 r
          have hz_le : z ≤ dSeq S r - cSeq S (r + 1) - 1 :=
            hmax2₀ ▸ (V2₀ S r).le_max' z hz2₀
          have hd_le : dSeq S r ≤ dSeq S i := hd_anti hir
          simp only [z] at hz_le
          linarith
        · obtain ⟨hneB, hminB, hmaxB, _⟩ := subBlock_props hcard hpos h1 (cSeq S (r + 1)) k
          by_cases hik : i ≤ k
          · have hz_le : z ≤ dSeq S k - cSeq S (r + 1) - 1 :=
              hmaxB ▸ (subBlock S (dSeq S) (cSeq S (r + 1)) k).le_max' z hzk
            have hd_le : dSeq S k ≤ dSeq S i := hd_anti hik
            simp only [z] at hz_le
            linarith
          · have hk1_le : k + 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_not_ge hik)
            have hz_ge : dSeq S (k + 1) - cSeq S (r + 1) - 1 + (sMax S : ℤ) ≤ z :=
              hminB ▸ (subBlock S (dSeq S) (cSeq S (r + 1)) k).min'_le z hzk
            have hd_le : dSeq S i ≤ dSeq S (k + 1) := hd_anti hk1_le
            simp only [z] at hz_ge
            linarith
    · obtain ⟨hne3, hmin3, _, _⟩ := V3_props hcard hpos h1 r
      have hz_ge : dSeq S 0 - cSeq S (r + 1) - 1 + (sMax S : ℤ) ≤ z :=
        hmin3 ▸ (V3 S r).min'_le z hz3
      have hd_le : dSeq S i ≤ dSeq S 0 := hd_anti (Nat.zero_le i)
      simp only [z] at hz_ge
      linarith
  have hd_neg : dSeq S i < 0 := dSeq_neg S i
  have hc_neg : cSeq S (r + 1) < 0 := cSeq_neg S (r + 1)
  have hz_lt : z < -2 * cSeq S (r + 1) + (sMax S : ℤ) := by simp only [z]; linarith
  exact notMem_WSeq_of_lt_min_new hcard hpos h1 hz_not_r1 hz_lt m

/-- `compC S` is a minimal additive complement to `((↑) : ℕ → ℤ) '' limitW S` in `ℤ`. -/
theorem isMinimalAddComplement_compC {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hpos : ∀ s ∈ S, 0 < s) (h1 : 1 ∈ S) :
    Set.IsMinimalAddComplement (compC S) (((↑) : ℕ → ℤ) '' limitW S) := by
  refine PaperLib.MinimalAddComplement.IsMinimalAddComplement.of_unique_sum
    (isAddComplement_compC hcard hpos h1) ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨dSeq S i, ?_⟩
  rintro _ ⟨j, rfl⟩ w hw hsum
  obtain ⟨m, hwm⟩ := (mem_image_limitW_iff hcard hpos h1).mp hw
  have hw_eq : w = dSeq S i - cSeq S j := by linarith
  rw [hw_eq] at hwm
  rcases lt_trichotomy j i with hji | rfl | hij
  · cases i with
    | zero => omega
    | succ n =>
      exact absurd hwm (sub_notMem_WSeq_of_lt hcard hpos h1 (Nat.lt_succ_iff.mp hji) m)
  · rfl
  · cases j with
    | zero => omega
    | succ r =>
      exact absurd hwm (sub_notMem_WSeq_of_gt hcard hpos h1 (Nat.lt_succ_iff.mp hij) m)

end CaseOne

/-- **Case 1 (`1 ∈ S`, Section 3.1)**: for any finite set `S : Finset ℕ` of at least two positive
integers containing `1`, there exists an infinite, not eventually periodic `S`-difference set
`W : Set ℕ` admitting a minimal additive complement in `ℤ`. -/
theorem exists_isInepDiffSet_and_hasMinimalAddComplement_of_one_mem {S : Finset ℕ}
    (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s) (h1 : 1 ∈ S) :
    ∃ W : Set ℕ, IsInepDiffSet S W ∧ HasMinimalAddComplement W :=
  ⟨CaseOne.limitW S, CaseOne.isInepDiffSet_limitW hcard hpos h1,
    hasMinimalAddComplement_iff.mpr
      ⟨CaseOne.compC S, CaseOne.isMinimalAddComplement_compC hcard hpos h1⟩⟩

end Papers.arxiv_2607_27059
