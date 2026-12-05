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

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2607_27059.ChainBlocks

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Inductive Tower and Step-1 Block Bounds for the `1 ∈ S` Construction

This module builds the coherent inductive sequence `(dSeq, cSeq, WSeq)` and the block components
`V1`, `V2₀`, `V2`, and `V3` used in the Case 1 (`1 ∈ S`) construction of `arXiv:2607.27059v1`,
establishing the initial-block (`V1`) membership properties and the step decay bound for `dSeq`.

## Main declarations

- `Papers.arxiv_2607_27059.CaseOne.sMax`, `Papers.arxiv_2607_27059.CaseOne.sAscFirst`,
  `Papers.arxiv_2607_27059.CaseOne.sMaxFirst`, `Papers.arxiv_2607_27059.CaseOne.sDesc`:
  maximum element and ordered step lists of a finite set `S : Finset ℕ`.
- `Papers.arxiv_2607_27059.CaseOne.nextD`, `Papers.arxiv_2607_27059.CaseOne.brauerCoeff`:
  largest negative uncovered integer selector and positive Brauer linear combination coefficients.
- `Papers.arxiv_2607_27059.CaseOne.buildV1`, `Papers.arxiv_2607_27059.CaseOne.subBlock`,
  `Papers.arxiv_2607_27059.CaseOne.appendSubBlocks`, `Papers.arxiv_2607_27059.CaseOne.buildV2₀`,
  `Papers.arxiv_2607_27059.CaseOne.buildV2`, `Papers.arxiv_2607_27059.CaseOne.buildV3Chain`,
  `Papers.arxiv_2607_27059.CaseOne.buildV3Tail`, `Papers.arxiv_2607_27059.CaseOne.buildV3`:
  finite arithmetic-progression and chained-AP block builders.
- `Papers.arxiv_2607_27059.CaseOne.dSeq`, `Papers.arxiv_2607_27059.CaseOne.cSeq`,
  `Papers.arxiv_2607_27059.CaseOne.WSeq`, `Papers.arxiv_2607_27059.CaseOne.CSet`,
  `Papers.arxiv_2607_27059.CaseOne.V1`, `Papers.arxiv_2607_27059.CaseOne.V2₀`,
  `Papers.arxiv_2607_27059.CaseOne.V2`, `Papers.arxiv_2607_27059.CaseOne.V3`,
  `Papers.arxiv_2607_27059.CaseOne.xRun`:
  inductive tower sequences and block specializations.
- `Papers.arxiv_2607_27059.CaseOne.V1_props`, `Papers.arxiv_2607_27059.CaseOne.prop1_mem_V1`,
  `Papers.arxiv_2607_27059.CaseOne.fact_one_dSeq_step`,
  `Papers.arxiv_2607_27059.CaseOne.dSeq_strictAnti`,
  `Papers.arxiv_2607_27059.CaseOne.dSeq_le_linear`,
  `Papers.arxiv_2607_27059.CaseOne.mem_appendSubBlocks_iff`,
  `Papers.arxiv_2607_27059.CaseOne.glue_blocks`:
  extrema, consecutive-difference gluing, and negative-witness decay bounds.

## Source correspondence

Corresponds to the inductive setup, `FACT I`, and `\label{Prop-1}`
in Section 3.1 of `arXiv:2607.27059v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27059.CaseOne

open scoped Pointwise

/-! ### 1. Elementary properties of `S` when `1 ∈ S` -/

/-- Totalized maximum element of `S : Finset ℕ`, returning `0` when `S` is empty. -/
def sMax (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h else 0

/-- Definitional unfolding of `sMax`. -/
theorem sMax_def (S : Finset ℕ) : sMax S = if h : S.Nonempty then S.max' h else 0 := rfl

/-- On a nonempty finite set `S : Finset ℕ`, `sMax S` equals `S.max' hne`. -/
theorem sMax_eq_max' {S : Finset ℕ} (hne : S.Nonempty) : sMax S = S.max' hne := by
  simp [sMax_def, hne]

private lemma nonempty_of_two_le_card {S : Finset ℕ} (hcard : 2 ≤ S.card) : S.Nonempty :=
  Finset.card_pos.mp (by omega)

private lemma min'_eq_one {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) : S.min' hne = 1 := by
  have hle : S.min' hne ≤ 1 := S.min'_le 1 h1
  have hge : 1 ≤ S.min' hne := hpos _ (S.min'_mem hne)
  omega

private lemma gcd_eq_one_of_one_mem {S : Finset ℕ} (h1 : 1 ∈ S) : S.gcd id = 1 :=
  Nat.dvd_one.mp (Finset.gcd_dvd h1)

/-- For `2 ≤ S.card`, `sMax S` belongs to `S`. -/
theorem sMax_mem {S : Finset ℕ} (hcard : 2 ≤ S.card) : sMax S ∈ S := by
  have hne := nonempty_of_two_le_card hcard
  rw [sMax_eq_max' hne]
  exact S.max'_mem hne

/-- For `2 ≤ S.card` and positive elements, `2 ≤ sMax S`. -/
theorem two_le_sMax {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s) :
    2 ≤ sMax S := by
  have hne := nonempty_of_two_le_card hcard
  rw [sMax_eq_max' hne]
  by_contra! hlt
  have hsub : S ⊆ {1} := by
    intro x hx
    have hx1 : 1 ≤ x := hpos x hx
    have hxmax : x ≤ S.max' hne := S.le_max' x hx
    exact Finset.mem_singleton.mpr (by omega)
  have hle1 : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

private lemma sMax_le_brauerPosBound {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hpos : ∀ s ∈ S, 0 < s) (h1 : 1 ∈ S) :
    sMax S ≤ S.brauerPosBound := by
  have hne := nonempty_of_two_le_card hcard
  have hmin : S.min' hne = 1 := min'_eq_one hne hpos h1
  have hbrauer := Finset.brauerPosBound_add_min_add_max hcard hne
  rw [hmin, one_mul, ← sMax_eq_max' hne] at hbrauer
  have hsM_mem : sMax S ∈ S := sMax_mem hcard
  have hsM_ge2 : 2 ≤ sMax S := two_le_sMax hcard hpos
  have h1_erase : 1 ∈ S.erase (sMax S) := Finset.mem_erase.mpr ⟨by omega, h1⟩
  have hsum1 := Finset.add_sum_erase S id hsM_mem
  have hsum2 := Finset.add_sum_erase (S.erase (sMax S)) id h1_erase
  simp only [id_eq] at hsum1 hsum2
  omega

/-- Lower bound `2 ≤ S.brauerPosBound` when `2 ≤ S.card`, `0 < s` for all `s ∈ S`, and `1 ∈ S`. -/
theorem two_le_brauerPosBound {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hpos : ∀ s ∈ S, 0 < s) (h1 : 1 ∈ S) :
    2 ≤ S.brauerPosBound :=
  (two_le_sMax hcard hpos).trans (sMax_le_brauerPosBound hcard hpos h1)

/-! ### 2. Ordered step lists of `S` and `apChainSpan` evaluation -/

/-- Step list of `S` starting with `1`, followed by `S \ {1}` sorted in ascending order. -/
def sAscFirst (S : Finset ℕ) : List ℕ :=
  1 :: (S.erase 1).sort (· ≤ ·)

/-- Definitional unfolding of `sAscFirst`. -/
theorem sAscFirst_def (S : Finset ℕ) : sAscFirst S = 1 :: (S.erase 1).sort (· ≤ ·) := rfl

/-- Step list of `S` starting with `sMax S`, followed by `S \ {sMax S}` in ascending order. -/
def sMaxFirst (S : Finset ℕ) : List ℕ :=
  sMax S :: (S.erase (sMax S)).sort (· ≤ ·)

/-- Definitional unfolding of `sMaxFirst`. -/
theorem sMaxFirst_def (S : Finset ℕ) :
    sMaxFirst S = sMax S :: (S.erase (sMax S)).sort (· ≤ ·) := rfl

/-- Step list of `S` starting with `sMax S`, followed by `S \ {sMax S}` in descending order. -/
def sDesc (S : Finset ℕ) : List ℕ :=
  sMax S :: ((S.erase (sMax S)).sort (· ≤ ·)).reverse

/-- Definitional unfolding of `sDesc`. -/
theorem sDesc_def (S : Finset ℕ) :
    sDesc S = sMax S :: ((S.erase (sMax S)).sort (· ≤ ·)).reverse := rfl

private lemma apChainSpan_eq_sum_toFinset (coeff : ℕ → ℕ) :
    ∀ {L : List ℕ}, L.Nodup →
      apChainSpan coeff L = ∑ s ∈ L.toFinset, (s : ℤ) * (coeff s : ℤ)
  | [], _ => by simp
  | s :: rest, hnd => by
    obtain ⟨hs_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hs_not_fin : s ∉ rest.toFinset := by simpa using hs_not
    rw [apChainSpan_cons, List.toFinset_cons, Finset.sum_insert hs_not_fin,
      apChainSpan_eq_sum_toFinset coeff hnd_rest]

private lemma cons_erase_list_props {S : Finset ℕ} {s₀ : ℕ} (hs₀ : s₀ ∈ S) {rest : List ℕ}
    (hnd_rest : rest.Nodup) (hmem_rest : ∀ s, s ∈ rest ↔ s ∈ S.erase s₀) (coeff : ℕ → ℕ) :
    (∀ s, s ∈ s₀ :: rest ↔ s ∈ S) ∧
      apChainSpan coeff (s₀ :: rest) = ∑ s ∈ S, (s : ℤ) * (coeff s : ℤ) := by
  have hnd : (s₀ :: rest).Nodup :=
    List.nodup_cons.mpr ⟨fun h ↦ Finset.notMem_erase s₀ S ((hmem_rest s₀).mp h), hnd_rest⟩
  have hmem : ∀ s, s ∈ s₀ :: rest ↔ s ∈ S := fun s ↦ by
    simp only [List.mem_cons, hmem_rest, Finset.mem_erase]
    exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hs₀) And.right,
      fun hs ↦ if h : s = s₀ then Or.inl h else Or.inr ⟨h, hs⟩⟩
  have hfin : (s₀ :: rest).toFinset = S := by ext s; simpa using hmem s
  exact ⟨hmem, by rw [apChainSpan_eq_sum_toFinset coeff hnd, hfin]⟩

/-- Membership and `apChainSpan` sum evaluation for `sAscFirst S` when `1 ∈ S`. -/
theorem sAscFirst_props {S : Finset ℕ} (h1 : 1 ∈ S) (coeff : ℕ → ℕ) :
    (∀ s, s ∈ sAscFirst S ↔ s ∈ S) ∧
      apChainSpan coeff (sAscFirst S) = ∑ s ∈ S, (s : ℤ) * (coeff s : ℤ) :=
  cons_erase_list_props h1 (Finset.sort_nodup _ _) (fun _ ↦ Finset.mem_sort _) coeff

/-- Membership and `apChainSpan` sum evaluation for `sMaxFirst S` when `2 ≤ S.card`. -/
theorem sMaxFirst_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (coeff : ℕ → ℕ) :
    (∀ s, s ∈ sMaxFirst S ↔ s ∈ S) ∧
      apChainSpan coeff (sMaxFirst S) = ∑ s ∈ S, (s : ℤ) * (coeff s : ℤ) :=
  cons_erase_list_props (sMax_mem hcard) (Finset.sort_nodup _ _) (fun _ ↦ Finset.mem_sort _) coeff

/-- Membership and `apChainSpan` sum evaluation for `sDesc S` when `2 ≤ S.card`. -/
theorem sDesc_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (coeff : ℕ → ℕ) :
    (∀ s, s ∈ sDesc S ↔ s ∈ S) ∧
      apChainSpan coeff (sDesc S) = ∑ s ∈ S, (s : ℤ) * (coeff s : ℤ) :=
  cons_erase_list_props (sMax_mem hcard) (List.nodup_reverse.mpr (Finset.sort_nodup _ _))
    (fun _ ↦ List.mem_reverse.trans (Finset.mem_sort (· ≤ ·))) coeff

/-! ### 3. Largest negative uncovered integer `nextD` and Brauer coefficient selector -/

/-- Strict negative lower bound strictly below every element of `WC : Finset ℤ`. -/
def lowBound (WC : Finset ℤ) : ℤ :=
  if h : WC.Nonempty then min (-1) (WC.min' h - 1) else -1

/-- Definitional unfolding of `lowBound`. -/
theorem lowBound_def (WC : Finset ℤ) :
    lowBound WC = if h : WC.Nonempty then min (-1) (WC.min' h - 1) else -1 := rfl

private lemma lowBound_neg (WC : Finset ℤ) : lowBound WC < 0 := by
  by_cases h : WC.Nonempty <;> simp [lowBound_def, h]

private lemma lowBound_notMem (WC : Finset ℤ) : lowBound WC ∉ WC := by
  by_cases h : WC.Nonempty
  · simp only [lowBound_def, h, ↓reduceDIte]
    intro hmem
    have hle := WC.min'_le _ hmem
    omega
  · simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.notMem_empty, not_false_eq_true]

/-- Nonempty finite set of negative candidate integers outside `WC : Finset ℤ`. -/
def candNeg (WC : Finset ℤ) : Finset ℤ :=
  (Finset.Ico (lowBound WC) 0).filter (· ∉ WC)

/-- Definitional unfolding of `candNeg`. -/
theorem candNeg_def (WC : Finset ℤ) :
    candNeg WC = (Finset.Ico (lowBound WC) 0).filter (· ∉ WC) := rfl

private lemma lowBound_mem_candNeg (WC : Finset ℤ) : lowBound WC ∈ candNeg WC :=
  Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, lowBound_neg WC⟩, lowBound_notMem WC⟩

/-- `candNeg WC` is always nonempty because `lowBound WC ∈ candNeg WC`. -/
theorem candNeg_nonempty (WC : Finset ℤ) : (candNeg WC).Nonempty :=
  ⟨lowBound WC, lowBound_mem_candNeg WC⟩

/-- Largest negative integer not belonging to `WC : Finset ℤ`. -/
def nextD (WC : Finset ℤ) : ℤ :=
  (candNeg WC).max' (candNeg_nonempty WC)

/-- Definitional unfolding of `nextD`. -/
theorem nextD_def (WC : Finset ℤ) : nextD WC = (candNeg WC).max' (candNeg_nonempty WC) := rfl

private lemma nextD_mem_candNeg (WC : Finset ℤ) : nextD WC ∈ candNeg WC :=
  Finset.max'_mem (candNeg WC) (candNeg_nonempty WC)

/-- `nextD WC` is strictly negative. -/
theorem nextD_neg (WC : Finset ℤ) : nextD WC < 0 :=
  (Finset.mem_Ico.mp (Finset.mem_filter.mp (nextD_mem_candNeg WC)).1).2

/-- `nextD WC` does not belong to `WC`. -/
theorem nextD_notMem (WC : Finset ℤ) : nextD WC ∉ WC :=
  (Finset.mem_filter.mp (nextD_mem_candNeg WC)).2

/-- Every negative integer strictly larger than `nextD WC` belongs to `WC`. -/
theorem mem_of_nextD_lt {WC : Finset ℤ} {m : ℤ} (hgt : nextD WC < m) (hneg : m < 0) :
    m ∈ WC := by
  by_contra hnot
  have hlow_le : lowBound WC ≤ nextD WC :=
    Finset.le_max' (candNeg WC) (lowBound WC) (lowBound_mem_candNeg WC)
  have hm_cand : m ∈ candNeg WC :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlow_le.trans hgt.le, hneg⟩, hnot⟩
  have hm_le : m ≤ nextD WC := Finset.le_max' (candNeg WC) m hm_cand
  omega

private lemma nextD_le_of_forall_mem {WC : Finset ℤ} {b : ℤ}
    (hall : ∀ m, b < m → m < 0 → m ∈ WC) :
    nextD WC ≤ b := by
  by_contra! hgt
  exact nextD_notMem WC (hall (nextD WC) hgt (nextD_neg WC))

/-- Chosen positive coefficient vector `ℕ → ℕ` expressing `m > S.brauerPosBound` as a positive
linear combination of `S` when `2 ≤ S.card`, `∀ s ∈ S, 0 < s`, and `S.gcd id = 1`. -/
noncomputable def brauerCoeff (S : Finset ℕ) (m : ℤ) : ℕ → ℕ :=
  if h : 2 ≤ S.card ∧ (∀ s ∈ S, 0 < s) ∧ S.gcd id = 1 ∧ (S.brauerPosBound : ℤ) < m then
    Classical.choose
      (exists_pos_linear_combination_int_of_gt_brauerPosBound h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    fun _ ↦ 1

/-- Definitional unfolding of `brauerCoeff`. -/
theorem brauerCoeff_def (S : Finset ℕ) (m : ℤ) :
    brauerCoeff S m =
      if h : 2 ≤ S.card ∧ (∀ s ∈ S, 0 < s) ∧ S.gcd id = 1 ∧ (S.brauerPosBound : ℤ) < m then
        Classical.choose
          (exists_pos_linear_combination_int_of_gt_brauerPosBound h.1 h.2.1 h.2.2.1 h.2.2.2)
      else
        fun _ ↦ 1 := rfl

/-- Specification of `brauerCoeff S m` for `1 ∈ S` and `(S.brauerPosBound : ℤ) < m`. -/
theorem brauerCoeff_spec {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) {m : ℤ} (hm : (S.brauerPosBound : ℤ) < m) :
    (∀ s ∈ S, 1 ≤ brauerCoeff S m s) ∧
      ∑ s ∈ S, (s : ℤ) * (brauerCoeff S m s : ℤ) = m := by
  have hcond : 2 ≤ S.card ∧ (∀ s ∈ S, 0 < s) ∧ S.gcd id = 1 ∧ (S.brauerPosBound : ℤ) < m :=
    ⟨hcard, hpos, gcd_eq_one_of_one_mem h1, hm⟩
  rw [brauerCoeff_def]
  split_ifs
  exact Classical.choose_spec
    (exists_pos_linear_combination_int_of_gt_brauerPosBound
      hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2)

/-! ### 4. Coherent inductive construction of `(dSeq, cSeq, WSeq)` -/

/-- Step-1 unit-step arithmetic progression block from `-2 * cPrev + sMax S` to `dCurr - cCurr`. -/
noncomputable def buildV1 (S : Finset ℕ) (cPrev dCurr cCurr : ℤ) : Finset ℤ :=
  apFinset (-2 * cPrev + (sMax S : ℤ)) 1 0 (dCurr - cCurr + 2 * cPrev - (sMax S : ℤ)).toNat

/-- Definitional unfolding of `buildV1`. -/
theorem buildV1_def (S : Finset ℕ) (cPrev dCurr cCurr : ℤ) :
    buildV1 S cPrev dCurr cCurr =
      apFinset (-2 * cPrev + (sMax S : ℤ)) 1 0
        (dCurr - cCurr + 2 * cPrev - (sMax S : ℤ)).toNat := rfl

/-- Single Step-2 chained sub-block bridging `d (k + 1) - cCurr - 1` to `d k - cCurr - 1`. -/
noncomputable def subBlock (S : Finset ℕ) (d : ℕ → ℤ) (cCurr : ℤ) (k : ℕ) : Finset ℤ :=
  apChain (d (k + 1) - cCurr - 1) (brauerCoeff S (d k - d (k + 1))) (sMaxFirst S)

/-- Definitional unfolding of `subBlock`. -/
theorem subBlock_def (S : Finset ℕ) (d : ℕ → ℤ) (cCurr : ℤ) (k : ℕ) :
    subBlock S d cCurr k =
      apChain (d (k + 1) - cCurr - 1) (brauerCoeff S (d k - d (k + 1))) (sMaxFirst S) := rfl

/-- Recursive union of Step-2 sub-blocks `subBlock S d cCurr j` for `j < m` onto `acc`. -/
noncomputable def appendSubBlocks (S : Finset ℕ) (d : ℕ → ℤ) (cCurr : ℤ) :
    ℕ → Finset ℤ → Finset ℤ
  | 0, acc => acc
  | k + 1, acc => appendSubBlocks S d cCurr k (acc ∪ subBlock S d cCurr k)

/-- Definitional unfolding of `appendSubBlocks`. -/
theorem appendSubBlocks_def (S : Finset ℕ) (d : ℕ → ℤ) (cCurr : ℤ) (m : ℕ) (acc : Finset ℤ) :
    appendSubBlocks S d cCurr m acc =
      match m with
      | 0 => acc
      | k + 1 => appendSubBlocks S d cCurr k (acc ∪ subBlock S d cCurr k) := by
  cases m <;> rfl

/-- Base evaluation of `appendSubBlocks` at `0`. -/
@[simp]
theorem appendSubBlocks_zero (S : Finset ℕ) (d : ℕ → ℤ) (cCurr : ℤ) (acc : Finset ℤ) :
    appendSubBlocks S d cCurr 0 acc = acc := rfl

/-- Recursive step evaluation of `appendSubBlocks` at `k + 1`. -/
@[simp]
theorem appendSubBlocks_succ (S : Finset ℕ) (d : ℕ → ℤ) (cCurr : ℤ) (k : ℕ) (acc : Finset ℤ) :
    appendSubBlocks S d cCurr (k + 1) acc =
      appendSubBlocks S d cCurr k (acc ∪ subBlock S d cCurr k) := rfl

/-- Initial Step-2 chained block bridging `dCurr - cCurr` to `dPrev - cCurr - 1`. -/
noncomputable def buildV2₀ (S : Finset ℕ) (dPrev dCurr cCurr : ℤ) : Finset ℤ :=
  apChain (dCurr - cCurr) (brauerCoeff S (dPrev - dCurr - 1)) (sAscFirst S)

/-- Definitional unfolding of `buildV2₀`. -/
theorem buildV2₀_def (S : Finset ℕ) (dPrev dCurr cCurr : ℤ) :
    buildV2₀ S dPrev dCurr cCurr =
      apChain (dCurr - cCurr) (brauerCoeff S (dPrev - dCurr - 1)) (sAscFirst S) := rfl

/-- Full Step-2 block obtained by appending `n` sub-blocks onto `buildV2₀ S (d n) dCurr cCurr`. -/
noncomputable def buildV2 (S : Finset ℕ) (d : ℕ → ℤ) (n : ℕ) (dCurr cCurr : ℤ) :
    Finset ℤ :=
  appendSubBlocks S d cCurr n (buildV2₀ S (d n) dCurr cCurr)

/-- Definitional unfolding of `buildV2`. -/
theorem buildV2_def (S : Finset ℕ) (d : ℕ → ℤ) (n : ℕ) (dCurr cCurr : ℤ) :
    buildV2 S d n dCurr cCurr = appendSubBlocks S d cCurr n (buildV2₀ S (d n) dCurr cCurr) := rfl

/-- Initial Step-3 chained block bridging `-1 - cCurr - 1` to `-cPrev - cCurr`. -/
noncomputable def buildV3Chain (S : Finset ℕ) (cPrev cCurr : ℤ) : Finset ℤ :=
  apChain (-1 - cCurr - 1) (brauerCoeff S (-cPrev + 2)) (sDesc S)

/-- Definitional unfolding of `buildV3Chain`. -/
theorem buildV3Chain_def (S : Finset ℕ) (cPrev cCurr : ℤ) :
    buildV3Chain S cPrev cCurr =
      apChain (-1 - cCurr - 1) (brauerCoeff S (-cPrev + 2)) (sDesc S) := rfl

/-- Step-3 unit-step tail block bridging `-cPrev - cCurr` up to `-2 * cCurr`. -/
def buildV3Tail (cPrev cCurr : ℤ) : Finset ℤ :=
  apFinset (-cPrev - cCurr) 1 0 (-cCurr + cPrev).toNat

/-- Definitional unfolding of `buildV3Tail`. -/
theorem buildV3Tail_def (cPrev cCurr : ℤ) :
    buildV3Tail cPrev cCurr = apFinset (-cPrev - cCurr) 1 0 (-cCurr + cPrev).toNat := rfl

/-- Full Step-3 block combining `buildV3Chain S cPrev cCurr` and `buildV3Tail cPrev cCurr`. -/
noncomputable def buildV3 (S : Finset ℕ) (cPrev cCurr : ℤ) : Finset ℤ :=
  buildV3Chain S cPrev cCurr ∪ buildV3Tail cPrev cCurr

/-- Definitional unfolding of `buildV3`. -/
theorem buildV3_def (S : Finset ℕ) (cPrev cCurr : ℤ) :
    buildV3 S cPrev cCurr = buildV3Chain S cPrev cCurr ∪ buildV3Tail cPrev cCurr := rfl

/-- State triple `(d, c, W)` carried along the inductive construction. -/
abbrev TowerState : Type :=
  (ℕ → ℤ) × (ℕ → ℤ) × Finset ℤ

/-- Single inductive transition step updating `(d, c, W)` from stage `n` to `n + 1`. -/
noncomputable def towerStep (S : Finset ℕ) (n : ℕ) (st : TowerState) : TowerState :=
  let C_n : Finset ℤ := (Finset.range (n + 1)).image st.2.1
  let dNext : ℤ := nextD (C_n + st.2.2)
  let cNext : ℤ := dNext + 2 * st.2.1 n - 3 * (S.brauerPosBound : ℤ) - (n : ℤ) - 2
  let d' : ℕ → ℤ := Function.update st.1 (n + 1) dNext
  let c' : ℕ → ℤ := Function.update st.2.1 (n + 1) cNext
  let WNext : Finset ℤ :=
    st.2.2 ∪ buildV1 S (st.2.1 n) dNext cNext ∪
      buildV2 S st.1 n dNext cNext ∪ buildV3 S (st.2.1 n) cNext
  (d', c', WNext)

/-- Stage-`n` state of the inductive construction for `S`. -/
noncomputable def tower (S : Finset ℕ) : ℕ → TowerState
  | 0 => (fun _ ↦ -1, fun _ ↦ -2 * (S.brauerPosBound : ℤ) - 2,
      apFinset 0 1 0 (4 * S.brauerPosBound + 4))
  | n + 1 => towerStep S n (tower S n)

/-- Negative witness sequence `d_n` extracted from stage `n` of `tower S`. -/
noncomputable def dSeq (S : Finset ℕ) (n : ℕ) : ℤ := (tower S n).1 n

/-- Definitional unfolding of `dSeq`. -/
theorem dSeq_def (S : Finset ℕ) (n : ℕ) : dSeq S n = (tower S n).1 n := rfl

/-- Complement sequence `c_n` extracted from stage `n` of `tower S`. -/
noncomputable def cSeq (S : Finset ℕ) (n : ℕ) : ℤ := (tower S n).2.1 n

/-- Definitional unfolding of `cSeq`. -/
theorem cSeq_def (S : Finset ℕ) (n : ℕ) : cSeq S n = (tower S n).2.1 n := rfl

/-- Stage-`n` finite approximation `W_n` extracted from `tower S`. -/
noncomputable def WSeq (S : Finset ℕ) (n : ℕ) : Finset ℤ := (tower S n).2.2

/-- Definitional unfolding of `WSeq`. -/
theorem WSeq_def (S : Finset ℕ) (n : ℕ) : WSeq S n = (tower S n).2.2 := rfl

/-- Finite prefix `{c_0, ..., c_n}` of the complement sequence. -/
noncomputable def CSet (S : Finset ℕ) (n : ℕ) : Finset ℤ :=
  (Finset.range (n + 1)).image (cSeq S)

/-- Definitional unfolding of `CSet`. -/
theorem CSet_def (S : Finset ℕ) (n : ℕ) : CSet S n = (Finset.range (n + 1)).image (cSeq S) := rfl

private lemma tower_d_eq_of_le (S : Finset ℕ) :
    ∀ {m k : ℕ}, k ≤ m → (tower S m).1 k = dSeq S k
  | 0, k, hk => by obtain rfl := Nat.le_zero.mp hk; rfl
  | n + 1, k, hk => by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · simp only [tower, towerStep, Function.update_of_ne (Nat.ne_of_lt hlt)]
      exact tower_d_eq_of_le S (Nat.lt_succ_iff.mp hlt)

private lemma tower_c_eq_of_le (S : Finset ℕ) :
    ∀ {m k : ℕ}, k ≤ m → (tower S m).2.1 k = cSeq S k
  | 0, k, hk => by obtain rfl := Nat.le_zero.mp hk; rfl
  | n + 1, k, hk => by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · simp only [tower, towerStep, Function.update_of_ne (Nat.ne_of_lt hlt)]
      exact tower_c_eq_of_le S (Nat.lt_succ_iff.mp hlt)

private lemma appendSubBlocks_congr (S : Finset ℕ) {d₁ d₂ : ℕ → ℤ} (cCurr : ℤ) :
    ∀ (m : ℕ) (acc : Finset ℤ), (∀ j ≤ m, d₁ j = d₂ j) →
      appendSubBlocks S d₁ cCurr m acc = appendSubBlocks S d₂ cCurr m acc
  | 0, acc, _ => rfl
  | k + 1, acc, heq => by
    have hsub : subBlock S d₁ cCurr k = subBlock S d₂ cCurr k := by
      simp only [subBlock_def, heq k (Nat.le_succ k), heq (k + 1) le_rfl]
    simp only [appendSubBlocks_succ, hsub]
    exact appendSubBlocks_congr S cCurr k _ fun j hj ↦ heq j (Nat.le_succ_of_le hj)

private lemma tower_CSet_eq (S : Finset ℕ) (n : ℕ) :
    (Finset.range (n + 1)).image (tower S n).2.1 = CSet S n :=
  Finset.image_congr fun _ hk ↦ tower_c_eq_of_le S (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Initial negative witness `d_0 = -1`. -/
theorem dSeq_zero (S : Finset ℕ) : dSeq S 0 = -1 := rfl

/-- Initial complement element `c_0 = -2 * S.brauerPosBound - 2`. -/
theorem cSeq_zero (S : Finset ℕ) : cSeq S 0 = -2 * (S.brauerPosBound : ℤ) - 2 := rfl

/-- Initial finite approximation `W_0 = {0, 1, ..., 4 * S.brauerPosBound + 4}`. -/
theorem WSeq_zero (S : Finset ℕ) : WSeq S 0 = apFinset 0 1 0 (4 * S.brauerPosBound + 4) := rfl

/-- Inductive recurrence `d_{n+1} = nextD (C_n + W_n)`. -/
theorem dSeq_succ (S : Finset ℕ) (n : ℕ) :
    dSeq S (n + 1) = nextD (CSet S n + WSeq S n) := by
  change Function.update (tower S n).1 (n + 1) _ (n + 1) = _
  rw [Function.update_self, tower_CSet_eq]
  rfl

/-- Inductive recurrence `c_{n+1} = d_{n+1} + 2 * c_n - 3 * S.brauerPosBound - n - 2`. -/
theorem cSeq_succ (S : Finset ℕ) (n : ℕ) :
    cSeq S (n + 1) =
      dSeq S (n + 1) + 2 * cSeq S n - 3 * (S.brauerPosBound : ℤ) - (n : ℤ) - 2 := by
  change Function.update (tower S n).2.1 (n + 1) _ (n + 1) = _
  rw [Function.update_self, tower_c_eq_of_le S le_rfl, dSeq_succ, tower_CSet_eq]
  rfl

/-- Stage-`n` Step-1 block `V_{1,n}`. -/
noncomputable def V1 (S : Finset ℕ) (n : ℕ) : Finset ℤ :=
  buildV1 S (cSeq S n) (dSeq S (n + 1)) (cSeq S (n + 1))

/-- Definitional unfolding of `V1`. -/
theorem V1_def (S : Finset ℕ) (n : ℕ) :
    V1 S n = buildV1 S (cSeq S n) (dSeq S (n + 1)) (cSeq S (n + 1)) := rfl

/-- Stage-`n` initial Step-2 chained block `V_{2,n,0}`. -/
noncomputable def V2₀ (S : Finset ℕ) (n : ℕ) : Finset ℤ :=
  buildV2₀ S (dSeq S n) (dSeq S (n + 1)) (cSeq S (n + 1))

/-- Definitional unfolding of `V2₀`. -/
theorem V2₀_def (S : Finset ℕ) (n : ℕ) :
    V2₀ S n = buildV2₀ S (dSeq S n) (dSeq S (n + 1)) (cSeq S (n + 1)) := rfl

/-- Stage-`n` full Step-2 block `V_{2,n}`. -/
noncomputable def V2 (S : Finset ℕ) (n : ℕ) : Finset ℤ :=
  buildV2 S (dSeq S) n (dSeq S (n + 1)) (cSeq S (n + 1))

/-- Definitional unfolding of `V2`. -/
theorem V2_def (S : Finset ℕ) (n : ℕ) :
    V2 S n = buildV2 S (dSeq S) n (dSeq S (n + 1)) (cSeq S (n + 1)) := rfl

/-- Stage-`n` Step-3 block `V_{3,n}`. -/
noncomputable def V3 (S : Finset ℕ) (n : ℕ) : Finset ℤ :=
  buildV3 S (cSeq S n) (cSeq S (n + 1))

/-- Definitional unfolding of `V3`. -/
theorem V3_def (S : Finset ℕ) (n : ℕ) :
    V3 S n = buildV3 S (cSeq S n) (cSeq S (n + 1)) := rfl

/-- Stage decomposition `W_{n+1} = W_n ∪ V_{1,n} ∪ V_{2,n} ∪ V_{3,n}`. -/
theorem WSeq_succ (S : Finset ℕ) (n : ℕ) :
    WSeq S (n + 1) = WSeq S n ∪ V1 S n ∪ V2 S n ∪ V3 S n := by
  change (tower S n).2.2 ∪ _ ∪ _ ∪ _ = _
  have hd_next : nextD ((Finset.range (n + 1)).image (tower S n).2.1 + (tower S n).2.2) =
      dSeq S (n + 1) := by rw [tower_CSet_eq, dSeq_succ]; rfl
  have hc_next : dSeq S (n + 1) + 2 * cSeq S n - 3 * (S.brauerPosBound : ℤ) - (n : ℤ) - 2 =
      cSeq S (n + 1) := (cSeq_succ S n).symm
  have hd_eq : buildV2 S (tower S n).1 n (dSeq S (n + 1)) (cSeq S (n + 1)) = V2 S n := by
    simp only [V2_def, buildV2_def, tower_d_eq_of_le S (le_refl n)]
    exact appendSubBlocks_congr S _ n _ fun j hj ↦ tower_d_eq_of_le S hj
  rw [tower_c_eq_of_le S le_rfl, hd_next, hc_next, hd_eq]
  rfl

/-! ### 5. Monotonicity of `cSeq`, Step 1 (`V1`), and negative-witness decay -/

/-- Every negative witness `d_n` is strictly negative. -/
theorem dSeq_neg (S : Finset ℕ) : ∀ n : ℕ, dSeq S n < 0
  | 0 => by simp [dSeq_zero]
  | n + 1 => by
    rw [dSeq_succ]
    exact nextD_neg _

/-- Upper bound `c_n ≤ -2 * S.brauerPosBound - 2 - n` for every stage `n`. -/
theorem cSeq_le_bound (S : Finset ℕ) :
    ∀ n : ℕ, cSeq S n ≤ -2 * (S.brauerPosBound : ℤ) - 2 - (n : ℤ)
  | 0 => by simp [cSeq_zero]
  | n + 1 => by
    have ih := cSeq_le_bound S n
    have hd := dSeq_neg S (n + 1)
    have hsB : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
    rw [cSeq_succ]
    push_cast
    linarith

/-- One-step strict decrease `c_{n+1} < c_n`. -/
theorem cSeq_lt_pred (S : Finset ℕ) (n : ℕ) : cSeq S (n + 1) < cSeq S n := by
  have hc := cSeq_le_bound S n
  have hd := dSeq_neg S (n + 1)
  have hsB : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
  rw [cSeq_succ]
  linarith

/-- Strict antitonicity of the complement sequence `cSeq S`. -/
theorem cSeq_strictAnti (S : Finset ℕ) : StrictAnti (cSeq S) :=
  strictAnti_nat_of_succ_lt (cSeq_lt_pred S)

/-- Every complement element `c_n` is strictly negative. -/
theorem cSeq_neg (S : Finset ℕ) (n : ℕ) : cSeq S n < 0 := by
  have hc := cSeq_le_bound S n
  have hsB : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
  linarith

/-- Length parameter of the unit-step arithmetic progression block `V_{1,n}`. -/
noncomputable def xRun (S : Finset ℕ) (n : ℕ) : ℤ :=
  dSeq S (n + 1) - cSeq S (n + 1) + 2 * cSeq S n - (sMax S : ℤ)

/-- Definitional unfolding of `xRun`. -/
theorem xRun_def (S : Finset ℕ) (n : ℕ) :
    xRun S n = dSeq S (n + 1) - cSeq S (n + 1) + 2 * cSeq S n - (sMax S : ℤ) := rfl

/-- Closed-form evaluation `xRun S n = 3 * S.brauerPosBound + n + 2 - sMax S`. -/
theorem xRun_eq (S : Finset ℕ) (n : ℕ) :
    xRun S n = 3 * (S.brauerPosBound : ℤ) + (n : ℤ) + 2 - (sMax S : ℤ) := by
  simp only [xRun_def, cSeq_succ]
  ring

/-- Lower bound `2 * S.brauerPosBound + n + 2 ≤ xRun S n` when `1 ∈ S`. -/
theorem xRun_ge_bound {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) :
    2 * (S.brauerPosBound : ℤ) + (n : ℤ) + 2 ≤ xRun S n := by
  have hsM : (sMax S : ℤ) ≤ (S.brauerPosBound : ℤ) := by
    exact_mod_cast sMax_le_brauerPosBound hcard hpos h1
  rw [xRun_eq]
  linarith

/-- Nonemptiness, minimum, maximum, and `HasConsecutiveDiffsIn` for `V1 S n`. -/
theorem V1_props {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) :
    ∃ hne : (V1 S n).Nonempty,
      (V1 S n).min' hne = -2 * cSeq S n + (sMax S : ℤ) ∧
      (V1 S n).max' hne = dSeq S (n + 1) - cSeq S (n + 1) ∧
      HasConsecutiveDiffsIn (V1 S n) S := by
  have hx_ge := xRun_ge_bound hcard hpos h1 n
  have hsB_nn : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
  have hx_nn : 0 ≤ xRun S n := by linarith
  have hne : (V1 S n).Nonempty := apFinset_nonempty (Nat.zero_le _)
  refine ⟨hne, ?_, ?_, ?_⟩
  · simp only [V1_def, buildV1_def]
    simpa using min'_apFinset (by norm_num) (Nat.zero_le _)
  · simp only [V1_def, buildV1_def]
    rw [max'_apFinset (by norm_num) (Nat.zero_le _)]
    change -2 * cSeq S n + (sMax S : ℤ) + 1 * ((xRun S n).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg hx_nn]
    simp only [xRun_def]
    ring
  · simp only [V1_def, buildV1_def]
    exact hasConsecutiveDiffsIn_apFinset (by norm_num) ⟨1, h1, by norm_num⟩

/-- For `0 ≤ t ≤ 2 * S.brauerPosBound + 1`, `d_{n+1} - c_{n+1} - t` belongs to `V1 S n`. -/
theorem prop1_mem_V1 {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) {t : ℤ} (ht0 : 0 ≤ t) (ht_le : t ≤ 2 * (S.brauerPosBound : ℤ) + 1) :
    dSeq S (n + 1) - cSeq S (n + 1) - t ∈ V1 S n := by
  have hx_ge := xRun_ge_bound hcard hpos h1 n
  have hx_nn : 0 ≤ xRun S n := by
    have hsB_nn : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
    linarith
  have hdiff_nn : 0 ≤ xRun S n - t := by linarith
  simp only [V1_def, buildV1_def, mem_apFinset_iff]
  refine ⟨(xRun S n - t).toNat, Nat.zero_le _, ?_, ?_⟩
  · change (xRun S n - t).toNat ≤ (xRun S n).toNat
    omega
  · rw [Int.toNat_of_nonneg hdiff_nn]
    simp only [xRun_def]
    ring

/-- Monotonicity step `WSeq S n ⊆ WSeq S (n + 1)`. -/
theorem WSeq_subset_succ (S : Finset ℕ) (n : ℕ) : WSeq S n ⊆ WSeq S (n + 1) := by
  rw [WSeq_succ]
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))

/-- Inclusion `V1 S n ⊆ WSeq S (n + 1)`. -/
theorem V1_subset_WSeq_succ (S : Finset ℕ) (n : ℕ) : V1 S n ⊆ WSeq S (n + 1) := by
  rw [WSeq_succ]
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))

/-- Monotonicity step `CSet S n ⊆ CSet S (n + 1)`. -/
theorem CSet_subset_succ (S : Finset ℕ) (n : ℕ) : CSet S n ⊆ CSet S (n + 1) :=
  Finset.image_subset_image (Finset.range_mono (Nat.le_succ (n + 1)))

/-- Membership `cSeq S j ∈ CSet S n` whenever `j ≤ n`. -/
theorem cSeq_mem_CSet (S : Finset ℕ) {j n : ℕ} (hjn : j ≤ n) :
    cSeq S j ∈ CSet S n :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))

/-- Step decay bound `d_{n+1} - d_n ≤ -2 * S.brauerPosBound - 2` for every stage `n`. -/
theorem fact_one_dSeq_step {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) (n : ℕ) :
    dSeq S (n + 1) - dSeq S n ≤ -2 * (S.brauerPosBound : ℤ) - 2 := by
  cases n with
  | zero =>
    rw [dSeq_zero, dSeq_succ]
    suffices hle : nextD (CSet S 0 + WSeq S 0) ≤ -2 * (S.brauerPosBound : ℤ) - 3 by linarith
    refine nextD_le_of_forall_mem fun m hm_gt hm_neg ↦ ?_
    refine Finset.mem_add.mpr ⟨cSeq S 0, cSeq_mem_CSet S le_rfl, m - cSeq S 0, ?_, by ring⟩
    rw [WSeq_zero, mem_apFinset_iff]
    have hw_nn : 0 ≤ m - cSeq S 0 := by rw [cSeq_zero]; omega
    refine ⟨(m - cSeq S 0).toNat, Nat.zero_le _, ?_, ?_⟩
    · rw [cSeq_zero]; omega
    · omega
  | succ k =>
    rw [dSeq_succ]
    suffices hle :
        nextD (CSet S (k + 1) + WSeq S (k + 1)) ≤
          dSeq S (k + 1) - 2 * (S.brauerPosBound : ℤ) - 2 by linarith
    refine nextD_le_of_forall_mem fun m hm_gt hm_neg ↦ ?_
    by_cases hgt_prev : dSeq S (k + 1) < m
    · rw [dSeq_succ] at hgt_prev
      have hmem_prev : m ∈ CSet S k + WSeq S k := mem_of_nextD_lt hgt_prev hm_neg
      exact Finset.add_subset_add (CSet_subset_succ S k) (WSeq_subset_succ S k) hmem_prev
    · push Not at hgt_prev
      let t : ℤ := dSeq S (k + 1) - m
      have ht0 : 0 ≤ t := by omega
      have ht_le : t ≤ 2 * (S.brauerPosBound : ℤ) + 1 := by omega
      have hw_V1 : dSeq S (k + 1) - cSeq S (k + 1) - t ∈ V1 S k :=
        prop1_mem_V1 hcard hpos h1 k ht0 ht_le
      have hw_eq : dSeq S (k + 1) - cSeq S (k + 1) - t = m - cSeq S (k + 1) := by
        simp only [t]; ring
      refine Finset.mem_add.mpr ⟨cSeq S (k + 1), cSeq_mem_CSet S le_rfl, m - cSeq S (k + 1),
        V1_subset_WSeq_succ S k (hw_eq ▸ hw_V1), by ring⟩

/-- Strict antitonicity of the negative witness sequence `dSeq S`. -/
theorem dSeq_strictAnti {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) : StrictAnti (dSeq S) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hstep := fact_one_dSeq_step hcard hpos h1 n
  have hsB : (0 : ℤ) ≤ (S.brauerPosBound : ℤ) := Int.natCast_nonneg _
  linarith

/-- Linear upper bound `d_n ≤ -1 - n * (2 * S.brauerPosBound + 2)` for every stage `n`. -/
theorem dSeq_le_linear {S : Finset ℕ} (hcard : 2 ≤ S.card) (hpos : ∀ s ∈ S, 0 < s)
    (h1 : 1 ∈ S) :
    ∀ n : ℕ, dSeq S n ≤ -1 - (n : ℤ) * (2 * (S.brauerPosBound : ℤ) + 2)
  | 0 => by simp [dSeq_zero]
  | n + 1 => by
    have ih := dSeq_le_linear hcard hpos h1 n
    have hstep := fact_one_dSeq_step hcard hpos h1 n
    push_cast
    linarith

/-! ### 6. Step-2 sub-block membership and disjoint block gluing -/

/-- Membership characterization for `appendSubBlocks S d cCurr m acc`. -/
theorem mem_appendSubBlocks_iff (S : Finset ℕ) (d : ℕ → ℤ) (cCurr : ℤ) :
    ∀ (m : ℕ) (acc : Finset ℤ) {x : ℤ},
      x ∈ appendSubBlocks S d cCurr m acc ↔
        x ∈ acc ∨ ∃ j < m, x ∈ subBlock S d cCurr j
  | 0, acc, _ => by simp
  | k + 1, acc, x => by
    rw [appendSubBlocks_succ, mem_appendSubBlocks_iff S d cCurr k, Finset.mem_union]
    constructor
    · rintro ((hx | hxk) | ⟨j, hjk, hxj⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hxk⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjk, hxj⟩
    · rintro (hx | ⟨j, hj, hxj⟩)
      · exact Or.inl (Or.inl hx)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inr ⟨j, hlt, hxj⟩
        · exact Or.inl (Or.inr hxj)

/-- Disjoint end-to-end block gluing when `B.min' = A.max' + s` with `s ∈ S` and `0 < s`. -/
theorem glue_blocks {S : Finset ℕ} {A B : Finset ℤ} {s : ℕ} (hs : s ∈ S) (hs_pos : 0 < s)
    (hneA : A.Nonempty) (hneB : B.Nonempty) (hgap : B.min' hneB = A.max' hneA + (s : ℤ))
    (hdiffA : HasConsecutiveDiffsIn A S) (hdiffB : HasConsecutiveDiffsIn B S) :
    ∃ hne : (A ∪ B).Nonempty,
      (A ∪ B).min' hne = A.min' hneA ∧
      (A ∪ B).max' hne = B.max' hneB ∧
      HasConsecutiveDiffsIn (A ∪ B) S := by
  have hlt : A.max' hneA < B.min' hneB := by
    rw [hgap]
    linarith [show (0 : ℤ) < (s : ℤ) by exact_mod_cast hs_pos]
  exact ⟨hneA.mono Finset.subset_union_left,
    min'_union_of_max'_le_min' hneA hneB hlt.le,
    max'_union_of_max'_le_min' hneA hneB hlt.le,
    hdiffA.union_of_lt hdiffB hneA hneB hlt ⟨s, hs, by rw [hgap]; ring⟩⟩

end Papers.arxiv_2607_27059.CaseOne
