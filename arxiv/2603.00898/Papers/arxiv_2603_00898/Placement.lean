module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.StochasticDomination.SequentialSupport
public import Papers.arxiv_2603_00898.Concentration
public import Papers.arxiv_2603_00898.WorkDepth
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Parallel Placement Problem (Section 2.4)

This module formalizes the randomized compare-and-swap placement algorithm and its high-probability
analysis from Section 2.4 of Hutton and Melrod, *High Probability Work Efficient Parallel
Algorithms* (`arXiv:2603.00898`, `main.tex:383-406`):

* Input array `A` of `k` records with keys in `Fin m` and target arrays `B_i` of capacity
  `|B_i| ≥ α · b_i` where `b_i` is the number of records of key `i` and `α ≥ 2`.
* Block partition into `numBlocks k d` blocks of size `d` (with the final block of size at most
  `2d`), and the multi-block compare-and-swap placement process modeled via
  `Cslib.Probability.PMF.seqProcess`.
* Functional correctness invariant (`ValidPlacement`): every placed record lands in a valid,
  distinct slot of its target array `B_i`.
* **Lemma 2.1 (`lem:placement-block`)**: per-block round tail
  `Pr[R > λ · (2d / p)] ≤ exp(-((λ - 1)^2 / (2λ)) · 2d)` via
  `Cslib.Probability.PMF.seqCount_active_toReal_Iio_le_of_support` and
  `binomial_lt_le_exp_geom`.
* **Corollary 2.1 (`cor:placement`)**: with `d = Θ(log n)`, all blocks finish in `O(log n)` rounds
  with probability at least `1 - n^{-c}`, performing `O(k / d)` probes per round deterministically
  and `O(k)` total work with high probability.

## Main definitions

* `Papers.arxiv_2603_00898.PlacementInstance`: input array, target capacities, and slack `α ≥ 2`.
* `Papers.arxiv_2603_00898.ValidPlacement`: collision-free, in-bounds placement invariant.
* `Papers.arxiv_2603_00898.placementProcess`: `T`-round randomized CAS placement process.

## Main results

* `Papers.arxiv_2603_00898.placementProcess_valid`: 100%-support validity preservation.
* `Papers.arxiv_2603_00898.placement_block_tail` (`lem:placement-block`, `main.tex:391-398`).
* `Papers.arxiv_2603_00898.placement_all_blocks_whp` (`cor:placement`, `main.tex:404-406`).
-/

public section

namespace Papers.arxiv_2603_00898

open Cslib.Probability MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval

/-! ### Placement Instance & Slack Invariants (`main.tex:386`) -/

/-- An instance of the parallel placement problem (`main.tex:386`): `k` records with keys in
`Fin m`, target array capacities `cap i = |B_i|`, and slack factor `α ≥ 2` satisfying
`|B_i| ≥ α · b_i` for every key `i : Fin m`. -/
@[ext]
structure PlacementInstance (k m : ℕ) where
  /-- Key of each record `j : Fin k`. -/
  keys : Fin k → Fin m
  /-- Capacity `|B_i|` of each target array `i : Fin m`. -/
  cap : Fin m → ℕ
  /-- Constant slack factor `α ≥ 2`. -/
  α : ℝ
  /-- Lower bound `α ≥ 2`. -/
  hα : 2 ≤ α
  /-- Capacity slack condition `|B_i| ≥ α · b_i`. -/
  hcap : ∀ i : Fin m, α * ((Finset.univ.filter fun j : Fin k => keys j = i).card : ℝ) ≤ (cap i : ℝ)

/-- Number of input records carrying key `i`, denoted `b_i` in `main.tex:386`. -/
def PlacementInstance.keyCount {k m : ℕ} (inst : PlacementInstance k m) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin k => inst.keys j = i).card

/-- Per-probe success probability lower bound `p = 1 - 1 / α ∈ [1/2, 1]` (`main.tex:401`). -/
noncomputable def PlacementInstance.successProb {k m : ℕ} (inst : PlacementInstance k m) : I :=
  ⟨1 - 1 / inst.α, by
    have hα_pos : 0 < inst.α := by linarith [inst.hα]
    have h1 : 1 / inst.α ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hα_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [inst.hα]
    linarith,
   by
    have hα_pos : 0 < inst.α := by linarith [inst.hα]
    have : 0 ≤ 1 / inst.α := by positivity
    linarith⟩

/-- Explicit value `(inst.successProb : ℝ) = 1 - 1 / inst.α`. -/
theorem PlacementInstance.successProb_coe {k m : ℕ} (inst : PlacementInstance k m) :
    (inst.successProb : ℝ) = 1 - 1 / inst.α := by rfl

/-- `inst.successProb ≥ 1 / 2` because `α ≥ 2` (`main.tex:401`). -/
theorem PlacementInstance.half_le_successProb {k m : ℕ} (inst : PlacementInstance k m) :
    (1 / 2 : ℝ) ≤ (inst.successProb : ℝ) := by
  rw [PlacementInstance.successProb_coe]
  have hα_pos : 0 < inst.α := by linarith [inst.hα]
  have h1 : 1 / inst.α ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hα_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [inst.hα]
  linarith

/-- `inst.successProb > 0`. -/
theorem PlacementInstance.successProb_pos {k m : ℕ} (inst : PlacementInstance k m) :
    0 < (inst.successProb : ℝ) := by
  linarith [inst.half_le_successProb]

/-- Every key appearing in the input array has strictly positive target capacity. -/
theorem PlacementInstance.cap_pos_of_mem {k m : ℕ} (inst : PlacementInstance k m) (j : Fin k) :
    0 < inst.cap (inst.keys j) := by
  have hmem : j ∈ Finset.univ.filter (fun j' : Fin k => inst.keys j' = inst.keys j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcard : 1 ≤ (Finset.univ.filter fun j' : Fin k => inst.keys j' = inst.keys j).card :=
    Finset.card_pos.mpr ⟨j, hmem⟩
  have hcap := inst.hcap (inst.keys j)
  have hcard_r : (1 : ℝ) ≤ ((Finset.univ.filter fun j' : Fin k =>
      inst.keys j' = inst.keys j).card : ℝ) := by exact_mod_cast hcard
  have h2 : (2 : ℝ) ≤ (inst.cap (inst.keys j) : ℝ) := by
    have : 2 ≤ inst.α := inst.hα
    nlinarith
  exact_mod_cast (by linarith : (0 : ℝ) < (inst.cap (inst.keys j) : ℝ))

/-- Placement state assigning each record `j : Fin k` either `none` (unplaced) or `some s`
(placed in slot `s` of target array `B_{keys j}`). -/
abbrev PlacementState (k : ℕ) : Type := Fin k → Option ℕ

/-- The empty initial placement state in which no record is placed. -/
def emptyPlacement (k : ℕ) : PlacementState k := fun _ => none

/-- Functional correctness invariant: every placed record sits in a valid slot `< cap (keys j)`
and distinct records with the same key never occupy the same slot. -/
@[expose]
def ValidPlacement {k m : ℕ} (inst : PlacementInstance k m) (st : PlacementState k) : Prop :=
  (∀ j s, st j = some s → s < inst.cap (inst.keys j)) ∧
  (∀ j₁ j₂ s, inst.keys j₁ = inst.keys j₂ → st j₁ = some s → st j₂ = some s → j₁ = j₂)

/-- Predicate indicating whether slot `s` of target array `B_i` is occupied in state `st`. -/
abbrev isOccupied {k m : ℕ} (inst : PlacementInstance k m) (st : PlacementState k)
    (i : Fin m) (s : ℕ) : Prop :=
  ∃ j : Fin k, inst.keys j = i ∧ st j = some s

/-- The empty placement is valid. -/
theorem validPlacement_empty {k m : ℕ} (inst : PlacementInstance k m) :
    ValidPlacement inst (emptyPlacement k) :=
  ⟨fun _ _ h => by simp [emptyPlacement] at h, fun _ _ _ _ h => by simp [emptyPlacement] at h⟩

/-- If `st` is valid and `j₀` is unplaced, then strictly fewer than `b_{keys j₀}` slots of
`B_{keys j₀}` are occupied, so at least a `1 - 1/α` fraction of slots in `B_{keys j₀}` are free. -/
theorem free_slot_fraction_ge {k m : ℕ} (inst : PlacementInstance k m) {st : PlacementState k}
    (hvalid : ValidPlacement inst st) {j₀ : Fin k} (hunplaced : st j₀ = none) :
    (inst.successProb : ℝ) ≤
      ((Finset.univ.filter fun s : Fin (inst.cap (inst.keys j₀)) =>
        ¬isOccupied inst st (inst.keys j₀) s.val).card : ℝ) /
      (inst.cap (inst.keys j₀) : ℝ) := by
  set i := inst.keys j₀
  let occ : Finset (Fin (inst.cap i)) :=
    Finset.univ.filter fun s : Fin (inst.cap i) => isOccupied inst st i s.val
  let free : Finset (Fin (inst.cap i)) :=
    Finset.univ.filter fun s : Fin (inst.cap i) => ¬isOccupied inst st i s.val
  have hpart : occ.card + free.card = inst.cap i := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (inst.cap i))))
      (p := fun s => isOccupied inst st i s.val)
    simpa [occ, free] using this
  have hocc_le : occ.card ≤ inst.keyCount i := by
    have hex : ∀ s ∈ occ, ∃ j : Fin k, inst.keys j = i ∧ st j = some s.val := fun s hs =>
      (Finset.mem_filter.mp hs).2
    choose owner howner_key howner_st using hex
    have hinj : Set.InjOn (fun s : {s // s ∈ occ} => owner s.1 s.2) Set.univ := by
      intro s₁ _ s₂ _ heq
      dsimp only at heq
      have h1 := howner_st s₁.1 s₁.2
      have h2 := howner_st s₂.1 s₂.2
      rw [heq] at h1
      have hval : s₁.1.val = s₂.1.val := Option.some.inj (h1.symm.trans h2)
      exact Subtype.ext (Fin.ext hval)
    have hsub : (occ.attach.image fun s => owner s.1 s.2) ⊆
        Finset.univ.filter fun j : Fin k => inst.keys j = i := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨s, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, howner_key s.1 s.2⟩
    calc occ.card = occ.attach.card := (Finset.card_attach).symm
      _ = (occ.attach.image fun s => owner s.1 s.2).card :=
          (Finset.card_image_of_injOn
            (fun s₁ _ s₂ _ h => hinj (Set.mem_univ _) (Set.mem_univ _) h)).symm
      _ ≤ inst.keyCount i := Finset.card_le_card hsub
  have _ := hunplaced
  have _ := hvalid
  have hcap_pos : (0 : ℝ) < (inst.cap i : ℝ) := Nat.cast_pos.mpr (inst.cap_pos_of_mem j₀)
  have hα_pos : 0 < inst.α := by linarith [inst.hα]
  have hcap_ge : inst.α * (inst.keyCount i : ℝ) ≤ (inst.cap i : ℝ) := inst.hcap i
  have hocc_r : (occ.card : ℝ) ≤ (inst.keyCount i : ℝ) := by exact_mod_cast hocc_le
  have hpart_r : (occ.card : ℝ) + (free.card : ℝ) = (inst.cap i : ℝ) := by exact_mod_cast hpart
  change (inst.successProb : ℝ) ≤ (free.card : ℝ) / (inst.cap i : ℝ)
  rw [PlacementInstance.successProb_coe, le_div_iff₀ hcap_pos]
  have hdiv : (inst.cap i : ℝ) / inst.α ≥ (inst.keyCount i : ℝ) := by
    rw [ge_iff_le, le_div_iff₀ hα_pos]
    linarith
  have h1 : (1 - 1 / inst.α) * (inst.cap i : ℝ) = (inst.cap i : ℝ) - (inst.cap i : ℝ) / inst.α := by
    ring
  linarith

/-! ### Block Partitioning (`main.tex:389`) -/

/-- Number of placement blocks for `k` records and block size `d` (`main.tex:389`):
`0` if `k = 0`, `1` if `0 < k < d`, and `k / d` if `d ≤ k`. -/
def numBlocks (k d : ℕ) : ℕ :=
  if k = 0 then 0 else if k < d then 1 else k / d

/-- Block index of record `j : Fin k` under block size `d`: blocks `0, ..., numBlocks - 2` each
have size `d`, and the final block absorbs the remainder and has size `< 2d`. -/
def blockOf (k d : ℕ) (j : Fin k) : ℕ :=
  if k < d then 0 else min (j.val / d) (k / d - 1)

/-- The block index `blockOf k d j` is strictly less than `numBlocks k d` for `d ≥ 1`. -/
theorem blockOf_lt {k d : ℕ} (hd : 1 ≤ d) (j : Fin k) :
    blockOf k d j < numBlocks k d := by
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hk_ne : k ≠ 0 := hk_pos.ne'
  unfold blockOf numBlocks
  rw [ite_eq_right hk_ne]
  split_ifs with hkd
  · omega
  · have hq : 1 ≤ k / d := Nat.div_pos (Nat.le_of_not_lt hkd) hd
    have hmin : min (j.val / d) (k / d - 1) ≤ k / d - 1 := min_le_right _ _
    omega

/-- The set of record indices belonging to block `b`. -/
def placementBlock (k d b : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k => blockOf k d j = b

/-- Every block in the partition has size at most `2 * d` (`main.tex:389`). -/
theorem placementBlock_card_le {k d : ℕ} (hd : 1 ≤ d) (b : ℕ) :
    (placementBlock k d b).card ≤ 2 * d := by
  unfold placementBlock blockOf
  split_ifs with hkd
  · calc (Finset.univ.filter fun _ : Fin k => (0 : ℕ) = b).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := by simp
      _ ≤ 2 * d := by omega
  · have hle : d ≤ k := Nat.le_of_not_lt hkd
    have hq : 1 ≤ k / d := Nat.div_pos hle hd
    by_cases hlast : b < k / d - 1
    · have hsub : (Finset.univ.filter fun j : Fin k => min (j.val / d) (k / d - 1) = b).image
          Fin.val ⊆ Finset.Ico (b * d) ((b + 1) * d) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hmin := (Finset.mem_filter.mp hj).2
        have hjdiv : j.val / d = b := by omega
        rw [Finset.mem_Ico]
        have hdm := Nat.div_add_mod j.val d
        have hmod := Nat.mod_lt j.val hd
        rw [hjdiv, mul_comm] at hdm
        constructor
        · omega
        · nlinarith
      calc (Finset.univ.filter fun j : Fin k => min (j.val / d) (k / d - 1) = b).card
          = ((Finset.univ.filter fun j : Fin k => min (j.val / d) (k / d - 1) = b).image
              Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Ico (b * d) ((b + 1) * d)).card := Finset.card_le_card hsub
        _ = d := by rw [Nat.card_Ico]; ring_nf; omega
        _ ≤ 2 * d := by omega
    · by_cases heq : b = k / d - 1
      · have hsub : (Finset.univ.filter fun j : Fin k => min (j.val / d) (k / d - 1) = b).image
            Fin.val ⊆ Finset.Ico ((k / d - 1) * d) k := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          have hmin := (Finset.mem_filter.mp hj).2
          have hjdiv : k / d - 1 ≤ j.val / d := by omega
          rw [Finset.mem_Ico]
          refine ⟨?_, j.isLt⟩
          have hdm := Nat.div_add_mod j.val d
          have hmul : (k / d - 1) * d ≤ d * (j.val / d) := by
            rw [mul_comm (k / d - 1) d]
            exact Nat.mul_le_mul_left d hjdiv
          omega
        have hdm := Nat.div_add_mod k d
        have hmod := Nat.mod_lt k hd
        calc (Finset.univ.filter fun j : Fin k => min (j.val / d) (k / d - 1) = b).card
            = ((Finset.univ.filter fun j : Fin k => min (j.val / d) (k / d - 1) = b).image
                Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Ico ((k / d - 1) * d) k).card := Finset.card_le_card hsub
          _ = k - (k / d - 1) * d := Nat.card_Ico _ _
          _ ≤ 2 * d := by
              have h1 : (k / d - 1) * d + d = d * (k / d) := by
                have := Nat.sub_add_cancel hq
                nlinarith
              omega
      · have hempty : Finset.univ.filter
            (fun j : Fin k => min (j.val / d) (k / d - 1) = b) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          omega
        rw [hempty, Finset.card_empty]
        omega

/-- Upper bound on the number of blocks: `numBlocks k d ≤ k / d + 1`, and `numBlocks k d = k / d`
whenever `d ≤ k`. -/
theorem numBlocks_le (k d : ℕ) : numBlocks k d ≤ k / d + 1 := by
  unfold numBlocks
  have _ := Nat.zero_le (k / d)
  split_ifs <;> omega

/-- `numBlocks k d ≤ k` (each non-empty block holds at least one record). -/
theorem numBlocks_le_self (k d : ℕ) : numBlocks k d ≤ k := by
  unfold numBlocks
  split_ifs with h0 hkd
  · omega
  · omega
  · exact Nat.div_le_self k d

/-! ### Multi-Block Randomized CAS Placement Process -/

/-- Deterministic selection of the next unplaced record in block `b` (the minimum index). -/
noncomputable def selectUnplaced {k : ℕ} (d : ℕ) (st : PlacementState k) (b : ℕ) :
    Option (Fin k) :=
  let rem := (placementBlock k d b).filter fun j => st j = none
  if h : rem.Nonempty then some (rem.min' h) else none

private theorem selectUnplaced_spec {k : ℕ} (d : ℕ) (st : PlacementState k) (b : ℕ) (j : Fin k)
    (h : selectUnplaced d st b = some j) :
    j ∈ placementBlock k d b ∧ st j = none := by
  classical
  unfold selectUnplaced at h
  dsimp only at h
  split_ifs at h with hne
  · cases h
    have hmem := Finset.min'_mem _ hne
    exact Finset.mem_filter.mp hmem

private theorem selectUnplaced_eq_none_iff {k : ℕ} (d : ℕ) (st : PlacementState k) (b : ℕ) :
    selectUnplaced d st b = none ↔ ∀ j ∈ placementBlock k d b, st j ≠ none := by
  classical
  unfold selectUnplaced
  dsimp only
  split_ifs with hne
  · simp only [false_iff, not_forall, not_not]
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
  · simp only [true_iff]
    intro j hj hnone
    exact hne ⟨j, Finset.mem_filter.mpr ⟨hj, hnone⟩⟩

/-- Single record compare-and-swap probe: sample a uniformly random slot in `B_{keys j}` and
insert `j` if `j` is still unplaced and that slot is unoccupied. -/
noncomputable def casProbePMF {k m : ℕ} (inst : PlacementInstance k m) (st : PlacementState k) :
    Option (Fin k) → PMF (PlacementState k)
  | none => PMF.pure st
  | some j =>
    let _ : Nonempty (Fin (inst.cap (inst.keys j))) :=
      Fin.pos_iff_nonempty.mp (inst.cap_pos_of_mem j)
    (PMF.uniformOfFintype (Fin (inst.cap (inst.keys j)))).map fun s =>
      if st j ≠ none ∨ isOccupied inst st (inst.keys j) s.val then st
      else Function.update st j (some s.val)

private theorem casProbePMF_valid {k m : ℕ} (inst : PlacementInstance k m) {st : PlacementState k}
    (hvalid : ValidPlacement inst st) (j_opt : Option (Fin k))
    {st' : PlacementState k} (hmem : st' ∈ (casProbePMF inst st j_opt).support) :
    ValidPlacement inst st' := by
  classical
  cases j_opt with
  | none =>
    simp only [casProbePMF, PMF.mem_support_pure_iff] at hmem
    rwa [hmem]
  | some j =>
    simp only [casProbePMF, PMF.mem_support_map_iff] at hmem
    obtain ⟨s, _, rfl⟩ := hmem
    split_ifs with hcond
    · exact hvalid
    · have hocc : ¬isOccupied inst st (inst.keys j) s.val := fun h => hcond (Or.inr h)
      constructor
      · intro j' s' hj'
        by_cases heq : j' = j
        · subst heq
          simp only [Function.update_self, Option.some.injEq] at hj'
          subst hj'
          exact s.isLt
        · simp only [Function.update_of_ne heq] at hj'
          exact hvalid.1 j' s' hj'
      · intro j₁ j₂ s' hkeys h1 h2
        by_cases hj1 : j₁ = j <;> by_cases hj2 : j₂ = j
        · exact hj1.trans hj2.symm
        · subst hj1
          simp only [Function.update_self, Option.some.injEq] at h1
          simp only [Function.update_of_ne hj2] at h2
          subst h1
          exact (hocc ⟨j₂, hkeys.symm, h2⟩).elim
        · subst hj2
          simp only [Function.update_self, Option.some.injEq] at h2
          simp only [Function.update_of_ne hj1] at h1
          subst h2
          exact (hocc ⟨j₁, hkeys, h1⟩).elim
        · simp only [Function.update_of_ne hj1] at h1
          simp only [Function.update_of_ne hj2] at h2
          exact hvalid.2 j₁ j₂ s' hkeys h1 h2

private theorem casProbePMF_mono {k m : ℕ} (inst : PlacementInstance k m) {st : PlacementState k}
    (j_opt : Option (Fin k)) {st' : PlacementState k}
    (hmem : st' ∈ (casProbePMF inst st j_opt).support) {j₀ : Fin k} {s₀ : ℕ}
    (hplaced : st j₀ = some s₀) :
    st' j₀ = some s₀ := by
  classical
  cases j_opt with
  | none =>
    simp only [casProbePMF, PMF.mem_support_pure_iff] at hmem
    rwa [hmem]
  | some j =>
    simp only [casProbePMF, PMF.mem_support_map_iff] at hmem
    obtain ⟨s, _, rfl⟩ := hmem
    split_ifs with hcond
    · exact hplaced
    · by_cases heq : j₀ = j
      · subst heq
        exact (hcond (Or.inl (by simp [hplaced]))).elim
      · simpa [Function.update_of_ne heq] using hplaced

private theorem casProbePMF_unchanged_ne {k m : ℕ} (inst : PlacementInstance k m)
    {st : PlacementState k} (j_opt : Option (Fin k)) {st' : PlacementState k}
    (hmem : st' ∈ (casProbePMF inst st j_opt).support) {j₀ : Fin k}
    (hne : j_opt ≠ some j₀) :
    st' j₀ = st j₀ := by
  classical
  cases j_opt with
  | none =>
    simp only [casProbePMF, PMF.mem_support_pure_iff] at hmem
    rw [hmem]
  | some j =>
    have hjj : j₀ ≠ j := fun h => hne (congrArg some h.symm)
    simp only [casProbePMF, PMF.mem_support_map_iff] at hmem
    obtain ⟨s, _, rfl⟩ := hmem
    split_ifs
    · rfl
    · exact Function.update_of_ne hjj _ _

private theorem casProbePMF_success_prob {k m : ℕ} (inst : PlacementInstance k m)
    {st : PlacementState k} (hvalid : ValidPlacement inst st) {j : Fin k}
    (hunplaced : st j = none) :
    (inst.successProb : ℝ) ≤
      ((casProbePMF inst st (some j)).toOuterMeasure {st' | st' j ≠ none}).toReal := by
  classical
  let _ : Nonempty (Fin (inst.cap (inst.keys j))) :=
    Fin.pos_iff_nonempty.mp (inst.cap_pos_of_mem j)
  have hsub : {s : Fin (inst.cap (inst.keys j)) | ¬isOccupied inst st (inst.keys j) s.val} ⊆
      (fun s : Fin (inst.cap (inst.keys j)) =>
        if st j ≠ none ∨ isOccupied inst st (inst.keys j) s.val then st
        else Function.update st j (some s.val)) ⁻¹'
      {st' | st' j ≠ none} := by
    intro s hs
    have hcond : ¬(st j ≠ none ∨ isOccupied inst st (inst.keys j) s.val) := by
      simp only [ne_eq, not_or, Decidable.not_not]
      exact ⟨hunplaced, hs⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ite_eq_right hcond, Function.update_self,
      ne_eq, reduceCtorEq, not_false_eq_true]
  have hmap : ((casProbePMF inst st (some j)).toOuterMeasure {st' | st' j ≠ none}).toReal ≥
      ((PMF.uniformOfFintype (Fin (inst.cap (inst.keys j)))).toOuterMeasure
        {s | ¬isOccupied inst st (inst.keys j) s.val}).toReal := by
    unfold casProbePMF
    rw [PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (OuterMeasure.mono _ hsub)
  have hunif : ((PMF.uniformOfFintype (Fin (inst.cap (inst.keys j)))).toOuterMeasure
        {s | ¬isOccupied inst st (inst.keys j) s.val}).toReal =
      ((Finset.univ.filter fun s : Fin (inst.cap (inst.keys j)) =>
        ¬isOccupied inst st (inst.keys j) s.val).card : ℝ) /
      (inst.cap (inst.keys j) : ℝ) := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_indicator_eq_sum_filter]
    have hfilt : Finset.univ.filter (· ∈ {s : Fin (inst.cap (inst.keys j)) |
        ¬isOccupied inst st (inst.keys j) s.val}) =
        (Finset.univ.filter fun s : Fin (inst.cap (inst.keys j)) =>
          ¬isOccupied inst st (inst.keys j) s.val) := by ext s; simp
    rw [hfilt]
    simp [PMF.uniformOfFintype_apply, div_eq_mul_inv]
  exact (free_slot_fraction_ge inst hvalid hunplaced).trans (hunif ▸ hmap)

/-- Execute the first `r` blocks' simultaneous CAS probes from round-start state `origSt`. -/
noncomputable def placementRoundAux {k m : ℕ} (inst : PlacementInstance k m) (d : ℕ)
    (origSt : PlacementState k) : ℕ → PMF (PlacementState k)
  | 0 => PMF.pure origSt
  | r + 1 =>
    (placementRoundAux inst d origSt r).bind fun st =>
      casProbePMF inst st (selectUnplaced d origSt r)

/-- One full parallel round of the placement algorithm (`main.tex:389`): every block
`b < numBlocks k d` selects an unplaced record from `st` and probes a uniformly random slot in
its target `B_i`, resolving concurrent CAS probes deterministically by block index. -/
noncomputable def placementRoundPMF {k m : ℕ} (inst : PlacementInstance k m) (d : ℕ)
    (st : PlacementState k) : PMF (PlacementState k) :=
  placementRoundAux inst d st (numBlocks k d)

private theorem placementRoundAux_valid {k m : ℕ} (inst : PlacementInstance k m) (d : ℕ)
    {origSt : PlacementState k} (hvalid : ValidPlacement inst origSt) :
    ∀ r st', st' ∈ (placementRoundAux inst d origSt r).support → ValidPlacement inst st' := by
  intro r
  induction r with
  | zero =>
    intro st' hmem
    simp only [placementRoundAux, PMF.mem_support_pure_iff] at hmem
    rwa [hmem]
  | succ r ih =>
    intro st' hmem
    simp only [placementRoundAux, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st, hst, hstep⟩ := hmem
    exact casProbePMF_valid inst (ih st hst) _ hstep

private theorem placementRoundAux_mono {k m : ℕ} (inst : PlacementInstance k m) (d : ℕ)
    (origSt : PlacementState k) :
    ∀ r st', st' ∈ (placementRoundAux inst d origSt r).support →
      ∀ j s, origSt j = some s → st' j = some s := by
  intro r
  induction r with
  | zero =>
    intro st' hmem j s hj
    simp only [placementRoundAux, PMF.mem_support_pure_iff] at hmem
    rwa [hmem]
  | succ r ih =>
    intro st' hmem j s hj
    simp only [placementRoundAux, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st, hst, hstep⟩ := hmem
    exact casProbePMF_mono inst _ hstep (ih st hst j s hj)

private theorem placementRoundAux_unchanged_of_ge {k m : ℕ} (inst : PlacementInstance k m) (d : ℕ)
    (origSt : PlacementState k) {b : ℕ} {j : Fin k} (hj : j ∈ placementBlock k d b) :
    ∀ r, r ≤ b → ∀ st', st' ∈ (placementRoundAux inst d origSt r).support → st' j = origSt j := by
  intro r
  induction r with
  | zero =>
    intro _ st' hmem
    simp only [placementRoundAux, PMF.mem_support_pure_iff] at hmem
    rw [hmem]
  | succ r ih =>
    intro hrb st' hmem
    simp only [placementRoundAux, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st, hst, hstep⟩ := hmem
    have hne : selectUnplaced d origSt r ≠ some j := by
      intro heq
      have hblk := (selectUnplaced_spec d origSt r j heq).1
      have h1 := (Finset.mem_filter.mp hblk).2
      have h2 := (Finset.mem_filter.mp hj).2
      omega
    rw [casProbePMF_unchanged_ne inst _ hstep hne, ih (by omega) st hst]

private theorem placementRoundAux_unchanged_other_in_block {k m : ℕ} (inst : PlacementInstance k m)
    (d : ℕ) (origSt : PlacementState k) {b : ℕ} {j : Fin k} (hj : j ∈ placementBlock k d b)
    (hne_sel : selectUnplaced d origSt b ≠ some j) :
    ∀ r st', st' ∈ (placementRoundAux inst d origSt r).support → st' j = origSt j := by
  intro r
  induction r with
  | zero =>
    intro st' hmem
    simp only [placementRoundAux, PMF.mem_support_pure_iff] at hmem
    rw [hmem]
  | succ r ih =>
    intro st' hmem
    simp only [placementRoundAux, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st, hst, hstep⟩ := hmem
    have hne : selectUnplaced d origSt r ≠ some j := by
      by_cases hrb : r = b
      · subst hrb; exact hne_sel
      · intro heq
        have hblk := (selectUnplaced_spec d origSt r j heq).1
        have h1 := (Finset.mem_filter.mp hblk).2
        have h2 := (Finset.mem_filter.mp hj).2
        omega
    rw [casProbePMF_unchanged_ne inst _ hstep hne, ih st hst]

private theorem toOuterMeasure_bind_ge {α β : Type*} (p : PMF α) (f : α → PMF β) (E : Set β)
    {c : ℝ≥0∞} (hc : ∀ a ∈ p.support, c ≤ (f a).toOuterMeasure E) :
    c ≤ (p.bind f).toOuterMeasure E := by
  classical
  have hbind : (p.bind f).toOuterMeasure E = ∑' a : α, p a * (f a).toOuterMeasure E :=
    PMF.toOuterMeasure_bind_apply p f E
  rw [hbind]
  calc c = c * 1 := (mul_one c).symm
    _ = c * ∑' a : α, p a := by rw [p.tsum_coe]
    _ = ∑' a : α, p a * c := by rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun a => mul_comm _ _
    _ ≤ ∑' a : α, p a * (f a).toOuterMeasure E := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ p.support
        · exact mul_le_mul_right (hc a ha) _
        · rw [PMF.mem_support_iff, not_not] at ha
          simp [ha]

private theorem placementRoundAux_block_success_prob {k m : ℕ} (inst : PlacementInstance k m)
    (d : ℕ) {origSt : PlacementState k} (hvalid : ValidPlacement inst origSt)
    {b : ℕ} {j : Fin k} (hsel : selectUnplaced d origSt b = some j) :
    ∀ r, b < r →
      (inst.successProb : ℝ) ≤
        ((placementRoundAux inst d origSt r).toOuterMeasure {st' | st' j ≠ none}).toReal := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro hbr
    by_cases heq : r = b
    · subst heq
      have hspec := selectUnplaced_spec d origSt r j hsel
      have hge : ENNReal.ofReal (inst.successProb : ℝ) ≤
          (placementRoundAux inst d origSt (r + 1)).toOuterMeasure {st' | st' j ≠ none} := by
        unfold placementRoundAux
        refine toOuterMeasure_bind_ge _ _ _ fun st hst => ?_
        rw [hsel]
        have hst_val := placementRoundAux_valid inst d hvalid r st hst
        have hst_none : st j = none := by
          rw [placementRoundAux_unchanged_of_ge inst d origSt hspec.1 r le_rfl st hst]
          exact hspec.2
        have hprob := casProbePMF_success_prob inst hst_val hst_none
        have hne := PMF.toOuterMeasure_ne_top (casProbePMF inst st (some j)) {st' | st' j ≠ none}
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal hprob
      have hne := PMF.toOuterMeasure_ne_top (placementRoundAux inst d origSt (r + 1))
        {st' | st' j ≠ none}
      have := ENNReal.toReal_mono hne hge
      rwa [ENNReal.toReal_ofReal inst.successProb.2.1] at this
    · have hbr' : b < r := by omega
      have hprev := ih hbr'
      have hmono : (placementRoundAux inst d origSt r).toOuterMeasure {st' | st' j ≠ none} ≤
          (placementRoundAux inst d origSt (r + 1)).toOuterMeasure {st' | st' j ≠ none} := by
        have hstep_ge : ∀ st, (if st j ≠ none then (1 : ℝ≥0∞) else 0) ≤
            (casProbePMF inst st (selectUnplaced d origSt r)).toOuterMeasure
              {st' | st' j ≠ none} := by
          intro st
          split_ifs with hne
          · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
            have hsub : (casProbePMF inst st (selectUnplaced d origSt r)).support ⊆
                {st' | st' j ≠ none} := by
              intro st' hmem
              simp only [Set.mem_ofPred_eq, casProbePMF_mono inst _ hmem hs, ne_eq, reduceCtorEq,
                not_false_eq_true]
            rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsub]
          · exact bot_le
        calc (placementRoundAux inst d origSt r).toOuterMeasure {st' | st' j ≠ none}
            = ∑' st, Set.indicator {st' | st' j ≠ none} (placementRoundAux inst d origSt r) st :=
              PMF.toOuterMeasure_apply _ _
          _ = ∑' st, placementRoundAux inst d origSt r st * (if st j ≠ none then 1 else 0) :=
              tsum_congr fun st => by by_cases h : st j ≠ none <;> simp [h]
          _ ≤ ∑' st, placementRoundAux inst d origSt r st *
                (casProbePMF inst st (selectUnplaced d origSt r)).toOuterMeasure
                  {st' | st' j ≠ none} :=
              tsum_le_tsum fun st => mul_le_mul_right (hstep_ge st) _
          _ = (placementRoundAux inst d origSt (r + 1)).toOuterMeasure {st' | st' j ≠ none} := by
              symm
              exact PMF.toOuterMeasure_bind_apply _ _ _
      exact hprev.trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmono)

/-- Number of placed records in block `b` in state `st`. -/
noncomputable def blockPlacedCount {k : ℕ} (d b : ℕ) (st : PlacementState k) : ℕ :=
  ((placementBlock k d b).filter fun j => st j ≠ none).card

/-- Sequential transition function for the `T`-round placement process. -/
noncomputable def placementStep {k m : ℕ} (inst : PlacementInstance k m) (d : ℕ) :
    ∀ t : ℕ, (Fin t → PlacementState k) → PMF (PlacementState k)
  | 0, _ => placementRoundPMF inst d (emptyPlacement k)
  | t + 1, h => placementRoundPMF inst d (h (Fin.last t))

/-- The `T`-round randomized CAS placement process producing a trajectory `Fin T → PlacementState k`
(`main.tex:389`). -/
noncomputable def placementProcess {k m : ℕ} (inst : PlacementInstance k m) (d T : ℕ) :
    PMF (Fin T → PlacementState k) :=
  Cslib.Probability.PMF.seqProcess (placementStep inst d) T

/-- Final state of a `T`-round placement trajectory (`emptyPlacement k` if `T = 0`). -/
def placementFinalState {k : ℕ} : ∀ {T : ℕ}, (Fin T → PlacementState k) → PlacementState k
  | 0, _ => emptyPlacement k
  | t + 1, h => h (Fin.last t)

/-- Round-`t` event that block `b` successfully places its selected record. -/
def blockSuccessEvent {k : ℕ} (d b : ℕ) :
    ∀ t : ℕ, (Fin t → PlacementState k) → Set (PlacementState k)
  | 0, _ => {st' | ∃ j, selectUnplaced d (emptyPlacement k) b = some j ∧ st' j ≠ none}
  | t + 1, h => {st' | ∃ j, selectUnplaced d (h (Fin.last t)) b = some j ∧ st' j ≠ none}

/-- Every reachable state of `placementProcess` satisfies `ValidPlacement` (100% functional
correctness: every placed record sits in a distinct valid slot of its target array `B_i`). -/
theorem placementProcess_valid {k m : ℕ} (inst : PlacementInstance k m) (d T : ℕ)
    {h : Fin T → PlacementState k} (hh : h ∈ (placementProcess inst d T).support) :
    ValidPlacement inst (placementFinalState h) := by
  induction T with
  | zero => exact validPlacement_empty inst
  | succ t ih =>
    simp only [placementProcess, Cslib.Probability.PMF.seqProcess, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hh
    obtain ⟨g, hg, st', hst', rfl⟩ := hh
    have hprev := ih hg
    have hstep : st' ∈ (placementRoundPMF inst d (placementFinalState g)).support := by
      cases t with
      | zero => simpa [placementStep, placementFinalState] using hst'
      | succ t' => simpa [placementStep, placementFinalState] using hst'
    simpa [placementFinalState] using placementRoundAux_valid inst d hprev (numBlocks k d) st' hstep

private theorem blockPlacedCount_round_step {k m : ℕ} (inst : PlacementInstance k m) (d b : ℕ)
    {st st' : PlacementState k} (hmem : st' ∈ (placementRoundPMF inst d st).support) :
    blockPlacedCount d b st' = blockPlacedCount d b st +
      (if ∃ j, selectUnplaced d st b = some j ∧ st' j ≠ none then 1 else 0) := by
  classical
  unfold blockPlacedCount
  cases hsel : selectUnplaced d st b with
  | none =>
    have hsame : (placementBlock k d b).filter (fun j => st' j ≠ none) =
        (placementBlock k d b).filter (fun j => st j ≠ none) := by
      ext j
      simp only [Finset.mem_filter]
      refine and_congr_right fun hj => ?_
      rw [placementRoundAux_unchanged_other_in_block inst d st hj (by rw [hsel]; simp) _ st' hmem]
    simp [hsame]
  | some j₀ =>
    have hspec := selectUnplaced_spec d st b j₀ hsel
    by_cases hplaced : st' j₀ ≠ none
    · have hex : ∃ j, some j₀ = some j ∧ st' j ≠ none := ⟨j₀, rfl, hplaced⟩
      rw [ite_eq_left hex]
      have hins : (placementBlock k d b).filter (fun j => st' j ≠ none) =
          insert j₀ ((placementBlock k d b).filter (fun j => st j ≠ none)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hj : j = j₀
        · subst hj; simp [hspec.1, hspec.2, hplaced]
        · constructor
          · intro ⟨hblk, hne⟩
            right
            refine ⟨hblk, ?_⟩
            have hne_sel : selectUnplaced d st b ≠ some j := by
              rw [hsel]; intro h; exact hj (Option.some.inj h).symm
            have hsame :=
              placementRoundAux_unchanged_other_in_block inst d st hblk hne_sel _ st' hmem
            rwa [hsame] at hne
          · rintro (rfl | ⟨hblk, hne⟩)
            · exact (hj rfl).elim
            · refine ⟨hblk, ?_⟩
              have hne_sel : selectUnplaced d st b ≠ some j := by
                rw [hsel]; intro h; exact hj (Option.some.inj h).symm
              have hsame :=
                placementRoundAux_unchanged_other_in_block inst d st hblk hne_sel _ st' hmem
              rwa [hsame]
      have hnotmem : j₀ ∉ (placementBlock k d b).filter (fun j => st j ≠ none) := by
        simp [hspec.2]
      rw [hins, Finset.card_insert_of_notMem hnotmem]
    · have hno : ¬∃ j, some j₀ = some j ∧ st' j ≠ none := by
        rintro ⟨j, hj, hne⟩
        exact hplaced (Option.some.inj hj ▸ hne)
      rw [ite_eq_right hno, add_zero]
      have hsame : (placementBlock k d b).filter (fun j => st' j ≠ none) =
          (placementBlock k d b).filter (fun j => st j ≠ none) := by
        ext j
        simp only [Finset.mem_filter]
        refine and_congr_right fun hj => ?_
        by_cases hjj : j = j₀
        · subst hjj; simp [hspec.2, hplaced]
        · have hne_sel : selectUnplaced d st b ≠ some j := by
            rw [hsel]; intro h; exact hjj (Option.some.inj h).symm
          rw [placementRoundAux_unchanged_other_in_block inst d st hj hne_sel _ st' hmem]
      rw [hsame]

/-- Along every supported trajectory of `placementProcess`, the cumulative number of successful
rounds for block `b` equals the number of placed records in block `b`. -/
theorem placementProcess_seqCount_eq {k m : ℕ} (inst : PlacementInstance k m) (d b T : ℕ)
    {h : Fin T → PlacementState k} (hh : h ∈ (placementProcess inst d T).support) :
    Cslib.Probability.PMF.seqCount (blockSuccessEvent d b) T h =
      blockPlacedCount d b (placementFinalState h) := by
  classical
  induction T with
  | zero =>
    simp [Cslib.Probability.PMF.seqCount_zero, blockPlacedCount, placementFinalState,
      emptyPlacement]
  | succ t ih =>
    simp only [placementProcess, Cslib.Probability.PMF.seqProcess, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at hh
    obtain ⟨g, hg, st', hst', rfl⟩ := hh
    rw [Cslib.Probability.PMF.seqCount_snoc, ih hg]
    have hstep : st' ∈ (placementRoundPMF inst d (placementFinalState g)).support := by
      cases t with
      | zero => simpa [placementStep, placementFinalState] using hst'
      | succ t' => simpa [placementStep, placementFinalState] using hst'
    have hcnt := blockPlacedCount_round_step inst d b hstep
    have hev : (st' ∈ blockSuccessEvent d b t g) ↔
        (∃ j, selectUnplaced d (placementFinalState g) b = some j ∧ st' j ≠ none) := by
      cases t <;> rfl
    rw [show placementFinalState (Fin.snoc g st') = st' by simp [placementFinalState], hcnt]
    congr 1
    by_cases hcond : ∃ j, selectUnplaced d (placementFinalState g) b = some j ∧ st' j ≠ none
    · simp [hev.mpr hcond, hcond]
    · simp [mt hev.mp hcond, hcond]

/-! ### Lemma 2.1 (`lem:placement-block`) & Corollary 2.1 (`cor:placement`) -/

/-- **Lemma 2.1 (`lem:placement-block`, `main.tex:391-398`)**:
Fix a block `b < numBlocks k d` (of size at most `2d`). If `T` rounds satisfy
`T + 1 ≥ λ · (2d / p)` with `p = 1 - 1 / α ≥ 1 / 2` and `λ ≥ 1` (so the event `R > λ · (2d / p)`
corresponds to the block remaining unfinished after `T = ⌊λ · (2d / p)⌋` rounds), then the
probability that block `b` has any unplaced record after `T` rounds is at most
`exp(-((λ - 1)^2 / (2λ)) · 2d)`. -/
theorem placement_block_tail {k m d : ℕ} (hd : 1 ≤ d) (inst : PlacementInstance k m)
    {b : ℕ} (hb : b < numBlocks k d) {lam : ℝ} (hlam : 1 ≤ lam) {T : ℕ}
    (hT : lam * ((2 * d : ℕ) : ℝ) / (inst.successProb : ℝ) ≤ (T : ℝ) + 1) :
    ((placementProcess inst d T).toOuterMeasure
      {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none}).toReal ≤
      Real.exp (-((lam - 1) ^ 2 / (2 * lam)) * ((2 * d : ℕ) : ℝ)) := by
  classical
  set r := (placementBlock k d b).card
  have hr_le : r ≤ 2 * d := placementBlock_card_le hd b
  have hsub_cnt : ((placementProcess inst d T).toOuterMeasure
        {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none}).toReal ≤
      (((placementProcess inst d T).map
        (Cslib.Probability.PMF.seqCount (blockSuccessEvent d b) T)).toOuterMeasure
        (Set.Iio r)).toReal := by
    rw [PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
    have hsup : {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none} ∩
        (placementProcess inst d T).support ⊆
        Cslib.Probability.PMF.seqCount (blockSuccessEvent d b) T ⁻¹' Set.Iio r := by
      intro h ⟨⟨j, hj, hnone⟩, hh⟩
      simp only [Set.mem_preimage, Set.mem_Iio, placementProcess_seqCount_eq inst d b T hh]
      unfold blockPlacedCount
      have hssub : (placementBlock k d b).filter (fun j' => placementFinalState h j' ≠ none) ⊂
          placementBlock k d b := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        rw [← heq] at hj
        exact (Finset.mem_filter.mp hj).2 hnone
      exact Finset.card_lt_card hssub
    calc (placementProcess inst d T).toOuterMeasure
          {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none}
        = (placementProcess inst d T).toOuterMeasure
            ({h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none} ∩
              (placementProcess inst d T).support) := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun h => ?_
          by_cases hsup' : h ∈ (placementProcess inst d T).support
          · by_cases hE : ∃ j ∈ placementBlock k d b, placementFinalState h j = none <;>
              simp [hsup', hE]
          · rw [PMF.mem_support_iff, not_not] at hsup'
            by_cases hE : ∃ j ∈ placementBlock k d b, placementFinalState h j = none <;>
              simp [hsup', hE]
      _ ≤ _ := OuterMeasure.mono _ hsup
  have hdom : (((placementProcess inst d T).map
        (Cslib.Probability.PMF.seqCount (blockSuccessEvent d b) T)).toOuterMeasure
        (Set.Iio r)).toReal ≤
      (ProbabilityTheory.binomial T inst.successProb).real (Set.Iio r) := by
    refine Cslib.Probability.PMF.seqCount_active_toReal_Iio_le_of_support
      (placementStep inst d) (blockSuccessEvent d b) T r inst.successProb fun t _ h hh hlt => ?_
    rw [placementProcess_seqCount_eq inst d b t hh] at hlt
    have hvalid := placementProcess_valid inst d t hh
    have hne : ∃ j ∈ placementBlock k d b, placementFinalState h j = none := by
      by_contra hall
      push Not at hall
      have hfull : blockPlacedCount d b (placementFinalState h) = r := by
        unfold blockPlacedCount
        have : (placementBlock k d b).filter (fun j => placementFinalState h j ≠ none) =
            placementBlock k d b := Finset.filter_true_of_mem hall
        rw [this]
      omega
    have hsel_ne : selectUnplaced d (placementFinalState h) b ≠ none := by
      rw [ne_eq, selectUnplaced_eq_none_iff]
      push Not; exact hne
    obtain ⟨j, hsel⟩ := Option.ne_none_iff_exists'.mp hsel_ne
    have hprob := placementRoundAux_block_success_prob inst d hvalid hsel (numBlocks k d) hb
    have hev_sub : {st' | st' j ≠ none} ⊆ blockSuccessEvent d b t h := by
      intro st' hst'
      cases t with
      | zero => exact ⟨j, hsel, hst'⟩
      | succ t' => exact ⟨j, hsel, hst'⟩
    have hstep_eq : placementStep inst d t h =
        placementRoundPMF inst d (placementFinalState h) := by
      cases t <;> rfl
    rw [hstep_eq]
    exact hprob.trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (OuterMeasure.mono _ hev_sub))
  have hmono_bin : (ProbabilityTheory.binomial T inst.successProb).real (Set.Iio r) ≤
      (ProbabilityTheory.binomial T inst.successProb).real (Set.Iio (2 * d)) :=
    measureReal_mono fun x hx => lt_of_lt_of_le hx hr_le
  have hp_ne : inst.successProb ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp only [Set.Icc.coe_zero] at this
    linarith [inst.successProb_pos]
  have hgeom := binomial_lt_le_exp_geom (T := T) (r := 2 * d) hp_ne hlam hT
  exact hsub_cnt.trans (hdom.trans (hmono_bin.trans hgeom))

/-- **Corollary 2.1 (`cor:placement`, `main.tex:404-406`)**:
With `d ≥ 1` and `T` rounds satisfying `T + 1 ≥ 4 · (2d / p)` (in particular `T = ⌈16 d⌉ = O(d)`
since `p = 1 - 1/α ≥ 1/2`), the probability that *any* record remains unplaced after `T` rounds is
at most `numBlocks k d · exp(-9 d / 4)`.
Setting `d = ⌈((c + 1) · log n) / (9 / 4)⌉ = Θ(log n)` for `k ≤ n` yields:
* failure probability at most `n ^ (-c)` (and `1 - n ^ (-c)` success probability);
* `numBlocks k d ≤ k / d + 1` probes per round deterministically;
* total work `O(T · numBlocks k d) = O(k + d)` (`O(k)` whenever `k ≥ d`) with high probability. -/
theorem placement_all_blocks_tail {k m d : ℕ} (hd : 1 ≤ d) (inst : PlacementInstance k m)
    {lam : ℝ} (hlam : 1 ≤ lam) {T : ℕ}
    (hT : lam * ((2 * d : ℕ) : ℝ) / (inst.successProb : ℝ) ≤ (T : ℝ) + 1) :
    ((placementProcess inst d T).toOuterMeasure
      {h | ∃ j : Fin k, placementFinalState h j = none}).toReal ≤
      (numBlocks k d : ℝ) * Real.exp (-((lam - 1) ^ 2 / (2 * lam)) * ((2 * d : ℕ) : ℝ)) := by
  classical
  have hcover : {h : Fin T → PlacementState k | ∃ j : Fin k, placementFinalState h j = none} ⊆
      ⋃ b ∈ Finset.range (numBlocks k d),
        {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none} := by
    intro h ⟨j, hj⟩
    refine Set.mem_iUnion₂.mpr ⟨blockOf k d j, Finset.mem_range.mpr (blockOf_lt hd j), j, ?_, hj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hunion : ((placementProcess inst d T).toOuterMeasure
        (⋃ b ∈ Finset.range (numBlocks k d),
          {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none})).toReal ≤
      ∑ b ∈ Finset.range (numBlocks k d),
        ((placementProcess inst d T).toOuterMeasure
          {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none}).toReal := by
    set s := Finset.range (numBlocks k d)
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hu : (⋃ b ∈ insert a s,
          {h : Fin T → PlacementState k |
            ∃ j ∈ placementBlock k d b, placementFinalState h j = none}) =
          {h | ∃ j ∈ placementBlock k d a, placementFinalState h j = none} ∪
          ⋃ b ∈ s, {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none} := by
        ext h; simp
      rw [hu]
      have hsub := measure_union_le (μ := (placementProcess inst d T).toOuterMeasure)
        {h | ∃ j ∈ placementBlock k d a, placementFinalState h j = none}
        (⋃ b ∈ s, {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none})
      have hne1 := PMF.toOuterMeasure_ne_top (placementProcess inst d T)
        {h | ∃ j ∈ placementBlock k d a, placementFinalState h j = none}
      have hne2 := PMF.toOuterMeasure_ne_top (placementProcess inst d T)
        (⋃ b ∈ s, {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none})
      have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hsub
      rw [ENNReal.toReal_add hne1 hne2] at hle
      linarith
  have h1 := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (OuterMeasure.mono (placementProcess inst d T).toOuterMeasure hcover)
  refine h1.trans (hunion.trans ?_)
  calc ∑ b ∈ Finset.range (numBlocks k d),
          ((placementProcess inst d T).toOuterMeasure
            {h | ∃ j ∈ placementBlock k d b, placementFinalState h j = none}).toReal
      ≤ ∑ _b ∈ Finset.range (numBlocks k d),
          Real.exp (-((lam - 1) ^ 2 / (2 * lam)) * ((2 * d : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun b hb => placement_block_tail hd inst (Finset.mem_range.mp hb) hlam hT
    _ = (numBlocks k d : ℝ) * Real.exp (-((lam - 1) ^ 2 / (2 * lam)) * ((2 * d : ℕ) : ℝ)) := by
        simp

/-- **Corollary 2.1 (`cor:placement`, `main.tex:404-406`) — explicit `O(log n)`-round, `O(k)`-work
high-probability bound**:
Given `k ≤ n` (`n ≥ 2`), `c > 0`, block size `d = max 1 ⌈(c + 1) * Real.log n⌉₊ = Θ(log n)`, and
`T = 16 * d = O(log n)` rounds:
1. All `k` records are placed into valid distinct target slots with probability at least
   `1 - n^(-c)`.
2. Each round performs `numBlocks k d ≤ k / d + 1` probes deterministically (`≤ k / d` if `d ≤ k`).
3. Total probes across all `T` rounds are `T * numBlocks k d ≤ 16 * k + 16 * d` (`≤ 16 * k` if
   `d ≤ k`). -/
theorem placement_all_blocks_whp {k m n : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n)
    (inst : PlacementInstance k m) (c : ℝ) :
    let d := max 1 (Nat.ceil ((c + 1) * Real.log (n : ℝ)))
    let T := 16 * d
    ((placementProcess inst d T).toOuterMeasure
      {h | ∃ j : Fin k, placementFinalState h j = none}).toReal ≤ (n : ℝ) ^ (-c) ∧
    (d ≤ k → numBlocks k d ≤ k / d ∧ T * numBlocks k d ≤ 16 * k) := by
  intro d T
  have hd : 1 ≤ d := le_max_left _ _
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_cond : (4 : ℝ) * ((2 * d : ℕ) : ℝ) / (inst.successProb : ℝ) ≤ (T : ℝ) + 1 := by
    have hp := inst.half_le_successProb
    have hp_pos := inst.successProb_pos
    rw [div_le_iff₀ hp_pos]
    push_cast [T]
    nlinarith
  constructor
  · have htail := placement_all_blocks_tail hd inst (lam := 4) (by norm_num) hT_cond
    have hnum_le : (numBlocks k d : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (numBlocks_le_self k d).trans hkn
    have hd_ge : (c + 1) * Real.log (n : ℝ) ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hexp : -(((4 : ℝ) - 1) ^ 2 / (2 * 4)) * ((2 * d : ℕ) : ℝ) ≤
        -(c + 1) * Real.log (n : ℝ) := by
      push_cast
      nlinarith
    calc ((placementProcess inst d T).toOuterMeasure
            {h | ∃ j : Fin k, placementFinalState h j = none}).toReal
        ≤ (numBlocks k d : ℝ) *
            Real.exp (-(((4 : ℝ) - 1) ^ 2 / (2 * 4)) * ((2 * d : ℕ) : ℝ)) := htail
      _ ≤ (n : ℝ) * Real.exp (-(c + 1) * Real.log (n : ℝ)) :=
          mul_le_mul hnum_le (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le hn_pos.le
      _ = (n : ℝ) ^ (-c) := by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hn_pos, ← Real.exp_add]
          rw [Real.log_exp]
          congr 1; ring
  · intro hdk
    have hnb : numBlocks k d = k / d := by
      unfold numBlocks
      have hk0 : k ≠ 0 := by omega
      have hnotlt : ¬k < d := not_lt.mpr hdk
      simp [hk0, hnotlt]
    refine ⟨le_of_eq hnb, ?_⟩
    rw [hnb]
    have hmul := Nat.div_mul_le_self k d
    dsimp only [T]
    nlinarith

end Papers.arxiv_2603_00898
