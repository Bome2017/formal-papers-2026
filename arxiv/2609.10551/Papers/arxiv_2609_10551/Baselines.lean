module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Md. Mahfujur Rahman, Alistair Barros, Raja Jurdak, Darshika Koggalahewa, "EVTradeMatch: A
Mobility-Aware Multi-Objective Matching Framework for EV--EV Energy Trading", arXiv:2609.10551v1,
https://arxiv.org/abs/2609.10551v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_10551.MilpFormulation

/-!
# Baseline and State-of-the-Art Matching Algorithms for EVTradeMatch

Formalization of the baseline and comparison matching mechanisms on `feasibleUniverse inst` in
Rahman--Barros--Jurdak--Koggalahewa (*EVTradeMatch: A Mobility-Aware Multi-Objective Matching
Framework for EV--EV Energy Trading*, arXiv:2609.10551):

1. **Maximal feasibility & Random sequential rollout (Section 4.8.1)**: `IsMaximalFeasible`,
   `canInsertSession`, `sequentialRollout`, `bestOfRollouts`, feasibility/maximality preservation,
   and `M'.card ≤ 3 * M.card`.
2. **Greedy matching (Section 4.8.2, `\eqref{eq:greedy_priority}`)**: `greedyUtility`, tie-broken
   `greedyOrder` / `greedyMatch`, feasibility/maximality, and the 3-partition-matroid `1 / 3`
   approximation `sum_greedyUtility_le_three_mul_greedyMatch`.
3. **DAMA double auction matching (Section 4.9.1)**: `damaMatch`, feasibility, individual
   rationality (`ask ≤ bid`), and profitability maximality.
4. **BMNN bichromatic mutual nearest neighbor (Section 4.9.2)**: `bmnnDistance`, `bmnnLe`,
   `IsMutualNearestNeighbor`, `bmnnMatch`, global-minimum existence, feasibility/maximality, and
   the `Fin 2 × Fin 2` equal-distance 4-cycle counterexample `exists_fin2_bmnn_cycle_no_mutual_nn`.
5. **Non-vacuity concrete witness**: `baselinesExampleInstance` and `baselinesExample_witness`.

## Main declarations

- `Papers.arxiv_2609_10551.rolloutSlotUsage`, `Papers.arxiv_2609_10551.IsMaximalFeasible`,
  `Papers.arxiv_2609_10551.canInsertSession`, `Papers.arxiv_2609_10551.sequentialRollout`,
  `Papers.arxiv_2609_10551.sequentialRollout_isSessionSetFeasible`,
  `Papers.arxiv_2609_10551.sequentialRollout_isMilpFeasible`,
  `Papers.arxiv_2609_10551.sequentialRollout_isMaximalFeasible`,
  `Papers.arxiv_2609_10551.bestOfRollouts`,
  `Papers.arxiv_2609_10551.bestOfRollouts_isSessionSetFeasible`,
  `Papers.arxiv_2609_10551.card_le_three_mul_card_of_isMaximalFeasible`.
- `Papers.arxiv_2609_10551.greedyUtility`, `Papers.arxiv_2609_10551.greedyLe`,
  `Papers.arxiv_2609_10551.greedyOrder`, `Papers.arxiv_2609_10551.greedyMatch`,
  `Papers.arxiv_2609_10551.greedyMatch_isSessionSetFeasible`,
  `Papers.arxiv_2609_10551.greedyMatch_isMilpFeasible`,
  `Papers.arxiv_2609_10551.greedyMatch_isMaximalFeasible`,
  `Papers.arxiv_2609_10551.sum_greedyUtility_le_three_mul_greedyMatch`.
- `Papers.arxiv_2609_10551.damaUniverse`, `Papers.arxiv_2609_10551.damaLe`,
  `Papers.arxiv_2609_10551.damaLe_of_same_slot`, `Papers.arxiv_2609_10551.damaOrder`,
  `Papers.arxiv_2609_10551.damaMatch`,
  `Papers.arxiv_2609_10551.damaMatch_isSessionSetFeasible`,
  `Papers.arxiv_2609_10551.damaMatch_individuallyRational`,
  `Papers.arxiv_2609_10551.damaMatch_maximal_profitable`,
  `Papers.arxiv_2609_10551.damaMatch_slot_unmatched_reason`.
- `Papers.arxiv_2609_10551.bmnnDistance`, `Papers.arxiv_2609_10551.bmnnLe`,
  `Papers.arxiv_2609_10551.IsMutualNearestNeighbor`,
  `Papers.arxiv_2609_10551.exists_isMutualNearestNeighbor_of_nonempty`,
  `Papers.arxiv_2609_10551.bmnnMatch`, `Papers.arxiv_2609_10551.bmnnMatch_isSessionSetFeasible`,
  `Papers.arxiv_2609_10551.bmnnMatch_isMaximalFeasible`,
  `Papers.arxiv_2609_10551.exists_fin2_bmnn_cycle_no_mutual_nn`.
- `Papers.arxiv_2609_10551.baselinesExampleInstance`,
  `Papers.arxiv_2609_10551.baselinesExample_witness`,
  `Papers.arxiv_2609_10551.twoWcpDamaInstance`,
  `Papers.arxiv_2609_10551.damaSlotClearing_witness`.

## Source correspondence

* Section 4 (Research Methodology): Section 4.8 (Baselines: Random Matching and Greedy Matching)
  and Section 4.9 (State-of-the-art methods: DAMA and BMNN).
-/

@[expose] public section

namespace Papers.arxiv_2609_10551

/-! ### 1. Maximal feasibility, sequential rollout, and 3-partition bound -/

section MaximalAndRollout

section SlotUsageDefs
variable {C S K : Type*} {T : ℕ}

/-- Number of sessions in `M` assigned to WCP `k` during slot `t`. -/
def rolloutSlotUsage [DecidableEq K] (M : Finset (Session C S K T)) (k : K) (t : Fin T) : ℕ :=
  (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card
lemma rolloutSlotUsage_def [DecidableEq K] (M : Finset (Session C S K T)) (k : K) (t : Fin T) :
    rolloutSlotUsage M k t = (M.filter fun s ↦ s.wcp = k ∧ s.slot = t).card := rfl
@[simp, grind =] lemma rolloutSlotUsage_empty [DecidableEq K] (k : K) (t : Fin T) :
    rolloutSlotUsage (∅ : Finset (Session C S K T)) k t = 0 := by simp [rolloutSlotUsage_def]
lemma rolloutSlotUsage_mono [DecidableEq K] {M N : Finset (Session C S K T)} (hMN : M ⊆ N)
    (k : K) (t : Fin T) : rolloutSlotUsage M k t ≤ rolloutSlotUsage N k t :=
  Finset.card_le_card (Finset.filter_subset_filter _ hMN)

private lemma rolloutSlotUsage_insert_of_mem [DecidableEq C] [DecidableEq S] [DecidableEq K]
    {M : Finset (Session C S K T)} {s : Session C S K T} (hs : s ∉ M)
    {k : K} {t : Fin T} (hkt : s.wcp = k ∧ s.slot = t) :
    rolloutSlotUsage (insert s M) k t = rolloutSlotUsage M k t + 1 := by
  rw [rolloutSlotUsage_def, rolloutSlotUsage_def, Finset.filter_insert]; simp only [hkt]
  exact Finset.card_insert_of_notMem fun hm ↦ hs (Finset.mem_filter.mp hm).1

private lemma rolloutSlotUsage_insert_of_ne [DecidableEq C] [DecidableEq S] [DecidableEq K]
    {M : Finset (Session C S K T)} {s : Session C S K T} {k : K} {t : Fin T}
    (hkt : ¬ (s.wcp = k ∧ s.slot = t)) :
    rolloutSlotUsage (insert s M) k t = rolloutSlotUsage M k t := by
  rw [rolloutSlotUsage_def, rolloutSlotUsage_def, Finset.filter_insert]; simp [hkt]

private lemma card_le_card_of_injOn_conflict {ι : Type*}
    {B M : Finset (Session C S K T)} (key : Session C S K T → ι)
    (hinj : Set.InjOn key B) (hconflict : ∀ s ∈ B, ∃ m ∈ M, key m = key s) :
    B.card ≤ M.card := by
  classical
  calc B.card = (B.image key).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (M.image key).card := Finset.card_le_card fun _ hi ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨m, hm, hkm⟩ := hconflict s hs
        exact Finset.mem_image.mpr ⟨m, hm, hkm⟩
    _ ≤ M.card := Finset.card_image_le

end SlotUsageDefs

section RolloutCore
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]
  [DecidableEq C] [DecidableEq S] [DecidableEq K]

/-- Maximal feasibility: `M` is feasible and no `s ∈ feasibleUniverse inst \ M` can be inserted
preserving `IsSessionSetFeasible`. -/
def IsMaximalFeasible (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) : Prop :=
  IsSessionSetFeasible inst M ∧
    ∀ s ∈ feasibleUniverse inst, s ∉ M → ¬ IsSessionSetFeasible inst (insert s M)
lemma isMaximalFeasible_def (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) :
    IsMaximalFeasible inst M = (IsSessionSetFeasible inst M ∧
      ∀ s ∈ feasibleUniverse inst, s ∉ M → ¬ IsSessionSetFeasible inst (insert s M)) := rfl
@[simp, grind =] lemma isMaximalFeasible_iff (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) : IsMaximalFeasible inst M ↔
      IsSessionSetFeasible inst M ∧
        ∀ s ∈ feasibleUniverse inst, s ∉ M → ¬ IsSessionSetFeasible inst (insert s M) := Iff.rfl

/-- Boolean feasibility guard for inserting candidate `s` into `M`. -/
noncomputable def canInsertSession (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) (s : Session C S K T) : Bool := by
  classical
  exact decide (s ∈ feasibleUniverse inst ∧ (∀ m ∈ M, m.consumer ≠ s.consumer) ∧
    (∀ m ∈ M, m.provider ≠ s.provider) ∧ rolloutSlotUsage M s.wcp s.slot < inst.cap s.wcp s.slot)
lemma canInsertSession_def (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) (s : Session C S K T) : canInsertSession inst M s = by
      classical
      exact decide (s ∈ feasibleUniverse inst ∧ (∀ m ∈ M, m.consumer ≠ s.consumer) ∧
        (∀ m ∈ M, m.provider ≠ s.provider) ∧
        rolloutSlotUsage M s.wcp s.slot < inst.cap s.wcp s.slot) := rfl
@[simp, grind =] lemma canInsertSession_eq_true_iff (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) (s : Session C S K T) :
    canInsertSession inst M s = true ↔ s ∈ feasibleUniverse inst ∧
      (∀ m ∈ M, m.consumer ≠ s.consumer) ∧ (∀ m ∈ M, m.provider ≠ s.provider) ∧
      rolloutSlotUsage M s.wcp s.slot < inst.cap s.wcp s.slot := by
  classical simp [canInsertSession_def]
@[simp, grind =] lemma canInsertSession_eq_false_iff (inst : TradingInstance C S K T)
    (M : Finset (Session C S K T)) (s : Session C S K T) :
    canInsertSession inst M s = false ↔ s ∉ feasibleUniverse inst ∨
      (∃ m ∈ M, m.consumer = s.consumer) ∨ (∃ m ∈ M, m.provider = s.provider) ∨
      inst.cap s.wcp s.slot ≤ rolloutSlotUsage M s.wcp s.slot := by
  rw [Bool.eq_false_iff, ne_eq, canInsertSession_eq_true_iff]; refine ⟨fun h ↦ ?_, fun h h' ↦ ?_⟩
  · by_contra hnor; push Not at hnor; exact h ⟨hnor.1, fun m hm he ↦ hnor.2.1 m hm he,
      fun m hm he ↦ hnor.2.2.1 m hm he, hnor.2.2.2⟩
  · rcases h with hU | ⟨m, hm, hmC⟩ | ⟨m, hm, hmP⟩ | hCap
    exacts [hU h'.1, h'.2.1 m hm hmC, h'.2.2.1 m hm hmP, Nat.not_lt.mpr hCap h'.2.2.2]
lemma notMem_of_canInsertSession {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} {s : Session C S K T}
    (h : canInsertSession inst M s = true) : s ∉ M := fun hs ↦
  ((canInsertSession_eq_true_iff inst M s).mp h).2.1 s hs rfl
lemma canInsertSession_of_subset {inst : TradingInstance C S K T}
    {M N : Finset (Session C S K T)} (hMN : M ⊆ N) {s : Session C S K T}
    (h : canInsertSession inst N s = true) : canInsertSession inst M s = true := by
  rw [canInsertSession_eq_true_iff] at h ⊢
  exact ⟨h.1, fun m hm ↦ h.2.1 m (hMN hm), fun m hm ↦ h.2.2.1 m (hMN hm),
    lt_of_le_of_lt (rolloutSlotUsage_mono hMN s.wcp s.slot) h.2.2.2⟩

/-- Inserting a session `s` passing `canInsertSession inst M s` preserves `IsSessionSetFeasible`. -/
theorem insert_isSessionSetFeasible_of_canInsertSession {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M)
    {s : Session C S K T} (hcan : canInsertSession inst M s = true) :
    IsSessionSetFeasible inst (insert s M) := by
  have hsNot := notMem_of_canInsertSession hcan
  obtain ⟨hsU, hC, hP, hCap⟩ := (canInsertSession_eq_true_iff inst M s).mp hcan
  refine ⟨Finset.insert_subset_iff.mpr ⟨hsU, hM.subset_feasibleUniverse⟩,
    fun i ↦ ?_, fun j ↦ ?_, fun k t ↦ ?_⟩
  · rw [Finset.filter_insert]; split_ifs with hci
    exacts [by simp [Finset.filter_eq_empty_iff.mpr fun m hm ↦ hci ▸ hC m hm],
      hM.consumer_card_le_one i]
  · rw [Finset.filter_insert]; split_ifs with hpj
    exacts [by simp [Finset.filter_eq_empty_iff.mpr fun m hm ↦ hpj ▸ hP m hm],
      hM.provider_card_le_one j]
  · change rolloutSlotUsage (insert s M) k t ≤ inst.cap k t
    by_cases hkt : s.wcp = k ∧ s.slot = t
    · rw [rolloutSlotUsage_insert_of_mem hsNot hkt, ← hkt.1, ← hkt.2]; exact hCap
    · rw [rolloutSlotUsage_insert_of_ne hkt]; exact hM.wcp_slot_card_le_cap k t

/-- For feasible `M` and `s ∉ M`, `IsSessionSetFeasible inst (insert s M)` iff
`canInsertSession inst M s = true`. -/
theorem insert_isSessionSetFeasible_iff_canInsertSession {inst : TradingInstance C S K T}
    {M : Finset (Session C S K T)} (hM : IsSessionSetFeasible inst M)
    {s : Session C S K T} (hsNot : s ∉ M) :
    IsSessionSetFeasible inst (insert s M) ↔ canInsertSession inst M s = true := by
  refine ⟨fun hins ↦ ?_, insert_isSessionSetFeasible_of_canInsertSession hM⟩
  rw [canInsertSession_eq_true_iff]
  refine ⟨hins.subset_feasibleUniverse (Finset.mem_insert_self s M),
    fun m hm heq ↦ hsNot (hins.eq_of_consumer_eq (Finset.mem_insert_of_mem hm)
      (Finset.mem_insert_self s M) heq ▸ hm),
    fun m hm heq ↦ hsNot (hins.eq_of_provider_eq (Finset.mem_insert_of_mem hm)
      (Finset.mem_insert_self s M) heq ▸ hm), ?_⟩
  have hle : rolloutSlotUsage (insert s M) s.wcp s.slot ≤ inst.cap s.wcp s.slot :=
    hins.wcp_slot_card_le_cap s.wcp s.slot
  rwa [rolloutSlotUsage_insert_of_mem hsNot ⟨rfl, rfl⟩] at hle

/-- Sequential rollout: folds over `order` starting from `∅`, inserting each candidate session
`s` whenever `canInsertSession inst M s` holds. -/
noncomputable def sequentialRollout (inst : TradingInstance C S K T)
    (order : List (Session C S K T)) : Finset (Session C S K T) :=
  order.foldl (fun M s ↦ if canInsertSession inst M s then insert s M else M) ∅
lemma sequentialRollout_def (inst : TradingInstance C S K T) (order : List (Session C S K T)) :
    sequentialRollout inst order =
      order.foldl (fun M s ↦ if canInsertSession inst M s then insert s M else M) ∅ := rfl
@[simp, grind =] lemma sequentialRollout_nil (inst : TradingInstance C S K T) :
    sequentialRollout inst [] = ∅ := rfl

private lemma foldl_rollout_subset (inst : TradingInstance C S K T)
    (init : Finset (Session C S K T)) (order : List (Session C S K T)) :
    init ⊆ order.foldl (fun M s ↦ if canInsertSession inst M s then insert s M else M) init := by
  induction order generalizing init with
  | nil => exact Finset.Subset.rfl
  | cons _ _ ih =>
    rw [List.foldl_cons]; split_ifs
    exacts [(Finset.subset_insert _ _).trans (ih _), ih _]

private lemma foldl_rollout_subset_union (inst : TradingInstance C S K T)
    (init : Finset (Session C S K T)) (order : List (Session C S K T)) :
    order.foldl (fun M s ↦ if canInsertSession inst M s then insert s M else M) init ⊆
      init ∪ order.toFinset := by
  induction order generalizing init with
  | nil => simp
  | cons _ _ ih =>
    rw [List.foldl_cons]; refine (ih _).trans fun x hx ↦ ?_
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hx ⊢
    split_ifs at hx <;> grind

private lemma foldl_rollout_isSessionSetFeasible {inst : TradingInstance C S K T}
    {init : Finset (Session C S K T)} (hinit : IsSessionSetFeasible inst init)
    (order : List (Session C S K T)) : IsSessionSetFeasible inst (order.foldl
      (fun M s ↦ if canInsertSession inst M s then insert s M else M) init) := by
  induction order generalizing init with
  | nil => exact hinit
  | cons _ _ ih =>
    rw [List.foldl_cons]; split_ifs with hcan
    exacts [ih (insert_isSessionSetFeasible_of_canInsertSession hinit hcan), ih hinit]

lemma mem_of_mem_sequentialRollout {inst : TradingInstance C S K T}
    {order : List (Session C S K T)} {s : Session C S K T}
    (hs : s ∈ sequentialRollout inst order) : s ∈ order := by
  rw [sequentialRollout_def] at hs; simpa using foldl_rollout_subset_union inst ∅ order hs

/-- Every sequential rollout produces a combinatorially feasible session set. -/
theorem sequentialRollout_isSessionSetFeasible (inst : TradingInstance C S K T)
    (order : List (Session C S K T)) :
    IsSessionSetFeasible inst (sequentialRollout inst order) :=
  foldl_rollout_isSessionSetFeasible (IsSessionSetFeasible.empty inst) order

/-- Every sequential rollout induces an MILP-feasible binary indicator assignment. -/
theorem sequentialRollout_isMilpFeasible (inst : TradingInstance C S K T)
    (order : List (Session C S K T)) :
    IsMilpFeasible inst (sessionIndicator (sequentialRollout inst order)) :=
  (isMilpFeasible_sessionIndicator_iff inst _).mpr
    (sequentialRollout_isSessionSetFeasible inst order)

/-- Prefix state of `sequentialRollout` after inspecting the first `n` candidates of `order`. -/
noncomputable def rolloutPrefix (inst : TradingInstance C S K T)
    (order : List (Session C S K T)) (n : ℕ) : Finset (Session C S K T) :=
  sequentialRollout inst (order.take n)
lemma rolloutPrefix_def (inst : TradingInstance C S K T)
    (order : List (Session C S K T)) (n : ℕ) :
    rolloutPrefix inst order n = sequentialRollout inst (order.take n) := rfl
@[simp, grind =] lemma rolloutPrefix_zero (inst : TradingInstance C S K T)
    (order : List (Session C S K T)) : rolloutPrefix inst order 0 = ∅ := by
  simp [rolloutPrefix_def]
@[simp, grind =] lemma rolloutPrefix_length (inst : TradingInstance C S K T)
    (order : List (Session C S K T)) :
    rolloutPrefix inst order order.length = sequentialRollout inst order := by
  simp [rolloutPrefix_def]
lemma rolloutPrefix_mono (inst : TradingInstance C S K T) (order : List (Session C S K T))
    {m n : ℕ} (hmn : m ≤ n) : rolloutPrefix inst order m ⊆ rolloutPrefix inst order n := by
  have htake : order.take n = order.take m ++ (order.take n).drop m := by
    conv_lhs => rw [← List.take_append_drop m (order.take n)]
    rw [List.take_take, Nat.min_eq_left hmn]
  rw [rolloutPrefix_def, rolloutPrefix_def, htake, sequentialRollout_def,
    sequentialRollout_def, List.foldl_append]
  exact foldl_rollout_subset _ _ _
lemma rolloutPrefix_subset_sequentialRollout (inst : TradingInstance C S K T)
    (order : List (Session C S K T)) (n : ℕ) :
    rolloutPrefix inst order n ⊆ sequentialRollout inst order := by
  by_cases hn : n ≤ order.length
  · exact (rolloutPrefix_mono inst order hn).trans (rolloutPrefix_length inst order).le
  · rw [rolloutPrefix_def, List.take_of_length_le (Nat.le_of_not_ge hn)]

private lemma canInsertSession_eq_false_of_notMem_rollout {inst : TradingInstance C S K T}
    {order : List (Session C S K T)} {k : ℕ} (hk : k < order.length)
    (hnot : order[k] ∉ sequentialRollout inst order) :
    canInsertSession inst (rolloutPrefix inst order k) order[k] = false := by
  by_contra htrue; exact hnot (rolloutPrefix_subset_sequentialRollout inst order (k + 1) (by
    rw [rolloutPrefix_def, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      sequentialRollout_def, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← sequentialRollout_def, ← rolloutPrefix_def, Bool.eq_true_of_not_eq_false htrue]
    exact Finset.mem_insert_self _ _))

private lemma mem_rolloutPrefix_iff_idxOf_lt {inst : TradingInstance C S K T}
    {order : List (Session C S K T)} (hnodup : order.Nodup)
    {s e : Session C S K T} (hs : s ∈ sequentialRollout inst order) :
    s ∈ rolloutPrefix inst order (order.idxOf e) ↔ order.idxOf s < order.idxOf e := by
  have hsMem : s ∈ order := mem_of_mem_sequentialRollout hs
  refine ⟨fun hpre ↦ (List.mem_take_iff_idxOf_lt hsMem).mp (mem_of_mem_sequentialRollout hpre),
    fun hlt ↦ rolloutPrefix_mono inst order hlt ?_⟩
  have hsLen : order.idxOf s < order.length := List.idxOf_lt_length_of_mem hsMem
  have hnotDrop : s ∉ order.drop (order.idxOf s + 1) := fun hdrop ↦ by
    have hsplit : order.take (order.idxOf s) ++
        order[order.idxOf s] :: order.drop (order.idxOf s + 1) = order := by
      rw [← List.drop_eq_getElem_cons hsLen, List.take_append_drop]
    have hnd := (List.nodup_cons.mp (List.nodup_middle.mp (hsplit ▸ hnodup))).1
    rw [List.getElem_idxOf hsLen] at hnd; exact hnd (List.mem_append.mpr (Or.inr hdrop))
  by_contra hnot; have hseq := hs
  rw [← List.take_append_drop (order.idxOf s + 1) order, sequentialRollout_def, List.foldl_append,
    ← sequentialRollout_def, ← rolloutPrefix_def] at hseq
  rcases Finset.mem_union.mp (foldl_rollout_subset_union inst
    (rolloutPrefix inst order (order.idxOf s + 1)) (order.drop (order.idxOf s + 1)) hseq)
    with hm | hm
  exacts [hnot hm, hnotDrop (List.mem_toFinset.mp hm)]

private lemma sequentialRollout_not_insert_feasible_of_mem {inst : TradingInstance C S K T}
    {order : List (Session C S K T)} {s : Session C S K T} (hsL : s ∈ order)
    (hsNot : s ∉ sequentialRollout inst order) :
    ¬ IsSessionSetFeasible inst (insert s (sequentialRollout inst order)) := fun hins ↦ by
  have hcanEnd := (insert_isSessionSetFeasible_iff_canInsertSession
    (sequentialRollout_isSessionSetFeasible inst order) hsNot).mp hins
  have hk : order.idxOf s < order.length := List.idxOf_lt_length_of_mem hsL
  have hcanPre := canInsertSession_of_subset
    (rolloutPrefix_subset_sequentialRollout inst order (order.idxOf s)) hcanEnd
  have hfalse := canInsertSession_eq_false_of_notMem_rollout hk
    (by simpa [List.getElem_idxOf hk] using hsNot)
  rw [List.getElem_idxOf hk, hcanPre] at hfalse; cases hfalse

/-- If `order` covers `feasibleUniverse inst`, `sequentialRollout inst order` is maximal. -/
theorem sequentialRollout_isMaximalFeasible {inst : TradingInstance C S K T}
    {order : List (Session C S K T)} (hcov : ∀ s ∈ feasibleUniverse inst, s ∈ order) :
    IsMaximalFeasible inst (sequentialRollout inst order) :=
  ⟨sequentialRollout_isSessionSetFeasible inst order,
    fun s hsU hsNot ↦ sequentialRollout_not_insert_feasible_of_mem (hcov s hsU) hsNot⟩

/-- Given any feasible `M'` and any maximal feasible `M`, `M'.card ≤ 3 * M.card` via a 3-way
covering by C1 (consumer), C2 (provider), and C3 (WCP-slot capacity) conflicts. -/
theorem card_le_three_mul_card_of_isMaximalFeasible {inst : TradingInstance C S K T}
    {M' M : Finset (Session C S K T)} (hM' : IsSessionSetFeasible inst M')
    (hmax : IsMaximalFeasible inst M) : M'.card ≤ 3 * M.card := by
  classical
  have hM := hmax.1
  let B₁ := M'.filter fun s ↦ ∃ m ∈ M, m.consumer = s.consumer
  let B₂ := M'.filter fun s ↦ ∃ m ∈ M, m.provider = s.provider
  let B₃ := M'.filter fun s ↦ inst.cap s.wcp s.slot ≤ rolloutSlotUsage M s.wcp s.slot
  have hsub : M' ⊆ B₁ ∪ B₂ ∪ B₃ := fun s hs ↦ by
    by_cases hsM : s ∈ M
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hs, s, hsM, rfl⟩))))
    · have hfalse : canInsertSession inst M s = false := by
        by_contra htrue; exact hmax.2 s (hM'.subset_feasibleUniverse hs) hsM
          (insert_isSessionSetFeasible_of_canInsertSession hM (Bool.eq_true_of_not_eq_false htrue))
      rcases (canInsertSession_eq_false_iff inst M s).mp hfalse with hU | hC | hP | hCap
      · exact absurd (hM'.subset_feasibleUniverse hs) hU
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨hs, hC⟩))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨hs, hP⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hs, hCap⟩))
  have hB₁ : B₁.card ≤ M.card := card_le_card_of_injOn_conflict Session.consumer
    (fun x hx y hy hxy ↦ hM'.eq_of_consumer_eq (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1 hxy) fun _ hs ↦ (Finset.mem_filter.mp hs).2
  have hB₂ : B₂.card ≤ M.card := card_le_card_of_injOn_conflict Session.provider
    (fun x hx y hy hxy ↦ hM'.eq_of_provider_eq (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1 hxy) fun _ hs ↦ (Finset.mem_filter.mp hs).2
  have hB₃ : B₃.card ≤ M.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun s : Session C S K T ↦ (s.wcp, s.slot))
        (t := (Finset.univ : Finset (K × Fin T))) (fun _ _ ↦ Finset.mem_univ _),
      Finset.card_eq_sum_card_fiberwise (f := fun s : Session C S K T ↦ (s.wcp, s.slot))
        (t := (Finset.univ : Finset (K × Fin T))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hne : (B₃.filter fun s ↦ (s.wcp, s.slot) = p).Nonempty
    · obtain ⟨s, hs⟩ := hne; obtain ⟨hsB, hsP⟩ := Finset.mem_filter.mp hs
      have hw : s.wcp = p.1 := congrArg Prod.fst hsP
      have ht : s.slot = p.2 := congrArg Prod.snd hsP
      have hcap : inst.cap p.1 p.2 ≤ rolloutSlotUsage M p.1 p.2 := by
        have h' := (Finset.mem_filter.mp hsB).2; rwa [hw, ht] at h'
      have hle : (B₃.filter fun x ↦ (x.wcp, x.slot) = p).card ≤
          (M'.filter fun x ↦ x.wcp = p.1 ∧ x.slot = p.2).card :=
        Finset.card_le_card fun x hx ↦ by
          obtain ⟨hxB, hxP⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxB).1,
            congrArg Prod.fst hxP, congrArg Prod.snd hxP⟩
      refine hle.trans ((hM'.wcp_slot_card_le_cap p.1 p.2).trans (hcap.trans ?_))
      rw [rolloutSlotUsage_def]
      exact Finset.card_le_card fun x hx ↦ by
        obtain ⟨hxM, hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxM, Prod.ext hx1 hx2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  calc M'.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card hsub
    _ ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
    _ ≤ B₁.card + B₂.card + B₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ M.card + M.card + M.card := Nat.add_le_add (Nat.add_le_add hB₁ hB₂) hB₃
    _ = 3 * M.card := by omega

end RolloutCore

section BestOfRollouts
variable {C S K : Type*} {T : ℕ}

private lemma foldl_best_spec {α : Type*} [LinearOrder α]
    (score : Finset (Session C S K T) → α)
    (init : Finset (Session C S K T)) (rs : List (Finset (Session C S K T))) :
    let res := rs.foldl (fun best r ↦ if score best < score r then r else best) init
    (res = init ∨ res ∈ rs) ∧ score init ≤ score res ∧ ∀ r ∈ rs, score r ≤ score res := by
  induction rs generalizing init with
  | nil => simp
  | cons r tl ih =>
    simp only [List.foldl_cons]; let next := if score init < score r then r else init
    obtain ⟨hmem, hinit, htl⟩ := ih next
    have hi : score init ≤ score next := by
      dsimp only [next]; split_ifs with h <;> [exact h.le; exact le_rfl]
    have hr : score r ≤ score next := by
      dsimp only [next]; split_ifs with h <;> [exact le_rfl; exact not_lt.mp h]
    refine ⟨?_, hi.trans hinit, fun x hx ↦ ?_⟩
    · rcases hmem with h | h
      · rw [h]; dsimp only [next]; split_ifs; exacts [Or.inr List.mem_cons_self, Or.inl rfl]
      · exact Or.inr (List.mem_cons_of_mem r h)
    · rcases List.mem_cons.mp hx with rfl | hm; exacts [hr.trans hinit, htl x hm]

/-- Selects the rollout maximizing `score` over `rollouts` (returning `∅` on `[]`). -/
def bestOfRollouts {α : Type*} [LinearOrder α] (score : Finset (Session C S K T) → α)
    (rollouts : List (Finset (Session C S K T))) : Finset (Session C S K T) :=
  match rollouts with
  | [] => ∅
  | r₀ :: rs => rs.foldl (fun best r ↦ if score best < score r then r else best) r₀
lemma bestOfRollouts_def {α : Type*} [LinearOrder α] (score : Finset (Session C S K T) → α)
    (rollouts : List (Finset (Session C S K T))) :
    bestOfRollouts score rollouts = match rollouts with
      | [] => ∅
      | r₀ :: rs => rs.foldl (fun best r ↦ if score best < score r then r else best) r₀ := rfl
@[simp, grind =] lemma bestOfRollouts_nil {α : Type*} [LinearOrder α]
    (score : Finset (Session C S K T) → α) : bestOfRollouts score [] = ∅ := rfl
@[simp, grind =] lemma bestOfRollouts_singleton {α : Type*} [LinearOrder α]
    (score : Finset (Session C S K T) → α) (r : Finset (Session C S K T)) :
    bestOfRollouts score [r] = r := rfl

/-- The selected rollout belongs to `rollouts` whenever `rollouts` is nonempty. -/
theorem bestOfRollouts_mem {α : Type*} [LinearOrder α] (score : Finset (Session C S K T) → α)
    {rollouts : List (Finset (Session C S K T))} (hne : rollouts ≠ []) :
    bestOfRollouts score rollouts ∈ rollouts := by
  cases rollouts with
  | nil => exact absurd rfl hne
  | cons r₀ rs =>
    dsimp only [bestOfRollouts]; rcases (foldl_best_spec score r₀ rs).1 with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem r₀ h

/-- Every candidate rollout has `score` at most that of `bestOfRollouts score rollouts`. -/
theorem le_score_bestOfRollouts {α : Type*} [LinearOrder α]
    (score : Finset (Session C S K T) → α) {rollouts : List (Finset (Session C S K T))}
    {M : Finset (Session C S K T)} (hM : M ∈ rollouts) :
    score M ≤ score (bestOfRollouts score rollouts) := by
  cases rollouts with
  | nil => simp at hM
  | cons r₀ rs =>
    dsimp only [bestOfRollouts]; obtain ⟨_, h0, hrs⟩ := foldl_best_spec score r₀ rs
    rcases List.mem_cons.mp hM with rfl | hmem; exacts [h0, hrs M hmem]

/-- Choosing the `score`-maximizing rollout from a nonempty list of feasible rollouts preserves
`IsSessionSetFeasible`. -/
theorem bestOfRollouts_isSessionSetFeasible [Fintype C] [Fintype S] [Fintype K]
    [DecidableEq C] [DecidableEq S] [DecidableEq K]
    {inst : TradingInstance C S K T} {α : Type*} [LinearOrder α]
    (score : Finset (Session C S K T) → α) {rollouts : List (Finset (Session C S K T))}
    (hne : rollouts ≠ []) (hfeas : ∀ M ∈ rollouts, IsSessionSetFeasible inst M) :
    IsSessionSetFeasible inst (bestOfRollouts score rollouts) :=
  hfeas _ (bestOfRollouts_mem score hne)

end BestOfRollouts
end MaximalAndRollout

/-! ### 2. Greedy matching and 1/3-approximation theorem -/

section GreedyMatching

section GreedyDefs
variable {C S K : Type*} {T : ℕ}

/-- Scalarized greedy priority score:
`wE * maxTransfer + wq * pairSuit - wm * sessionMobilityCost`. -/
noncomputable def greedyUtility (inst : TradingInstance C S K T) (wE wq wm : ℝ)
    (s : Session C S K T) : ℝ :=
  wE * inst.maxTransfer s.consumer s.provider s.wcp +
    wq * inst.pairSuit s.consumer s.provider s.wcp -
    wm * inst.sessionMobilityCost s.consumer s.provider s.wcp
lemma greedyUtility_def (inst : TradingInstance C S K T) (wE wq wm : ℝ) (s : Session C S K T) :
    greedyUtility inst wE wq wm s = wE * inst.maxTransfer s.consumer s.provider s.wcp +
      wq * inst.pairSuit s.consumer s.provider s.wcp -
      wm * inst.sessionMobilityCost s.consumer s.provider s.wcp := rfl

/-- Canonical deterministic lexicographic tie-breaker key on `Session C S K T`. -/
def sessionTieKey (s : Session C S K T) : C ×ₗ S ×ₗ K ×ₗ Fin T :=
  toLex (s.consumer, toLex (s.provider, toLex (s.wcp, s.slot)))
lemma sessionTieKey_def (s : Session C S K T) :
    sessionTieKey s = toLex (s.consumer, toLex (s.provider, toLex (s.wcp, s.slot))) := rfl
lemma sessionTieKey_injective : Function.Injective (sessionTieKey (C := C) (S := S) (K := K)
    (T := T)) := fun _ _ h ↦ by
  simp only [sessionTieKey_def, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Session.ext h.1 h.2.1 h.2.2.1 h.2.2.2

end GreedyDefs

section GreedyOrderDefs
variable {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Total order sorting descending by `greedyUtility` with lexicographic tie-breaking. -/
def greedyLe (inst : TradingInstance C S K T) (wE wq wm : ℝ)
    (s₁ s₂ : Session C S K T) : Prop :=
  toLex (OrderDual.toDual (greedyUtility inst wE wq wm s₁), sessionTieKey s₁) ≤
    toLex (OrderDual.toDual (greedyUtility inst wE wq wm s₂), sessionTieKey s₂)
lemma greedyLe_def (inst : TradingInstance C S K T) (wE wq wm : ℝ) (s₁ s₂ : Session C S K T) :
    greedyLe inst wE wq wm s₁ s₂ =
      (toLex (OrderDual.toDual (greedyUtility inst wE wq wm s₁), sessionTieKey s₁) ≤
        toLex (OrderDual.toDual (greedyUtility inst wE wq wm s₂), sessionTieKey s₂)) := rfl
/-- Transitivity of `greedyLe`. -/
instance instIsTransGreedyLe (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    IsTrans (Session C S K T) (greedyLe inst wE wq wm) where trans _ _ _ h₁ h₂ := le_trans h₁ h₂
/-- Antisymmetry of `greedyLe`. -/
instance instAntisymmGreedyLe (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    Std.Antisymm (greedyLe inst wE wq wm) where
  antisymm _ _ h₁ h₂ := by
    have h := le_antisymm h₁ h₂
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h; exact sessionTieKey_injective h.2
/-- Totality of `greedyLe`. -/
instance instTotalGreedyLe (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    Std.Total (greedyLe inst wE wq wm) where total _ _ := le_total _ _
lemma greedyUtility_le_of_greedyLe {inst : TradingInstance C S K T} {wE wq wm : ℝ}
    {s₁ s₂ : Session C S K T} (h : greedyLe inst wE wq wm s₁ s₂) :
    greedyUtility inst wE wq wm s₂ ≤ greedyUtility inst wE wq wm s₁ :=
  (Prod.Lex.toLex_le_toLex'.mp h).1
lemma greedyLe_of_greedyUtility_lt {inst : TradingInstance C S K T} {wE wq wm : ℝ}
    {s₁ s₂ : Session C S K T}
    (hlt : greedyUtility inst wE wq wm s₂ < greedyUtility inst wE wq wm s₁) :
    greedyLe inst wE wq wm s₁ s₂ := Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)

end GreedyOrderDefs

section GreedyHelpers
variable {C S K : Type*} {T : ℕ}

private lemma sum_union_le_add_of_nonneg {α : Type*} [DecidableEq α]
    {A B : Finset α} {f : α → ℝ} (hf : ∀ x ∈ A ∪ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h1 : ∑ x ∈ A ∪ B, f x + ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x + ∑ x ∈ B, f x :=
    Finset.sum_union_inter
  have h2 : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x hx ↦
    hf x (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hx).1))
  linarith

private lemma sum_greedy_fiber_le_of_key {ι : Type*}
    {A G : Finset (Session C S K T)} (key : Session C S K T → ι) (u : Session C S K T → ℝ)
    (hnonnegG : ∀ s ∈ G, 0 ≤ u s) (hinjA : Set.InjOn key A) (hinjG : Set.InjOn key G)
    (hmatch : ∀ e ∈ A, ∃ s ∈ G, key s = key e ∧ u e ≤ u s) :
    ∑ e ∈ A, u e ≤ ∑ s ∈ G, u s := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := A.image key)
      (fun _ hx ↦ Finset.mem_image_of_mem key hx) u,
    ← Finset.sum_fiberwise_of_maps_to (t := G.image key)
      (fun _ hx ↦ Finset.mem_image_of_mem key hx) u]
  have himg : A.image key ⊆ G.image key := fun _ hi ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨s, hs, hke, _⟩ := hmatch e he
    exact Finset.mem_image.mpr ⟨s, hs, hke⟩
  refine (Finset.sum_le_sum fun i hi ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg himg
    fun _ _ _ ↦ Finset.sum_nonneg fun s hs ↦ hnonnegG s (Finset.mem_filter.mp hs).1)
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨s, hs, hks, hus⟩ := hmatch e he
  have hfiltA : A.filter (fun x ↦ key x = key e) = {e} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hkx⟩ ↦ hinjA hx he hkx, by rintro rfl; exact ⟨he, rfl⟩⟩
  have hfiltG : G.filter (fun x ↦ key x = key e) = {s} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hkx⟩ ↦ hinjG hx hs (hkx.trans hks.symm), by rintro rfl; exact ⟨hs, hks⟩⟩
  rw [hfiltA, hfiltG, Finset.sum_singleton, Finset.sum_singleton]; exact hus

end GreedyHelpers

section GreedyAlgorithms
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]
  [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Feasible opportunity universe sorted descending by `greedyUtility` with tie-breaking. -/
noncomputable def greedyOrder (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    List (Session C S K T) := by
  classical exact (feasibleUniverse inst).sort (greedyLe inst wE wq wm)
lemma greedyOrder_def (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    greedyOrder inst wE wq wm = by
      classical exact (feasibleUniverse inst).sort (greedyLe inst wE wq wm) := rfl
@[simp, grind =] lemma mem_greedyOrder_iff (inst : TradingInstance C S K T) (wE wq wm : ℝ)
    (s : Session C S K T) : s ∈ greedyOrder inst wE wq wm ↔ s ∈ feasibleUniverse inst := by
  classical simp [greedyOrder_def]
lemma greedyOrder_nodup (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    (greedyOrder inst wE wq wm).Nodup := by classical simp [greedyOrder_def]
lemma greedyOrder_pairwise (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    (greedyOrder inst wE wq wm).Pairwise (greedyLe inst wE wq wm) := by
  classical simp [greedyOrder_def]

private lemma greedyUtility_le_of_idxOf_le {inst : TradingInstance C S K T} {wE wq wm : ℝ}
    {s e : Session C S K T} (hs : s ∈ feasibleUniverse inst) (he : e ∈ feasibleUniverse inst)
    (hidx : (greedyOrder inst wE wq wm).idxOf s ≤ (greedyOrder inst wE wq wm).idxOf e) :
    greedyUtility inst wE wq wm e ≤ greedyUtility inst wE wq wm s := by
  let L := greedyOrder inst wE wq wm
  have hsi : L.idxOf s < L.length :=
    List.idxOf_lt_length_of_mem ((mem_greedyOrder_iff inst wE wq wm s).mpr hs)
  have hei : L.idxOf e < L.length :=
    List.idxOf_lt_length_of_mem ((mem_greedyOrder_iff inst wE wq wm e).mpr he)
  rcases hidx.eq_or_lt with heq | hlt
  · rw [show s = e from by rw [← List.getElem_idxOf hsi, ← List.getElem_idxOf hei]; simp [L, heq]]
  · have hrel := (List.pairwise_iff_getElem.mp (greedyOrder_pairwise inst wE wq wm))
      (L.idxOf s) (L.idxOf e) hsi hei hlt
    rw [List.getElem_idxOf hsi, List.getElem_idxOf hei] at hrel
    exact greedyUtility_le_of_greedyLe hrel

/-- Greedy matching via sequential rollout along `greedyOrder inst wE wq wm`. -/
noncomputable def greedyMatch (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    Finset (Session C S K T) := sequentialRollout inst (greedyOrder inst wE wq wm)
lemma greedyMatch_def (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    greedyMatch inst wE wq wm = sequentialRollout inst (greedyOrder inst wE wq wm) := rfl

/-- `greedyMatch` always produces a combinatorially feasible session set. -/
theorem greedyMatch_isSessionSetFeasible (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    IsSessionSetFeasible inst (greedyMatch inst wE wq wm) :=
  sequentialRollout_isSessionSetFeasible inst (greedyOrder inst wE wq wm)

/-- `greedyMatch` always induces an MILP-feasible binary assignment. -/
theorem greedyMatch_isMilpFeasible (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    IsMilpFeasible inst (sessionIndicator (greedyMatch inst wE wq wm)) :=
  sequentialRollout_isMilpFeasible inst (greedyOrder inst wE wq wm)

/-- `greedyMatch` is always maximal feasible. -/
theorem greedyMatch_isMaximalFeasible (inst : TradingInstance C S K T) (wE wq wm : ℝ) :
    IsMaximalFeasible inst (greedyMatch inst wE wq wm) :=
  sequentialRollout_isMaximalFeasible fun s hs ↦ (mem_greedyOrder_iff inst wE wq wm s).mpr hs

private lemma sum_greedy_prefix_conflict_le {ι : Type*} (inst : TradingInstance C S K T)
    (wE wq wm : ℝ) {M' A : Finset (Session C S K T)} (key : Session C S K T → ι)
    (hM' : IsSessionSetFeasible inst M')
    (hnonneg : ∀ s ∈ feasibleUniverse inst, 0 ≤ greedyUtility inst wE wq wm s)
    (hsub : A ⊆ M') (hinjA : Set.InjOn key A)
    (hinjG : Set.InjOn key (greedyMatch inst wE wq wm))
    (hcon : ∀ e ∈ A, e ∈ greedyMatch inst wE wq wm ∨
      ∃ s ∈ rolloutPrefix inst (greedyOrder inst wE wq wm) ((greedyOrder inst wE wq wm).idxOf e),
        key s = key e) :
    ∑ e ∈ A, greedyUtility inst wE wq wm e ≤
      ∑ s ∈ greedyMatch inst wE wq wm, greedyUtility inst wE wq wm s := by
  let L := greedyOrder inst wE wq wm; let G := greedyMatch inst wE wq wm
  have hG := greedyMatch_isSessionSetFeasible inst wE wq wm
  refine sum_greedy_fiber_le_of_key key _ (fun s hs ↦ hnonneg s (hG.subset_feasibleUniverse hs))
    hinjA hinjG fun e heA ↦ ?_
  rcases hcon e heA with heG | ⟨s, hsPre, hsK⟩
  · exact ⟨e, heG, rfl, le_rfl⟩
  · have hsG : s ∈ G := rolloutPrefix_subset_sequentialRollout inst L (L.idxOf e) hsPre
    exact ⟨s, hsG, hsK, greedyUtility_le_of_idxOf_le (hG.subset_feasibleUniverse hsG)
      (hM'.subset_feasibleUniverse (hsub heA))
      ((mem_rolloutPrefix_iff_idxOf_lt (greedyOrder_nodup inst wE wq wm) hsG).mp hsPre).le⟩

/-- 3-partition-matroid `1 / 3`-approximation theorem for `greedyMatch`: for any feasible session
set `M'` under nonnegative utilities on `feasibleUniverse inst`, the total utility of `M'` is at
most `3` times the total utility of `greedyMatch`. -/
theorem sum_greedyUtility_le_three_mul_greedyMatch (inst : TradingInstance C S K T)
    (wE wq wm : ℝ) (hnonneg : ∀ s ∈ feasibleUniverse inst, 0 ≤ greedyUtility inst wE wq wm s)
    {M' : Finset (Session C S K T)} (hM' : IsSessionSetFeasible inst M') :
    ∑ s ∈ M', greedyUtility inst wE wq wm s ≤
      3 * ∑ s ∈ greedyMatch inst wE wq wm, greedyUtility inst wE wq wm s := by
  classical
  let L := greedyOrder inst wE wq wm; let G := greedyMatch inst wE wq wm
  let u := greedyUtility inst wE wq wm
  have hG := greedyMatch_isSessionSetFeasible inst wE wq wm
  have hnd := greedyOrder_nodup inst wE wq wm
  have hnonnegG : ∀ s ∈ G, 0 ≤ u s := fun s hs ↦ hnonneg s (hG.subset_feasibleUniverse hs)
  have hnonnegM' : ∀ s ∈ M', 0 ≤ u s := fun s hs ↦ hnonneg s (hM'.subset_feasibleUniverse hs)
  let A₁ := M'.filter fun e ↦
    e ∈ G ∨ ∃ s ∈ rolloutPrefix inst L (L.idxOf e), s.consumer = e.consumer
  let A₂ := M'.filter fun e ↦ ∃ s ∈ rolloutPrefix inst L (L.idxOf e), s.provider = e.provider
  let A₃ := M'.filter fun e ↦
    inst.cap e.wcp e.slot ≤ rolloutSlotUsage (rolloutPrefix inst L (L.idxOf e)) e.wcp e.slot
  have hcover : M' ⊆ A₁ ∪ A₂ ∪ A₃ := fun e heM' ↦ by
    have heU : e ∈ feasibleUniverse inst := hM'.subset_feasibleUniverse heM'
    by_cases heG : e ∈ G
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨heM', Or.inl heG⟩))))
    · have hk : L.idxOf e < L.length :=
        List.idxOf_lt_length_of_mem ((mem_greedyOrder_iff inst wE wq wm e).mpr heU)
      have heG' : e ∉ sequentialRollout inst L := heG
      have hfalse := canInsertSession_eq_false_of_notMem_rollout hk
        (by simpa only [List.getElem_idxOf hk] using heG')
      rw [List.getElem_idxOf hk] at hfalse
      rcases (canInsertSession_eq_false_iff inst (rolloutPrefix inst L (L.idxOf e)) e).mp hfalse
        with hnotU | hC | hP | hCap
      · exact absurd heU hnotU
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨heM', Or.inr hC⟩))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨heM', hP⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨heM', hCap⟩))
  have hsumA₁ : ∑ e ∈ A₁, u e ≤ ∑ s ∈ G, u s := sum_greedy_prefix_conflict_le inst wE wq wm
    Session.consumer hM' hnonneg (Finset.filter_subset _ _)
    (fun x hx y hy h ↦ hM'.eq_of_consumer_eq (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1 h) (fun x hx y hy h ↦ hG.eq_of_consumer_eq hx hy h)
    fun _ he ↦ (Finset.mem_filter.mp he).2
  have hsumA₂ : ∑ e ∈ A₂, u e ≤ ∑ s ∈ G, u s := sum_greedy_prefix_conflict_le inst wE wq wm
    Session.provider hM' hnonneg (Finset.filter_subset _ _)
    (fun x hx y hy h ↦ hM'.eq_of_provider_eq (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1 h) (fun x hx y hy h ↦ hG.eq_of_provider_eq hx hy h)
    fun _ he ↦ Or.inr (Finset.mem_filter.mp he).2
  have hsumA₃ : ∑ e ∈ A₃, u e ≤ ∑ s ∈ G, u s := by
    have hmapsA₃ : (A₃ : Set (Session C S K T)).MapsTo (fun s ↦ (s.wcp, s.slot))
        (Finset.univ : Finset (K × Fin T)) := fun _ _ ↦ Finset.mem_univ _
    have hmapsG : (G : Set (Session C S K T)).MapsTo (fun s ↦ (s.wcp, s.slot))
        (Finset.univ : Finset (K × Fin T)) := fun _ _ ↦ Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmapsA₃ u, ← Finset.sum_fiberwise_of_maps_to hmapsG u]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    let A₃p := A₃.filter fun x ↦ (x.wcp, x.slot) = p; let Gp := G.filter fun x ↦ (x.wcp, x.slot) = p
    change ∑ e ∈ A₃p, u e ≤ ∑ s ∈ Gp, u s
    by_cases hne : A₃p.Nonempty
    · obtain ⟨e₀, he₀, he₀max⟩ := Finset.exists_max_image A₃p u hne
      obtain ⟨he₀A₃, he₀p⟩ := Finset.mem_filter.mp he₀
      obtain ⟨he₀M', hcap⟩ := Finset.mem_filter.mp he₀A₃
      have hw1 : e₀.wcp = p.1 := congrArg Prod.fst he₀p
      have hs1 : e₀.slot = p.2 := congrArg Prod.snd he₀p
      rw [hw1, hs1] at hcap
      have hfiltEq : (rolloutPrefix inst L (L.idxOf e₀)).filter
          (fun x ↦ x.wcp = p.1 ∧ x.slot = p.2) = G.filter (fun x ↦ x.wcp = p.1 ∧ x.slot = p.2) :=
        Finset.eq_of_subset_of_card_le
          (Finset.filter_subset_filter _ (rolloutPrefix_subset_sequentialRollout inst L _))
          ((hG.wcp_slot_card_le_cap p.1 p.2).trans hcap)
      have hle_u : ∀ s ∈ Gp, u e₀ ≤ u s := fun s hsGp ↦ by
        obtain ⟨hsG, hsp⟩ := Finset.mem_filter.mp hsGp
        have hsGkt : s ∈ G.filter (fun x ↦ x.wcp = p.1 ∧ x.slot = p.2) :=
          Finset.mem_filter.mpr ⟨hsG, congrArg Prod.fst hsp, congrArg Prod.snd hsp⟩
        rw [← hfiltEq] at hsGkt
        exact greedyUtility_le_of_idxOf_le (hG.subset_feasibleUniverse hsG)
          (hM'.subset_feasibleUniverse he₀M')
          ((mem_rolloutPrefix_iff_idxOf_lt hnd hsG).mp (Finset.mem_filter.mp hsGkt).1).le
      have hcard_le : A₃p.card ≤ Gp.card := by
        have hA₃_le : A₃p.card ≤ (M'.filter (fun x ↦ x.wcp = p.1 ∧ x.slot = p.2)).card :=
          Finset.card_le_card fun x hx ↦ by
            obtain ⟨hxA₃, hxp⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxA₃).1,
              congrArg Prod.fst hxp, congrArg Prod.snd hxp⟩
        have hGp_eq : Gp.card = (G.filter (fun x ↦ x.wcp = p.1 ∧ x.slot = p.2)).card := by
          simp only [Gp, Prod.ext_iff]
        exact hA₃_le.trans ((hM'.wcp_slot_card_le_cap p.1 p.2).trans
          (by rw [hGp_eq, ← hfiltEq]; exact hcap))
      calc ∑ e ∈ A₃p, u e ≤ ∑ _e ∈ A₃p, u e₀ := Finset.sum_le_sum fun e he ↦ he₀max e he
        _ = (A₃p.card : ℝ) * u e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Gp.card : ℝ) * u e₀ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hnonnegM' e₀ he₀M')
        _ = ∑ _s ∈ Gp, u e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ Gp, u s := Finset.sum_le_sum hle_u
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun s hs ↦ hnonnegG s (Finset.mem_filter.mp hs).1
  have hnonneg_union : ∀ x ∈ (A₁ ∪ A₂) ∪ A₃, 0 ≤ u x := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx12 | hx3
    · rcases Finset.mem_union.mp hx12 with hx1 | hx2
      exacts [hnonnegM' x (Finset.mem_filter.mp hx1).1, hnonnegM' x (Finset.mem_filter.mp hx2).1]
    · exact hnonnegM' x (Finset.mem_filter.mp hx3).1
  have hsum_cover := Finset.sum_le_sum_of_subset_of_nonneg hcover fun e he _ ↦ hnonneg_union e he
  have h123 := sum_union_le_add_of_nonneg hnonneg_union
  have h12 := sum_union_le_add_of_nonneg fun x hx ↦
    hnonneg_union x (Finset.mem_union.mpr (Or.inl hx))
  linarith

end GreedyAlgorithms
end GreedyMatching

/-! ### 3. DAMA double auction matching (Section 4.9.1) -/

section DAMAMatching

section DAMADefs
variable {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Total order for DAMA priority: groups candidates by `(wcp, slot)` first, then sorts descending
by consumer `bid`, ascending by provider `ask`, and finally by `sessionTieKey`. -/
def damaLe (bid : C → ℝ) (ask : S → ℝ) (s₁ s₂ : Session C S K T) : Prop :=
  toLex (toLex (s₁.wcp, s₁.slot),
    toLex (OrderDual.toDual (bid s₁.consumer), toLex (ask s₁.provider, sessionTieKey s₁))) ≤
  toLex (toLex (s₂.wcp, s₂.slot),
    toLex (OrderDual.toDual (bid s₂.consumer), toLex (ask s₂.provider, sessionTieKey s₂)))
lemma damaLe_def (bid : C → ℝ) (ask : S → ℝ) (s₁ s₂ : Session C S K T) : damaLe bid ask s₁ s₂ =
    (toLex (toLex (s₁.wcp, s₁.slot),
      toLex (OrderDual.toDual (bid s₁.consumer), toLex (ask s₁.provider, sessionTieKey s₁))) ≤
    toLex (toLex (s₂.wcp, s₂.slot),
      toLex (OrderDual.toDual (bid s₂.consumer), toLex (ask s₂.provider, sessionTieKey s₂)))) :=
  rfl
/-- Transitivity of `damaLe`. -/
instance instIsTransDamaLe (bid : C → ℝ) (ask : S → ℝ) :
    IsTrans (Session C S K T) (damaLe bid ask) where trans _ _ _ h₁ h₂ := le_trans h₁ h₂
/-- Antisymmetry of `damaLe`. -/
instance instAntisymmDamaLe (bid : C → ℝ) (ask : S → ℝ) :
    Std.Antisymm (damaLe (K := K) (T := T) bid ask) where
  antisymm _ _ h₁ h₂ := by
    have h := le_antisymm h₁ h₂
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    exact sessionTieKey_injective h.2.2.2
/-- Totality of `damaLe`. -/
instance instTotalDamaLe (bid : C → ℝ) (ask : S → ℝ) :
    Std.Total (damaLe (K := K) (T := T) bid ask) where total _ _ := le_total _ _

/-- Within the same `(wcp, slot)` pair, `damaLe` orders descending by `bid` then ascending by
`ask`. -/
theorem damaLe_of_same_slot {bid : C → ℝ} {ask : S → ℝ} {s₁ s₂ : Session C S K T}
    (hw : s₁.wcp = s₂.wcp) (ht : s₁.slot = s₂.slot) (h : damaLe bid ask s₁ s₂) :
    bid s₂.consumer ≤ bid s₁.consumer ∧
      (bid s₂.consumer = bid s₁.consumer → ask s₁.provider ≤ ask s₂.provider) := by
  have hinner : toLex (OrderDual.toDual (bid s₁.consumer),
      toLex (ask s₁.provider, sessionTieKey s₁)) ≤
      toLex (OrderDual.toDual (bid s₂.consumer), toLex (ask s₂.provider, sessionTieKey s₂)) := by
    rw [damaLe_def, hw, ht, Prod.Lex.toLex_le_toLex] at h
    rcases h with hlt | ⟨_, hle⟩
    · exact absurd hlt (lt_irrefl _)
    · exact hle
  obtain hlt | ⟨heq, hle'⟩ := Prod.Lex.toLex_le_toLex.mp hinner
  · have hbid : bid s₂.consumer < bid s₁.consumer := hlt
    exact ⟨hbid.le, fun he ↦ absurd he hbid.ne⟩
  · have hbid : bid s₂.consumer = bid s₁.consumer := (OrderDual.toDual.injective heq).symm
    exact ⟨hbid.le, fun _ ↦ (Prod.Lex.toLex_le_toLex'.mp hle').1⟩

lemma damaLe_within_slot_bid_lt {bid : C → ℝ} {ask : S → ℝ} {s₁ s₂ : Session C S K T}
    (hw : s₁.wcp = s₂.wcp) (ht : s₁.slot = s₂.slot) (hbid : bid s₂.consumer < bid s₁.consumer) :
    damaLe bid ask s₁ s₂ := by
  rw [damaLe_def, hw, ht, Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, Prod.Lex.toLex_le_toLex.mpr (Or.inl hbid)⟩

lemma damaLe_of_wcp_slot_lt {bid : C → ℝ} {ask : S → ℝ} {s₁ s₂ : Session C S K T}
    (hkt : toLex (s₁.wcp, s₁.slot) < toLex (s₂.wcp, s₂.slot)) : damaLe bid ask s₁ s₂ := by
  rw [damaLe_def, Prod.Lex.toLex_le_toLex]; exact Or.inl hkt

end DAMADefs

section DAMAUniverseDefs
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]

/-- Individually rational (`ask ≤ bid`) subset of `feasibleUniverse inst` for DAMA. -/
noncomputable def damaUniverse (inst : TradingInstance C S K T) (bid : C → ℝ) (ask : S → ℝ) :
    Finset (Session C S K T) := by
  classical exact (feasibleUniverse inst).filter fun s ↦ ask s.provider ≤ bid s.consumer
lemma damaUniverse_def (inst : TradingInstance C S K T) (bid : C → ℝ) (ask : S → ℝ) :
    damaUniverse inst bid ask = by
      classical exact (feasibleUniverse inst).filter fun s ↦ ask s.provider ≤ bid s.consumer := rfl
@[simp, grind =] lemma mem_damaUniverse_iff (inst : TradingInstance C S K T)
    (bid : C → ℝ) (ask : S → ℝ) (s : Session C S K T) :
    s ∈ damaUniverse inst bid ask ↔
      s ∈ feasibleUniverse inst ∧ ask s.provider ≤ bid s.consumer := by
  classical simp [damaUniverse_def]

end DAMAUniverseDefs

section DAMAAlgorithms
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]
  [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Profitable feasible candidates sorted by `damaLe bid ask`. -/
noncomputable def damaOrder (inst : TradingInstance C S K T) (bid : C → ℝ) (ask : S → ℝ) :
    List (Session C S K T) := by
  classical exact (damaUniverse inst bid ask).sort (damaLe bid ask)
lemma damaOrder_def (inst : TradingInstance C S K T) (bid : C → ℝ) (ask : S → ℝ) :
    damaOrder inst bid ask = by
      classical exact (damaUniverse inst bid ask).sort (damaLe bid ask) := rfl
@[simp, grind =] lemma mem_damaOrder_iff (inst : TradingInstance C S K T)
    (bid : C → ℝ) (ask : S → ℝ) (s : Session C S K T) :
    s ∈ damaOrder inst bid ask ↔ s ∈ feasibleUniverse inst ∧ ask s.provider ≤ bid s.consumer := by
  classical simp [damaOrder_def]
lemma damaOrder_nodup (inst : TradingInstance C S K T) (bid : C → ℝ) (ask : S → ℝ) :
    (damaOrder inst bid ask).Nodup := by classical simp [damaOrder_def]
lemma damaOrder_pairwise (inst : TradingInstance C S K T) (bid : C → ℝ) (ask : S → ℝ) :
    (damaOrder inst bid ask).Pairwise (damaLe bid ask) := by classical simp [damaOrder_def]

/-- Double Auction Matching Algorithm (DAMA): filters `feasibleUniverse inst` to profitable
sessions (`ask ≤ bid`), sorts by `(wcp, slot)` then descending by `bid` and ascending by `ask`,
and runs `sequentialRollout`. -/
noncomputable def damaMatch (inst : TradingInstance C S K T) (bid : C → ℝ) (ask : S → ℝ) :
    Finset (Session C S K T) := sequentialRollout inst (damaOrder inst bid ask)
lemma damaMatch_def (inst : TradingInstance C S K T) (bid : C → ℝ) (ask : S → ℝ) :
    damaMatch inst bid ask = sequentialRollout inst (damaOrder inst bid ask) := rfl

/-- `damaMatch` always produces a combinatorially feasible session set. -/
theorem damaMatch_isSessionSetFeasible (inst : TradingInstance C S K T)
    (bid : C → ℝ) (ask : S → ℝ) : IsSessionSetFeasible inst (damaMatch inst bid ask) :=
  sequentialRollout_isSessionSetFeasible inst (damaOrder inst bid ask)

/-- `damaMatch` always induces an MILP-feasible binary assignment. -/
theorem damaMatch_isMilpFeasible (inst : TradingInstance C S K T) (bid : C → ℝ) (ask : S → ℝ) :
    IsMilpFeasible inst (sessionIndicator (damaMatch inst bid ask)) :=
  sequentialRollout_isMilpFeasible inst (damaOrder inst bid ask)

/-- Individual rationality of `damaMatch`: every matched session satisfies `ask ≤ bid`. -/
theorem damaMatch_individuallyRational (inst : TradingInstance C S K T)
    (bid : C → ℝ) (ask : S → ℝ) :
    ∀ s ∈ damaMatch inst bid ask, ask s.provider ≤ bid s.consumer := fun s hs ↦
  ((mem_damaOrder_iff inst bid ask s).mp (mem_of_mem_sequentialRollout hs)).2

/-- Maximal profitability of `damaMatch`: no unselected feasible session with `ask ≤ bid` can be
inserted while preserving `IsSessionSetFeasible`. -/
theorem damaMatch_maximal_profitable (inst : TradingInstance C S K T)
    (bid : C → ℝ) (ask : S → ℝ) :
    ∀ s ∈ feasibleUniverse inst, ask s.provider ≤ bid s.consumer →
      s ∉ damaMatch inst bid ask →
      ¬ IsSessionSetFeasible inst (insert s (damaMatch inst bid ask)) :=
  fun s hsU hprof hsNot ↦ sequentialRollout_not_insert_feasible_of_mem
    ((mem_damaOrder_iff inst bid ask s).mpr ⟨hsU, hprof⟩) hsNot

/-- Per-`(k, t)` clearing soundness for `damaMatch`: any profitable feasible session `s` omitted by
`damaMatch` was blocked either by a higher-priority matched session on `s.consumer` or
`s.provider`, or by full `(s.wcp, s.slot)` capacity filled entirely by sessions in the same
`(s.wcp, s.slot)` having `bid ≥ bid s.consumer` (and `ask ≤ ask s.provider` on bid ties). -/
theorem damaMatch_slot_unmatched_reason (inst : TradingInstance C S K T)
    (bid : C → ℝ) (ask : S → ℝ) {s : Session C S K T} (hsU : s ∈ feasibleUniverse inst)
    (hprof : ask s.provider ≤ bid s.consumer) (hsNot : s ∉ damaMatch inst bid ask) :
    (∃ m ∈ damaMatch inst bid ask,
        (m.consumer = s.consumer ∨ m.provider = s.provider) ∧ damaLe bid ask m s) ∨
      (rolloutSlotUsage (damaMatch inst bid ask) s.wcp s.slot = inst.cap s.wcp s.slot ∧
        ∀ m ∈ damaMatch inst bid ask, m.wcp = s.wcp → m.slot = s.slot →
          bid s.consumer ≤ bid m.consumer ∧
            (bid s.consumer = bid m.consumer → ask m.provider ≤ ask s.provider)) := by
  let L := damaOrder inst bid ask
  have hsL : s ∈ L := (mem_damaOrder_iff inst bid ask s).mpr ⟨hsU, hprof⟩
  have hk : L.idxOf s < L.length := List.idxOf_lt_length_of_mem hsL
  let pre := rolloutPrefix inst L (L.idxOf s)
  have hpreSub : pre ⊆ damaMatch inst bid ask :=
    rolloutPrefix_subset_sequentialRollout inst L (L.idxOf s)
  have hpri : ∀ m ∈ pre, damaLe bid ask m s := fun m hm ↦ by
    have hmL : m ∈ L := mem_of_mem_sequentialRollout (hpreSub hm)
    have hlt := (mem_rolloutPrefix_iff_idxOf_lt (damaOrder_nodup inst bid ask) (hpreSub hm)).mp hm
    have hrel := (List.pairwise_iff_getElem.mp (damaOrder_pairwise inst bid ask))
      (L.idxOf m) (L.idxOf s) (List.idxOf_lt_length_of_mem hmL) hk hlt
    rwa [List.getElem_idxOf (List.idxOf_lt_length_of_mem hmL), List.getElem_idxOf hk] at hrel
  have hsNot' : L[L.idxOf s] ∉ sequentialRollout inst L := by
    rw [List.getElem_idxOf hk]; exact hsNot
  have hfalse := canInsertSession_eq_false_of_notMem_rollout hk hsNot'
  rw [List.getElem_idxOf hk] at hfalse
  rcases (canInsertSession_eq_false_iff inst pre s).mp hfalse with hnotU | hC | hP | hCap
  · exact absurd hsU hnotU
  · obtain ⟨m, hm, hmc⟩ := hC
    exact Or.inl ⟨m, hpreSub hm, Or.inl hmc, hpri m hm⟩
  · obtain ⟨m, hm, hmp⟩ := hP
    exact Or.inl ⟨m, hpreSub hm, Or.inr hmp, hpri m hm⟩
  · refine Or.inr ⟨?_, fun m hmM hmw hms ↦ ?_⟩
    · exact le_antisymm ((damaMatch_isSessionSetFeasible inst bid ask).wcp_slot_card_le_cap
        s.wcp s.slot) (hCap.trans (rolloutSlotUsage_mono hpreSub s.wcp s.slot))
    · have hfiltEq : pre.filter (fun x ↦ x.wcp = s.wcp ∧ x.slot = s.slot) =
          (damaMatch inst bid ask).filter (fun x ↦ x.wcp = s.wcp ∧ x.slot = s.slot) := by
        refine Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hpreSub) ?_
        have hle := (damaMatch_isSessionSetFeasible inst bid ask).wcp_slot_card_le_cap s.wcp s.slot
        rw [rolloutSlotUsage_def] at hCap
        exact hle.trans hCap
      have hmFilt : m ∈ (damaMatch inst bid ask).filter (fun x ↦ x.wcp = s.wcp ∧ x.slot = s.slot) :=
        Finset.mem_filter.mpr ⟨hmM, hmw, hms⟩
      rw [← hfiltEq, Finset.mem_filter] at hmFilt
      exact damaLe_of_same_slot hmw hms (hpri m hmFilt.1)

end DAMAAlgorithms
end DAMAMatching

/-! ### 4. BMNN bichromatic mutual nearest neighbor matching (Section 4.9.2) -/

section BMNNMatching

section BMNNDefs
variable {C S K : Type*} {T : ℕ}

/-- Combined consumer + provider travel distance to the candidate WCP. -/
noncomputable def bmnnDistance (inst : TradingInstance C S K T) (s : Session C S K T) : ℝ :=
  inst.distC s.consumer s.wcp + inst.distS s.provider s.wcp
lemma bmnnDistance_def (inst : TradingInstance C S K T) (s : Session C S K T) :
    bmnnDistance inst s = inst.distC s.consumer s.wcp + inst.distS s.provider s.wcp := rfl

end BMNNDefs

section BMNNOrder
variable {C S K : Type*} {T : ℕ} [LinearOrder C] [LinearOrder S] [LinearOrder K]

/-- Total order refining `bmnnDistance` via deterministic lexicographic tie-breaking. -/
def bmnnLe (inst : TradingInstance C S K T) (s₁ s₂ : Session C S K T) : Prop :=
  toLex (bmnnDistance inst s₁, sessionTieKey s₁) ≤ toLex (bmnnDistance inst s₂, sessionTieKey s₂)
lemma bmnnLe_def (inst : TradingInstance C S K T) (s₁ s₂ : Session C S K T) :
    bmnnLe inst s₁ s₂ = (toLex (bmnnDistance inst s₁, sessionTieKey s₁) ≤
      toLex (bmnnDistance inst s₂, sessionTieKey s₂)) := rfl
/-- Transitivity of `bmnnLe`. -/
instance instIsTransBmnnLe (inst : TradingInstance C S K T) :
    IsTrans (Session C S K T) (bmnnLe inst) where trans _ _ _ h₁ h₂ := le_trans h₁ h₂
/-- Antisymmetry of `bmnnLe`. -/
instance instAntisymmBmnnLe (inst : TradingInstance C S K T) :
    Std.Antisymm (bmnnLe inst) where
  antisymm _ _ h₁ h₂ := by
    have h := le_antisymm h₁ h₂
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h; exact sessionTieKey_injective h.2
/-- Totality of `bmnnLe`. -/
instance instTotalBmnnLe (inst : TradingInstance C S K T) :
    Std.Total (bmnnLe inst) where total _ _ := le_total _ _
lemma bmnnLe_refl (inst : TradingInstance C S K T) (s : Session C S K T) :
    bmnnLe inst s s := le_rfl
lemma bmnnDistance_le_of_bmnnLe {inst : TradingInstance C S K T} {s₁ s₂ : Session C S K T}
    (h : bmnnLe inst s₁ s₂) : bmnnDistance inst s₁ ≤ bmnnDistance inst s₂ :=
  (Prod.Lex.toLex_le_toLex'.mp h).1
lemma bmnnLe_of_bmnnDistance_lt {inst : TradingInstance C S K T} {s₁ s₂ : Session C S K T}
    (hlt : bmnnDistance inst s₁ < bmnnDistance inst s₂) : bmnnLe inst s₁ s₂ :=
  Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)

/-- Bichromatic mutual nearest neighbor predicate inside candidate set `rem`: `s ∈ rem` is
minimal under `bmnnLe inst` among both same-consumer and same-provider sessions in `rem`. -/
def IsMutualNearestNeighbor (inst : TradingInstance C S K T)
    (rem : Finset (Session C S K T)) (s : Session C S K T) : Prop :=
  s ∈ rem ∧ (∀ s' ∈ rem, s'.consumer = s.consumer → bmnnLe inst s s') ∧
    (∀ s' ∈ rem, s'.provider = s.provider → bmnnLe inst s s')
lemma isMutualNearestNeighbor_def (inst : TradingInstance C S K T)
    (rem : Finset (Session C S K T)) (s : Session C S K T) :
    IsMutualNearestNeighbor inst rem s = (s ∈ rem ∧
      (∀ s' ∈ rem, s'.consumer = s.consumer → bmnnLe inst s s') ∧
      (∀ s' ∈ rem, s'.provider = s.provider → bmnnLe inst s s')) := rfl
@[simp, grind =] lemma isMutualNearestNeighbor_iff (inst : TradingInstance C S K T)
    (rem : Finset (Session C S K T)) (s : Session C S K T) :
    IsMutualNearestNeighbor inst rem s ↔ s ∈ rem ∧
      (∀ s' ∈ rem, s'.consumer = s.consumer → bmnnLe inst s s') ∧
      (∀ s' ∈ rem, s'.provider = s.provider → bmnnLe inst s s') := Iff.rfl

/-- Every nonempty finite set `rem` contains a mutual nearest neighbor, attained by the global
`bmnnLe` minimum of `rem`. -/
theorem exists_isMutualNearestNeighbor_of_nonempty (inst : TradingInstance C S K T)
    {rem : Finset (Session C S K T)} (hne : rem.Nonempty) :
    ∃ s ∈ rem, IsMutualNearestNeighbor inst rem s := by
  classical
  let l := rem.sort (bmnnLe inst)
  have hlne : l ≠ [] := List.ne_nil_of_length_pos
    (by rw [Finset.length_sort]; exact Finset.card_pos.mpr hne)
  let s := l.head hlne
  have hsRem : s ∈ rem := (Finset.mem_sort (bmnnLe inst)).mp (List.head_mem hlne)
  have hmin : ∀ s' ∈ rem, bmnnLe inst s s' := fun s' hs' ↦ by
    have hs'L : s' ∈ l := (Finset.mem_sort (bmnnLe inst)).mpr hs'
    have hpw : l.Pairwise (bmnnLe inst) := Finset.pairwise_sort rem (bmnnLe inst)
    cases hle : l with
    | nil => exact absurd hle hlne
    | cons h tl =>
      rw [hle] at hpw hs'L; have hsh : s = h := by simp [s, hle];
      rw [hsh]; rcases List.mem_cons.mp hs'L with rfl | htl
      exacts [bmnnLe_refl inst _, (List.pairwise_cons.mp hpw).1 s' htl]
  exact ⟨s, hsRem, hsRem, fun s' hs' _ ↦ hmin s' hs', fun s' hs' _ ↦ hmin s' hs'⟩

/-- Selects the minimum mutual nearest neighbor in a nonempty `rem` under `bmnnLe`. -/
noncomputable def bmnnPickNonempty (inst : TradingInstance C S K T)
    (rem : Finset (Session C S K T)) (hne : rem.Nonempty) : Session C S K T := by
  classical
  have hmnn : (rem.filter (fun s ↦ IsMutualNearestNeighbor inst rem s)).Nonempty := by
    obtain ⟨s, hs, hsMnn⟩ := exists_isMutualNearestNeighbor_of_nonempty inst hne
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hsMnn⟩⟩
  have hlne : ((rem.filter (fun s ↦ IsMutualNearestNeighbor inst rem s)).sort
      (bmnnLe inst)) ≠ [] :=
    List.ne_nil_of_length_pos (by rw [Finset.length_sort]; exact Finset.card_pos.mpr hmnn)
  exact ((rem.filter (fun s ↦ IsMutualNearestNeighbor inst rem s)).sort
    (bmnnLe inst)).head hlne

lemma bmnnPickNonempty_isMutualNearestNeighbor (inst : TradingInstance C S K T)
    (rem : Finset (Session C S K T)) (hne : rem.Nonempty) :
    IsMutualNearestNeighbor inst rem (bmnnPickNonempty inst rem hne) := by
  classical
  rw [bmnnPickNonempty]
  exact (Finset.mem_filter.mp ((Finset.mem_sort (bmnnLe inst)).mp (List.head_mem _))).2

private lemma bmnnPickNonempty_eq_of_unique {inst : TradingInstance C S K T}
    {rem : Finset (Session C S K T)} (hne : rem.Nonempty) {s : Session C S K T}
    (honly : ∀ x ∈ rem, IsMutualNearestNeighbor inst rem x → x = s) :
    bmnnPickNonempty inst rem hne = s :=
  have hmnn := bmnnPickNonempty_isMutualNearestNeighbor inst rem hne
  honly _ hmnn.1 hmnn

end BMNNOrder

section BMNNAlgorithms
variable {C S K : Type*} {T : ℕ} [Fintype C] [Fintype S] [Fintype K]
  [LinearOrder C] [LinearOrder S] [LinearOrder K]

private lemma bmnnStep_decreasing (inst : TradingInstance C S K T)
    (M rem : Finset (Session C S K T)) (hne : rem.Nonempty) :
    (rem.filter fun t ↦
      canInsertSession inst (insert (bmnnPickNonempty inst rem hne) M) t = true).card <
      rem.card := by
  let s := bmnnPickNonempty inst rem hne
  have hs : s ∈ rem := (bmnnPickNonempty_isMutualNearestNeighbor inst rem hne).1
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro heq
  have hmem : s ∈ rem.filter fun t ↦ canInsertSession inst (insert s M) t = true := heq.symm ▸ hs
  exact ((canInsertSession_eq_true_iff inst (insert s M) s).mp
    (Finset.mem_filter.mp hmem).2).2.1 s (Finset.mem_insert_self s M) rfl

/-- Well-founded BMNN matching loop on remaining compatible candidates `rem`. -/
noncomputable def bmnnStep (inst : TradingInstance C S K T)
    (M rem : Finset (Session C S K T)) : Finset (Session C S K T) :=
  if h : rem.Nonempty then
    let s := bmnnPickNonempty inst rem h
    bmnnStep inst (insert s M) (rem.filter fun t ↦ canInsertSession inst (insert s M) t = true)
  else M
termination_by rem.card
decreasing_by exact bmnnStep_decreasing inst M rem h

lemma bmnnStep_empty (inst : TradingInstance C S K T) (M : Finset (Session C S K T)) :
    bmnnStep inst M ∅ = M := by
  rw [bmnnStep]; split_ifs with h; exacts [absurd h Finset.not_nonempty_empty, rfl]

lemma bmnnStep_of_nonempty {inst : TradingInstance C S K T}
    {M rem : Finset (Session C S K T)} (h : rem.Nonempty) :
    bmnnStep inst M rem =
      let s := bmnnPickNonempty inst rem h
      bmnnStep inst (insert s M)
        (rem.filter fun t ↦ canInsertSession inst (insert s M) t = true) := by
  rw [bmnnStep]; split_ifs; rfl

/-- Bichromatic Mutual Nearest Neighbor (BMNN) matching: iteratively selects the minimum mutual
nearest neighbor under `bmnnLe` and filters remaining compatible candidates. -/
noncomputable def bmnnMatch (inst : TradingInstance C S K T) : Finset (Session C S K T) :=
  bmnnStep inst ∅ ((feasibleUniverse inst).filter fun s ↦ canInsertSession inst ∅ s = true)
lemma bmnnMatch_def (inst : TradingInstance C S K T) : bmnnMatch inst =
    bmnnStep inst ∅ ((feasibleUniverse inst).filter fun s ↦ canInsertSession inst ∅ s = true) :=
  rfl

private lemma bmnnStep_invariant (inst : TradingInstance C S K T) :
    ∀ n : ℕ, ∀ M rem : Finset (Session C S K T), rem.card = n →
      IsSessionSetFeasible inst M → (∀ t ∈ rem, canInsertSession inst M t = true) →
      (∀ t ∈ feasibleUniverse inst, canInsertSession inst M t = true → t ∈ rem) →
      IsMaximalFeasible inst (bmnnStep inst M rem) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M rem hcard hM hremSub hremSup
    by_cases hne : rem.Nonempty
    · rw [bmnnStep_of_nonempty hne]
      let s := bmnnPickNonempty inst rem hne; let M' := insert s M
      let rem' := rem.filter fun t ↦ canInsertSession inst M' t = true
      have hM' : IsSessionSetFeasible inst M' := insert_isSessionSetFeasible_of_canInsertSession hM
        (hremSub s (bmnnPickNonempty_isMutualNearestNeighbor inst rem hne).1)
      refine ih rem'.card (hcard ▸ bmnnStep_decreasing inst M rem hne) M' rem' rfl hM'
        (fun t ht ↦ (Finset.mem_filter.mp ht).2) fun t htU hcanT ↦ ?_
      exact Finset.mem_filter.mpr ⟨hremSup t htU
        (canInsertSession_of_subset (Finset.subset_insert s M) hcanT), hcanT⟩
    · have hremEmpty : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hremEmpty, bmnnStep_empty]; refine ⟨hM, fun s hsU hsNot hins ↦ ?_⟩
      have hsRem := hremSup s hsU
        ((insert_isSessionSetFeasible_iff_canInsertSession hM hsNot).mp hins)
      rw [hremEmpty] at hsRem; simp at hsRem

/-- `bmnnMatch` always produces a maximal feasible session set. -/
theorem bmnnMatch_isMaximalFeasible (inst : TradingInstance C S K T) :
    IsMaximalFeasible inst (bmnnMatch inst) := by
  rw [bmnnMatch_def]
  exact bmnnStep_invariant inst _ ∅ _ rfl (IsSessionSetFeasible.empty inst)
    (fun _ ht ↦ (Finset.mem_filter.mp ht).2) fun t htU hcan ↦ Finset.mem_filter.mpr ⟨htU, hcan⟩

/-- `bmnnMatch` always produces a combinatorially feasible session set. -/
theorem bmnnMatch_isSessionSetFeasible (inst : TradingInstance C S K T) :
    IsSessionSetFeasible inst (bmnnMatch inst) := (bmnnMatch_isMaximalFeasible inst).1

/-- `bmnnMatch` always induces an MILP-feasible binary assignment. -/
theorem bmnnMatch_isMilpFeasible (inst : TradingInstance C S K T) :
    IsMilpFeasible inst (sessionIndicator (bmnnMatch inst)) :=
  (isMilpFeasible_sessionIndicator_iff inst _).mpr (bmnnMatch_isSessionSetFeasible inst)

end BMNNAlgorithms

section BMNNCounterexample

/-- Sharpness counterexample: on an explicit `Fin 2 × Fin 2` equal-distance bipartite 4-cycle
with `feasibleUniverse inst` of cardinality `4`, inconsistent per-consumer and per-provider
nearest-neighbor tie-breaking yields zero mutual nearest neighbors. -/
theorem exists_fin2_bmnn_cycle_no_mutual_nn :
    ∃ (inst : TradingInstance (Fin 2) (Fin 2) (Fin 1) 1)
      (rem : Finset (Session (Fin 2) (Fin 2) (Fin 1) 1))
      (cPick pPick : Fin 2 → Session (Fin 2) (Fin 2) (Fin 1) 1),
      rem = feasibleUniverse inst ∧ rem.card = 4 ∧
      (∀ i : Fin 2, cPick i ∈ rem ∧ (cPick i).consumer = i ∧
        ∀ s' ∈ rem, s'.consumer = i → bmnnDistance inst (cPick i) ≤ bmnnDistance inst s') ∧
      (∀ j : Fin 2, pPick j ∈ rem ∧ (pPick j).provider = j ∧
        ∀ s' ∈ rem, s'.provider = j → bmnnDistance inst (pPick j) ≤ bmnnDistance inst s') ∧
      ¬ ∃ s ∈ rem, cPick s.consumer = s ∧ pPick s.provider = s := by
  let inst : TradingInstance (Fin 2) (Fin 2) (Fin 1) 1 :=
    { distC := fun _ _ ↦ 1, distS := fun _ _ ↦ 1, arrC := fun _ _ ↦ 1 / 2,
      arrS := fun _ _ ↦ 1 / 2, waitC := fun _ ↦ 1 / 2, waitS := fun _ ↦ 1 / 2,
      demandC := fun _ ↦ 10, supplyS := fun _ ↦ 10, chargeSpeed := fun _ ↦ 10,
      cap := fun _ _ ↦ 2, slotDur := 1, distMaxC := 10, distMaxS := 10,
      rawScoreC := fun _ _ ↦ 0, rawScoreS := fun _ _ ↦ 0, distNorm := 1, waitNorm := 1,
      weightDist := 1 / 2, weightWait := 1 / 2 }
  let cPick : Fin 2 → Session (Fin 2) (Fin 2) (Fin 1) 1 :=
    fun i ↦ if i = 0 then ⟨0, 0, 0, 0⟩ else ⟨1, 1, 0, 0⟩
  let pPick : Fin 2 → Session (Fin 2) (Fin 2) (Fin 1) 1 :=
    fun j ↦ if j = 0 then ⟨1, 0, 0, 0⟩ else ⟨0, 1, 0, 0⟩
  have hUniv : feasibleUniverse inst = Finset.univ := by
    ext s; simp only [Finset.mem_univ, iff_true, mem_feasibleUniverse_iff_bounds, inst,
      TradingInstance.slotIndC_eq_one_iff, TradingInstance.slotIndS_eq_one_iff]
    have ht : s.slot = 0 := Fin.eq_zero s.slot
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> · rw [ht]; norm_num
  have hdist : ∀ s : Session (Fin 2) (Fin 2) (Fin 1) 1, bmnnDistance inst s = 2 := fun s ↦ by
    rw [bmnnDistance_def]; norm_num [inst]
  refine ⟨inst, feasibleUniverse inst, cPick, pPick, rfl, by rw [hUniv]; decide, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;>
    · refine ⟨hUniv ▸ Finset.mem_univ _, rfl, fun s' _ _ ↦ by rw [hdist, hdist]⟩
  · intro j; fin_cases j <;>
    · refine ⟨hUniv ▸ Finset.mem_univ _, rfl, fun s' _ _ ↦ by rw [hdist, hdist]⟩
  · rintro ⟨s, _, hc, hp⟩; rcases s with ⟨i, j, k, t⟩
    fin_cases i <;> fin_cases j <;> simp [cPick, pPick] at hc hp

end BMNNCounterexample
end BMNNMatching

/-! ### 5. Non-vacuity concrete witness -/

section Witness

/-- Concrete `Fin 2 × Fin 2 × Fin 1` single-slot instance separating `greedyMatch`, `damaMatch`,
and `bmnnMatch`, where `greedyMatch` is strictly suboptimal relative to `bmnnMatch` while
satisfying the `1 / 3` utility approximation bound. -/
noncomputable def baselinesExampleInstance : TradingInstance (Fin 2) (Fin 2) (Fin 1) 1 where
  distC i _ := if i = 0 then 1 else 2; distS j _ := if j = 0 then 3 else 1
  arrC i _ := if i = 0 then 0 else 1 / 2; arrS j _ := if j = 0 then 1 / 2 else 0
  waitC _ := 1 / 2; waitS _ := 1 / 2
  demandC i := if i = 0 then 20 else 10; supplyS j := if j = 0 then 20 else 10
  chargeSpeed _ := 20; cap _ _ := 2; slotDur := 1; distMaxC := 10; distMaxS := 10
  rawScoreC _ _ := 0; rawScoreS _ _ := 0; distNorm := 12; waitNorm := 1
  weightDist := 1 / 2; weightWait := 1 / 2

@[simp] lemma baselinesExampleInstance_cap (k t : Fin 1) :
    baselinesExampleInstance.cap k t = 2 := rfl

lemma baselinesExampleInstance_maxTransfer (i j : Fin 2) (k : Fin 1) :
    baselinesExampleInstance.maxTransfer i j k =
      min (if i = 0 then (20 : ℝ) else 10) (min (if j = 0 then 20 else 10) 20) := by
  simp [TradingInstance.maxTransfer_def, transferCap_def, baselinesExampleInstance]

lemma baselinesExampleInstance_pairSuit (i j : Fin 2) (k : Fin 1) :
    baselinesExampleInstance.pairSuit i j k = 1 / 2 := by
  rw [TradingInstance.pairSuit_def, pairSuitability_eq_mean]
  simp [baselinesExampleInstance, suitabilityProb_zero]

lemma baselinesExampleInstance_sessionMobilityCost (i j : Fin 2) (k : Fin 1) :
    baselinesExampleInstance.sessionMobilityCost i j k =
      (1 / 2) * (((if i = 0 then (1 : ℝ) else 2) + (if j = 0 then 3 else 1)) / 12) +
        (1 / 2) * |(if i = 0 then (0 : ℝ) else 1 / 2) - (if j = 0 then 1 / 2 else 0)| := by
  simp [TradingInstance.sessionMobilityCost_def, baselinesExampleInstance]

/-- All candidate sessions in `baselinesExampleInstance` belong to `feasibleUniverse`. -/
theorem baselinesExampleInstance_feasibleUniverse :
    feasibleUniverse baselinesExampleInstance = Finset.univ := by
  ext s; simp only [Finset.mem_univ, iff_true, mem_feasibleUniverse_iff_bounds,
    TradingInstance.slotIndC_eq_one_iff, TradingInstance.slotIndS_eq_one_iff]
  rcases s with ⟨i, j, k, t⟩
  obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : t = 0 := Fin.eq_zero t
  fin_cases i <;> fin_cases j <;>
  · dsimp only [baselinesExampleInstance]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num

private lemma canInsert_empty_example (s : Session (Fin 2) (Fin 2) (Fin 1) 1) :
    canInsertSession baselinesExampleInstance ∅ s = true := by
  rw [canInsertSession_eq_true_iff, baselinesExampleInstance_feasibleUniverse]
  refine ⟨Finset.mem_univ _, fun _ hm ↦ absurd hm (Finset.notMem_empty _),
    fun _ hm ↦ absurd hm (Finset.notMem_empty _), by simp⟩

private lemma canInsert_pair_example {s m : Session (Fin 2) (Fin 2) (Fin 1) 1}
    (hc : m.consumer ≠ s.consumer) (hp : m.provider ≠ s.provider) :
    canInsertSession baselinesExampleInstance {m} s = true := by
  rw [canInsertSession_eq_true_iff, baselinesExampleInstance_feasibleUniverse]
  refine ⟨Finset.mem_univ _, fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ hc,
    fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ hp, ?_⟩
  rw [rolloutSlotUsage_def, Finset.filter_singleton]; split_ifs <;> simp

/-- Non-vacuity witness jointly verifying exact evaluations of `greedyMatch`, `damaMatch`, and
`bmnnMatch`, feasibility, maximality, individual rationality, strict greedy suboptimality,
exact `1 / 3` utility bound, and `bestOfRollouts` feasibility on `baselinesExampleInstance`. -/
theorem baselinesExample_witness :
    let inst := baselinesExampleInstance
    let s00 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨0, 0, 0, 0⟩
    let s01 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨0, 1, 0, 0⟩
    let s10 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨1, 0, 0, 0⟩
    let s11 : Session (Fin 2) (Fin 2) (Fin 1) 1 := ⟨1, 1, 0, 0⟩
    let bid : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 5
    let ask : Fin 2 → ℝ := fun j ↦ if j = 0 then 4 else 12
    greedyMatch inst 1 2 24 = {s00, s11} ∧ damaMatch inst bid ask = {s00} ∧
      bmnnMatch inst = {s01, s10} ∧ IsMaximalFeasible inst (greedyMatch inst 1 2 24) ∧
      IsMaximalFeasible inst (bmnnMatch inst) ∧
      IsSessionSetFeasible inst (damaMatch inst bid ask) ∧
      (∀ s ∈ damaMatch inst bid ask, ask s.provider ≤ bid s.consumer) ∧
      (∑ s ∈ greedyMatch inst 1 2 24, greedyUtility inst 1 2 24 s = 13) ∧
      (∑ s ∈ bmnnMatch inst, greedyUtility inst 1 2 24 s = 15) ∧
      (∑ s ∈ bmnnMatch inst, greedyUtility inst 1 2 24 s ≤
        3 * ∑ s ∈ greedyMatch inst 1 2 24, greedyUtility inst 1 2 24 s) ∧
      IsSessionSetFeasible inst (bestOfRollouts Finset.card
        [greedyMatch inst 1 2 24, damaMatch inst bid ask, bmnnMatch inst]) := by
  intro inst s00 s01 s10 s11 bid ask
  have hu : greedyUtility inst 1 2 24 s00 = 11 ∧ greedyUtility inst 1 2 24 s01 = 9 ∧
      greedyUtility inst 1 2 24 s10 = 6 ∧ greedyUtility inst 1 2 24 s11 = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [greedyUtility_def, TradingInstance.maxTransfer_def, transferCap_def,
        TradingInstance.pairSuit_def, pairSuitability_eq_mean,
        TradingInstance.sessionMobilityCost_def]
      simp [inst, baselinesExampleInstance, suitabilityProb_zero, s00, s01, s10, s11]; norm_num
  have hd : bmnnDistance inst s00 = 4 ∧ bmnnDistance inst s01 = 2 ∧
      bmnnDistance inst s10 = 5 ∧ bmnnDistance inst s11 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [bmnnDistance_def]; norm_num [inst, baselinesExampleInstance, s00, s01, s10, s11]
  have hUniv := baselinesExampleInstance_feasibleUniverse
  have hGreedyOrder : greedyOrder inst 1 2 24 = [s00, s01, s10, s11] := by
    classical
    rw [greedyOrder_def, show feasibleUniverse inst = ([s00, s01, s10, s11] : List _).toFinset from
      by rw [hUniv]; decide, List.toFinset_sort (greedyLe inst 1 2 24) (by decide)]
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
      List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩ <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact greedyLe_of_greedyUtility_lt (by linarith)
  have hGreedy : greedyMatch inst 1 2 24 = {s00, s11} := by
    have hc1 := canInsert_empty_example s00
    have hc2 : canInsertSession inst {s00} s01 = false := by
      rw [canInsertSession_eq_false_iff]; exact Or.inr (Or.inl ⟨s00, by simp, rfl⟩)
    have hc3 : canInsertSession inst {s00} s10 = false := by
      rw [canInsertSession_eq_false_iff]; exact Or.inr (Or.inr (Or.inl ⟨s00, by simp, rfl⟩))
    have hc4 := canInsert_pair_example (m := s00) (s := s11) (by decide) (by decide)
    rw [greedyMatch_def, hGreedyOrder, sequentialRollout_def, List.foldl_cons,
      ite_eq_left_iff.mpr (fun h ↦ absurd hc1 h), show insert s00 ∅ = {s00} from rfl,
      List.foldl_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hc2])), List.foldl_cons,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hc3])), List.foldl_cons,
      ite_eq_left_iff.mpr (fun h ↦ absurd hc4 h), List.foldl_nil, Finset.pair_comm]
  have hDamaOrder : damaOrder inst bid ask = [s00, s10] := by
    classical
    rw [damaOrder_def]
    have hto : ([s00, s10] : List _).toFinset = damaUniverse inst bid ask := by
      ext s; rw [mem_damaUniverse_iff, hUniv]; simp only [List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false, Finset.mem_univ, true_and]
      rcases s with ⟨i, j, k, t⟩
      obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : t = 0 := Fin.eq_zero t
      fin_cases i <;> fin_cases j <;> simp [s00, s10, bid, ask] <;> norm_num
    rw [← hto, List.toFinset_sort (damaLe bid ask) (by decide)]
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hx]
    exact damaLe_within_slot_bid_lt rfl rfl (by simp [bid, s00, s10]; norm_num)
  have hDama : damaMatch inst bid ask = {s00} := by
    have hc1 := canInsert_empty_example s00
    have hc2 : canInsertSession inst {s00} s10 = false := by
      rw [canInsertSession_eq_false_iff]; exact Or.inr (Or.inr (Or.inl ⟨s00, by simp, rfl⟩))
    rw [damaMatch_def, hDamaOrder, sequentialRollout_def, List.foldl_cons,
      ite_eq_left_iff.mpr (fun h ↦ absurd hc1 h), show insert s00 ∅ = {s00} from rfl,
      List.foldl_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hc2])), List.foldl_nil]
  have hBmnn : bmnnMatch inst = {s01, s10} := by
    have hrem0 : ((feasibleUniverse inst).filter fun s ↦ canInsertSession inst ∅ s = true) =
        {s00, s01, s10, s11} := by
      ext s; simp only [Finset.mem_filter]; rw [canInsert_empty_example, hUniv]
      simp only [Finset.mem_univ, and_self, true_iff]
      rcases s with ⟨i, j, k, t⟩
      obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : t = 0 := Fin.eq_zero t
      fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11]
    have hne0 : ({s00, s01, s10, s11} : Finset (Session (Fin 2) (Fin 2) (Fin 1) 1)).Nonempty :=
      ⟨s00, by simp⟩
    have hunique0 : ∀ x ∈ ({s00, s01, s10, s11} : Finset (Session (Fin 2) (Fin 2) (Fin 1) 1)),
        IsMutualNearestNeighbor inst {s00, s01, s10, s11} x → x = s01 := fun x _ hMnn ↦ by
      rcases x with ⟨i, j, k, t⟩
      obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : t = 0 := Fin.eq_zero t
      fin_cases i <;> fin_cases j
      · have hle : bmnnLe inst s00 s01 := hMnn.2.1 s01 (by simp) rfl
        exact absurd (bmnnDistance_le_of_bmnnLe hle) (by linarith)
      · rfl
      · have hle : bmnnLe inst s10 s11 := hMnn.2.1 s11 (by simp) rfl
        exact absurd (bmnnDistance_le_of_bmnnLe hle) (by linarith)
      · have hle : bmnnLe inst s11 s01 := hMnn.2.2 s01 (by simp) rfl
        exact absurd (bmnnDistance_le_of_bmnnLe hle) (by linarith)
    have hrem1 : ({s00, s01, s10, s11} : Finset _).filter
        (fun t ↦ canInsertSession inst (insert s01 ∅) t = true) = {s10} := by
      ext t; rw [Finset.mem_filter, show insert s01 ∅ = {s01} from rfl, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hcan⟩; have hcan' := (canInsertSession_eq_true_iff inst {s01} t).mp hcan
        rcases t with ⟨i, j, k, t'⟩
        obtain rfl : k = 0 := Fin.eq_zero k; obtain rfl : t' = 0 := Fin.eq_zero t'
        fin_cases i <;> fin_cases j <;> first | rfl |
          exact absurd rfl (hcan'.2.1 s01 (Finset.mem_singleton_self _)) |
          exact absurd rfl (hcan'.2.2.1 s01 (Finset.mem_singleton_self _))
      · rintro rfl; exact ⟨by simp, canInsert_pair_example (by decide) (by decide)⟩
    have hne1 : ({s10} : Finset (Session (Fin 2) (Fin 2) (Fin 1) 1)).Nonempty := ⟨s10, by simp⟩
    have hrem2 : ({s10} : Finset _).filter
        (fun t ↦ canInsertSession inst (insert s10 {s01}) t = true) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]; rintro rfl hcan
      exact ((canInsertSession_eq_true_iff inst _ _).mp hcan).2.1 s10 (by simp) rfl
    rw [bmnnMatch_def, hrem0, bmnnStep_of_nonempty hne0]
    dsimp only; rw [bmnnPickNonempty_eq_of_unique hne0 hunique0, hrem1,
      show insert s01 ∅ = {s01} from rfl, bmnnStep_of_nonempty hne1]
    dsimp only; rw [bmnnPickNonempty_eq_of_unique hne1 fun _ h _ ↦ Finset.mem_singleton.mp h,
      hrem2, bmnnStep_empty, Finset.pair_comm]
  have hSumG : ∑ s ∈ greedyMatch inst 1 2 24, greedyUtility inst 1 2 24 s = 13 := by
    rw [hGreedy, Finset.sum_pair (by decide)]; linarith
  have hSumB : ∑ s ∈ bmnnMatch inst, greedyUtility inst 1 2 24 s = 15 := by
    rw [hBmnn, Finset.sum_pair (by decide)]; linarith
  have hRoll : IsSessionSetFeasible inst (bestOfRollouts Finset.card
      [greedyMatch inst 1 2 24, damaMatch inst bid ask, bmnnMatch inst]) := by
    refine bestOfRollouts_isSessionSetFeasible Finset.card (by simp) fun M hM ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl
    exacts [greedyMatch_isSessionSetFeasible inst 1 2 24,
      damaMatch_isSessionSetFeasible inst bid ask, bmnnMatch_isSessionSetFeasible inst]
  refine ⟨hGreedy, hDama, hBmnn, greedyMatch_isMaximalFeasible inst 1 2 24,
    bmnnMatch_isMaximalFeasible inst, damaMatch_isSessionSetFeasible inst bid ask,
    damaMatch_individuallyRational inst bid ask, hSumG, hSumB, by linarith, hRoll⟩

/-- Concrete 2-WCP instance illustrating independent per-`(k, t)` clearing in DAMA. -/
noncomputable def twoWcpDamaInstance : TradingInstance (Fin 2) (Fin 2) (Fin 2) 1 where
  distC i k := if i = k then 1 else 20
  distS j k := if j = 0 then 1 else (if k = 1 then 1 else 20)
  arrC _ _ := 1 / 2; arrS _ _ := 1 / 2; waitC _ := 1; waitS _ := 1
  demandC _ := 10; supplyS _ := 10; chargeSpeed _ := 10; cap _ _ := 1; slotDur := 1
  distMaxC := 10; distMaxS := 10; rawScoreC _ _ := 0; rawScoreS _ _ := 0
  distNorm := 10; waitNorm := 1; weightDist := 1 / 2; weightWait := 1 / 2

private lemma twoWcpDama_mem_univ_iff (s : Session (Fin 2) (Fin 2) (Fin 2) 1) :
    s ∈ feasibleUniverse twoWcpDamaInstance ↔
      s = ⟨0, 0, 0, 0⟩ ∨ s = ⟨1, 0, 1, 0⟩ ∨ s = ⟨1, 1, 1, 0⟩ := by
  rw [mem_feasibleUniverse_iff_bounds]; rcases s with ⟨i, j, k, t⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases t <;>
    simp [twoWcpDamaInstance, TradingInstance.slotIndC_eq_one_iff,
      TradingInstance.slotIndS_eq_one_iff] <;> norm_num

/-- Two-WCP separation witness for slot-ordered DAMA clearing: WCP `0` clears before WCP `1` even
though `⟨1, 0, 1, 0⟩` has higher consumer bid (`20 > 10`), selecting
`{⟨0, 0, 0, 0⟩, ⟨1, 1, 1, 0⟩}`. -/
theorem damaSlotClearing_witness :
    let bid : Fin 2 → ℝ := fun i ↦ if i = 0 then 10 else 20
    let ask : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 5
    damaMatch twoWcpDamaInstance bid ask = {⟨0, 0, 0, 0⟩, ⟨1, 1, 1, 0⟩} ∧
      bid (1 : Fin 2) > bid (0 : Fin 2) := by
  classical
  intro bid ask
  set s0 := (⟨0, 0, 0, 0⟩ : Session (Fin 2) (Fin 2) (Fin 2) 1)
  set s1 := (⟨1, 0, 1, 0⟩ : Session (Fin 2) (Fin 2) (Fin 2) 1)
  set s2 := (⟨1, 1, 1, 0⟩ : Session (Fin 2) (Fin 2) (Fin 2) 1)
  have hOrder : damaOrder twoWcpDamaInstance bid ask = [s0, s1, s2] := by
    rw [damaOrder_def]
    have hto : ([s0, s1, s2] : List _).toFinset = damaUniverse twoWcpDamaInstance bid ask := by
      ext s; rw [mem_damaUniverse_iff, twoWcpDama_mem_univ_iff]
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl)
        · refine ⟨Or.inl rfl, by simp [bid, ask, s0]; norm_num⟩
        · refine ⟨Or.inr (Or.inl rfl), by simp [bid, ask, s1]; norm_num⟩
        · refine ⟨Or.inr (Or.inr rfl), by simp [bid, ask, s2]; norm_num⟩
      · exact fun ⟨h, _⟩ ↦ h
    rw [← hto, List.toFinset_sort (damaLe bid ask) (by decide)]
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
      List.pairwise_singleton _ _⟩⟩
    · rcases (by simpa using hx : x = s1 ∨ x = s2) with rfl | rfl <;>
        exact damaLe_of_wcp_slot_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by decide)))
    · rw [List.mem_singleton.mp hx, damaLe_def, Prod.Lex.toLex_le_toLex]
      refine Or.inr ⟨rfl, Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl,
        Prod.Lex.toLex_le_toLex.mpr (Or.inl (by simp [ask, s1, s2]; norm_num))⟩)⟩
  have hc0 : canInsertSession twoWcpDamaInstance ∅ s0 = true := by
    rw [canInsertSession_eq_true_iff, twoWcpDama_mem_univ_iff]
    exact ⟨Or.inl rfl, fun _ hm ↦ absurd hm (Finset.notMem_empty _),
      fun _ hm ↦ absurd hm (Finset.notMem_empty _), by simp [twoWcpDamaInstance]⟩
  have hc1 : canInsertSession twoWcpDamaInstance {s0} s1 = false := by
    rw [canInsertSession_eq_false_iff]; exact Or.inr (Or.inr (Or.inl ⟨s0, by simp, rfl⟩))
  have hc2 : canInsertSession twoWcpDamaInstance {s0} s2 = true := by
    rw [canInsertSession_eq_true_iff, twoWcpDama_mem_univ_iff]
    refine ⟨Or.inr (Or.inr rfl), fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ (by decide),
      fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ (by decide), ?_⟩
    rw [rolloutSlotUsage_def, Finset.filter_singleton]
    split_ifs with h
    · exact absurd h.1 (by decide)
    · simp [twoWcpDamaInstance]
  refine ⟨?_, by simp [bid]; norm_num⟩
  rw [damaMatch_def, hOrder, sequentialRollout_def, List.foldl_cons,
    ite_eq_left_iff.mpr (fun h ↦ absurd hc0 h), show insert s0 ∅ = {s0} from rfl,
    List.foldl_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hc1])), List.foldl_cons,
    ite_eq_left_iff.mpr (fun h ↦ absurd hc2 h), List.foldl_nil, Finset.pair_comm]

end Witness

end Papers.arxiv_2609_10551
