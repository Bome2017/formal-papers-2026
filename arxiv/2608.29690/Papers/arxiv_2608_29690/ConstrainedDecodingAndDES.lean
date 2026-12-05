module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roderich Wallrath, "Transformer-Based Flow Shop
Scheduling Using MILP-Generated Training Data", arXiv:2608.29690 (v1),
https://arxiv.org/abs/2608.29690v1. Original paper copyright (c) 2026 Roderich Wallrath, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_29690.PrefixAndRuntime
public import PaperLib.Optimization.Scheduling.CapacityWorkload

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Constrained Decoding Completeness and Parallel-Slot DES Rendering

Formalization of prefix–next-token training record decomposition, the autoregressive constrained
decoding state machine and its deadlock-free completion theorem, ground-truth discrete-event
simulation (DES) rendering with $\mathrm{cap}_w$ parallel FIFO worker slots, exact consistency with
cumulative resource capacity `Scheduling.RespectsCapacity`, and the 3-job 3-machine worker-wait
benchmark witness from Sections 3.1, 3.2, 4, and 4.1 of Roderich Wallrath, *Transformer-Based
Flow Shop Scheduling Using MILP-Generated Training Data* (`arXiv:2608.29690v1`), proved under
standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2608_29690

/-! ### 1. Training record decomposition (`prefixTargetPairs`) -/

section TrainingRecords

/-- Decompose `xs` into prefix–target pairs `(xs.take (t - 1), xs[t - 1])` for `2 ≤ t ≤ T - 1`. -/
def prefixTargetPairs {N_pool M W : ℕ} (xs : List (OpToken N_pool M W)) :
    List (List (OpToken N_pool M W) × OpToken N_pool M W) :=
  (List.range' 1 (xs.length - 2)).attach.map fun ⟨i, hi⟩ ↦
    have hi_lt : i < xs.length := by rw [List.mem_range'] at hi; omega
    (xs.take i, xs[i])

/-- A schedule of length `T` yields `T - 2` prefix–target training pairs. -/
@[simp, grind =]
theorem prefixTargetPairs_length {N_pool M W : ℕ} (xs : List (OpToken N_pool M W)) :
    (prefixTargetPairs xs).length = xs.length - 2 := by simp [prefixTargetPairs]

/-- For the benchmark schedule length `T = 8 * 4 = 32`, decomposition yields `30` records. -/
theorem prefixTargetPairs_length_study {N_pool M W : ℕ} {xs : List (OpToken N_pool M W)}
    (hlen : xs.length = 8 * 4) : (prefixTargetPairs xs).length = 30 := by simp [hlen]

/-- Any prefix `xs.take k` of an `N`-job-capped valid pool prefix is itself valid. -/
theorem IsJobCappedPoolPrefix.take {N_pool M W N : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {xs : List (OpToken N_pool M W)} (hxs : IsJobCappedPoolPrefix elig N xs) (k : ℕ) :
    IsJobCappedPoolPrefix elig N (xs.take k) := by
  rw [isJobCappedPoolPrefix_iff, isValidPoolPrefix_iff] at hxs ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi_take : i.val < min k xs.length := by simpa using i.isLt
    have hik : i.val < k := Nat.lt_of_lt_of_le hi_take (Nat.min_le_left k xs.length)
    have hixs : i.val < xs.length := Nat.lt_of_lt_of_le hi_take (Nat.min_le_right k xs.length)
    have hget : (xs.take k)[i.val] = xs[i.val] := List.getElem_take
    have htake : (xs.take k).take i.val = xs.take i.val := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hik)]
    simpa [hget, htake] using hxs.1 ⟨i.val, hixs⟩
  · refine (Finset.card_le_card fun j hj ↦ ?_).trans hxs.2
    rw [List.mem_toFinset, List.mem_map] at hj ⊢
    obtain ⟨tok, htok, rfl⟩ := hj
    exact ⟨tok, List.mem_of_mem_take htok, rfl⟩

/-- Every prefix in `prefixTargetPairs xs` satisfies `IsJobCappedPoolPrefix elig N` whenever `xs`
does. -/
theorem isJobCappedPoolPrefix_fst_of_mem_prefixTargetPairs {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {xs : List (OpToken N_pool M W)}
    (hxs : IsJobCappedPoolPrefix elig N xs)
    {pair : List (OpToken N_pool M W) × OpToken N_pool M W}
    (hmem : pair ∈ prefixTargetPairs xs) : IsJobCappedPoolPrefix elig N pair.1 := by
  rw [prefixTargetPairs, List.mem_map] at hmem
  obtain ⟨⟨i, _⟩, _, rfl⟩ := hmem
  exact hxs.take i

end TrainingRecords

/-! ### 2. Constrained decoding state machine and deadlock-free completion -/

section ConstrainedDecoding

/-- Dynamic state tracked during constrained autoregressive decoding. -/
@[ext]
structure DecodingState (N_pool M : ℕ) where
  /-- Next required machine index (`0 .. M`) for each job in the pool. -/
  nextMachine : Fin N_pool → ℕ
  /-- Set of pool jobs that have already emitted at least one operation token. -/
  openedJobs : Finset (Fin N_pool)

/-- Initial decoding state before emitting any operation token. -/
def initDecodingState (N_pool M : ℕ) : DecodingState N_pool M where
  nextMachine := fun _ ↦ 0
  openedJobs := ∅

@[simp, grind =]
lemma initDecodingState_nextMachine (N_pool M : ℕ) (j : Fin N_pool) :
    (initDecodingState N_pool M).nextMachine j = 0 := rfl

@[simp, grind =]
lemma initDecodingState_openedJobs (N_pool M : ℕ) :
    (initDecodingState N_pool M).openedJobs = ∅ := rfl

/-- Constrained decoding feasibility predicate for candidate token `tok = (j, k, w)` at `state`. -/
def isFeasibleToken {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W)) (N : ℕ)
    (state : DecodingState N_pool M) (tok : OpToken N_pool M W) : Prop :=
  tok.2.1.val = state.nextMachine tok.1 ∧ tok.2.2 ∈ elig tok.1 ∧
    state.nextMachine tok.1 < M ∧ (tok.1 ∈ state.openedJobs ∨ state.openedJobs.card < N)

@[simp, grind =]
lemma isFeasibleToken_iff {N_pool M W N : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {state : DecodingState N_pool M} {tok : OpToken N_pool M W} :
    isFeasibleToken elig N state tok ↔ tok.2.1.val = state.nextMachine tok.1 ∧
      tok.2.2 ∈ elig tok.1 ∧ state.nextMachine tok.1 < M ∧
      (tok.1 ∈ state.openedJobs ∨ state.openedJobs.card < N) := Iff.rfl

/-- Decidability of `isFeasibleToken`. -/
instance instDecidableIsFeasibleToken {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (N : ℕ) (state : DecodingState N_pool M) (tok : OpToken N_pool M W) :
    Decidable (isFeasibleToken elig N state tok) := by unfold isFeasibleToken; infer_instance

/-- Finite set of all operation tokens permitted by the constrained decoding mask at `state`. -/
def feasibleMask {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W)) (N : ℕ)
    (state : DecodingState N_pool M) : Finset (OpToken N_pool M W) :=
  Finset.univ.filter (isFeasibleToken elig N state)

@[simp, grind =]
lemma mem_feasibleMask {N_pool M W N : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {state : DecodingState N_pool M} {tok : OpToken N_pool M W} :
    tok ∈ feasibleMask elig N state ↔ isFeasibleToken elig N state tok := by simp [feasibleMask]

/-- Advance `DecodingState` by one emitted token `tok = (j, k, w)`. -/
def stepDecodingState {N_pool M W : ℕ} (state : DecodingState N_pool M)
    (tok : OpToken N_pool M W) : DecodingState N_pool M where
  nextMachine := Function.update state.nextMachine tok.1 (state.nextMachine tok.1 + 1)
  openedJobs := insert tok.1 state.openedJobs

@[simp, grind =]
lemma stepDecodingState_nextMachine {N_pool M W : ℕ} (state : DecodingState N_pool M)
    (tok : OpToken N_pool M W) (j : Fin N_pool) : (stepDecodingState state tok).nextMachine j =
      if j = tok.1 then state.nextMachine tok.1 + 1 else state.nextMachine j := by
  simp [stepDecodingState, Function.update_apply]

@[simp, grind =]
lemma stepDecodingState_openedJobs {N_pool M W : ℕ} (state : DecodingState N_pool M)
    (tok : OpToken N_pool M W) :
    (stepDecodingState state tok).openedJobs = insert tok.1 state.openedJobs := rfl

/-- Run the constrained decoding state transition across an operation-token prefix `xs`. -/
def runDecodingState {N_pool M W : ℕ} (xs : List (OpToken N_pool M W)) : DecodingState N_pool M :=
  xs.foldl stepDecodingState (initDecodingState N_pool M)

@[simp, grind =]
lemma runDecodingState_nil (N_pool M W : ℕ) :
    runDecodingState ([] : List (OpToken N_pool M W)) = initDecodingState N_pool M := rfl

@[simp, grind =]
lemma runDecodingState_append_singleton {N_pool M W : ℕ} (xs : List (OpToken N_pool M W))
    (tok : OpToken N_pool M W) :
    runDecodingState (xs ++ [tok]) = stepDecodingState (runDecodingState xs) tok := by
  simp [runDecodingState]

/-- After executing prefix `xs`, `nextMachine j` equals the number of occurrences of `j` in `xs`. -/
@[simp, grind =]
theorem runDecodingState_nextMachine {N_pool M W : ℕ} (xs : List (OpToken N_pool M W))
    (j : Fin N_pool) : (runDecodingState xs).nextMachine j = (xs.map Prod.fst).count j := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs tok ih =>
    rw [runDecodingState_append_singleton, stepDecodingState_nextMachine, ih,
      List.map_append, List.count_append]
    by_cases hj : j = tok.1
    · subst hj; simp [ih]
    · simp [hj, Ne.symm hj, List.count_nil]

/-- After executing prefix `xs`, `openedJobs` equals the finite set of jobs appearing in `xs`. -/
@[simp, grind =]
theorem runDecodingState_openedJobs {N_pool M W : ℕ} (xs : List (OpToken N_pool M W)) :
    (runDecodingState xs).openedJobs = (xs.map Prod.fst).toFinset := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs tok ih =>
    rw [runDecodingState_append_singleton, stepDecodingState_openedJobs, ih,
      List.map_append, List.toFinset_append]
    simp

/-- A token sequence `xs` is a feasible constrained-decoding trace if every token `xs[i]` belongs
to the feasible mask of the state reached after `xs.take i`. -/
def IsFeasibleDecodingSeq {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (N : ℕ) (xs : List (OpToken N_pool M W)) : Prop :=
  ∀ i : Fin xs.length, isFeasibleToken elig N (runDecodingState (xs.take i.val)) (xs[i.val])

@[simp, grind =]
lemma isFeasibleDecodingSeq_iff {N_pool M W N : ℕ} {elig : Fin N_pool → Finset (Fin W)}
    {xs : List (OpToken N_pool M W)} : IsFeasibleDecodingSeq elig N xs ↔
      ∀ i : Fin xs.length, isFeasibleToken elig N (runDecodingState (xs.take i.val)) (xs[i.val]) :=
  Iff.rfl

/-- Decidability of `IsFeasibleDecodingSeq`. -/
instance instDecidableIsFeasibleDecodingSeq {N_pool M W : ℕ}
    (elig : Fin N_pool → Finset (Fin W)) (N : ℕ) (xs : List (OpToken N_pool M W)) :
    Decidable (IsFeasibleDecodingSeq elig N xs) := by unfold IsFeasibleDecodingSeq; infer_instance

private lemma isFeasibleDecodingSeq_append_singleton {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {xs : List (OpToken N_pool M W)}
    {tok : OpToken N_pool M W} : IsFeasibleDecodingSeq elig N (xs ++ [tok]) ↔
      IsFeasibleDecodingSeq elig N xs ∧ isFeasibleToken elig N (runDecodingState xs) tok := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, by simpa using h ⟨xs.length, by simp⟩⟩, fun ⟨hxs, htok⟩ i ↦ ?_⟩
  · simpa [List.take_append_of_le_length (Nat.le_of_lt i.isLt),
      List.getElem_append_left i.isLt] using h ⟨i.val, by simp; omega⟩
  · by_cases hi : i.val < xs.length
    · simpa [List.take_append_of_le_length (Nat.le_of_lt hi),
        List.getElem_append_left hi] using hxs ⟨i.val, hi⟩
    · have hieq : i.val = xs.length := by have := i.isLt; simp at this; omega
      simpa [hieq] using htok

/-- Equivalence between step-by-step constrained decoding feasibility `IsFeasibleDecodingSeq` and
the global `N`-job-capped valid pool-prefix predicate `IsJobCappedPoolPrefix`. -/
theorem isFeasibleDecodingSeq_iff_isJobCappedPoolPrefix {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {xs : List (OpToken N_pool M W)} :
    IsFeasibleDecodingSeq elig N xs ↔ IsJobCappedPoolPrefix elig N xs := by
  constructor
  · intro h
    rw [isJobCappedPoolPrefix_iff, isValidPoolPrefix_iff]
    refine ⟨fun i ↦ ⟨by rw [← runDecodingState_nextMachine]; exact (h i).1, (h i).2.1⟩, ?_⟩
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs tok ih =>
      rw [isFeasibleDecodingSeq_append_singleton] at h
      obtain ⟨_, _, _, hopen⟩ := h.2
      rw [runDecodingState_openedJobs] at hopen
      rw [List.map_append, List.toFinset_append]
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.union_singleton]
      rcases hopen with hmem | hlt
      · rw [Finset.insert_eq_of_mem hmem]; exact ih h.1
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt hlt)
  · rintro ⟨hval, hcard⟩ i
    rw [isFeasibleToken_iff, runDecodingState_nextMachine, runDecodingState_openedJobs]
    refine ⟨(hval i).1, (hval i).2, (hval i).1 ▸ (xs[i.val]).2.1.isLt, ?_⟩
    by_cases hmem : (xs[i.val]).1 ∈ ((xs.take i.val).map Prod.fst).toFinset
    · exact Or.inl hmem
    · right
      have hsub : insert (xs[i.val]).1 ((xs.take i.val).map Prod.fst).toFinset ⊆
          (xs.map Prod.fst).toFinset := by
        intro j hj; rw [Finset.mem_insert] at hj; rw [List.mem_toFinset, List.mem_map] at hj ⊢
        rcases hj with rfl | ⟨tok, htok, rfl⟩
        · exact ⟨xs[i.val], List.getElem_mem i.isLt, rfl⟩
        · exact ⟨tok, List.mem_of_mem_take htok, rfl⟩
      have hle := (Finset.card_le_card hsub).trans hcard
      rw [Finset.card_insert_of_notMem hmem] at hle; omega

/-- Full schedule validity predicate for a length-`N * M` token sequence `xs`. -/
def IsValidFlowShopTokenSeq {N_pool M W : ℕ} (elig : Fin N_pool → Finset (Fin W))
    (N : ℕ) (xs : List (OpToken N_pool M W)) : Prop :=
  xs.length = N * M ∧ (xs.map Prod.fst).toFinset.card = N ∧
    (∀ j : Fin N_pool, j ∈ (xs.map Prod.fst).toFinset →
      (xs.filter (fun tok ↦ tok.1 = j)).map (fun tok ↦ tok.2.1) = List.finRange M) ∧
    (∀ j : Fin N_pool, j ∉ (xs.map Prod.fst).toFinset → (xs.map Prod.fst).count j = 0) ∧
    (∀ tok ∈ xs, tok.2.2 ∈ elig tok.1) ∧ (xs.map (fun tok ↦ (tok.1, tok.2.1))).Nodup

private lemma filter_machine_val_eq_range_of_isValidPoolPrefix {N_pool M W : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {xs : List (OpToken N_pool M W)}
    (hval : IsValidPoolPrefix elig xs) (j : Fin N_pool) :
    (xs.filter (fun tok ↦ tok.1 = j)).map (fun tok ↦ tok.2.1.val) =
      List.range ((xs.map Prod.fst).count j) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs tok ih =>
    have hval' : IsValidPoolPrefix elig xs := fun i ↦ by
      simpa [List.take_append_of_le_length (Nat.le_of_lt i.isLt),
        List.getElem_append_left i.isLt] using hval ⟨i.val, by simp; omega⟩
    have hlast := (hval ⟨xs.length, by simp⟩).1
    simp only [List.getElem_concat_length, List.take_left] at hlast
    rw [List.filter_append, List.map_append, List.map_append, List.count_append]
    by_cases htok : tok.1 = j
    · subst htok; simp [ih hval', hlast, List.range_succ]
    · simp [ih hval', htok]

private lemma count_le_M_of_isValidPoolPrefix {N_pool M W : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {xs : List (OpToken N_pool M W)}
    (hval : IsValidPoolPrefix elig xs) (j : Fin N_pool) : (xs.map Prod.fst).count j ≤ M := by
  by_contra hgt
  have hlt : M < (xs.map Prod.fst).count j := Nat.lt_of_not_ge hgt
  have hmem : M ∈ (xs.filter (fun tok ↦ tok.1 = j)).map (fun tok ↦ tok.2.1.val) := by
    rw [filter_machine_val_eq_range_of_isValidPoolPrefix hval j, List.mem_range]; exact hlt
  obtain ⟨tok, _, htokM⟩ := List.mem_map.mp hmem
  have := tok.2.1.isLt; omega

private lemma sum_count_toFinset_eq_length {α : Type*} [DecidableEq α] (l : List α) :
    ∑ a ∈ l.toFinset, l.count a = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.toFinset_cons, List.count_cons, List.length_cons, beq_iff_eq]
    by_cases hx : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hx, Finset.sum_add_distrib, Finset.sum_ite_eq]; simp [hx, ih]
    · rw [Finset.sum_insert hx, Finset.sum_add_distrib, Finset.sum_ite_eq]
      have hcnt0 : xs.count x = 0 := List.count_eq_zero.mpr (by simpa using hx)
      simp [hx, hcnt0, ih, Nat.add_comm]

/-- Soundness of constrained decoding: any length-`N * M` feasible decoding sequence (`0 < M`)
satisfies all flow-shop structural validity invariants `IsValidFlowShopTokenSeq`. -/
theorem isValidFlowShopTokenSeq_of_isFeasibleDecodingSeq {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {xs : List (OpToken N_pool M W)}
    (hM : 0 < M) (hlen : xs.length = N * M) (hfeas : IsFeasibleDecodingSeq elig N xs) :
    IsValidFlowShopTokenSeq elig N xs := by
  obtain ⟨hval, hcard_le⟩ := isFeasibleDecodingSeq_iff_isJobCappedPoolPrefix.mp hfeas
  let S : Finset (Fin N_pool) := (xs.map Prod.fst).toFinset
  have hsum_eq : ∑ j ∈ S, (xs.map Prod.fst).count j = N * M := by
    rw [sum_count_toFinset_eq_length, List.length_map, hlen]
  have hcnt_le : ∀ j ∈ S, (xs.map Prod.fst).count j ≤ M :=
    fun j _ ↦ count_le_M_of_isValidPoolPrefix hval j
  have hsum_le : ∑ j ∈ S, (xs.map Prod.fst).count j ≤ S.card * M := by
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hcnt_le
  have hcard_eq : S.card = N :=
    Nat.le_antisymm hcard_le (Nat.le_of_mul_le_mul_right (hsum_eq ▸ hsum_le) hM)
  have hcnt_eq : ∀ j ∈ S, (xs.map Prod.fst).count j = M := by
    intro j hj; by_contra hne
    have hstrict := Finset.sum_lt_sum hcnt_le ⟨j, hj, Nat.lt_of_le_of_ne (hcnt_le j hj) hne⟩
    simp only [Finset.sum_const, smul_eq_mul, hcard_eq] at hstrict; omega
  have hmap_finRange : (List.finRange M).map Fin.val = List.range M := by
    apply List.ext_getElem <;> simp
  refine ⟨hlen, hcard_eq, ?_, ?_, ?_, nodup_job_machine_of_isValidPoolPrefix hval⟩
  · intro j hj; apply List.map_injective_iff.mpr Fin.val_injective
    rw [List.map_map, hmap_finRange]
    exact (filter_machine_val_eq_range_of_isValidPoolPrefix hval j).trans
      (congr_arg List.range (hcnt_eq j hj))
  · intro j hj; rwa [List.count_eq_zero, ← List.mem_toFinset]
  · intro tok htok; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htok; exact (hval ⟨i, hi⟩).2

/-- Deadlock-freedom of constrained decoding: if `0 < M`, `N ≤ N_pool`, every pool job has at least
one eligible worker group, and `xs` is a feasible decoding prefix of length `< N * M`, then
`feasibleMask elig N (runDecodingState xs)` is nonempty. -/
theorem feasibleMask_nonempty_of_lt {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} (hM : 0 < M) (hNpool : N ≤ N_pool)
    (helig : ∀ j : Fin N_pool, (elig j).Nonempty) {xs : List (OpToken N_pool M W)}
    (hfeas : IsFeasibleDecodingSeq elig N xs) (hlt : xs.length < N * M) :
    (feasibleMask elig N (runDecodingState xs)).Nonempty := by
  obtain ⟨hval, _⟩ := isFeasibleDecodingSeq_iff_isJobCappedPoolPrefix.mp hfeas
  let st := runDecodingState xs
  let S : Finset (Fin N_pool) := (xs.map Prod.fst).toFinset
  by_cases hex : ∃ j ∈ S, st.nextMachine j < M
  · obtain ⟨j, hjS, hk⟩ := hex; obtain ⟨w, hw⟩ := helig j
    exact ⟨(j, ⟨st.nextMachine j, hk⟩, w),
      mem_feasibleMask.mpr ⟨rfl, hw, hk, Or.inl (by simpa [st, S] using hjS)⟩⟩
  · push Not at hex
    have hallM : ∀ j ∈ S, (xs.map Prod.fst).count j = M := fun j hjS ↦
      Nat.le_antisymm (count_le_M_of_isValidPoolPrefix hval j) (by simpa [st] using hex j hjS)
    have hlen_eq : xs.length = S.card * M := by
      have hsum : ∑ j ∈ S, (xs.map Prod.fst).count j = S.card * M := by
        simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_congr rfl hallM
      rw [← List.length_map (f := Prod.fst), ← sum_count_toFinset_eq_length]; exact hsum
    have hcard_lt : S.card < N := Nat.lt_of_mul_lt_mul_right (hlen_eq ▸ hlt)
    have hcard_univ : S.card < (Finset.univ : Finset (Fin N_pool)).card := by
      simpa using Nat.lt_of_lt_of_le hcard_lt hNpool
    obtain ⟨j, _, hjnotS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_univ
    obtain ⟨w, hw⟩ := helig j
    have hcnt0 : st.nextMachine j = 0 := by
      rw [runDecodingState_nextMachine, List.count_eq_zero, ← List.mem_toFinset]; exact hjnotS
    refine ⟨(j, ⟨0, hM⟩, w),
      mem_feasibleMask.mpr ⟨?_, hw, ?_, Or.inr (by simpa [st, S] using hcard_lt)⟩⟩
    · dsimp [st]; rw [hcnt0]
    · dsimp [st]; rw [hcnt0]; exact hM

/-- Autoregressive completeness: every feasible decoding prefix `xs` of length `≤ N * M` extends to
a full length-`N * M` token sequence `xs ++ ys` satisfying `IsValidFlowShopTokenSeq elig N`. -/
theorem exists_validFullExtension {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} (hM : 0 < M) (hNpool : N ≤ N_pool)
    (helig : ∀ j : Fin N_pool, (elig j).Nonempty) {xs : List (OpToken N_pool M W)}
    (hfeas : IsFeasibleDecodingSeq elig N xs) (hle : xs.length ≤ N * M) :
    ∃ ys : List (OpToken N_pool M W),
      (xs ++ ys).length = N * M ∧ IsValidFlowShopTokenSeq elig N (xs ++ ys) := by
  induction hd : (N * M - xs.length) generalizing xs with
  | zero =>
    have hlen : xs.length = N * M := by omega
    exact ⟨[], by simp [hlen],
      by simpa using isValidFlowShopTokenSeq_of_isFeasibleDecodingSeq hM hlen hfeas⟩
  | succ d ih =>
    obtain ⟨tok, htok⟩ := feasibleMask_nonempty_of_lt hM hNpool helig hfeas (by omega)
    have hfeas' := isFeasibleDecodingSeq_append_singleton.mpr ⟨hfeas, mem_feasibleMask.mp htok⟩
    obtain ⟨ys, hlen', hval'⟩ := ih hfeas' (by simp; omega) (by simp; omega)
    exact ⟨tok :: ys, by simpa [List.append_assoc] using hlen',
      by simpa [List.append_assoc] using hval'⟩

end ConstrainedDecoding

/-! ### 3. Ground-truth DES rendering and parallel-slot capacity equivalence -/

section SlotDESRendering

/-- State of the ground-truth discrete-event simulation (DES) renderer with `cap w` parallel FIFO
worker slots per worker group `w`. -/
structure SlotDESState (N_pool M W : ℕ) (cap : Fin W → ℕ) where
  /-- Earliest time at which job `j` is ready for its next machine operation. -/
  jobAvail : Fin N_pool → ℝ
  /-- Earliest time at which machine `k` becomes idle. -/
  machineAvail : Fin M → ℝ
  /-- Earliest time at which parallel FIFO slot `r` of worker group `w` becomes free. -/
  workerSlotAvail : (w : Fin W) → Fin (cap w) → ℝ
  /-- Scheduled start time of operation `(j, k)`. -/
  startTime : Fin N_pool × Fin M → ℝ
  /-- Scheduled completion time of operation `(j, k)`. -/
  compTime : Fin N_pool × Fin M → ℝ
  /-- Assigned parallel worker slot index (`< cap w`) for operation `(j, k)`. -/
  workerSlot : Fin N_pool × Fin M → ℕ

/-- Initial DES state with all jobs, machines, and parallel worker slots available at time `0`. -/
def initSlotDESState (N_pool M W : ℕ) (cap : Fin W → ℕ) : SlotDESState N_pool M W cap where
  jobAvail := fun _ ↦ 0
  machineAvail := fun _ ↦ 0
  workerSlotAvail := fun _ _ ↦ 0
  startTime := fun _ ↦ 0
  compTime := fun _ ↦ 0
  workerSlot := fun _ ↦ 0

@[simp, grind =]
lemma initSlotDESState_jobAvail (N_pool M W : ℕ) (cap : Fin W → ℕ) (j : Fin N_pool) :
    (initSlotDESState N_pool M W cap).jobAvail j = 0 := rfl

@[simp, grind =]
lemma initSlotDESState_machineAvail (N_pool M W : ℕ) (cap : Fin W → ℕ) (k : Fin M) :
    (initSlotDESState N_pool M W cap).machineAvail k = 0 := rfl

@[simp, grind =]
lemma initSlotDESState_workerSlotAvail (N_pool M W : ℕ) (cap : Fin W → ℕ) (w : Fin W)
    (r : Fin (cap w)) : (initSlotDESState N_pool M W cap).workerSlotAvail w r = 0 := rfl

/-- Choose an earliest-available FIFO worker slot `r* : Fin (cap w)` minimizing
`workerSlotAvail w r`. -/
noncomputable def earliestWorkerSlot {W : ℕ} (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    (workerSlotAvail : (w : Fin W) → Fin (cap w) → ℝ) (w : Fin W) : Fin (cap w) := by
  classical
  exact Classical.choose (Finset.exists_min_image Finset.univ (workerSlotAvail w)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hcap w⟩⟩))

/-- Dispatch one operation token `tok = (j, k, w)` in the parallel-slot FIFO DES model. -/
noncomputable def stepSlotDES {N_pool M W : ℕ} (p : Fin N_pool → Fin M → ℝ)
    (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    (st : SlotDESState N_pool M W cap) (tok : OpToken N_pool M W) :
    SlotDESState N_pool M W cap :=
  let j := tok.1; let k := tok.2.1; let w := tok.2.2
  let rStar := earliestWorkerSlot cap hcap st.workerSlotAvail w
  let s := max (st.jobAvail j) (max (st.machineAvail k) (st.workerSlotAvail w rStar))
  let c := s + p j k
  { jobAvail := Function.update st.jobAvail j c
    machineAvail := Function.update st.machineAvail k c
    workerSlotAvail := fun w' r' ↦
      if w' = w ∧ r'.val = rStar.val then c else st.workerSlotAvail w' r'
    startTime := Function.update st.startTime (j, k) s
    compTime := Function.update st.compTime (j, k) c
    workerSlot := Function.update st.workerSlot (j, k) rStar.val }

/-- Render a complete operation-token sequence into a schedule via `stepSlotDES`. -/
noncomputable def renderSlotDES {N_pool M W : ℕ} (p : Fin N_pool → Fin M → ℝ)
    (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    (xs : List (OpToken N_pool M W)) : SlotDESState N_pool M W cap :=
  xs.foldl (stepSlotDES p cap hcap) (initSlotDESState N_pool M W cap)

@[simp, grind =]
lemma renderSlotDES_nil {N_pool M W : ℕ} (p : Fin N_pool → Fin M → ℝ)
    (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w) :
    renderSlotDES p cap hcap [] = initSlotDESState N_pool M W cap := rfl

@[simp, grind =]
lemma renderSlotDES_append_singleton {N_pool M W : ℕ} (p : Fin N_pool → Fin M → ℝ)
    (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    (xs : List (OpToken N_pool M W)) (tok : OpToken N_pool M W) :
    renderSlotDES p cap hcap (xs ++ [tok]) =
      stepSlotDES p cap hcap (renderSlotDES p cap hcap xs) tok := by simp [renderSlotDES]

/-- Ground-truth DES makespan of `xs`: maximum completion time across all scheduled tokens. -/
noncomputable def desMakespan {N_pool M W : ℕ} (p : Fin N_pool → Fin M → ℝ)
    (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    (xs : List (OpToken N_pool M W)) : ℝ :=
  xs.foldl (fun acc tok ↦ max acc ((renderSlotDES p cap hcap xs).compTime (tok.1, tok.2.1))) 0

/-- Finite set of `(job, machine)` operations assigned to worker group `w` in `xs`. -/
def workerOps {N_pool M W : ℕ} (xs : List (OpToken N_pool M W)) (w : Fin W) :
    Finset (Fin N_pool × Fin M) :=
  ((xs.filter (fun tok ↦ tok.2.2 = w)).map (fun tok ↦ (tok.1, tok.2.1))).toFinset

@[simp, grind =]
lemma mem_workerOps {N_pool M W : ℕ} {xs : List (OpToken N_pool M W)} {w : Fin W}
    {jk : Fin N_pool × Fin M} :
    jk ∈ workerOps xs w ↔ ∃ tok ∈ xs, tok.2.2 = w ∧ tok.1 = jk.1 ∧ tok.2.1 = jk.2 := by
  rw [workerOps, List.mem_toFinset, List.mem_map]
  refine ⟨?_, fun ⟨tok, htok, hw, hj, hk⟩ ↦
    ⟨tok, List.mem_filter.mpr ⟨htok, decide_eq_true hw⟩, Prod.ext hj hk⟩⟩
  rintro ⟨tok, htok, rfl⟩; rw [List.mem_filter] at htok
  exact ⟨tok, htok.1, of_decide_eq_true htok.2, rfl, rfl⟩

private structure DESTraceInv {N_pool M W : ℕ} (p : Fin N_pool → Fin M → ℝ)
    (cap : Fin W → ℕ) (xs : List (OpToken N_pool M W))
    (st : SlotDESState N_pool M W cap) : Prop where
  jobAvail_nonneg : ∀ j, 0 ≤ st.jobAvail j
  machineAvail_nonneg : ∀ k, 0 ≤ st.machineAvail k
  workerAvail_nonneg : ∀ w r, 0 ≤ st.workerSlotAvail w r
  startTime_nonneg : ∀ tok ∈ xs, 0 ≤ st.startTime (tok.1, tok.2.1)
  compTime_eq : ∀ tok ∈ xs,
    st.compTime (tok.1, tok.2.1) = st.startTime (tok.1, tok.2.1) + p tok.1 tok.2.1
  workerSlot_lt : ∀ tok ∈ xs, st.workerSlot (tok.1, tok.2.1) < cap tok.2.2
  comp_le_jobAvail : ∀ tok ∈ xs, st.compTime (tok.1, tok.2.1) ≤ st.jobAvail tok.1
  comp_le_machineAvail : ∀ tok ∈ xs, st.compTime (tok.1, tok.2.1) ≤ st.machineAvail tok.2.1
  comp_le_workerAvail : ∀ tok ∈ xs, ∀ (hlt : st.workerSlot (tok.1, tok.2.1) < cap tok.2.2),
    st.compTime (tok.1, tok.2.1) ≤ st.workerSlotAvail tok.2.2 ⟨st.workerSlot (tok.1, tok.2.1), hlt⟩
  job_order : ∀ a b : ℕ, (ha : a < xs.length) → (hb : b < xs.length) → a < b →
    (xs[a]).1 = (xs[b]).1 →
    st.compTime ((xs[a]).1, (xs[a]).2.1) ≤ st.startTime ((xs[b]).1, (xs[b]).2.1)
  machine_order : ∀ a b : ℕ, (ha : a < xs.length) → (hb : b < xs.length) → a < b →
    (xs[a]).2.1 = (xs[b]).2.1 →
    st.compTime ((xs[a]).1, (xs[a]).2.1) ≤ st.startTime ((xs[b]).1, (xs[b]).2.1)
  workerSlot_order : ∀ a b : ℕ, (ha : a < xs.length) → (hb : b < xs.length) → a < b →
    (xs[a]).2.2 = (xs[b]).2.2 →
    st.workerSlot ((xs[a]).1, (xs[a]).2.1) = st.workerSlot ((xs[b]).1, (xs[b]).2.1) →
    st.compTime ((xs[a]).1, (xs[a]).2.1) ≤ st.startTime ((xs[b]).1, (xs[b]).2.1)

private lemma workerSlotAvail_eq_of_eq {W : ℕ} {cap : Fin W → ℕ}
    (av : (w : Fin W) → Fin (cap w) → ℝ) {w₁ w₂ : Fin W} (hw : w₁ = w₂)
    {r₁ : Fin (cap w₁)} {r₂ : Fin (cap w₂)} (hr : r₁.val = r₂.val) :
    av w₁ r₁ = av w₂ r₂ := by subst hw; cases Fin.ext hr; rfl

private lemma renderSlotDES_inv {N_pool M W : ℕ} {p : Fin N_pool → Fin M → ℝ}
    (hp : ∀ j k, 0 ≤ p j k) (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    {xs : List (OpToken N_pool M W)}
    (hnodup : (xs.map (fun tok ↦ (tok.1, tok.2.1))).Nodup) :
    DESTraceInv p cap xs (renderSlotDES p cap hcap xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, by simp, by simp, by simp,
      by simp, by simp, by simp, ?_, ?_, ?_⟩ <;> intro _ _ ha <;> simp at ha
  | append_singleton xs tok ih =>
    rw [List.map_append, List.nodup_append] at hnodup
    obtain ⟨hnodup_xs, _, hdisj_tok⟩ := hnodup
    have hinv := ih hnodup_xs
    have hnot_mem : ∀ t ∈ xs, (t.1, t.2.1) ≠ (tok.1, tok.2.1) := fun t ht heq ↦
      hdisj_tok (t.1, t.2.1) (List.mem_map.mpr ⟨t, ht, rfl⟩) (tok.1, tok.2.1) (by simp) heq
    rw [renderSlotDES_append_singleton, stepSlotDES]
    set st := renderSlotDES p cap hcap xs
    set j := tok.1; set k := tok.2.1; set w := tok.2.2
    set rStar := earliestWorkerSlot cap hcap st.workerSlotAvail w
    set s := max (st.jobAvail j) (max (st.machineAvail k) (st.workerSlotAvail w rStar))
    set c := s + p j k
    let st' : SlotDESState N_pool M W cap :=
      { jobAvail := Function.update st.jobAvail j c
        machineAvail := Function.update st.machineAvail k c
        workerSlotAvail := fun w' r' ↦
          if w' = w ∧ r'.val = rStar.val then c else st.workerSlotAvail w' r'
        startTime := Function.update st.startTime (j, k) s
        compTime := Function.update st.compTime (j, k) c
        workerSlot := Function.update st.workerSlot (j, k) rStar.val }
    have hst'_job : st'.jobAvail = Function.update st.jobAvail j c := rfl
    have hst'_mach : st'.machineAvail = Function.update st.machineAvail k c := rfl
    have hst'_wslot : st'.workerSlotAvail = fun w' r' ↦
        if w' = w ∧ r'.val = rStar.val then c else st.workerSlotAvail w' r' := rfl
    have hst'_start : st'.startTime = Function.update st.startTime (j, k) s := rfl
    have hst'_comp : st'.compTime = Function.update st.compTime (j, k) c := rfl
    have hst'_slot : st'.workerSlot = Function.update st.workerSlot (j, k) rStar.val := rfl
    have hs_job : st.jobAvail j ≤ s := le_max_left _ _
    have hs_mach : st.machineAvail k ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
    have hs_work : st.workerSlotAvail w rStar ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
    have hs_nonneg : 0 ≤ s := le_trans (hinv.jobAvail_nonneg j) hs_job
    have hsc : s ≤ c := le_add_of_nonneg_right (hp j k)
    have hc_nonneg : 0 ≤ c := le_trans hs_nonneg hsc
    have hstart_old : ∀ t ∈ xs, st'.startTime (t.1, t.2.1) = st.startTime (t.1, t.2.1) :=
      fun t ht ↦ Function.update_of_ne (hnot_mem t ht) s st.startTime
    have hcomp_old : ∀ t ∈ xs, st'.compTime (t.1, t.2.1) = st.compTime (t.1, t.2.1) :=
      fun t ht ↦ Function.update_of_ne (hnot_mem t ht) c st.compTime
    have hslot_old : ∀ t ∈ xs, st'.workerSlot (t.1, t.2.1) = st.workerSlot (t.1, t.2.1) :=
      fun t ht ↦ Function.update_of_ne (hnot_mem t ht) rStar.val st.workerSlot
    have h_order_step (R : OpToken N_pool M W → OpToken N_pool M W → Prop)
        (h_prev : ∀ a b : ℕ, (ha : a < xs.length) → (hb : b < xs.length) → a < b → R xs[a] xs[b] →
          st.compTime ((xs[a]).1, (xs[a]).2.1) ≤ st.startTime ((xs[b]).1, (xs[b]).2.1))
        (h_last : ∀ a : ℕ, (ha : a < xs.length) →
          R xs[a] tok → st.compTime ((xs[a]).1, (xs[a]).2.1) ≤ s) :
        ∀ a b : ℕ, (ha : a < (xs ++ [tok]).length) → (hb : b < (xs ++ [tok]).length) → a < b →
          R ((xs ++ [tok])[a]) ((xs ++ [tok])[b]) →
          st'.compTime (((xs ++ [tok])[a]).1, ((xs ++ [tok])[a]).2.1) ≤
            st'.startTime (((xs ++ [tok])[b]).1, ((xs ++ [tok])[b]).2.1) := by
      intro a b ha hb hab hR
      have ha' := ha; have hb' := hb
      simp only [List.length_append, List.length_singleton] at ha' hb'
      have ha_xs : a < xs.length := by omega
      have ha_get : (xs ++ [tok])[a] = xs[a] := List.getElem_append_left ha_xs
      have ha_mem : xs[a] ∈ xs := List.getElem_mem ha_xs
      by_cases hb_xs : b < xs.length
      · have hb_get : (xs ++ [tok])[b] = xs[b] := List.getElem_append_left hb_xs
        rw [ha_get, hb_get, hcomp_old _ ha_mem, hstart_old _ (List.getElem_mem hb_xs)]
        exact h_prev a b ha_xs hb_xs hab (by simpa [ha_get, hb_get] using hR)
      · have hbeq : b = xs.length := by omega
        subst hbeq; simp only [List.getElem_concat_length] at hR ⊢; rw [ha_get] at hR ⊢
        rw [hcomp_old _ ha_mem, hst'_start, Function.update_self]; exact h_last a ha_xs hR
    change DESTraceInv p cap (xs ++ [tok]) st'
    refine
      { jobAvail_nonneg := fun j' ↦ by
          rw [hst'_job]; by_cases hj' : j' = j <;> simp [hj', hc_nonneg, hinv.jobAvail_nonneg]
        machineAvail_nonneg := fun k' ↦ by
          rw [hst'_mach]; by_cases hk' : k' = k <;> simp [hk', hc_nonneg, hinv.machineAvail_nonneg]
        workerAvail_nonneg := fun w' r' ↦ by
          rw [hst'_wslot]; dsimp only; split_ifs <;> simp [hc_nonneg, hinv.workerAvail_nonneg]
        startTime_nonneg := fun t ht ↦ by
          rcases List.mem_append.mp ht with ht | ht
          · rw [hstart_old t ht]; exact hinv.startTime_nonneg t ht
          · cases List.mem_singleton.mp ht; simp [hst'_start, j, k, hs_nonneg]
        compTime_eq := fun t ht ↦ by
          rcases List.mem_append.mp ht with ht | ht
          · rw [hcomp_old t ht, hstart_old t ht]; exact hinv.compTime_eq t ht
          · cases List.mem_singleton.mp ht; simp [hst'_comp, hst'_start, j, k, c]
        workerSlot_lt := fun t ht ↦ by
          rcases List.mem_append.mp ht with ht | ht
          · rw [hslot_old t ht]; exact hinv.workerSlot_lt t ht
          · cases List.mem_singleton.mp ht
            simp only [hst'_slot, j, k, Function.update_self]; exact rStar.isLt
        comp_le_jobAvail := fun t ht ↦ by
          rcases List.mem_append.mp ht with ht | ht
          · rw [hcomp_old t ht, hst'_job]; by_cases htj : t.1 = j
            · simp only [Function.update_apply, htj, ↓reduceIte]
              have hle_t := hinv.comp_le_jobAvail t ht; rw [htj] at hle_t
              exact hle_t.trans (hs_job.trans hsc)
            · simp only [Function.update_apply, htj, ↓reduceIte]; exact hinv.comp_le_jobAvail t ht
          · cases List.mem_singleton.mp ht; simp [hst'_comp, hst'_job, j, k]
        comp_le_machineAvail := fun t ht ↦ by
          rcases List.mem_append.mp ht with ht | ht
          · rw [hcomp_old t ht, hst'_mach]; by_cases htk : t.2.1 = k
            · simp only [Function.update_apply, htk, ↓reduceIte]
              have hle_t := hinv.comp_le_machineAvail t ht; rw [htk] at hle_t
              exact hle_t.trans (hs_mach.trans hsc)
            · simp only [Function.update_apply, htk, ↓reduceIte]
              exact hinv.comp_le_machineAvail t ht
          · cases List.mem_singleton.mp ht; simp [hst'_comp, hst'_mach, j, k]
        comp_le_workerAvail := fun t ht hlt ↦ by
          rcases List.mem_append.mp ht with ht | ht
          · have hlt0 : st.workerSlot (t.1, t.2.1) < cap t.2.2 := by rwa [hslot_old t ht] at hlt
            rw [hcomp_old t ht, hst'_wslot]; dsimp only; split_ifs with hwr
            · obtain ⟨hw_eq, hr_eq⟩ := hwr
              have hle_w := hinv.comp_le_workerAvail t ht hlt0
              rw [workerSlotAvail_eq_of_eq st.workerSlotAvail hw_eq
                ((hslot_old t ht).symm.trans hr_eq)] at hle_w
              exact hle_w.trans (hs_work.trans hsc)
            · convert hinv.comp_le_workerAvail t ht hlt0 using 2; exact Fin.ext (hslot_old t ht)
          · cases List.mem_singleton.mp ht; simp [hst'_comp, hst'_wslot, hst'_slot, j, k, w]
        job_order := h_order_step (fun t₁ t₂ ↦ t₁.1 = t₂.1) hinv.job_order
          (fun a ha hjob ↦ (hinv.comp_le_jobAvail _ (List.getElem_mem ha)).trans (hjob ▸ hs_job))
        machine_order := h_order_step (fun t₁ t₂ ↦ t₁.2.1 = t₂.2.1) hinv.machine_order
          (fun a ha hmach ↦
            (hinv.comp_le_machineAvail _ (List.getElem_mem ha)).trans (hmach ▸ hs_mach))
        workerSlot_order := fun a b ha hb hab hwork hsl ↦ by
          refine h_order_step (fun t₁ t₂ ↦ t₁.2.2 = t₂.2.2 ∧
              st'.workerSlot (t₁.1, t₁.2.1) = st'.workerSlot (t₂.1, t₂.2.1))
            (fun a' b' ha' hb' hab' ⟨hw', hsl'⟩ ↦ ?_)
            (fun a' ha' ⟨hw', hsl'⟩ ↦ ?_) a b ha hb hab ⟨hwork, hsl⟩
          · rw [hslot_old _ (List.getElem_mem ha'), hslot_old _ (List.getElem_mem hb')] at hsl'
            exact hinv.workerSlot_order a' b' ha' hb' hab' hw' hsl'
          · rw [hslot_old _ (List.getElem_mem ha'), hst'_slot, Function.update_self] at hsl'
            have hle1 := hinv.comp_le_workerAvail _ (List.getElem_mem ha')
              (hinv.workerSlot_lt _ (List.getElem_mem ha'))
            rw [workerSlotAvail_eq_of_eq st.workerSlotAvail hw' hsl'] at hle1
            exact hle1.trans hs_work }

private lemma mem_xs_of_selected_job {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {xs : List (OpToken N_pool M W)}
    (hvalid : IsValidFlowShopTokenSeq elig N xs)
    {j : Fin N_pool} (hj : j ∈ (xs.map Prod.fst).toFinset) (k : Fin M) :
    ∃ tok ∈ xs, tok.1 = j ∧ tok.2.1 = k := by
  have hk_mem : k ∈ (xs.filter (fun tok ↦ tok.1 = j)).map (fun tok ↦ tok.2.1) := by
    rw [hvalid.2.2.1 j hj]; exact List.mem_finRange k
  obtain ⟨tok, htok, hk_eq⟩ := List.mem_map.mp hk_mem
  rw [List.mem_filter] at htok; exact ⟨tok, htok.1, of_decide_eq_true htok.2, hk_eq⟩

private lemma exists_lt_of_filter_getElem {α : Type*} (p : α → Bool) (xs : List α)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < (xs.filter p).length) (hk₂ : k₂ < (xs.filter p).length)
    (hlt : k₁ < k₂) : ∃ a b : ℕ, ∃ (ha : a < xs.length) (hb : b < xs.length),
      a < b ∧ xs[a] = (xs.filter p)[k₁] ∧ xs[b] = (xs.filter p)[k₂] := by
  induction xs using List.reverseRecOn generalizing k₁ k₂ with
  | nil => simp at hk₂
  | append_singleton xs tok ih =>
    by_cases hp : p tok
    · have hfilt : (xs ++ [tok]).filter p = xs.filter p ++ [tok] := by simp [hp]
      have hk₂' : k₂ < (xs.filter p).length + 1 := by
        simpa [hfilt, List.length_append] using hk₂
      by_cases hk₂_lt : k₂ < (xs.filter p).length
      · obtain ⟨a, b, ha, hb, hab, heq₁, heq₂⟩ := ih (Nat.lt_trans hlt hk₂_lt) hk₂_lt hlt
        refine ⟨a, b, by simp; omega, by simp; omega, hab, ?_, ?_⟩
        · simp only [hfilt, List.getElem_append_left ha,
            List.getElem_append_left (Nat.lt_trans hlt hk₂_lt), heq₁]
        · simp only [hfilt, List.getElem_append_left hb, List.getElem_append_left hk₂_lt, heq₂]
      · have hk₂_eq : k₂ = (xs.filter p).length := by omega
        have hk₁_lt : k₁ < (xs.filter p).length := by omega
        obtain ⟨a, ha, heq₁⟩ := List.mem_iff_getElem.mp
          (List.mem_filter.mp (List.getElem_mem hk₁_lt)).1
        refine ⟨a, xs.length, by simp; omega, by simp, ha, ?_, ?_⟩
        · simp only [hfilt, List.getElem_append_left ha, List.getElem_append_left hk₁_lt, heq₁]
        · simp only [hfilt, hk₂_eq, List.getElem_concat_length]
    · simp only [Bool.not_eq_true] at hp
      have hfilt : (xs ++ [tok]).filter p = xs.filter p := by simp [hp]
      obtain ⟨a, b, ha, hb, hab, heq₁, heq₂⟩ :=
        ih (by simpa [hfilt] using hk₁) (by simpa [hfilt] using hk₂) hlt
      exact ⟨a, b, by simp; omega, by simp; omega, hab,
        by simpa [hfilt, List.getElem_append_left ha] using heq₁,
        by simpa [hfilt, List.getElem_append_left hb] using heq₂⟩

private lemma renderSlotDES_disjoint_of_index_order {N_pool M W : ℕ}
    {p : Fin N_pool → Fin M → ℝ} {cap : Fin W → ℕ} {hcap : ∀ w, 0 < cap w}
    {xs : List (OpToken N_pool M W)} (hinv : DESTraceInv p cap xs (renderSlotDES p cap hcap xs))
    {a b : ℕ} (ha : a < xs.length) (hb : b < xs.length) (hab_ne : a ≠ b)
    (hord₁ : a < b → (renderSlotDES p cap hcap xs).compTime ((xs[a]).1, (xs[a]).2.1) ≤
      (renderSlotDES p cap hcap xs).startTime ((xs[b]).1, (xs[b]).2.1))
    (hord₂ : b < a → (renderSlotDES p cap hcap xs).compTime ((xs[b]).1, (xs[b]).2.1) ≤
      (renderSlotDES p cap hcap xs).startTime ((xs[a]).1, (xs[a]).2.1)) :
    Disjoint
      (Scheduling.execInterval ((renderSlotDES p cap hcap xs).startTime ((xs[a]).1, (xs[a]).2.1))
        (p (xs[a]).1 (xs[a]).2.1))
      (Scheduling.execInterval ((renderSlotDES p cap hcap xs).startTime ((xs[b]).1, (xs[b]).2.1))
        (p (xs[b]).1 (xs[b]).2.1)) := by
  rcases Nat.lt_or_gt_of_ne hab_ne with hlt | hgt
  · have hle := hord₁ hlt; rw [hinv.compTime_eq _ (List.getElem_mem ha)] at hle
    exact Scheduling.disjoint_execInterval_of_le hle
  · have hle := hord₂ hgt; rw [hinv.compTime_eq _ (List.getElem_mem hb)] at hle
    exact (Scheduling.disjoint_execInterval_of_le hle).symm

/-- For every selected job `j` and machine `k`, the DES schedule starts at `≥ 0` and completes at
`startTime (j, k) + p j k`. -/
theorem renderSlotDES_nonneg_and_compTime {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {p : Fin N_pool → Fin M → ℝ}
    (hp : ∀ j k, 0 < p j k) (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    {xs : List (OpToken N_pool M W)} (hvalid : IsValidFlowShopTokenSeq elig N xs)
    {j : Fin N_pool} (hj : j ∈ (xs.map Prod.fst).toFinset) (k : Fin M) :
    0 ≤ (renderSlotDES p cap hcap xs).startTime (j, k) ∧
      (renderSlotDES p cap hcap xs).compTime (j, k) =
        (renderSlotDES p cap hcap xs).startTime (j, k) + p j k := by
  have hinv := renderSlotDES_inv (fun j k ↦ le_of_lt (hp j k)) cap hcap hvalid.2.2.2.2.2
  obtain ⟨tok, htok, rfl, rfl⟩ := mem_xs_of_selected_job hvalid hj k
  exact ⟨hinv.startTime_nonneg tok htok, hinv.compTime_eq tok htok⟩

/-- Flow-shop machine precedence: for every selected job `j` and `k₁ < k₂`, `compTime (j, k₁) ≤
startTime (j, k₂)` in the DES schedule. -/
theorem renderSlotDES_job_precedence {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {p : Fin N_pool → Fin M → ℝ}
    (hp : ∀ j k, 0 < p j k) (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    {xs : List (OpToken N_pool M W)} (hvalid : IsValidFlowShopTokenSeq elig N xs)
    {j : Fin N_pool} (hj : j ∈ (xs.map Prod.fst).toFinset) {k₁ k₂ : Fin M} (hk : k₁ < k₂) :
    (renderSlotDES p cap hcap xs).compTime (j, k₁) ≤
      (renderSlotDES p cap hcap xs).startTime (j, k₂) := by
  have hinv := renderSlotDES_inv (fun j k ↦ le_of_lt (hp j k)) cap hcap hvalid.2.2.2.2.2
  have hfin := hvalid.2.2.1 j hj
  have hk₁_lt : k₁.val < (xs.filter (fun tok ↦ tok.1 = j)).length := by
    have h := congr_arg List.length hfin; simp at h; omega
  have hk₂_lt : k₂.val < (xs.filter (fun tok ↦ tok.1 = j)).length := by
    have h := congr_arg List.length hfin; simp at h; omega
  obtain ⟨a, b, ha, hb, hab, heq₁, heq₂⟩ :=
    exists_lt_of_filter_getElem (fun tok ↦ decide (tok.1 = j)) xs hk₁_lt hk₂_lt hk
  have hj₁ : (xs[a]).1 = j := by rw [heq₁]; exact of_decide_eq_true (List.getElem_filter hk₁_lt)
  have hj₂ : (xs[b]).1 = j := by rw [heq₂]; exact of_decide_eq_true (List.getElem_filter hk₂_lt)
  have hm₁ : (xs[a]).2.1 = k₁ := by
    have h1 : ((xs.filter (fun tok ↦ tok.1 = j)).map (fun tok ↦ tok.2.1))[k₁.val]'(by
        simpa using hk₁_lt) = k₁ := by simp [hfin]
    simpa [heq₁] using h1
  have hm₂ : (xs[b]).2.1 = k₂ := by
    have h2 : ((xs.filter (fun tok ↦ tok.1 = j)).map (fun tok ↦ tok.2.1))[k₂.val]'(by
        simpa using hk₂_lt) = k₂ := by simp [hfin]
    simpa [heq₂] using h2
  have hord := hinv.job_order a b ha hb hab (hj₁.trans hj₂.symm)
  rwa [hj₁, hm₁, hj₂, hm₂] at hord

/-- Machine mutual exclusion: on any machine `k`, distinct selected jobs `i ≠ j` have disjoint
half-open execution intervals. -/
theorem renderSlotDES_machine_disjoint {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {p : Fin N_pool → Fin M → ℝ}
    (hp : ∀ j k, 0 < p j k) (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    {xs : List (OpToken N_pool M W)} (hvalid : IsValidFlowShopTokenSeq elig N xs)
    {i j : Fin N_pool} (hi : i ∈ (xs.map Prod.fst).toFinset)
    (hj : j ∈ (xs.map Prod.fst).toFinset) (hij : i ≠ j) (k : Fin M) :
    Disjoint
      (Scheduling.execInterval ((renderSlotDES p cap hcap xs).startTime (i, k)) (p i k))
      (Scheduling.execInterval ((renderSlotDES p cap hcap xs).startTime (j, k)) (p j k)) := by
  have hinv := renderSlotDES_inv (fun j k ↦ le_of_lt (hp j k)) cap hcap hvalid.2.2.2.2.2
  obtain ⟨tok₁, htok₁, hi₁, hk₁⟩ := mem_xs_of_selected_job hvalid hi k
  obtain ⟨tok₂, htok₂, hj₂, hk₂⟩ := mem_xs_of_selected_job hvalid hj k
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp htok₁
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp htok₂
  have hab_ne : a ≠ b := fun hab ↦ hij (hi₁.symm.trans (by subst hab; exact hj₂))
  have hdisj := renderSlotDES_disjoint_of_index_order hinv ha hb hab_ne
    (fun hlt ↦ hinv.machine_order a b ha hb hlt (hk₁.trans hk₂.symm))
    (fun hgt ↦ hinv.machine_order b a hb ha hgt (hk₂.trans hk₁.symm))
  rwa [hi₁, hk₁, hj₂, hk₂] at hdisj

/-- Equivalence between the `cap w`-parallel-slot FIFO DES surrogate and cumulative worker-group
capacity `Scheduling.RespectsCapacity` for every worker group `w : Fin W`. -/
theorem renderSlotDES_respectsCapacity {N_pool M W N : ℕ}
    {elig : Fin N_pool → Finset (Fin W)} {p : Fin N_pool → Fin M → ℝ}
    (hp : ∀ j k, 0 < p j k) (cap : Fin W → ℕ) (hcap : ∀ w, 0 < cap w)
    {xs : List (OpToken N_pool M W)} (hvalid : IsValidFlowShopTokenSeq elig N xs) (w : Fin W) :
    Scheduling.RespectsCapacity (workerOps xs w) (renderSlotDES p cap hcap xs).startTime
      (fun jk ↦ p jk.1 jk.2) (cap w) := by
  have hinv := renderSlotDES_inv (fun j k ↦ le_of_lt (hp j k)) cap hcap hvalid.2.2.2.2.2
  let st := renderSlotDES p cap hcap xs
  let slot : Fin N_pool × Fin M → Fin (cap w) := fun jk ↦
    if hlt : st.workerSlot jk < cap w then ⟨st.workerSlot jk, hlt⟩ else ⟨0, hcap w⟩
  refine Scheduling.respectsCapacity_of_slotAssign slot fun ⟨j₁, k₁⟩ hjk₁ ⟨j₂, k₂⟩ hjk₂ hne hsl ↦ ?_
  obtain ⟨tok₁, htok₁, hw₁, hj₁, hk₁⟩ := mem_workerOps.mp hjk₁
  obtain ⟨tok₂, htok₂, hw₂, hj₂, hk₂⟩ := mem_workerOps.mp hjk₂
  dsimp at hj₁ hk₁ hj₂ hk₂
  have hlt₁ : st.workerSlot (j₁, k₁) < cap w := by
    rw [← hj₁, ← hk₁, ← hw₁]; exact hinv.workerSlot_lt tok₁ htok₁
  have hlt₂ : st.workerSlot (j₂, k₂) < cap w := by
    rw [← hj₂, ← hk₂, ← hw₂]; exact hinv.workerSlot_lt tok₂ htok₂
  have hsl_val : st.workerSlot (j₁, k₁) = st.workerSlot (j₂, k₂) := by
    simpa [slot, hlt₁, hlt₂] using congr_arg Fin.val hsl
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp htok₁
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp htok₂
  have hab_ne : a ≠ b := fun hab ↦ hne (Prod.ext (hj₁.symm.trans (by subst hab; exact hj₂))
    (hk₁.symm.trans (by subst hab; exact hk₂)))
  have hdisj := renderSlotDES_disjoint_of_index_order hinv ha hb hab_ne
    (fun hlt ↦ hinv.workerSlot_order a b ha hb hlt (hw₁.trans hw₂.symm)
      (by simpa [hj₁, hk₁, hj₂, hk₂] using hsl_val))
    (fun hgt ↦ hinv.workerSlot_order b a hb ha hgt (hw₂.trans hw₁.symm)
      (by simpa [hj₁, hk₁, hj₂, hk₂] using hsl_val.symm))
  rwa [hj₁, hk₁, hj₂, hk₂] at hdisj

end SlotDESRendering

/-! ### 4. Non-vacuity benchmark witness (Section 3.1 / Figure 1 example) -/

section BenchmarkWitness

/-- Processing times for the 3-job, 3-machine Section 3.1 / Figure 1 benchmark witness. -/
def fig1ProcTime : Fin 3 → Fin 3 → ℝ := ![![4, 2, 1], ![2, 2, 1], ![1, 2, 1]]

/-- Unit worker-group capacities `cap = (1, 1)` for `W = {W1, W2}`. -/
def fig1Cap : Fin 2 → ℕ := ![1, 1]

lemma fig1Cap_pos (w : Fin 2) : 0 < fig1Cap w := by
  rcases w with ⟨_ | _ | _, hw⟩ <;> simp_all [fig1Cap]

/-- Worker-group eligibilities `W₁ = W₂ = {W1, W2}` and `W₃ = {W1}` (0-indexed jobs `0, 1, 2`). -/
def fig1Elig : Fin 3 → Finset (Fin 2) := ![{0, 1}, {0, 1}, {0}]

/-- Explicit 9-token non-permutation flow-shop schedule for the `N = 3, M = 3, W = 2` witness:
Machine 1 runs `[J3, J1, J2]`, Machine 2 runs `[J3, J1, J2]`, and Machine 3 runs `[J3, J2, J1]`. -/
def fig1TokenSeq : List (OpToken 3 3 2) :=
  [(2, 0, 0), (0, 0, 0), (2, 1, 0),
   (1, 0, 1), (0, 1, 1), (2, 2, 0),
   (1, 1, 1), (1, 2, 1), (0, 2, 0)]

/-- The 9-token Section 3.1 witness satisfies `IsValidFlowShopTokenSeq fig1Elig 3`. -/
theorem fig1TokenSeq_isValid : IsValidFlowShopTokenSeq fig1Elig 3 fig1TokenSeq :=
  isValidFlowShopTokenSeq_of_isFeasibleDecodingSeq (by decide) (by decide) (by decide)

private lemma fig1_earliestSlot (av : (w : Fin 2) → Fin (fig1Cap w) → ℝ) (w : Fin 2) :
    earliestWorkerSlot fig1Cap fig1Cap_pos av w = ⟨0, fig1Cap_pos w⟩ := by
  rcases w with ⟨_ | _ | _, hw⟩ <;> [skip; skip; omega] <;>
    exact @Subsingleton.elim _ (by dsimp [fig1Cap]; infer_instance) _ _

/-- In the DES rendering of `fig1TokenSeq`, Job 3 (`⟨2, _⟩`) finishes Machine 1 at `t = 1` while
Machine 2 (`⟨1, _⟩`) is idle at `t = 0`, yet Job 3 must wait until `t = 5` for worker group `W1`
(`⟨0, _⟩`) to finish Job 1 (`⟨0, _⟩`) on Machine 1. -/
theorem fig1_job3_machine2_waits_for_worker1 :
    let st2 := renderSlotDES fig1ProcTime fig1Cap fig1Cap_pos [(2, 0, 0), (0, 0, 0)]
    let st := renderSlotDES fig1ProcTime fig1Cap fig1Cap_pos fig1TokenSeq
    st2.jobAvail ⟨2, by decide⟩ = 1 ∧
      st2.machineAvail ⟨1, by decide⟩ = 0 ∧
      st2.workerSlotAvail ⟨0, by decide⟩ ⟨0, by decide⟩ = 5 ∧
      st.startTime (⟨2, by decide⟩, ⟨1, by decide⟩) = 5 ∧
      max (st2.jobAvail ⟨2, by decide⟩) (st2.machineAvail ⟨1, by decide⟩) <
        st.startTime (⟨2, by decide⟩, ⟨1, by decide⟩) := by
  dsimp only
  simp only [fig1TokenSeq, renderSlotDES, List.foldl_cons, List.foldl_nil,
    stepSlotDES, fig1_earliestSlot, Function.update_apply]
  norm_num [fig1ProcTime]

/-- Both worker groups `W1` (`⟨0, _⟩`) and `W2` (`⟨1, _⟩`) respect cumulative capacity `1` at all
times `t ∈ ℝ` in the rendered Section 3.1 schedule. -/
theorem fig1_worker_respectsCapacity (w : Fin 2) :
    Scheduling.RespectsCapacity (workerOps fig1TokenSeq w)
      (renderSlotDES fig1ProcTime fig1Cap fig1Cap_pos fig1TokenSeq).startTime
      (fun jk ↦ fig1ProcTime jk.1 jk.2) (fig1Cap w) := by
  refine renderSlotDES_respectsCapacity (fun j k ↦ ?_) fig1Cap fig1Cap_pos fig1TokenSeq_isValid w
  rcases j with ⟨_ | _ | _ | _, hj⟩ <;> rcases k with ⟨_ | _ | _ | _, hk⟩ <;>
    norm_num [fig1ProcTime]

end BenchmarkWitness

end Papers.arxiv_2608_29690
