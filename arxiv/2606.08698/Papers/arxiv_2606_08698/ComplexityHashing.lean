module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushan Li, "Quotient Admission Algorithms
   for Witness-Supported Graph Windows", arXiv:2606.08698, https://arxiv.org/abs/2606.08698.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08698.ComplexityCommon
public import CslibFrontier.Probability.UniversalHash
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Foundations.Data.BitString.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Linear-Time Hashing Complexity for Quotient Admission (Theorem 3, Part 1)

Formalizes the expected `O(B + I + n)` time and `O(B + I + n)` space hashing guarantee of
Theorem 3 (`thm:complexity`, Section 6) of Yushan Li, "Quotient Admission Algorithms for
Witness-Supported Graph Windows" (`arXiv:2606.08698`), using `Cslib.Algorithms.Lean.TimeM`
and `Cslib.Probability.IsTwoUniversal` (`CslibFrontier.Probability.UniversalHash`).
-/

public section

namespace Papers.arxiv_2606_08698

open Cslib.Algorithms.Lean (TimeM)

section HashingComplexity

/-- Insert a scanned row into a single hash bucket chain in `TimeM ℕ`. -/
def insertChainM {α : Type} [DecidableEq α] (sr : ScannedRow α) :
    List (List α × List (ScannedRow α)) →
    TimeM ℕ (List (List α × List (ScannedRow α)))
  | [] => do
      TimeM.tick 1
      pure [(sr.evidence, [sr])]
  | (k, bs) :: rest => do
      let eq ← listEqM sr.evidence k
      if eq then do
        TimeM.tick 1
        pure ((k, sr :: bs) :: rest)
      else do
        let rest' ← insertChainM sr rest
        pure ((k, bs) :: rest')

private theorem insertChainM_time_le {α : Type} [DecidableEq α]
    (sr : ScannedRow α) (chain : List (List α × List (ScannedRow α))) :
    (insertChainM sr chain).time ≤
      (sr.evidence.length + 2) +
        (chain.filter (fun p ↦ decide (p.1 ≠ sr.evidence))).length * (sr.evidence.length + 1) := by
  induction chain with
  | nil => simp [insertChainM]
  | cons hd tl ih =>
    rcases hd with ⟨k, bs⟩
    simp only [insertChainM, TimeM.time_bind, listEqM_ret]
    have heq_t := listEqM_time_le_left sr.evidence k
    by_cases h : sr.evidence = k
    · simp only [decide_eq_true h, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      omega
    · have hfilt : (((k, bs) :: tl).filter (fun p ↦ decide (p.1 ≠ sr.evidence))).length =
          (tl.filter (fun p ↦ decide (p.1 ≠ sr.evidence))).length + 1 := by
        simp [Ne.symm h]
      simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind,
        TimeM.time_pure, hfilt, Nat.succ_mul]
      omega

/-- Insert one scanned row into a chained hash table with `m` slots using hash function `h`. -/
def insertHashTableM {α : Type} [DecidableEq α] {m : ℕ}
    (h : List α → Fin m) (tbl : Fin m → List (List α × List (ScannedRow α)))
    (sr : ScannedRow α) :
    TimeM ℕ (Fin m → List (List α × List (ScannedRow α))) := do
  TimeM.tick (sr.evidence.length + 1)
  let slot := h sr.evidence
  let chain' ← insertChainM sr (tbl slot)
  pure (Function.update tbl slot chain')

/-- Insert a list of scanned rows sequentially into a chained hash table. -/
def buildHashTableAuxM {α : Type} [DecidableEq α] {m : ℕ}
    (h : List α → Fin m) (tbl : Fin m → List (List α × List (ScannedRow α))) :
    List (ScannedRow α) → TimeM ℕ (Fin m → List (List α × List (ScannedRow α)))
  | [] => pure tbl
  | sr :: rest => do
      let tbl' ← insertHashTableM h tbl sr
      buildHashTableAuxM h tbl' rest

/-- Collect all bucket chains from the `m` slots of a hash table in `TimeM ℕ`. -/
def collectSlotsM {α : Type} {m : ℕ}
    (tbl : Fin m → List (List α × List (ScannedRow α))) :
    TimeM ℕ (List (List α × List (ScannedRow α))) := do
  TimeM.tick m
  pure ((List.finRange m).flatMap tbl)

/-- **Hashing pipeline for `BuildAtoms` followed by `QuotientAdmission` (Theorem 3, mode 1).**
Scans hypergraph incidences, groups rows in an `m`-slot chained hash table using `h`, checks
guard measurability, and runs `QuotientAdmission`. -/
def pipelineHashM {α V : Type} [DecidableEq α] [DecidableEq V] {m : ℕ}
    (h : List α → Fin m) (rows : List (EncodedRow α V)) :
    TimeM ℕ (Except BuildAtomsError (List (AtomRecord ℕ (List α) × AdmissionDecision))) := do
  let scanned ← scanAllRowsM rows
  let tbl ← buildHashTableAuxM h (fun _ ↦ []) scanned
  let buckets ← collectSlotsM tbl
  finishAdmissionM buckets

/-- Explicit space usage of the hashing pipeline: table slots `m`, stored encoded evidence `B`,
stored hyperedge incidences `I`, and row/atom-record metadata `4 * n`. -/
@[expose]
def hashPipelineSpace {α V : Type} (m : ℕ) (rows : List (EncodedRow α V)) : ℕ :=
  m + totalEvidenceLen rows + totalIncidenceSize rows + 4 * numRows rows

/-- Unfolding lemma for `hashPipelineSpace`. -/
theorem hashPipelineSpace_eq {α V : Type} (m : ℕ) (rows : List (EncodedRow α V)) :
    hashPipelineSpace m rows =
      m + totalEvidenceLen rows + totalIncidenceSize rows + 4 * numRows rows :=
  rfl

private theorem insertChainM_keys {α : Type} [DecidableEq α]
    (sr : ScannedRow α) (chain : List (List α × List (ScannedRow α))) (k : List α) :
    k ∈ (insertChainM sr chain).ret.map Prod.fst ↔ k = sr.evidence ∨ k ∈ chain.map Prod.fst := by
  induction chain with
  | nil => simp [insertChainM]
  | cons hd tl ih =>
    rcases hd with ⟨k₀, bs⟩
    simp only [insertChainM, TimeM.ret_bind, listEqM_ret]
    by_cases h : sr.evidence = k₀
    · subst h
      simp only [decide_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        List.map_cons, List.mem_cons]
      tauto
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure, List.map_cons, List.mem_cons, ih]
      tauto

private theorem insertChainM_nodup {α : Type} [DecidableEq α]
    (sr : ScannedRow α) {chain : List (List α × List (ScannedRow α))}
    (hnd : (chain.map Prod.fst).Nodup) :
    ((insertChainM sr chain).ret.map Prod.fst).Nodup := by
  induction chain with
  | nil => simp [insertChainM]
  | cons hd tl ih =>
    rcases hd with ⟨k₀, bs⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [insertChainM, TimeM.ret_bind, listEqM_ret]
    by_cases h : sr.evidence = k₀
    · subst h
      simp only [decide_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        List.map_cons, List.nodup_cons]
      exact hnd
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure, List.map_cons, List.nodup_cons, insertChainM_keys]
      refine ⟨?_, ih hnd.2⟩
      rintro (heq | hmem)
      · exact h heq.symm
      · exact hnd.1 hmem

private theorem insertChainM_mem_iff {α : Type} [DecidableEq α]
    (sr : ScannedRow α) {chain : List (List α × List (ScannedRow α))}
    (hnd : (chain.map Prod.fst).Nodup) (k : List α) (bs : List (ScannedRow α)) :
    (k, bs) ∈ (insertChainM sr chain).ret ↔
      (k ≠ sr.evidence ∧ (k, bs) ∈ chain) ∨
      (k = sr.evidence ∧ ((sr.evidence ∉ chain.map Prod.fst ∧ bs = [sr]) ∨
        ∃ bs₀, (sr.evidence, bs₀) ∈ chain ∧ bs = sr :: bs₀)) := by
  induction chain with
  | nil =>
    simp only [insertChainM, TimeM.ret_bind, TimeM.ret_pure,
      List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, List.map_nil, not_false_eq_true,
      true_and, false_and, exists_false, or_false, and_false, false_or]
  | cons hd tl ih =>
    rcases hd with ⟨k₀, bs₀⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [insertChainM, TimeM.ret_bind, listEqM_ret]
    by_cases h : sr.evidence = k₀
    · subst h
      simp only [decide_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        List.mem_cons, List.map_cons, not_or, not_true_eq_false, false_and, false_or]
      constructor
      · rintro (hpair | htl)
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact Or.inr ⟨rfl, bs₀, Or.inl rfl, rfl⟩
        · have hk : k ≠ sr.evidence := fun heq ↦
            hnd.1 (heq ▸ List.mem_map.mpr ⟨(k, bs), htl, rfl⟩)
          exact Or.inl ⟨hk, Or.inr htl⟩
      · rintro (⟨hk, hpair | htl⟩ | ⟨rfl, bs₁, hpair | htl, rfl⟩)
        · exact absurd (Prod.mk.inj hpair).1 hk
        · exact Or.inr htl
        · rcases Prod.mk.inj hpair with ⟨-, rfl⟩
          exact Or.inl rfl
        · exact absurd (List.mem_map.mpr ⟨(sr.evidence, bs₁), htl, rfl⟩) hnd.1
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure, List.mem_cons, Prod.mk.injEq, ih hnd.2, List.map_cons, not_or]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hk, htl⟩ | ⟨rfl, ⟨hvtl, rfl⟩ | ⟨bs₁, htl, rfl⟩⟩)
        · exact Or.inl ⟨Ne.symm h, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨hk, Or.inr htl⟩
        · exact Or.inr ⟨rfl, Or.inl ⟨⟨h, hvtl⟩, rfl⟩⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨bs₁, Or.inr htl, rfl⟩⟩
      · rintro (⟨hk, ⟨rfl, rfl⟩ | htl⟩ | ⟨rfl, ⟨⟨-, hvtl⟩, rfl⟩ | ⟨bs₁, ⟨hEq, _⟩ | htl, rfl⟩⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hk, htl⟩)
        · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨hvtl, rfl⟩⟩)
        · exact absurd hEq h
        · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨bs₁, htl, rfl⟩⟩)

private theorem insertChainM_sum_length {α : Type} [DecidableEq α]
    (sr : ScannedRow α) (chain : List (List α × List (ScannedRow α))) :
    ((insertChainM sr chain).ret.map (fun p ↦ p.2.length)).sum =
      (chain.map (fun p ↦ p.2.length)).sum + 1 := by
  induction chain with
  | nil => simp [insertChainM]
  | cons hd tl ih =>
    rcases hd with ⟨k, bs⟩
    simp only [insertChainM, TimeM.ret_bind, listEqM_ret]
    by_cases h : sr.evidence = k
    · simp only [decide_eq_true h, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        List.map_cons, List.sum_cons, List.length_cons]
      omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure, List.map_cons, List.sum_cons, ih]
      omega

private theorem insertChainM_length_le {α : Type} [DecidableEq α]
    (sr : ScannedRow α) (chain : List (List α × List (ScannedRow α))) :
    (insertChainM sr chain).ret.length ≤ chain.length + 1 := by
  induction chain with
  | nil => simp [insertChainM]
  | cons hd tl ih =>
    rcases hd with ⟨k, bs⟩
    simp only [insertChainM, TimeM.ret_bind, listEqM_ret]
    by_cases h : sr.evidence = k
    · simp [h]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure, List.length_cons]
      omega

private def HashTableInv {α : Type} {m : ℕ} (h : List α → Fin m)
    (allKeys : Finset (List α)) (seen : List (ScannedRow α))
    (tbl : Fin m → List (List α × List (ScannedRow α))) : Prop :=
  (∀ slot : Fin m, ((tbl slot).map Prod.fst).Nodup) ∧
  (∀ slot : Fin m, ∀ kv ∈ tbl slot, h kv.1 = slot ∧ kv.1 ∈ allKeys ∧ kv.2 ≠ []) ∧
  (∀ slot : Fin m, ∀ kv ∈ tbl slot, ∀ b ∈ kv.2, b ∈ seen ∧ b.evidence = kv.1) ∧
  (∀ b ∈ seen, ∃ bs, (b.evidence, bs) ∈ tbl (h b.evidence) ∧ b ∈ bs) ∧
  ((List.finRange m).flatMap tbl).length ≤ seen.length ∧
  (((List.finRange m).flatMap tbl).map (fun p ↦ p.2.length)).sum = seen.length

private theorem flatMap_update_length {β : Type} {m : ℕ}
    (f : Fin m → List β) (i : Fin m) (l : List β) :
    ((List.finRange m).flatMap (Function.update f i l)).length + (f i).length =
      ((List.finRange m).flatMap f).length + l.length := by
  have h1 : ((List.finRange m).flatMap (Function.update f i l)).length =
      ∑ j : Fin m, (Function.update f i l j).length := by
    rw [List.length_flatMap, Fin.sum_univ_def]
  have h2 : ((List.finRange m).flatMap f).length = ∑ j : Fin m, (f j).length := by
    rw [List.length_flatMap, Fin.sum_univ_def]
  rw [h1, h2]
  have hu : ∑ j : Fin m, (Function.update f i l j).length =
      (∑ j ∈ Finset.univ.erase i, (f j).length) + l.length := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hf : ∑ j : Fin m, (f j).length =
      (∑ j ∈ Finset.univ.erase i, (f j).length) + (f i).length := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
  omega

private theorem list_flatMap_map_sum {γ δ : Type} (l : List γ) (g : γ → List δ) (w : δ → ℕ) :
    ((l.flatMap g).map w).sum = (l.map (fun x ↦ ((g x).map w).sum)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [List.map_append, List.sum_append, ih]

private theorem flatMap_update_sum {α : Type} {m : ℕ}
    (f : Fin m → List (List α × List (ScannedRow α))) (i : Fin m)
    (l : List (List α × List (ScannedRow α))) :
    (((List.finRange m).flatMap (Function.update f i l)).map (fun p ↦ p.2.length)).sum +
        ((f i).map (fun p ↦ p.2.length)).sum =
      (((List.finRange m).flatMap f).map (fun p ↦ p.2.length)).sum +
        (l.map (fun p ↦ p.2.length)).sum := by
  have hmap : ∀ g : Fin m → List (List α × List (ScannedRow α)),
      (((List.finRange m).flatMap g).map (fun p ↦ p.2.length)).sum =
        ∑ j : Fin m, ((g j).map (fun p ↦ p.2.length)).sum := by
    intro g
    rw [list_flatMap_map_sum, Fin.sum_univ_def]
  rw [hmap, hmap]
  have hu : ∑ j : Fin m, ((Function.update f i l j).map (fun p ↦ p.2.length)).sum =
      (∑ j ∈ Finset.univ.erase i, ((f j).map (fun p ↦ p.2.length)).sum) +
        (l.map (fun p ↦ p.2.length)).sum := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hf : ∑ j : Fin m, ((f j).map (fun p ↦ p.2.length)).sum =
      (∑ j ∈ Finset.univ.erase i, ((f j).map (fun p ↦ p.2.length)).sum) +
        ((f i).map (fun p ↦ p.2.length)).sum := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
  omega

private theorem hashTableInv_insert {α : Type} [DecidableEq α] {m : ℕ}
    (h : List α → Fin m) (allKeys : Finset (List α))
    {seen : List (ScannedRow α)} {tbl : Fin m → List (List α × List (ScannedRow α))}
    (hinv : HashTableInv h allKeys seen tbl) (sr : ScannedRow α) (hsr : sr.evidence ∈ allKeys) :
    HashTableInv h allKeys (sr :: seen) (insertHashTableM h tbl sr).ret := by
  rcases hinv with ⟨hnd, hslot, hmem, hcov, hlen, hsum⟩
  have hret : (insertHashTableM h tbl sr).ret =
      Function.update tbl (h sr.evidence) (insertChainM sr (tbl (h sr.evidence))).ret := rfl
  rw [hret]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro slot
    by_cases hs : slot = h sr.evidence
    · subst hs; rw [Function.update_self]; exact insertChainM_nodup sr (hnd _)
    · rw [Function.update_of_ne hs]; exact hnd slot
  · intro slot kv hkv
    rcases kv with ⟨k, bs⟩
    by_cases hs : slot = h sr.evidence
    · subst hs
      rw [Function.update_self, insertChainM_mem_iff sr (hnd _)] at hkv
      rcases hkv with ⟨-, hm⟩ | ⟨rfl, ⟨-, rfl⟩ | ⟨bs₀, -, rfl⟩⟩
      · exact hslot _ _ hm
      · exact ⟨rfl, hsr, by simp⟩
      · exact ⟨rfl, hsr, by simp⟩
    · rw [Function.update_of_ne hs] at hkv
      exact hslot slot _ hkv
  · intro slot kv hkv b hb
    rcases kv with ⟨k, bs⟩
    by_cases hs : slot = h sr.evidence
    · subst hs
      rw [Function.update_self, insertChainM_mem_iff sr (hnd _)] at hkv
      rcases hkv with ⟨-, hm⟩ | ⟨rfl, ⟨-, rfl⟩ | ⟨bs₀, hm, rfl⟩⟩
      · have h1 := hmem _ _ hm b hb
        exact ⟨List.mem_cons_of_mem sr h1.1, h1.2⟩
      · simp only [List.mem_singleton] at hb; subst hb
        exact ⟨List.mem_cons_self, rfl⟩
      · rcases List.mem_cons.mp hb with rfl | hb₀
        · exact ⟨List.mem_cons_self, rfl⟩
        · have h1 := hmem _ _ hm b hb₀
          exact ⟨List.mem_cons_of_mem sr h1.1, h1.2⟩
    · rw [Function.update_of_ne hs] at hkv
      have h1 := hmem slot _ hkv b hb
      exact ⟨List.mem_cons_of_mem sr h1.1, h1.2⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb_seen
    · rw [Function.update_self]
      by_cases hk : b.evidence ∈ (tbl (h b.evidence)).map Prod.fst
      · rcases List.mem_map.mp hk with ⟨⟨k₀, bs₀⟩, hm₀, hk₀⟩
        dsimp at hk₀; subst hk₀
        refine ⟨b :: bs₀, ?_, List.mem_cons_self⟩
        rw [insertChainM_mem_iff b (hnd _)]
        exact Or.inr ⟨rfl, Or.inr ⟨bs₀, hm₀, rfl⟩⟩
      · refine ⟨[b], ?_, List.mem_cons_self⟩
        rw [insertChainM_mem_iff b (hnd _)]
        exact Or.inr ⟨rfl, Or.inl ⟨hk, rfl⟩⟩
    · rcases hcov b hb_seen with ⟨bs₀, hm₀, hb₀⟩
      by_cases hs : h b.evidence = h sr.evidence
      · rw [hs, Function.update_self]
        by_cases heq : b.evidence = sr.evidence
        · rw [heq] at hm₀ ⊢
          refine ⟨sr :: bs₀, ?_, List.mem_cons_of_mem sr hb₀⟩
          rw [insertChainM_mem_iff sr (hnd _)]
          exact Or.inr ⟨rfl, Or.inr ⟨bs₀, hs ▸ hm₀, rfl⟩⟩
        · refine ⟨bs₀, ?_, hb₀⟩
          rw [insertChainM_mem_iff sr (hnd _)]
          exact Or.inl ⟨heq, hs ▸ hm₀⟩
      · rw [Function.update_of_ne hs]
        exact ⟨bs₀, hm₀, hb₀⟩
  · have hupd := flatMap_update_length tbl (h sr.evidence)
      (insertChainM sr (tbl (h sr.evidence))).ret
    have hle := insertChainM_length_le sr (tbl (h sr.evidence))
    simp only [List.length_cons]
    omega
  · have hupd := flatMap_update_sum tbl (h sr.evidence)
      (insertChainM sr (tbl (h sr.evidence))).ret
    have hsm := insertChainM_sum_length sr (tbl (h sr.evidence))
    simp only [List.length_cons]
    omega

private theorem buildHashTableAuxM_inv_and_time {α : Type} [DecidableEq α] {m : ℕ}
    (h : List α → Fin m) (allKeys : Finset (List α))
    (rem seen : List (ScannedRow α))
    (tbl : Fin m → List (List α × List (ScannedRow α)))
    (hinv : HashTableInv h allKeys seen tbl)
    (hrem : ∀ sr ∈ rem, sr.evidence ∈ allKeys) :
    HashTableInv h allKeys (rem.reverse ++ seen) (buildHashTableAuxM h tbl rem).ret ∧
    (buildHashTableAuxM h tbl rem).time ≤
      (rem.map (fun sr ↦
        (2 * sr.evidence.length + 3) +
        ((allKeys.erase sr.evidence).filter (fun k ↦ h k = h sr.evidence)).card *
          (sr.evidence.length + 1))).sum := by
  induction rem generalizing seen tbl with
  | nil =>
    simpa [buildHashTableAuxM] using hinv
  | cons sr rest ih =>
    have hsr : sr.evidence ∈ allKeys := hrem sr List.mem_cons_self
    have hinv' := hashTableInv_insert h allKeys hinv sr hsr
    rcases ih (sr :: seen) (insertHashTableM h tbl sr).ret hinv'
      (fun x hx ↦ hrem x (List.mem_cons_of_mem sr hx)) with ⟨hinv_end, htime_rest⟩
    have hfilter_le :
        ((tbl (h sr.evidence)).filter (fun p ↦ decide (p.1 ≠ sr.evidence))).length ≤
          ((allKeys.erase sr.evidence).filter (fun k ↦ h k = h sr.evidence)).card := by
      have hnd_slot := hinv.1 (h sr.evidence)
      have hsub_keys :
          (((tbl (h sr.evidence)).filter (fun p ↦ decide (p.1 ≠ sr.evidence))).map
            Prod.fst).Nodup := by
        have h1 : (((tbl (h sr.evidence)).filter (fun p ↦ decide (p.1 ≠ sr.evidence))).map
            Prod.fst).Sublist ((tbl (h sr.evidence)).map Prod.fst) :=
          (List.filter_sublist).map Prod.fst
        exact h1.nodup hnd_slot
      have hlen_eq :
          ((tbl (h sr.evidence)).filter (fun p ↦ decide (p.1 ≠ sr.evidence))).length =
            ((((tbl (h sr.evidence)).filter (fun p ↦ decide (p.1 ≠ sr.evidence))).map
              Prod.fst).toFinset).card := by
        rw [List.toFinset_card_of_nodup hsub_keys, List.length_map]
      rw [hlen_eq]
      refine Finset.card_le_card ?_
      intro k hk
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
      rcases hk with ⟨⟨k', bs⟩, ⟨hm, hne⟩, rfl⟩
      rcases hinv.2.1 (h sr.evidence) (k', bs) hm with ⟨hslot, hallk, -⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hallk⟩, hslot⟩
    have hstep_time : (insertHashTableM h tbl sr).time ≤
        (2 * sr.evidence.length + 3) +
          ((allKeys.erase sr.evidence).filter (fun k ↦ h k = h sr.evidence)).card *
            (sr.evidence.length + 1) := by
      simp only [insertHashTableM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have hch := insertChainM_time_le sr (tbl (h sr.evidence))
      have hmul : ((tbl (h sr.evidence)).filter (fun p ↦ decide (p.1 ≠ sr.evidence))).length *
          (sr.evidence.length + 1) ≤
          ((allKeys.erase sr.evidence).filter (fun k ↦ h k = h sr.evidence)).card *
            (sr.evidence.length + 1) := Nat.mul_le_mul_right _ hfilter_le
      omega
    refine ⟨by simpa [buildHashTableAuxM, List.reverse_cons, List.append_assoc] using hinv_end, ?_⟩
    simp only [buildHashTableAuxM, TimeM.time_bind, List.map_cons, List.sum_cons]
    omega

/-- Functional correctness of `pipelineHashM` for ANY hash function `h : List α → Fin m`:
it succeeds iff the input is guard-measurable, and on success returns the maximal feasible
quotient admission map. -/
theorem pipelineHashM_correct {α V : Type} [DecidableEq α] [DecidableEq V] {m : ℕ}
    (h : List α → Fin m) (rows : List (EncodedRow α V)) :
    ((∃ tbl, (pipelineHashM h rows).ret = .ok tbl) ↔
      (toQuotientAdmissionInput rows).IsGuardMeasurable) ∧
    ∀ tbl, (pipelineHashM h rows).ret = .ok tbl →
      let I := toQuotientAdmissionInput rows
      I.IsMaximalFeasible (fun A ↦ lookupDecision tbl (I.evidence A.nonempty.choose)) := by
  let scanned := (scanAllRowsM rows).ret
  let allKeys : Finset (List α) := (rows.map EncodedRow.evidence).toFinset
  have h0 : HashTableInv h allKeys [] (fun _ : Fin m ↦ []) := by
    have hnil : (List.finRange m).flatMap
        (fun _ : Fin m ↦ ([] : List (List α × List (ScannedRow α)))) = [] :=
      List.flatMap_eq_nil_iff.mpr (by simp)
    refine ⟨fun _ ↦ List.nodup_nil, by simp, by simp, by simp, by simp [hnil], by simp [hnil]⟩
  have hrem : ∀ sr ∈ scanned, sr.evidence ∈ allKeys := by
    intro sr hsr
    have hm : sr.evidence ∈ scanned.map ScannedRow.evidence := List.mem_map.mpr ⟨sr, hsr, rfl⟩
    rw [scanAllRowsM_ret_map_evidence] at hm
    exact List.mem_toFinset.mpr hm
  have hinv_end := (buildHashTableAuxM_inv_and_time h allKeys scanned [] _ h0 hrem).1
  rcases hinv_end with ⟨hnd, hslot, hmem, hcov, -, -⟩
  let buckets := (collectSlotsM (buildHashTableAuxM h (fun _ ↦ []) scanned).ret).ret
  have hbc : ScannedBucketsCorrect rows buckets := by
    have hbuckets_eq : buckets =
        (List.finRange m).flatMap (buildHashTableAuxM h (fun _ ↦ []) scanned).ret := rfl
    have hnd_all : (buckets.map Prod.fst).Nodup := by
      rw [hbuckets_eq, List.map_flatMap]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro slot _
        exact hnd slot
      · refine (List.nodup_finRange m).imp_of_mem ?_
        intro s₁ s₂ _ _ hne k hk₁ hk₂
        rcases List.mem_map.mp hk₁ with ⟨kv₁, hkv₁, rfl⟩
        rcases List.mem_map.mp hk₂ with ⟨kv₂, hkv₂, heq⟩
        have hs₁ := (hslot s₁ kv₁ hkv₁).1
        have hs₂ := (hslot s₂ kv₂ hkv₂).1
        rw [heq] at hs₂
        exact hne (hs₁.symm.trans hs₂)
    have hne_all : ∀ kv ∈ buckets, kv.2 ≠ [] := by
      intro kv hkv
      rw [hbuckets_eq, List.mem_flatMap] at hkv
      rcases hkv with ⟨slot, -, hm⟩
      exact (hslot slot kv hm).2.2
    have hall_rows : ∀ kv ∈ buckets, ∀ b ∈ kv.2,
        ∃ hlt : b.rowIdx < rows.length,
          b.evidence = kv.1 ∧ b.evidence = rows[b.rowIdx].evidence ∧
          b.label = rows[b.rowIdx].label ∧
          b.suppVal = rows[b.rowIdx].toWitnessHypergraph.supp ∧
          b.particVal = rows[b.rowIdx].toWitnessHypergraph.partic ∧
          b.certAdmVal = rows[b.rowIdx].certAdm ∧
          b.resCompatVal = rows[b.rowIdx].resCompat ∧
          b.resAdmVal = rows[b.rowIdx].resAdm := by
      intro kv hkv b hb
      rw [hbuckets_eq, List.mem_flatMap] at hkv
      rcases hkv with ⟨slot, -, hm⟩
      rcases hmem slot kv hm b hb with ⟨hb_seen, hbev⟩
      have hb_sc : b ∈ scanned := by simpa using hb_seen
      rcases List.mem_iff_getElem.mp hb_sc with ⟨i, hi, rfl⟩
      have hi' : i < rows.length := by
        simpa [scanned, scanAllRowsM_ret_length] using hi
      have hget := scanAllRowsM_ret_getElem rows ⟨i, hi'⟩
      change scanned[i]'hi = _ at hget
      rw [hget] at hbev ⊢
      exact ⟨hi', hbev, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hcov_rows : ∀ i : Fin rows.length,
        ∃ bs, (rows[i].evidence, bs) ∈ buckets ∧ ∃ b ∈ bs, b.rowIdx = i.1 := by
      intro i
      have hi_sc : i.1 < scanned.length := by
        simp [scanned, scanAllRowsM_ret_length]
      let b := scanned[i.1]'hi_sc
      have hb_eq := scanAllRowsM_ret_getElem rows i
      have hb_seen : b ∈ scanned.reverse ++ [] := by simp [b]
      rcases hcov b hb_seen with ⟨bs, hm_bs, hb_bs⟩
      have hbev : b.evidence = rows[i].evidence := congrArg ScannedRow.evidence hb_eq
      have hbidx : b.rowIdx = i.1 := congrArg ScannedRow.rowIdx hb_eq
      rw [hbev] at hm_bs
      refine ⟨bs, ?_, b, hb_bs, hbidx⟩
      rw [hbuckets_eq, List.mem_flatMap]
      exact ⟨h rows[i].evidence, List.mem_finRange _, hm_bs⟩
    exact ⟨hnd_all, hne_all, hall_rows, hcov_rows⟩
  have hret_eq : (pipelineHashM h rows).ret = (finishAdmissionM buckets).ret := rfl
  refine ⟨?_, ?_⟩
  · simp only [hret_eq]
    exact finishAdmissionM_ok_iff hbc
  · intro tbl hok
    rw [hret_eq] at hok
    exact finishAdmissionM_feasible_maximal hbc hok

/-- **Theorem 3 (Complexity — Expected `O(B + I + n)` time via 2-universal hashing).**
For any hash family `hash : Seed → List α → Fin m` over `[Fintype Seed]` that is 2-universal on
the finite set of distinct evidence keys appearing in `rows`, with `0 < m` and `n ≤ m`, the
expected running time of `BuildAtoms` followed by `QuotientAdmission` satisfies
`𝔼[time] ≤ 3 * B + 2 * I + 10 * n + m + 3`. When `m = max n 1`, this is
`≤ 3 * B + 2 * I + 11 * n + 4 = O(B + I + n)`. -/
theorem expected_time_pipelineHashM {α V Seed : Type}
    [DecidableEq α] [DecidableEq V] [Fintype Seed]
    {m : ℕ} (hm_pos : 0 < m)
    {seed : PMF Seed} {hash : Seed → List α → Fin m}
    {rows : List (EncodedRow α V)}
    (hhash : Cslib.Probability.IsTwoUniversal seed
      (fun (s : Seed) (k : { k : List α // k ∈ (rows.map EncodedRow.evidence).toFinset }) ↦
        hash s k.1))
    (hset : HasSetSystemEdges rows) (hload : numRows rows ≤ m) :
    ∑ s : Seed, (seed s).toReal * ((pipelineHashM (hash s) rows).time : ℝ) ≤
      3 * (totalEvidenceLen rows : ℝ) + 2 * (totalIncidenceSize rows : ℝ) +
      10 * (numRows rows : ℝ) + (m : ℝ) + 3 := by
  let scanned := (scanAllRowsM rows).ret
  let allKeys : Finset (List α) := (rows.map EncodedRow.evidence).toFinset
  have hscanned_len : scanned.length = numRows rows := by
    simpa [scanned, numRows] using scanAllRowsM_ret_length rows
  have hrem_all : ∀ sr ∈ scanned, sr.evidence ∈ allKeys := by
    intro sr hsr
    have hm : sr.evidence ∈ scanned.map ScannedRow.evidence := List.mem_map.mpr ⟨sr, hsr, rfl⟩
    rw [scanAllRowsM_ret_map_evidence] at hm
    exact List.mem_toFinset.mpr hm
  have hallKeys_card : allKeys.card ≤ numRows rows := by
    calc allKeys.card ≤ (rows.map EncodedRow.evidence).length := List.toFinset_card_le _
      _ = numRows rows := List.length_map _
  have hsum_seed : ∑ s : Seed, (seed s).toReal = 1 := by
    have h1 : (∑ s : Seed, seed s) = 1 := by
      simpa [tsum_fintype] using seed.tsum_coe
    have hne : ∀ s : Seed, seed s ≠ ⊤ := fun s ↦ seed.apply_ne_top s
    rw [← ENNReal.toReal_sum (fun s _ ↦ hne s), h1, ENNReal.toReal_one]
  have hdet : ∀ s : Seed,
      (pipelineHashM (hash s) rows).time ≤
        2 * totalIncidenceSize rows + 2 * totalEvidenceLen rows + 9 * numRows rows + m + 3 +
        (scanned.map (fun sr ↦
          ((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card *
            (sr.evidence.length + 1))).sum := by
    intro s
    have h0 : HashTableInv (hash s) allKeys [] (fun _ : Fin m ↦ []) := by
      have hnil : (List.finRange m).flatMap
          (fun _ : Fin m ↦ ([] : List (List α × List (ScannedRow α)))) = [] :=
        List.flatMap_eq_nil_iff.mpr (by simp)
      refine ⟨fun _ ↦ List.nodup_nil, by simp, by simp, by simp, by simp [hnil], by simp [hnil]⟩
    rcases buildHashTableAuxM_inv_and_time (hash s) allKeys scanned [] _ h0 hrem_all with
      ⟨hinv_end, hbuild_t⟩
    have hscan_t := scanAllRowsM_time_le hset
    let buckets := (collectSlotsM (buildHashTableAuxM (hash s) (fun _ ↦ []) scanned).ret).ret
    have hfin_t := finishAdmissionM_time_le buckets
    have hbuckets_len : buckets.length ≤ numRows rows := by
      have h1 := hinv_end.2.2.2.2.1
      simpa [buckets, collectSlotsM, hscanned_len] using h1
    have hbuckets_sum : (buckets.map (fun p ↦ p.2.length)).sum = numRows rows := by
      have h1 := hinv_end.2.2.2.2.2
      simpa [buckets, collectSlotsM, hscanned_len] using h1
    have hsplit_sum :
        (scanned.map (fun sr ↦
          (2 * sr.evidence.length + 3) +
          ((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card *
            (sr.evidence.length + 1))).sum =
        2 * totalEvidenceLen rows + 3 * numRows rows +
        (scanned.map (fun sr ↦
          ((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card *
            (sr.evidence.length + 1))).sum := by
      have hlin : ∀ (l : List (ScannedRow α)) (f g : ScannedRow α → ℕ),
          (l.map (fun x ↦ f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons x xs ih => simp [ih]; omega
      have h23 : (scanned.map (fun sr ↦ 2 * sr.evidence.length + 3)).sum =
          2 * totalEvidenceLen rows + 3 * numRows rows := by
        rw [hlin]
        have hlen_ev : (scanned.map (fun sr ↦ 2 * sr.evidence.length)).sum =
            2 * totalEvidenceLen rows := by
          have hm2 : ∀ l : List ℕ, (l.map (2 * ·)).sum = 2 * l.sum := by
            intro l; induction l with | nil => simp | cons a as ih => simp [ih]; omega
          have hmap : scanned.map (fun sr ↦ 2 * sr.evidence.length) =
              ((scanned.map ScannedRow.evidence).map List.length).map (2 * ·) := by
            simp [List.map_map, Function.comp_def]
          rw [hmap, hm2, scanAllRowsM_ret_map_evidence, totalEvidenceLen_eq_sum]
          simp [List.map_map, Function.comp_def]
        have h3 : (scanned.map (fun _ ↦ 3)).sum = 3 * numRows rows := by
          simp [hscanned_len, mul_comm]
        rw [hlen_ev, h3]
      rw [hlin, h23]
    simp only [pipelineHashM, TimeM.time_bind, collectSlotsM, TimeM.time_tick, TimeM.time_pure]
    change (scanAllRowsM rows).time +
      ((buildHashTableAuxM (hash s) (fun _ ↦ []) scanned).time +
        (m + 0 + (finishAdmissionM buckets).time)) ≤ _
    omega
  have hexp_coll :
      ∑ s : Seed, (seed s).toReal *
        ((scanned.map (fun sr ↦
          ((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card *
            (sr.evidence.length + 1))).sum : ℝ) ≤
        (totalEvidenceLen rows : ℝ) + (numRows rows : ℝ) := by
    have hterm : ∀ sr : ScannedRow α, sr.evidence ∈ allKeys →
        ∑ s : Seed, (seed s).toReal *
          (((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card *
            (sr.evidence.length + 1) : ℝ) ≤ (sr.evidence.length : ℝ) + 1 := by
      intro sr hsr
      have hcard_eq : ∀ s : Seed,
          (((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card : ℝ) =
            ∑ k ∈ allKeys.erase sr.evidence,
              if hash s k = hash s sr.evidence then (1 : ℝ) else 0 := by
        intro s
        rw [Finset.sum_boole]
      have h1 :
          ∑ s : Seed, (seed s).toReal *
            (((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card *
              (sr.evidence.length + 1) : ℝ) =
          ((sr.evidence.length : ℝ) + 1) *
            ∑ k ∈ allKeys.erase sr.evidence,
              ∑ s : Seed, if hash s k = hash s sr.evidence then (seed s).toReal else 0 := by
        calc
          _ = ((sr.evidence.length : ℝ) + 1) *
              ∑ s : Seed, (seed s).toReal *
                (((allKeys.erase sr.evidence).filter
                  (fun k ↦ hash s k = hash s sr.evidence)).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun s _ ↦ ?_)
            ring
          _ = ((sr.evidence.length : ℝ) + 1) *
              ∑ s : Seed, ∑ k ∈ allKeys.erase sr.evidence,
                if hash s k = hash s sr.evidence then (seed s).toReal else 0 := by
            congr 1
            refine Finset.sum_congr rfl (fun s _ ↦ ?_)
            rw [hcard_eq s, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ ↦ ?_)
            split_ifs <;> ring
          _ = _ := by rw [Finset.sum_comm]
      rw [h1]
      have hsum_le :
          (∑ k ∈ allKeys.erase sr.evidence,
            ∑ s : Seed, if hash s k = hash s sr.evidence then (seed s).toReal else 0) ≤ 1 := by
        calc
          _ ≤ ∑ _k ∈ allKeys.erase sr.evidence, ((Fintype.card (Fin m) : ℝ)⁻¹) := by
            refine Finset.sum_le_sum (fun k hk ↦ ?_)
            have hmem : k ∈ allKeys := Finset.mem_of_mem_erase hk
            have hne : (⟨k, hmem⟩ : { x : List α // x ∈ allKeys }) ≠ ⟨sr.evidence, hsr⟩ := by
              intro heq
              exact Finset.ne_of_mem_erase hk (congrArg Subtype.val heq)
            convert hhash.sum_ite_le hne
          _ = ((allKeys.erase sr.evidence).card : ℝ) * (m : ℝ)⁻¹ := by
            simp [Fintype.card_fin]
          _ ≤ (m : ℝ) * (m : ℝ)⁻¹ := by
            have hle_nat : (allKeys.erase sr.evidence).card ≤ m :=
              (Finset.card_erase_le).trans (hallKeys_card.trans hload)
            gcongr
          _ = 1 := by
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
            exact mul_inv_cancel₀ hm_ne
      nlinarith
    have hlist_sum : ∀ l : List (ScannedRow α), (∀ sr ∈ l, sr.evidence ∈ allKeys) →
        ∑ s : Seed, (seed s).toReal *
          ((l.map (fun sr ↦
            ((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card *
              (sr.evidence.length + 1))).sum : ℝ) ≤
          (l.map (fun sr ↦ sr.evidence.length)).sum + l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons sr rest ih =>
        have hstep :
            ∑ s : Seed, (seed s).toReal *
              (((sr :: rest).map (fun x ↦
                ((allKeys.erase x.evidence).filter (fun k ↦ hash s k = hash s x.evidence)).card *
                  (x.evidence.length + 1))).sum : ℝ) =
            (∑ s : Seed, (seed s).toReal *
              (((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card *
                (sr.evidence.length + 1) : ℝ)) +
            (∑ s : Seed, (seed s).toReal *
              ((rest.map (fun x ↦
                ((allKeys.erase x.evidence).filter (fun k ↦ hash s k = hash s x.evidence)).card *
                  (x.evidence.length + 1))).sum : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun s _ ↦ ?_)
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          ring
        rw [hstep]
        have ht := hterm sr (hl sr List.mem_cons_self)
        have ihr := ih (fun x hx ↦ hl x (List.mem_cons_of_mem sr hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have hfin := hlist_sum scanned hrem_all
    have hsc_B : (scanned.map (fun sr ↦ sr.evidence.length)).sum = totalEvidenceLen rows := by
      have hmap : scanned.map (fun sr ↦ sr.evidence.length) =
          (scanned.map ScannedRow.evidence).map List.length := by
        simp [List.map_map, Function.comp_def]
      rw [hmap, scanAllRowsM_ret_map_evidence, totalEvidenceLen_eq_sum]
      simp [List.map_map, Function.comp_def]
    rw [hsc_B, hscanned_len] at hfin
    exact hfin
  calc
    ∑ s : Seed, (seed s).toReal * ((pipelineHashM (hash s) rows).time : ℝ)
      ≤ ∑ s : Seed, (seed s).toReal *
          ((2 * totalIncidenceSize rows + 2 * totalEvidenceLen rows + 9 * numRows rows + m + 3 : ℝ)
            + ((scanned.map (fun sr ↦
                ((allKeys.erase sr.evidence).filter
                  (fun k ↦ hash s k = hash s sr.evidence)).card *
                  (sr.evidence.length + 1))).sum : ℝ)) := by
        refine Finset.sum_le_sum (fun s _ ↦ ?_)
        have hnn : 0 ≤ (seed s).toReal := ENNReal.toReal_nonneg
        have hd : ((pipelineHashM (hash s) rows).time : ℝ) ≤
            (2 * totalIncidenceSize rows + 2 * totalEvidenceLen rows + 9 * numRows rows + m + 3 : ℝ)
            + ((scanned.map (fun sr ↦
                ((allKeys.erase sr.evidence).filter
                  (fun k ↦ hash s k = hash s sr.evidence)).card *
                  (sr.evidence.length + 1))).sum : ℝ) := by
          exact_mod_cast hdet s
        exact mul_le_mul_of_nonneg_left hd hnn
    _ = (2 * totalIncidenceSize rows + 2 * totalEvidenceLen rows + 9 * numRows rows + m + 3 : ℝ) *
          (∑ s : Seed, (seed s).toReal) +
        ∑ s : Seed, (seed s).toReal *
          ((scanned.map (fun sr ↦
            ((allKeys.erase sr.evidence).filter (fun k ↦ hash s k = hash s sr.evidence)).card *
              (sr.evidence.length + 1))).sum : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun s _ ↦ by ring)
    _ ≤ _ := by
        rw [hsum_seed, mul_one]
        linarith

/-- **Theorem 3 (Complexity — Space bound for hashing pipeline).**
With table size `m ≤ 2 * max n 1`, the hashing pipeline uses `O(B + I + n)` space. -/
theorem hashPipelineSpace_le {α V : Type} {m : ℕ} {rows : List (EncodedRow α V)}
    (hm : m ≤ 2 * max (numRows rows) 1) :
    hashPipelineSpace m rows ≤
      totalEvidenceLen rows + totalIncidenceSize rows + 6 * numRows rows + 2 := by
  unfold hashPipelineSpace
  omega

/-- Prefix-free encoding of variable-length bit lists of length `≤ L` into
`Cslib.BitString (L + 1)`: places a sentinel `true` bit immediately after the list and pads the
remainder with `false`. -/
def padBitString (L : ℕ) (bs : List Bool) : Cslib.BitString (L + 1) :=
  fun i ↦
    if h : i.1 < bs.length then bs[i.1]
    else decide (i.1 = bs.length)

private theorem padBitString_injective (L : ℕ) :
    Function.Injective (fun k : { bs : List Bool // bs.length ≤ L } ↦ padBitString L k.1) := by
  rintro ⟨bs₁, h₁⟩ ⟨bs₂, h₂⟩ heq
  apply Subtype.ext
  have hlen : bs₁.length = bs₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hval := congrFun heq ⟨bs₂.length, Nat.lt_succ_of_le h₂⟩
      simp only [padBitString, lt_irrefl, ↓reduceDIte, decide_true] at hval
      have hnot : ¬ bs₂.length < bs₁.length := by omega
      have hne' : bs₂.length ≠ bs₁.length := by omega
      simp [hnot, hne'] at hval
    · have hval := congrFun heq ⟨bs₁.length, Nat.lt_succ_of_le h₁⟩
      simp only [padBitString, lt_irrefl, ↓reduceDIte, decide_true] at hval
      have hnot : ¬ bs₁.length < bs₂.length := by omega
      have hne' : bs₁.length ≠ bs₂.length := by omega
      simp [hnot, hne'] at hval
  refine List.ext_getElem hlen (fun i hi₁ hi₂ ↦ ?_)
  dsimp at hi₁ hi₂
  have hval := congrFun heq ⟨i, by omega⟩
  simpa [padBitString, hi₁, hi₂] using hval

/-- Explicit 2-universal hash function on bounded-length binary lists (`List Bool`), built from
`Cslib.BitString.LinearHash.hash` via `padBitString` and `Cslib.BitString.equivFin`. -/
def boundedBitListHash (L b : ℕ) (seed : Fin b → Cslib.BitString (L + 1)) (bs : List Bool) :
    Fin (2 ^ b) :=
  Cslib.BitString.equivFin b (Cslib.BitString.LinearHash.hash seed (padBitString L bs))

/-- Concrete 2-universality of `boundedBitListHash L b` on all binary lists of length `≤ L`,
derived directly from `Cslib.BitString.LinearHash.isTwoUniversal`. -/
theorem isTwoUniversal_boundedBitListHash (L b : ℕ) :
    Cslib.Probability.IsTwoUniversal
      (Cslib.Probability.PMF.uniformOfFintype (Fin b → Cslib.BitString (L + 1)))
      (fun seed (k : { bs : List Bool // bs.length ≤ L }) ↦ boundedBitListHash L b seed k.1) := by
  have hbase :=
    (Cslib.BitString.LinearHash.isTwoUniversal (L + 1) b).precompose (padBitString_injective L)
  intro x y hxy
  have hset :
      {s : Fin b → Cslib.BitString (L + 1) |
        boundedBitListHash L b s x.1 = boundedBitListHash L b s y.1} =
      {s : Fin b → Cslib.BitString (L + 1) |
        Cslib.BitString.LinearHash.hash s (padBitString L x.1) =
          Cslib.BitString.LinearHash.hash s (padBitString L y.1)} := by
    ext s
    exact (Cslib.BitString.equivFin b).injective.eq_iff
  have hcard : Fintype.card (Fin (2 ^ b)) = Fintype.card (Cslib.BitString b) := by
    simp [Fintype.card_fin]
  rw [hset, hcard]
  exact hbase x y hxy

/-- **Concrete instantiation of Theorem 3 (Hashing) via `Cslib.BitString.LinearHash`.**
For any binary-encoded input `rows : List (EncodedRow Bool V)` with `HasSetSystemEdges rows` and
table capacity `n ≤ 2 ^ b`, `pipelineHashM` instantiated with `boundedBitListHash` runs in expected
time `≤ 3 * B + 2 * I + 10 * n + 2^b + 3` with no abstract hash-family hypothesis. -/
theorem expected_time_pipelineHashM_linearHash {V : Type} [DecidableEq V]
    {b : ℕ} {rows : List (EncodedRow Bool V)}
    (hset : HasSetSystemEdges rows) (hload : numRows rows ≤ 2 ^ b) :
    let L := maxEvidenceLen rows
    let seed := Cslib.Probability.PMF.uniformOfFintype (Fin b → Cslib.BitString (L + 1))
    ∑ s, (seed s).toReal * ((pipelineHashM (boundedBitListHash L b s) rows).time : ℝ) ≤
      3 * (totalEvidenceLen rows : ℝ) + 2 * (totalIncidenceSize rows : ℝ) +
      10 * (numRows rows : ℝ) + ((2 ^ b : ℕ) : ℝ) + 3 := by
  intro L seed
  have hm_pos : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
  have hhash : Cslib.Probability.IsTwoUniversal seed
      (fun s (k : { k : List Bool // k ∈ (rows.map EncodedRow.evidence).toFinset }) ↦
        boundedBitListHash L b s k.1) := by
    intro x y hxy
    have hx : x.1.length ≤ L := by
      rcases List.mem_map.mp (List.mem_toFinset.mp x.2) with ⟨r, hr, hreq⟩
      exact hreq ▸ evidence_length_le_maxEvidenceLen hr
    have hy : y.1.length ≤ L := by
      rcases List.mem_map.mp (List.mem_toFinset.mp y.2) with ⟨r, hr, hreq⟩
      exact hreq ▸ evidence_length_le_maxEvidenceLen hr
    have hne : (⟨x.1, hx⟩ : { bs : List Bool // bs.length ≤ L }) ≠ ⟨y.1, hy⟩ := by
      intro h
      exact hxy (Subtype.ext (Subtype.mk.inj h))
    exact isTwoUniversal_boundedBitListHash L b ⟨x.1, hx⟩ ⟨y.1, hy⟩ hne
  exact expected_time_pipelineHashM hm_pos hhash hset hload

end HashingComplexity

end Papers.arxiv_2606_08698
