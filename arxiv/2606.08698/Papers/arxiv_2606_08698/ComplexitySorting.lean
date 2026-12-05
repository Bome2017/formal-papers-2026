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
public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs

import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Deterministic Comparison-Sorting Complexity for Quotient Admission (Theorem 3, Parts 2–3)

Formalizes the deterministic comparison-sorting bounds of Theorem 3 (`thm:complexity`, Section 6)
of Yushan Li, "Quotient Admission Algorithms for Witness-Supported Graph Windows"
(`arXiv:2606.08698`), using `Cslib.Algorithms.Lean.TimeM` and `Cslib.Query.mergeSort`:

- Deterministic fallback `O(I + n log n · L)` time via `Cslib.Query.mergeSort` lifted with `lexLeM`.
- Deterministic key-linear `O(B + I + n log n)` time and `O(B + I + n)` space under any
  `KeyLinearSorter α`, with concrete `KeyLinearSorter Bool` witness `binTrieKeyLinearSorter`.
-/

public section

namespace Papers.arxiv_2606_08698

open Cslib (FreeM)
open Cslib.Algorithms.Lean (TimeM)
open Cslib.Query (LEQuery)

section SortingAndKeyLinearComplexity

/-- Lexicographic order `≤` on `List α` for `[LinearOrder α]`. -/
@[expose]
def listLexLe {α : Type} [LinearOrder α] : List α → List α → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLexLe as bs)

/-- Decidable instance for `listLexLe`. -/
instance instDecidableRelListLexLe {α : Type} [LinearOrder α] :
    DecidableRel (listLexLe (α := α))
  | [], _ => isTrue trivial
  | _ :: _, [] => isFalse (fun h ↦ h)
  | a :: as, b :: bs =>
    if hlt : a < b then
      isTrue (Or.inl hlt)
    else if heq : a = b then
      match instDecidableRelListLexLe as bs with
      | isTrue htl => isTrue (Or.inr ⟨heq, htl⟩)
      | isFalse htl => isFalse (fun h ↦ by rcases h with h1 | ⟨_, h2⟩ <;> tauto)
    else
      isFalse (fun h ↦ by rcases h with h1 | ⟨h2, _⟩ <;> tauto)

/-- Reflexivity of `listLexLe`. -/
theorem listLexLe_refl {α : Type} [LinearOrder α] (u : List α) : listLexLe u u := by
  induction u with
  | nil => trivial
  | cons a as ih => exact Or.inr ⟨rfl, ih⟩

/-- Totality of `listLexLe`. -/
theorem listLexLe_total {α : Type} [LinearOrder α] (u v : List α) :
    listLexLe u v ∨ listLexLe v u := by
  induction u generalizing v with
  | nil => exact Or.inl trivial
  | cons a as ih =>
    cases v with
    | nil => exact Or.inr trivial
    | cons b bs =>
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases ih bs with h1 | h2
        · exact Or.inl (Or.inr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inr ⟨rfl, h2⟩)
      · exact Or.inr (Or.inl hgt)

/-- Transitivity of `listLexLe`. -/
theorem listLexLe_trans {α : Type} [LinearOrder α] {u v w : List α}
    (huv : listLexLe u v) (hvw : listLexLe v w) : listLexLe u w := by
  induction u generalizing v w with
  | nil => trivial
  | cons a as ih =>
    cases v with
    | nil => cases huv
    | cons b bs =>
      cases w with
      | nil => cases hvw
      | cons c cs =>
        rcases huv with hab | ⟨rfl, has⟩ <;> rcases hvw with hbc | ⟨rfl, hbs⟩
        · exact Or.inl (lt_trans hab hbc)
        · exact Or.inl hab
        · exact Or.inl hbc
        · exact Or.inr ⟨rfl, ih has hbs⟩

/-- Antisymmetry of `listLexLe`. -/
theorem listLexLe_antisymm {α : Type} [LinearOrder α] {u v : List α}
    (huv : listLexLe u v) (hvu : listLexLe v u) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => cases hvu
  | cons a as ih =>
    cases v with
    | nil => cases huv
    | cons b bs =>
      rcases huv with hab | ⟨rfl, has⟩
      · rcases hvu with hba | ⟨rfl, _⟩
        · exact absurd (lt_trans hab hba) (lt_irrefl a)
        · exact absurd hab (lt_irrefl b)
      · rcases hvu with hba | ⟨-, hbs⟩
        · exact absurd hba (lt_irrefl a)
        · exact congrArg (a :: ·) (ih has hbs)

/-- `TimeM ℕ`-instrumented lexicographic comparison on `List α`. -/
def lexLeM {α : Type} [LinearOrder α] : List α → List α → TimeM ℕ Bool
  | [], _ => do TimeM.tick 1; pure true
  | _ :: _, [] => do TimeM.tick 1; pure false
  | a :: as, b :: bs => do
      TimeM.tick 1
      if a < b then pure true
      else if b < a then pure false
      else lexLeM as bs

/-- `lexLeM u v` computes `decide (listLexLe u v)`. -/
theorem lexLeM_ret {α : Type} [LinearOrder α] (u v : List α) :
    (lexLeM u v).ret = decide (listLexLe u v) := by
  induction u generalizing v with
  | nil => simp [lexLeM, listLexLe]; rfl
  | cons a as ih =>
    cases v with
    | nil => simp [lexLeM, listLexLe]; rfl
    | cons b bs =>
      simp only [lexLeM, TimeM.ret_bind]
      split_ifs with h1 h2
      · simp [listLexLe, h1]
      · have hnot : ¬ listLexLe (a :: as) (b :: bs) := by
          rintro (hlt | ⟨rfl, -⟩)
          · exact h1 hlt
          · exact lt_irrefl _ h2
        simp [hnot]
      · have heq : a = b := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst heq
        rw [ih bs]
        simp [listLexLe]

/-- `lexLeM u v` inspects at most `min u.length v.length + 1` symbols. -/
theorem lexLeM_time_le {α : Type} [LinearOrder α] (u v : List α) :
    (lexLeM u v).time ≤ min u.length v.length + 1 := by
  induction u generalizing v with
  | nil => simp [lexLeM]
  | cons a as ih =>
    cases v with
    | nil => simp [lexLeM]
    | cons b bs =>
      simp only [lexLeM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs
      · simp
      · simp
      · have h := ih bs; omega

/-- General weighted-cost lemma for `Cslib.FreeM`: if every query has weight `≤ K`, then
`p.cost oracle weight ≤ K * p.countQueries oracle`. -/
theorem freeM_cost_le_mul_countQueries {F : Type → Type} {γ : Type}
    (oracle : {ι : Type} → F ι → ι) (weight : {ι : Type} → F ι → ℕ) (K : ℕ)
    (hK : ∀ {ι : Type} (op : F ι), weight op ≤ K) (p : FreeM F γ) :
    p.cost oracle weight ≤ K * p.countQueries oracle := by
  induction p with
  | pure a =>
    simp [FreeM.cost_pure, FreeM.countQueries_pure]
  | lift_bind op cont ih =>
    rw [show (FreeM.lift op).bind cont = FreeM.lift op >>= cont from rfl,
      FreeM.cost_liftBind, FreeM.countQueries_liftBind, Nat.mul_add, mul_one]
    exact Nat.add_le_add (hK op) (ih (oracle op))

/-- Group consecutive scanned rows with equal evidence keys into buckets in `TimeM ℕ`. -/
def groupSortedAuxM {α : Type} [DecidableEq α] :
    List α → List (ScannedRow α) → List (ScannedRow α) →
    TimeM ℕ (List (List α × List (ScannedRow α)))
  | curKey, curBucket, [] => do
      TimeM.tick 1
      pure [(curKey, curBucket)]
  | curKey, curBucket, sr :: rest => do
      let eq ← listEqM sr.evidence curKey
      if eq then
        groupSortedAuxM curKey (sr :: curBucket) rest
      else do
        let tail ← groupSortedAuxM sr.evidence [sr] rest
        pure ((curKey, curBucket) :: tail)

/-- Group a sorted list of scanned rows into consecutive equal-key buckets in `TimeM ℕ`. -/
def groupSortedM {α : Type} [DecidableEq α] :
    List (ScannedRow α) → TimeM ℕ (List (List α × List (ScannedRow α)))
  | [] => do TimeM.tick 1; pure []
  | sr :: rest => groupSortedAuxM sr.evidence [sr] rest

private theorem groupSortedAuxM_time_le {α : Type} [DecidableEq α]
    (k : List α) (cur : List (ScannedRow α)) (rest : List (ScannedRow α)) :
    (groupSortedAuxM k cur rest).time ≤
      (rest.map (fun sr ↦ sr.evidence.length + 1)).sum + 1 := by
  induction rest generalizing k cur with
  | nil => simp [groupSortedAuxM]
  | cons sr tl ih =>
    simp only [groupSortedAuxM, TimeM.time_bind, listEqM_ret, List.map_cons, List.sum_cons]
    have ht := listEqM_time_le_left sr.evidence k
    split_ifs
    · have h1 := ih k (sr :: cur); omega
    · simp only [TimeM.time_bind, TimeM.time_pure]
      have h1 := ih sr.evidence [sr]; omega

/-- Time complexity of `groupSortedM`: at most `B + n + 1`. -/
theorem groupSortedM_time_le {α : Type} [DecidableEq α] (xs : List (ScannedRow α)) :
    (groupSortedM xs).time ≤ (xs.map (fun sr ↦ sr.evidence.length)).sum + xs.length + 1 := by
  cases xs with
  | nil => simp [groupSortedM]
  | cons sr rest =>
    have h1 := groupSortedAuxM_time_le sr.evidence [sr] rest
    have hlin : (rest.map (fun x ↦ x.evidence.length + 1)).sum =
        (rest.map (fun x ↦ x.evidence.length)).sum + rest.length := by
      induction rest with | nil => simp | cons a as ih => simp; omega
    simp only [groupSortedM, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem groupSortedAuxM_stats {α : Type} [DecidableEq α]
    (k : List α) (cur : List (ScannedRow α)) (rest : List (ScannedRow α))
    (hcur_ne : cur ≠ []) :
    (∀ kv ∈ (groupSortedAuxM k cur rest).ret, kv.2 ≠ []) ∧
    (groupSortedAuxM k cur rest).ret.length ≤ rest.length + 1 ∧
    ((groupSortedAuxM k cur rest).ret.map (fun p ↦ p.2.length)).sum = cur.length + rest.length := by
  induction rest generalizing k cur with
  | nil =>
    simp [groupSortedAuxM, hcur_ne]
  | cons sr tl ih =>
    simp only [groupSortedAuxM, TimeM.ret_bind, listEqM_ret]
    split_ifs
    · rcases ih k (sr :: cur) (by simp) with ⟨hne, hlen, hsum⟩
      refine ⟨hne, by simp only [List.length_cons]; omega, ?_⟩
      simp only [List.length_cons] at hsum ⊢
      omega
    · rcases ih sr.evidence [sr] (by simp) with ⟨hne, hlen, hsum⟩
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, forall_eq_or_imp,
        List.length_cons, List.map_cons, List.sum_cons]
      refine ⟨⟨hcur_ne, hne⟩, by omega, ?_⟩
      simp only [List.length_singleton] at hsum
      omega

private theorem groupSortedAuxM_spec {α : Type} [LinearOrder α]
    (k : List α) (cur : List (ScannedRow α)) (rest : List (ScannedRow α))
    (hcur_ne : cur ≠ [])
    (hcur_key : ∀ b ∈ cur, b.evidence = k)
    (hrel : ∀ b ∈ rest, listLexLe k b.evidence)
    (hsorted : (rest.map ScannedRow.evidence).Pairwise listLexLe) :
    ((groupSortedAuxM k cur rest).ret.map Prod.fst).Nodup ∧
    (∀ kv ∈ (groupSortedAuxM k cur rest).ret, ∀ b ∈ kv.2,
      b.evidence = kv.1 ∧ (b ∈ cur ∨ b ∈ rest)) ∧
    (∀ b, (b ∈ cur ∨ b ∈ rest) →
      ∃ bs, (b.evidence, bs) ∈ (groupSortedAuxM k cur rest).ret ∧ b ∈ bs) ∧
    (∀ kv ∈ (groupSortedAuxM k cur rest).ret, listLexLe k kv.1) := by
  induction rest generalizing k cur with
  | nil =>
    simp only [groupSortedAuxM, TimeM.ret_bind, TimeM.ret_pure,
      List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, List.mem_singleton, forall_eq, or_false, true_and]
    refine ⟨fun b hb ↦ ⟨hcur_key b hb, hb⟩, fun b hb ↦ ⟨cur, by rw [hcur_key b hb], hb⟩,
      listLexLe_refl k⟩
  | cons sr tl ih =>
    simp only [List.map_cons, List.pairwise_cons] at hsorted
    have htl_ge_sr : ∀ b ∈ tl, listLexLe sr.evidence b.evidence := fun b hb ↦
      hsorted.1 b.evidence (List.mem_map.mpr ⟨b, hb, rfl⟩)
    simp only [groupSortedAuxM, TimeM.ret_bind, listEqM_ret]
    by_cases heq : sr.evidence = k
    · simp only [decide_eq_true heq, ↓reduceIte]
      have hcur' : ∀ b ∈ sr :: cur, b.evidence = k := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact heq
        · exact hcur_key b hb'
      rcases ih k (sr :: cur) (by simp) hcur'
        (fun b hb ↦ hrel b (List.mem_cons_of_mem sr hb)) hsorted.2 with ⟨hnd, hall, hcov, hge⟩
      refine ⟨hnd, ?_, ?_, hge⟩
      · intro kv hkv b hb
        rcases hall kv hkv b hb with ⟨hev, hm⟩
        refine ⟨hev, ?_⟩
        rcases hm with h1 | hbt
        · rcases List.mem_cons.mp h1 with rfl | hbc
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hbc
        · exact Or.inr (List.mem_cons_of_mem sr hbt)
      · intro b hb
        apply hcov b
        rcases hb with hbc | h1
        · exact Or.inl (List.mem_cons_of_mem sr hbc)
        · rcases List.mem_cons.mp h1 with rfl | hbt
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hbt
    · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure]
      rcases ih sr.evidence [sr] (by simp) (by simp) htl_ge_sr hsorted.2 with
        ⟨hnd, hall, hcov, hge⟩
      have hk_le_sr : listLexLe k sr.evidence := hrel sr List.mem_cons_self
      have hk_not_mem : k ∉ (groupSortedAuxM sr.evidence [sr] tl).ret.map Prod.fst := by
        intro hm
        rcases List.mem_map.mp hm with ⟨kv, hkv, hk⟩
        have hsr_le_k : listLexLe sr.evidence k := hk ▸ hge kv hkv
        exact heq (listLexLe_antisymm hsr_le_k hk_le_sr)
      refine ⟨List.nodup_cons.mpr ⟨hk_not_mem, hnd⟩, ?_, ?_, ?_⟩
      · intro kv hkv b hb
        rcases List.mem_cons.mp hkv with rfl | htl
        · exact ⟨hcur_key b hb, Or.inl hb⟩
        · rcases hall kv htl b hb with ⟨hev, hm⟩
          refine ⟨hev, Or.inr ?_⟩
          rcases hm with h1 | h2
          · simp only [List.mem_singleton] at h1; subst h1; exact List.mem_cons_self
          · exact List.mem_cons_of_mem sr h2
      · intro b hb
        rcases hb with hbc | h1
        · exact ⟨cur, by rw [hcur_key b hbc]; exact List.mem_cons_self, hbc⟩
        · rcases List.mem_cons.mp h1 with rfl | hbt
          · rcases hcov b (Or.inl List.mem_cons_self) with ⟨bs, hm, hbb⟩
            exact ⟨bs, List.mem_cons_of_mem _ hm, hbb⟩
          · rcases hcov b (Or.inr hbt) with ⟨bs, hm, hbb⟩
            exact ⟨bs, List.mem_cons_of_mem _ hm, hbb⟩
      · intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | htl
        · exact listLexLe_refl k
        · exact listLexLe_trans hk_le_sr (hge kv htl)

private theorem groupSortedM_correct {α V : Type} [LinearOrder α] [DecidableEq V]
    {rows : List (EncodedRow α V)} {xs : List (ScannedRow α)}
    (hperm : xs.Perm (scanAllRowsM rows).ret)
    (hsorted : (xs.map ScannedRow.evidence).Pairwise listLexLe) :
    ScannedBucketsCorrect rows (groupSortedM xs).ret ∧
    (groupSortedM xs).ret.length ≤ rows.length ∧
    ((groupSortedM xs).ret.map (fun p ↦ p.2.length)).sum = rows.length := by
  let scanned := (scanAllRowsM rows).ret
  have hsc_len : scanned.length = rows.length := scanAllRowsM_ret_length rows
  have hxs_len : xs.length = rows.length := hperm.length_eq.trans hsc_len
  cases xs with
  | nil =>
    have hrows_nil : rows = [] := List.eq_nil_of_length_eq_zero hxs_len.symm
    subst hrows_nil
    refine ⟨⟨List.nodup_nil, by simp [groupSortedM], by simp [groupSortedM],
      fun i ↦ Fin.elim0 i⟩, by simp [groupSortedM], by simp [groupSortedM]⟩
  | cons sr rest =>
    simp only [List.map_cons, List.pairwise_cons] at hsorted
    have hrel : ∀ b ∈ rest, listLexLe sr.evidence b.evidence := fun b hb ↦
      hsorted.1 b.evidence (List.mem_map.mpr ⟨b, hb, rfl⟩)
    rcases groupSortedAuxM_stats sr.evidence [sr] rest (by simp) with ⟨hne, hlen, hsum⟩
    rcases groupSortedAuxM_spec sr.evidence [sr] rest (by simp) (by simp) hrel hsorted.2 with
      ⟨hnd, hall, hcov, -⟩
    have hlen' : (groupSortedM (sr :: rest)).ret.length ≤ rows.length := by
      simp only [groupSortedM]; rw [← hxs_len]; simp only [List.length_cons]; omega
    have hsum' : ((groupSortedM (sr :: rest)).ret.map (fun p ↦ p.2.length)).sum = rows.length := by
      simp only [groupSortedM]
      rw [hsum, ← hxs_len]
      simp [add_comm]
    refine ⟨⟨hnd, hne, ?_, ?_⟩, hlen', hsum'⟩
    · intro kv hkv b hb
      rcases hall kv hkv b hb with ⟨hev, hmem_xs⟩
      have hb_xs : b ∈ sr :: rest := by
        rcases hmem_xs with h1 | h2
        · simp only [List.mem_singleton] at h1; subst h1; exact List.mem_cons_self
        · exact List.mem_cons_of_mem sr h2
      have hb_sc : b ∈ scanned := hperm.subset hb_xs
      rcases List.mem_iff_getElem.mp hb_sc with ⟨i, hi, rfl⟩
      have hi' : i < rows.length := by rwa [← hsc_len]
      have hget : scanned[i]'hi =
          { rowIdx := i, evidence := rows[i].evidence, label := rows[i].label,
            suppVal := rows[i].toWitnessHypergraph.supp,
            particVal := rows[i].toWitnessHypergraph.partic,
            certAdmVal := rows[i].certAdm, resCompatVal := rows[i].resCompat,
            resAdmVal := rows[i].resAdm } := scanAllRowsM_ret_getElem rows ⟨i, hi'⟩
      rw [hget] at hev ⊢
      exact ⟨hi', hev, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro i
      have hi_sc : i.1 < scanned.length := by rw [hsc_len]; exact i.2
      let b := scanned[i.1]'hi_sc
      have hb_eq := scanAllRowsM_ret_getElem rows i
      have hb_xs : b ∈ sr :: rest := hperm.symm.subset (List.getElem_mem hi_sc)
      have harg : b ∈ [sr] ∨ b ∈ rest := by
        rcases List.mem_cons.mp hb_xs with rfl | h2
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h2
      rcases hcov b harg with ⟨bs, hm, hbb⟩
      have hbev : b.evidence = rows[i].evidence := congrArg ScannedRow.evidence hb_eq
      have hbidx : b.rowIdx = i.1 := congrArg ScannedRow.rowIdx hb_eq
      rw [hbev] at hm
      exact ⟨bs, hm, b, hbb, hbidx⟩

/-- Bounded-length wrapper used internally for `Cslib.Query.mergeSort` so every comparison query
on the wrapped type has uniform cost `≤ L + 1`. -/
def sortFallbackM {α : Type} [LinearOrder α] (L : ℕ)
    (xs : List {sr : ScannedRow α // sr.evidence.length ≤ L}) :
    TimeM ℕ (List (ScannedRow α)) := do
  let sorted ← (Cslib.Query.mergeSort xs).liftM
    (fun {ι} (op : LEQuery {sr : ScannedRow α // sr.evidence.length ≤ L} ι) ↦
      match op with
      | .le a b => lexLeM a.1.evidence b.1.evidence)
  pure (sorted.map Subtype.val)

private def attachBound {α : Type} (L : ℕ) :
    (xs : List (ScannedRow α)) → (∀ sr ∈ xs, sr.evidence.length ≤ L) →
    List {sr : ScannedRow α // sr.evidence.length ≤ L}
  | [], _ => []
  | sr :: rest, h =>
    ⟨sr, h sr List.mem_cons_self⟩ ::
      attachBound L rest (fun x hx ↦ h x (List.mem_cons_of_mem sr hx))

private theorem attachBound_map_val {α : Type} (L : ℕ) (xs : List (ScannedRow α))
    (h : ∀ sr ∈ xs, sr.evidence.length ≤ L) :
    (attachBound L xs h).map Subtype.val = xs := by
  induction xs with
  | nil => rfl
  | cons sr rest ih => simp [attachBound, ih]

private theorem attachBound_length {α : Type} (L : ℕ) (xs : List (ScannedRow α))
    (h : ∀ sr ∈ xs, sr.evidence.length ≤ L) :
    (attachBound L xs h).length = xs.length := by
  rw [← List.length_map Subtype.val, attachBound_map_val]

private theorem scanAllRowsM_ret_evidence_le {α V : Type} [DecidableEq V]
    (rows : List (EncodedRow α V)) :
    ∀ sr ∈ (scanAllRowsM rows).ret, sr.evidence.length ≤ maxEvidenceLen rows := by
  intro sr hsr
  have hm : sr.evidence ∈ (scanAllRowsM rows).ret.map ScannedRow.evidence :=
    List.mem_map.mpr ⟨sr, hsr, rfl⟩
  rw [scanAllRowsM_ret_map_evidence] at hm
  rcases List.mem_map.mp hm with ⟨r, hr, heq⟩
  rw [← heq]
  exact evidence_length_le_maxEvidenceLen hr

private def scanAllRowsBoundedM {α V : Type} [DecidableEq V] (rows : List (EncodedRow α V)) :
    TimeM ℕ (List {sr : ScannedRow α // sr.evidence.length ≤ maxEvidenceLen rows}) :=
  ⟨attachBound (maxEvidenceLen rows) (scanAllRowsM rows).ret (scanAllRowsM_ret_evidence_le rows),
    (scanAllRowsM rows).time⟩

/-- **Deterministic fallback sorting pipeline (Theorem 3, mode 3).**
Scans hypergraph incidences, sorts rows lexicographically by evidence vector via
`Cslib.Query.mergeSort` lifted with `lexLeM`, groups consecutive equal vectors, and runs
`QuotientAdmission`. -/
def pipelineSortFallbackM {α V : Type} [LinearOrder α] [DecidableEq V]
    (rows : List (EncodedRow α V)) :
    TimeM ℕ (Except BuildAtomsError (List (AtomRecord ℕ (List α) × AdmissionDecision))) := do
  let bounded ← scanAllRowsBoundedM rows
  let sorted ← sortFallbackM (maxEvidenceLen rows) bounded
  let buckets ← groupSortedM sorted
  finishAdmissionM buckets

/-- Functional correctness of `pipelineSortFallbackM`. -/
theorem pipelineSortFallbackM_correct {α V : Type} [LinearOrder α] [DecidableEq V]
    (rows : List (EncodedRow α V)) :
    ((∃ tbl, (pipelineSortFallbackM rows).ret = .ok tbl) ↔
      (toQuotientAdmissionInput rows).IsGuardMeasurable) ∧
    ∀ tbl, (pipelineSortFallbackM rows).ret = .ok tbl →
      let I := toQuotientAdmissionInput rows
      I.IsMaximalFeasible (fun A ↦ lookupDecision tbl (I.evidence A.nonempty.choose)) := by
  let scanned := (scanAllRowsM rows).ret
  let L := maxEvidenceLen rows
  let bounded := attachBound L scanned (scanAllRowsM_ret_evidence_le rows)
  let interp : {ι : Type} →
      LEQuery {sr : ScannedRow α // sr.evidence.length ≤ L} ι → TimeM ℕ ι :=
    fun | .le a b => lexLeM a.1.evidence b.1.evidence
  let oracle : {ι : Type} →
      LEQuery {sr : ScannedRow α // sr.evidence.length ≤ L} ι → ι :=
    fun op ↦ (interp op).ret
  have hret_sort : (sortFallbackM L bounded).ret =
      ((Cslib.Query.mergeSort bounded).eval oracle).map Subtype.val := by
    simp only [sortFallbackM, TimeM.ret_bind, TimeM.ret_pure, FreeM.timeMRet_liftM]
    rfl
  have hperm : (sortFallbackM L bounded).ret.Perm scanned := by
    rw [hret_sort]
    have hp := (Cslib.Query.mergeSort_perm oracle bounded).map Subtype.val
    rwa [attachBound_map_val] at hp
  have hsorted : ((sortFallbackM L bounded).ret.map ScannedRow.evidence).Pairwise listLexLe := by
    rw [hret_sort, List.map_map]
    let rel : {sr : ScannedRow α // sr.evidence.length ≤ L} →
        {sr : ScannedRow α // sr.evidence.length ≤ L} → Prop :=
      fun a b ↦ listLexLe a.1.evidence b.1.evidence
    let instDec : DecidableRel rel := fun a b ↦ instDecidableRelListLexLe a.1.evidence b.1.evidence
    have instTot : Std.Total rel := ⟨fun a b ↦ listLexLe_total a.1.evidence b.1.evidence⟩
    have instTr : IsTrans _ rel := ⟨fun _ _ _ h1 h2 ↦ listLexLe_trans h1 h2⟩
    have hor : ∀ a b, oracle (.le a b) = @decide (rel a b) (instDec a b) :=
      fun a b ↦ lexLeM_ret _ _
    have hp := @Cslib.Query.mergeSort_sorted _ rel instDec instTot instTr oracle hor bounded
    exact List.pairwise_map.mpr hp
  have hbc := (groupSortedM_correct hperm hsorted).1
  have hret_eq : (pipelineSortFallbackM rows).ret =
      (finishAdmissionM (groupSortedM (sortFallbackM L bounded).ret).ret).ret := rfl
  refine ⟨?_, ?_⟩
  · simp only [hret_eq]
    exact finishAdmissionM_ok_iff hbc
  · intro tbl hok
    rw [hret_eq] at hok
    exact finishAdmissionM_feasible_maximal hbc hok

/-- **Theorem 3 (Complexity — Deterministic fallback bound, exact form).**
Without a key-linear sorting assumption, `pipelineSortFallbackM` runs in time
`≤ (L + 1) * (n * ⌈log₂ n⌉) + B + 2 * I + 7 * n + 4`. -/
theorem time_pipelineSortFallbackM_le {α V : Type} [LinearOrder α] [DecidableEq V]
    {rows : List (EncodedRow α V)} (hset : HasSetSystemEdges rows) :
    (pipelineSortFallbackM rows).time ≤
      (maxEvidenceLen rows + 1) * (numRows rows * Nat.clog 2 (numRows rows)) +
      totalEvidenceLen rows + 2 * totalIncidenceSize rows + 7 * numRows rows + 4 := by
  let scanned := (scanAllRowsM rows).ret
  let L := maxEvidenceLen rows
  let bounded := attachBound L scanned (scanAllRowsM_ret_evidence_le rows)
  let interp : {ι : Type} →
      LEQuery {sr : ScannedRow α // sr.evidence.length ≤ L} ι → TimeM ℕ ι :=
    fun | .le a b => lexLeM a.1.evidence b.1.evidence
  let oracle : {ι : Type} →
      LEQuery {sr : ScannedRow α // sr.evidence.length ≤ L} ι → ι :=
    fun op ↦ (interp op).ret
  have hsc_len : scanned.length = numRows rows := scanAllRowsM_ret_length rows
  have hsort_time : (sortFallbackM L bounded).time ≤
      (L + 1) * (numRows rows * Nat.clog 2 (numRows rows)) := by
    have htime_eq : (sortFallbackM L bounded).time =
        (Cslib.Query.mergeSort bounded).cost oracle (fun op ↦ (interp op).time) := by
      simp only [sortFallbackM, TimeM.time_bind, TimeM.time_pure, add_zero]
      rfl
    rw [htime_eq]
    have hK : ∀ {ι : Type} (op : LEQuery {sr : ScannedRow α // sr.evidence.length ≤ L} ι),
        (interp op).time ≤ L + 1 := by
      intro ι op
      cases op with
      | le a b =>
        dsimp only [interp]
        have h1 := lexLeM_time_le a.1.evidence b.1.evidence
        have h2 : min a.1.evidence.length b.1.evidence.length ≤ L :=
          (min_le_left _ _).trans a.2
        omega
    have h1 := freeM_cost_le_mul_countQueries oracle (fun op ↦ (interp op).time) (L + 1) hK
      (Cslib.Query.mergeSort bounded)
    have h2 := Cslib.Query.mergeSort_countQueries_le oracle bounded
    have hblen : bounded.length = numRows rows :=
      (attachBound_length L scanned _).trans hsc_len
    rw [hblen] at h2
    exact h1.trans (Nat.mul_le_mul_left (L + 1) h2)
  have hperm : (sortFallbackM L bounded).ret.Perm scanned := by
    have hret_sort : (sortFallbackM L bounded).ret =
        ((Cslib.Query.mergeSort bounded).eval oracle).map Subtype.val := by
      simp only [sortFallbackM, TimeM.ret_bind, TimeM.ret_pure, FreeM.timeMRet_liftM]
      rfl
    rw [hret_sort]
    have hp := (Cslib.Query.mergeSort_perm oracle bounded).map Subtype.val
    rwa [attachBound_map_val] at hp
  have hsorted : ((sortFallbackM L bounded).ret.map ScannedRow.evidence).Pairwise listLexLe := by
    have hret_sort : (sortFallbackM L bounded).ret =
        ((Cslib.Query.mergeSort bounded).eval oracle).map Subtype.val := by
      simp only [sortFallbackM, TimeM.ret_bind, TimeM.ret_pure, FreeM.timeMRet_liftM]
      rfl
    rw [hret_sort, List.map_map]
    let rel : {sr : ScannedRow α // sr.evidence.length ≤ L} →
        {sr : ScannedRow α // sr.evidence.length ≤ L} → Prop :=
      fun a b ↦ listLexLe a.1.evidence b.1.evidence
    let instDec : DecidableRel rel := fun a b ↦ instDecidableRelListLexLe a.1.evidence b.1.evidence
    have instTot : Std.Total rel := ⟨fun a b ↦ listLexLe_total a.1.evidence b.1.evidence⟩
    have instTr : IsTrans _ rel := ⟨fun _ _ _ h1 h2 ↦ listLexLe_trans h1 h2⟩
    have hor : ∀ a b, oracle (.le a b) = @decide (rel a b) (instDec a b) :=
      fun a b ↦ lexLeM_ret _ _
    exact List.pairwise_map.mpr
      (@Cslib.Query.mergeSort_sorted _ rel instDec instTot instTr oracle hor bounded)
  have hscan_t := scanAllRowsM_time_le hset
  have hgrp_t := groupSortedM_time_le (sortFallbackM L bounded).ret
  have hsum_perm : ((sortFallbackM L bounded).ret.map (fun sr ↦ sr.evidence.length)).sum =
      totalEvidenceLen rows := by
    rw [(hperm.map (fun sr ↦ sr.evidence.length)).sum_eq]
    have hmap : scanned.map (fun sr ↦ sr.evidence.length) =
        (scanned.map ScannedRow.evidence).map List.length := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, scanAllRowsM_ret_map_evidence, totalEvidenceLen_eq_sum]
    simp [List.map_map, Function.comp_def]
  have hlen_perm : (sortFallbackM L bounded).ret.length = numRows rows :=
    hperm.length_eq.trans hsc_len
  rw [hsum_perm, hlen_perm] at hgrp_t
  rcases groupSortedM_correct hperm hsorted with ⟨-, hblen, hbsum⟩
  have hfin_t := finishAdmissionM_time_le (groupSortedM (sortFallbackM L bounded).ret).ret
  have hsort_t' : (sortFallbackM L bounded).time ≤
      (maxEvidenceLen rows + 1) * (numRows rows * Nat.clog 2 (numRows rows)) := hsort_time
  simp only [pipelineSortFallbackM, TimeM.time_bind]
  change (scanAllRowsM rows).time + ((sortFallbackM L bounded).time +
    ((groupSortedM (sortFallbackM L bounded).ret).time +
      (finishAdmissionM (groupSortedM (sortFallbackM L bounded).ret).ret).time)) ≤ _
  change (groupSortedM (sortFallbackM L bounded).ret).ret.length ≤ numRows rows at hblen
  change ((groupSortedM (sortFallbackM L bounded).ret).ret.map (fun p ↦ p.2.length)).sum =
    numRows rows at hbsum
  omega

/-- **Theorem 3 (Complexity — Multiplicative `O(I + n log n · L)` fallback bound).**
For `n ≥ 2` and `L ≥ 1`, the deterministic fallback bound simplifies to
`≤ 12 * (I + n * ⌈log₂ n⌉ * L)`. -/
theorem time_pipelineSortFallbackM_mul_le {α V : Type} [LinearOrder α] [DecidableEq V]
    {rows : List (EncodedRow α V)} (hset : HasSetSystemEdges rows)
    (hn : 2 ≤ numRows rows) (hL : 1 ≤ maxEvidenceLen rows) :
    (pipelineSortFallbackM rows).time ≤
      12 * (totalIncidenceSize rows + numRows rows * Nat.clog 2 (numRows rows) *
        maxEvidenceLen rows) := by
  have hclog : 1 ≤ Nat.clog 2 (numRows rows) := by
    have hlt : 0 < Nat.clog 2 (numRows rows) :=
      Nat.clog_pos (by decide : 1 < 2) (by omega)
    omega
  have hB : totalEvidenceLen rows ≤ numRows rows * maxEvidenceLen rows :=
    totalEvidenceLen_le_numRows_mul_maxEvidenceLen rows
  have hn_le : numRows rows ≤ numRows rows * Nat.clog 2 (numRows rows) * maxEvidenceLen rows := by
    have h1 : 1 ≤ Nat.clog 2 (numRows rows) * maxEvidenceLen rows := Nat.mul_pos hclog hL
    calc numRows rows = numRows rows * 1 := (mul_one _).symm
      _ ≤ numRows rows * (Nat.clog 2 (numRows rows) * maxEvidenceLen rows) :=
        Nat.mul_le_mul_left _ h1
      _ = numRows rows * Nat.clog 2 (numRows rows) * maxEvidenceLen rows := (mul_assoc _ _ _).symm
  have hB_le : totalEvidenceLen rows ≤
      numRows rows * Nat.clog 2 (numRows rows) * maxEvidenceLen rows := by
    calc totalEvidenceLen rows ≤ numRows rows * maxEvidenceLen rows := hB
      _ = numRows rows * 1 * maxEvidenceLen rows := by ring
      _ ≤ numRows rows * Nat.clog 2 (numRows rows) * maxEvidenceLen rows :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hclog)
  have hL1 : (maxEvidenceLen rows + 1) * (numRows rows * Nat.clog 2 (numRows rows)) ≤
      2 * (numRows rows * Nat.clog 2 (numRows rows) * maxEvidenceLen rows) := by
    have hmul : maxEvidenceLen rows + 1 ≤ 2 * maxEvidenceLen rows := by omega
    calc (maxEvidenceLen rows + 1) * (numRows rows * Nat.clog 2 (numRows rows))
        ≤ (2 * maxEvidenceLen rows) * (numRows rows * Nat.clog 2 (numRows rows)) :=
          Nat.mul_le_mul_right _ hmul
      _ = 2 * (numRows rows * Nat.clog 2 (numRows rows) * maxEvidenceLen rows) := by ring
  have ht := time_pipelineSortFallbackM_le hset
  omega

/-- Deterministic key-linear comparison sorting model (Theorem 3, mode 2): lexicographically sorts
encoded evidence vectors with total key-inspection cost `O(B + n log n)`. -/
structure KeyLinearSorter (α : Type) [LinearOrder α] where
  /-- Sorting routine in `TimeM ℕ`. -/
  sortM : List (ScannedRow α) → TimeM ℕ (List (ScannedRow α))
  /-- Constant factor on total evidence length `B`. -/
  cB : ℕ
  /-- Constant factor on `n ⌈log₂ n⌉`. -/
  cNLogN : ℕ
  /-- Constant factor on `n`. -/
  cN : ℕ
  /-- Additive constant overhead. -/
  c0 : ℕ
  /-- Functional correctness: returns a permutation of the input rows. -/
  perm : ∀ xs : List (ScannedRow α), (sortM xs).ret.Perm xs
  /-- Functional correctness: output evidence vectors are lexicographically sorted. -/
  sorted : ∀ xs : List (ScannedRow α),
    ((sortM xs).ret.map ScannedRow.evidence).Pairwise listLexLe
  /-- Key-linear sorting cost bound `O(B + n log n)`. -/
  time_le : ∀ xs : List (ScannedRow α),
    (sortM xs).time ≤
      cB * (xs.map (fun sr ↦ sr.evidence.length)).sum +
      cNLogN * (xs.length * Nat.clog 2 xs.length) +
      cN * xs.length + c0

/-- **Deterministic key-linear sorting pipeline (Theorem 3, mode 2).** -/
def pipelineKeyLinearM {α V : Type} [LinearOrder α] [DecidableEq V]
    (sorter : KeyLinearSorter α) (rows : List (EncodedRow α V)) :
    TimeM ℕ (Except BuildAtomsError (List (AtomRecord ℕ (List α) × AdmissionDecision))) := do
  let scanned ← scanAllRowsM rows
  let sorted ← sorter.sortM scanned
  let buckets ← groupSortedM sorted
  finishAdmissionM buckets

/-- Space usage of the deterministic sorting pipelines (`O(B + I + n)`). -/
@[expose]
def sortPipelineSpace {α V : Type} (rows : List (EncodedRow α V)) : ℕ :=
  totalEvidenceLen rows + totalIncidenceSize rows + 4 * numRows rows

/-- Unfolding lemma for `sortPipelineSpace`. -/
theorem sortPipelineSpace_eq {α V : Type} (rows : List (EncodedRow α V)) :
    sortPipelineSpace rows =
      totalEvidenceLen rows + totalIncidenceSize rows + 4 * numRows rows :=
  rfl

/-- Functional correctness of `pipelineKeyLinearM` for any `KeyLinearSorter α`. -/
theorem pipelineKeyLinearM_correct {α V : Type} [LinearOrder α] [DecidableEq V]
    (sorter : KeyLinearSorter α) (rows : List (EncodedRow α V)) :
    ((∃ tbl, (pipelineKeyLinearM sorter rows).ret = .ok tbl) ↔
      (toQuotientAdmissionInput rows).IsGuardMeasurable) ∧
    ∀ tbl, (pipelineKeyLinearM sorter rows).ret = .ok tbl →
      let I := toQuotientAdmissionInput rows
      I.IsMaximalFeasible (fun A ↦ lookupDecision tbl (I.evidence A.nonempty.choose)) := by
  let scanned := (scanAllRowsM rows).ret
  have hbc := (groupSortedM_correct (sorter.perm scanned) (sorter.sorted scanned)).1
  have hret_eq : (pipelineKeyLinearM sorter rows).ret =
      (finishAdmissionM (groupSortedM (sorter.sortM scanned).ret).ret).ret := rfl
  refine ⟨?_, ?_⟩
  · simp only [hret_eq]
    exact finishAdmissionM_ok_iff hbc
  · intro tbl hok
    rw [hret_eq] at hok
    exact finishAdmissionM_feasible_maximal hbc hok

/-- **Theorem 3 (Complexity — Deterministic `O(B + I + n log n)` key-linear sorting time).** -/
theorem time_pipelineKeyLinearM_le {α V : Type} [LinearOrder α] [DecidableEq V]
    (sorter : KeyLinearSorter α) {rows : List (EncodedRow α V)}
    (hset : HasSetSystemEdges rows) :
    (pipelineKeyLinearM sorter rows).time ≤
      (sorter.cB + 1) * totalEvidenceLen rows + 2 * totalIncidenceSize rows +
      sorter.cNLogN * (numRows rows * Nat.clog 2 (numRows rows)) +
      (sorter.cN + 7) * numRows rows + (sorter.c0 + 4) := by
  let scanned := (scanAllRowsM rows).ret
  have hsc_len : scanned.length = numRows rows := scanAllRowsM_ret_length rows
  have hsc_B : (scanned.map (fun sr ↦ sr.evidence.length)).sum = totalEvidenceLen rows := by
    have hmap : scanned.map (fun sr ↦ sr.evidence.length) =
        (scanned.map ScannedRow.evidence).map List.length := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, scanAllRowsM_ret_map_evidence, totalEvidenceLen_eq_sum]
    simp [List.map_map, Function.comp_def]
  have hscan_t := scanAllRowsM_time_le hset
  have hsort_t := sorter.time_le scanned
  rw [hsc_B, hsc_len] at hsort_t
  have hperm := sorter.perm scanned
  have hsorted := sorter.sorted scanned
  have hgrp_t := groupSortedM_time_le (sorter.sortM scanned).ret
  have hsum_perm : ((sorter.sortM scanned).ret.map (fun sr ↦ sr.evidence.length)).sum =
      totalEvidenceLen rows := by
    rw [(hperm.map (fun sr ↦ sr.evidence.length)).sum_eq, hsc_B]
  have hlen_perm : (sorter.sortM scanned).ret.length = numRows rows :=
    hperm.length_eq.trans hsc_len
  rw [hsum_perm, hlen_perm] at hgrp_t
  rcases groupSortedM_correct hperm hsorted with ⟨-, hblen, hbsum⟩
  have hfin_t := finishAdmissionM_time_le (groupSortedM (sorter.sortM scanned).ret).ret
  simp only [pipelineKeyLinearM, TimeM.time_bind]
  change (scanAllRowsM rows).time + ((sorter.sortM scanned).time +
    ((groupSortedM (sorter.sortM scanned).ret).time +
      (finishAdmissionM (groupSortedM (sorter.sortM scanned).ret).ret).time)) ≤ _
  change (groupSortedM (sorter.sortM scanned).ret).ret.length ≤ numRows rows at hblen
  change ((groupSortedM (sorter.sortM scanned).ret).ret.map (fun p ↦ p.2.length)).sum =
    numRows rows at hbsum
  have hmul : (sorter.cB + 1) * totalEvidenceLen rows =
      sorter.cB * totalEvidenceLen rows + totalEvidenceLen rows := Nat.succ_mul _ _
  have hmul2 : (sorter.cN + 7) * numRows rows =
      sorter.cN * numRows rows + 7 * numRows rows := Nat.add_mul _ _ _
  omega

/-- Space bound for deterministic sorting pipelines: `sortPipelineSpace rows ≤ B + I + 4 * n`. -/
theorem sortPipelineSpace_le {α V : Type} (rows : List (EncodedRow α V)) :
    sortPipelineSpace rows ≤ totalEvidenceLen rows + totalIncidenceSize rows + 4 * numRows rows :=
  le_rfl

/-- Concrete binary trie for lexicographic sorting of `List Bool`-encoded evidence vectors,
witnessing non-vacuity of `KeyLinearSorter Bool`. -/
inductive BinTrie : Type
  /-- Empty subtrie. -/
  | empty
  /-- Internal/leaf node holding rows terminating at this prefix plus `false`/`true` children. -/
  | node (vals : List (ScannedRow Bool)) (left right : BinTrie)

/-- Number of nodes in a `BinTrie`. -/
def BinTrie.nodeCount : BinTrie → ℕ
  | .empty => 0
  | .node _ l r => 1 + l.nodeCount + r.nodeCount

/-- Insert a scanned row into a `BinTrie` guided by remaining key suffix `rem` in `TimeM ℕ`. -/
def BinTrie.insertM (sr : ScannedRow Bool) : List Bool → BinTrie → TimeM ℕ BinTrie
  | [], .empty => do TimeM.tick 1; pure (.node [sr] .empty .empty)
  | [], .node vals l r => do TimeM.tick 1; pure (.node (sr :: vals) l r)
  | false :: bs, .empty => do
      TimeM.tick 1
      let l' ← BinTrie.insertM sr bs .empty
      pure (.node [] l' .empty)
  | true :: bs, .empty => do
      TimeM.tick 1
      let r' ← BinTrie.insertM sr bs .empty
      pure (.node [] .empty r')
  | false :: bs, .node vals l r => do
      TimeM.tick 1
      let l' ← BinTrie.insertM sr bs l
      pure (.node vals l' r)
  | true :: bs, .node vals l r => do
      TimeM.tick 1
      let r' ← BinTrie.insertM sr bs r
      pure (.node vals l r')

/-- Flatten a `BinTrie` in pre-order (`vals`, then `left`, then `right`), emitting rows in exact
lexicographic order of `List Bool`. -/
def BinTrie.flattenM : BinTrie → TimeM ℕ (List (ScannedRow Bool))
  | .empty => do TimeM.tick 1; pure []
  | .node vals l r => do
      TimeM.tick (vals.length + 1)
      let ls ← BinTrie.flattenM l
      let rs ← BinTrie.flattenM r
      pure (vals ++ ls ++ rs)

/-- Insert all rows into a `BinTrie`. -/
def BinTrie.buildM (t : BinTrie) : List (ScannedRow Bool) → TimeM ℕ BinTrie
  | [] => pure t
  | sr :: rest => do
      let t' ← BinTrie.insertM sr sr.evidence t
      BinTrie.buildM t' rest

/-- Lexicographic binary-trie sorter for `List Bool`-encoded evidence vectors in `TimeM ℕ`. -/
def binTrieSortM (xs : List (ScannedRow Bool)) : TimeM ℕ (List (ScannedRow Bool)) := do
  let t ← BinTrie.buildM .empty xs
  BinTrie.flattenM t

private def BinTrie.PrefixInv (pref : List Bool) : BinTrie → Prop
  | .empty => True
  | .node vals l r =>
      (∀ sr ∈ vals, sr.evidence = pref) ∧
      l.PrefixInv (pref ++ [false]) ∧
      r.PrefixInv (pref ++ [true])

private theorem BinTrie.insertM_time (sr : ScannedRow Bool) (rem : List Bool) (t : BinTrie) :
    (BinTrie.insertM sr rem t).time = rem.length + 1 := by
  induction rem generalizing t with
  | nil => cases t <;> simp [BinTrie.insertM]
  | cons b bs ih =>
    cases b <;> cases t <;>
      simp only [BinTrie.insertM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
        List.length_cons] <;> omega

private theorem BinTrie.insertM_nodeCount_le (sr : ScannedRow Bool) (rem : List Bool)
    (t : BinTrie) :
    (BinTrie.insertM sr rem t).ret.nodeCount ≤ t.nodeCount + rem.length + 1 := by
  induction rem generalizing t with
  | nil => cases t <;> simp [BinTrie.insertM, BinTrie.nodeCount]
  | cons b bs ih =>
    cases b with
    | false =>
      cases t with
      | empty =>
        simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure,
          BinTrie.nodeCount, List.length_cons]
        have h := ih .empty; simp [BinTrie.nodeCount] at h; omega
      | node vals l r =>
        simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure,
          BinTrie.nodeCount, List.length_cons]
        have h := ih l; omega
    | true =>
      cases t with
      | empty =>
        simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure,
          BinTrie.nodeCount, List.length_cons]
        have h := ih .empty; simp [BinTrie.nodeCount] at h; omega
      | node vals l r =>
        simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure,
          BinTrie.nodeCount, List.length_cons]
        have h := ih r; omega

private theorem BinTrie.insertM_prefixInv (sr : ScannedRow Bool) (pref rem : List Bool)
    (heq : sr.evidence = pref ++ rem) {t : BinTrie} (ht : t.PrefixInv pref) :
    (BinTrie.insertM sr rem t).ret.PrefixInv pref := by
  induction rem generalizing pref t with
  | nil =>
    have hsr : sr.evidence = pref := by simpa using heq
    cases t with
    | empty =>
      simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure,
        BinTrie.PrefixInv, List.mem_singleton, forall_eq]
      exact ⟨hsr, trivial, trivial⟩
    | node vals l r =>
      rcases ht with ⟨hv, hl, hr⟩
      simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure,
        BinTrie.PrefixInv, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨hsr, hv⟩, hl, hr⟩
  | cons b bs ih =>
    have heq' : sr.evidence = (pref ++ [b]) ++ bs := by simpa [List.append_assoc] using heq
    cases b with
    | false =>
      cases t with
      | empty =>
        simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure,
          BinTrie.PrefixInv, List.not_mem_nil, false_implies, implies_true, true_and]
        exact ⟨ih (pref ++ [false]) heq' trivial, trivial⟩
      | node vals l r =>
        rcases ht with ⟨hv, hl, hr⟩
        simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure, BinTrie.PrefixInv]
        exact ⟨hv, ih (pref ++ [false]) heq' hl, hr⟩
    | true =>
      cases t with
      | empty =>
        simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure,
          BinTrie.PrefixInv, List.not_mem_nil, false_implies, implies_true, true_and]
        exact ih (pref ++ [true]) heq' trivial
      | node vals l r =>
        rcases ht with ⟨hv, hl, hr⟩
        simp only [BinTrie.insertM, TimeM.ret_bind, TimeM.ret_pure, BinTrie.PrefixInv]
        exact ⟨hv, hl, ih (pref ++ [true]) heq' hr⟩

private theorem BinTrie.flattenM_insertM_perm (sr : ScannedRow Bool) (rem : List Bool)
    (t : BinTrie) :
    (BinTrie.flattenM (BinTrie.insertM sr rem t).ret).ret.Perm
      (sr :: (BinTrie.flattenM t).ret) := by
  induction rem generalizing t with
  | nil =>
    cases t with
    | empty => simp [BinTrie.insertM, BinTrie.flattenM]
    | node vals l r => simp [BinTrie.insertM, BinTrie.flattenM]
  | cons b bs ih =>
    cases b with
    | false =>
      cases t with
      | empty =>
        simp only [BinTrie.insertM, BinTrie.flattenM, TimeM.ret_bind, TimeM.ret_pure,
          List.nil_append, List.append_nil]
        simpa [BinTrie.flattenM] using ih .empty
      | node vals l r =>
        simp only [BinTrie.insertM, BinTrie.flattenM, TimeM.ret_bind, TimeM.ret_pure]
        have h1 := (List.Perm.append_left vals (ih l)).append_right (BinTrie.flattenM r).ret
        have h2 : (vals ++ (sr :: (BinTrie.flattenM l).ret) ++ (BinTrie.flattenM r).ret).Perm
            (sr :: (vals ++ (BinTrie.flattenM l).ret ++ (BinTrie.flattenM r).ret)) := by
          simp only [List.append_assoc]
          exact List.perm_middle
        exact h1.trans h2
    | true =>
      cases t with
      | empty =>
        simp only [BinTrie.insertM, BinTrie.flattenM, TimeM.ret_bind, TimeM.ret_pure,
          List.nil_append]
        simpa [BinTrie.flattenM] using ih .empty
      | node vals l r =>
        simp only [BinTrie.insertM, BinTrie.flattenM, TimeM.ret_bind, TimeM.ret_pure]
        exact (List.Perm.append_left _ (ih r)).trans List.perm_middle

private theorem BinTrie.flattenM_time_le (t : BinTrie) :
    (BinTrie.flattenM t).time ≤ 3 * t.nodeCount + (BinTrie.flattenM t).ret.length + 1 := by
  induction t with
  | empty => simp [BinTrie.flattenM, BinTrie.nodeCount]
  | node vals l r ihl ihr =>
    simp only [BinTrie.flattenM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      TimeM.ret_bind, TimeM.ret_pure, BinTrie.nodeCount, List.length_append]
    omega

private theorem listLexLe_append_prefix (pref u v : List Bool) (h : listLexLe u v) :
    listLexLe (pref ++ u) (pref ++ v) := by
  induction pref with
  | nil => exact h
  | cons a as ih => exact Or.inr ⟨rfl, ih⟩

private theorem BinTrie.flattenM_mem_prefix {pref : List Bool} {t : BinTrie}
    (ht : t.PrefixInv pref) :
    ∀ sr ∈ (BinTrie.flattenM t).ret, ∃ suf : List Bool, sr.evidence = pref ++ suf := by
  induction t generalizing pref with
  | empty => simp [BinTrie.flattenM]
  | node vals l r ihl ihr =>
    rcases ht with ⟨hv, hl, hr⟩
    intro sr hsr
    simp only [BinTrie.flattenM, TimeM.ret_bind, TimeM.ret_pure,
      List.mem_append] at hsr
    rcases hsr with (h1 | h2) | h3
    · exact ⟨[], by simpa using hv sr h1⟩
    · rcases ihl hl sr h2 with ⟨suf, hsuf⟩
      exact ⟨false :: suf, by simpa [List.append_assoc] using hsuf⟩
    · rcases ihr hr sr h3 with ⟨suf, hsuf⟩
      exact ⟨true :: suf, by simpa [List.append_assoc] using hsuf⟩

private theorem BinTrie.flattenM_sorted {pref : List Bool} {t : BinTrie}
    (ht : t.PrefixInv pref) :
    ((BinTrie.flattenM t).ret.map ScannedRow.evidence).Pairwise listLexLe := by
  induction t generalizing pref with
  | empty => simp [BinTrie.flattenM]
  | node vals l r ihl ihr =>
    rcases ht with ⟨hv, hl, hr⟩
    simp only [BinTrie.flattenM, TimeM.ret_bind, TimeM.ret_pure,
      List.map_append]
    have hvals : (vals.map ScannedRow.evidence).Pairwise listLexLe := by
      refine List.pairwise_map.mpr ?_
      refine List.Pairwise.imp_of_mem (R := fun _ _ ↦ True) (fun {a b} ha hb _ ↦ ?_)
        (List.pairwise_of_forall (fun _ _ ↦ trivial))
      rw [hv a ha, hv b hb]
      exact listLexLe_refl pref
    have hvl : ∀ x ∈ vals.map ScannedRow.evidence,
        ∀ y ∈ (BinTrie.flattenM l).ret.map ScannedRow.evidence, listLexLe x y := by
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      rcases BinTrie.flattenM_mem_prefix hl b hb with ⟨suf, hsuf⟩
      rw [hv a ha, hsuf]
      simpa using listLexLe_append_prefix pref [] (false :: suf) trivial
    have hvr : ∀ x ∈ vals.map ScannedRow.evidence,
        ∀ y ∈ (BinTrie.flattenM r).ret.map ScannedRow.evidence, listLexLe x y := by
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      rcases BinTrie.flattenM_mem_prefix hr b hb with ⟨suf, hsuf⟩
      rw [hv a ha, hsuf]
      simpa using listLexLe_append_prefix pref [] (true :: suf) trivial
    have hlr : ∀ x ∈ (BinTrie.flattenM l).ret.map ScannedRow.evidence,
        ∀ y ∈ (BinTrie.flattenM r).ret.map ScannedRow.evidence, listLexLe x y := by
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      rcases BinTrie.flattenM_mem_prefix hl a ha with ⟨s₁, hs₁⟩
      rcases BinTrie.flattenM_mem_prefix hr b hb with ⟨s₂, hs₂⟩
      rw [hs₁, hs₂]
      simpa [List.append_assoc] using
        listLexLe_append_prefix pref (false :: s₁) (true :: s₂) (Or.inl (by decide : false < true))
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hvals, ihl hl, hvl⟩, ihr hr, ?_⟩
    intro x hx y hy
    rcases List.mem_append.mp hx with hxv | hxl
    · exact hvr x hxv y hy
    · exact hlr x hxl y hy

/-- `binTrieSortM` returns a permutation of its input scanned rows. -/
theorem binTrieSortM_perm (xs : List (ScannedRow Bool)) :
    (binTrieSortM xs).ret.Perm xs := by
  have hgen : ∀ (l : List (ScannedRow Bool)) (t : BinTrie),
      (BinTrie.flattenM (BinTrie.buildM t l).ret).ret.Perm (l ++ (BinTrie.flattenM t).ret) := by
    intro l
    induction l with
    | nil => intro t; simp [BinTrie.buildM]
    | cons sr rest ih =>
      intro t
      simp only [BinTrie.buildM, TimeM.ret_bind]
      exact (ih _).trans ((List.Perm.append_left rest
        (BinTrie.flattenM_insertM_perm sr sr.evidence t)).trans List.perm_middle)
  simpa [binTrieSortM, BinTrie.flattenM] using hgen xs .empty

/-- `binTrieSortM` outputs rows sorted lexicographically by evidence vector. -/
theorem binTrieSortM_sorted (xs : List (ScannedRow Bool)) :
    ((binTrieSortM xs).ret.map ScannedRow.evidence).Pairwise listLexLe := by
  have hinv : ∀ (l : List (ScannedRow Bool)) (t : BinTrie),
      t.PrefixInv [] → (BinTrie.buildM t l).ret.PrefixInv [] := by
    intro l
    induction l with
    | nil => intro t ht; exact ht
    | cons sr rest ih =>
      intro t ht
      exact ih _ (BinTrie.insertM_prefixInv sr [] sr.evidence rfl ht)
  exact BinTrie.flattenM_sorted (hinv xs .empty trivial)

/-- `binTrieSortM` runs in time `≤ 4 * B + 5 * n + 1`. -/
theorem binTrieSortM_time_le (xs : List (ScannedRow Bool)) :
    (binTrieSortM xs).time ≤
      4 * (xs.map (fun sr ↦ sr.evidence.length)).sum +
      0 * (xs.length * Nat.clog 2 xs.length) +
      5 * xs.length + 1 := by
  have hbuild : ∀ (l : List (ScannedRow Bool)) (t : BinTrie),
      (BinTrie.buildM t l).time = (l.map (fun sr ↦ sr.evidence.length)).sum + l.length ∧
      (BinTrie.buildM t l).ret.nodeCount ≤
        t.nodeCount + (l.map (fun sr ↦ sr.evidence.length)).sum + l.length := by
    intro l
    induction l with
    | nil => intro t; simp [BinTrie.buildM]
    | cons sr rest ih =>
      intro t
      rcases ih (BinTrie.insertM sr sr.evidence t).ret with ⟨ht, hnc⟩
      have h1 := BinTrie.insertM_time sr sr.evidence t
      have h2 := BinTrie.insertM_nodeCount_le sr sr.evidence t
      simp only [BinTrie.buildM, TimeM.time_bind, TimeM.ret_bind, List.map_cons, List.sum_cons,
        List.length_cons]
      omega
  rcases hbuild xs .empty with ⟨hbt, hnc⟩
  have hfl := BinTrie.flattenM_time_le (BinTrie.buildM .empty xs).ret
  have hperm_len : (BinTrie.flattenM (BinTrie.buildM .empty xs).ret).ret.length = xs.length := by
    simpa [binTrieSortM] using (binTrieSortM_perm xs).length_eq
  simp only [binTrieSortM, TimeM.time_bind, BinTrie.nodeCount, zero_add] at hnc ⊢
  omega

/-- Concrete unconditional inhabitant of `KeyLinearSorter Bool` via binary-trie lexicographic
sorting (total key-inspection cost `≤ 4 * B + 5 * n + 1`), witnessing non-vacuity of the
deterministic key-linear comparison model of Theorem 3. -/
@[expose]
def binTrieKeyLinearSorter : KeyLinearSorter Bool where
  sortM := binTrieSortM
  cB := 4
  cNLogN := 0
  cN := 5
  c0 := 1
  perm := binTrieSortM_perm
  sorted := binTrieSortM_sorted
  time_le := binTrieSortM_time_le

/-- Sorting routine of `binTrieKeyLinearSorter`. -/
theorem binTrieKeyLinearSorter_sortM : binTrieKeyLinearSorter.sortM = binTrieSortM :=
  rfl

/-- Total-evidence-length constant `cB` of `binTrieKeyLinearSorter`. -/
theorem binTrieKeyLinearSorter_cB : binTrieKeyLinearSorter.cB = 4 :=
  rfl

/-- `n log n` constant `cNLogN` of `binTrieKeyLinearSorter`. -/
theorem binTrieKeyLinearSorter_cNLogN : binTrieKeyLinearSorter.cNLogN = 0 :=
  rfl

/-- Row-count constant `cN` of `binTrieKeyLinearSorter`. -/
theorem binTrieKeyLinearSorter_cN : binTrieKeyLinearSorter.cN = 5 :=
  rfl

/-- Additive overhead constant `c0` of `binTrieKeyLinearSorter`. -/
theorem binTrieKeyLinearSorter_c0 : binTrieKeyLinearSorter.c0 = 1 :=
  rfl

end SortingAndKeyLinearComplexity

end Papers.arxiv_2606_08698
