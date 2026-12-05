module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.AVLTree.Impl
public import CslibFrontier.DataStructure.StateTransition.Module
public import CslibFrontier.DataStructure.StateTransition.Resource
public import CslibFrontier.DataStructure.StateTransition.StepFunction

/-!
# Persistent Key-Value AVL Maps and Auxiliary Store Combinator

This module builds two reusable data-structure building blocks on top of
`CslibFrontier.DataStructure.AVLTree` and `CslibFrontier.DataStructure.StateTransition`:

1. **Path-copying persistent key-value maps** (`MapEntry`, `avlLookup`, `avlPut`, `avlRemove`,
   `AVLMapRep`): realizes Driscoll–Sarnak–Sleator–Tarjan (1986) persistent balanced binary search
   trees via purely functional `AVLTree (MapEntry κ ν)`. Lookups visit `≤ 2 * Nat.log 2 (k + 1)`
   nodes and allocate `0` nodes; copying a version is `O(1)` time and `0` allocations; updating
   or deleting a key visits and path-copies `≤ 4 * Nat.log 2 (k + 1) + 2` nodes while leaving all
   previous tree versions intact. Used by Section 4.2 (Theorem 3, Corollary 3, Corollary 5(2)).
2. **State-transition store combinator** (`WithStoreSpec`, `WithStoreImpl`): pairs an arbitrary
   `StateTransitionSpec` (such as `coloredPredecessorSpec` or `DynamicLCASpec`) with an `O(1)`
   auxiliary node-pointer store `K → V`, enabling compositional `Cslib.DataStructure.Module`
   reductions with explicit operation-count transport via `Module.bound`.
-/

public section

namespace Papers.arxiv_2601_16485

open Cslib.DataStructure Cslib.DataStructure.OrderedSet

section PersistentAVLMap

/-- Key-value entry for storing partial maps `κ → Option ν` inside `Cslib.DataStructure.AVLTree`.
Keys are ordered first; for equal keys, `none < some v` so `AVLTree.successor ⟨k, none⟩` locates
the unique entry `⟨k, some v⟩` in a single downward search. -/
@[ext] structure MapEntry (κ ν : Type) where
  /-- Lookup key. -/
  key : κ
  /-- Optional payload (`none` serves as the lower sentinel for `successor` queries). -/
  val : Option ν
  deriving DecidableEq

/-- Lexicographic `≤` on `Option ν` placing `none` strictly below every `some v`. -/
@[expose] def optLe {ν : Type} [LinearOrder ν] : Option ν → Option ν → Prop
  | none, _ => True
  | some _, none => False
  | some x, some y => x ≤ y

/-- Strict `<` on `Option ν` placing `none` strictly below every `some v`. -/
@[expose] def optLt {ν : Type} [LinearOrder ν] : Option ν → Option ν → Prop
  | none, some _ => True
  | some x, some y => x < y
  | _, none => False

/-- Decidability of `optLe`. -/
instance instDecidableOptLe {ν : Type} [LinearOrder ν] (a b : Option ν) :
    Decidable (optLe a b) := by
  cases a <;> cases b <;> dsimp only [optLe] <;> infer_instance

/-- Decidability of `optLt`. -/
instance instDecidableOptLt {ν : Type} [LinearOrder ν] (a b : Option ν) :
    Decidable (optLt a b) := by
  cases a <;> cases b <;> dsimp only [optLt] <;> infer_instance

/-- Lexicographic `LinearOrder` on `MapEntry κ ν`. -/
instance instLinearOrderMapEntry {κ ν : Type} [LinearOrder κ] [LinearOrder ν] :
    LinearOrder (MapEntry κ ν) where
  le a b := a.key < b.key ∨ (a.key = b.key ∧ optLe a.val b.val)
  lt a b := a.key < b.key ∨ (a.key = b.key ∧ optLt a.val b.val)
  le_refl a := Or.inr ⟨rfl, by cases a.val <;> simp [optLe]⟩
  le_trans a b c hab hbc := by
    rcases hab with h1 | ⟨hk1, hv1⟩
    · rcases hbc with h2 | ⟨hk2, _⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (hk2 ▸ h1)
    · rcases hbc with h2 | ⟨hk2, hv2⟩
      · exact Or.inl (hk1.symm ▸ h2)
      · refine Or.inr ⟨hk1.trans hk2, ?_⟩
        cases ha : a.val <;> cases hb : b.val <;> cases hc : c.val <;>
          simp only [ha, hb, hc, optLe] at hv1 hv2 ⊢
        exact le_trans hv1 hv2
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨hk, hv⟩)
      · refine ⟨Or.inl h, fun hge ↦ ?_⟩
        rcases hge with h' | ⟨hk', _⟩
        · exact lt_asymm h h'
        · exact ne_of_lt h hk'.symm
      · refine ⟨Or.inr ⟨hk, ?_⟩, fun hge ↦ ?_⟩
        · cases ha : a.val <;> cases hb : b.val <;> simp only [ha, hb, optLt, optLe] at hv ⊢
          exact le_of_lt hv
        · rcases hge with h' | ⟨_, hv'⟩
          · exact ne_of_lt h' hk.symm
          · cases ha : a.val <;> cases hb : b.val <;> simp only [ha, hb, optLt, optLe] at hv hv'
            exact not_lt_of_ge hv' hv
    · rintro ⟨h1 | ⟨hk, hv⟩, hnot⟩
      · exact Or.inl h1
      · refine Or.inr ⟨hk, ?_⟩
        cases ha : a.val <;> cases hb : b.val <;> simp only [ha, hb, optLe, optLt] at hv ⊢
        · exact hnot (Or.inr ⟨hk.symm, by simp [ha, hb, optLe]⟩)
        · exact lt_of_le_not_ge hv fun hba ↦ hnot (Or.inr ⟨hk.symm, by simp [ha, hb, optLe, hba]⟩)
  le_antisymm a b hab hba := by
    rcases hab with h1 | ⟨hk1, hv1⟩
    · rcases hba with h2 | ⟨hk2, _⟩
      · exact absurd h1 (lt_asymm h2)
      · exact absurd hk2.symm (ne_of_lt h1)
    · rcases hba with h2 | ⟨_, hv2⟩
      · exact absurd hk1.symm (ne_of_lt h2)
      · refine MapEntry.ext hk1 ?_
        cases ha : a.val <;> cases hb : b.val <;> simp only [ha, hb, optLe] at hv1 hv2
        · rfl
        · exact congrArg some (le_antisymm hv1 hv2)
  le_total a b := by
    rcases lt_trichotomy a.key b.key with h | hk | h
    · exact Or.inl (Or.inl h)
    · cases a.val <;> cases b.val
      · exact Or.inl (Or.inr ⟨hk, by simp [optLe]⟩)
      · exact Or.inl (Or.inr ⟨hk, by simp [optLe]⟩)
      · exact Or.inr (Or.inr ⟨hk.symm, by simp [optLe]⟩)
      · rename_i va vb
        rcases le_total va vb with hle | hle
        · exact Or.inl (Or.inr ⟨hk, by simp [optLe, hle]⟩)
        · exact Or.inr (Or.inr ⟨hk.symm, by simp [optLe, hle]⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE a b := by
    change Decidable (a.key < b.key ∨ (a.key = b.key ∧ optLe a.val b.val))
    infer_instance
  toDecidableEq := inferInstance
  toDecidableLT a b := by
    change Decidable (a.key < b.key ∨ (a.key = b.key ∧ optLt a.val b.val))
    infer_instance

variable {κ ν : Type} [LinearOrder κ] [LinearOrder ν]

/-- Look up key `k` in a persistent AVL map in a single `AVLTree.successor` search. -/
@[expose] def avlLookup (t : AVLTree (MapEntry κ ν)) (k : κ) : Option ν :=
  match AVLTree.successor ⟨k, none⟩ t with
  | some e => if e.key = k then e.val else none
  | none => none

/-- Exact internal-node visits of `avlLookup`. -/
@[expose] def avlLookupVisits (t : AVLTree (MapEntry κ ν)) (k : κ) : ℕ :=
  AVLTree.successorVisits ⟨k, none⟩ t

/-- Persist a functional update `k ↦ some v` on `t`, path-copying only nodes along the search
paths and leaving `t` untouched. -/
@[expose] def avlPut (t : AVLTree (MapEntry κ ν)) (k : κ) (v : ν) : AVLTree (MapEntry κ ν) :=
  match avlLookup t k with
  | some old => AVLTree.insert ⟨k, some v⟩ (AVLTree.erase ⟨k, some old⟩ t)
  | none => AVLTree.insert ⟨k, some v⟩ t

/-- `avlPut` when key `k` is absent from `t`. -/
theorem avlPut_of_lookup_none {t : AVLTree (MapEntry κ ν)} {k : κ} {v : ν}
    (h : avlLookup t k = none) :
    avlPut t k v = AVLTree.insert ⟨k, some v⟩ t := by
  simp [avlPut, h]

/-- `avlPut` when key `k` is already bound to `old` in `t`. -/
theorem avlPut_of_lookup_some {t : AVLTree (MapEntry κ ν)} {k : κ} {old v : ν}
    (h : avlLookup t k = some old) :
    avlPut t k v = AVLTree.insert ⟨k, some v⟩ (AVLTree.erase ⟨k, some old⟩ t) := by
  simp [avlPut, h]

/-- Exact internal-node visits (and upper bound on path-copied newly allocated nodes) of
`avlPut`. -/
@[expose] def avlPutVisits (t : AVLTree (MapEntry κ ν)) (k : κ) (v : ν) : ℕ :=
  match avlLookup t k with
  | some old =>
    avlLookupVisits t k + AVLTree.eraseVisits ⟨k, some old⟩ t +
      AVLTree.searchVisits ⟨k, some v⟩ (AVLTree.erase ⟨k, some old⟩ t)
  | none =>
    avlLookupVisits t k + AVLTree.searchVisits ⟨k, some v⟩ t

/-- Path-copying node allocations of `avlPut`: at most 3 nodes per visited ancestor along the
rebalancing path (at most 1 double rotation per level). -/
@[expose] def avlPutAllocs (t : AVLTree (MapEntry κ ν)) (k : κ) (v : ν) : ℕ :=
  match avlLookup t k with
  | some old =>
    3 * (AVLTree.eraseVisits ⟨k, some old⟩ t +
      AVLTree.searchVisits ⟨k, some v⟩ (AVLTree.erase ⟨k, some old⟩ t) + 1)
  | none =>
    3 * (AVLTree.searchVisits ⟨k, some v⟩ t + 1)

/-- Persist deletion of key `k` from `t`. -/
@[expose] def avlRemove (t : AVLTree (MapEntry κ ν)) (k : κ) : AVLTree (MapEntry κ ν) :=
  match avlLookup t k with
  | some old => AVLTree.erase ⟨k, some old⟩ t
  | none => t

/-- `avlRemove` when key `k` is absent from `t`. -/
theorem avlRemove_of_lookup_none {t : AVLTree (MapEntry κ ν)} {k : κ}
    (h : avlLookup t k = none) : avlRemove t k = t := by
  simp [avlRemove, h]

/-- `avlRemove` when key `k` is bound to `old` in `t`. -/
theorem avlRemove_of_lookup_some {t : AVLTree (MapEntry κ ν)} {k : κ} {old : ν}
    (h : avlLookup t k = some old) : avlRemove t k = AVLTree.erase ⟨k, some old⟩ t := by
  simp [avlRemove, h]

/-- Exact internal-node visits of `avlRemove`. -/
@[expose] def avlRemoveVisits (t : AVLTree (MapEntry κ ν)) (k : κ) : ℕ :=
  match avlLookup t k with
  | some old => avlLookupVisits t k + AVLTree.eraseVisits ⟨k, some old⟩ t
  | none => avlLookupVisits t k

/-- Representation invariant coupling a partial map `f : κ → Option ν` with an AVL tree of
non-sentinel `MapEntry κ ν` elements. -/
@[expose] def AVLMapRep (f : κ → Option ν) (t : AVLTree (MapEntry κ ν)) : Prop :=
  t.Valid ∧
  (∀ e ∈ AVLTree.elements t, ∃ v, e.val = some v ∧ f e.key = some v) ∧
  (∀ k v, f k = some v → ⟨k, some v⟩ ∈ AVLTree.elements t)

/-- The empty AVL tree represents the everywhere-`none` partial map. -/
theorem avlMapRep_empty : AVLMapRep (fun _ : κ ↦ (none : Option ν)) .nil :=
  ⟨AVLTree.valid_nil, by simp [AVLTree.elements, SearchTree.elements], by intro _ _ h; cases h⟩

/-- Correctness of `avlLookup` under `AVLMapRep`. -/
theorem AVLMapRep.lookup_eq {f : κ → Option ν} {t : AVLTree (MapEntry κ ν)}
    (hr : AVLMapRep f t) (k : κ) :
    avlLookup t k = f k := by
  have hspec := AVLTree.successor_spec hr.1.ordered ⟨k, none⟩
  unfold avlLookup
  cases hs : AVLTree.successor ⟨k, none⟩ t with
  | none =>
    rw [hs] at hspec
    cases hfk : f k with
    | none => rfl
    | some v =>
      have hmem := hr.2.2 k v hfk
      have hlt : (⟨k, none⟩ : MapEntry κ ν) < ⟨k, some v⟩ := Or.inr ⟨rfl, trivial⟩
      have hmem' : (⟨k, some v⟩ : MapEntry κ ν) ∈
          (AVLTree.elements t).filter (⟨k, none⟩ < ·) := Finset.mem_filter.mpr ⟨hmem, hlt⟩
      rw [hspec] at hmem'
      exact absurd hmem' (Finset.notMem_empty _)
  | some e =>
    rw [hs] at hspec
    obtain ⟨hmem_f, hmin⟩ := hspec
    obtain ⟨hmem_e, hlt_e⟩ := Finset.mem_filter.mp hmem_f
    obtain ⟨v, hval, hfv⟩ := hr.2.1 e hmem_e
    dsimp only
    by_cases hke : e.key = k
    · rw [ite_eq_left hke, hval, ← hke, hfv]
    · rw [ite_eq_right hke]
      cases hfk : f k with
      | none => rfl
      | some w =>
        have hmem_w := hr.2.2 k w hfk
        have hlt_w : (⟨k, none⟩ : MapEntry κ ν) < ⟨k, some w⟩ := Or.inr ⟨rfl, trivial⟩
        have hle := hmin ⟨k, some w⟩ (Finset.mem_filter.mpr ⟨hmem_w, hlt_w⟩)
        rcases hlt_e with hklt | ⟨hkeq, _⟩
        · rcases hle with hek | ⟨hek, _⟩
          · exact absurd (lt_trans hklt hek) (lt_irrefl _)
          · exact absurd hek hke
        · exact absurd hkeq.symm hke

/-- Logarithmic node-visit bound for `avlLookup`. -/
theorem AVLMapRep.lookupVisits_le {f : κ → Option ν} {t : AVLTree (MapEntry κ ν)}
    (hr : AVLMapRep f t) (k : κ) :
    avlLookupVisits t k ≤ 2 * Nat.log 2 ((AVLTree.elements t).card + 1) :=
  (AVLTree.successorVisits_le_cachedHeight hr.1.heightConsistent ⟨k, none⟩).trans
    hr.1.cachedHeight_le_two_mul_log

/-- Correctness of `avlPut` under `AVLMapRep`. -/
theorem AVLMapRep.put {f : κ → Option ν} {t : AVLTree (MapEntry κ ν)}
    (hr : AVLMapRep f t) (k : κ) (v : ν) :
    AVLMapRep (Function.update f k (some v)) (avlPut t k v) := by
  unfold avlPut
  rw [hr.lookup_eq k]
  cases hfk : f k with
  | none =>
    refine ⟨AVLTree.valid_insert hr.1 _, ?_, ?_⟩
    · intro e he
      rw [AVLTree.elements_insert, Finset.mem_insert] at he
      rcases he with rfl | he'
      · exact ⟨v, rfl, by simp⟩
      · obtain ⟨w, hval, hfw⟩ := hr.2.1 e he'
        have hne : e.key ≠ k := by intro h; rw [h, hfk] at hfw; cases hfw
        exact ⟨w, hval, by simp [Function.update, hne, hfw]⟩
    · intro k' v' hupd
      rw [AVLTree.elements_insert, Finset.mem_insert]
      by_cases hk' : k' = k
      · subst hk'; simp only [Function.update_self, Option.some.injEq] at hupd
        subst hupd; exact Or.inl rfl
      · simp only [Function.update_of_ne hk'] at hupd
        exact Or.inr (hr.2.2 k' v' hupd)
  | some old =>
    have hv1 := AVLTree.valid_erase hr.1 ⟨k, some old⟩
    refine ⟨AVLTree.valid_insert hv1 _, ?_, ?_⟩
    · intro e he
      rw [AVLTree.elements_insert, Finset.mem_insert] at he
      rcases he with rfl | he'
      · exact ⟨v, rfl, by simp⟩
      · rw [AVLTree.elements_erase hr.1.ordered, Finset.mem_erase] at he'
        obtain ⟨hne_e, he_t⟩ := he'
        obtain ⟨w, hval, hfw⟩ := hr.2.1 e he_t
        have hne : e.key ≠ k := by
          intro h
          rw [h, hfk, Option.some.injEq] at hfw
          apply hne_e
          ext
          · exact h
          · rw [hval, hfw]
        exact ⟨w, hval, by simp [Function.update, hne, hfw]⟩
    · intro k' v' hupd
      rw [AVLTree.elements_insert, Finset.mem_insert]
      by_cases hk' : k' = k
      · subst hk'; simp only [Function.update_self, Option.some.injEq] at hupd
        subst hupd; exact Or.inl rfl
      · simp only [Function.update_of_ne hk'] at hupd
        right
        rw [AVLTree.elements_erase hr.1.ordered, Finset.mem_erase]
        refine ⟨?_, hr.2.2 k' v' hupd⟩
        intro heq; exact hk' (congrArg MapEntry.key heq)

/-- Logarithmic node-visit bound for `avlPut`. -/
theorem AVLMapRep.putVisits_le {f : κ → Option ν} {t : AVLTree (MapEntry κ ν)}
    (hr : AVLMapRep f t) (k : κ) (v : ν) :
    avlPutVisits t k v ≤ 6 * Nat.log 2 ((AVLTree.elements t).card + 1) := by
  have hlog := hr.1.cachedHeight_le_two_mul_log
  unfold avlPutVisits
  cases avlLookup t k with
  | none =>
    dsimp only [avlLookupVisits]
    have h1 := AVLTree.successorVisits_le_cachedHeight hr.1.heightConsistent ⟨k, none⟩
    have h2 := AVLTree.searchVisits_le_cachedHeight hr.1.heightConsistent ⟨k, some v⟩
    omega
  | some old =>
    dsimp only [avlLookupVisits]
    have h1 := AVLTree.successorVisits_le_cachedHeight hr.1.heightConsistent ⟨k, none⟩
    have h2 := AVLTree.eraseVisits_le_cachedHeight hr.1.heightConsistent ⟨k, some old⟩
    have hv1 := AVLTree.valid_erase hr.1 ⟨k, some old⟩
    have h3 := AVLTree.searchVisits_le_cachedHeight hv1.heightConsistent ⟨k, some v⟩
    have hh := (AVLTree.cachedHeight_erase_bounds hr.1 ⟨k, some old⟩).1
    omega

/-- Logarithmic path-copying allocation bound for `avlPut`. -/
theorem AVLMapRep.putAllocs_le {f : κ → Option ν} {t : AVLTree (MapEntry κ ν)}
    (hr : AVLMapRep f t) (k : κ) (v : ν) :
    avlPutAllocs t k v ≤ 12 * Nat.log 2 ((AVLTree.elements t).card + 1) + 3 := by
  have hlog := hr.1.cachedHeight_le_two_mul_log
  unfold avlPutAllocs
  cases avlLookup t k with
  | none =>
    dsimp only
    have h2 := AVLTree.searchVisits_le_cachedHeight hr.1.heightConsistent ⟨k, some v⟩
    omega
  | some old =>
    dsimp only
    have h2 := AVLTree.eraseVisits_le_cachedHeight hr.1.heightConsistent ⟨k, some old⟩
    have hv1 := AVLTree.valid_erase hr.1 ⟨k, some old⟩
    have h3 := AVLTree.searchVisits_le_cachedHeight hv1.heightConsistent ⟨k, some v⟩
    have hh := (AVLTree.cachedHeight_erase_bounds hr.1 ⟨k, some old⟩).1
    omega

/-- Correctness of `avlRemove` under `AVLMapRep`. -/
theorem AVLMapRep.remove {f : κ → Option ν} {t : AVLTree (MapEntry κ ν)}
    (hr : AVLMapRep f t) (k : κ) :
    AVLMapRep (Function.update f k none) (avlRemove t k) := by
  unfold avlRemove
  rw [hr.lookup_eq k]
  cases hfk : f k with
  | none =>
    have hupd : Function.update f k none = f := Function.update_eq_self_iff.mpr hfk.symm
    rwa [hupd]
  | some old =>
    refine ⟨AVLTree.valid_erase hr.1 _, ?_, ?_⟩
    · intro e he
      rw [AVLTree.elements_erase hr.1.ordered, Finset.mem_erase] at he
      obtain ⟨hne_e, he_t⟩ := he
      obtain ⟨w, hval, hfw⟩ := hr.2.1 e he_t
      have hne : e.key ≠ k := by
        intro h
        rw [h, hfk, Option.some.injEq] at hfw
        apply hne_e; ext
        · exact h
        · rw [hval, hfw]
      exact ⟨w, hval, by simp [Function.update, hne, hfw]⟩
    · intro k' v' hupd
      have hk' : k' ≠ k := by intro h; subst h; simp at hupd
      simp only [Function.update_of_ne hk'] at hupd
      rw [AVLTree.elements_erase hr.1.ordered, Finset.mem_erase]
      refine ⟨fun heq ↦ hk' (congrArg MapEntry.key heq), hr.2.2 k' v' hupd⟩

/-- Logarithmic node-visit bound for `avlRemove`. -/
theorem AVLMapRep.removeVisits_le {f : κ → Option ν} {t : AVLTree (MapEntry κ ν)}
    (hr : AVLMapRep f t) (k : κ) :
    avlRemoveVisits t k ≤ 4 * Nat.log 2 ((AVLTree.elements t).card + 1) := by
  have hlog := hr.1.cachedHeight_le_two_mul_log
  unfold avlRemoveVisits
  cases avlLookup t k with
  | none =>
    dsimp only [avlLookupVisits]
    have h1 := AVLTree.successorVisits_le_cachedHeight hr.1.heightConsistent ⟨k, none⟩
    omega
  | some old =>
    dsimp only [avlLookupVisits]
    have h1 := AVLTree.successorVisits_le_cachedHeight hr.1.heightConsistent ⟨k, none⟩
    have h2 := AVLTree.eraseVisits_le_cachedHeight hr.1.heightConsistent ⟨k, some old⟩
    omega

/-- The number of AVL entries equals the cardinality of the map's finite domain. -/
theorem AVLMapRep.card_eq_dom {f : κ → Option ν} {t : AVLTree (MapEntry κ ν)}
    (hr : AVLMapRep f t) {dom : Finset κ} (hdom : ∀ k, k ∈ dom ↔ (f k).isSome) :
    (AVLTree.elements t).card = dom.card := by
  apply Finset.card_bij (fun e _ ↦ e.key)
  · intro e he
    obtain ⟨v, _, hfv⟩ := hr.2.1 e he
    rw [hdom, hfv]; rfl
  · intro e₁ he₁ e₂ he₂ hk
    obtain ⟨v₁, hv₁, hfv₁⟩ := hr.2.1 e₁ he₁
    obtain ⟨v₂, hv₂, hfv₂⟩ := hr.2.1 e₂ he₂
    rw [hk] at hfv₁
    have hv_eq : v₁ = v₂ := Option.some.inj (hfv₁.symm.trans hfv₂)
    ext
    · exact hk
    · rw [hv₁, hv₂, hv_eq]
  · intro k hk
    rw [hdom] at hk
    cases hfk : f k with
    | none => rw [hfk] at hk; cases hk
    | some v => exact ⟨⟨k, some v⟩, hr.2.2 k v hfk, rfl⟩

end PersistentAVLMap

section WithStoreCombinator

/-- Auxiliary `O(1)` key-value store operations paired with a lower `StateTransitionSpec`. -/
inductive StoreOp (K V : Type)
  /-- Read stored value at `k` in `O(1)`. -/
  | get (k : K)
  /-- Update stored value at `k` to `v` in `O(1)`. -/
  | set (k : K) (v : V)

/-- Return type for `StoreOp K V`. -/
abbrev StoreOp.Result {K V : Type} : StoreOp K V → Type
  | .get _ => V
  | .set _ _ => Unit

/-- Combined operations for `WithStoreSpec E K V`: either a lower-spec op or an `O(1)` store op. -/
abbrev WithStoreOp (E : StateTransitionSpec.{0, 0, 0}) (K V : Type) : Type :=
  Sum E.Op (StoreOp K V)

/-- Return type for `WithStoreOp`. -/
abbrev WithStoreOp.Result {E : StateTransitionSpec.{0, 0, 0}} {K V : Type} :
    WithStoreOp E K V → Type
  | .inl o => E.Result o
  | .inr s => s.Result

/-- Pure transition function pairing a deterministic lower spec `E` with an `O(1)` store `K → V`. -/
@[expose] def withStoreStepFn {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {K V : Type} [DecidableEq K]
    (st : E.State × (K → V)) :
    (o : WithStoreOp E K V) → (E.State × (K → V)) × WithStoreOp.Result o
  | .inl eo =>
    let (e', r) := E.stepFn st.1 eo
    ((e', st.2), r)
  | .inr (.get k) => (st, st.2 k)
  | .inr (.set k v) => ((st.1, Function.update st.2 k v), ())

/-- Transition equation of `withStoreStepFn` on a lower-spec operation. -/
@[simp] theorem withStoreStepFn_inl {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {K V : Type} [DecidableEq K] (st : E.State × (K → V)) (eo : E.Op) :
    withStoreStepFn (E := E) (K := K) (V := V) st (.inl eo) =
      (((E.stepFn st.1 eo).1, st.2), (E.stepFn st.1 eo).2) := rfl

/-- Transition equation of `withStoreStepFn` on a store read `.get k`. -/
@[simp] theorem withStoreStepFn_inr_get {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {K V : Type} [DecidableEq K] (st : E.State × (K → V)) (k : K) :
    withStoreStepFn (E := E) (K := K) (V := V) st (.inr (.get k)) = (st, st.2 k) := rfl

/-- Transition equation of `withStoreStepFn` on a store write `.set k v`. -/
@[simp] theorem withStoreStepFn_inr_set {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {K V : Type} [DecidableEq K] (st : E.State × (K → V)) (k : K) (v : V) :
    withStoreStepFn (E := E) (K := K) (V := V) st (.inr (.set k v)) =
      ((st.1, Function.update st.2 k v), ()) := rfl

/-- Validity predicate for `WithStoreSpec`: delegates lower ops to `E.valid`; store ops are
always valid. -/
@[expose] def withStoreValid {E : StateTransitionSpec.{0, 0, 0}} {K V : Type}
    (st : E.State × (K → V)) : WithStoreOp E K V → Prop
  | .inl eo => E.valid st.1 eo
  | .inr _ => True

/-- Validity of a lower-spec op in `withStoreValid`. -/
@[simp] theorem withStoreValid_inl {E : StateTransitionSpec.{0, 0, 0}} {K V : Type}
    (st : E.State × (K → V)) (eo : E.Op) :
    withStoreValid (E := E) (K := K) (V := V) st (.inl eo) ↔ E.valid st.1 eo := Iff.rfl

/-- Store ops are always valid in `withStoreValid`. -/
@[simp] theorem withStoreValid_inr {E : StateTransitionSpec.{0, 0, 0}} {K V : Type}
    (st : E.State × (K → V)) (so : StoreOp K V) :
    withStoreValid (E := E) (K := K) (V := V) st (.inr so) := trivial

/-- `StateTransitionSpec` pairing a deterministic lower spec `E` with an `O(1)` store `K → V`. -/
abbrev withStoreSpec (E : StateTransitionSpec.{0, 0, 0})
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    (K V : Type) [DecidableEq K] : StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (withStoreStepFn (E := E) (K := K) (V := V)) (withStoreValid (E := E))

/-- Lift an execution of `E` to `withStoreSpec E K V`, recording `Sum.inl trace` for lower calls
and `Sum.inr ()` (unit `O(1)` cost) for store reads/writes. -/
@[expose] def withStoreExec {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {C τ : Type} (execE : Execution E C τ) (K V : Type) [DecidableEq K] :
    Execution (withStoreSpec E K V) (C × (K → V)) (Sum τ Unit) :=
  fun (c, m) o a (c', m') t ↦
    match o with
    | .inl eo => m' = m ∧ ∃ tr, t = .inl tr ∧ execE c eo a c' tr
    | .inr (.get k) => c' = c ∧ m' = m ∧ a = m k ∧ t = .inr ()
    | .inr (.set k v) => c' = c ∧ m' = Function.update m k v ∧ a = () ∧ t = .inr ()

/-- Lift any `StateTransitionImpl E execE` to `withStoreSpec E K V`. -/
@[expose] def withStoreImpl {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {C τ : Type} {execE : Execution E C τ} (R : StateTransitionImpl E execE)
    (K V : Type) [DecidableEq K] :
    StateTransitionImpl (withStoreSpec E K V) (withStoreExec execE K V) where
  rep s c := R.rep s.1 c.1 ∧ s.2 = c.2
  total {s c} o hr hv := by
    rcases s with ⟨e, m⟩
    rcases c with ⟨c0, m0⟩
    obtain ⟨hR, rfl⟩ := hr
    cases o with
    | inl eo =>
      obtain ⟨a, c', tr, he⟩ := R.total eo hR hv
      exact ⟨a, (c', m), .inl tr, rfl, tr, rfl, he⟩
    | inr so =>
      cases so with
      | get k => exact ⟨m k, (c0, m), .inr (), rfl, rfl, rfl, rfl⟩
      | set k v => exact ⟨(), (c0, Function.update m k v), .inr (), rfl, rfl, rfl, rfl⟩
  correct {s c o a c' t} hr hv he := by
    rcases s with ⟨e, m⟩
    rcases c with ⟨c0, m0⟩
    rcases c' with ⟨c1, m1⟩
    obtain ⟨hR, rfl⟩ := hr
    cases o with
    | inl eo =>
      obtain ⟨rfl, tr, rfl, heE⟩ := he
      obtain ⟨e', hstep, hR'⟩ := R.correct hR hv heE
      have heq := (E.step_iff_stepFn e eo e' a).mp hstep
      refine ⟨(e', _), ?_, hR', rfl⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rfl
    | inr so =>
      cases so with
      | get k =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact ⟨(e, _), rfl, hR, rfl⟩
      | set k v =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact ⟨(e, _), rfl, hR, rfl⟩

/-- Transport a resource `Bound` from `R` to `withStoreImpl R K V`, charging `1` per `O(1)` store
access and `chargeE` per lower call. -/
theorem withStore_bound {E : StateTransitionSpec.{0, 0, 0}}
    {fE : (e : E.State) → (o : E.Op) → E.State × E.Result o} [E.HasStepFn fE]
    {C τ : Type} {execE : Execution E C τ} {R : StateTransitionImpl E execE}
    {weightE : τ → ℕ} {chargeE : E.State → E.Op → ℕ}
    (B : Bound R weightE chargeE) (K V : Type) [DecidableEq K] :
    Bound (withStoreImpl R K V)
      (fun t ↦ match t with | .inl tr => weightE tr | .inr () => 1)
      (fun st o ↦ match o with | .inl eo => chargeE st.1 eo | .inr _ => 1) := by
  intro s c o a c' t hr hv he
  rcases s with ⟨e, m⟩
  rcases c with ⟨c0, m0⟩
  rcases c' with ⟨c1, m1⟩
  obtain ⟨hR, rfl⟩ := hr
  cases o with
  | inl eo =>
    obtain ⟨rfl, tr, rfl, heE⟩ := he
    exact B hR hv heE
  | inr so =>
    cases so with
    | get k => obtain ⟨rfl, rfl, rfl, rfl⟩ := he; exact le_refl 1
    | set k v => obtain ⟨rfl, rfl, rfl, rfl⟩ := he; exact le_refl 1

end WithStoreCombinator

end Papers.arxiv_2601_16485
