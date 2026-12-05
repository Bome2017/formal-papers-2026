module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Dortmann, Markus Vieth, Bertil Schmidt,
   "Cuckoo-GPU: Accelerating Cuckoo Filters on Modern GPUs", arXiv:2603.15486,
   https://arxiv.org/abs/2603.15486. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15486.Defs
public import Papers.arxiv_2603_15486.SWAR
public import CslibFrontier.DataStructure.ApproximateMembership.Spec

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Ring

/-!
# Cuckoo-GPU Operations: Algorithms 1–3, BFS Eviction, and AMQ Soundness

Formalizes the bit-packed Cuckoo-GPU filter operations and their algebraic/AMQ invariants from
*Cuckoo-GPU* (`arXiv:2603.15486`, Sections 1, 2.1, and 4.3–4.6.1):

- **Canonical item multiset semantics** (`filterItemMultiset`): represents the multiset of
  stored relocation orbits `pol.entryOrbit i tag` across all non-empty slots of a `PackedFilter`.
- **Algorithm 1 (`TryInsert`, `Insert`, `main.tex:300-368`)**: bit-packed wrap-around SWAR
  insertion and DFS eviction loop, proving exact multiset conservation on success (`+ {orbit}`),
  exact conservation with the single displaced entry on `maxEvictions` failure (`main.tex:343-344`),
  and exact occupancy accounting.
- **Algorithm 2 (`Contains`, `Find`, `main.tex:389-428`)**: exact equivalence between vectorized
  SWAR `containsKey` and membership in `filterItemMultiset`.
- **Algorithm 3 (`TryRemove`, `Remove`, `main.tex:442-481`)**: exact single-copy orbit erasure,
  collision-preserving safe deletion (`main.tex:188`), and formalization of the false-deletion
  hazard when deleting an absent colliding key.
- **BFS two-step lock-free eviction (Section 4.6.1, `main.tex:485-499`)**: exact multiset
  preservation on commit, zero-duplicate rollback on CAS failure, absence of transient false
  negatives during relocation, and depth-1 completion when an inspected candidate has a free
  alternate bucket.
- **AMQ contract (`Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`)**: proves zero
  false negatives along any admissible dynamic operation sequence whose insertions succeed.
- **Hierarchical occupancy reduction (Section 4.3, `main.tex:297-298`)**: warp → block → global
  tallying equals total successful insertions.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_15486

open Cslib.DataStructure.ApproximateMembership

/-! ## Canonical Filter Multiset Semantics -/

/-- Multiset of canonical relocation orbits stored in the non-empty slots of a single bucket `i`. -/
@[expose] def bucketOrbits (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (i : Fin m) (bucket : PackedBucket p) :
    Multiset (Sym2 (Fin m × BitVec p.fpBits)) :=
  (Finset.univ.filter fun s : Fin p.bucketSize => readSlot p bucket s ≠ 0).val.map
    fun s => pol.entryOrbit i (readSlot p bucket s)

/-- Multiset of all canonical relocation orbits stored across the entire packed filter. -/
@[expose] def filterItemMultiset (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m) :
    Multiset (Sym2 (Fin m × BitVec p.fpBits)) :=
  ∑ i : Fin m, bucketOrbits p pol i (flt i)

/-- The cardinality of `bucketOrbits` equals `bucketOccupancy`. -/
@[simp]
theorem card_bucketOrbits (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (i : Fin m) (bucket : PackedBucket p) :
    (bucketOrbits p pol i bucket).card = bucketOccupancy p bucket := by
  rw [bucketOrbits, Multiset.card_map, ← Finset.card_def, card_filter_readSlot_ne_zero]

/-- The cardinality of `filterItemMultiset` equals `filterOccupancy`. -/
@[simp]
theorem card_filterItemMultiset (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m) :
    (filterItemMultiset p pol flt).card = filterOccupancy p flt := by
  rw [filterItemMultiset, filterOccupancy_eq_sum, Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => card_bucketOrbits p pol i (flt i)

/-- The empty bucket has empty orbit multiset. -/
@[simp]
theorem bucketOrbits_emptyBucket (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (i : Fin m) :
    bucketOrbits p pol i (emptyBucket p) = 0 := by
  simp [bucketOrbits]

/-- The empty filter has empty orbit multiset. -/
@[simp]
theorem filterItemMultiset_emptyFilter (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) :
    filterItemMultiset p pol (emptyFilter p m) = 0 := by
  simp only [filterItemMultiset, emptyFilter_apply, bucketOrbits_emptyBucket, Finset.sum_const_zero]

/-- Writing a non-zero `tag` into an empty slot `s` of bucket `i` inserts exactly one copy of
`pol.entryOrbit i tag` into `bucketOrbits`. -/
theorem bucketOrbits_writeSlot_empty (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (i : Fin m) (bucket : PackedBucket p)
    (s : Fin p.bucketSize) (tag : BitVec p.fpBits)
    (hempty : readSlot p bucket s = 0) (htag : tag ≠ 0) :
    bucketOrbits p pol i (writeSlot p bucket s tag) =
      pol.entryOrbit i tag ::ₘ bucketOrbits p pol i bucket := by
  classical
  let occ := Finset.univ.filter fun u : Fin p.bucketSize => readSlot p bucket u ≠ 0
  let occ' := Finset.univ.filter
    fun u : Fin p.bucketSize => readSlot p (writeSlot p bucket s tag) u ≠ 0
  have hs_not : s ∉ occ := by simp [occ, hempty]
  have hocc' : occ' = insert s occ := by
    ext u
    simp only [occ', occ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hu : u = s
    · subst hu
      simp only [readSlot_writeSlot_self, true_or, iff_true]
      exact htag
    · simp [hu, readSlot_writeSlot_ne p bucket hu tag]
  have hmap : occ.val.map (fun u => pol.entryOrbit i (readSlot p (writeSlot p bucket s tag) u)) =
      occ.val.map (fun u => pol.entryOrbit i (readSlot p bucket u)) := by
    refine Multiset.map_congr rfl fun u hu => ?_
    have hne : u ≠ s := fun h => hs_not (h ▸ hu)
    rw [readSlot_writeSlot_ne p bucket hne tag]
  change occ'.val.map _ = _
  rw [hocc', Finset.insert_val_of_notMem hs_not, Multiset.map_cons, readSlot_writeSlot_self, hmap]
  rfl

/-- Clearing a non-empty slot `s` holding `tag ≠ 0` to `0` removes exactly one copy of
`pol.entryOrbit i tag` from `bucketOrbits`. -/
theorem bucketOrbits_writeSlot_clear (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (i : Fin m) (bucket : PackedBucket p)
    (s : Fin p.bucketSize) (tag : BitVec p.fpBits)
    (hslot : readSlot p bucket s = tag) (htag : tag ≠ 0) :
    pol.entryOrbit i tag ::ₘ bucketOrbits p pol i (writeSlot p bucket s 0) =
      bucketOrbits p pol i bucket := by
  have hback : writeSlot p (writeSlot p bucket s 0) s tag = bucket := by
    apply (bucketEquivSlots p).injective
    funext u
    simp only [bucketEquivSlots_apply]
    by_cases hu : u = s
    · subst hu; simp [hslot]
    · rw [readSlot_writeSlot_ne p _ hu, readSlot_writeSlot_ne p _ hu]
  have h1 := bucketOrbits_writeSlot_empty p pol i (writeSlot p bucket s 0) s tag
    (readSlot_writeSlot_self p bucket s 0) htag
  rw [hback] at h1
  exact h1.symm

/-- Swapping `newTag ≠ 0` into an occupied slot `s` holding `oldTag ≠ 0` satisfies the exact
multiset exchange law `oldOrbit ::ₘ bucketOrbits' = newOrbit ::ₘ bucketOrbits`. -/
theorem bucketOrbits_writeSlot_swap (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (i : Fin m) (bucket : PackedBucket p)
    (s : Fin p.bucketSize) (oldTag newTag : BitVec p.fpBits)
    (hslot : readSlot p bucket s = oldTag) (hold : oldTag ≠ 0) (hnew : newTag ≠ 0) :
    pol.entryOrbit i oldTag ::ₘ bucketOrbits p pol i (writeSlot p bucket s newTag) =
      pol.entryOrbit i newTag ::ₘ bucketOrbits p pol i bucket := by
  have hmid : writeSlot p (writeSlot p bucket s 0) s newTag = writeSlot p bucket s newTag := by
    apply (bucketEquivSlots p).injective
    funext u
    simp only [bucketEquivSlots_apply]
    by_cases hu : u = s
    · subst hu; simp
    · rw [readSlot_writeSlot_ne p _ hu, readSlot_writeSlot_ne p _ hu, readSlot_writeSlot_ne p _ hu]
  have h1 := bucketOrbits_writeSlot_empty p pol i (writeSlot p bucket s 0) s newTag
    (readSlot_writeSlot_self p bucket s 0) hnew
  rw [hmid] at h1
  have h2 := bucketOrbits_writeSlot_clear p pol i bucket s oldTag hslot hold
  rw [h1, ← h2, Multiset.cons_swap]

/-- Updating bucket `i` from `flt i` to `b'` shifts `filterItemMultiset` by the exact bucket
delta. -/
theorem filterItemMultiset_update_add (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m) (i : Fin m)
    (b' : PackedBucket p) :
    filterItemMultiset p pol (Function.update flt i b') + bucketOrbits p pol i (flt i) =
      filterItemMultiset p pol flt + bucketOrbits p pol i b' := by
  classical
  simp only [filterItemMultiset]
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun j => bucketOrbits p pol j (Function.update flt i b' j)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun j => bucketOrbits p pol j (flt j)) (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, bucketOrbits p pol j (Function.update flt i b' j) =
      ∑ j ∈ Finset.univ.erase i, bucketOrbits p pol j (flt j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, hrest] at h1
  rw [← h1, ← h2]
  abel

/-- Inserting a non-zero `tag` into an empty slot `(i, s)` adds `pol.entryOrbit i tag` to
`filterItemMultiset`. -/
theorem filterItemMultiset_writeSlot_empty (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m)
    (i : Fin m) (s : Fin p.bucketSize) (tag : BitVec p.fpBits)
    (hempty : readSlot p (flt i) s = 0) (htag : tag ≠ 0) :
    filterItemMultiset p pol (Function.update flt i (writeSlot p (flt i) s tag)) =
      pol.entryOrbit i tag ::ₘ filterItemMultiset p pol flt := by
  have hupd := filterItemMultiset_update_add p pol flt i (writeSlot p (flt i) s tag)
  rw [bucketOrbits_writeSlot_empty p pol i (flt i) s tag hempty htag,
    Multiset.add_cons, ← Multiset.cons_add] at hupd
  exact add_right_cancel hupd

/-- Clearing a slot `(i, s)` holding `tag ≠ 0` removes one copy of `pol.entryOrbit i tag` from
`filterItemMultiset`. -/
theorem filterItemMultiset_writeSlot_clear (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m)
    (i : Fin m) (s : Fin p.bucketSize) (tag : BitVec p.fpBits)
    (hslot : readSlot p (flt i) s = tag) (htag : tag ≠ 0) :
    pol.entryOrbit i tag ::ₘ
        filterItemMultiset p pol (Function.update flt i (writeSlot p (flt i) s 0)) =
      filterItemMultiset p pol flt := by
  have hupd := filterItemMultiset_update_add p pol flt i (writeSlot p (flt i) s 0)
  have hclr := bucketOrbits_writeSlot_clear p pol i (flt i) s tag hslot htag
  have h1 : (pol.entryOrbit i tag ::ₘ
      filterItemMultiset p pol (Function.update flt i (writeSlot p (flt i) s 0))) +
      bucketOrbits p pol i (flt i) =
      filterItemMultiset p pol flt + bucketOrbits p pol i (flt i) := by
    rw [Multiset.cons_add, hupd, ← Multiset.add_cons, hclr]
  exact add_right_cancel h1

/-- Swapping `newTag ≠ 0` into occupied slot `(i, s)` holding `oldTag ≠ 0` satisfies the exact
filter-wide conservation law. -/
theorem filterItemMultiset_writeSlot_swap (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m)
    (i : Fin m) (s : Fin p.bucketSize) (oldTag newTag : BitVec p.fpBits)
    (hslot : readSlot p (flt i) s = oldTag) (hold : oldTag ≠ 0) (hnew : newTag ≠ 0) :
    pol.entryOrbit i oldTag ::ₘ
        filterItemMultiset p pol (Function.update flt i (writeSlot p (flt i) s newTag)) =
      pol.entryOrbit i newTag ::ₘ filterItemMultiset p pol flt := by
  have hupd := filterItemMultiset_update_add p pol flt i (writeSlot p (flt i) s newTag)
  have hswp := bucketOrbits_writeSlot_swap p pol i (flt i) s oldTag newTag hslot hold hnew
  have h1 : (pol.entryOrbit i oldTag ::ₘ
      filterItemMultiset p pol (Function.update flt i (writeSlot p (flt i) s newTag))) +
      bucketOrbits p pol i (flt i) =
      (pol.entryOrbit i newTag ::ₘ filterItemMultiset p pol flt) +
      bucketOrbits p pol i (flt i) := by
    rw [Multiset.cons_add, hupd, ← Multiset.add_cons, hswp, Multiset.add_cons, Multiset.cons_add]
  exact add_right_cancel h1

/-- Membership in `filterItemMultiset` is equivalent to finding the tag in either its primary
bucket `i₁` or its alternate bucket `pol.altBucket i₁ fp` (with `pol.altTag fp`). -/
theorem mem_filterItemMultiset_iff (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m)
    (i₁ : Fin m) (fp : BitVec p.fpBits) (hfp : fp ≠ 0) (halt : pol.altTag fp ≠ 0) :
    pol.entryOrbit i₁ fp ∈ filterItemMultiset p pol flt ↔
      (∃ s : Fin p.bucketSize, readSlot p (flt i₁) s = fp) ∨
      (∃ s : Fin p.bucketSize, readSlot p (flt (pol.altBucket i₁ fp)) s = pol.altTag fp) := by
  classical
  simp only [filterItemMultiset, Multiset.mem_sum, Finset.mem_univ, true_and, bucketOrbits,
    Multiset.mem_map, Finset.mem_val, Finset.mem_filter]
  constructor
  · rintro ⟨j, s, hnz, heq⟩
    rw [BucketPolicy.entryOrbit_eq_iff] at heq
    rcases heq with ⟨rfl, hfp'⟩ | ⟨rfl, hfp'⟩
    · exact Or.inl ⟨s, hfp'⟩
    · exact Or.inr ⟨s, hfp'⟩
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · exact ⟨i₁, s, hs ▸ hfp, by rw [hs]⟩
    · exact ⟨pol.altBucket i₁ fp, s, hs ▸ halt, by rw [hs, BucketPolicy.entryOrbit_alt]⟩

/-! ## Algorithm 2: Parallel Query (`Contains`) -/

/-- Concrete Algorithm 2 `Contains` (`main.tex:394-402`): checks both candidate buckets `i₁` and
`pol.altBucket i₁ fp` using vectorized SWAR `findInBucket`. -/
@[expose] def containsKey (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) {m : ℕ} (pol : BucketPolicy m (BitVec p.fpBits))
    (flt : PackedFilter p m) (i₁ : Fin m) (fp : BitVec p.fpBits) : Bool :=
  findInBucket p loadWidth hlw hdvd (flt i₁) fp ||
    findInBucket p loadWidth hlw hdvd (flt (pol.altBucket i₁ fp)) (pol.altTag fp)

/-- Exact correctness of Algorithm 2 `Contains` (`main.tex:389-428`): for any non-zero tag
whose relocated tag is non-zero, `containsKey` returns `true` iff `pol.entryOrbit i₁ fp` belongs
to `filterItemMultiset p pol flt`. -/
theorem containsKey_eq_true_iff (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) {m : ℕ} (pol : BucketPolicy m (BitVec p.fpBits))
    (flt : PackedFilter p m) (i₁ : Fin m) (fp : BitVec p.fpBits)
    (hfp : fp ≠ 0) (halt : pol.altTag fp ≠ 0) :
    containsKey p loadWidth hlw hdvd pol flt i₁ fp = true ↔
      pol.entryOrbit i₁ fp ∈ filterItemMultiset p pol flt := by
  simp only [containsKey, Bool.or_eq_true, findInBucket_eq_true_iff,
    mem_filterItemMultiset_iff p pol flt i₁ fp hfp halt]

/-! ## Algorithm 1: `TryInsert` and `Insert` (DFS Eviction) -/

/-- Concrete Algorithm 1 `TryInsert(bucket, tag)` (`main.tex:347-367`): scans words in wrap-around
order starting from `startWordIdx p tag`, uses SWAR `zeroMask` + `findFirstSetLane` to locate the
first empty lane, and writes `tag` via `replaceTag`. -/
@[expose] def tryInsertBucket (p : LayoutParams) (bucket : PackedBucket p)
    (tag : BitVec p.fpBits) : Option (PackedBucket p) :=
  let start := startWordIdx p tag
  (List.finRange p.wordsPerBucket).findSome? fun i =>
    let wIdx := wrapWordIdx p start i
    match findFirstSetLane p (zeroMask p (bucket wIdx)) with
    | some lane => some (Function.update bucket wIdx (replaceTag p (bucket wIdx) lane tag))
    | none => none

/-- Exact specification of `tryInsertBucket` (Algorithm 1, `main.tex:347-367`):
- if `tryInsertBucket p bucket tag = some bucket'`, there is an empty slot `s` such that
  `bucket' = writeSlot p bucket s tag`;
- if `tryInsertBucket p bucket tag = none`, every slot in `bucket` is occupied (`≠ 0`). -/
theorem tryInsertBucket_spec (p : LayoutParams) (bucket : PackedBucket p)
    (tag : BitVec p.fpBits) :
    (∀ bucket', tryInsertBucket p bucket tag = some bucket' →
      ∃ s : Fin p.bucketSize, readSlot p bucket s = 0 ∧ bucket' = writeSlot p bucket s tag) ∧
    (tryInsertBucket p bucket tag = none ↔ ∀ s : Fin p.bucketSize, readSlot p bucket s ≠ 0) := by
  constructor
  · intro bucket' hsome
    simp only [tryInsertBucket, List.findSome?_eq_some_iff] at hsome
    obtain ⟨_, i, _, _, hmatch, _⟩ := hsome
    split at hmatch
    · next lane hlane =>
      injection hmatch with hb
      have hzero := (findFirstSetLane_zeroMask_eq_some_iff p _ lane).mp hlane
      refine ⟨mkSlotIdx p (wrapWordIdx p (startWordIdx p tag) i) lane, ?_, ?_⟩
      · rw [readSlot_mkSlotIdx]; exact hzero.1
      · rw [← hb, update_replaceTag_eq_writeSlot]
    · cases hmatch
  · simp only [tryInsertBucket, List.findSome?_eq_none_iff, List.mem_finRange, true_implies]
    constructor
    · intro hnone s
      let wIdx := slotWordIdx p s
      let i := (wrapScanEquiv p (startWordIdx p tag)).symm wIdx
      have hi := hnone i
      have hwrap : wrapWordIdx p (startWordIdx p tag) i = wIdx :=
        (wrapScanEquiv p (startWordIdx p tag)).apply_symm_apply wIdx
      rw [hwrap] at hi
      cases hfind : findFirstSetLane p (zeroMask p (bucket wIdx)) with
      | none =>
        have hall := (findFirstSetLane_zeroMask_eq_none_iff p (bucket wIdx)).mp hfind
        exact hall (slotLaneIdx p s)
      | some lane =>
        rw [hfind] at hi
        cases hi
    · intro hall i
      have hnone_word : findFirstSetLane p
          (zeroMask p (bucket (wrapWordIdx p (startWordIdx p tag) i))) = none := by
        rw [findFirstSetLane_zeroMask_eq_none_iff]
        intro lane
        rw [← readSlot_mkSlotIdx]
        exact hall (mkSlotIdx p (wrapWordIdx p (startWordIdx p tag) i) lane)
      simp [hnone_word]

/-- Outcome of `insertDFS` (Algorithm 1, `main.tex:305-345`): either `.success flt'` or
`.failure flt' displacedBucket displacedTag` when `maxEvictions` is exhausted
(`main.tex:343-344`). -/
inductive InsertOutcome (p : LayoutParams) (m : ℕ) : Type where
  /-- Insertion succeeded with updated filter `flt`. -/
  | success (flt : PackedFilter p m)
  /-- Insertion hit `maxEvictions`; `displacedTag` from `displacedBucket` remains unplaced
  (caller must rebuild, `main.tex:343-344`). -/
  | failure (flt : PackedFilter p m) (displacedBucket : Fin m) (displacedTag : BitVec p.fpBits)

/-- Phase 2 eviction chain of Algorithm 1 (`main.tex:320-344`), parameterized by eviction slot
choices `pickSlot : ℕ → Fin p.bucketSize` and remaining budget `fuel`. -/
@[expose] def evictLoopDFS (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits))
    (pickSlot : ℕ → Fin p.bucketSize) :
    ℕ → ℕ → PackedFilter p m → Fin m → BitVec p.fpBits → InsertOutcome p m
  | 0, _, flt, b, tag => .failure flt b tag
  | fuel + 1, step, flt, b, tag =>
    let s := pickSlot step
    let wIdx := slotWordIdx p s
    let lIdx := slotLaneIdx p s
    let evicted := extractTag p (flt b wIdx) lIdx
    let bNew := Function.update (flt b) wIdx (replaceTag p (flt b wIdx) lIdx tag)
    let flt1 := Function.update flt b bNew
    if evicted = 0 then
      .success flt1
    else
      let bAlt := pol.altBucket b evicted
      let tagAlt := pol.altTag evicted
      match tryInsertBucket p (flt1 bAlt) tagAlt with
      | some bAlt' => .success (Function.update flt1 bAlt bAlt')
      | none => evictLoopDFS p pol pickSlot fuel (step + 1) flt1 bAlt tagAlt

/-- Concrete Algorithm 1 `Insert(key)` (`main.tex:305-345`): Phase 1 tries `tryInsertBucket` on
`i₁` then `i₂`; Phase 2 runs `evictLoopDFS` for up to `maxEvictions` steps starting from the
chosen candidate bucket. -/
@[expose] def insertDFS (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits))
    (maxEvictions : ℕ) (pickAlt : Bool) (pickSlot : ℕ → Fin p.bucketSize)
    (flt : PackedFilter p m) (i₁ : Fin m) (fp : BitVec p.fpBits) : InsertOutcome p m :=
  match tryInsertBucket p (flt i₁) fp with
  | some b₁' => .success (Function.update flt i₁ b₁')
  | none =>
    let i₂ := pol.altBucket i₁ fp
    let fp₂ := pol.altTag fp
    match tryInsertBucket p (flt i₂) fp₂ with
    | some b₂' => .success (Function.update flt i₂ b₂')
    | none =>
      if pickAlt then
        evictLoopDFS p pol pickSlot maxEvictions 0 flt i₂ fp₂
      else
        evictLoopDFS p pol pickSlot maxEvictions 0 flt i₁ fp

/-- When the primary bucket `i₁` accepts `fp` directly via `tryInsertBucket`, `insertDFS` succeeds
immediately in Phase 1 without eviction. -/
theorem insertDFS_eq_success_of_primary (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (maxEvictions : ℕ) (pickAlt : Bool)
    (pickSlot : ℕ → Fin p.bucketSize) (flt : PackedFilter p m) (i₁ : Fin m)
    (fp : BitVec p.fpBits) {b₁' : PackedBucket p}
    (h1 : tryInsertBucket p (flt i₁) fp = some b₁') :
    insertDFS p pol maxEvictions pickAlt pickSlot flt i₁ fp =
      .success (Function.update flt i₁ b₁') := by
  simp only [insertDFS, h1]

/-- Failure characterization for 1-step `insertDFS` (`maxEvictions = 1`, `pickAlt = false`):
if both candidate buckets `i₁` and `i₂` are full, slot `pickSlot 0` in `i₁` holds a non-zero tag
`evicted`, and its alternate bucket in the post-swap filter is also full, then `insertDFS` fails
with the displaced entry `(pol.altBucket i₁ evicted, pol.altTag evicted)`. -/
theorem insertDFS_one_failure_of_full (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (pickSlot : ℕ → Fin p.bucketSize)
    (flt : PackedFilter p m) (i₁ : Fin m) (fp : BitVec p.fpBits)
    (hfull1 : tryInsertBucket p (flt i₁) fp = none)
    (hfull2 : tryInsertBucket p (flt (pol.altBucket i₁ fp)) (pol.altTag fp) = none)
    (hev_nz : readSlot p (flt i₁) (pickSlot 0) ≠ 0)
    (hfullNext :
      let flt1 := Function.update flt i₁ (writeSlot p (flt i₁) (pickSlot 0) fp)
      let ev := readSlot p (flt i₁) (pickSlot 0)
      tryInsertBucket p (flt1 (pol.altBucket i₁ ev)) (pol.altTag ev) = none) :
    let flt1 := Function.update flt i₁ (writeSlot p (flt i₁) (pickSlot 0) fp)
    let ev := readSlot p (flt i₁) (pickSlot 0)
    insertDFS p pol 1 false pickSlot flt i₁ fp =
      .failure flt1 (pol.altBucket i₁ ev) (pol.altTag ev) := by
  dsimp only at hfullNext ⊢
  rw [insertDFS]
  dsimp only
  rw [hfull1, hfull2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [evictLoopDFS]
  dsimp only
  have hread : extractTag p (flt i₁ (slotWordIdx p (pickSlot 0)))
      (slotLaneIdx p (pickSlot 0)) = readSlot p (flt i₁) (pickSlot 0) := rfl
  have hwrite : Function.update (flt i₁) (slotWordIdx p (pickSlot 0))
      (replaceTag p (flt i₁ (slotWordIdx p (pickSlot 0))) (slotLaneIdx p (pickSlot 0)) fp) =
      writeSlot p (flt i₁) (pickSlot 0) fp := rfl
  rw [hread, hwrite]
  simp only [hev_nz, ↓reduceIte, hfullNext, evictLoopDFS]

/-- Helper invariant for `evictLoopDFS`: preserves exact multiset conservation across arbitrary
eviction chain lengths. -/
theorem evictLoopDFS_conservation (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits))
    (hpol_nz : ∀ t : BitVec p.fpBits, t ≠ 0 → pol.altTag t ≠ 0)
    (pickSlot : ℕ → Fin p.bucketSize) (fuel step : ℕ)
    (flt : PackedFilter p m) (b : Fin m) (tag : BitVec p.fpBits) (htag : tag ≠ 0) :
    match evictLoopDFS p pol pickSlot fuel step flt b tag with
    | .success flt' =>
      filterItemMultiset p pol flt' = pol.entryOrbit b tag ::ₘ filterItemMultiset p pol flt
    | .failure flt' b' t' =>
      t' ≠ 0 ∧
      pol.entryOrbit b' t' ::ₘ filterItemMultiset p pol flt' =
        pol.entryOrbit b tag ::ₘ filterItemMultiset p pol flt := by
  induction fuel generalizing step flt b tag with
  | zero =>
    dsimp only [evictLoopDFS]
    exact ⟨htag, rfl⟩
  | succ fuel ih =>
    unfold evictLoopDFS
    dsimp only
    set s := pickSlot step
    set evicted := extractTag p (flt b (slotWordIdx p s)) (slotLaneIdx p s)
    have hev_slot : readSlot p (flt b) s = evicted := rfl
    have hupd_eq : Function.update (flt b) (slotWordIdx p s)
        (replaceTag p (flt b (slotWordIdx p s)) (slotLaneIdx p s) tag) =
        writeSlot p (flt b) s tag := rfl
    rw [hupd_eq]
    set flt1 := Function.update flt b (writeSlot p (flt b) s tag)
    by_cases hev : evicted = 0
    · simp only [hev, ↓reduceIte]
      exact filterItemMultiset_writeSlot_empty p pol flt b s tag (hev_slot.trans hev) htag
    · simp only [hev, ↓reduceIte]
      have hswap : pol.entryOrbit b evicted ::ₘ filterItemMultiset p pol flt1 =
          pol.entryOrbit b tag ::ₘ filterItemMultiset p pol flt :=
        filterItemMultiset_writeSlot_swap p pol flt b s evicted tag hev_slot hev htag
      set bAlt := pol.altBucket b evicted
      set tagAlt := pol.altTag evicted
      have htagAlt : tagAlt ≠ 0 := hpol_nz evicted hev
      have horbit_eq : pol.entryOrbit bAlt tagAlt = pol.entryOrbit b evicted :=
        pol.entryOrbit_alt b evicted
      cases htry : tryInsertBucket p (flt1 bAlt) tagAlt with
      | some bAlt' =>
        dsimp only
        obtain ⟨sAlt, hsAlt_empty, hbAlt'⟩ :=
          (tryInsertBucket_spec p (flt1 bAlt) tagAlt).1 bAlt' htry
        rw [hbAlt', filterItemMultiset_writeSlot_empty p pol flt1 bAlt sAlt tagAlt hsAlt_empty
          htagAlt, horbit_eq, hswap]
      | none =>
        dsimp only
        have hrec := ih (step + 1) flt1 bAlt tagAlt htagAlt
        cases hout : evictLoopDFS p pol pickSlot fuel (step + 1) flt1 bAlt tagAlt with
        | success flt' =>
          rw [hout] at hrec
          dsimp only at hrec ⊢
          rw [hrec, horbit_eq, hswap]
        | failure flt' b' t' =>
          rw [hout] at hrec
          dsimp only at hrec ⊢
          exact ⟨hrec.1, by rw [hrec.2, horbit_eq, hswap]⟩

/-- **Algorithm 1 Exact Conservation Theorem** (`main.tex:300-345`):
- If `insertDFS` returns `.success flt'`, the stored multiset increases by **exactly**
  `pol.entryOrbit i₁ fp` (zero lost items, occupancy increases by `1`).
- If `insertDFS` returns `.failure flt' b' t'` (after `maxEvictions`), the multiset is conserved
  up to the single displaced non-zero entry `(b', t')`, explaining why the caller rebuilds
  (`main.tex:343-344`). -/
theorem insertDFS_conservation (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits))
    (hpol_nz : ∀ t : BitVec p.fpBits, t ≠ 0 → pol.altTag t ≠ 0)
    (maxEvictions : ℕ) (pickAlt : Bool) (pickSlot : ℕ → Fin p.bucketSize)
    (flt : PackedFilter p m) (i₁ : Fin m) (fp : BitVec p.fpBits) (hfp : fp ≠ 0) :
    match insertDFS p pol maxEvictions pickAlt pickSlot flt i₁ fp with
    | .success flt' =>
      filterItemMultiset p pol flt' = pol.entryOrbit i₁ fp ::ₘ filterItemMultiset p pol flt ∧
      filterOccupancy p flt' = filterOccupancy p flt + 1
    | .failure flt' b' t' =>
      t' ≠ 0 ∧
      pol.entryOrbit b' t' ::ₘ filterItemMultiset p pol flt' =
        pol.entryOrbit i₁ fp ::ₘ filterItemMultiset p pol flt ∧
      filterOccupancy p flt' = filterOccupancy p flt := by
  unfold insertDFS
  cases h1 : tryInsertBucket p (flt i₁) fp with
  | some b₁' =>
    obtain ⟨s₁, hs₁_empty, hb₁'⟩ := (tryInsertBucket_spec p (flt i₁) fp).1 b₁' h1
    have hm := filterItemMultiset_writeSlot_empty p pol flt i₁ s₁ fp hs₁_empty hfp
    rw [← hb₁'] at hm
    refine ⟨hm, ?_⟩
    rw [← card_filterItemMultiset p pol, ← card_filterItemMultiset p pol, hm, Multiset.card_cons]
  | none =>
    dsimp only
    cases h2 : tryInsertBucket p (flt (pol.altBucket i₁ fp)) (pol.altTag fp) with
    | some b₂' =>
      obtain ⟨s₂, hs₂_empty, hb₂'⟩ :=
        (tryInsertBucket_spec p (flt (pol.altBucket i₁ fp)) (pol.altTag fp)).1 b₂' h2
      have hm := filterItemMultiset_writeSlot_empty p pol flt (pol.altBucket i₁ fp) s₂
        (pol.altTag fp) hs₂_empty (hpol_nz fp hfp)
      rw [← hb₂', pol.entryOrbit_alt] at hm
      refine ⟨hm, ?_⟩
      rw [← card_filterItemMultiset p pol, ← card_filterItemMultiset p pol, hm, Multiset.card_cons]
    | none =>
      cases pickAlt
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hloop := evictLoopDFS_conservation p pol hpol_nz pickSlot maxEvictions 0 flt i₁ fp hfp
        cases hout : evictLoopDFS p pol pickSlot maxEvictions 0 flt i₁ fp with
        | success flt' =>
          rw [hout] at hloop
          refine ⟨hloop, ?_⟩
          rw [← card_filterItemMultiset p pol, ← card_filterItemMultiset p pol, hloop,
            Multiset.card_cons]
        | failure flt' b' t' =>
          rw [hout] at hloop
          refine ⟨hloop.1, hloop.2, ?_⟩
          have hcard := congrArg Multiset.card hloop.2
          simp only [Multiset.card_cons, card_filterItemMultiset] at hcard
          omega
      · simp only [↓reduceIte]
        have hloop := evictLoopDFS_conservation p pol hpol_nz pickSlot maxEvictions 0 flt
          (pol.altBucket i₁ fp) (pol.altTag fp) (hpol_nz fp hfp)
        rw [pol.entryOrbit_alt] at hloop
        cases hout : evictLoopDFS p pol pickSlot maxEvictions 0 flt
            (pol.altBucket i₁ fp) (pol.altTag fp) with
        | success flt' =>
          rw [hout] at hloop
          refine ⟨hloop, ?_⟩
          rw [← card_filterItemMultiset p pol, ← card_filterItemMultiset p pol, hloop,
            Multiset.card_cons]
        | failure flt' b' t' =>
          rw [hout] at hloop
          refine ⟨hloop.1, hloop.2, ?_⟩
          have hcard := congrArg Multiset.card hloop.2
          simp only [Multiset.card_cons, card_filterItemMultiset] at hcard
          omega

/-! ## Algorithm 3: `TryRemove` and `Remove` (Safe Deletion & False-Deletion Hazard) -/

/-- Concrete Algorithm 3 `TryRemove(bucket, targetTag)` (`main.tex:457-480`): scans words in
wrap-around order starting from `startWordIdx p targetTag`, uses SWAR
`zeroMask (word ^^^ broadcastTag p targetTag)` + `findFirstSetLane`, and writes `0` (`EMPTY`)
into the matching slot. -/
@[expose] def tryRemoveBucket (p : LayoutParams) (bucket : PackedBucket p)
    (targetTag : BitVec p.fpBits) : Option (PackedBucket p) :=
  let start := startWordIdx p targetTag
  let pattern := broadcastTag p targetTag
  (List.finRange p.wordsPerBucket).findSome? fun i =>
    let wIdx := wrapWordIdx p start i
    match findFirstSetLane p (zeroMask p (bucket wIdx ^^^ pattern)) with
    | some lane => some (Function.update bucket wIdx (replaceTag p (bucket wIdx) lane 0))
    | none => none

/-- Exact specification of `tryRemoveBucket` (Algorithm 3, `main.tex:457-480`). -/
theorem tryRemoveBucket_spec (p : LayoutParams) (bucket : PackedBucket p)
    (targetTag : BitVec p.fpBits) :
    (∀ bucket', tryRemoveBucket p bucket targetTag = some bucket' →
      ∃ s : Fin p.bucketSize,
        readSlot p bucket s = targetTag ∧ bucket' = writeSlot p bucket s 0) ∧
    (tryRemoveBucket p bucket targetTag = none ↔
      ∀ s : Fin p.bucketSize, readSlot p bucket s ≠ targetTag) := by
  constructor
  · intro bucket' hsome
    simp only [tryRemoveBucket, List.findSome?_eq_some_iff] at hsome
    obtain ⟨_, i, _, _, hmatch, _⟩ := hsome
    split at hmatch
    · next lane hlane =>
      injection hmatch with hb
      have hmatch_lane :=
        (findFirstSetLane_xor_broadcast_eq_some_iff p _ targetTag lane).mp hlane
      refine ⟨mkSlotIdx p (wrapWordIdx p (startWordIdx p targetTag) i) lane, ?_, ?_⟩
      · rw [readSlot_mkSlotIdx]; exact hmatch_lane.1
      · rw [← hb, update_replaceTag_eq_writeSlot]
    · cases hmatch
  · simp only [tryRemoveBucket, List.findSome?_eq_none_iff, List.mem_finRange, true_implies]
    constructor
    · intro hnone s
      let wIdx := slotWordIdx p s
      let i := (wrapScanEquiv p (startWordIdx p targetTag)).symm wIdx
      have hi := hnone i
      have hwrap : wrapWordIdx p (startWordIdx p targetTag) i = wIdx :=
        (wrapScanEquiv p (startWordIdx p targetTag)).apply_symm_apply wIdx
      rw [hwrap] at hi
      cases hfind : findFirstSetLane p (zeroMask p (bucket wIdx ^^^ broadcastTag p targetTag)) with
      | none =>
        have hall := (findFirstSetLane_zeroMask_eq_none_iff p _).mp hfind
        intro heq
        apply hall (slotLaneIdx p s)
        rw [extractTag_xor, extractTag_broadcastTag]
        have hread : extractTag p (bucket wIdx) (slotLaneIdx p s) = targetTag := heq
        rw [hread]
        simp
      | some lane =>
        rw [hfind] at hi
        cases hi
    · intro hall i
      have hnone_word : findFirstSetLane p
          (zeroMask p (bucket (wrapWordIdx p (startWordIdx p targetTag) i) ^^^
            broadcastTag p targetTag)) = none := by
        rw [findFirstSetLane_zeroMask_eq_none_iff]
        intro lane h0
        rw [extractTag_xor, extractTag_broadcastTag] at h0
        have heq : extractTag p (bucket (wrapWordIdx p (startWordIdx p targetTag) i)) lane =
            targetTag := by
          have := congrArg (· ^^^ targetTag) h0
          simpa [BitVec.xor_assoc] using this
        have hread : readSlot p bucket
            (mkSlotIdx p (wrapWordIdx p (startWordIdx p targetTag) i) lane) = targetTag := by
          rw [readSlot_mkSlotIdx]
          exact heq
        exact hall (mkSlotIdx p (wrapWordIdx p (startWordIdx p targetTag) i) lane) hread
      simp [hnone_word]

/-- Concrete Algorithm 3 `Remove(key)` (`main.tex:447-455`): attempts `tryRemoveBucket` in `i₁`,
then in `pol.altBucket i₁ fp`. -/
@[expose] def removeKey (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m)
    (i₁ : Fin m) (fp : BitVec p.fpBits) : Option (PackedFilter p m) :=
  match tryRemoveBucket p (flt i₁) fp with
  | some b₁' => some (Function.update flt i₁ b₁')
  | none =>
    let i₂ := pol.altBucket i₁ fp
    let fp₂ := pol.altTag fp
    match tryRemoveBucket p (flt i₂) fp₂ with
    | some b₂' => some (Function.update flt i₂ b₂')
    | none => none

/-- **Algorithm 3 Exact Deletion Theorem** (`main.tex:442-481`):
- `removeKey` succeeds iff `pol.entryOrbit i₁ fp ∈ filterItemMultiset p pol flt`;
- on success `some flt'`, it removes **exactly one** copy of `pol.entryOrbit i₁ fp` from
  `filterItemMultiset` and decrements occupancy by `1`. -/
theorem removeKey_spec (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m)
    (i₁ : Fin m) (fp : BitVec p.fpBits) (hfp : fp ≠ 0) (halt : pol.altTag fp ≠ 0) :
    (∀ flt', removeKey p pol flt i₁ fp = some flt' →
      pol.entryOrbit i₁ fp ::ₘ filterItemMultiset p pol flt' = filterItemMultiset p pol flt ∧
      filterOccupancy p flt' + 1 = filterOccupancy p flt) ∧
    (removeKey p pol flt i₁ fp = none ↔
      pol.entryOrbit i₁ fp ∉ filterItemMultiset p pol flt) := by
  constructor
  · intro flt' hsome
    unfold removeKey at hsome
    cases h1 : tryRemoveBucket p (flt i₁) fp with
    | some b₁' =>
      rw [h1] at hsome
      injection hsome with hflt'
      obtain ⟨s₁, hs₁, hb₁'⟩ := (tryRemoveBucket_spec p (flt i₁) fp).1 b₁' h1
      have hclr := filterItemMultiset_writeSlot_clear p pol flt i₁ s₁ fp hs₁ hfp
      rw [← hb₁', hflt'] at hclr
      refine ⟨hclr, ?_⟩
      have hcard := congrArg Multiset.card hclr
      simpa only [Multiset.card_cons, card_filterItemMultiset] using hcard
    | none =>
      rw [h1] at hsome
      dsimp only at hsome
      cases h2 : tryRemoveBucket p (flt (pol.altBucket i₁ fp)) (pol.altTag fp) with
      | some b₂' =>
        rw [h2] at hsome
        injection hsome with hflt'
        obtain ⟨s₂, hs₂, hb₂'⟩ :=
          (tryRemoveBucket_spec p (flt (pol.altBucket i₁ fp)) (pol.altTag fp)).1 b₂' h2
        have hclr := filterItemMultiset_writeSlot_clear p pol flt (pol.altBucket i₁ fp) s₂
          (pol.altTag fp) hs₂ halt
        rw [pol.entryOrbit_alt, ← hb₂', hflt'] at hclr
        refine ⟨hclr, ?_⟩
        have hcard := congrArg Multiset.card hclr
        simpa only [Multiset.card_cons, card_filterItemMultiset] using hcard
      | none =>
        rw [h2] at hsome
        cases hsome
  · rw [mem_filterItemMultiset_iff p pol flt i₁ fp hfp halt]
    unfold removeKey
    cases h1 : tryRemoveBucket p (flt i₁) fp with
    | some b₁' =>
      obtain ⟨s₁, hs₁, _⟩ := (tryRemoveBucket_spec p (flt i₁) fp).1 b₁' h1
      simp only [reduceCtorEq, false_iff, not_not]
      exact Or.inl ⟨s₁, hs₁⟩
    | none =>
      have hnone1 := (tryRemoveBucket_spec p (flt i₁) fp).2.mp h1
      dsimp only
      cases h2 : tryRemoveBucket p (flt (pol.altBucket i₁ fp)) (pol.altTag fp) with
      | some b₂' =>
        obtain ⟨s₂, hs₂, _⟩ :=
          (tryRemoveBucket_spec p (flt (pol.altBucket i₁ fp)) (pol.altTag fp)).1 b₂' h2
        simp only [reduceCtorEq, false_iff, not_not]
        exact Or.inr ⟨s₂, hs₂⟩
      | none =>
        have hnone2 :=
          (tryRemoveBucket_spec p (flt (pol.altBucket i₁ fp)) (pol.altTag fp)).2.mp h2
        simp only [true_iff, not_or, not_exists]
        exact ⟨hnone1, hnone2⟩

/-- Safe deletion under fingerprint collision (Section 2.1, `main.tex:187-188`): if two distinct
inserted keys share the same orbit (multiplicity `≥ 2`), deleting one leaves the other queryable
(`containsKey = true`). -/
theorem removeKey_preserves_colliding_key (p : LayoutParams) (loadWidth : ℕ)
    (hlw : 0 < loadWidth) (hdvd : loadWidth ∣ p.wordsPerBucket) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt flt' : PackedFilter p m)
    (i₁ : Fin m) (fp : BitVec p.fpBits) (hfp : fp ≠ 0) (halt : pol.altTag fp ≠ 0)
    (hmult : 2 ≤ (filterItemMultiset p pol flt).count (pol.entryOrbit i₁ fp))
    (hrem : removeKey p pol flt i₁ fp = some flt') :
    containsKey p loadWidth hlw hdvd pol flt' i₁ fp = true := by
  classical
  have hcons := ((removeKey_spec p pol flt i₁ fp hfp halt).1 flt' hrem).1
  rw [containsKey_eq_true_iff p loadWidth hlw hdvd pol flt' i₁ fp hfp halt]
  have hcnt := congrArg (Multiset.count (pol.entryOrbit i₁ fp)) hcons
  rw [Multiset.count_cons_self] at hcnt
  exact Multiset.count_pos.mp (by omega)

/-- False-deletion hazard (Section 2.1, `main.tex:188`): deleting an absent key that collides in
orbit with a uniquely present key removes that fingerprint, causing `containsKey` to return
`false`. -/
theorem false_deletion_hazard (p : LayoutParams) (loadWidth : ℕ)
    (hlw : 0 < loadWidth) (hdvd : loadWidth ∣ p.wordsPerBucket) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt flt' : PackedFilter p m)
    (i₁ : Fin m) (fp : BitVec p.fpBits) (hfp : fp ≠ 0) (halt : pol.altTag fp ≠ 0)
    (hmult : (filterItemMultiset p pol flt).count (pol.entryOrbit i₁ fp) = 1)
    (hrem : removeKey p pol flt i₁ fp = some flt') :
    containsKey p loadWidth hlw hdvd pol flt' i₁ fp = false := by
  classical
  have hcons := ((removeKey_spec p pol flt i₁ fp hfp halt).1 flt' hrem).1
  have hcnt := congrArg (Multiset.count (pol.entryOrbit i₁ fp)) hcons
  rw [Multiset.count_cons_self] at hcnt
  have hzero : (filterItemMultiset p pol flt').count (pol.entryOrbit i₁ fp) = 0 := by omega
  have hnotmem : pol.entryOrbit i₁ fp ∉ filterItemMultiset p pol flt' :=
    Multiset.count_eq_zero.mp hzero
  cases hb : containsKey p loadWidth hlw hdvd pol flt' i₁ fp
  · rfl
  · exact absurd ((containsKey_eq_true_iff p loadWidth hlw hdvd pol flt' i₁ fp hfp halt).mp hb)
      hnotmem

/-! ## Section 4.6.1: BFS Two-Step Lock-Free Eviction Protocol -/

/-- Result of executing Step 1 (speculative insertion of candidate `cand` into its alternate
bucket) of the BFS two-step lock-free relocation (`main.tex:492-495`). -/
@[expose] def bfsStep1SpeculativeInsert (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt : PackedFilter p m)
    (b : Fin m) (s : Fin p.bucketSize) : Option (PackedFilter p m) :=
  let cand := readSlot p (flt b) s
  let bAlt := pol.altBucket b cand
  let candAlt := pol.altTag cand
  (tryInsertBucket p (flt bAlt) candAlt).map fun bAlt' => Function.update flt bAlt bAlt'

/-- Step 2a (commit path): atomically replace candidate slot `(b, s)` with `newTag` after Step 1
succeeded (`main.tex:494`). -/
@[expose] def bfsStep2Commit (p : LayoutParams) {m : ℕ} (fltMid : PackedFilter p m)
    (b : Fin m) (s : Fin p.bucketSize) (newTag : BitVec p.fpBits) : PackedFilter p m :=
  Function.update fltMid b (writeSlot p (fltMid b) s newTag)

/-- Step 2b (rollback path): remove the speculatively inserted candidate from `bAlt` when the
CAS on `(b, s)` fails due to concurrent modification (`main.tex:495`). -/
@[expose] def bfsStep2Rollback (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (fltMid : PackedFilter p m)
    (b : Fin m) (cand : BitVec p.fpBits) : Option (PackedFilter p m) :=
  let bAlt := pol.altBucket b cand
  let candAlt := pol.altTag cand
  (tryRemoveBucket p (fltMid bAlt) candAlt).map fun bAlt' => Function.update fltMid bAlt bAlt'

/-- Characterization of a successful BFS Step 1 speculative insertion. -/
theorem bfsStep1SpeculativeInsert_eq_some_iff (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt fltMid : PackedFilter p m)
    (b : Fin m) (s : Fin p.bucketSize) :
    bfsStep1SpeculativeInsert p pol flt b s = some fltMid ↔
      ∃ bAlt',
        tryInsertBucket p (flt (pol.altBucket b (readSlot p (flt b) s)))
          (pol.altTag (readSlot p (flt b) s)) = some bAlt' ∧
        Function.update flt (pol.altBucket b (readSlot p (flt b) s)) bAlt' = fltMid := by
  simp only [bfsStep1SpeculativeInsert, Option.map_eq_some_iff]

/-- Characterization of a successful BFS Step 2 rollback. -/
theorem bfsStep2Rollback_eq_some_iff (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (fltMid fltRb : PackedFilter p m)
    (b : Fin m) (cand : BitVec p.fpBits) :
    bfsStep2Rollback p pol fltMid b cand = some fltRb ↔
      ∃ bAlt',
        tryRemoveBucket p (fltMid (pol.altBucket b cand)) (pol.altTag cand) = some bAlt' ∧
        Function.update fltMid (pol.altBucket b cand) bAlt' = fltRb := by
  simp only [bfsStep2Rollback, Option.map_eq_some_iff]

/-- **BFS Two-Step Relocation Exact Safety Theorem** (Section 4.6.1, `main.tex:492-495`):
1. **Zero transient false negatives**: in the intermediate state `fltMid` after Step 1, every
   existing orbit (including `cand`) remains present in `filterItemMultiset` (indeed `cand` is
   temporarily duplicated rather than transiently absent).
2. **Exact commit**: Step 2a (`bfsStep2Commit`) yields `pol.entryOrbit b newTag ::ₘ old` with
   zero duplicates of `cand` (even if `pol.altBucket b cand = b`, because the speculative
   insertion wrote into an `EMPTY` slot distinct from `s`!).
3. **Zero-duplicate rollback**: if Step 2 CAS fails and rolls back on `fltMid`, `bfsStep2Rollback`
   succeeds and restores `filterItemMultiset` identically to `flt`. -/
theorem bfsTwoStep_safety (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (flt fltMid : PackedFilter p m)
    (b : Fin m) (s : Fin p.bucketSize) (newTag : BitVec p.fpBits)
    (hcand_nz : readSlot p (flt b) s ≠ 0)
    (halt_nz : pol.altTag (readSlot p (flt b) s) ≠ 0)
    (hnew_nz : newTag ≠ 0)
    (hstep1 : bfsStep1SpeculativeInsert p pol flt b s = some fltMid) :
    let cand := readSlot p (flt b) s
    (filterItemMultiset p pol fltMid =
      pol.entryOrbit b cand ::ₘ filterItemMultiset p pol flt) ∧
    (filterItemMultiset p pol (bfsStep2Commit p fltMid b s newTag) =
      pol.entryOrbit b newTag ::ₘ filterItemMultiset p pol flt) ∧
    (∃ fltRb, bfsStep2Rollback p pol fltMid b cand = some fltRb ∧
      filterItemMultiset p pol fltRb = filterItemMultiset p pol flt) := by
  dsimp only
  set cand := readSlot p (flt b) s
  set bAlt := pol.altBucket b cand
  set candAlt := pol.altTag cand
  simp only [bfsStep1SpeculativeInsert, Option.map_eq_some_iff] at hstep1
  obtain ⟨bAlt', htry, rfl⟩ := hstep1
  obtain ⟨sAlt, hsAlt_empty, hbAlt'⟩ := (tryInsertBucket_spec p (flt bAlt) candAlt).1 bAlt' htry
  have hmid_ms : filterItemMultiset p pol (Function.update flt bAlt bAlt') =
      pol.entryOrbit b cand ::ₘ filterItemMultiset p pol flt := by
    rw [hbAlt', filterItemMultiset_writeSlot_empty p pol flt bAlt sAlt candAlt hsAlt_empty halt_nz,
      pol.entryOrbit_alt]
  -- Crucially, slot `(b, s)` still holds `cand` in `fltMid` even when `bAlt = b`!
  have hslot_mid : readSlot p (Function.update flt bAlt bAlt' b) s = cand := by
    by_cases hbb : b = bAlt
    · rw [hbb, Function.update_self, hbAlt']
      have hsne : s ≠ sAlt := fun heq => hcand_nz (by
        change readSlot p (flt b) s = 0
        rw [heq, hbb]
        exact hsAlt_empty)
      rw [readSlot_writeSlot_ne p (flt bAlt) hsne candAlt, ← hbb]
    · rw [Function.update_of_ne hbb]
  refine ⟨hmid_ms, ?_, ?_⟩
  · -- Commit path
    have hswp := filterItemMultiset_writeSlot_swap p pol (Function.update flt bAlt bAlt') b s
      cand newTag hslot_mid hcand_nz hnew_nz
    rw [hmid_ms, Multiset.cons_swap] at hswp
    exact (Multiset.cons_inj_right _).mp hswp
  · -- Rollback path
    have hex_cand : ∃ u : Fin p.bucketSize,
        readSlot p (Function.update flt bAlt bAlt' bAlt) u = candAlt := by
      refine ⟨sAlt, ?_⟩
      rw [Function.update_self, hbAlt', readSlot_writeSlot_self]
    cases hrem : tryRemoveBucket p (Function.update flt bAlt bAlt' bAlt) candAlt with
    | none =>
      exfalso
      have hall := (tryRemoveBucket_spec p _ candAlt).2.mp hrem
      obtain ⟨u, hu⟩ := hex_cand
      exact hall u hu
    | some bRb =>
      refine ⟨Function.update (Function.update flt bAlt bAlt') bAlt bRb, ?_, ?_⟩
      · simp only [bfsStep2Rollback, Option.map_eq_some_iff]
        exact ⟨bRb, hrem, rfl⟩
      · obtain ⟨u, hu, hbRb⟩ := (tryRemoveBucket_spec p _ candAlt).1 bRb hrem
        have hclr := filterItemMultiset_writeSlot_clear p pol (Function.update flt bAlt bAlt')
          bAlt u candAlt hu halt_nz
        rw [← hbRb, pol.entryOrbit_alt, hmid_ms] at hclr
        exact (Multiset.cons_inj_right _).mp hclr

/-- Single-level BFS lookahead inspection (Section 4.6.1, `main.tex:489-498`): inspects up to
`inspectCount` slots (canonically `p.bucketSize / 2`) in bucket `b`, and if any candidate's
alternate bucket has an empty slot, completes insertion in **depth 1** via two-step relocation. -/
@[expose] def bfsLookaheadInsert (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (inspectCount : ℕ)
    (flt : PackedFilter p m) (b : Fin m) (newTag : BitVec p.fpBits) :
    Option (PackedFilter p m) :=
  ((List.finRange p.bucketSize).take inspectCount).findSome? fun s =>
    if readSlot p (flt b) s = 0 then
      none
    else
      (bfsStep1SpeculativeInsert p pol flt b s).map fun fltMid =>
        bfsStep2Commit p fltMid b s newTag

/-- **BFS Depth-1 Completion Theorem** (Section 4.6.1, `main.tex:488-498, 704`): whenever any
inspected slot `s` (`s.val < inspectCount`) in full bucket `b` has a non-full alternate bucket,
`bfsLookaheadInsert` succeeds in a single relocation step with exact multiset conservation. -/
theorem bfsLookaheadInsert_spec (p : LayoutParams) {m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits))
    (hpol_nz : ∀ t : BitVec p.fpBits, t ≠ 0 → pol.altTag t ≠ 0)
    (inspectCount : ℕ) (flt : PackedFilter p m) (b : Fin m) (newTag : BitVec p.fpBits)
    (hnew_nz : newTag ≠ 0) :
    (∀ flt', bfsLookaheadInsert p pol inspectCount flt b newTag = some flt' →
      filterItemMultiset p pol flt' = pol.entryOrbit b newTag ::ₘ filterItemMultiset p pol flt) ∧
    ((∃ s : Fin p.bucketSize, s.val < inspectCount ∧ readSlot p (flt b) s ≠ 0 ∧
      ∃ sAlt : Fin p.bucketSize, readSlot p (flt (pol.altBucket b (readSlot p (flt b) s))) sAlt = 0)
      → (bfsLookaheadInsert p pol inspectCount flt b newTag).isSome) := by
  constructor
  · intro flt' hsome
    simp only [bfsLookaheadInsert, List.findSome?_eq_some_iff] at hsome
    obtain ⟨_, s, _, _, hcond, _⟩ := hsome
    split at hcond
    · cases hcond
    · next hcand_nz =>
      simp only [Option.map_eq_some_iff] at hcond
      obtain ⟨fltMid, hstep1, rfl⟩ := hcond
      exact (bfsTwoStep_safety p pol flt fltMid b s newTag hcand_nz
        (hpol_nz _ hcand_nz) hnew_nz hstep1).2.1
  · rintro ⟨s, hs_lt, hcand_nz, sAlt, hsAlt⟩
    rw [Option.isSome_iff_ne_none]
    intro hnone
    simp only [bfsLookaheadInsert, List.findSome?_eq_none_iff] at hnone
    have hs_mem : s ∈ (List.finRange p.bucketSize).take inspectCount := by
      rw [List.mem_iff_getElem]
      have hlen : ((List.finRange p.bucketSize).take inspectCount).length =
          min inspectCount p.bucketSize := by simp
      refine ⟨s.val, by rw [hlen]; exact lt_min hs_lt s.isLt, ?_⟩
      simp
    have hnone_s := hnone s hs_mem
    simp only [hcand_nz, ↓reduceIte, Option.map_eq_none_iff, bfsStep1SpeculativeInsert] at hnone_s
    have hall := (tryInsertBucket_spec p _ (pol.altTag (readSlot p (flt b) s))).2.mp hnone_s
    exact hall sAlt hsAlt

/-! ## Dynamic AMQ Replay & Zero-False-Negative Contract (`ApproximateMembership`) -/

/-- Replay a sequence of `Cslib.DataStructure.ApproximateMembership.Op U` operations on a
bit-packed Cuckoo-GPU filter using Algorithms 1, 2, and 3, returning the final filter and
transcript when every insertion succeeds (and `none` if any insertion hits `maxEvictions`). -/
@[expose] def replayOps (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) {U m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits))
    (primary : Fin U → Fin m) (fpOf : Fin U → BitVec p.fpBits)
    (maxEvictions : ℕ) (pickAlt : ℕ → Bool) (pickSlot : ℕ → ℕ → Fin p.bucketSize) :
    ℕ → PackedFilter p m → List (Op U) → Option (PackedFilter p m × List (Label U))
  | _, flt, [] => some (flt, [])
  | step, flt, .insert u :: rest =>
    match insertDFS p pol maxEvictions (pickAlt step) (pickSlot step) flt (primary u) (fpOf u) with
    | .success flt' =>
      (replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
        (step + 1) flt' rest).map fun res => (res.1, ⟨.insert u, ()⟩ :: res.2)
    | .failure _ _ _ => none
  | step, flt, .delete u :: rest =>
    match removeKey p pol flt (primary u) (fpOf u) with
    | some flt' =>
      (replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
        (step + 1) flt' rest).map fun res => (res.1, ⟨.delete u, ()⟩ :: res.2)
    | none => none
  | step, flt, .query u :: rest =>
    let ans := containsKey p loadWidth hlw hdvd pol flt (primary u) (fpOf u)
    (replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
      (step + 1) flt rest).map fun res => (res.1, ⟨.query u, ans⟩ :: res.2)

/-- Replaying the empty operation list leaves the filter unchanged and produces `[]`. -/
theorem replayOps_nil (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) {U m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (primary : Fin U → Fin m)
    (fpOf : Fin U → BitVec p.fpBits) (maxEvictions : ℕ) (pickAlt : ℕ → Bool)
    (pickSlot : ℕ → ℕ → Fin p.bucketSize) (step : ℕ) (flt : PackedFilter p m) :
    replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
      step flt [] = some (flt, []) := rfl

/-- Step equation of `replayOps` on a succeeding `insert` operation. -/
theorem replayOps_cons_insert_success (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) {U m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (primary : Fin U → Fin m)
    (fpOf : Fin U → BitVec p.fpBits) (maxEvictions : ℕ) (pickAlt : ℕ → Bool)
    (pickSlot : ℕ → ℕ → Fin p.bucketSize) (step : ℕ) (flt flt1 : PackedFilter p m)
    (u : Fin U) (rest : List (Op U))
    (hins : insertDFS p pol maxEvictions (pickAlt step) (pickSlot step) flt
      (primary u) (fpOf u) = .success flt1) :
    replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
      step flt (.insert u :: rest) =
      (replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
        (step + 1) flt1 rest).map fun res => (res.1, ⟨.insert u, ()⟩ :: res.2) := by
  simp only [replayOps, hins]

/-- Step equation of `replayOps` on a succeeding `delete` operation. -/
theorem replayOps_cons_delete_some (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) {U m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (primary : Fin U → Fin m)
    (fpOf : Fin U → BitVec p.fpBits) (maxEvictions : ℕ) (pickAlt : ℕ → Bool)
    (pickSlot : ℕ → ℕ → Fin p.bucketSize) (step : ℕ) (flt flt1 : PackedFilter p m)
    (u : Fin U) (rest : List (Op U))
    (hrem : removeKey p pol flt (primary u) (fpOf u) = some flt1) :
    replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
      step flt (.delete u :: rest) =
      (replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
        (step + 1) flt1 rest).map fun res => (res.1, ⟨.delete u, ()⟩ :: res.2) := by
  simp only [replayOps, hrem]

/-- Step equation of `replayOps` on a `query` operation. -/
theorem replayOps_cons_query (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) {U m : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits)) (primary : Fin U → Fin m)
    (fpOf : Fin U → BitVec p.fpBits) (maxEvictions : ℕ) (pickAlt : ℕ → Bool)
    (pickSlot : ℕ → ℕ → Fin p.bucketSize) (step : ℕ) (flt : PackedFilter p m)
    (u : Fin U) (rest : List (Op U)) :
    replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
      step flt (.query u :: rest) =
      (replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
        (step + 1) flt rest).map fun res =>
          (res.1, ⟨.query u, containsKey p loadWidth hlw hdvd pol flt (primary u) (fpOf u)⟩ ::
            res.2) := rfl

/-- Helper: invariant along `replayOps` starting from any active key set `S` whose orbit multiset
matches `flt`. -/
private theorem replayOps_invariant (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) {U m n : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits))
    (hpol_nz : ∀ t : BitVec p.fpBits, t ≠ 0 → pol.altTag t ≠ 0)
    (primary : Fin U → Fin m) (fpOf : Fin U → BitVec p.fpBits)
    (hfp_nz : ∀ u : Fin U, fpOf u ≠ 0)
    (maxEvictions : ℕ) (pickAlt : ℕ → Bool) (pickSlot : ℕ → ℕ → Fin p.bucketSize) :
    ∀ (ops : List (Op U)) (step : ℕ) (S : Finset (Fin U)) (flt flt' : PackedFilter p m)
      (tr : List (Label U)),
      ValidOpSeqFrom n S ops →
      filterItemMultiset p pol flt = S.val.map (fun u => pol.entryOrbit (primary u) (fpOf u)) →
      replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
        step flt ops = some (flt', tr) →
      filterItemMultiset p pol flt' =
        (activeSetFrom S ops).val.map (fun u => pol.entryOrbit (primary u) (fpOf u)) ∧
      tr.length = ops.length ∧
      ∀ idx < ops.length, ∀ u : Fin U,
        ops[idx]? = some (.query u) →
        u ∈ activeSetFrom S (ops.take idx) →
        tr[idx]? = some ⟨.query u, true⟩ := by
  classical
  intro ops
  induction ops with
  | nil =>
    intro step S flt flt' tr _ hinv hrep
    simp only [replayOps, Option.some.injEq, Prod.mk.injEq] at hrep
    obtain ⟨rfl, rfl⟩ := hrep
    exact ⟨hinv, rfl, fun idx hidx => by simp at hidx⟩
  | cons o rest ih =>
    intro step S flt flt' tr hv hinv hrep
    cases o with
    | insert u =>
      simp only [replayOps] at hrep
      have hcons := insertDFS_conservation p pol hpol_nz maxEvictions (pickAlt step)
        (pickSlot step) flt (primary u) (fpOf u) (hfp_nz u)
      cases hout : insertDFS p pol maxEvictions (pickAlt step) (pickSlot step)
          flt (primary u) (fpOf u) with
      | failure _ _ _ =>
        rw [hout] at hrep
        cases hrep
      | success flt1 =>
        rw [hout] at hrep hcons
        simp only [Option.map_eq_some_iff] at hrep
        obtain ⟨⟨flt2, tr2⟩, hrec, hpair⟩ := hrep
        injection hpair with hflt2 htr
        subst hflt2; subst htr
        have hu_notMem : u ∉ S := hv.1.1
        have hinv1 : filterItemMultiset p pol flt1 =
            (insert u S).val.map (fun v => pol.entryOrbit (primary v) (fpOf v)) := by
          rw [hcons.1, hinv, Finset.insert_val_of_notMem hu_notMem, Multiset.map_cons]
        obtain ⟨hfinal, hlen, hq⟩ := ih (step + 1) (insert u S) flt1 flt2 tr2 hv.2 hinv1 hrec
        refine ⟨by simpa [activeSetFrom_cons, stepSet_insert] using hfinal, by simp [hlen], ?_⟩
        intro idx hidx v hop hv_mem
        cases idx with
        | zero => simp at hop
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at hop ⊢
          have hlt' : idx' < rest.length := by simpa using hidx
          have hv_mem' : v ∈ activeSetFrom (insert u S) (rest.take idx') := by
            simpa [activeSetFrom_cons, stepSet_insert] using hv_mem
          exact hq idx' hlt' v hop hv_mem'
    | delete u =>
      simp only [replayOps] at hrep
      have hu_mem : u ∈ S := hv.1
      have horb_mem : pol.entryOrbit (primary u) (fpOf u) ∈ filterItemMultiset p pol flt := by
        rw [hinv]
        exact Multiset.mem_map.mpr ⟨u, hu_mem, rfl⟩
      cases hrem : removeKey p pol flt (primary u) (fpOf u) with
      | none =>
        rw [hrem] at hrep
        cases hrep
      | some flt1 =>
        rw [hrem] at hrep
        simp only [Option.map_eq_some_iff] at hrep
        obtain ⟨⟨flt2, tr2⟩, hrec, hpair⟩ := hrep
        injection hpair with hflt2 htr
        subst hflt2; subst htr
        have hclr := ((removeKey_spec p pol flt (primary u) (fpOf u)
          (hfp_nz u) (hpol_nz _ (hfp_nz u))).1 flt1 hrem).1
        have hinv1 : filterItemMultiset p pol flt1 =
            (S.erase u).val.map (fun v => pol.entryOrbit (primary v) (fpOf v)) := by
          have hS_split : u ::ₘ (S.erase u).val = S.val := by
            rw [← Finset.insert_val_of_notMem (Finset.notMem_erase u S), Finset.insert_erase hu_mem]
          have hmap_split : pol.entryOrbit (primary u) (fpOf u) ::ₘ
              (S.erase u).val.map (fun v => pol.entryOrbit (primary v) (fpOf v)) =
              S.val.map (fun v => pol.entryOrbit (primary v) (fpOf v)) := by
            rw [← hS_split, Multiset.map_cons]
          rw [hinv, ← hmap_split] at hclr
          exact (Multiset.cons_inj_right _).mp hclr
        obtain ⟨hfinal, hlen, hq⟩ := ih (step + 1) (S.erase u) flt1 flt2 tr2 hv.2 hinv1 hrec
        refine ⟨by simpa [activeSetFrom_cons, stepSet_delete] using hfinal, by simp [hlen], ?_⟩
        intro idx hidx v hop hv_mem
        cases idx with
        | zero => simp at hop
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at hop ⊢
          have hlt' : idx' < rest.length := by simpa using hidx
          have hv_mem' : v ∈ activeSetFrom (S.erase u) (rest.take idx') := by
            simpa [activeSetFrom_cons, stepSet_delete] using hv_mem
          exact hq idx' hlt' v hop hv_mem'
    | query u =>
      simp only [replayOps, Option.map_eq_some_iff] at hrep
      obtain ⟨⟨flt2, tr2⟩, hrec, hpair⟩ := hrep
      injection hpair with hflt2 htr
      subst hflt2; subst htr
      obtain ⟨hfinal, hlen, hq⟩ := ih (step + 1) S flt flt2 tr2 hv.2 hinv hrec
      refine ⟨by simpa [activeSetFrom_cons, stepSet_query] using hfinal, by simp [hlen], ?_⟩
      intro idx hidx v hop hv_mem
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Op.query.injEq] at hop
        subst hop
        simp only [List.take_zero, activeSetFrom_nil] at hv_mem
        have horb : pol.entryOrbit (primary u) (fpOf u) ∈ filterItemMultiset p pol flt := by
          rw [hinv]
          exact Multiset.mem_map.mpr ⟨u, hv_mem, rfl⟩
        have hans : containsKey p loadWidth hlw hdvd pol flt (primary u) (fpOf u) = true :=
          (containsKey_eq_true_iff p loadWidth hlw hdvd pol flt (primary u) (fpOf u)
            (hfp_nz u) (hpol_nz _ (hfp_nz u))).mpr horb
        simp [hans]
      | succ idx' =>
        simp only [List.getElem?_cons_succ] at hop ⊢
        have hlt' : idx' < rest.length := by simpa using hidx
        have hv_mem' : v ∈ activeSetFrom S (rest.take idx') := by
          simpa [activeSetFrom_cons, stepSet_query] using hv_mem
        exact hq idx' hlt' v hop hv_mem'

/-- **AMQ Zero-False-Negatives Theorem** (Section 1, `main.tex:109-110`; connected to
`Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`): along any admissible operation
sequence `ops` (`ValidOpSeq n ops`) whose insertions succeed, the Cuckoo-GPU filter maintains
the exact orbit multiset of `activeSet ops` and produces **zero false negatives** on every query
of a currently present key. -/
theorem replayOps_noFalseNegatives (p : LayoutParams) (loadWidth : ℕ) (hlw : 0 < loadWidth)
    (hdvd : loadWidth ∣ p.wordsPerBucket) {U m n : ℕ}
    (pol : BucketPolicy m (BitVec p.fpBits))
    (hpol_nz : ∀ t : BitVec p.fpBits, t ≠ 0 → pol.altTag t ≠ 0)
    (primary : Fin U → Fin m) (fpOf : Fin U → BitVec p.fpBits)
    (hfp_nz : ∀ u : Fin U, fpOf u ≠ 0)
    (maxEvictions : ℕ) (pickAlt : ℕ → Bool) (pickSlot : ℕ → ℕ → Fin p.bucketSize)
    (ops : List (Op U)) (flt' : PackedFilter p m) (tr : List (Label U))
    (hv : ValidOpSeq n ops)
    (hrep : replayOps p loadWidth hlw hdvd pol primary fpOf maxEvictions pickAlt pickSlot
      0 (emptyFilter p m) ops = some (flt', tr)) :
    filterItemMultiset p pol flt' =
      (activeSet ops).val.map (fun u => pol.entryOrbit (primary u) (fpOf u)) ∧
    NoFalseNegatives ops tr := by
  have hinv0 : filterItemMultiset p pol (emptyFilter p m) =
      (∅ : Finset (Fin U)).val.map (fun u => pol.entryOrbit (primary u) (fpOf u)) := by
    simp
  obtain ⟨hfinal, _, hq⟩ := replayOps_invariant p loadWidth hlw hdvd pol hpol_nz primary fpOf
    hfp_nz maxEvictions pickAlt pickSlot ops 0 ∅ (emptyFilter p m) flt' tr hv hinv0 hrep
  exact ⟨hfinal, hq⟩

/-! ## Section 4.3: Hierarchical GPU Occupancy Reduction (`main.tex:297-298`) -/

/-- Warp-level tally of successful insertions using warp-shuffle reduction
(Section 4.3, `main.tex:297-298`). -/
@[expose] def warpTally {warpSize : ℕ} (succ : Fin warpSize → Bool) : ℕ :=
  ∑ lane : Fin warpSize, if succ lane then 1 else 0

/-- Thread-block shared-memory aggregation of warp tallies (one atomic global add per block). -/
@[expose] def blockTally {warpsPerBlock warpSize : ℕ}
    (succ : Fin warpsPerBlock → Fin warpSize → Bool) : ℕ :=
  ∑ warp : Fin warpsPerBlock, warpTally (succ warp)

/-- Grid-wide hierarchical occupancy delta committed via `numBlocks` global atomic additions. -/
@[expose] def hierarchicalOccupancyDelta {numBlocks warpsPerBlock warpSize : ℕ}
    (succ : Fin numBlocks → Fin warpsPerBlock → Fin warpSize → Bool) : ℕ :=
  ∑ blk : Fin numBlocks, blockTally (succ blk)

/-- Exact correctness of the 3-level warp/block/grid hierarchical occupancy reduction
(Section 4.3, `main.tex:297-298`): equals the exact count of successful threads across the entire
GPU grid. -/
theorem hierarchicalOccupancyDelta_eq_card {numBlocks warpsPerBlock warpSize : ℕ}
    (succ : Fin numBlocks → Fin warpsPerBlock → Fin warpSize → Bool) :
    hierarchicalOccupancyDelta succ =
      (Finset.univ.filter fun t : Fin numBlocks × Fin warpsPerBlock × Fin warpSize =>
        succ t.1 t.2.1 t.2.2 = true).card := by
  simp only [hierarchicalOccupancyDelta, blockTally, warpTally, Finset.card_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun blk _ => ?_
  rw [Fintype.sum_prod_type]

end Papers.arxiv_2603_15486
