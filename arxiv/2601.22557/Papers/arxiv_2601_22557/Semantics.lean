module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Du, William Mansky, Paolo G. Giarrusso,
   Gregory Malecha, "Recursive Mutexes in Separation Logic", arXiv:2601.22557,
   https://arxiv.org/abs/2601.22557. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2601_22557.Logic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Finite.Lattice

/-!
# Concurrent Heap Language, Program Logic, Atomic Updates, and Adequacy

This module defines the concurrent shared-memory heap language, its small-step operational
semantics, a multi-threaded `Cslib.LTS` transition system, the semantic concurrent separation
logic (`Safe`, `Hoare`, `ViewShift`, `AtomicUpdate`), and proves concurrent adequacy under
standard Lean axioms.

## Main definitions

* `Heap`, `HeapFinite`, `HeapMatches`: Physical shared heap and heap-resource agreement.
* `Cmd`, `Cmd.seq`, `Step`: Concurrent imperative language with `load`, `store`, `cas`, `alloc`,
  `getTid`, `loop`, and explicit faulting (`fail`).
* `ThreadPoolConfig`, `threadPoolLTS`, `ThreadPoolNotStuck`: Concurrent `m`-thread interleaving
  semantics built as a `Cslib.LTS`.
* `Safe`, `Hoare`, `HoareUnit`, `ViewShift`, `AtomicUpdate`: Step-indexed semantic safety,
  thread-indexed Hoare triples, ghost/invariant view shifts, and logically atomic updates.

## Main results

* Structural and primitive Hoare rules: `Hoare.ret`, `Hoare.letIn`, `HoareUnit.seq`,
  `Hoare.getTid`, `Hoare.load`, `Hoare.store`, `Hoare.alloc`, `Hoare.loop`, `Hoare.frame`,
  `Hoare.conseq`, `Hoare.conseq_vs`, `Hoare.ex_elim`, `Hoare.pure_elim`.
* Logically atomic operation rules: `Hoare.load_atomic`, `Hoare.cas_atomic`,
  `Hoare.store_atomic`.
* `concurrent_adequacy`, `concurrent_adequacy_with_world`: Any finite collection of verified
  threads running concurrently under an arbitrary `Cslib.LTS.MTr` interleaving never faults, and
  upon termination satisfies all thread postconditions on the final physical heap.
-/

public section

namespace Papers.arxiv_2601_22557

/-- Physical shared memory mapping locations to optional runtime values. -/
public abbrev Heap : Type := Loc → Option Val

/-- Finiteness of the allocated domain of a physical heap. -/
def HeapFinite (h : Heap) : Prop :=
  {ℓ : Loc | (h ℓ).isSome}.Finite

/-- The empty physical heap has finite domain. -/
theorem heapFinite_empty : HeapFinite (fun _ ↦ none) := by
  have h : {ℓ : Loc | ((fun _ : Loc ↦ (none : Option Val)) ℓ).isSome} = ∅ := by
    ext ℓ; simp
  rw [HeapFinite, h]
  exact Set.finite_empty

/-- Updating a single location preserves finiteness of the heap domain. -/
theorem HeapFinite.update {h : Heap} (hf : HeapFinite h) (ℓ : Loc) (v : Val) :
    HeapFinite (Function.update h ℓ (some v)) := by
  refine (hf.union (Set.finite_singleton ℓ)).subset ?_
  intro ℓ' hℓ'
  by_cases heq : ℓ' = ℓ
  · exact Or.inr heq
  · left
    simp only [Set.mem_ofPred_eq, Function.update_of_ne heq] at hℓ'
    exact hℓ'

/-- Every finite heap has an unallocated location. -/
theorem HeapFinite.exists_none {h : Heap} (hf : HeapFinite h) : ∃ ℓ : Loc, h ℓ = none := by
  obtain ⟨ℓ, hℓ⟩ := hf.exists_notMem
  refine ⟨ℓ, ?_⟩
  cases hv : h ℓ with
  | none => rfl
  | some v => exact False.elim (hℓ (by simp [Set.mem_ofPred_eq, hv]))

/-- Consistency between a resource's fractional heap map and the physical heap `h`. -/
def HeapMatches (r : Resource) (h : Heap) : Prop :=
  ∀ ℓ q v, r.heap ℓ = .elem q v → h ℓ = some v

/-- The unit resource matches every physical heap. -/
theorem heapMatches_one (h : Heap) : HeapMatches 1 h := by
  intro ℓ _ _ heq
  simp only [Resource.heap_one] at heq
  cases heq

/-- Heap matching depends only on the `heap` component of a `Resource`. -/
theorem HeapMatches.of_heap_eq {r₁ r₂ : Resource} {h : Heap}
    (heq : r₁.heap = r₂.heap) (hm : HeapMatches r₁ h) : HeapMatches r₂ h :=
  fun ℓ q v h2 ↦ hm ℓ q v (heq.symm ▸ h2)

/-- Reading a heap cell owned with any positive fraction `q` yields the stored value in `h`. -/
theorem HeapMatches.lookup_singleton {ℓ : Loc} {q : PosRat} {v : Val} {z : Resource} {h : Heap}
    (hv : URA.Valid (Resource.singletonHeap ℓ q v * z))
    (hm : HeapMatches (Resource.singletonHeap ℓ q v * z) h) : h ℓ = some v := by
  have hℓ := Resource.valid_heap hv ℓ
  simp only [Resource.heap_mul, Resource.heap_singletonHeap, ↓reduceIte] at hℓ
  cases hz : z.heap ℓ with
  | empty =>
    exact hm ℓ q v (by simp [Resource.heap_mul, Resource.heap_singletonHeap, hz])
  | invalid =>
    rw [hz] at hℓ
    exact False.elim (FracAgree.not_valid_invalid ((FracAgree.ura_valid_iff _).mp
      (URA.valid_of_mul_right hℓ)))
  | elem q' u =>
    rw [hz] at hℓ
    have hvu : v = u := FracAgree.agree hℓ
    subst hvu
    exact hm ℓ (q + q') v (by
      simp only [Resource.heap_mul, Resource.heap_singletonHeap, ↓reduceIte, hz,
        ← FracAgree.elem_add])

/-- Updating a heap cell owned with full permission `1` preserves `HeapMatches`. -/
theorem HeapMatches.update_singleton {ℓ : Loc} {v v' : Val} {z : Resource} {h : Heap}
    (hv : URA.Valid (Resource.singletonHeap ℓ 1 v * z))
    (hm : HeapMatches (Resource.singletonHeap ℓ 1 v * z) h) :
    HeapMatches (Resource.singletonHeap ℓ 1 v' * z) (Function.update h ℓ (some v')) := by
  have hzℓ : z.heap ℓ = .empty := by
    have hℓ := Resource.valid_heap hv ℓ
    simp only [Resource.heap_mul, Resource.heap_singletonHeap, ↓reduceIte] at hℓ
    exact FracAgree.eq_empty_of_valid_one_mul hℓ
  intro ℓ' q u heq
  by_cases h1 : ℓ' = ℓ
  · subst h1
    simp only [Resource.heap_mul, Resource.heap_singletonHeap, ↓reduceIte, hzℓ,
      FracAgree.mul_empty] at heq
    cases heq
    simp
  · simp only [Function.update_of_ne h1]
    apply hm ℓ' q u
    simpa [Resource.heap_mul, Resource.heap_singletonHeap, h1] using heq

/-- If `h ℓ = none` and `HeapMatches z h`, then `z` holds no ownership of `ℓ`. -/
theorem HeapMatches.heap_eq_empty_of_none {ℓ : Loc} {z : Resource} {h : Heap}
    (hv : URA.Valid z) (hm : HeapMatches z h) (hnone : h ℓ = none) : z.heap ℓ = .empty := by
  cases hz : z.heap ℓ with
  | empty => rfl
  | invalid =>
    have hℓ := Resource.valid_heap hv ℓ
    rw [hz] at hℓ
    exact False.elim (FracAgree.not_valid_invalid ((FracAgree.ura_valid_iff _).mp hℓ))
  | elem q u =>
    have hsome := hm ℓ q u hz
    rw [hnone] at hsome
    cases hsome

/-- Allocating a fresh location `ℓ` (`h ℓ = none`) yields valid full ownership matching the
    updated heap. -/
theorem HeapMatches.alloc_singleton {ℓ : Loc} {v : Val} {z : Resource} {h : Heap}
    (hv : URA.Valid z) (hm : HeapMatches z h) (hnone : h ℓ = none) :
    URA.Valid (Resource.singletonHeap ℓ 1 v * z) ∧
    HeapMatches (Resource.singletonHeap ℓ 1 v * z) (Function.update h ℓ (some v)) := by
  have hzℓ : z.heap ℓ = .empty := HeapMatches.heap_eq_empty_of_none hv hm hnone
  refine ⟨Resource.valid_alloc_heap_fresh hv hzℓ, ?_⟩
  intro ℓ' q u heq
  by_cases h1 : ℓ' = ℓ
  · subst h1
    simp only [Resource.heap_mul, Resource.heap_singletonHeap, ↓reduceIte, hzℓ,
      FracAgree.mul_empty] at heq
    cases heq
    simp
  · simp only [Function.update_of_ne h1]
    apply hm ℓ' q u
    simpa [Resource.heap_mul, Resource.heap_singletonHeap, h1, FracAgree.empty_mul] using heq

/-- Commands of the concurrent shared-memory heap language. -/
inductive Cmd : Type where
  /-- Return a value `v`. -/
  | ret (v : Val)
  /-- Sequential bind: evaluate `c`, pass its value to continuation `k`. -/
  | letIn (c : Cmd) (k : Val → Cmd)
  /-- Query the executing thread's identifier (`std::this_thread::get_id()`). -/
  | getTid
  /-- Read heap location `ℓ`. -/
  | load (ℓ : Loc)
  /-- Write value `v` to heap location `ℓ`. -/
  | store (ℓ : Loc) (v : Val)
  /-- Atomic compare-and-swap on location `ℓ`. -/
  | cas (ℓ : Loc) (expected desired : Val)
  /-- Allocate a fresh heap cell initialized to `v`. -/
  | alloc (v : Val)
  /-- Spin loop: executes `body` repeatedly until it returns `.bool true`, then returns `.unit`. -/
  | loop (body : Cmd)
  /-- Explicit runtime fault (always stuck; used to enforce type/protocol safety). -/
  | fail

/-- Sequential composition `c₁ ;; c₂` discarding the result of `c₁`. -/
def Cmd.seq (c₁ c₂ : Cmd) : Cmd :=
  .letIn c₁ (fun _ ↦ c₂)

/-- Small-step per-thread operational semantics `Step t c h c' h'`. -/
inductive Step (t : ThreadId) : Cmd → Heap → Cmd → Heap → Prop where
  /-- Beta reduction for `letIn` once the first command has returned. -/
  | letIn_ret (v : Val) (k : Val → Cmd) (h : Heap) :
      Step t (.letIn (.ret v) k) h (k v) h
  /-- Congruence step inside the scrutinee of `letIn`. -/
  | letIn_step {c c' : Cmd} (k : Val → Cmd) {h h' : Heap} :
      Step t c h c' h' → Step t (.letIn c k) h (.letIn c' k) h'
  /-- Reading the executing thread ID. -/
  | getTid (h : Heap) :
      Step t .getTid h (.ret (.tid t)) h
  /-- Reading an allocated heap location. -/
  | load {ℓ : Loc} {v : Val} {h : Heap} :
      h ℓ = some v → Step t (.load ℓ) h (.ret v) h
  /-- Writing to an allocated heap location. -/
  | store {ℓ : Loc} {v₀ v : Val} {h : Heap} :
      h ℓ = some v₀ → Step t (.store ℓ v) h (.ret .unit) (Function.update h ℓ (some v))
  /-- Successful atomic compare-and-swap. -/
  | cas_true {ℓ : Loc} {expected desired : Val} {h : Heap} :
      h ℓ = some expected →
      Step t (.cas ℓ expected desired) h (.ret (.bool true)) (Function.update h ℓ (some desired))
  /-- Failed atomic compare-and-swap. -/
  | cas_false {ℓ : Loc} {v expected desired : Val} {h : Heap} :
      h ℓ = some v → v ≠ expected →
      Step t (.cas ℓ expected desired) h (.ret (.bool false)) h
  /-- Fresh heap allocation. -/
  | alloc {ℓ : Loc} {v : Val} {h : Heap} :
      h ℓ = none → Step t (.alloc v) h (.ret (.loc ℓ)) (Function.update h ℓ (some v))
  /-- Unrolling one iteration of a `loop`. -/
  | loop (body : Cmd) (h : Heap) :
      Step t (.loop body) h
        (.letIn body fun v ↦ if v = .bool true then .ret .unit else .loop body) h

/-- Every physical step preserves finiteness of the heap domain. -/
theorem Step.heapFinite {t : ThreadId} {c c' : Cmd} {h h' : Heap}
    (hs : Step t c h c' h') (hf : HeapFinite h) : HeapFinite h' := by
  induction hs with
  | letIn_ret _ _ _ => exact hf
  | letIn_step _ _ ih => exact ih hf
  | getTid _ => exact hf
  | load _ => exact hf
  | store _ => exact hf.update _ _
  | cas_true _ => exact hf.update _ _
  | cas_false _ _ => exact hf
  | alloc _ => exact hf.update _ _
  | loop _ _ => exact hf

/-- A returned value command cannot take any operational step. -/
theorem Step.not_ret {t : ThreadId} {v : Val} {h h' : Heap} {c' : Cmd}
    (hs : Step t (.ret v) h c' h') : False := by
  cases hs

/-- Configuration of a concurrent pool of `m` threads sharing a single physical heap. -/
@[ext]
structure ThreadPoolConfig (m : ℕ) : Type where
  /-- Thread identifier of each thread slot. -/
  tids : Fin m → ThreadId
  /-- Current command of each thread slot. -/
  cmds : Fin m → Cmd
  /-- Shared physical heap. -/
  heap : Heap

/-- Concurrent `m`-thread interleaving semantics as a `Cslib.LTS` labeled by the scheduled
    thread slot `i : Fin m`. -/
def threadPoolLTS (m : ℕ) : Cslib.LTS (ThreadPoolConfig m) (Fin m) where
  Tr cfg i cfg' :=
    cfg'.tids = cfg.tids ∧
    (∀ j, j ≠ i → cfg'.cmds j = cfg.cmds j) ∧
    Step (cfg.tids i) (cfg.cmds i) cfg.heap (cfg'.cmds i) cfg'.heap

/-- A thread-pool configuration is safe (not stuck) iff every thread not yet at `.ret _` can take
    an operational step. -/
def ThreadPoolNotStuck {m : ℕ} (cfg : ThreadPoolConfig m) : Prop :=
  ∀ i : Fin m, (∃ v, cfg.cmds i = .ret v) ∨ ∃ c' h', Step (cfg.tids i) (cfg.cmds i) cfg.heap c' h'

/-- Ghost and invariant view shift `P |==> Q`: transforms resource `P` into `Q` using only ghost
    updates and invariant opening/allocation without changing the physical heap component. -/
def ViewShift (P Q : IProp) : Prop :=
  ∀ (n : ℕ) (w : World (n + 1)) (active : Finset GName) (r r_f r_inv : Resource),
    WorldWF w →
    ValidWorld active w r_inv →
    URA.Valid (r * r_f * r_inv) →
    P.holds (n + 1) w r →
    ∃ (active' : Finset GName) (w' : World (n + 1)) (r' r_inv' : Resource),
      WorldExt w w' ∧ WorldWF w' ∧
      ValidWorld active' w' r_inv' ∧
      URA.Valid (r' * r_f * r_inv') ∧
      (r' * r_inv').heap = (r * r_inv).heap ∧
      Q.holds (n + 1) w' r'

/-- Introduce a `ViewShift` semantically. -/
theorem ViewShift.mk {P Q : IProp}
    (h : ∀ (n : ℕ) (w : World (n + 1)) (active : Finset GName) (r r_f r_inv : Resource),
      WorldWF w → ValidWorld active w r_inv → URA.Valid (r * r_f * r_inv) →
      P.holds (n + 1) w r →
      ∃ (active' : Finset GName) (w' : World (n + 1)) (r' r_inv' : Resource),
        WorldExt w w' ∧ WorldWF w' ∧ ValidWorld active' w' r_inv' ∧
        URA.Valid (r' * r_f * r_inv') ∧ (r' * r_inv').heap = (r * r_inv).heap ∧
        Q.holds (n + 1) w' r') : ViewShift P Q :=
  h

/-- Every entailment `P ⊢ Q` induces a view shift `P |==> Q`. -/
theorem ViewShift.of_entails {P Q : IProp} (h : Entails P Q) : ViewShift P Q := by
  intro n w active r r_f r_inv hwf hvw hv hP
  have hvr : URA.Valid r := URA.valid_of_mul_left (URA.valid_of_mul_left hv)
  exact ⟨active, w, r, r_inv, WorldExt.refl w, hwf, hvw, hv, rfl, h.apply hwf hvr hP⟩

/-- Reflexivity of view shifts. -/
theorem ViewShift.refl (P : IProp) : ViewShift P P :=
  ViewShift.of_entails (Entails.refl P)

/-- Transitivity of view shifts. -/
theorem ViewShift.trans {P Q R : IProp} (h₁ : ViewShift P Q) (h₂ : ViewShift Q R) :
    ViewShift P R := by
  intro n w active r r_f r_inv hwf hvw hv hP
  rcases h₁ n w active r r_f r_inv hwf hvw hv hP with
    ⟨act₁, w₁, r₁, r_inv₁, hext₁, hwf₁, hvw₁, hv₁, hheap₁, hQ⟩
  rcases h₂ n w₁ act₁ r₁ r_f r_inv₁ hwf₁ hvw₁ hv₁ hQ with
    ⟨act₂, w₂, r₂, r_inv₂, hext₂, hwf₂, hvw₂, hv₂, hheap₂, hR⟩
  exact ⟨act₂, w₂, r₂, r_inv₂, hext₁.trans hext₂, hwf₂, hvw₂, hv₂, hheap₂.trans hheap₁, hR⟩

/-- Framing a view shift with an arbitrary assertion `R`. -/
theorem ViewShift.frame {P Q : IProp} (h : ViewShift P Q) (R : IProp) :
    ViewShift (IProp.sep P R) (IProp.sep Q R) := by
  intro n w active r r_f r_inv hwf hvw hv hr
  rcases (IProp.holds_sep P R (n + 1) w r).mp hr with ⟨r₁, r₂, rfl, hP, hR⟩
  have hv' : URA.Valid (r₁ * (r₂ * r_f) * r_inv) := by
    simpa [mul_assoc] using hv
  rcases h n w active r₁ (r₂ * r_f) r_inv hwf hvw hv' hP with
    ⟨act', w', r₁', r_inv', hext, hwf', hvw', hv₁', hheap', hQ⟩
  refine ⟨act', w', r₁' * r₂, r_inv', hext, hwf', hvw', ?_, ?_,
    (IProp.holds_sep Q R (n + 1) w' (r₁' * r₂)).mpr ⟨r₁', r₂, rfl, hQ, R.world_mono r₂ hext hR⟩⟩
  · simpa [mul_assoc] using hv₁'
  · funext ℓ
    have hℓ := congrFun hheap' ℓ
    simp only [Resource.heap_mul] at hℓ ⊢
    rw [mul_assoc, mul_comm (r₂.heap ℓ) (r_inv'.heap ℓ), ← mul_assoc, hℓ,
      mul_assoc, mul_comm (r_inv.heap ℓ) (r₂.heap ℓ), ← mul_assoc]

/-- Step-indexed semantic safety (`Safe n w t c Q r`): for all steps up to `n`, all world
    extensions, all frames `r_f`, and all valid invariant pools `r_inv`, `c` never faults and
    establishes `Q` upon returning while preserving `r_f` and all invariants. -/
def Safe : (n : ℕ) → World n → ThreadId → Cmd → (Val → IProp) → Resource → Prop
  | 0, _, _, _, _, _ => True
  | n + 1, w, t, c, Q, r =>
    Safe n (worldTruncOne w) t c Q r ∧
    ∀ (w₀ : World (n + 1)) (active : Finset GName) (r_f r_inv : Resource) (h : Heap),
      WorldExt w w₀ →
      WorldWF w₀ →
      ValidWorld active w₀ r_inv →
      URA.Valid (r * r_f * r_inv) →
      HeapMatches (r * r_f * r_inv) h →
      HeapFinite h →
      match c with
      | .ret v =>
        ∃ (active' : Finset GName) (w' : World (n + 1)) (r' r_inv' : Resource),
          WorldExt w₀ w' ∧ WorldWF w' ∧
          ValidWorld active' w' r_inv' ∧
          URA.Valid (r' * r_f * r_inv') ∧
          HeapMatches (r' * r_f * r_inv') h ∧
          (Q v).holds (n + 1) w' r'
      | _ =>
        (∃ c' h', Step t c h c' h') ∧
        ∀ c' h', Step t c h c' h' →
          ∃ (active' : Finset GName) (w' : World (n + 1)) (r' r_inv' : Resource),
            WorldExt w₀ w' ∧ WorldWF w' ∧
            ValidWorld active' w' r_inv' ∧
            URA.Valid (r' * r_f * r_inv') ∧
            HeapMatches (r' * r_f * r_inv') h' ∧
            Safe n (worldTruncOne w') t c' Q r'

/-- One-step downward closure of `Safe`. -/
theorem Safe.step_mono {n : ℕ} {w : World (n + 1)} {t : ThreadId} {c : Cmd} {Q : Val → IProp}
    {r : Resource} (h : Safe (n + 1) w t c Q r) : Safe n (worldTruncOne w) t c Q r :=
  h.1

/-- World-extension monotonicity of `Safe`. -/
theorem Safe.world_mono : {n : ℕ} → {w₁ w₂ : World n} → {t : ThreadId} → {c : Cmd} →
    {Q : Val → IProp} → {r : Resource} →
    WorldExt w₁ w₂ → Safe n w₁ t c Q r → Safe n w₂ t c Q r
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, hext, h =>
    ⟨Safe.world_mono hext.truncOne h.1,
     fun w₀ act r_f r_inv hp hext₀ hwf hvw hv hm hf ↦
       h.2 w₀ act r_f r_inv hp (hext.trans hext₀) hwf hvw hv hm hf⟩

/-- Semantic thread-indexed Hoare triple `{P} c {v. Q v}_t`. -/
def Hoare (t : ThreadId) (P : IProp) (c : Cmd) (Q : Val → IProp) : Prop :=
  ∀ (n : ℕ) (w : World n) (r : Resource),
    WorldWF w → URA.Valid r → P.holds n w r → Safe n w t c Q r

/-- Hoare triple for unit-returning commands `{P} c {Q}_t`. -/
public abbrev HoareUnit (t : ThreadId) (P : IProp) (c : Cmd) (Q : IProp) : Prop :=
  Hoare t P c (fun _ ↦ Q)

/-- Weakening a `Safe` postcondition along a `ViewShift`. -/
theorem Safe.conseq_post : {n : ℕ} → {w : World n} → {t : ThreadId} → {c : Cmd} →
    {Q₁ Q₂ : Val → IProp} → {r : Resource} →
    (∀ v, ViewShift (Q₁ v) (Q₂ v)) → Safe n w t c Q₁ r → Safe n w t c Q₂ r
  | 0, _, _, _, _, _, _, _, _ => trivial
  | n + 1, w, t, c, Q₁, Q₂, r, hvs, hs => by
    refine ⟨Safe.conseq_post hvs hs.1, ?_⟩
    intro w₀ act r_f r_inv h hext hwf hvw hv hm hf
    have hstep := hs.2 w₀ act r_f r_inv h hext hwf hvw hv hm hf
    cases c with
    | ret v =>
      rcases hstep with ⟨act₁, w₁, r₁, r_inv₁, hext₁, hwf₁, hvw₁, hv₁, hm₁, hQ₁⟩
      rcases hvs v n w₁ act₁ r₁ r_f r_inv₁ hwf₁ hvw₁ hv₁ hQ₁ with
        ⟨act₂, w₂, r₂, r_inv₂, hext₂, hwf₂, hvw₂, hv₂, hheap₂, hQ₂⟩
      have hm₂ : HeapMatches (r₂ * r_f * r_inv₂) h := by
        refine hm₁.of_heap_eq ?_
        funext ℓ
        have hℓ := congrFun hheap₂ ℓ
        simp only [Resource.heap_mul] at hℓ ⊢
        rw [mul_assoc, mul_comm (r_f.heap ℓ) (r_inv₁.heap ℓ), ← mul_assoc, ← hℓ,
          mul_assoc, mul_comm (r_inv₂.heap ℓ) (r_f.heap ℓ), ← mul_assoc]
      exact ⟨act₂, w₂, r₂, r_inv₂, hext₁.trans hext₂, hwf₂, hvw₂, hv₂, hm₂, hQ₂⟩
    | letIn _ _ | getTid | load _ | store _ _ | cas _ _ _ | alloc _ | loop _ | fail =>
      refine ⟨hstep.1, fun c' h' htr ↦ ?_⟩
      rcases hstep.2 c' h' htr with ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hm', hs'⟩
      exact ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hm', Safe.conseq_post hvs hs'⟩

/-- Rule of consequence with ghost/invariant view shifts on pre- and postconditions. -/
theorem Hoare.conseq_vs {t : ThreadId} {P₁ P₂ : IProp} {c : Cmd} {Q₁ Q₂ : Val → IProp}
    (hpre : ViewShift P₁ P₂) (hc : Hoare t P₂ c Q₁) (hpost : ∀ v, ViewShift (Q₁ v) (Q₂ v)) :
    Hoare t P₁ c Q₂ := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m ih =>
    intro w r hwf hv hP₁
    refine ⟨ih (worldTruncOne w) r hwf.truncOne hv (P₁.step_mono w r hP₁), ?_⟩
    intro w₀ act r_f r_inv h hext hwf₀ hvw hv_all hm hf
    have hP₁' : P₁.holds (m + 1) w₀ r := P₁.world_mono r hext hP₁
    rcases hpre m w₀ act r r_f r_inv hwf₀ hvw hv_all hP₁' with
      ⟨act₁, w₁, r₁, r_inv₁, hext₁, hwf₁, hvw₁, hv₁, hheap₁, hP₂⟩
    have hm₁ : HeapMatches (r₁ * r_f * r_inv₁) h := by
      refine hm.of_heap_eq ?_
      funext ℓ
      have hℓ := congrFun hheap₁ ℓ
      simp only [Resource.heap_mul] at hℓ ⊢
      rw [mul_assoc, mul_comm (r_f.heap ℓ) (r_inv.heap ℓ), ← mul_assoc, ← hℓ,
        mul_assoc, mul_comm (r_inv₁.heap ℓ) (r_f.heap ℓ), ← mul_assoc]
    have hvr₁ : URA.Valid r₁ := URA.valid_of_mul_left (URA.valid_of_mul_left hv₁)
    have hsafe₁ : Safe (m + 1) w₁ t c Q₂ r₁ :=
      Safe.conseq_post hpost (hc (m + 1) w₁ r₁ hwf₁ hvr₁ hP₂)
    have hstep := hsafe₁.2 w₁ act₁ r_f r_inv₁ h (WorldExt.refl w₁) hwf₁ hvw₁ hv₁ hm₁ hf
    cases c with
    | ret v =>
      rcases hstep with ⟨act₂, w₂, r₂, r_inv₂, hext₂, hwf₂, hvw₂, hv₂, hm₂, hQ₂⟩
      exact ⟨act₂, w₂, r₂, r_inv₂, hext₁.trans hext₂, hwf₂, hvw₂, hv₂, hm₂, hQ₂⟩
    | letIn _ _ | getTid | load _ | store _ _ | cas _ _ _ | alloc _ | loop _ | fail =>
      refine ⟨hstep.1, fun c' h' htr ↦ ?_⟩
      rcases hstep.2 c' h' htr with ⟨act₂, w₂, r₂, r_inv₂, hext₂, hwf₂, hvw₂, hv₂, hm₂, hs₂⟩
      exact ⟨act₂, w₂, r₂, r_inv₂, hext₁.trans hext₂, hwf₂, hvw₂, hv₂, hm₂, hs₂⟩

/-- Standard rule of consequence using `Entails`. -/
theorem Hoare.conseq {t : ThreadId} {P₁ P₂ : IProp} {c : Cmd} {Q₁ Q₂ : Val → IProp}
    (hpre : Entails P₁ P₂) (hc : Hoare t P₂ c Q₁) (hpost : ∀ v, Entails (Q₁ v) (Q₂ v)) :
    Hoare t P₁ c Q₂ :=
  Hoare.conseq_vs (ViewShift.of_entails hpre) hc (fun v ↦ ViewShift.of_entails (hpost v))

/-- Rule of consequence for `HoareUnit`. -/
theorem HoareUnit.conseq {t : ThreadId} {P₁ P₂ Q₁ Q₂ : IProp} {c : Cmd}
    (hpre : Entails P₁ P₂) (hc : HoareUnit t P₂ c Q₁) (hpost : Entails Q₁ Q₂) :
    HoareUnit t P₁ c Q₂ :=
  Hoare.conseq hpre hc (fun _ ↦ hpost)

/-- Existential elimination in a Hoare precondition. -/
theorem Hoare.ex_elim {α : Type*} {t : ThreadId} {P : α → IProp} {c : Cmd} {Q : Val → IProp}
    (h : ∀ x, Hoare t (P x) c Q) : Hoare t (IProp.ex P) c Q := by
  intro n w r hwf hv hex
  rcases (IProp.holds_ex P n w r).mp hex with ⟨x, hx⟩
  exact h x n w r hwf hv hx

/-- Pure elimination in a Hoare precondition. -/
theorem Hoare.pure_elim {t : ThreadId} {φ : Prop} {P : IProp} {c : Cmd} {Q : Val → IProp}
    (h : φ → Hoare t P c Q) : Hoare t (IProp.sep (IProp.pure φ) P) c Q := by
  intro n w r hwf hv hr
  rcases (IProp.holds_sep (IProp.pure φ) P n w r).mp hr with ⟨r₁, r₂, rfl, hφ, hP⟩
  have hP' : P.holds n w (r₁ * r₂) := by
    rw [mul_comm] at hv ⊢
    exact P.res_mono w hv hP
  exact h ((IProp.holds_pure φ n w r₁).mp hφ) n w (r₁ * r₂) hwf hv hP'

/-- Frame lemma at the `Safe` level. -/
theorem Safe.frame : {n : ℕ} → {w : World n} → {t : ThreadId} → {c : Cmd} →
    {Q : Val → IProp} → {R : IProp} → {r₁ r₂ : Resource} →
    Safe n w t c Q r₁ → R.holds n w r₂ → Safe n w t c (fun v ↦ IProp.sep (Q v) R) (r₁ * r₂)
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, w, t, c, Q, R, r₁, r₂, hs, hR => by
    refine ⟨Safe.frame hs.1 (R.step_mono w r₂ hR), ?_⟩
    intro w₀ act r_f r_inv h hext hwf hvw hv hm hf
    have hrearr : r₁ * r₂ * r_f * r_inv = r₁ * (r₂ * r_f) * r_inv := by
      simp only [mul_assoc]
    rw [hrearr] at hv hm
    have hstep := hs.2 w₀ act (r₂ * r_f) r_inv h hext hwf hvw hv hm hf
    have hR₀ : R.holds (n + 1) w₀ r₂ := R.world_mono r₂ hext hR
    cases c with
    | ret v =>
      rcases hstep with ⟨act', w', r₁', r_inv', hext', hwf', hvw', hv', hm', hQ⟩
      have hrearr' : r₁' * r₂ * r_f * r_inv' = r₁' * (r₂ * r_f) * r_inv' := by
        simp only [mul_assoc]
      exact ⟨act', w', r₁' * r₂, r_inv', hext', hwf', hvw', hrearr'.symm ▸ hv',
        hrearr'.symm ▸ hm',
        (IProp.holds_sep (Q v) R (n + 1) w' (r₁' * r₂)).mpr
          ⟨r₁', r₂, rfl, hQ, R.world_mono r₂ hext' hR₀⟩⟩
    | letIn _ _ | getTid | load _ | store _ _ | cas _ _ _ | alloc _ | loop _ | fail =>
      refine ⟨hstep.1, fun c' h' htr ↦ ?_⟩
      rcases hstep.2 c' h' htr with ⟨act', w', r₁', r_inv', hext', hwf', hvw', hv', hm', hs'⟩
      have hrearr' : r₁' * r₂ * r_f * r_inv' = r₁' * (r₂ * r_f) * r_inv' := by
        simp only [mul_assoc]
      have hR' : R.holds n (worldTruncOne w') r₂ := R.step_mono w' r₂ (R.world_mono r₂ hext' hR₀)
      exact ⟨act', w', r₁' * r₂, r_inv', hext', hwf', hvw', hrearr'.symm ▸ hv',
        hrearr'.symm ▸ hm', Safe.frame hs' hR'⟩

/-- The Separation Logic Frame Rule for `Hoare`. -/
theorem Hoare.frame {t : ThreadId} {P : IProp} {c : Cmd} {Q : Val → IProp}
    (hc : Hoare t P c Q) (R : IProp) :
    Hoare t (IProp.sep P R) c (fun v ↦ IProp.sep (Q v) R) := by
  intro n w r hwf hv hr
  rcases (IProp.holds_sep P R n w r).mp hr with ⟨r₁, r₂, rfl, hP, hR⟩
  exact Safe.frame (hc n w r₁ hwf (URA.valid_of_mul_left hv) hP) hR

/-- The Frame Rule for `HoareUnit`. -/
theorem HoareUnit.frame {t : ThreadId} {P Q : IProp} {c : Cmd}
    (hc : HoareUnit t P c Q) (R : IProp) :
    HoareUnit t (IProp.sep P R) c (IProp.sep Q R) :=
  Hoare.frame hc R

/-- Hoare rule for `Cmd.ret`. -/
theorem Hoare.ret (t : ThreadId) (v : Val) (Q : Val → IProp) :
    Hoare t (Q v) (.ret v) Q := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m ih =>
    intro w r hwf hv hQ
    refine ⟨ih (worldTruncOne w) r hwf.truncOne hv ((Q v).step_mono w r hQ), ?_⟩
    intro w₀ act r_f r_inv h hext hwf₀ hvw hv_all hm _
    exact ⟨act, w₀, r, r_inv, WorldExt.refl w₀, hwf₀, hvw, hv_all, hm, (Q v).world_mono r hext hQ⟩

/-- Step-bounded `letIn` composition lemma at the `Safe` level (enables `Hoare.loop`). -/
private theorem safe_letIn_lt : {n : ℕ} → {w : World n} → {t : ThreadId} → {c : Cmd} →
    {k : Val → Cmd} → {M Q : Val → IProp} → {r : Resource} →
    Safe n w t c M r →
    (∀ m, m < n → ∀ v (wm : World m) (rm : Resource),
      WorldWF wm → URA.Valid rm → (M v).holds m wm rm → Safe m wm t (k v) Q rm) →
    Safe n w t (.letIn c k) Q r
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, w, t, c, k, M, Q, r, hs, hk => by
    refine ⟨safe_letIn_lt hs.1 (fun m hm ↦ hk m (Nat.lt_trans hm (Nat.lt_succ_self n))), ?_⟩
    intro w₀ act r_f r_inv h hext hwf hvw hv hm hf
    have hstep := hs.2 w₀ act r_f r_inv h hext hwf hvw hv hm hf
    cases c with
    | ret v =>
      refine ⟨⟨k v, h, Step.letIn_ret v k h⟩, ?_⟩
      intro c' h' htr
      cases htr with
      | letIn_ret =>
        rcases hstep with ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hm', hM⟩
        have hvr' : URA.Valid r' := URA.valid_of_mul_left (URA.valid_of_mul_left hv')
        have hMn : (M v).holds n (worldTruncOne w') r' := (M v).step_mono w' r' hM
        exact ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hm',
          hk n (Nat.lt_succ_self n) v (worldTruncOne w') r' hwf'.truncOne hvr' hMn⟩
      | letIn_step _ hbad => exact False.elim (Step.not_ret hbad)
    | letIn _ _ | getTid | load _ | store _ _ | cas _ _ _ | alloc _ | loop _ | fail =>
      rcases hstep with ⟨⟨c₁', h₁', htr₁⟩, hpres⟩
      refine ⟨⟨.letIn c₁' k, h₁', Step.letIn_step k htr₁⟩, ?_⟩
      intro c' h' htr
      cases htr with
      | letIn_step _ htrc =>
        rcases hpres _ _ htrc with ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hm', hs'⟩
        exact ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hm',
          safe_letIn_lt hs' (fun m hm' ↦ hk m (Nat.lt_trans hm' (Nat.lt_succ_self n)))⟩

/-- Hoare rule for `Cmd.letIn`. -/
theorem Hoare.letIn {t : ThreadId} {P : IProp} {c : Cmd} {k : Val → Cmd} {M Q : Val → IProp}
    (hc : Hoare t P c M) (hk : ∀ v, Hoare t (M v) (k v) Q) :
    Hoare t P (.letIn c k) Q :=
  fun n w r hwf hv hP ↦ safe_letIn_lt (hc n w r hwf hv hP) (fun m _ v ↦ hk v m)

/-- Hoare rule for sequential composition `Cmd.seq`. -/
theorem HoareUnit.seq {t : ThreadId} {P M Q : IProp} {c₁ c₂ : Cmd}
    (h₁ : HoareUnit t P c₁ M) (h₂ : HoareUnit t M c₂ Q) :
    HoareUnit t P (Cmd.seq c₁ c₂) Q :=
  Hoare.letIn h₁ (fun _ ↦ h₂)

/-- Hoare rule for `Cmd.getTid`. -/
theorem Hoare.getTid (t : ThreadId) :
    Hoare t IProp.emp .getTid (fun v ↦ IProp.pure (v = .tid t)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m ih =>
    intro w r hwf hv hemp
    refine ⟨ih (worldTruncOne w) r hwf.truncOne hv (IProp.emp.step_mono w r hemp), ?_⟩
    intro w₀ act r_f r_inv h _ hwf₀ hvw hv_all hm _
    refine ⟨⟨.ret (.tid t), h, Step.getTid h⟩, ?_⟩
    intro c' h' htr
    cases htr
    have hvr : URA.Valid r := URA.valid_of_mul_left (URA.valid_of_mul_left hv_all)
    exact ⟨act, w₀, r, r_inv, WorldExt.refl w₀, hwf₀, hvw, hv_all, hm,
      Hoare.ret t (.tid t) (fun v ↦ IProp.pure (v = .tid t)) m (worldTruncOne w₀) r
        hwf₀.truncOne hvr ((IProp.holds_pure _ _ _ _).mpr rfl)⟩

/-- Hoare rule for reading a heap cell with any positive fraction `q`. -/
theorem Hoare.load (t : ThreadId) (ℓ : Loc) (q : PosRat) (v : Val) :
    Hoare t (IProp.pointsTo ℓ q v) (.load ℓ)
      (fun u ↦ IProp.sep (IProp.pure (u = v)) (IProp.pointsTo ℓ q v)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m ih =>
    intro w r hwf hv hpt
    refine ⟨ih (worldTruncOne w) r hwf.truncOne hv ((IProp.pointsTo ℓ q v).step_mono w r hpt), ?_⟩
    intro w₀ act r_f r_inv h _ hwf₀ hvw hv_all hm _
    rcases (IProp.holds_pointsTo ℓ q v (m + 1) w r).mp hpt with ⟨r₀, rfl⟩
    have hv_rearr : URA.Valid (Resource.singletonHeap ℓ q v * (r₀ * r_f * r_inv)) := by
      simpa [mul_assoc] using hv_all
    have hm_rearr : HeapMatches (Resource.singletonHeap ℓ q v * (r₀ * r_f * r_inv)) h := by
      simpa [mul_assoc] using hm
    have hℓ : h ℓ = some v := HeapMatches.lookup_singleton hv_rearr hm_rearr
    refine ⟨⟨.ret v, h, Step.load hℓ⟩, ?_⟩
    intro c' h' htr
    cases htr with
    | load hℓ' =>
      rw [hℓ] at hℓ'
      cases hℓ'
      have hvr : URA.Valid (Resource.singletonHeap ℓ q v * r₀) :=
        URA.valid_of_mul_left (URA.valid_of_mul_left hv_all)
      refine ⟨act, w₀, Resource.singletonHeap ℓ q v * r₀, r_inv,
        WorldExt.refl w₀, hwf₀, hvw, hv_all, hm, ?_⟩
      refine Hoare.ret t v (fun u ↦ IProp.sep (IProp.pure (u = v)) (IProp.pointsTo ℓ q v))
        m (worldTruncOne w₀) (Resource.singletonHeap ℓ q v * r₀) hwf₀.truncOne hvr ?_
      exact (IProp.holds_sep _ _ _ _ _).mpr
        ⟨1, Resource.singletonHeap ℓ q v * r₀, (one_mul _).symm,
          (IProp.holds_pure _ _ _ _).mpr rfl, (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨r₀, rfl⟩⟩

/-- Hoare rule for writing to a heap cell with full permission `1`. -/
theorem Hoare.store (t : ThreadId) (ℓ : Loc) (v₀ v : Val) :
    HoareUnit t (IProp.pointsTo ℓ 1 v₀) (.store ℓ v) (IProp.pointsTo ℓ 1 v) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m ih =>
    intro w r hwf hv hpt
    refine ⟨ih (worldTruncOne w) r hwf.truncOne hv ((IProp.pointsTo ℓ 1 v₀).step_mono w r hpt), ?_⟩
    intro w₀ act r_f r_inv h _ hwf₀ hvw hv_all hm _
    rcases (IProp.holds_pointsTo ℓ 1 v₀ (m + 1) w r).mp hpt with ⟨r₀, rfl⟩
    have hv_rearr : URA.Valid (Resource.singletonHeap ℓ 1 v₀ * (r₀ * r_f * r_inv)) := by
      simpa [mul_assoc] using hv_all
    have hm_rearr : HeapMatches (Resource.singletonHeap ℓ 1 v₀ * (r₀ * r_f * r_inv)) h := by
      simpa [mul_assoc] using hm
    have hℓ : h ℓ = some v₀ := HeapMatches.lookup_singleton hv_rearr hm_rearr
    refine ⟨⟨.ret .unit, Function.update h ℓ (some v), Step.store hℓ⟩, ?_⟩
    intro c' h' htr
    cases htr with
    | store _ =>
      have hv_new_rearr : URA.Valid (Resource.singletonHeap ℓ 1 v * (r₀ * r_f * r_inv)) :=
        (Resource.fpu_heap ℓ v₀ v).apply hv_rearr
      have hm_new_rearr :
          HeapMatches (Resource.singletonHeap ℓ 1 v * (r₀ * r_f * r_inv))
            (Function.update h ℓ (some v)) :=
        HeapMatches.update_singleton hv_rearr hm_rearr
      have hv_new : URA.Valid (Resource.singletonHeap ℓ 1 v * r₀ * r_f * r_inv) := by
        simpa [mul_assoc] using hv_new_rearr
      have hm_new :
          HeapMatches (Resource.singletonHeap ℓ 1 v * r₀ * r_f * r_inv)
            (Function.update h ℓ (some v)) := by
        simpa [mul_assoc] using hm_new_rearr
      have hvr' : URA.Valid (Resource.singletonHeap ℓ 1 v * r₀) :=
        URA.valid_of_mul_left (URA.valid_of_mul_left hv_new)
      exact ⟨act, w₀, Resource.singletonHeap ℓ 1 v * r₀, r_inv,
        WorldExt.refl w₀, hwf₀, hvw, hv_new, hm_new,
        Hoare.ret t .unit (fun _ ↦ IProp.pointsTo ℓ 1 v) m (worldTruncOne w₀)
          (Resource.singletonHeap ℓ 1 v * r₀) hwf₀.truncOne hvr'
          ((IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨r₀, rfl⟩)⟩

/-- Hoare rule for allocating a fresh heap cell initialized to `v`. -/
theorem Hoare.alloc (t : ThreadId) (v : Val) :
    Hoare t IProp.emp (.alloc v)
      (fun u ↦ IProp.ex fun ℓ ↦ IProp.sep (IProp.pure (u = .loc ℓ)) (IProp.pointsTo ℓ 1 v)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m ih =>
    intro w r hwf hv hemp
    refine ⟨ih (worldTruncOne w) r hwf.truncOne hv (IProp.emp.step_mono w r hemp), ?_⟩
    intro w₀ act r_f r_inv h _ hwf₀ hvw hv_all hm hf
    obtain ⟨ℓ₀, hℓ₀⟩ := hf.exists_none
    refine ⟨⟨.ret (.loc ℓ₀), Function.update h ℓ₀ (some v), Step.alloc hℓ₀⟩, ?_⟩
    intro c' h' htr
    cases htr with
    | alloc hnone =>
      rename_i ℓ
      obtain ⟨hv_new_rearr, hm_new_rearr⟩ := HeapMatches.alloc_singleton hv_all hm hnone
      have hv_new : URA.Valid (Resource.singletonHeap ℓ 1 v * r * r_f * r_inv) := by
        simpa [mul_assoc] using hv_new_rearr
      have hm_new :
          HeapMatches (Resource.singletonHeap ℓ 1 v * r * r_f * r_inv)
            (Function.update h ℓ (some v)) := by
        simpa [mul_assoc] using hm_new_rearr
      have hvr' : URA.Valid (Resource.singletonHeap ℓ 1 v * r) :=
        URA.valid_of_mul_left (URA.valid_of_mul_left hv_new)
      refine ⟨act, w₀, Resource.singletonHeap ℓ 1 v * r, r_inv,
        WorldExt.refl w₀, hwf₀, hvw, hv_new, hm_new, ?_⟩
      refine Hoare.ret t (.loc ℓ)
        (fun u ↦ IProp.ex fun ℓ' ↦ IProp.sep (IProp.pure (u = .loc ℓ')) (IProp.pointsTo ℓ' 1 v))
        m (worldTruncOne w₀) (Resource.singletonHeap ℓ 1 v * r) hwf₀.truncOne hvr' ?_
      refine (IProp.holds_ex _ _ _ _).mpr ⟨ℓ, (IProp.holds_sep _ _ _ _ _).mpr ?_⟩
      exact ⟨1, Resource.singletonHeap ℓ 1 v * r, (one_mul _).symm,
        (IProp.holds_pure _ _ _ _).mpr rfl, (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨r, rfl⟩⟩

/-- Hoare rule for `Cmd.loop`: if `body` preserves loop invariant `I` when returning `.bool false`
    and establishes `Q` when returning `.bool true`, then `loop body` establishes `Q`. -/
theorem Hoare.loop {t : ThreadId} {I Q : IProp} {body : Cmd}
    (hbody : Hoare t I body
      (fun v ↦ IProp.or (IProp.sep (IProp.pure (v = .bool true)) Q)
        (IProp.sep (IProp.pure (v = .bool false)) I))) :
    HoareUnit t I (.loop body) Q := by
  intro n
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m =>
    intro w r hwf hv hI
    refine ⟨ih m (Nat.lt_succ_self m) (worldTruncOne w) r hwf.truncOne hv (I.step_mono w r hI), ?_⟩
    intro w₀ act r_f r_inv h hext hwf₀ hvw hv_all hm _
    refine ⟨⟨.letIn body fun v ↦ if v = .bool true then .ret .unit else .loop body,
      h, Step.loop body h⟩, ?_⟩
    intro c' h' htr
    cases htr
    have hvr : URA.Valid r := URA.valid_of_mul_left (URA.valid_of_mul_left hv_all)
    have hI' : I.holds m (worldTruncOne w₀) r := I.step_mono w₀ r (I.world_mono r hext hI)
    have hsBody := hbody m (worldTruncOne w₀) r hwf₀.truncOne hvr hI'
    refine ⟨act, w₀, r, r_inv, WorldExt.refl w₀, hwf₀, hvw, hv_all, hm, ?_⟩
    refine safe_letIn_lt hsBody fun k hk v wk rk hwfk hvk hres ↦ ?_
    rcases (IProp.holds_or _ _ k wk rk).mp hres with h1 | h2
    · rcases (IProp.holds_sep _ _ k wk rk).mp h1 with ⟨r₁, r₂, rfl, htrue, hQ⟩
      have hteq : v = .bool true := (IProp.holds_pure _ _ _ _).mp htrue
      subst hteq
      simp only [↓reduceIte]
      have hQ' : Q.holds k wk (r₁ * r₂) := by
        rw [mul_comm] at hvk ⊢
        exact Q.res_mono wk hvk hQ
      exact Hoare.ret t .unit (fun _ ↦ Q) k wk (r₁ * r₂) hwfk hvk hQ'
    · rcases (IProp.holds_sep _ _ k wk rk).mp h2 with ⟨r₁, r₂, rfl, hfalse, hIk⟩
      have hfeq : v = .bool false := (IProp.holds_pure _ _ _ _).mp hfalse
      subst hfeq
      simp only [Val.bool.injEq, Bool.false_eq_true, ↓reduceIte]
      have hIk' : I.holds k wk (r₁ * r₂) := by
        rw [mul_comm] at hvk ⊢
        exact I.res_mono wk hvk hIk
      exact ih k (Nat.lt_trans hk (Nat.lt_succ_self m)) wk (r₁ * r₂) hwfk hvk hIk'

/-- Step-indexed semantic predicate underlying a logically atomic update on location `ℓ`:
    opening invariants exposes full ownership `ℓ ↦₁ x` satisfying `P_open x`, and any update
    `x ↦ y` allowed by `stepRel x y` commits to `Q x y` while restoring invariants. -/
def AtomicUpdateAt (ℓ : Loc) (P_open : Val → Prop) (stepRel : Val → Val → Prop)
    (Q : Val → Val → IProp) : (n : ℕ) → World n → Resource → Prop
  | 0, _, _ => True
  | n + 1, w, r =>
    AtomicUpdateAt ℓ P_open stepRel Q n (worldTruncOne w) r ∧
    ∀ (w₀ : World (n + 1)) (active : Finset GName) (r_f r_inv : Resource),
      WorldExt w w₀ →
      WorldWF w₀ →
      ValidWorld active w₀ r_inv →
      URA.Valid (r * r_f * r_inv) →
      ∃ (x : Val) (r_rest : Resource),
        P_open x ∧
        r * r_inv = Resource.singletonHeap ℓ 1 x * r_rest ∧
        (∀ y : Val, stepRel x y →
          ∃ (active' : Finset GName) (w' : World (n + 1)) (r' r_inv' : Resource),
            WorldExt w₀ w' ∧ WorldWF w' ∧
            ValidWorld active' w' r_inv' ∧
            URA.Valid (r' * r_f * r_inv') ∧
            (r' * r_inv').heap = (Resource.singletonHeap ℓ 1 y * r_rest).heap ∧
            (Q x y).holds n (worldTruncOne w') r')

private theorem atomicUpdateAt_world_mono {ℓ : Loc} {P_open : Val → Prop}
    {stepRel : Val → Val → Prop} {Q : Val → Val → IProp} :
    {n : ℕ} → {w₁ w₂ : World n} → (r : Resource) → WorldExt w₁ w₂ →
    AtomicUpdateAt ℓ P_open stepRel Q n w₁ r → AtomicUpdateAt ℓ P_open stepRel Q n w₂ r
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, r, hext, h =>
    ⟨atomicUpdateAt_world_mono r hext.truncOne h.1,
     fun w₀ act r_f r_inv hext₀ hwf hvw hv ↦ h.2 w₀ act r_f r_inv (hext.trans hext₀) hwf hvw hv⟩

private theorem atomicUpdateAt_res_mono {ℓ : Loc} {P_open : Val → Prop}
    {stepRel : Val → Val → Prop} {Q : Val → Val → IProp} :
    {n : ℕ} → {r₁ r₂ : Resource} → (w : World n) → URA.Valid (r₁ * r₂) →
    AtomicUpdateAt ℓ P_open stepRel Q n w r₁ → AtomicUpdateAt ℓ P_open stepRel Q n w (r₁ * r₂)
  | 0, _, _, _, _, _ => trivial
  | n + 1, r₁, r₂, w, hv12, h => by
    refine ⟨atomicUpdateAt_res_mono (worldTruncOne w) hv12 h.1, ?_⟩
    intro w₀ act r_f r_inv hext hwf hvw hv
    have hv' : URA.Valid (r₁ * (r₂ * r_f) * r_inv) := by simpa [mul_assoc] using hv
    rcases h.2 w₀ act (r₂ * r_f) r_inv hext hwf hvw hv' with ⟨x, r_rest, hPx, hsplit, hcommit⟩
    refine ⟨x, r_rest * r₂, hPx, ?_, ?_⟩
    · rw [mul_assoc, mul_comm r₂ r_inv, ← mul_assoc, hsplit, mul_assoc]
    · intro y hxy
      rcases hcommit y hxy with ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hheap', hQ⟩
      have hv_new : URA.Valid (r' * r₂ * r_f * r_inv') := by simpa [mul_assoc] using hv'
      have hvr2 : URA.Valid (r' * r₂) :=
        URA.valid_of_mul_left (URA.valid_of_mul_left hv_new)
      refine ⟨act', w', r' * r₂, r_inv', hext', hwf', hvw', hv_new, ?_,
        (Q x y).res_mono (worldTruncOne w') hvr2 hQ⟩
      funext ℓ'
      have hℓ' := congrFun hheap' ℓ'
      simp only [Resource.heap_mul] at hℓ' ⊢
      rw [mul_assoc, mul_comm (r₂.heap ℓ') (r_inv'.heap ℓ'), ← mul_assoc, hℓ', mul_assoc]

/-- Logically atomic update assertion `AtomicUpdate ℓ P_open stepRel Q : IProp`. -/
def AtomicUpdate (ℓ : Loc) (P_open : Val → Prop) (stepRel : Val → Val → Prop)
    (Q : Val → Val → IProp) : IProp where
  holds := AtomicUpdateAt ℓ P_open stepRel Q
  step_mono _ _ h := h.1
  world_mono := atomicUpdateAt_world_mono
  res_mono := atomicUpdateAt_res_mono

/-- `AtomicUpdate` holds trivially at step `0`. -/
theorem AtomicUpdate.holds_zero {ℓ : Loc} {P_open : Val → Prop} {stepRel : Val → Val → Prop}
    {Q : Val → Val → IProp} (w : World 0) (r : Resource) :
    (AtomicUpdate ℓ P_open stepRel Q).holds 0 w r :=
  trivial

/-- Introducing `AtomicUpdate` at step `n + 1` from step `n` and the atomic open/commit proof. -/
theorem AtomicUpdate.holds_succ_mk {ℓ : Loc} {P_open : Val → Prop} {stepRel : Val → Val → Prop}
    {Q : Val → Val → IProp} {n : ℕ} {w : World (n + 1)} {r : Resource}
    (hprev : (AtomicUpdate ℓ P_open stepRel Q).holds n (worldTruncOne w) r)
    (hstep : ∀ (w₀ : World (n + 1)) (active : Finset GName) (r_f r_inv : Resource),
      WorldExt w w₀ → WorldWF w₀ → ValidWorld active w₀ r_inv →
      URA.Valid (r * r_f * r_inv) →
      ∃ (x : Val) (r_rest : Resource),
        P_open x ∧
        r * r_inv = Resource.singletonHeap ℓ 1 x * r_rest ∧
        (∀ y : Val, stepRel x y →
          ∃ (active' : Finset GName) (w' : World (n + 1)) (r' r_inv' : Resource),
            WorldExt w₀ w' ∧ WorldWF w' ∧
            ValidWorld active' w' r_inv' ∧
            URA.Valid (r' * r_f * r_inv') ∧
            (r' * r_inv').heap = (Resource.singletonHeap ℓ 1 y * r_rest).heap ∧
            (Q x y).holds n (worldTruncOne w') r')) :
    (AtomicUpdate ℓ P_open stepRel Q).holds (n + 1) w r :=
  ⟨hprev, hstep⟩

/-- Unfolding `AtomicUpdate` at a successor step index. -/
theorem AtomicUpdate.holds_succ {ℓ : Loc} {P_open : Val → Prop} {stepRel : Val → Val → Prop}
    {Q : Val → Val → IProp} {n : ℕ} {w : World (n + 1)} {r : Resource}
    (h : (AtomicUpdate ℓ P_open stepRel Q).holds (n + 1) w r) :
    ∀ (w₀ : World (n + 1)) (active : Finset GName) (r_f r_inv : Resource),
      WorldExt w w₀ → WorldWF w₀ → ValidWorld active w₀ r_inv →
      URA.Valid (r * r_f * r_inv) →
      ∃ (x : Val) (r_rest : Resource),
        P_open x ∧
        r * r_inv = Resource.singletonHeap ℓ 1 x * r_rest ∧
        (∀ y : Val, stepRel x y →
          ∃ (active' : Finset GName) (w' : World (n + 1)) (r' r_inv' : Resource),
            WorldExt w₀ w' ∧ WorldWF w' ∧
            ValidWorld active' w' r_inv' ∧
            URA.Valid (r' * r_f * r_inv') ∧
            (r' * r_inv').heap = (Resource.singletonHeap ℓ 1 y * r_rest).heap ∧
            (Q x y).holds n (worldTruncOne w') r') :=
  h.2

/-- Reading a heap location `ℓ` by opening and aborting an `AtomicUpdate` preserves the update
    and learns `P_open v` on the observed value `v`. -/
theorem Hoare.load_atomic (t : ThreadId) (ℓ : Loc) (P_open : Val → Prop)
    (stepRel : Val → Val → Prop) (Q : Val → Val → IProp) :
    Hoare t (AtomicUpdate ℓ P_open stepRel Q) (.load ℓ)
      (fun v ↦ IProp.sep (IProp.pure (P_open v)) (AtomicUpdate ℓ P_open stepRel Q)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m ih =>
    intro w r hwf hv hau
    refine ⟨ih (worldTruncOne w) r hwf.truncOne hv hau.1, ?_⟩
    intro w₀ act r_f r_inv h hext hwf₀ hvw hv_all hm _
    rcases hau.2 w₀ act r_f r_inv hext hwf₀ hvw hv_all with ⟨x, r_rest, hPx, hsplit, _⟩
    have hrearr : r * r_f * r_inv = Resource.singletonHeap ℓ 1 x * (r_rest * r_f) := by
      rw [mul_assoc, mul_comm r_f r_inv, ← mul_assoc, hsplit, mul_assoc]
    have hℓ : h ℓ = some x :=
      HeapMatches.lookup_singleton (hrearr ▸ hv_all) (hrearr ▸ hm)
    refine ⟨⟨.ret x, h, Step.load hℓ⟩, ?_⟩
    intro c' h' htr
    cases htr with
    | load hℓ' =>
      rw [hℓ] at hℓ'
      cases hℓ'
      have hvr : URA.Valid r := URA.valid_of_mul_left (URA.valid_of_mul_left hv_all)
      have hau' : (AtomicUpdate ℓ P_open stepRel Q).holds m (worldTruncOne w₀) r :=
        (AtomicUpdate ℓ P_open stepRel Q).step_mono w₀ r
          ((AtomicUpdate ℓ P_open stepRel Q).world_mono r hext hau)
      refine ⟨act, w₀, r, r_inv, WorldExt.refl w₀, hwf₀, hvw, hv_all, hm, ?_⟩
      refine Hoare.ret t x
        (fun v ↦ IProp.sep (IProp.pure (P_open v)) (AtomicUpdate ℓ P_open stepRel Q))
        m (worldTruncOne w₀) r hwf₀.truncOne hvr ?_
      exact (IProp.holds_sep _ _ _ _ _).mpr
        ⟨1, r, (one_mul r).symm, (IProp.holds_pure _ _ _ _).mpr hPx, hau'⟩

/-- Atomic compare-and-swap on `ℓ` against an `AtomicUpdate`: if `expected → desired` is allowed
    by `stepRel`, a successful CAS commits the update to `Q expected desired`, while a failed CAS
    aborts and preserves the `AtomicUpdate`. -/
theorem Hoare.cas_atomic (t : ThreadId) (ℓ : Loc) (expected desired : Val)
    (P_open : Val → Prop) (stepRel : Val → Val → Prop) (Q : Val → Val → IProp)
    (hstep_ok : stepRel expected desired) :
    Hoare t (AtomicUpdate ℓ P_open stepRel Q) (.cas ℓ expected desired)
      (fun v ↦ IProp.or
        (IProp.sep (IProp.pure (v = .bool true)) (Q expected desired))
        (IProp.sep (IProp.pure (v = .bool false)) (AtomicUpdate ℓ P_open stepRel Q))) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m ih =>
    intro w r hwf hv hau
    refine ⟨ih (worldTruncOne w) r hwf.truncOne hv hau.1, ?_⟩
    intro w₀ act r_f r_inv h hext hwf₀ hvw hv_all hm _
    rcases hau.2 w₀ act r_f r_inv hext hwf₀ hvw hv_all with ⟨x, r_rest, _, hsplit, hcommit⟩
    have hrearr : r * r_f * r_inv = Resource.singletonHeap ℓ 1 x * (r_rest * r_f) := by
      rw [mul_assoc, mul_comm r_f r_inv, ← mul_assoc, hsplit, mul_assoc]
    have hv_s : URA.Valid (Resource.singletonHeap ℓ 1 x * (r_rest * r_f)) := hrearr ▸ hv_all
    have hm_s : HeapMatches (Resource.singletonHeap ℓ 1 x * (r_rest * r_f)) h := hrearr ▸ hm
    have hℓ : h ℓ = some x := HeapMatches.lookup_singleton hv_s hm_s
    by_cases hxe : x = expected
    · subst hxe
      refine ⟨⟨.ret (.bool true), Function.update h ℓ (some desired), Step.cas_true hℓ⟩, ?_⟩
      intro c' h' htr
      cases htr with
      | cas_true _ =>
        rcases hcommit desired hstep_ok with
          ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hheap', hQ⟩
        have hm_upd :
            HeapMatches (Resource.singletonHeap ℓ 1 desired * (r_rest * r_f))
              (Function.update h ℓ (some desired)) :=
          HeapMatches.update_singleton hv_s hm_s
        have hm' : HeapMatches (r' * r_f * r_inv') (Function.update h ℓ (some desired)) := by
          refine hm_upd.of_heap_eq ?_
          funext ℓ'
          have hℓ' := congrFun hheap' ℓ'
          simp only [Resource.heap_mul] at hℓ' ⊢
          rw [mul_assoc, mul_comm (r_f.heap ℓ') (r_inv'.heap ℓ'), ← mul_assoc, ← hℓ', mul_assoc]
        have hvr' : URA.Valid r' := URA.valid_of_mul_left (URA.valid_of_mul_left hv')
        refine ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hm', ?_⟩
        refine Hoare.ret t (.bool true)
          (fun v ↦ IProp.or
            (IProp.sep (IProp.pure (v = .bool true)) (Q x desired))
            (IProp.sep (IProp.pure (v = .bool false)) (AtomicUpdate ℓ P_open stepRel Q)))
          m (worldTruncOne w') r' hwf'.truncOne hvr' ?_
        exact (IProp.holds_or _ _ _ _ _).mpr (Or.inl ((IProp.holds_sep _ _ _ _ _).mpr
          ⟨1, r', (one_mul r').symm, (IProp.holds_pure _ _ _ _).mpr rfl, hQ⟩))
      | cas_false hℓ' hne =>
        rw [hℓ] at hℓ'; cases hℓ'; exact False.elim (hne rfl)
    · refine ⟨⟨.ret (.bool false), h, Step.cas_false hℓ hxe⟩, ?_⟩
      intro c' h' htr
      cases htr with
      | cas_true hℓ' =>
        rw [hℓ] at hℓ'; cases hℓ'; exact False.elim (hxe rfl)
      | cas_false _ _ =>
        have hvr : URA.Valid r := URA.valid_of_mul_left (URA.valid_of_mul_left hv_all)
        have hau' : (AtomicUpdate ℓ P_open stepRel Q).holds m (worldTruncOne w₀) r :=
          (AtomicUpdate ℓ P_open stepRel Q).step_mono w₀ r
            ((AtomicUpdate ℓ P_open stepRel Q).world_mono r hext hau)
        refine ⟨act, w₀, r, r_inv, WorldExt.refl w₀, hwf₀, hvw, hv_all, hm, ?_⟩
        refine Hoare.ret t (.bool false)
          (fun v ↦ IProp.or
            (IProp.sep (IProp.pure (v = .bool true)) (Q expected desired))
            (IProp.sep (IProp.pure (v = .bool false)) (AtomicUpdate ℓ P_open stepRel Q)))
          m (worldTruncOne w₀) r hwf₀.truncOne hvr ?_
        exact (IProp.holds_or _ _ _ _ _).mpr (Or.inr ((IProp.holds_sep _ _ _ _ _).mpr
          ⟨1, r, (one_mul r).symm, (IProp.holds_pure _ _ _ _).mpr rfl, hau'⟩))

/-- Atomic store on `ℓ` against an `AtomicUpdate` when `stepRel x desired` holds for every open
    state `x` satisfying `P_open x`. -/
theorem Hoare.store_atomic (t : ThreadId) (ℓ : Loc) (desired : Val)
    (P_open : Val → Prop) (stepRel : Val → Val → Prop) (Q : IProp)
    (hstep_ok : ∀ x, P_open x → stepRel x desired) :
    HoareUnit t (AtomicUpdate ℓ P_open stepRel (fun _ _ ↦ Q)) (.store ℓ desired) Q := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; exact trivial
  | succ m ih =>
    intro w r hwf hv hau
    refine ⟨ih (worldTruncOne w) r hwf.truncOne hv hau.1, ?_⟩
    intro w₀ act r_f r_inv h hext hwf₀ hvw hv_all hm _
    rcases hau.2 w₀ act r_f r_inv hext hwf₀ hvw hv_all with ⟨x, r_rest, hPx, hsplit, hcommit⟩
    have hrearr : r * r_f * r_inv = Resource.singletonHeap ℓ 1 x * (r_rest * r_f) := by
      rw [mul_assoc, mul_comm r_f r_inv, ← mul_assoc, hsplit, mul_assoc]
    have hv_s : URA.Valid (Resource.singletonHeap ℓ 1 x * (r_rest * r_f)) := hrearr ▸ hv_all
    have hm_s : HeapMatches (Resource.singletonHeap ℓ 1 x * (r_rest * r_f)) h := hrearr ▸ hm
    have hℓ : h ℓ = some x := HeapMatches.lookup_singleton hv_s hm_s
    refine ⟨⟨.ret .unit, Function.update h ℓ (some desired), Step.store hℓ⟩, ?_⟩
    intro c' h' htr
    cases htr with
    | store _ =>
      rcases hcommit desired (hstep_ok x hPx) with
        ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hheap', hQ⟩
      have hm_upd :
          HeapMatches (Resource.singletonHeap ℓ 1 desired * (r_rest * r_f))
            (Function.update h ℓ (some desired)) :=
        HeapMatches.update_singleton hv_s hm_s
      have hm' : HeapMatches (r' * r_f * r_inv') (Function.update h ℓ (some desired)) := by
        refine hm_upd.of_heap_eq ?_
        funext ℓ'
        have hℓ' := congrFun hheap' ℓ'
        simp only [Resource.heap_mul] at hℓ' ⊢
        rw [mul_assoc, mul_comm (r_f.heap ℓ') (r_inv'.heap ℓ'), ← mul_assoc, ← hℓ', mul_assoc]
      have hvr' : URA.Valid r' := URA.valid_of_mul_left (URA.valid_of_mul_left hv')
      exact ⟨act', w', r', r_inv', hext', hwf', hvw', hv', hm',
        Hoare.ret t .unit (fun _ ↦ Q) m (worldTruncOne w') r' hwf'.truncOne hvr' hQ⟩

/-- Helper: splitting `∏ j : Fin m, r j` into `r i * ∏ j ∈ Finset.univ.erase i, r j`. -/
private theorem fin_prod_split {m : ℕ} (r : Fin m → Resource) (i : Fin m) :
    (∏ j : Fin m, r j) = r i * ∏ j ∈ Finset.univ.erase i, r j :=
  (Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)).symm

/-- Helper: updating one slot `i` of `r : Fin m → Resource` updates the corresponding factor in
    `∏ j : Fin m, r j`. -/
private theorem fin_prod_update {m : ℕ} (r : Fin m → Resource) (i : Fin m) (x : Resource) :
    (∏ j : Fin m, Function.update r i x j) = x * ∏ j ∈ Finset.univ.erase i, r j := by
  rw [← Finset.mul_prod_erase Finset.univ (Function.update r i x) (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact Function.update_of_ne (Finset.ne_of_mem_erase hj) x r

/-- Helper: executing the final `.ret` ghost updates across a finite subset `S ⊆ Fin m` of
    terminated threads. -/
private theorem pool_ret_updates {m : ℕ} (S : Finset (Fin m)) {tids : Fin m → ThreadId}
    {Q : Fin m → Val → IProp} {vs : Fin m → Val} {h : Heap}
    (hf : HeapFinite h) :
    ∀ {active : Finset GName} {w : World 1} {r : Fin m → Resource} {r_inv : Resource},
      WorldWF w → ValidWorld active w r_inv →
      URA.Valid ((∏ j : Fin m, r j) * r_inv) →
      HeapMatches ((∏ j : Fin m, r j) * r_inv) h →
      (∀ i ∈ S, Safe 1 w (tids i) (.ret (vs i)) (Q i) (r i)) →
      ∃ (active' : Finset GName) (w' : World 1) (r' : Fin m → Resource) (r_inv' : Resource),
        WorldExt w w' ∧ WorldWF w' ∧ ValidWorld active' w' r_inv' ∧
        URA.Valid ((∏ j : Fin m, r' j) * r_inv') ∧
        HeapMatches ((∏ j : Fin m, r' j) * r_inv') h ∧
        (∀ j, j ∉ S → r' j = r j) ∧
        (∀ i ∈ S, (Q i (vs i)).holds 1 w' (r' i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro active w r r_inv hwf hvw hv hm _
    exact ⟨active, w, r, r_inv, WorldExt.refl w, hwf, hvw, hv, hm, fun _ _ ↦ rfl,
      fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)⟩
  | insert i S hi ih =>
    intro active w r r_inv hwf hvw hv hm hsafe
    have hsafeS : ∀ j ∈ S, Safe 1 w (tids j) (.ret (vs j)) (Q j) (r j) :=
      fun j hj ↦ hsafe j (Finset.mem_insert_of_mem hj)
    rcases ih hwf hvw hv hm hsafeS with
      ⟨act₁, w₁, r₁, r_inv₁, hext₁, hwf₁, hvw₁, hv₁, hm₁, hkeep₁, hQ₁⟩
    have hri : r₁ i = r i := hkeep₁ i hi
    have hs_i : Safe 1 w₁ (tids i) (.ret (vs i)) (Q i) (r₁ i) := by
      rw [hri]
      exact Safe.world_mono hext₁ (hsafe i (Finset.mem_insert_self i S))
    have hsplit := fin_prod_split r₁ i
    have hv₁' : URA.Valid (r₁ i * (∏ j ∈ Finset.univ.erase i, r₁ j) * r_inv₁) := by
      rwa [← hsplit]
    have hm₁' : HeapMatches (r₁ i * (∏ j ∈ Finset.univ.erase i, r₁ j) * r_inv₁) h := by
      rwa [← hsplit]
    rcases hs_i.2 w₁ act₁ (∏ j ∈ Finset.univ.erase i, r₁ j) r_inv₁ h
        (WorldExt.refl w₁) hwf₁ hvw₁ hv₁' hm₁' hf with
      ⟨act₂, w₂, ri', r_inv₂, hext₂, hwf₂, hvw₂, hv₂, hm₂, hQi⟩
    have hupd := fin_prod_update r₁ i ri'
    refine ⟨act₂, w₂, Function.update r₁ i ri', r_inv₂, hext₁.trans hext₂, hwf₂, hvw₂,
      hupd.symm ▸ hv₂, hupd.symm ▸ hm₂, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ i := fun heq ↦ hj (heq ▸ Finset.mem_insert_self i S)
      have hjS : j ∉ S := fun hj' ↦ hj (Finset.mem_insert_of_mem hj')
      rw [Function.update_of_ne hne, hkeep₁ j hjS]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · simpa using hQi
      · have hne : j ≠ i := fun heq ↦ hi (heq ▸ hjS)
        rw [Function.update_of_ne hne]
        exact (Q j (vs j)).world_mono (r₁ j) hext₂ (hQ₁ j hjS)

/-- Multi-step preservation of per-thread `Safe` resources along any `Cslib.LTS.MTr` trace of the
    concurrent `m`-thread pool. -/
private theorem pool_mtr_preserve {m : ℕ} {Q : Fin m → Val → IProp}
    {cfg₀ cfg : ThreadPoolConfig m} {trace : List (Fin m)}
    (hmtr : (threadPoolLTS m).MTr cfg₀ trace cfg) :
    ∀ {k : ℕ} {active₀ : Finset GName} {w₀ : World (k + trace.length + 1)}
      {r₀ : Fin m → Resource} {r_inv₀ : Resource},
      WorldWF w₀ → ValidWorld active₀ w₀ r_inv₀ →
      URA.Valid ((∏ i : Fin m, r₀ i) * r_inv₀) →
      HeapMatches ((∏ i : Fin m, r₀ i) * r_inv₀) cfg₀.heap →
      HeapFinite cfg₀.heap →
      (∀ i : Fin m, Safe (k + trace.length + 1) w₀ (cfg₀.tids i) (cfg₀.cmds i) (Q i) (r₀ i)) →
      ∃ (active : Finset GName) (w : World (k + 1)) (r : Fin m → Resource) (r_inv : Resource),
        WorldWF w ∧ ValidWorld active w r_inv ∧
        URA.Valid ((∏ i : Fin m, r i) * r_inv) ∧
        HeapMatches ((∏ i : Fin m, r i) * r_inv) cfg.heap ∧
        HeapFinite cfg.heap ∧
        (∀ i : Fin m, Safe (k + 1) w (cfg.tids i) (cfg.cmds i) (Q i) (r i)) := by
  induction hmtr with
  | refl =>
    intro k active₀ w₀ r₀ r_inv₀ hwf₀ hvw₀ hv₀ hm₀ hf₀ hsafe₀
    exact ⟨active₀, w₀, r₀, r_inv₀, hwf₀, hvw₀, hv₀, hm₀, hf₀, hsafe₀⟩
  | @stepL cfg₁ i cfg₂ rest cfg₃ htr hrest ih =>
    intro k active₀ w₀ r₀ r_inv₀ hwf₀ hvw₀ hv₀ hm₀ hf₀ hsafe₀
    rcases htr with ⟨htids, hother, hstep⟩
    have hsplit := fin_prod_split r₀ i
    have hv₀' : URA.Valid (r₀ i * (∏ j ∈ Finset.univ.erase i, r₀ j) * r_inv₀) := by
      rwa [← hsplit]
    have hm₀' : HeapMatches (r₀ i * (∏ j ∈ Finset.univ.erase i, r₀ j) * r_inv₀) cfg₁.heap := by
      rwa [← hsplit]
    have hs_i : Safe ((k + rest.length + 1) + 1) w₀ (cfg₁.tids i) (cfg₁.cmds i) (Q i) (r₀ i) :=
      hsafe₀ i
    have hnotret : ∀ v, cfg₁.cmds i ≠ .ret v := fun v heq ↦ by
      rw [heq] at hstep; exact Step.not_ret hstep
    have hstep_i := hs_i.2 w₀ active₀ (∏ j ∈ Finset.univ.erase i, r₀ j) r_inv₀
      cfg₁.heap (WorldExt.refl w₀) hwf₀ hvw₀ hv₀' hm₀' hf₀
    have hnext :
        ∃ (act' : Finset GName) (w' : World ((k + rest.length + 1) + 1))
          (ri' r_inv' : Resource),
          WorldExt w₀ w' ∧ WorldWF w' ∧
          ValidWorld act' w' r_inv' ∧
          URA.Valid (ri' * (∏ j ∈ Finset.univ.erase i, r₀ j) * r_inv') ∧
          HeapMatches (ri' * (∏ j ∈ Finset.univ.erase i, r₀ j) * r_inv') cfg₂.heap ∧
          Safe (k + rest.length + 1) (worldTruncOne w') (cfg₁.tids i) (cfg₂.cmds i) (Q i) ri' := by
      cases hc : cfg₁.cmds i with
      | ret v => exact False.elim (hnotret v hc)
      | letIn _ _ | getTid | load _ | store _ _ | cas _ _ _ | alloc _ | loop _ | fail =>
        rw [hc] at hstep_i hstep
        exact hstep_i.2 (cfg₂.cmds i) cfg₂.heap hstep
    rcases hnext with ⟨act', w', ri', r_inv', hext', hwf', hvw', hv', hm', hsi'⟩
    have hupd := fin_prod_update r₀ i ri'
    have hvr_inv' : URA.Valid r_inv' := URA.valid_of_mul_right hv'
    have hsafe₂ : ∀ j : Fin m, Safe (k + rest.length + 1) (worldTruncOne w')
        (cfg₂.tids j) (cfg₂.cmds j) (Q j) (Function.update r₀ i ri' j) := by
      intro j
      rw [htids]
      by_cases hji : j = i
      · subst hji; simpa using hsi'
      · rw [hother j hji, Function.update_of_ne hji]
        have hsj : Safe ((k + rest.length + 1) + 1) w₀ (cfg₁.tids j) (cfg₁.cmds j)
            (Q j) (r₀ j) := hsafe₀ j
        exact (Safe.world_mono hext' hsj).step_mono
    exact ih hwf'.truncOne (hvw'.truncOne hwf' hvr_inv') (hupd.symm ▸ hv') (hupd.symm ▸ hm')
      (hstep.heapFinite hf₀) hsafe₂

/-- Concurrent Adequacy Theorem starting from an initialized invariant world family `w₀` and
    invariant resource `r_inv₀` (e.g., after allocating shared mutex invariants across threads):
    every configuration `cfg` reachable via an arbitrary `Cslib.LTS.MTr` interleaving of
    `threadPoolLTS m` is memory-safe (`ThreadPoolNotStuck`), and if all threads terminate with
    values `vs`, their postconditions and the active invariant pool hold simultaneously on
    compatible resources matching `cfg.heap`. -/
theorem concurrent_adequacy_with_world {m : ℕ} {tids : Fin m → ThreadId} {cmds : Fin m → Cmd}
    {P : Fin m → IProp} {Q : Fin m → Val → IProp} {r₀ : Fin m → Resource} {r_inv₀ : Resource}
    {h₀ : Heap} {active₀ : Finset GName}
    (w₀ : ∀ n : ℕ, World (n + 1))
    (hhoare : ∀ i : Fin m, Hoare (tids i) (P i) (cmds i) (Q i))
    (hwf₀ : ∀ n : ℕ, WorldWF (w₀ n))
    (hvw₀ : ∀ n : ℕ, ValidWorld active₀ (w₀ n) r_inv₀)
    (hinit : ∀ (i : Fin m) (n : ℕ), (P i).holds (n + 1) (w₀ n) (r₀ i))
    (hv₀ : URA.Valid ((∏ i : Fin m, r₀ i) * r_inv₀))
    (hm₀ : HeapMatches ((∏ i : Fin m, r₀ i) * r_inv₀) h₀)
    (hf₀ : HeapFinite h₀)
    {trace : List (Fin m)} {cfg : ThreadPoolConfig m}
    (hmtr : (threadPoolLTS m).MTr ⟨tids, cmds, h₀⟩ trace cfg) :
    ThreadPoolNotStuck cfg ∧
    (∀ vs : Fin m → Val, (∀ i, cfg.cmds i = .ret (vs i)) →
      ∃ (active' : Finset GName) (w' : World 1) (r' : Fin m → Resource) (r_inv' : Resource),
        WorldWF w' ∧ ValidWorld active' w' r_inv' ∧
        URA.Valid ((∏ i : Fin m, r' i) * r_inv') ∧
        HeapMatches ((∏ i : Fin m, r' i) * r_inv') cfg.heap ∧
        ∀ i : Fin m, (Q i (vs i)).holds 1 w' (r' i)) := by
  have hvr₀ : ∀ i : Fin m, URA.Valid (r₀ i) := fun i ↦ by
    have hsp := fin_prod_split r₀ i
    have hv_prod : URA.Valid (∏ j : Fin m, r₀ j) := URA.valid_of_mul_left hv₀
    rw [hsp] at hv_prod
    exact URA.valid_of_mul_left hv_prod
  have hsafe₀ : ∀ i : Fin m,
      Safe (0 + trace.length + 1) (w₀ (0 + trace.length))
        (tids i) (cmds i) (Q i) (r₀ i) :=
    fun i ↦ hhoare i (0 + trace.length + 1) (w₀ (0 + trace.length)) (r₀ i)
      (hwf₀ _) (hvr₀ i) (hinit i _)
  rcases pool_mtr_preserve hmtr (k := 0) (hwf₀ _) (hvw₀ _)
      hv₀ hm₀ hf₀ hsafe₀ with
    ⟨act, w, r, r_inv, hwf, hvw, hv, hm, hf, hsafe⟩
  constructor
  · intro i
    have hsp := fin_prod_split r i
    have hvi : URA.Valid (r i * (∏ j ∈ Finset.univ.erase i, r j) * r_inv) := by rwa [← hsp]
    have hmi : HeapMatches (r i * (∏ j ∈ Finset.univ.erase i, r j) * r_inv) cfg.heap := by
      rwa [← hsp]
    have hs := (hsafe i).2 w act (∏ j ∈ Finset.univ.erase i, r j) r_inv cfg.heap
      (WorldExt.refl w) hwf hvw hvi hmi hf
    cases hc : cfg.cmds i with
    | ret v => exact Or.inl ⟨v, rfl⟩
    | letIn _ _ | getTid | load _ | store _ _ | cas _ _ _ | alloc _ | loop _ | fail =>
      rw [hc] at hs
      exact Or.inr hs.1
  · intro vs hret
    have hsafe_ret : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        Safe 1 w (cfg.tids i) (.ret (vs i)) (Q i) (r i) := fun i _ ↦ by
      rw [← hret i]; exact hsafe i
    rcases pool_ret_updates Finset.univ hf hwf hvw hv hm hsafe_ret with
      ⟨act', w', r', r_inv', _, hwf', hvw', hv', hm', _, hQ'⟩
    exact ⟨act', w', r', r_inv', hwf', hvw', hv', hm', fun i ↦ hQ' i (Finset.mem_univ i)⟩

/-- Concurrent Adequacy Theorem: for any `m` threads verified by `Hoare` triples and starting from
    compatible valid resources matching a finite initial heap `h₀`, every configuration `cfg`
    reachable via an arbitrary `Cslib.LTS.MTr` interleaving of `threadPoolLTS m` is memory-safe
    (no thread is stuck/faulting), and if all threads terminate with values `vs`, their
    postconditions hold simultaneously on compatible resources matching `cfg.heap`. -/
theorem concurrent_adequacy {m : ℕ} {tids : Fin m → ThreadId} {cmds : Fin m → Cmd}
    {P : Fin m → IProp} {Q : Fin m → Val → IProp} {r₀ : Fin m → Resource} {h₀ : Heap}
    (hhoare : ∀ i : Fin m, Hoare (tids i) (P i) (cmds i) (Q i))
    (hinit : ∀ (i : Fin m) (n : ℕ), (P i).holds n (worldEmpty n) (r₀ i))
    (hv₀ : URA.Valid (∏ i : Fin m, r₀ i))
    (hm₀ : HeapMatches (∏ i : Fin m, r₀ i) h₀)
    (hf₀ : HeapFinite h₀)
    {trace : List (Fin m)} {cfg : ThreadPoolConfig m}
    (hmtr : (threadPoolLTS m).MTr ⟨tids, cmds, h₀⟩ trace cfg) :
    ThreadPoolNotStuck cfg ∧
    (∀ vs : Fin m → Val, (∀ i, cfg.cmds i = .ret (vs i)) →
      ∃ (active' : Finset GName) (w' : World 1) (r' : Fin m → Resource) (r_inv' : Resource),
        WorldWF w' ∧ ValidWorld active' w' r_inv' ∧
        URA.Valid ((∏ i : Fin m, r' i) * r_inv') ∧
        HeapMatches ((∏ i : Fin m, r' i) * r_inv') cfg.heap ∧
        ∀ i : Fin m, (Q i (vs i)).holds 1 w' (r' i)) :=
  concurrent_adequacy_with_world (fun n ↦ worldEmpty (n + 1)) hhoare
    (fun n ↦ worldWF_empty (n + 1)) (fun n ↦ validWorld_empty (n + 1))
    (fun i n ↦ hinit i (n + 1)) (by simpa using hv₀) (by simpa using hm₀) hf₀ hmtr

end Papers.arxiv_2601_22557
