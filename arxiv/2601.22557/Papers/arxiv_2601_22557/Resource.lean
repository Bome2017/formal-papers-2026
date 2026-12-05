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

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2601_22557.Algebra
import Mathlib.Data.Set.Finite.Lattice

/-!
# Combined Heap and Ghost Resources

This module combines the fractional physical heap, non-recursive mutex ghost state, and recursive
mutex ghost state from `Algebra` into the global resource URA `Resource` with finite ghost-name
support.

## Main definitions

* `Resource`: Product URA combining fractional heap ownership and ghost maps.
* `Resource.singletonHeap`, `Resource.singletonRMutexHandle`, `Resource.singletonRMutexState`,
  `Resource.singletonMutexHandle`, `Resource.singletonMutexState`: Singleton resource constructors.

## Main results

* `Resource.exists_fresh_gname`: Existence of fresh ghost names outside finite-support resources.
* `Resource.fpu_heap`, `Resource.fpu_rmutexState`, `Resource.fpu_mutexState`: Lifted
  frame-preserving updates.
* `Resource.valid_alloc_rmutex_fresh`, `Resource.valid_alloc_mutex_fresh`: Fresh ghost allocation
  lemmas for mutex creation.
-/

public section

namespace Papers.arxiv_2601_22557

/-- Combined resource carrier for our concurrent separation logic: fractional heap cells plus
    ghost state for both standard non-recursive mutexes and recursive mutexes. -/
@[ext]
structure Resource : Type where
  /-- Fractional physical heap ownership. -/
  heap : Loc → FracAgree Val
  /-- Fractional handles for recursive mutexes. -/
  rmutexHandle : GName → FracAgree Loc
  /-- Authoritative and per-thread reentrancy ghost state for recursive mutexes. -/
  rmutexState : GName → RMutexStateRA
  /-- Fractional handles for standard non-recursive mutexes. -/
  mutexHandle : GName → FracAgree Loc
  /-- Authoritative and token ghost state for standard non-recursive mutexes. -/
  mutexState : GName → MutexTokenRA

instance : CommMonoid Resource where
  mul r₁ r₂ :=
    { heap := fun ℓ ↦ r₁.heap ℓ * r₂.heap ℓ
      rmutexHandle := fun γ ↦ r₁.rmutexHandle γ * r₂.rmutexHandle γ
      rmutexState := fun γ ↦ r₁.rmutexState γ * r₂.rmutexState γ
      mutexHandle := fun γ ↦ r₁.mutexHandle γ * r₂.mutexHandle γ
      mutexState := fun γ ↦ r₁.mutexState γ * r₂.mutexState γ }
  one :=
    { heap := fun _ ↦ 1
      rmutexHandle := fun _ ↦ 1
      rmutexState := fun _ ↦ 1
      mutexHandle := fun _ ↦ 1
      mutexState := fun _ ↦ 1 }
  one_mul r := by
    refine Resource.ext ?_ ?_ ?_ ?_ ?_ <;> funext x
    · exact one_mul (r.heap x)
    · exact one_mul (r.rmutexHandle x)
    · exact one_mul (r.rmutexState x)
    · exact one_mul (r.mutexHandle x)
    · exact one_mul (r.mutexState x)
  mul_one r := by
    refine Resource.ext ?_ ?_ ?_ ?_ ?_ <;> funext x
    · exact mul_one (r.heap x)
    · exact mul_one (r.rmutexHandle x)
    · exact mul_one (r.rmutexState x)
    · exact mul_one (r.mutexHandle x)
    · exact mul_one (r.mutexState x)
  mul_comm r₁ r₂ := by
    refine Resource.ext ?_ ?_ ?_ ?_ ?_ <;> funext x
    · exact mul_comm (r₁.heap x) (r₂.heap x)
    · exact mul_comm (r₁.rmutexHandle x) (r₂.rmutexHandle x)
    · exact mul_comm (r₁.rmutexState x) (r₂.rmutexState x)
    · exact mul_comm (r₁.mutexHandle x) (r₂.mutexHandle x)
    · exact mul_comm (r₁.mutexState x) (r₂.mutexState x)
  mul_assoc r₁ r₂ r₃ := by
    refine Resource.ext ?_ ?_ ?_ ?_ ?_ <;> funext x
    · exact mul_assoc (r₁.heap x) (r₂.heap x) (r₃.heap x)
    · exact mul_assoc (r₁.rmutexHandle x) (r₂.rmutexHandle x) (r₃.rmutexHandle x)
    · exact mul_assoc (r₁.rmutexState x) (r₂.rmutexState x) (r₃.rmutexState x)
    · exact mul_assoc (r₁.mutexHandle x) (r₂.mutexHandle x) (r₃.mutexHandle x)
    · exact mul_assoc (r₁.mutexState x) (r₂.mutexState x) (r₃.mutexState x)

/-- Heap component of the unit resource is empty. -/
@[simp]
theorem Resource.heap_one (ℓ : Loc) : (1 : Resource).heap ℓ = .empty := by
  change (1 : FracAgree Val) = .empty; rfl

/-- Recursive mutex handle component of the unit resource is empty. -/
@[simp]
theorem Resource.rmutexHandle_one (γ : GName) : (1 : Resource).rmutexHandle γ = .empty := by
  change (1 : FracAgree Loc) = .empty; rfl

/-- Recursive mutex state component of the unit resource is `1`. -/
@[simp]
theorem Resource.rmutexState_one (γ : GName) : (1 : Resource).rmutexState γ = 1 := by
  change (1 : RMutexStateRA) = 1; rfl

/-- Non-recursive mutex handle component of the unit resource is empty. -/
@[simp]
theorem Resource.mutexHandle_one (γ : GName) : (1 : Resource).mutexHandle γ = .empty := by
  change (1 : FracAgree Loc) = .empty; rfl

/-- Non-recursive mutex state component of the unit resource is `1`. -/
@[simp]
theorem Resource.mutexState_one (γ : GName) : (1 : Resource).mutexState γ = 1 := by
  change (1 : MutexTokenRA) = 1; rfl

/-- Heap component of a resource composition. -/
@[simp]
theorem Resource.heap_mul (r₁ r₂ : Resource) (ℓ : Loc) :
    (r₁ * r₂).heap ℓ = r₁.heap ℓ * r₂.heap ℓ := by
  change r₁.heap ℓ * r₂.heap ℓ = r₁.heap ℓ * r₂.heap ℓ; rfl

/-- Recursive mutex handle component of a resource composition. -/
@[simp]
theorem Resource.rmutexHandle_mul (r₁ r₂ : Resource) (γ : GName) :
    (r₁ * r₂).rmutexHandle γ = r₁.rmutexHandle γ * r₂.rmutexHandle γ := by
  change r₁.rmutexHandle γ * r₂.rmutexHandle γ = r₁.rmutexHandle γ * r₂.rmutexHandle γ; rfl

/-- Recursive mutex state component of a resource composition. -/
@[simp]
theorem Resource.rmutexState_mul (r₁ r₂ : Resource) (γ : GName) :
    (r₁ * r₂).rmutexState γ = r₁.rmutexState γ * r₂.rmutexState γ := by
  change r₁.rmutexState γ * r₂.rmutexState γ = r₁.rmutexState γ * r₂.rmutexState γ; rfl

/-- Non-recursive mutex handle component of a resource composition. -/
@[simp]
theorem Resource.mutexHandle_mul (r₁ r₂ : Resource) (γ : GName) :
    (r₁ * r₂).mutexHandle γ = r₁.mutexHandle γ * r₂.mutexHandle γ := by
  change r₁.mutexHandle γ * r₂.mutexHandle γ = r₁.mutexHandle γ * r₂.mutexHandle γ; rfl

/-- Non-recursive mutex state component of a resource composition. -/
@[simp]
theorem Resource.mutexState_mul (r₁ r₂ : Resource) (γ : GName) :
    (r₁ * r₂).mutexState γ = r₁.mutexState γ * r₂.mutexState γ := by
  change r₁.mutexState γ * r₂.mutexState γ = r₁.mutexState γ * r₂.mutexState γ; rfl

/-- The set of ghost names on which a `Resource` carries non-trivial ghost ownership. -/
def Resource.ghostSupport (r : Resource) : Set GName :=
  {γ | r.rmutexHandle γ ≠ 1 ∨ r.rmutexState γ ≠ 1 ∨
       r.mutexHandle γ ≠ 1 ∨ r.mutexState γ ≠ 1}

/-- Validity of a `Resource`: every component is pointwise valid and the ghost support is finite. -/
def Resource.Valid (r : Resource) : Prop :=
  (∀ ℓ, URA.Valid (r.heap ℓ)) ∧
  (∀ γ, URA.Valid (r.rmutexHandle γ)) ∧
  (∀ γ, URA.Valid (r.rmutexState γ)) ∧
  (∀ γ, URA.Valid (r.mutexHandle γ)) ∧
  (∀ γ, URA.Valid (r.mutexState γ)) ∧
  r.ghostSupport.Finite

/-- Ghost support of a composition contains the ghost support of its left factor. -/
theorem Resource.ghostSupport_subset_mul_left (r₁ r₂ : Resource) :
    r₁.ghostSupport ⊆ (r₁ * r₂).ghostSupport := by
  intro γ hγ
  by_contra hnot
  simp only [Resource.ghostSupport, Set.mem_ofPred_eq, not_or, not_not,
    Resource.rmutexHandle_mul, Resource.rmutexState_mul,
    Resource.mutexHandle_mul, Resource.mutexState_mul, FracAgree.one_eq_empty] at hnot
  rcases hnot with ⟨h1, h2, h3, h4⟩
  have e1 : r₁.rmutexHandle γ = 1 := FracAgree.eq_empty_of_mul_eq_empty h1
  have e2 : r₁.rmutexState γ = 1 := RMutexStateRA.eq_one_of_mul_eq_one h2
  have e3 : r₁.mutexHandle γ = 1 := FracAgree.eq_empty_of_mul_eq_empty h3
  have e4 : r₁.mutexState γ = 1 := MutexTokenRA.eq_one_of_mul_eq_one h4
  simp only [Resource.ghostSupport, Set.mem_ofPred_eq, e1, e2, e3, e4, ne_eq, not_true_eq_false,
    or_self] at hγ

instance : URA Resource where
  Valid := Resource.Valid
  valid_one := by
    refine ⟨fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one,
      fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one, ?_⟩
    have hempty : (1 : Resource).ghostSupport = ∅ := by
      ext γ
      simp only [Resource.ghostSupport, Set.mem_ofPred_eq, Resource.rmutexHandle_one,
        Resource.rmutexState_one, Resource.mutexHandle_one, Resource.mutexState_one,
        FracAgree.one_eq_empty, ne_eq, not_true_eq_false, or_self, Set.mem_empty_iff_false]
    rw [hempty]
    exact Set.finite_empty
  valid_of_mul_left {x y} h := by
    rcases h with ⟨hh, hrh, hrs, hmh, hms, hfin⟩
    exact ⟨fun ℓ ↦ URA.valid_of_mul_left (hh ℓ),
      fun γ ↦ URA.valid_of_mul_left (hrh γ),
      fun γ ↦ URA.valid_of_mul_left (hrs γ),
      fun γ ↦ URA.valid_of_mul_left (hmh γ),
      fun γ ↦ URA.valid_of_mul_left (hms γ),
      hfin.subset (Resource.ghostSupport_subset_mul_left x y)⟩

/-- Characterization of `URA.Valid` on `Resource`. -/
theorem Resource.valid_iff (r : Resource) : URA.Valid r ↔ Resource.Valid r :=
  Iff.rfl

/-- Pointwise heap validity extracted from `URA.Valid r`. -/
theorem Resource.valid_heap {r : Resource} (h : URA.Valid r) (ℓ : Loc) :
    URA.Valid (r.heap ℓ) :=
  h.1 ℓ

/-- Pointwise recursive-mutex handle validity extracted from `URA.Valid r`. -/
theorem Resource.valid_rmutexHandle {r : Resource} (h : URA.Valid r) (γ : GName) :
    URA.Valid (r.rmutexHandle γ) :=
  h.2.1 γ

/-- Pointwise recursive-mutex state validity extracted from `URA.Valid r`. -/
theorem Resource.valid_rmutexState {r : Resource} (h : URA.Valid r) (γ : GName) :
    URA.Valid (r.rmutexState γ) :=
  h.2.2.1 γ

/-- Pointwise non-recursive mutex handle validity extracted from `URA.Valid r`. -/
theorem Resource.valid_mutexHandle {r : Resource} (h : URA.Valid r) (γ : GName) :
    URA.Valid (r.mutexHandle γ) :=
  h.2.2.2.1 γ

/-- Pointwise non-recursive mutex state validity extracted from `URA.Valid r`. -/
theorem Resource.valid_mutexState {r : Resource} (h : URA.Valid r) (γ : GName) :
    URA.Valid (r.mutexState γ) :=
  h.2.2.2.2.1 γ

/-- Given a finite set of active invariant names and a valid resource, there exists a fresh ghost
    name outside both the active set and the resource's ghost support. -/
theorem Resource.exists_fresh_gname (active : Set GName) (hact : active.Finite)
    (r : Resource) (hr : URA.Valid r) :
    ∃ γ : GName, γ ∉ active ∧
      r.rmutexHandle γ = 1 ∧ r.rmutexState γ = 1 ∧
      r.mutexHandle γ = 1 ∧ r.mutexState γ = 1 := by
  have hfin : (active ∪ r.ghostSupport).Finite := hact.union hr.2.2.2.2.2
  obtain ⟨γ, hγ⟩ := hfin.exists_notMem
  rw [Set.mem_union, not_or] at hγ
  have hnot := hγ.2
  simp only [Resource.ghostSupport, Set.mem_ofPred_eq, not_or, not_not] at hnot
  exact ⟨γ, hγ.1, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩

/-- Singleton heap resource `ℓ ↦{q} v`. -/
def Resource.singletonHeap (ℓ : Loc) (q : PosRat) (v : Val) : Resource :=
  { (1 : Resource) with heap := fun ℓ' ↦ if ℓ' = ℓ then .elem q v else .empty }

/-- Singleton recursive-mutex fractional handle resource at `γ` for location `ℓ`. -/
def Resource.singletonRMutexHandle (γ : GName) (q : PosRat) (ℓ : Loc) : Resource :=
  { (1 : Resource) with rmutexHandle := fun γ' ↦ if γ' = γ then .elem q ℓ else .empty }

/-- Singleton recursive-mutex state resource at `γ`. -/
def Resource.singletonRMutexState (γ : GName) (s : RMutexStateRA) : Resource :=
  { (1 : Resource) with rmutexState := fun γ' ↦ if γ' = γ then s else 1 }

/-- Singleton non-recursive mutex fractional handle resource at `γ` for location `ℓ`. -/
def Resource.singletonMutexHandle (γ : GName) (q : PosRat) (ℓ : Loc) : Resource :=
  { (1 : Resource) with mutexHandle := fun γ' ↦ if γ' = γ then .elem q ℓ else .empty }

/-- Singleton non-recursive mutex token resource at `γ`. -/
def Resource.singletonMutexState (γ : GName) (s : MutexTokenRA) : Resource :=
  { (1 : Resource) with mutexState := fun γ' ↦ if γ' = γ then s else 1 }

/-- Heap lookup on `singletonHeap`. -/
@[simp]
theorem Resource.heap_singletonHeap (ℓ ℓ' : Loc) (q : PosRat) (v : Val) :
    (Resource.singletonHeap ℓ q v).heap ℓ' = if ℓ' = ℓ then .elem q v else .empty := by
  simp [Resource.singletonHeap]

/-- Recursive-mutex handle lookup on `singletonRMutexHandle`. -/
@[simp]
theorem Resource.rmutexHandle_singletonRMutexHandle (γ γ' : GName) (q : PosRat) (ℓ : Loc) :
    (Resource.singletonRMutexHandle γ q ℓ).rmutexHandle γ' =
      if γ' = γ then .elem q ℓ else .empty := by
  simp [Resource.singletonRMutexHandle]

/-- Recursive-mutex state lookup on `singletonRMutexState`. -/
@[simp]
theorem Resource.rmutexState_singletonRMutexState (γ γ' : GName) (s : RMutexStateRA) :
    (Resource.singletonRMutexState γ s).rmutexState γ' = if γ' = γ then s else 1 := by
  simp [Resource.singletonRMutexState]

/-- Non-recursive mutex handle lookup on `singletonMutexHandle`. -/
@[simp]
theorem Resource.mutexHandle_singletonMutexHandle (γ γ' : GName) (q : PosRat) (ℓ : Loc) :
    (Resource.singletonMutexHandle γ q ℓ).mutexHandle γ' =
      if γ' = γ then .elem q ℓ else .empty := by
  simp [Resource.singletonMutexHandle]

/-- Non-recursive mutex state lookup on `singletonMutexState`. -/
@[simp]
theorem Resource.mutexState_singletonMutexState (γ γ' : GName) (s : MutexTokenRA) :
    (Resource.singletonMutexState γ s).mutexState γ' = if γ' = γ then s else 1 := by
  simp [Resource.singletonMutexState]

/-- Ghost components of `singletonHeap` are trivial. -/
theorem Resource.singletonHeap_ghost (ℓ : Loc) (q : PosRat) (v : Val) (γ : GName) :
    (Resource.singletonHeap ℓ q v).rmutexHandle γ = .empty ∧
    (Resource.singletonHeap ℓ q v).rmutexState γ = 1 ∧
    (Resource.singletonHeap ℓ q v).mutexHandle γ = .empty ∧
    (Resource.singletonHeap ℓ q v).mutexState γ = 1 := by
  simp [Resource.singletonHeap]

/-- Heap component of `singletonRMutexHandle` is empty. -/
@[simp]
theorem Resource.heap_singletonRMutexHandle (γ : GName) (q : PosRat) (ℓ ℓ' : Loc) :
    (Resource.singletonRMutexHandle γ q ℓ).heap ℓ' = .empty := by
  simp [Resource.singletonRMutexHandle]

/-- Heap component of `singletonRMutexState` is empty. -/
@[simp]
theorem Resource.heap_singletonRMutexState (γ : GName) (s : RMutexStateRA) (ℓ : Loc) :
    (Resource.singletonRMutexState γ s).heap ℓ = .empty := by
  simp [Resource.singletonRMutexState]

/-- Heap component of `singletonMutexHandle` is empty. -/
@[simp]
theorem Resource.heap_singletonMutexHandle (γ : GName) (q : PosRat) (ℓ ℓ' : Loc) :
    (Resource.singletonMutexHandle γ q ℓ).heap ℓ' = .empty := by
  simp [Resource.singletonMutexHandle]

/-- Heap component of `singletonMutexState` is empty. -/
@[simp]
theorem Resource.heap_singletonMutexState (γ : GName) (s : MutexTokenRA) (ℓ : Loc) :
    (Resource.singletonMutexState γ s).heap ℓ = .empty := by
  simp [Resource.singletonMutexState]

/-- Splitting a singleton heap resource along a sum of fractions. -/
theorem Resource.singletonHeap_add (ℓ : Loc) (q₁ q₂ : PosRat) (v : Val) :
    Resource.singletonHeap ℓ (q₁ + q₂) v =
      Resource.singletonHeap ℓ q₁ v * Resource.singletonHeap ℓ q₂ v := by
  refine Resource.ext ?_ ?_ ?_ ?_ ?_ <;> funext x
  · simp only [Resource.heap_mul, Resource.heap_singletonHeap]
    by_cases h : x = ℓ
    · subst h; simp only [↓reduceIte, FracAgree.elem_add]
    · simp only [h, ↓reduceIte, FracAgree.empty_mul]
  · exact (one_mul (1 : FracAgree Loc)).symm
  · exact (one_mul (1 : RMutexStateRA)).symm
  · exact (one_mul (1 : FracAgree Loc)).symm
  · exact (one_mul (1 : MutexTokenRA)).symm

/-- Splitting a singleton recursive-mutex handle resource along a sum of fractions. -/
theorem Resource.singletonRMutexHandle_add (γ : GName) (q₁ q₂ : PosRat) (ℓ : Loc) :
    Resource.singletonRMutexHandle γ (q₁ + q₂) ℓ =
      Resource.singletonRMutexHandle γ q₁ ℓ * Resource.singletonRMutexHandle γ q₂ ℓ := by
  refine Resource.ext ?_ ?_ ?_ ?_ ?_ <;> funext x
  · exact (one_mul (1 : FracAgree Val)).symm
  · simp only [Resource.rmutexHandle_mul, Resource.rmutexHandle_singletonRMutexHandle]
    by_cases h : x = γ
    · subst h; simp only [↓reduceIte, FracAgree.elem_add]
    · simp only [h, ↓reduceIte, FracAgree.empty_mul]
  · exact (one_mul (1 : RMutexStateRA)).symm
  · exact (one_mul (1 : FracAgree Loc)).symm
  · exact (one_mul (1 : MutexTokenRA)).symm

/-- Splitting a singleton non-recursive mutex handle resource along a sum of fractions. -/
theorem Resource.singletonMutexHandle_add (γ : GName) (q₁ q₂ : PosRat) (ℓ : Loc) :
    Resource.singletonMutexHandle γ (q₁ + q₂) ℓ =
      Resource.singletonMutexHandle γ q₁ ℓ * Resource.singletonMutexHandle γ q₂ ℓ := by
  refine Resource.ext ?_ ?_ ?_ ?_ ?_ <;> funext x
  · exact (one_mul (1 : FracAgree Val)).symm
  · exact (one_mul (1 : FracAgree Loc)).symm
  · exact (one_mul (1 : RMutexStateRA)).symm
  · simp only [Resource.mutexHandle_mul, Resource.mutexHandle_singletonMutexHandle]
    by_cases h : x = γ
    · subst h; simp only [↓reduceIte, FracAgree.elem_add]
    · simp only [h, ↓reduceIte, FracAgree.empty_mul]
  · exact (one_mul (1 : MutexTokenRA)).symm

/-- Multiplying two singleton recursive-mutex state resources at the same ghost name `γ`. -/
theorem Resource.singletonRMutexState_mul (γ : GName) (s₁ s₂ : RMutexStateRA) :
    Resource.singletonRMutexState γ (s₁ * s₂) =
      Resource.singletonRMutexState γ s₁ * Resource.singletonRMutexState γ s₂ := by
  refine Resource.ext ?_ ?_ ?_ ?_ ?_ <;> funext x
  · exact (one_mul (1 : FracAgree Val)).symm
  · exact (one_mul (1 : FracAgree Loc)).symm
  · simp only [Resource.rmutexState_mul, Resource.rmutexState_singletonRMutexState]
    by_cases h : x = γ
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte, one_mul]
  · exact (one_mul (1 : FracAgree Loc)).symm
  · exact (one_mul (1 : MutexTokenRA)).symm

/-- Multiplying two singleton non-recursive mutex state resources at the same ghost name `γ`. -/
theorem Resource.singletonMutexState_mul (γ : GName) (s₁ s₂ : MutexTokenRA) :
    Resource.singletonMutexState γ (s₁ * s₂) =
      Resource.singletonMutexState γ s₁ * Resource.singletonMutexState γ s₂ := by
  refine Resource.ext ?_ ?_ ?_ ?_ ?_ <;> funext x
  · exact (one_mul (1 : FracAgree Val)).symm
  · exact (one_mul (1 : FracAgree Loc)).symm
  · exact (one_mul (1 : RMutexStateRA)).symm
  · exact (one_mul (1 : FracAgree Loc)).symm
  · simp only [Resource.mutexState_mul, Resource.mutexState_singletonMutexState]
    by_cases h : x = γ
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte, one_mul]

/-- Lifting a frame-preserving update on `RMutexStateRA` to `Resource` at ghost name `γ`. -/
theorem Resource.fpu_rmutexState (γ : GName) {s₁ s₂ : RMutexStateRA}
    (h : FramePreservingUpdate s₁ s₂) :
    FramePreservingUpdate (Resource.singletonRMutexState γ s₁)
      (Resource.singletonRMutexState γ s₂) := by
  refine FramePreservingUpdate.mk fun z hz ↦ ?_
  rcases hz with ⟨hh, hrh, hrs, hmh, hms, hfin⟩
  refine ⟨hh, hrh, ?_, hmh, hms, ?_⟩
  · intro γ'
    by_cases hγ : γ' = γ
    · subst hγ
      have hzγ := hrs γ'
      simp only [Resource.rmutexState_mul, Resource.singletonRMutexState, ↓reduceIte] at hzγ ⊢
      exact h.apply hzγ
    · have hzγ := hrs γ'
      simp only [Resource.rmutexState_mul, Resource.singletonRMutexState, hγ, ↓reduceIte] at hzγ ⊢
      exact hzγ
  · refine (hfin.union (Set.finite_singleton γ)).subset ?_
    intro γ' hγ'
    by_cases heq : γ' = γ
    · exact Or.inr heq
    · left
      simp only [Resource.ghostSupport, Set.mem_ofPred_eq, Resource.rmutexHandle_mul,
        Resource.rmutexState_mul, Resource.mutexHandle_mul, Resource.mutexState_mul,
        Resource.singletonRMutexState, heq, ↓reduceIte] at hγ' ⊢
      exact hγ'

/-- Lifting a frame-preserving update on `MutexTokenRA` to `Resource` at ghost name `γ`. -/
theorem Resource.fpu_mutexState (γ : GName) {s₁ s₂ : MutexTokenRA}
    (h : FramePreservingUpdate s₁ s₂) :
    FramePreservingUpdate (Resource.singletonMutexState γ s₁)
      (Resource.singletonMutexState γ s₂) := by
  refine FramePreservingUpdate.mk fun z hz ↦ ?_
  rcases hz with ⟨hh, hrh, hrs, hmh, hms, hfin⟩
  refine ⟨hh, hrh, hrs, hmh, ?_, ?_⟩
  · intro γ'
    by_cases hγ : γ' = γ
    · subst hγ
      have hzγ := hms γ'
      simp only [Resource.mutexState_mul, Resource.singletonMutexState, ↓reduceIte] at hzγ ⊢
      exact h.apply hzγ
    · have hzγ := hms γ'
      simp only [Resource.mutexState_mul, Resource.singletonMutexState, hγ, ↓reduceIte] at hzγ ⊢
      exact hzγ
  · refine (hfin.union (Set.finite_singleton γ)).subset ?_
    intro γ' hγ'
    by_cases heq : γ' = γ
    · exact Or.inr heq
    · left
      simp only [Resource.ghostSupport, Set.mem_ofPred_eq, Resource.rmutexHandle_mul,
        Resource.rmutexState_mul, Resource.mutexHandle_mul, Resource.mutexState_mul,
        Resource.singletonMutexState, heq, ↓reduceIte] at hγ' ⊢
      exact hγ'

/-- Updating a full-permission singleton heap cell preserves resource validity. -/
theorem Resource.fpu_heap (ℓ : Loc) (v v' : Val) :
    FramePreservingUpdate (Resource.singletonHeap ℓ 1 v) (Resource.singletonHeap ℓ 1 v') := by
  refine FramePreservingUpdate.mk fun z hz ↦ ?_
  rcases hz with ⟨hh, hrh, hrs, hmh, hms, hfin⟩
  refine ⟨?_, hrh, hrs, hmh, hms, hfin⟩
  intro ℓ'
  by_cases hℓ : ℓ' = ℓ
  · subst hℓ
    have hzℓ := hh ℓ'
    simp only [Resource.heap_mul, Resource.singletonHeap, ↓reduceIte] at hzℓ ⊢
    exact (FracAgree.fpu_update v v').apply hzℓ
  · have hzℓ := hh ℓ'
    simp only [Resource.heap_mul, Resource.singletonHeap, hℓ, ↓reduceIte] at hzℓ ⊢
    exact hzℓ

/-- Validity of a singleton heap cell with permission `q ≤ 1`. -/
theorem Resource.valid_singletonHeap (ℓ : Loc) (q : PosRat) (v : Val) (hq : q.val ≤ 1) :
    URA.Valid (Resource.singletonHeap ℓ q v) := by
  refine ⟨?_, fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one,
    fun _ ↦ URA.valid_one, ?_⟩
  · intro ℓ'
    by_cases h : ℓ' = ℓ
    · subst h; simp only [Resource.singletonHeap, ↓reduceIte]
      exact FracAgree.ura_valid_elem_iff.mpr hq
    · simp only [Resource.singletonHeap, h, ↓reduceIte]; exact URA.valid_one
  · have hempty : (Resource.singletonHeap ℓ q v).ghostSupport = ∅ := by
      ext γ
      simp only [Resource.ghostSupport, Resource.singletonHeap, Set.mem_ofPred_eq,
        Resource.rmutexHandle_one, Resource.rmutexState_one, Resource.mutexHandle_one,
        Resource.mutexState_one, FracAgree.one_eq_empty, ne_eq, not_true_eq_false, or_self,
        Set.mem_empty_iff_false]
    rw [hempty]
    exact Set.finite_empty

/-- Validity of a singleton recursive-mutex handle with permission `q ≤ 1`. -/
theorem Resource.valid_singletonRMutexHandle (γ : GName) (q : PosRat) (ℓ : Loc)
    (hq : q.val ≤ 1) : URA.Valid (Resource.singletonRMutexHandle γ q ℓ) := by
  refine ⟨fun _ ↦ URA.valid_one, ?_, fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one,
    fun _ ↦ URA.valid_one, ?_⟩
  · intro γ'
    by_cases h : γ' = γ
    · subst h; simp only [Resource.singletonRMutexHandle, ↓reduceIte]
      exact FracAgree.ura_valid_elem_iff.mpr hq
    · simp only [Resource.singletonRMutexHandle, h, ↓reduceIte]; exact URA.valid_one
  · refine (Set.finite_singleton γ).subset ?_
    intro γ' hγ'
    by_contra hne
    simp only [Resource.ghostSupport, Resource.singletonRMutexHandle, Set.mem_ofPred_eq,
      Set.mem_singleton_iff] at hγ' hne
    simp only [hne, ↓reduceIte, Resource.rmutexState_one, Resource.mutexHandle_one,
      Resource.mutexState_one, FracAgree.one_eq_empty, ne_eq, not_true_eq_false, or_self] at hγ'

/-- Validity of a singleton recursive-mutex state resource when the local state is valid. -/
theorem Resource.valid_singletonRMutexState (γ : GName) {s : RMutexStateRA} (hs : URA.Valid s) :
    URA.Valid (Resource.singletonRMutexState γ s) := by
  refine ⟨fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one, ?_, fun _ ↦ URA.valid_one,
    fun _ ↦ URA.valid_one, ?_⟩
  · intro γ'
    by_cases h : γ' = γ
    · subst h; simp only [Resource.singletonRMutexState, ↓reduceIte]; exact hs
    · simp only [Resource.singletonRMutexState, h, ↓reduceIte]; exact URA.valid_one
  · refine (Set.finite_singleton γ).subset ?_
    intro γ' hγ'
    by_contra hne
    simp only [Resource.ghostSupport, Resource.singletonRMutexState, Set.mem_ofPred_eq,
      Set.mem_singleton_iff] at hγ' hne
    simp only [hne, ↓reduceIte, Resource.rmutexHandle_one, Resource.mutexHandle_one,
      Resource.mutexState_one, FracAgree.one_eq_empty, ne_eq, not_true_eq_false, or_self] at hγ'

/-- Validity of a singleton non-recursive mutex handle with permission `q ≤ 1`. -/
theorem Resource.valid_singletonMutexHandle (γ : GName) (q : PosRat) (ℓ : Loc)
    (hq : q.val ≤ 1) : URA.Valid (Resource.singletonMutexHandle γ q ℓ) := by
  refine ⟨fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one, ?_,
    fun _ ↦ URA.valid_one, ?_⟩
  · intro γ'
    by_cases h : γ' = γ
    · subst h; simp only [Resource.singletonMutexHandle, ↓reduceIte]
      exact FracAgree.ura_valid_elem_iff.mpr hq
    · simp only [Resource.singletonMutexHandle, h, ↓reduceIte]; exact URA.valid_one
  · refine (Set.finite_singleton γ).subset ?_
    intro γ' hγ'
    by_contra hne
    simp only [Resource.ghostSupport, Resource.singletonMutexHandle, Set.mem_ofPred_eq,
      Set.mem_singleton_iff] at hγ' hne
    simp only [hne, ↓reduceIte, Resource.rmutexHandle_one, Resource.rmutexState_one,
      Resource.mutexState_one, FracAgree.one_eq_empty, ne_eq, not_true_eq_false, or_self] at hγ'

/-- Validity of a singleton non-recursive mutex state resource when the local state is valid. -/
theorem Resource.valid_singletonMutexState (γ : GName) {s : MutexTokenRA} (hs : URA.Valid s) :
    URA.Valid (Resource.singletonMutexState γ s) := by
  refine ⟨fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one, fun _ ↦ URA.valid_one,
    fun _ ↦ URA.valid_one, ?_, ?_⟩
  · intro γ'
    by_cases h : γ' = γ
    · subst h; simp only [Resource.singletonMutexState, ↓reduceIte]; exact hs
    · simp only [Resource.singletonMutexState, h, ↓reduceIte]; exact URA.valid_one
  · refine (Set.finite_singleton γ).subset ?_
    intro γ' hγ'
    by_contra hne
    simp only [Resource.ghostSupport, Resource.singletonMutexState, Set.mem_ofPred_eq,
      Set.mem_singleton_iff] at hγ' hne
    simp only [hne, ↓reduceIte, Resource.rmutexHandle_one, Resource.rmutexState_one,
      Resource.mutexHandle_one, FracAgree.one_eq_empty, ne_eq, not_true_eq_false, or_self] at hγ'

/-- Allocating a fresh recursive mutex ghost resource at `γ` outside the ghost support of `z`
    preserves validity. -/
theorem Resource.valid_alloc_rmutex_fresh {γ : GName} {ℓ : Loc} {z : Resource}
    (hz : URA.Valid z) (h1 : z.rmutexHandle γ = 1) (h2 : z.rmutexState γ = 1) :
    URA.Valid ((Resource.singletonRMutexHandle γ 1 ℓ *
      Resource.singletonRMutexState γ (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags)) *
      z) := by
  rcases hz with ⟨hh, hrh, hrs, hmh, hms, hfin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ'
    have := hh ℓ'
    simpa [Resource.heap_mul, Resource.heap_singletonRMutexHandle,
      Resource.heap_singletonRMutexState, FracAgree.empty_mul] using this
  · intro γ'
    by_cases hγ : γ' = γ
    · subst hγ
      simp only [Resource.rmutexHandle_mul, Resource.rmutexHandle_singletonRMutexHandle,
        ↓reduceIte, h1, mul_one]
      have : (Resource.singletonRMutexState γ'
          (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags)).rmutexHandle γ' = 1 := rfl
      rw [this, mul_one]
      exact FracAgree.ura_valid_elem_iff.mpr PosRat.val_one.le
    · have := hrh γ'
      simpa [Resource.rmutexHandle_mul, Resource.singletonRMutexHandle,
        Resource.singletonRMutexState, hγ, FracAgree.empty_mul] using this
  · intro γ'
    by_cases hγ : γ' = γ
    · subst hγ
      simp only [Resource.rmutexState_mul, Resource.rmutexState_singletonRMutexState,
        ↓reduceIte, h2, mul_one]
      have : (Resource.singletonRMutexHandle γ' 1 ℓ).rmutexState γ' = 1 := rfl
      rw [this, one_mul]
      exact RMutexStateRA.valid_init
    · have := hrs γ'
      simpa [Resource.rmutexState_mul, Resource.singletonRMutexHandle,
        Resource.singletonRMutexState, hγ] using this
  · intro γ'
    have := hmh γ'
    simpa [Resource.mutexHandle_mul, Resource.singletonRMutexHandle,
      Resource.singletonRMutexState, FracAgree.empty_mul] using this
  · intro γ'
    have := hms γ'
    simpa [Resource.mutexState_mul, Resource.singletonRMutexHandle,
      Resource.singletonRMutexState] using this
  · refine (hfin.union (Set.finite_singleton γ)).subset ?_
    intro γ' hγ'
    by_cases heq : γ' = γ
    · exact Or.inr heq
    · left
      simp only [Resource.ghostSupport, Set.mem_ofPred_eq, Resource.rmutexHandle_mul,
        Resource.rmutexState_mul, Resource.mutexHandle_mul, Resource.mutexState_mul,
        Resource.singletonRMutexHandle, Resource.singletonRMutexState, heq, ↓reduceIte,
        Resource.rmutexHandle_one, Resource.rmutexState_one, Resource.mutexHandle_one,
        Resource.mutexState_one, FracAgree.one_eq_empty, FracAgree.empty_mul, one_mul] at hγ' ⊢
      exact hγ'

/-- Allocating a fresh non-recursive mutex ghost resource at `γ` outside the ghost support of `z`
    preserves validity. -/
theorem Resource.valid_alloc_mutex_fresh {γ : GName} {ℓ : Loc} {z : Resource}
    (hz : URA.Valid z) (h1 : z.mutexHandle γ = 1) (h2 : z.mutexState γ = 1) :
    URA.Valid ((Resource.singletonMutexHandle γ 1 ℓ *
      Resource.singletonMutexState γ (MutexTokenRA.auth false)) * z) := by
  rcases hz with ⟨hh, hrh, hrs, hmh, hms, hfin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ'
    have := hh ℓ'
    simpa [Resource.heap_mul, Resource.heap_singletonMutexHandle,
      Resource.heap_singletonMutexState, FracAgree.empty_mul] using this
  · intro γ'
    have := hrh γ'
    simpa [Resource.rmutexHandle_mul, Resource.singletonMutexHandle,
      Resource.singletonMutexState, FracAgree.empty_mul] using this
  · intro γ'
    have := hrs γ'
    simpa [Resource.rmutexState_mul, Resource.singletonMutexHandle,
      Resource.singletonMutexState] using this
  · intro γ'
    by_cases hγ : γ' = γ
    · subst hγ
      simp only [Resource.mutexHandle_mul, Resource.mutexHandle_singletonMutexHandle,
        ↓reduceIte, h1, mul_one]
      have : (Resource.singletonMutexState γ' (MutexTokenRA.auth false)).mutexHandle γ' = 1 := rfl
      rw [this, mul_one]
      exact FracAgree.ura_valid_elem_iff.mpr PosRat.val_one.le
    · have := hmh γ'
      simpa [Resource.mutexHandle_mul, Resource.singletonMutexHandle,
        Resource.singletonMutexState, hγ, FracAgree.empty_mul] using this
  · intro γ'
    by_cases hγ : γ' = γ
    · subst hγ
      simp only [Resource.mutexState_mul, Resource.mutexState_singletonMutexState,
        ↓reduceIte, h2, mul_one]
      have : (Resource.singletonMutexHandle γ' 1 ℓ).mutexState γ' = 1 := rfl
      rw [this, one_mul]
      exact MutexTokenRA.valid_auth false
    · have := hms γ'
      simpa [Resource.mutexState_mul, Resource.singletonMutexHandle,
        Resource.singletonMutexState, hγ] using this
  · refine (hfin.union (Set.finite_singleton γ)).subset ?_
    intro γ' hγ'
    by_cases heq : γ' = γ
    · exact Or.inr heq
    · left
      simp only [Resource.ghostSupport, Set.mem_ofPred_eq, Resource.rmutexHandle_mul,
        Resource.rmutexState_mul, Resource.mutexHandle_mul, Resource.mutexState_mul,
        Resource.singletonMutexHandle, Resource.singletonMutexState, heq, ↓reduceIte,
        Resource.rmutexHandle_one, Resource.rmutexState_one, Resource.mutexHandle_one,
        Resource.mutexState_one, FracAgree.one_eq_empty, FracAgree.empty_mul, one_mul] at hγ' ⊢
      exact hγ'

/-- Allocating a fresh heap cell at `ℓ` where `z.heap ℓ = .empty` preserves resource validity. -/
theorem Resource.valid_alloc_heap_fresh {ℓ : Loc} {v : Val} {z : Resource}
    (hv : URA.Valid z) (hzℓ : z.heap ℓ = .empty) :
    URA.Valid (Resource.singletonHeap ℓ 1 v * z) := by
  rcases hv with ⟨hh, hrh, hrs, hmh, hms, hfin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ'
    by_cases h1 : ℓ' = ℓ
    · subst h1
      simp only [Resource.heap_mul, Resource.heap_singletonHeap, ↓reduceIte, hzℓ,
        FracAgree.mul_empty]
      exact FracAgree.ura_valid_elem_iff.mpr PosRat.val_one.le
    · simpa [Resource.heap_mul, Resource.heap_singletonHeap, h1, FracAgree.empty_mul] using
        hh ℓ'
  · intro γ; simpa [Resource.rmutexHandle_mul, Resource.singletonHeap, FracAgree.empty_mul]
      using hrh γ
  · intro γ; simpa [Resource.rmutexState_mul, Resource.singletonHeap] using hrs γ
  · intro γ; simpa [Resource.mutexHandle_mul, Resource.singletonHeap, FracAgree.empty_mul]
      using hmh γ
  · intro γ; simpa [Resource.mutexState_mul, Resource.singletonHeap] using hms γ
  · refine hfin.subset ?_
    intro γ hγ
    simpa [Resource.ghostSupport, Set.mem_ofPred_eq, Resource.rmutexHandle_mul,
      Resource.rmutexState_mul, Resource.mutexHandle_mul, Resource.mutexState_mul,
      Resource.singletonHeap, FracAgree.one_eq_empty, FracAgree.empty_mul, one_mul] using hγ

end Papers.arxiv_2601_22557
