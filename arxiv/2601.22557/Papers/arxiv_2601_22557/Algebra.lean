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

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Discrete Unital Resource Algebras for Recursive Mutexes

This module defines the discrete unital resource algebras (URAs) used to model fractional
permissions, non-recursive mutexes, and recursive mutexes in `arXiv:2601.22557`
("Recursive Mutexes in Separation Logic").

## Main definitions

* `Loc`, `ThreadId`, `GName`, `Val`: Core runtime identifiers and values.
* `URA`, `FramePreservingUpdate`: Discrete unital resource algebra interface.
* `PosRat`, `FracAgree`: Fractional-permission agreement URA.
* `MutexTokenRA`: Ghost URA for standard non-recursive mutexes (Section 2).
* `ThreadTok`, `AuthOpt`, `RMutexStateRA`: Ghost URA for recursive mutexes tracking authoritative
  `(owner, depth)` and per-thread exclusive reentrancy counts (Section 2).

## Main results

* `RMutexStateRA.valid_frag_exclusive` and `RMutexStateRA.valid_frag_mutex`: Algebraic core of
  per-thread uniqueness and mutual exclusion for recursive mutexes.
* `RMutexStateRA.fpu_acquire_zero`, `RMutexStateRA.fpu_acquire_pos`,
  `RMutexStateRA.fpu_release_one`, `RMutexStateRA.fpu_release_succ`: Frame-preserving ghost
  updates for all four recursive mutex acquire/release transitions.
-/

public section

namespace Papers.arxiv_2601_22557

/-- Memory locations represented as natural numbers. -/
public abbrev Loc : Type := ℕ

/-- Thread identifiers represented as natural numbers. -/
public abbrev ThreadId : Type := ℕ

/-- Ghost-state / invariant names represented as natural numbers. -/
public abbrev GName : Type := ℕ

/-- Runtime values of the concurrent heap language. -/
inductive Val : Type where
  /-- The unit value. -/
  | unit
  /-- An integer value (used e.g. for `balance_a`, `balance_b`). -/
  | int (z : ℤ)
  /-- A Boolean value (used for CAS results and non-recursive mutexes). -/
  | bool (b : Bool)
  /-- A heap location value. -/
  | loc (ℓ : Loc)
  /-- A thread identifier value. -/
  | tid (t : ThreadId)
  /-- Runtime state of a recursive mutex: `none` when unlocked, `some (t, k)` when locked
      by thread `t` with reentrancy count `k + 1`. -/
  | rmutex (state : Option (ThreadId × ℕ))
  deriving DecidableEq

/-- A discrete unital resource algebra (URA): a validity predicate over a commutative monoid
    that holds at `1` and is downward closed under composition. -/
class URA (M : Type*) [CommMonoid M] where
  /-- Resource validity predicate. -/
  Valid : M → Prop
  /-- The unit resource is valid. -/
  valid_one : Valid 1
  /-- Validity is downward closed under resource composition. -/
  valid_of_mul_left : ∀ {x y : M}, Valid (x * y) → Valid x

/-- Downward closure on the right factor of a URA composition. -/
theorem URA.valid_of_mul_right {M : Type*} [CommMonoid M] [URA M] {x y : M}
    (h : URA.Valid (x * y)) : URA.Valid y :=
  URA.valid_of_mul_left (mul_comm x y ▸ h)

/-- A frame-preserving update `x ~~> y` preserves validity under every compatible frame. -/
def FramePreservingUpdate {M : Type*} [CommMonoid M] [URA M] (x y : M) : Prop :=
  ∀ z : M, URA.Valid (x * z) → URA.Valid (y * z)

/-- Introduction principle for `FramePreservingUpdate`. -/
theorem FramePreservingUpdate.mk {M : Type*} [CommMonoid M] [URA M] {x y : M}
    (h : ∀ z : M, URA.Valid (x * z) → URA.Valid (y * z)) :
    FramePreservingUpdate x y :=
  h

/-- Elimination principle for `FramePreservingUpdate`. -/
theorem FramePreservingUpdate.apply {M : Type*} [CommMonoid M] [URA M] {x y : M}
    (h : FramePreservingUpdate x y) {z : M} (hz : URA.Valid (x * z)) :
    URA.Valid (y * z) :=
  h z hz

/-- Reflexivity of frame-preserving updates. -/
theorem FramePreservingUpdate.refl {M : Type*} [CommMonoid M] [URA M] (x : M) :
    FramePreservingUpdate x x :=
  fun _ h ↦ h

/-- Transitivity of frame-preserving updates. -/
theorem FramePreservingUpdate.trans {M : Type*} [CommMonoid M] [URA M] {x y z : M}
    (h₁ : FramePreservingUpdate x y) (h₂ : FramePreservingUpdate y z) :
    FramePreservingUpdate x z :=
  fun f hf ↦ h₂ f (h₁ f hf)

/-- Positive rational numbers representing fractional ownership permissions. -/
@[ext]
structure PosRat : Type where
  /-- Underlying rational number. -/
  val : ℚ
  /-- Positivity proof. -/
  pos : 0 < val
  deriving DecidableEq

/-- Addition of positive rationals. -/
def PosRat.add (p q : PosRat) : PosRat :=
  ⟨p.val + q.val, add_pos p.pos q.pos⟩

/-- The full fractional permission `1`. -/
def PosRat.one : PosRat :=
  ⟨1, zero_lt_one⟩

/-- Half of a positive rational permission. -/
def PosRat.half (p : PosRat) : PosRat :=
  ⟨p.val / 2, by linarith [p.pos]⟩

instance : Add PosRat := ⟨PosRat.add⟩

instance : One PosRat := ⟨PosRat.one⟩

/-- Underlying rational of a sum of positive rationals. -/
@[simp]
theorem PosRat.val_add (p q : PosRat) : (p + q).val = p.val + q.val := by
  change (PosRat.add p q).val = p.val + q.val
  simp [PosRat.add]

/-- Underlying rational of the unit permission `1`. -/
@[simp]
theorem PosRat.val_one : (1 : PosRat).val = 1 := by
  change PosRat.one.val = 1
  simp [PosRat.one]

/-- Underlying rational of half a permission. -/
@[simp]
theorem PosRat.val_half (p : PosRat) : p.half.val = p.val / 2 := by
  simp [PosRat.half]

/-- Splitting a positive rational into two halves recovers the original permission. -/
theorem PosRat.half_add_half (p : PosRat) : p.half + p.half = p := by
  ext
  rw [PosRat.val_add, PosRat.val_half]
  linarith

/-- Associativity of positive rational addition. -/
theorem PosRat.add_assoc (p q r : PosRat) : p + q + r = p + (q + r) := by
  ext
  simp only [PosRat.val_add, _root_.add_assoc]

/-- Commutativity of positive rational addition. -/
theorem PosRat.add_comm (p q : PosRat) : p + q = q + p := by
  ext
  simp only [PosRat.val_add, _root_.add_comm]

/-- Fractional-permission agreement URA over a carrier `V` with decidable equality. -/
inductive FracAgree (V : Type*) : Type _ where
  /-- Empty (no permission). -/
  | empty
  /-- Fractional permission `q` agreeing on value `v`. -/
  | elem (q : PosRat) (v : V)
  /-- Incompatible composition (disagreeing values). -/
  | invalid
  deriving DecidableEq

/-- Resource composition on `FracAgree V`. -/
def FracAgree.mul {V : Type*} [DecidableEq V] : FracAgree V → FracAgree V → FracAgree V
  | .empty, x => x
  | x, .empty => x
  | .elem q₁ v₁, .elem q₂ v₂ => if v₁ = v₂ then .elem (q₁ + q₂) v₁ else .invalid
  | .invalid, _ => .invalid
  | _, .invalid => .invalid

/-- Validity predicate on `FracAgree V`: non-invalid with total fraction at most `1`. -/
def FracAgree.Valid {V : Type*} : FracAgree V → Prop
  | .empty => True
  | .elem q _ => q.val ≤ 1
  | .invalid => False

/-- The empty fractional agreement element is valid. -/
@[simp]
theorem FracAgree.valid_empty {V : Type*} : FracAgree.Valid (FracAgree.empty : FracAgree V) := by
  trivial

/-- A fractional agreement element is valid iff its fraction is at most `1`. -/
@[simp]
theorem FracAgree.valid_elem {V : Type*} {q : PosRat} {v : V} :
    FracAgree.Valid (FracAgree.elem q v) ↔ q.val ≤ 1 := by
  simp [FracAgree.Valid]

/-- The invalid fractional agreement element is never valid. -/
@[simp]
theorem FracAgree.not_valid_invalid {V : Type*} :
    ¬ FracAgree.Valid (FracAgree.invalid : FracAgree V) := by
  simp [FracAgree.Valid]

instance {V : Type*} [DecidableEq V] : CommMonoid (FracAgree V) where
  mul := FracAgree.mul
  one := .empty
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by
    change FracAgree.mul x y = FracAgree.mul y x
    cases x <;> cases y <;> try rfl
    rename_i q₁ v₁ q₂ v₂
    simp only [FracAgree.mul]
    by_cases h : v₁ = v₂
    · subst h; simp only [↓reduceIte, PosRat.add_comm]
    · have h' : v₂ ≠ v₁ := Ne.symm h
      simp only [h, h', ↓reduceIte]
  mul_assoc x y z := by
    change FracAgree.mul (FracAgree.mul x y) z = FracAgree.mul x (FracAgree.mul y z)
    cases x with
    | empty => rfl
    | invalid =>
      cases y with
      | empty => rfl
      | invalid => cases z <;> rfl
      | elem q₂ v₂ =>
        cases z with
        | empty => rfl
        | invalid => rfl
        | elem q₃ v₃ =>
          by_cases h : v₂ = v₃ <;> simp [FracAgree.mul, h]
    | elem q₁ v₁ =>
      cases y with
      | empty => rfl
      | invalid =>
        cases z <;> rfl
      | elem q₂ v₂ =>
        cases z with
        | empty =>
          by_cases h : v₁ = v₂ <;> simp [FracAgree.mul, h]
        | invalid =>
          by_cases h : v₁ = v₂ <;> simp [FracAgree.mul, h]
        | elem q₃ v₃ =>
          simp only [FracAgree.mul]
          by_cases h₁₂ : v₁ = v₂ <;> by_cases h₂₃ : v₂ = v₃
          · subst h₁₂; subst h₂₃
            simp only [↓reduceIte, PosRat.add_assoc]
          · subst h₁₂
            simp only [↓reduceIte, h₂₃]
          · subst h₂₃
            simp only [h₁₂, ↓reduceIte]
          · simp only [h₁₂, h₂₃, ↓reduceIte]

/-- The unit of `FracAgree V` is `.empty`. -/
@[simp]
theorem FracAgree.one_eq_empty {V : Type*} [DecidableEq V] :
    (1 : FracAgree V) = .empty := by
  change FracAgree.empty = .empty
  rfl

/-- Composing `.empty` on the left acts as identity. -/
@[simp]
theorem FracAgree.empty_mul {V : Type*} [DecidableEq V] (x : FracAgree V) :
    FracAgree.empty * x = x :=
  one_mul x

/-- Composing `.empty` on the right acts as identity. -/
@[simp]
theorem FracAgree.mul_empty {V : Type*} [DecidableEq V] (x : FracAgree V) :
    x * FracAgree.empty = x :=
  mul_one x

instance {V : Type*} [DecidableEq V] : URA (FracAgree V) where
  Valid := FracAgree.Valid
  valid_one := by simp [FracAgree.Valid]
  valid_of_mul_left {x y} h := by
    cases x with
    | empty => trivial
    | invalid => cases y <;> exact False.elim h
    | elem q₁ v₁ =>
      cases y with
      | empty => exact h
      | invalid => exact False.elim h
      | elem q₂ v₂ =>
        change FracAgree.Valid (if v₁ = v₂ then .elem (q₁ + q₂) v₁ else .invalid) at h
        by_cases hv : v₁ = v₂
        · simp only [hv, ↓reduceIte, FracAgree.valid_elem, PosRat.val_add] at h
          change q₁.val ≤ 1
          linarith [q₂.pos]
        · simp only [hv, ↓reduceIte, FracAgree.Valid] at h

/-- Characterization of `URA.Valid` on `FracAgree V`. -/
theorem FracAgree.ura_valid_iff {V : Type*} [DecidableEq V] (x : FracAgree V) :
    URA.Valid x ↔ FracAgree.Valid x :=
  Iff.rfl

/-- URA validity of `FracAgree.elem q v` is equivalent to `q.val ≤ 1`. -/
theorem FracAgree.ura_valid_elem_iff {V : Type*} [DecidableEq V] {q : PosRat} {v : V} :
    URA.Valid (FracAgree.elem q v) ↔ q.val ≤ 1 :=
  Iff.rfl

/-- Splitting/combining a fractional agreement resource. -/
theorem FracAgree.elem_add {V : Type*} [DecidableEq V] (q₁ q₂ : PosRat) (v : V) :
    FracAgree.elem (q₁ + q₂) v = FracAgree.elem q₁ v * FracAgree.elem q₂ v := by
  change FracAgree.elem (q₁ + q₂) v = if v = v then .elem (q₁ + q₂) v else .invalid
  simp only [↓reduceIte]

/-- Two compatible fractional agreement resources must agree on their value. -/
theorem FracAgree.agree {V : Type*} [DecidableEq V] {q₁ q₂ : PosRat} {v₁ v₂ : V}
    (h : URA.Valid (FracAgree.elem q₁ v₁ * FracAgree.elem q₂ v₂)) : v₁ = v₂ := by
  change FracAgree.Valid (if v₁ = v₂ then .elem (q₁ + q₂) v₁ else .invalid) at h
  by_contra hne
  simp only [hne, ↓reduceIte, FracAgree.Valid] at h

/-- Full fractional permission `1` admits only the empty frame. -/
theorem FracAgree.eq_empty_of_valid_one_mul {V : Type*} [DecidableEq V] {v : V} {z : FracAgree V}
    (h : URA.Valid (FracAgree.elem 1 v * z)) : z = .empty := by
  cases z with
  | empty => rfl
  | invalid => exact False.elim h
  | elem q u =>
    change FracAgree.Valid (if v = u then .elem (1 + q) v else .invalid) at h
    by_cases hv : v = u
    · simp only [hv, ↓reduceIte, FracAgree.valid_elem, PosRat.val_add, PosRat.val_one] at h
      linarith [q.pos]
    · simp only [hv, ↓reduceIte, FracAgree.Valid] at h

/-- Full fractional permission `1` can be updated to any new value. -/
theorem FracAgree.fpu_update {V : Type*} [DecidableEq V] (v v' : V) :
    FramePreservingUpdate (FracAgree.elem 1 v) (FracAgree.elem 1 v') := by
  intro z hz
  have hz' := FracAgree.eq_empty_of_valid_one_mul hz
  subst hz'
  change FracAgree.Valid (FracAgree.elem 1 v')
  simp only [FracAgree.valid_elem, PosRat.val_one, le_refl]

/-- Left unit cancellation for `FracAgree`. -/
theorem FracAgree.eq_empty_of_mul_eq_empty {V : Type*} [DecidableEq V] {x y : FracAgree V}
    (h : x * y = .empty) : x = .empty := by
  change FracAgree.mul x y = .empty at h
  cases x <;> cases y <;> simp only [FracAgree.mul] at h
  · rfl
  · rfl
  · rfl
  · cases h
  · split at h <;> cases h
  · cases h
  · cases h
  · cases h
  · cases h

/-- Ghost resource algebra for a standard non-recursive mutex (Section 2). -/
inductive MutexTokenRA : Type where
  /-- Pair of optional authoritative lock state (`false` unlocked, `true` locked) and
      whether this resource owns the exclusive `holds` token. -/
  | elem (auth : Option Bool) (tok : Bool)
  /-- Incompatible composition (duplicate `auth` or duplicate `tok`). -/
  | invalid
  deriving DecidableEq

/-- Resource composition for `MutexTokenRA`. -/
def MutexTokenRA.mul : MutexTokenRA → MutexTokenRA → MutexTokenRA
  | .elem a₁ t₁, .elem a₂ t₂ =>
    if (a₁.isSome && a₂.isSome) || (t₁ && t₂) then .invalid
    else .elem (a₁.or a₂) (t₁ || t₂)
  | .invalid, _ => .invalid
  | _, .invalid => .invalid

/-- Validity predicate for `MutexTokenRA`: holding the lock token requires the authoritative state
    not to be `false` (unlocked). -/
def MutexTokenRA.Valid : MutexTokenRA → Prop
  | .elem a t => t = true → a ≠ some false
  | .invalid => False

/-- Authoritative state of a standard non-recursive mutex. -/
def MutexTokenRA.auth (b : Bool) : MutexTokenRA :=
  .elem (some b) false

/-- Exclusive ownership token `holds` for a standard non-recursive mutex. -/
def MutexTokenRA.token : MutexTokenRA :=
  .elem none true

instance : CommMonoid MutexTokenRA where
  mul := MutexTokenRA.mul
  one := .elem none false
  one_mul x := by
    change MutexTokenRA.mul (.elem none false) x = x
    cases x with
    | invalid => rfl
    | elem a t => cases a <;> cases t <;> rfl
  mul_one x := by
    change MutexTokenRA.mul x (.elem none false) = x
    cases x with
    | invalid => rfl
    | elem a t => cases a <;> cases t <;> rfl
  mul_comm x y := by
    change MutexTokenRA.mul x y = MutexTokenRA.mul y x
    cases x with
    | invalid => cases y <;> rfl
    | elem a₁ t₁ =>
      cases y with
      | invalid => rfl
      | elem a₂ t₂ =>
        cases a₁ <;> cases a₂ <;> cases t₁ <;> cases t₂ <;> rfl
  mul_assoc x y z := by
    change MutexTokenRA.mul (MutexTokenRA.mul x y) z = MutexTokenRA.mul x (MutexTokenRA.mul y z)
    cases x with
    | invalid => cases y <;> cases z <;> rfl
    | elem a₁ t₁ =>
      cases y with
      | invalid => cases z <;> rfl
      | elem a₂ t₂ =>
        cases z with
        | invalid => cases a₁ <;> cases a₂ <;> cases t₁ <;> cases t₂ <;> rfl
        | elem a₃ t₃ =>
          cases a₁ <;> cases a₂ <;> cases a₃ <;> cases t₁ <;> cases t₂ <;> cases t₃ <;> rfl

instance : URA MutexTokenRA where
  Valid := MutexTokenRA.Valid
  valid_one := by intro h; cases h
  valid_of_mul_left {x y} h := by
    cases x with
    | invalid => cases y <;> exact False.elim h
    | elem a₁ t₁ =>
      cases y with
      | invalid => exact False.elim h
      | elem a₂ t₂ =>
        cases a₁ <;> cases a₂ <;> cases t₁ <;> cases t₂ <;> simp_all [MutexTokenRA.Valid,
          HMul.hMul, Mul.mul, MutexTokenRA.mul]

/-- Acquiring a standard mutex is a frame-preserving ghost update. -/
theorem MutexTokenRA.fpu_acquire :
    FramePreservingUpdate (MutexTokenRA.auth false)
      (MutexTokenRA.auth true * MutexTokenRA.token) := by
  intro z hz
  cases z with
  | invalid => exact hz
  | elem a t =>
    cases a <;> cases t <;> simp_all [MutexTokenRA.auth, MutexTokenRA.token, URA.Valid,
      MutexTokenRA.Valid, HMul.hMul, Mul.mul, MutexTokenRA.mul]

/-- Releasing a standard mutex is a frame-preserving ghost update. -/
theorem MutexTokenRA.fpu_release :
    FramePreservingUpdate (MutexTokenRA.auth true * MutexTokenRA.token)
      (MutexTokenRA.auth false) := by
  intro z hz
  cases z with
  | invalid => exact hz
  | elem a t =>
    cases a <;> cases t <;> simp_all [MutexTokenRA.auth, MutexTokenRA.token, URA.Valid,
      MutexTokenRA.Valid, HMul.hMul, Mul.mul, MutexTokenRA.mul]

/-- Two `MutexTokenRA.token` resources cannot coexist. -/
theorem MutexTokenRA.not_valid_token_mul_token :
    ¬ URA.Valid (MutexTokenRA.token * MutexTokenRA.token) := by
  simp [MutexTokenRA.token, URA.Valid, MutexTokenRA.Valid, HMul.hMul, Mul.mul, MutexTokenRA.mul]

/-- Holding the lock token implies the authoritative lock state is `true`. -/
theorem MutexTokenRA.auth_eq_true_of_valid_mul_token {b : Bool}
    (h : URA.Valid (MutexTokenRA.auth b * MutexTokenRA.token)) : b = true := by
  cases b
  · exact False.elim (h rfl rfl)
  · rfl

/-- Validity of a standalone authoritative standard-mutex state. -/
theorem MutexTokenRA.valid_auth (b : Bool) : URA.Valid (MutexTokenRA.auth b) := by
  intro h; cases h

/-- Left unit cancellation for `MutexTokenRA`. -/
theorem MutexTokenRA.eq_one_of_mul_eq_one {x y : MutexTokenRA} (h : x * y = 1) : x = 1 := by
  change MutexTokenRA.mul x y = .elem none false at h
  cases x with
  | invalid => cases y <;> cases h
  | elem a₁ t₁ =>
    cases y with
    | invalid => cases h
    | elem a₂ t₂ =>
      cases a₁ <;> cases a₂ <;> cases t₁ <;> cases t₂ <;> first | rfl | cases h

/-- Per-thread exclusive counter token for a recursive mutex. -/
inductive ThreadTok : Type where
  /-- Thread token not owned by this resource fragment. -/
  | empty
  /-- Exclusive ownership of this thread's reentrancy count `n`. -/
  | count (n : ℕ)
  /-- Incompatible composition (duplicate ownership of the same thread's token). -/
  | conflict
  deriving DecidableEq

/-- Composition on `ThreadTok`: distinct occurrences of the same thread token conflict. -/
def ThreadTok.mul : ThreadTok → ThreadTok → ThreadTok
  | .empty, x => x
  | x, .empty => x
  | .count _, .count _ => .conflict
  | .conflict, _ => .conflict
  | _, .conflict => .conflict

instance : CommMonoid ThreadTok where
  mul := ThreadTok.mul
  one := .empty
  one_mul x := by change ThreadTok.mul .empty x = x; cases x <;> rfl
  mul_one x := by change ThreadTok.mul x .empty = x; cases x <;> rfl
  mul_comm x y := by change ThreadTok.mul x y = ThreadTok.mul y x; cases x <;> cases y <;> rfl
  mul_assoc x y z := by
    change ThreadTok.mul (ThreadTok.mul x y) z = ThreadTok.mul x (ThreadTok.mul y z)
    cases x <;> cases y <;> cases z <;> rfl

/-- Left unit cancellation for `ThreadTok`. -/
theorem ThreadTok.eq_empty_of_mul_eq_empty {x y : ThreadTok} (h : x * y = .empty) :
    x = .empty := by
  change ThreadTok.mul x y = .empty at h
  cases x <;> cases y <;> first | rfl | cases h

/-- Exclusive authoritative option carrier for recursive mutex state. -/
inductive AuthOpt (α : Type*) : Type _ where
  /-- Authoritative ownership not held. -/
  | empty
  /-- Exclusive authoritative ownership of value `a`. -/
  | auth (a : α)
  /-- Incompatible composition (two authoritative owners). -/
  | conflict
  deriving DecidableEq

/-- Composition on `AuthOpt`. -/
def AuthOpt.mul {α : Type*} : AuthOpt α → AuthOpt α → AuthOpt α
  | .empty, x => x
  | x, .empty => x
  | .auth _, .auth _ => .conflict
  | .conflict, _ => .conflict
  | _, .conflict => .conflict

instance {α : Type*} : CommMonoid (AuthOpt α) where
  mul := AuthOpt.mul
  one := .empty
  one_mul x := by change AuthOpt.mul .empty x = x; cases x <;> rfl
  mul_one x := by change AuthOpt.mul x .empty = x; cases x <;> rfl
  mul_comm x y := by change AuthOpt.mul x y = AuthOpt.mul y x; cases x <;> cases y <;> rfl
  mul_assoc x y z := by
    change AuthOpt.mul (AuthOpt.mul x y) z = AuthOpt.mul x (AuthOpt.mul y z)
    cases x <;> cases y <;> cases z <;> rfl

/-- Left unit cancellation for `AuthOpt`. -/
theorem AuthOpt.eq_empty_of_mul_eq_empty {α : Type*} {x y : AuthOpt α} (h : x * y = .empty) :
    x = .empty := by
  change AuthOpt.mul x y = .empty at h
  cases x <;> cases y <;> first | rfl | cases h

/-- Ghost resource algebra for a single recursive mutex: pairs an exclusive authoritative runtime
    lock state (`none` = unlocked, `some (t, k)` = locked by `t` with count `k + 1`) with
    per-thread exclusive reentrancy count tokens. -/
@[ext]
structure RMutexStateRA : Type where
  /-- Optional authoritative owner and positive depth (`some (t, k)` means depth `k + 1`). -/
  auth : AuthOpt (Option (ThreadId × ℕ))
  /-- Per-thread exclusive reentrancy counter tokens. -/
  frag : ThreadId → ThreadTok

instance : CommMonoid RMutexStateRA where
  mul x y := ⟨x.auth * y.auth, fun t ↦ x.frag t * y.frag t⟩
  one := ⟨1, fun _ ↦ 1⟩
  one_mul x := by
    ext t
    · exact one_mul x.auth
    · exact one_mul (x.frag t)
  mul_one x := by
    ext t
    · exact mul_one x.auth
    · exact mul_one (x.frag t)
  mul_comm x y := by
    ext t
    · exact mul_comm x.auth y.auth
    · exact mul_comm (x.frag t) (y.frag t)
  mul_assoc x y z := by
    ext t
    · exact mul_assoc x.auth y.auth z.auth
    · exact mul_assoc (x.frag t) (y.frag t) (z.frag t)

/-- Authoritative field of the unit recursive mutex state is `.empty`. -/
@[simp]
theorem RMutexStateRA.auth_one : (1 : RMutexStateRA).auth = .empty := by
  change (1 : AuthOpt (Option (ThreadId × ℕ))) = .empty
  rfl

/-- Per-thread fragment field of the unit recursive mutex state is `.empty`. -/
@[simp]
theorem RMutexStateRA.frag_one (t : ThreadId) : (1 : RMutexStateRA).frag t = .empty := by
  change (1 : ThreadTok) = .empty
  rfl

/-- Authoritative field of a composition of recursive mutex states. -/
@[simp]
theorem RMutexStateRA.auth_mul (x y : RMutexStateRA) : (x * y).auth = x.auth * y.auth := by
  change x.auth * y.auth = x.auth * y.auth
  rfl

/-- Per-thread fragment field of a composition of recursive mutex states. -/
@[simp]
theorem RMutexStateRA.frag_mul (x y : RMutexStateRA) (t : ThreadId) :
    (x * y).frag t = x.frag t * y.frag t := by
  change x.frag t * y.frag t = x.frag t * y.frag t
  rfl

/-- Validity of a recursive mutex ghost state:
    1. No authoritative conflict and no per-thread token conflict.
    2. At most one thread carries a positive reentrancy count.
    3. When authoritative state is present, it agrees with every present thread token. -/
def RMutexStateRA.Valid (x : RMutexStateRA) : Prop :=
  x.auth ≠ .conflict ∧
  (∀ t, x.frag t ≠ .conflict) ∧
  (∀ t₁ t₂ n₁ n₂, x.frag t₁ = .count n₁ → x.frag t₂ = .count n₂ → 0 < n₁ → 0 < n₂ → t₁ = t₂) ∧
  (∀ s, x.auth = .auth s →
    match s with
    | none => ∀ t n, x.frag t = .count n → n = 0
    | some (t₀, k) =>
      (∀ n, x.frag t₀ = .count n → n = k + 1) ∧
      (∀ t n, t ≠ t₀ → x.frag t = .count n → n = 0))

private theorem threadTok_eq_empty_of_count_mul_ne_conflict {n : ℕ} {y : ThreadTok}
    (h : ThreadTok.count n * y ≠ .conflict) : y = .empty := by
  cases y with
  | empty => rfl
  | count _ => exact False.elim (h rfl)
  | conflict => exact False.elim (h rfl)

private theorem authOpt_eq_empty_of_auth_mul_ne_conflict {α : Type*} {a : α} {y : AuthOpt α}
    (h : AuthOpt.auth a * y ≠ .conflict) : y = .empty := by
  cases y with
  | empty => rfl
  | auth _ => exact False.elim (h rfl)
  | conflict => exact False.elim (h rfl)

instance : URA RMutexStateRA where
  Valid := RMutexStateRA.Valid
  valid_one := by
    refine ⟨by simp, fun _ ↦ by simp, ?_, ?_⟩
    · intro _ _ _ _ h; simp at h
    · intro _ h; simp at h
  valid_of_mul_left {x y} h := by
    rcases h with ⟨ha, hf, huniq, hagree⟩
    have hxa : x.auth ≠ .conflict := by
      intro hc; apply ha; rw [RMutexStateRA.auth_mul, hc]; cases y.auth <;> rfl
    have hxf : ∀ t, x.frag t ≠ .conflict := by
      intro t hc; apply hf t; rw [RMutexStateRA.frag_mul, hc]; cases y.frag t <;> rfl
    have hlift : ∀ t n, x.frag t = .count n → (x * y).frag t = .count n := by
      intro t n hxt
      have hft := hf t
      rw [RMutexStateRA.frag_mul, hxt] at hft
      have hyt := threadTok_eq_empty_of_count_mul_ne_conflict hft
      rw [RMutexStateRA.frag_mul, hxt, hyt]; rfl
    refine ⟨hxa, hxf, ?_, ?_⟩
    · intro t₁ t₂ n₁ n₂ h₁ h₂ hp₁ hp₂
      exact huniq t₁ t₂ n₁ n₂ (hlift t₁ n₁ h₁) (hlift t₂ n₂ h₂) hp₁ hp₂
    · intro s hxs
      have ha' := ha
      rw [RMutexStateRA.auth_mul, hxs] at ha'
      have hya := authOpt_eq_empty_of_auth_mul_ne_conflict ha'
      have hxy : (x * y).auth = .auth s := by rw [RMutexStateRA.auth_mul, hxs, hya]; rfl
      have hags := hagree s hxy
      cases s with
      | none =>
        intro t n hxt
        exact hags t n (hlift t n hxt)
      | some p =>
        rcases p with ⟨t₀, k⟩
        exact ⟨fun n ht₀ ↦ hags.1 n (hlift t₀ n ht₀),
          fun t n hne hxt ↦ hags.2 t n hne (hlift t n hxt)⟩

/-- Left unit cancellation for `RMutexStateRA`. -/
theorem RMutexStateRA.eq_one_of_mul_eq_one {x y : RMutexStateRA} (h : x * y = 1) : x = 1 := by
  ext t
  · have ha : x.auth * y.auth = .empty := congrArg RMutexStateRA.auth h
    rw [RMutexStateRA.auth_one]
    exact AuthOpt.eq_empty_of_mul_eq_empty ha
  · have hf : x.frag t * y.frag t = .empty := congrFun (congrArg RMutexStateRA.frag h) t
    rw [RMutexStateRA.frag_one]
    exact ThreadTok.eq_empty_of_mul_eq_empty hf

/-- Authoritative component of a recursive mutex ghost state. -/
def RMutexStateRA.authElem (s : Option (ThreadId × ℕ)) : RMutexStateRA :=
  ⟨.auth s, fun _ ↦ .empty⟩

/-- Per-thread token component: thread `t` has reentrancy count `n`. -/
def RMutexStateRA.fragElem (t : ThreadId) (n : ℕ) : RMutexStateRA :=
  ⟨.empty, fun t' ↦ if t' = t then .count n else .empty⟩

/-- Pool of zero-count tokens for all threads outside a set `S`. -/
def RMutexStateRA.zeroPoolExcept (S : Set ThreadId) [DecidablePred (· ∈ S)] : RMutexStateRA :=
  ⟨.empty, fun t ↦ if t ∈ S then .empty else .count 0⟩

/-- Pool of initial zero-count tokens for every thread. -/
def RMutexStateRA.allZeroFrags : RMutexStateRA :=
  ⟨.empty, fun _ ↦ .count 0⟩

/-- Creating a fresh unlocked recursive mutex with initial zero tokens for all threads is valid. -/
theorem RMutexStateRA.valid_init :
    URA.Valid (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags) := by
  change RMutexStateRA.Valid (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags)
  refine ⟨(by intro h; cases h), (fun _ h ↦ by cases h), ?_, ?_⟩
  · intro _ _ n₁ n₂ h₁ _ hp₁
    have h0 : n₁ = 0 := by cases h₁; rfl
    omega
  · intro s hs
    have hnone : s = none := by cases hs; rfl
    subst hnone
    intro _ n hn
    cases hn; rfl

/-- Splitting a single thread's zero-count token out of a zero-token pool. -/
theorem RMutexStateRA.split_zeroPool (S : Set ThreadId) [DecidablePred (· ∈ S)]
    (t : ThreadId) (ht : t ∉ S) :
    RMutexStateRA.zeroPoolExcept S =
      RMutexStateRA.fragElem t 0 *
      @RMutexStateRA.zeroPoolExcept (insert t S)
        (fun x ↦ if h : x = t then isTrue (Or.inl h) else
          match inferInstanceAs (Decidable (x ∈ S)) with
          | isTrue hs => isTrue (Or.inr hs)
          | isFalse hs => isFalse (fun hx ↦ hx.elim h hs)) := by
  ext t'
  · rfl
  · simp only [RMutexStateRA.frag_mul, RMutexStateRA.zeroPoolExcept, RMutexStateRA.fragElem]
    by_cases h1 : t' = t
    · subst h1
      simp only [ht, ↓reduceIte, Set.mem_insert_iff, true_or]
      rfl
    · by_cases h2 : t' ∈ S
      · simp only [h2, ↓reduceIte, h1, Set.mem_insert_iff, or_true]; rfl
      · simp only [h2, ↓reduceIte, h1, Set.mem_insert_iff, or_self]; rfl

/-- `allZeroFrags` equals `zeroPoolExcept ∅`. -/
theorem RMutexStateRA.allZeroFrags_eq_zeroPoolExcept_empty :
    RMutexStateRA.allZeroFrags =
      @RMutexStateRA.zeroPoolExcept ∅ (fun x ↦ isFalse (Set.notMem_empty x)) := by
  ext t
  · rfl
  · rfl

/-- Per-thread uniqueness (exclusivity): no thread can hold two `fragElem` tokens. -/
theorem RMutexStateRA.valid_frag_exclusive {t : ThreadId} {n₁ n₂ : ℕ}
    (h : URA.Valid (RMutexStateRA.fragElem t n₁ * RMutexStateRA.fragElem t n₂)) : False := by
  change RMutexStateRA.Valid _ at h
  have hcf := h.2.1 t
  apply hcf
  simp [RMutexStateRA.fragElem, HMul.hMul, Mul.mul, ThreadTok.mul]

/-- Mutual exclusion: two compatible `fragElem` tokens cannot both have positive counts. -/
theorem RMutexStateRA.valid_frag_mutex {t₁ t₂ : ThreadId} {n₁ n₂ : ℕ}
    (h : URA.Valid (RMutexStateRA.fragElem t₁ n₁ * RMutexStateRA.fragElem t₂ n₂)) :
    n₁ = 0 ∨ n₂ = 0 := by
  by_contra hne
  push Not at hne
  have hp₁ : 0 < n₁ := Nat.pos_of_ne_zero hne.1
  have hp₂ : 0 < n₂ := Nat.pos_of_ne_zero hne.2
  by_cases ht : t₁ = t₂
  · subst ht; exact RMutexStateRA.valid_frag_exclusive h
  · change RMutexStateRA.Valid _ at h
    have h1 : (RMutexStateRA.fragElem t₁ n₁ * RMutexStateRA.fragElem t₂ n₂).frag t₁ =
        .count n₁ := by
      simp [RMutexStateRA.fragElem, ht, HMul.hMul, Mul.mul, ThreadTok.mul]
    have h2 : (RMutexStateRA.fragElem t₁ n₁ * RMutexStateRA.fragElem t₂ n₂).frag t₂ =
        .count n₂ := by
      have ht' : t₂ ≠ t₁ := Ne.symm ht
      simp [RMutexStateRA.fragElem, ht', HMul.hMul, Mul.mul, ThreadTok.mul]
    exact ht (h.2.2.1 t₁ t₂ n₁ n₂ h1 h2 hp₁ hp₂)

/-- Agreement: when the authoritative state is `none` (unlocked), any present token has
    count `0`. -/
theorem RMutexStateRA.count_eq_zero_of_auth_none {t : ThreadId} {n : ℕ}
    (h : URA.Valid (RMutexStateRA.authElem none * RMutexStateRA.fragElem t n)) : n = 0 := by
  change RMutexStateRA.Valid _ at h
  have hagree := h.2.2.2 none rfl
  exact hagree t n (by simp [RMutexStateRA.authElem, RMutexStateRA.fragElem, HMul.hMul, Mul.mul,
    ThreadTok.mul])

/-- Agreement: when a thread holds positive count `n + 1`, the authoritative state must be
    `some (t, n)`. -/
theorem RMutexStateRA.auth_eq_some_of_frag_succ {s : Option (ThreadId × ℕ)} {t : ThreadId} {n : ℕ}
    (h : URA.Valid (RMutexStateRA.authElem s * RMutexStateRA.fragElem t (n + 1))) :
    s = some (t, n) := by
  change RMutexStateRA.Valid _ at h
  have hagree := h.2.2.2 s rfl
  have hft : (RMutexStateRA.authElem s * RMutexStateRA.fragElem t (n + 1)).frag t =
      .count (n + 1) := by
    simp [RMutexStateRA.authElem, RMutexStateRA.fragElem, HMul.hMul, Mul.mul, ThreadTok.mul]
  cases s with
  | none =>
    have h0 := hagree t (n + 1) hft
    omega
  | some p =>
    rcases p with ⟨t₀, k⟩
    by_cases ht : t = t₀
    · subst ht
      have hk := hagree.1 (n + 1) hft
      have : k = n := by omega
      subst this; rfl
    · have h0 := hagree.2 t (n + 1) ht hft
      omega

/-- Agreement: when a thread holds count `0`, the authoritative state cannot be owned by `t`. -/
theorem RMutexStateRA.owner_ne_of_frag_zero {t t₀ : ThreadId} {k : ℕ}
    (h : URA.Valid (RMutexStateRA.authElem (some (t₀, k)) * RMutexStateRA.fragElem t 0)) :
    t₀ ≠ t := by
  rintro rfl
  change RMutexStateRA.Valid _ at h
  have hagree := h.2.2.2 (some (t₀, k)) rfl
  have hft : (RMutexStateRA.authElem (some (t₀, k)) * RMutexStateRA.fragElem t₀ 0).frag t₀ =
      .count 0 := by
    simp [RMutexStateRA.authElem, RMutexStateRA.fragElem, HMul.hMul, Mul.mul, ThreadTok.mul]
  have h0 := hagree.1 0 hft
  omega

private theorem rmutex_frame_constraints {s : Option (ThreadId × ℕ)} {t : ThreadId} {n : ℕ}
    {z : RMutexStateRA}
    (h : URA.Valid ((RMutexStateRA.authElem s * RMutexStateRA.fragElem t n) * z))
    (hs : s = none ∨ ∃ k, s = some (t, k)) :
    z.auth = .empty ∧ z.frag t = .empty ∧
    (∀ t', t' ≠ t → z.frag t' ≠ .conflict) ∧
    (∀ t' m, t' ≠ t → z.frag t' = .count m → m = 0) := by
  change RMutexStateRA.Valid _ at h
  rcases h with ⟨ha, hf, _, hagree⟩
  have hza : z.auth = .empty := by
    apply authOpt_eq_empty_of_auth_mul_ne_conflict
    simpa [RMutexStateRA.authElem, RMutexStateRA.fragElem, HMul.hMul, Mul.mul, AuthOpt.mul] using ha
  have hzt : z.frag t = .empty := by
    apply threadTok_eq_empty_of_count_mul_ne_conflict (n := n)
    simpa [RMutexStateRA.authElem, RMutexStateRA.fragElem, HMul.hMul, Mul.mul, ThreadTok.mul] using
      hf t
  have hznc : ∀ t', t' ≠ t → z.frag t' ≠ .conflict := by
    intro t' hne
    simpa [RMutexStateRA.authElem, RMutexStateRA.fragElem, hne, HMul.hMul, Mul.mul,
      ThreadTok.mul] using hf t'
  have hauth_all : ((RMutexStateRA.authElem s * RMutexStateRA.fragElem t n) * z).auth =
      .auth s := by
    simp [RMutexStateRA.authElem, RMutexStateRA.fragElem, hza, HMul.hMul, Mul.mul, AuthOpt.mul]
  have hzero : ∀ t' m, t' ≠ t → z.frag t' = .count m → m = 0 := by
    intro t' m hne hzm
    have hft' : ((RMutexStateRA.authElem s * RMutexStateRA.fragElem t n) * z).frag t' =
        .count m := by
      simp [RMutexStateRA.authElem, RMutexStateRA.fragElem, hne, hzm, HMul.hMul, Mul.mul,
        ThreadTok.mul]
    have hags := hagree s hauth_all
    rcases hs with rfl | ⟨k, rfl⟩
    · exact hags t' m hft'
    · exact hags.2 t' m hne hft'
  exact ⟨hza, hzt, hznc, hzero⟩

private theorem rmutex_valid_of_frame {s' : Option (ThreadId × ℕ)} {t : ThreadId} {n' : ℕ}
    {z : RMutexStateRA}
    (hza : z.auth = .empty) (hzt : z.frag t = .empty)
    (hznc : ∀ t', t' ≠ t → z.frag t' ≠ .conflict)
    (hzero : ∀ t' m, t' ≠ t → z.frag t' = .count m → m = 0)
    (hmatch : (s' = none ∧ n' = 0) ∨ ∃ k, s' = some (t, k) ∧ n' = k + 1) :
    URA.Valid ((RMutexStateRA.authElem s' * RMutexStateRA.fragElem t n') * z) := by
  change RMutexStateRA.Valid _
  have hauth : ((RMutexStateRA.authElem s' * RMutexStateRA.fragElem t n') * z).auth =
      .auth s' := by
    simp [RMutexStateRA.authElem, RMutexStateRA.fragElem, hza, HMul.hMul, Mul.mul, AuthOpt.mul]
  have hfrag_t : ((RMutexStateRA.authElem s' * RMutexStateRA.fragElem t n') * z).frag t =
      .count n' := by
    simp [RMutexStateRA.authElem, RMutexStateRA.fragElem, hzt, HMul.hMul, Mul.mul, ThreadTok.mul]
  have hfrag_ne : ∀ t', t' ≠ t →
      ((RMutexStateRA.authElem s' * RMutexStateRA.fragElem t n') * z).frag t' = z.frag t' := by
    intro t' hne
    simp [RMutexStateRA.authElem, RMutexStateRA.fragElem, hne, HMul.hMul, Mul.mul, ThreadTok.mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hauth]; intro h; cases h
  · intro t'
    by_cases h : t' = t
    · subst h; rw [hfrag_t]; intro hc; cases hc
    · rw [hfrag_ne t' h]; exact hznc t' h
  · intro t₁ t₂ n₁ n₂ h₁ h₂ hp₁ hp₂
    have ht₁ : t₁ = t := by
      by_contra hne
      rw [hfrag_ne t₁ hne] at h₁
      have := hzero t₁ n₁ hne h₁
      omega
    have ht₂ : t₂ = t := by
      by_contra hne
      rw [hfrag_ne t₂ hne] at h₂
      have := hzero t₂ n₂ hne h₂
      omega
    exact ht₁.trans ht₂.symm
  · intro s hs
    rw [hauth] at hs
    cases hs
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · intro t' m hm
      by_cases h : t' = t
      · subst h; rw [hfrag_t] at hm; cases hm; rfl
      · rw [hfrag_ne t' h] at hm; exact hzero t' m h hm
    · refine ⟨?_, ?_⟩
      · intro m hm; rw [hfrag_t] at hm; cases hm; rfl
      · intro t' m hne hm; rw [hfrag_ne t' hne] at hm; exact hzero t' m hne hm

/-- Frame-preserving update for acquiring an unlocked recursive mutex (`0 → 1`). -/
theorem RMutexStateRA.fpu_acquire_zero (t : ThreadId) :
    FramePreservingUpdate
      (RMutexStateRA.authElem none * RMutexStateRA.fragElem t 0)
      (RMutexStateRA.authElem (some (t, 0)) * RMutexStateRA.fragElem t 1) := by
  intro z hz
  rcases rmutex_frame_constraints hz (Or.inl rfl) with ⟨hza, hzt, hznc, hzero⟩
  exact rmutex_valid_of_frame hza hzt hznc hzero (Or.inr ⟨0, rfl, rfl⟩)

/-- Frame-preserving update for reentrantly acquiring an already-held recursive mutex
    (`k + 1 → k + 2`). -/
theorem RMutexStateRA.fpu_acquire_pos (t : ThreadId) (k : ℕ) :
    FramePreservingUpdate
      (RMutexStateRA.authElem (some (t, k)) * RMutexStateRA.fragElem t (k + 1))
      (RMutexStateRA.authElem (some (t, k + 1)) * RMutexStateRA.fragElem t (k + 2)) := by
  intro z hz
  rcases rmutex_frame_constraints hz (Or.inr ⟨k, rfl⟩) with ⟨hza, hzt, hznc, hzero⟩
  exact rmutex_valid_of_frame hza hzt hznc hzero (Or.inr ⟨k + 1, rfl, rfl⟩)

/-- Frame-preserving update for final release of a recursive mutex (`1 → 0`). -/
theorem RMutexStateRA.fpu_release_one (t : ThreadId) :
    FramePreservingUpdate
      (RMutexStateRA.authElem (some (t, 0)) * RMutexStateRA.fragElem t 1)
      (RMutexStateRA.authElem none * RMutexStateRA.fragElem t 0) := by
  intro z hz
  rcases rmutex_frame_constraints hz (Or.inr ⟨0, rfl⟩) with ⟨hza, hzt, hznc, hzero⟩
  exact rmutex_valid_of_frame hza hzt hznc hzero (Or.inl ⟨rfl, rfl⟩)

/-- Frame-preserving update for reentrant release of a recursive mutex (`k + 2 → k + 1`). -/
theorem RMutexStateRA.fpu_release_succ (t : ThreadId) (k : ℕ) :
    FramePreservingUpdate
      (RMutexStateRA.authElem (some (t, k + 1)) * RMutexStateRA.fragElem t (k + 2))
      (RMutexStateRA.authElem (some (t, k)) * RMutexStateRA.fragElem t (k + 1)) := by
  intro z hz
  rcases rmutex_frame_constraints hz (Or.inr ⟨k + 1, rfl⟩) with ⟨hza, hzt, hznc, hzero⟩
  exact rmutex_valid_of_frame hza hzt hznc hzero (Or.inr ⟨k, rfl, rfl⟩)

end Papers.arxiv_2601_22557
