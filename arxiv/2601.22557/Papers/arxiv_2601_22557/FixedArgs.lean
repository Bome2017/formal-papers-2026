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

public import Papers.arxiv_2601_22557.Mutex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Fixing Arguments, Running Example (`class C`), and Concurrent Adequacy (Sections 1 and 3)

This module formalizes Section 3 ("Fixing Arguments") and the Figure 1 (`class C`) running example
of `arXiv:2601.22557` ("Recursive Mutexes in Separation Logic"), together with concrete
non-vacuity witnesses and an end-to-end two-thread concurrent adequacy proof over
`Cslib.LTS (ThreadPoolConfig 2) (Fin 2)`.

## Main definitions

* `holdsArg`: Fixed-argument recursive mutex predicate `holds γ t n P a` (Section 3, line 836):
  equals `held γ t 0` when `n = 0` (ignoring `a`) and `P a ∗ held γ t n` when `n > 0`.
* `guardedInv`: Lock invariant `∃ a, ⌜R a⌝ ∗ P a` attaching a pure relation `R` to the
  existentially quantified argument `a`.
* `addAssign`, `updateA`, `updateB`, `transfer`: Imperative encoding of `class C` from Figure 1
  (`main.tex`, lines 770–784).
* `classInv`, `totalBalanceInv`: Running-example invariant `balance_a ↦ a ∗ balance_b ↦ b`
  (Section 3, line 838) and its total-balance-preserving guarded form.
* `twoAccountHeap`, `twoAccountWorld`: Concrete three-cell physical heap and world setup for
  two concurrent threads executing `transfer`.

## Main results

* `holdsArg_zero_ignore`, `holdsArg_mutex`, `holdsArg_exclusive`, `holdsArg_borrow`,
  `holdsArg_entails_holds`: Core algebraic laws for fixed-argument `holdsArg`.
* `rmutexLock_arg_spec`, `rmutexUnlock_arg_spec`, `rmutexLock_argGuarded_spec`,
  `rmutexUnlock_argGuarded_spec`: Uniform fixed-argument acquire and release specifications
  preserving `a` whenever `n > 0` without re-quantifying the borrowed resource.
* `updateA_spec`, `updateB_spec`, `transfer_spec`: Section 3 specifications for `update_a`,
  `update_b`, and `transfer` (lines 841–846), with `transfer_spec` proved compositionally from
  `updateA_spec` and `updateB_spec`.
* `updateA_reentrant_guarded_spec`, `updateB_reentrant_guarded_spec`,
  `transfer_preserves_totalBalance_spec`: Compositional verification showing `transfer` preserves
  `balance_a + balance_b = total` globally for all `n : ℕ` (including `n = 0`), while invoking
  `updateA` and `updateB` reentrantly across an intermediate state whose sum temporarily differs.
* `concurrent_transfers_preserve_total_balance`: Concrete two-thread concurrent adequacy theorem
  on `threadPoolLTS 2` establishing memory safety and final heap total-balance preservation
  `cfg.heap 0 = some (.int a') ∧ cfg.heap 1 = some (.int b') ∧ a' + b' = a₀ + b₀` under any
  `Cslib.LTS.MTr` interleaving.
* `recursive_mutex_nonvacuity_witness`: Unconditional non-degenerate joint-hypothesis witness for
  both `n = 0` and `n = 2` on distinct threads and locations.
-/

public section

namespace Papers.arxiv_2601_22557

/-! ### Part 1: Fixed-Argument Recursive Mutex Predicates and Specs (Section 3) -/

/-- Fixed-argument recursive mutex ownership predicate `holds γ t n P a` (Section 3, line 836):
    when `n = 0`, the argument `a` is ignored and only `held γ t 0` is held; when `n > 0`, thread
    `t` holds `P a ∗ held γ t n` with `a` fixed across reentrant acquisitions and releases. -/
def holdsArg {A : Type*} (γ : GName) (t : ThreadId) (n : ℕ) (P : A → IProp) (a : A) : IProp :=
  match n with
  | 0 => held γ t 0
  | _ + 1 => IProp.sep (P a) (held γ t n)

/-- Guarded existential lock invariant `∃ a, ⌜R a⌝ ∗ P a`. -/
def guardedInv {A : Type*} (P : A → IProp) (R : A → Prop) : IProp :=
  IProp.ex fun a ↦ IProp.sep (IProp.pure (R a)) (P a)

/-- Extracting the underlying `held γ t n` retainer from `holdsArg γ t n P a`. -/
theorem holdsArg_entails_held {A : Type*} (γ : GName) (t : ThreadId) (n : ℕ) (P : A → IProp)
    (a : A) :
    Entails (holdsArg γ t n P a) (held γ t n) := by
  cases n with
  | zero => exact Entails.refl _
  | succ _ => exact IProp.sep_elim_right (P a) (held γ t _)

/-- When `n = 0`, `holdsArg γ t 0 P a` ignores the argument `a` (Section 3, line 836). -/
theorem holdsArg_zero_ignore {A : Type*} (γ : GName) (t : ThreadId) (P : A → IProp) (a a' : A) :
    BiEntails (holdsArg γ t 0 P a) (holdsArg γ t 0 P a') :=
  BiEntails.refl (held γ t 0)

/-- Mutual exclusion for fixed-argument `holdsArg`. -/
theorem holdsArg_mutex {A : Type*} (γ : GName) (t₁ t₂ : ThreadId) (n₁ n₂ : ℕ) (P : A → IProp)
    (a₁ a₂ : A) :
    Entails (IProp.sep (holdsArg γ t₁ n₁ P a₁) (holdsArg γ t₂ n₂ P a₂))
      (IProp.pure (n₁ = 0 ∨ n₂ = 0)) :=
  (IProp.sep_mono (holdsArg_entails_held γ t₁ n₁ P a₁)
    (holdsArg_entails_held γ t₂ n₂ P a₂)).trans (held_mutex γ t₁ t₂ n₁ n₂)

/-- Per-thread uniqueness (exclusivity) for fixed-argument `holdsArg`. -/
theorem holdsArg_exclusive {A : Type*} (γ : GName) (t : ThreadId) (n₁ n₂ : ℕ) (P : A → IProp)
    (a₁ a₂ : A) :
    Entails (IProp.sep (holdsArg γ t n₁ P a₁) (holdsArg γ t n₂ P a₂)) (IProp.pure False) :=
  (IProp.sep_mono (holdsArg_entails_held γ t n₁ P a₁)
    (holdsArg_entails_held γ t n₂ P a₂)).trans (held_exclusive γ t n₁ n₂)

/-- Borrowing and unborrowing `P a` from `holdsArg γ t n P a` whenever `n > 0`. -/
theorem holdsArg_borrow {A : Type*} (ℓ : Loc) (γ : GName) (q : PosRat) (Q : IProp) (t : ThreadId)
    (n : ℕ) (P : A → IProp) (a : A) (hn : 0 < n) :
    BiEntails (IProp.sep (isRMutex ℓ γ q Q) (holdsArg γ t n P a))
      (IProp.sep (isRMutex ℓ γ q Q) (IProp.sep (P a) (held γ t n))) := by
  cases n with
  | zero => omega
  | succ _ => exact BiEntails.refl _

/-- Forgetting the fixed argument `a` weakens `holdsArg γ t n P a` into `holds γ t n (∃ a, P a)`. -/
theorem holdsArg_entails_holds {A : Type*} (γ : GName) (t : ThreadId) (n : ℕ) (P : A → IProp)
    (a : A) :
    Entails (holdsArg γ t n P a) (holds γ t n (IProp.ex P)) := by
  cases n with
  | zero =>
    rw [holds_zero]
    exact Entails.refl _
  | succ n' =>
    rw [holds_succ]
    exact IProp.sep_mono (IProp.ex_intro a (Entails.refl _)) (Entails.refl _)

/-- Splitting a single thread's initial `holdsArg γ t 0 P a` out of the zero-token pool. -/
theorem rmutexZeroPool_split_arg {A : Type*} (γ : GName) (P : A → IProp) (a : A)
    (S : Set ThreadId) [DecidablePred (· ∈ S)] (t : ThreadId) (ht : t ∉ S) :
    BiEntails (rmutexZeroPool γ S)
      (IProp.sep (holdsArg γ t 0 P a)
        (@rmutexZeroPool γ (insert t S)
          (fun x ↦ if h : x = t then isTrue (Or.inl h) else
            match inferInstanceAs (Decidable (x ∈ S)) with
            | isTrue hs => isTrue (Or.inr hs)
            | isFalse hs => isFalse (fun hx ↦ hx.elim h hs)))) := by
  have h := rmutexZeroPool_split γ (IProp.ex P) S t ht
  rw [holds_zero] at h
  exact h

/-- Uniform fixed-argument acquire specification for a guarded existential invariant
    `guardedInv P R = ∃ a, ⌜R a⌝ ∗ P a`. When `n > 0`, `a' = a` (the fixed argument is preserved
    without re-quantifying); when `n = 0`, the newly acquired `a'` satisfies `R a'`. -/
theorem rmutexLock_argGuarded_spec {A : Type*} (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat)
    (n : ℕ) (P : A → IProp) (R : A → Prop) (a : A) :
    HoareUnit t
      (IProp.sep (isRMutex ℓ γ q (guardedInv P R)) (holdsArg γ t n P a))
      (rmutexLock ℓ)
      (IProp.ex fun a' ↦
        IProp.sep (IProp.pure ((0 < n → a' = a) ∧ (n = 0 → R a')))
          (IProp.sep (isRMutex ℓ γ q (guardedInv P R)) (holdsArg γ t (n + 1) P a'))) := by
  cases n with
  | zero =>
    refine Hoare.conseq (Entails.refl _)
      (rmutexLock_held_zero_spec t ℓ γ q (guardedInv P R)) fun _ ↦ ?_
    refine Entails.mk fun k w r _ _ hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r_rm, r_ph, rfl, hrm, hph⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hph with ⟨r_ex, r_h, rfl, hex, hh⟩
    rcases (IProp.holds_ex _ _ _ _).mp hex with ⟨a', hpa'⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hpa' with ⟨r_R, r_P, rfl, hR, hP⟩
    have hRa' : R a' := (IProp.holds_pure _ _ _ _).mp hR
    refine (IProp.holds_ex _ _ _ _).mpr ⟨a', ?_⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_R, r_rm * (r_P * r_h), ?_,
      (IProp.holds_pure _ _ _ _).mpr ⟨fun h ↦ absurd h (Nat.lt_irrefl 0), fun _ ↦ hRa'⟩, ?_⟩
    · ac_rfl
    · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_rm, r_P * r_h, rfl, hrm,
        (IProp.holds_sep _ _ _ _ _).mpr ⟨r_P, r_h, rfl, hP, hh⟩⟩
  | succ n' =>
    have hfr := Hoare.frame (rmutexLock_held_pos_spec t ℓ γ q n' (guardedInv P R)) (P a)
    refine Hoare.conseq ?_ hfr fun _ ↦ ?_
    · refine (IProp.sep_mono (Entails.refl _) (IProp.sep_comm (P a) _).mp).trans ?_
      exact (IProp.sep_assoc _ _ _).mpr
    · refine IProp.ex_intro a ?_
      refine IProp.pure_sep_intro ⟨fun _ ↦ rfl, fun h ↦ absurd h (Nat.succ_ne_zero n')⟩ ?_
      exact (IProp.sep_assoc _ _ _).mp.trans
        (IProp.sep_mono (Entails.refl _) (IProp.sep_comm _ _).mp)

/-- Uniform fixed-argument release specification for a guarded existential invariant
    `guardedInv P R`. The guard `R a` is required only on the outermost release (`n = 0`);
    reentrant releases (`n > 0`) preserve `a` with no guard obligation. -/
theorem rmutexUnlock_argGuarded_spec {A : Type*} (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat)
    (n : ℕ) (P : A → IProp) (R : A → Prop) (a : A) (hR : n = 0 → R a) :
    HoareUnit t
      (IProp.sep (isRMutex ℓ γ q (guardedInv P R)) (holdsArg γ t (n + 1) P a))
      (rmutexUnlock ℓ)
      (IProp.sep (isRMutex ℓ γ q (guardedInv P R)) (holdsArg γ t n P a)) := by
  cases n with
  | zero =>
    have hRa : R a := hR rfl
    refine Hoare.conseq ?_ (rmutexUnlock_held_one_spec t ℓ γ q (guardedInv P R))
      (fun _ ↦ Entails.refl _)
    refine IProp.sep_mono (Entails.refl _) ?_
    exact IProp.sep_mono (IProp.ex_intro a (IProp.pure_sep_intro hRa (Entails.refl _)))
      (Entails.refl _)
  | succ n' =>
    have hfr := Hoare.frame (rmutexUnlock_held_succ_spec t ℓ γ q n' (guardedInv P R)) (P a)
    refine Hoare.conseq ?_ hfr fun _ ↦ ?_
    · refine (IProp.sep_mono (Entails.refl _) (IProp.sep_comm (P a) _).mp).trans ?_
      exact (IProp.sep_assoc _ _ _).mpr
    · exact (IProp.sep_assoc _ _ _).mp.trans
        (IProp.sep_mono (Entails.refl _) (IProp.sep_comm _ _).mp)

/-- Uniform fixed-argument acquire specification for an unguarded existential invariant `IProp.ex P`
    (Section 3, line 836). -/
theorem rmutexLock_arg_spec {A : Type*} (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (n : ℕ)
    (P : A → IProp) (a : A) :
    HoareUnit t
      (IProp.sep (isRMutex ℓ γ q (IProp.ex P)) (holdsArg γ t n P a))
      (rmutexLock ℓ)
      (IProp.ex fun a' ↦
        IProp.sep (IProp.pure (0 < n → a' = a))
          (IProp.sep (isRMutex ℓ γ q (IProp.ex P)) (holdsArg γ t (n + 1) P a'))) := by
  cases n with
  | zero =>
    refine Hoare.conseq (Entails.refl _)
      (rmutexLock_held_zero_spec t ℓ γ q (IProp.ex P)) fun _ ↦ ?_
    refine Entails.mk fun k w r _ _ hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r_rm, r_ph, rfl, hrm, hph⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hph with ⟨r_ex, r_h, rfl, hex, hh⟩
    rcases (IProp.holds_ex _ _ _ _).mp hex with ⟨a', hP⟩
    refine (IProp.holds_ex _ _ _ _).mpr ⟨a', ?_⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨1, r_rm * (r_ex * r_h), (one_mul _).symm,
      (IProp.holds_pure _ _ _ _).mpr (fun h ↦ absurd h (Nat.lt_irrefl 0)), ?_⟩
    exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_rm, r_ex * r_h, rfl, hrm,
      (IProp.holds_sep _ _ _ _ _).mpr ⟨r_ex, r_h, rfl, hP, hh⟩⟩
  | succ n' =>
    have hfr := Hoare.frame (rmutexLock_held_pos_spec t ℓ γ q n' (IProp.ex P)) (P a)
    refine Hoare.conseq ?_ hfr fun _ ↦ ?_
    · refine (IProp.sep_mono (Entails.refl _) (IProp.sep_comm (P a) _).mp).trans ?_
      exact (IProp.sep_assoc _ _ _).mpr
    · refine IProp.ex_intro a (IProp.pure_sep_intro (fun _ ↦ rfl) ?_)
      exact (IProp.sep_assoc _ _ _).mp.trans
        (IProp.sep_mono (Entails.refl _) (IProp.sep_comm _ _).mp)

/-- Uniform fixed-argument release specification for an unguarded existential invariant `IProp.ex P`
    (Section 3, line 836). -/
theorem rmutexUnlock_arg_spec {A : Type*} (t : ThreadId) (ℓ : Loc) (γ : GName) (q : PosRat) (n : ℕ)
    (P : A → IProp) (a : A) :
    HoareUnit t
      (IProp.sep (isRMutex ℓ γ q (IProp.ex P)) (holdsArg γ t (n + 1) P a))
      (rmutexUnlock ℓ)
      (IProp.sep (isRMutex ℓ γ q (IProp.ex P)) (holdsArg γ t n P a)) := by
  cases n with
  | zero =>
    refine Hoare.conseq ?_ (rmutexUnlock_held_one_spec t ℓ γ q (IProp.ex P))
      (fun _ ↦ Entails.refl _)
    exact IProp.sep_mono (Entails.refl _)
      (IProp.sep_mono (IProp.ex_intro a (Entails.refl _)) (Entails.refl _))
  | succ n' =>
    have hfr := Hoare.frame (rmutexUnlock_held_succ_spec t ℓ γ q n' (IProp.ex P)) (P a)
    refine Hoare.conseq ?_ hfr fun _ ↦ ?_
    · refine (IProp.sep_mono (Entails.refl _) (IProp.sep_comm (P a) _).mp).trans ?_
      exact (IProp.sep_assoc _ _ _).mpr
    · exact (IProp.sep_assoc _ _ _).mp.trans
        (IProp.sep_mono (Entails.refl _) (IProp.sep_comm _ _).mp)

/-! ### Part 2: Figure 1 Running Example (`class C`) and Section 3 Specifications -/

/-- Non-atomic integer read-modify-write `ℓ += x` (`balance_a += x`, `balance_b += x`). -/
def addAssign (ℓ : Loc) (x : ℤ) : Cmd :=
  .letIn (.load ℓ) fun v ↦
    match v with
    | .int a => .store ℓ (.int (a + x))
    | _ => .fail

/-- Method `C::update_a(int x)` from Figure 1 (`main.tex`, lines 774–776):
    `mut.lock(); balance_a += x; mut.unlock();`. -/
def updateA (mtx balA : Loc) (x : ℤ) : Cmd :=
  Cmd.seq (rmutexLock mtx) (Cmd.seq (addAssign balA x) (rmutexUnlock mtx))

/-- Method `C::update_b(int x)` from Figure 1 (`main.tex`, lines 777–779):
    `mut.lock(); balance_b += x; mut.unlock();`. -/
def updateB (mtx balB : Loc) (x : ℤ) : Cmd :=
  Cmd.seq (rmutexLock mtx) (Cmd.seq (addAssign balB x) (rmutexUnlock mtx))

/-- Method `C::transfer(int x)` from Figure 1 (`main.tex`, lines 781–783):
    `mut.lock(); update_a(x); update_b(-x); mut.unlock();`. -/
def transfer (mtx balA balB : Loc) (x : ℤ) : Cmd :=
  Cmd.seq (rmutexLock mtx)
    (Cmd.seq (updateA mtx balA x) (Cmd.seq (updateB mtx balB (-x)) (rmutexUnlock mtx)))

/-- Running-example lock invariant parameterized by `(a, b)` (Section 3, line 838):
    `P(a, b) := balance_a ↦ a ∗ balance_b ↦ b`. -/
def classInv (balA balB : Loc) (ab : ℤ × ℤ) : IProp :=
  IProp.sep (IProp.pointsTo balA 1 (.int ab.1)) (IProp.pointsTo balB 1 (.int ab.2))

/-- Total-balance-preserving guarded invariant
    `∃ (a, b), ⌜a + b = total⌝ ∗ classInv balA balB (a, b)` for `class C` (Section 3, line 846). -/
def totalBalanceInv (balA balB : Loc) (total : ℤ) : IProp :=
  guardedInv (classInv balA balB) (fun ab ↦ ab.1 + ab.2 = total)

/-- Hoare specification for non-atomic `addAssign ℓ x`. -/
theorem addAssign_spec (t : ThreadId) (ℓ : Loc) (a x : ℤ) :
    HoareUnit t (IProp.pointsTo ℓ 1 (.int a)) (addAssign ℓ x)
      (IProp.pointsTo ℓ 1 (.int (a + x))) := by
  refine Hoare.letIn (Hoare.load t ℓ 1 (.int a)) fun v ↦ ?_
  refine Hoare.pure_elim fun hv ↦ ?_
  subst hv
  exact Hoare.store t ℓ (.int a) (.int (a + x))

/-- Helper: updating `balance_a += x` while holding `holdsArg γ t (n + 1) (classInv balA balB)
    (a, b)` under any lock invariant `Q`. -/
private theorem addAssign_balA_under_holdsArg (t : ThreadId) (mtx balA balB : Loc) (γ : GName)
    (q : PosRat) (Q : IProp) (n : ℕ) (a b x : ℤ) :
    HoareUnit t
      (IProp.sep (isRMutex mtx γ q Q) (holdsArg γ t (n + 1) (classInv balA balB) (a, b)))
      (addAssign balA x)
      (IProp.sep (isRMutex mtx γ q Q) (holdsArg γ t (n + 1) (classInv balA balB) (a + x, b))) := by
  let F := IProp.sep (isRMutex mtx γ q Q)
    (IProp.sep (IProp.pointsTo balB 1 (.int b)) (held γ t (n + 1)))
  have hfr := Hoare.frame (addAssign_spec t balA a x) F
  refine Hoare.conseq ?_ hfr fun _ ↦ ?_
  · refine Entails.mk fun k w r _ _ hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r_rm, r_ho, rfl, hrm, hho⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hho with ⟨r_ab, r_h, rfl, hab, hh⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hab with ⟨r_a, r_b, rfl, ha, hb⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a, r_rm * (r_b * r_h), ?_, ha, ?_⟩
    · ac_rfl
    · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_rm, r_b * r_h, rfl, hrm,
        (IProp.holds_sep _ _ _ _ _).mpr ⟨r_b, r_h, rfl, hb, hh⟩⟩
  · refine Entails.mk fun k w r _ _ hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r_a, r_F, rfl, ha, hF⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hF with ⟨r_rm, r_bh, rfl, hrm, hbh⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hbh with ⟨r_b, r_h, rfl, hb, hh⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_rm, (r_a * r_b) * r_h, ?_, hrm, ?_⟩
    · ac_rfl
    · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a * r_b, r_h, rfl,
        (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a, r_b, rfl, ha, hb⟩, hh⟩

/-- Helper: updating `balance_b += x` while holding `holdsArg γ t (n + 1) (classInv balA balB)
    (a, b)` under any lock invariant `Q`. -/
private theorem addAssign_balB_under_holdsArg (t : ThreadId) (mtx balA balB : Loc) (γ : GName)
    (q : PosRat) (Q : IProp) (n : ℕ) (a b x : ℤ) :
    HoareUnit t
      (IProp.sep (isRMutex mtx γ q Q) (holdsArg γ t (n + 1) (classInv balA balB) (a, b)))
      (addAssign balB x)
      (IProp.sep (isRMutex mtx γ q Q) (holdsArg γ t (n + 1) (classInv balA balB) (a, b + x))) := by
  let F := IProp.sep (isRMutex mtx γ q Q)
    (IProp.sep (IProp.pointsTo balA 1 (.int a)) (held γ t (n + 1)))
  have hfr := Hoare.frame (addAssign_spec t balB b x) F
  refine Hoare.conseq ?_ hfr fun _ ↦ ?_
  · refine Entails.mk fun k w r _ _ hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r_rm, r_ho, rfl, hrm, hho⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hho with ⟨r_ab, r_h, rfl, hab, hh⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hab with ⟨r_a, r_b, rfl, ha, hb⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_b, r_rm * (r_a * r_h), ?_, hb, ?_⟩
    · ac_rfl
    · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_rm, r_a * r_h, rfl, hrm,
        (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a, r_h, rfl, ha, hh⟩⟩
  · refine Entails.mk fun k w r _ _ hr ↦ ?_
    rcases (IProp.holds_sep _ _ _ _ _).mp hr with ⟨r_b, r_F, rfl, hb, hF⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hF with ⟨r_rm, r_ah, rfl, hrm, hah⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hah with ⟨r_a, r_h, rfl, ha, hh⟩
    refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_rm, (r_a * r_b) * r_h, ?_, hrm, ?_⟩
    · ac_rfl
    · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a * r_b, r_h, rfl,
        (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a, r_b, rfl, ha, hb⟩, hh⟩

/-- Helper: reconciling a fixed-argument postcondition when `n = 0` (argument ignored) or
    `n > 0` (argument equals the pre-call argument `a`). -/
private theorem holdsArg_post_of_fix {A : Type*} {mtx : Loc} {γ : GName} {q : PosRat} {Q : IProp}
    {t : ThreadId} {n : ℕ} {P : A → IProp} (f : A → A) {a a' : A}
    (hfix : 0 < n → a' = a) :
    Entails
      (IProp.sep (isRMutex mtx γ q Q) (holdsArg γ t n P (f a')))
      (IProp.sep (isRMutex mtx γ q Q) (holdsArg γ t n P (f a))) := by
  cases n with
  | zero => exact IProp.sep_mono (Entails.refl _) (holdsArg_zero_ignore _ _ _ _ _).mp
  | succ n' =>
    rw [hfix (Nat.succ_pos n')]
    exact Entails.refl _

/-- Specification of `C::update_a(x)` (Section 3, lines 841–845):
    `{mut ↦_q rmutex γ (∃ p, P p) ∗ holds γ t n P (a, b)} update_a(x)
     {mut ↦_q rmutex γ (∃ p, P p) ∗ holds γ t n P (a + x, b)}_t`. -/
theorem updateA_spec (t : ThreadId) (mtx balA balB : Loc) (γ : GName) (q : PosRat)
    (n : ℕ) (a b x : ℤ) :
    HoareUnit t
      (IProp.sep (isRMutex mtx γ q (IProp.ex (classInv balA balB)))
        (holdsArg γ t n (classInv balA balB) (a, b)))
      (updateA mtx balA x)
      (IProp.sep (isRMutex mtx γ q (IProp.ex (classInv balA balB)))
        (holdsArg γ t n (classInv balA balB) (a + x, b))) := by
  refine HoareUnit.seq (rmutexLock_arg_spec t mtx γ q n (classInv balA balB) (a, b)) ?_
  refine Hoare.ex_elim fun ab' ↦ ?_
  rcases ab' with ⟨a', b'⟩
  refine Hoare.pure_elim fun hfix ↦ ?_
  refine HoareUnit.seq
    (addAssign_balA_under_holdsArg t mtx balA balB γ q (IProp.ex (classInv balA balB)) n a' b' x) ?_
  refine Hoare.conseq (Entails.refl _)
    (rmutexUnlock_arg_spec t mtx γ q n (classInv balA balB) (a' + x, b')) fun _ ↦
    holdsArg_post_of_fix (fun p : ℤ × ℤ ↦ (p.1 + x, p.2)) hfix

/-- Specification of `C::update_b(x)` (Section 3, line 846):
    `{mut ↦_q rmutex γ (∃ p, P p) ∗ holds γ t n P (a, b)} update_b(x)
     {mut ↦_q rmutex γ (∃ p, P p) ∗ holds γ t n P (a, b + x)}_t`. -/
theorem updateB_spec (t : ThreadId) (mtx balA balB : Loc) (γ : GName) (q : PosRat)
    (n : ℕ) (a b x : ℤ) :
    HoareUnit t
      (IProp.sep (isRMutex mtx γ q (IProp.ex (classInv balA balB)))
        (holdsArg γ t n (classInv balA balB) (a, b)))
      (updateB mtx balB x)
      (IProp.sep (isRMutex mtx γ q (IProp.ex (classInv balA balB)))
        (holdsArg γ t n (classInv balA balB) (a, b + x))) := by
  refine HoareUnit.seq (rmutexLock_arg_spec t mtx γ q n (classInv balA balB) (a, b)) ?_
  refine Hoare.ex_elim fun ab' ↦ ?_
  rcases ab' with ⟨a', b'⟩
  refine Hoare.pure_elim fun hfix ↦ ?_
  refine HoareUnit.seq
    (addAssign_balB_under_holdsArg t mtx balA balB γ q (IProp.ex (classInv balA balB)) n a' b' x) ?_
  refine Hoare.conseq (Entails.refl _)
    (rmutexUnlock_arg_spec t mtx γ q n (classInv balA balB) (a', b' + x)) fun _ ↦
    holdsArg_post_of_fix (fun p : ℤ × ℤ ↦ (p.1, p.2 + x)) hfix

/-- Compositional specification of `C::transfer(x)` (Figure 1 and Section 3, line 846), proved
    directly by calling `updateA_spec` and `updateB_spec` reentrantly at count `n + 1`:
    `{mut ↦_q rmutex γ (∃ p, P p) ∗ holds γ t n P (a, b)} transfer(x)
     {mut ↦_q rmutex γ (∃ p, P p) ∗ holds γ t n P (a + x, b + (-x))}_t`. -/
theorem transfer_spec (t : ThreadId) (mtx balA balB : Loc) (γ : GName) (q : PosRat)
    (n : ℕ) (a b x : ℤ) :
    HoareUnit t
      (IProp.sep (isRMutex mtx γ q (IProp.ex (classInv balA balB)))
        (holdsArg γ t n (classInv balA balB) (a, b)))
      (transfer mtx balA balB x)
      (IProp.sep (isRMutex mtx γ q (IProp.ex (classInv balA balB)))
        (holdsArg γ t n (classInv balA balB) (a + x, b + (-x)))) := by
  refine HoareUnit.seq (rmutexLock_arg_spec t mtx γ q n (classInv balA balB) (a, b)) ?_
  refine Hoare.ex_elim fun ab' ↦ ?_
  rcases ab' with ⟨a', b'⟩
  refine Hoare.pure_elim fun hfix ↦ ?_
  refine HoareUnit.seq (updateA_spec t mtx balA balB γ q (n + 1) a' b' x) ?_
  refine HoareUnit.seq (updateB_spec t mtx balA balB γ q (n + 1) (a' + x) b' (-x)) ?_
  refine Hoare.conseq (Entails.refl _)
    (rmutexUnlock_arg_spec t mtx γ q n (classInv balA balB) (a' + x, b' + (-x))) fun _ ↦
    holdsArg_post_of_fix (fun p : ℤ × ℤ ↦ (p.1 + x, p.2 + (-x))) hfix

/-- Reentrant specification of `C::update_a(x)` under ANY guarded invariant `guardedInv P R`:
    whenever `n > 0`, `update_a` updates `(a, b) ↦ (a + x, b)` without requiring `R` to hold on
    either the pre-state or the intermediate post-state. -/
theorem updateA_reentrant_guarded_spec (t : ThreadId) (mtx balA balB : Loc) (γ : GName)
    (q : PosRat) (n : ℕ) (R : ℤ × ℤ → Prop) (a b x : ℤ) (hn : 0 < n) :
    HoareUnit t
      (IProp.sep (isRMutex mtx γ q (guardedInv (classInv balA balB) R))
        (holdsArg γ t n (classInv balA balB) (a, b)))
      (updateA mtx balA x)
      (IProp.sep (isRMutex mtx γ q (guardedInv (classInv balA balB) R))
        (holdsArg γ t n (classInv balA balB) (a + x, b))) := by
  refine HoareUnit.seq (rmutexLock_argGuarded_spec t mtx γ q n (classInv balA balB) R (a, b)) ?_
  refine Hoare.ex_elim fun ab' ↦ ?_
  rcases ab' with ⟨a', b'⟩
  refine Hoare.pure_elim fun hfix ↦ ?_
  have heq := hfix.1 hn
  have ha : a' = a := (Prod.mk.inj heq).1
  have hb : b' = b := (Prod.mk.inj heq).2
  subst a'; subst b'
  refine HoareUnit.seq
    (addAssign_balA_under_holdsArg t mtx balA balB γ q
      (guardedInv (classInv balA balB) R) n a b x) ?_
  exact rmutexUnlock_argGuarded_spec t mtx γ q n (classInv balA balB) R (a + x, b)
    (fun h0 ↦ absurd h0 (Nat.ne_of_gt hn))

/-- Reentrant specification of `C::update_b(x)` under ANY guarded invariant `guardedInv P R`:
    whenever `n > 0`, `update_b` updates `(a, b) ↦ (a, b + x)` without requiring `R`. -/
theorem updateB_reentrant_guarded_spec (t : ThreadId) (mtx balA balB : Loc) (γ : GName)
    (q : PosRat) (n : ℕ) (R : ℤ × ℤ → Prop) (a b x : ℤ) (hn : 0 < n) :
    HoareUnit t
      (IProp.sep (isRMutex mtx γ q (guardedInv (classInv balA balB) R))
        (holdsArg γ t n (classInv balA balB) (a, b)))
      (updateB mtx balB x)
      (IProp.sep (isRMutex mtx γ q (guardedInv (classInv balA balB) R))
        (holdsArg γ t n (classInv balA balB) (a, b + x))) := by
  refine HoareUnit.seq (rmutexLock_argGuarded_spec t mtx γ q n (classInv balA balB) R (a, b)) ?_
  refine Hoare.ex_elim fun ab' ↦ ?_
  rcases ab' with ⟨a', b'⟩
  refine Hoare.pure_elim fun hfix ↦ ?_
  have heq := hfix.1 hn
  have ha : a' = a := (Prod.mk.inj heq).1
  have hb : b' = b := (Prod.mk.inj heq).2
  subst a'; subst b'
  refine HoareUnit.seq
    (addAssign_balB_under_holdsArg t mtx balA balB γ q
      (guardedInv (classInv balA balB) R) n a b x) ?_
  exact rmutexUnlock_argGuarded_spec t mtx γ q n (classInv balA balB) R (a, b + x)
    (fun h0 ↦ absurd h0 (Nat.ne_of_gt hn))

/-- Total-balance preservation specification for `C::transfer(x)` (Section 3, line 846):
    for EVERY reentrancy count `n : ℕ` (including `n = 0`), `transfer` preserves the global lock
    invariant `balance_a + balance_b = total` while invoking `updateA` and `updateB` reentrantly
    across the intermediate state `(a' + x, b')` where `balance_a + balance_b` temporarily differs
    from `total`. -/
theorem transfer_preserves_totalBalance_spec (t : ThreadId) (mtx balA balB : Loc) (γ : GName)
    (q : PosRat) (n : ℕ) (total a b x : ℤ) :
    HoareUnit t
      (IProp.sep (isRMutex mtx γ q (totalBalanceInv balA balB total))
        (holdsArg γ t n (classInv balA balB) (a, b)))
      (transfer mtx balA balB x)
      (IProp.sep (isRMutex mtx γ q (totalBalanceInv balA balB total))
        (holdsArg γ t n (classInv balA balB) (a + x, b + (-x)))) := by
  refine HoareUnit.seq
    (rmutexLock_argGuarded_spec t mtx γ q n (classInv balA balB)
      (fun ab ↦ ab.1 + ab.2 = total) (a, b)) ?_
  refine Hoare.ex_elim fun ab' ↦ ?_
  rcases ab' with ⟨a', b'⟩
  refine Hoare.pure_elim fun hfix ↦ ?_
  refine HoareUnit.seq
    (updateA_reentrant_guarded_spec t mtx balA balB γ q (n + 1)
      (fun ab ↦ ab.1 + ab.2 = total) a' b' x (Nat.succ_pos n)) ?_
  refine HoareUnit.seq
    (updateB_reentrant_guarded_spec t mtx balA balB γ q (n + 1)
      (fun ab ↦ ab.1 + ab.2 = total) (a' + x) b' (-x) (Nat.succ_pos n)) ?_
  have hsum : n = 0 → (a' + x) + (b' + (-x)) = total := fun h0 ↦ by
    have hR : a' + b' = total := hfix.2 h0
    omega
  refine Hoare.conseq (Entails.refl _)
    (rmutexUnlock_argGuarded_spec t mtx γ q n (classInv balA balB)
      (fun ab ↦ ab.1 + ab.2 = total) (a' + x, b' + (-x)) hsum) fun _ ↦
    holdsArg_post_of_fix (fun p : ℤ × ℤ ↦ (p.1 + x, p.2 + (-x))) hfix.1

/-! ### Part 3: Concrete Two-Thread Concurrent Adequacy and Non-Vacuity Witnesses -/

/-- Concrete three-location initial physical heap for `class C`:
    `0 ↦ balance_a (a₀)`, `1 ↦ balance_b (b₀)`, `2 ↦ mut (.rmutex none)`. -/
def twoAccountHeap (a₀ b₀ : ℤ) : Heap :=
  Function.update
    (Function.update
      (Function.update (fun _ ↦ none) 0 (some (.int a₀)))
      1 (some (.int b₀)))
    2 (some (.rmutex none))

/-- Lookup values of `twoAccountHeap`. -/
theorem twoAccountHeap_lookups (a₀ b₀ : ℤ) :
    twoAccountHeap a₀ b₀ 0 = some (.int a₀) ∧
    twoAccountHeap a₀ b₀ 1 = some (.int b₀) ∧
    twoAccountHeap a₀ b₀ 2 = some (.rmutex none) := by
  simp [twoAccountHeap]

/-- Concrete step-indexed world family holding recursive mutex invariant `γ = 0` at location `2`
    protecting `totalBalanceInv 0 1 (a₀ + b₀)`. -/
def twoAccountWorld (a₀ b₀ : ℤ) (n : ℕ) : World (n + 1) :=
  worldExtend (worldEmpty (n + 1)) 0 (rmutexInv 2 0 (totalBalanceInv 0 1 (a₀ + b₀)))

/-- Splitting `RMutexStateRA.allZeroFrags` into thread `0`, thread `1`, and the remaining pool. -/
private theorem allZeroFrags_split_two :
    RMutexStateRA.allZeroFrags =
      RMutexStateRA.fragElem 0 0 *
        (RMutexStateRA.fragElem 1 0 *
          RMutexStateRA.zeroPoolExcept
            (insert (1 : ThreadId) (insert (0 : ThreadId) (∅ : Set ThreadId)))) := by
  have h0 := @RMutexStateRA.split_zeroPool (∅ : Set ThreadId)
    (fun x ↦ isFalse (Set.notMem_empty x)) 0 (Set.notMem_empty 0)
  have h1 := @RMutexStateRA.split_zeroPool (insert (0 : ThreadId) (∅ : Set ThreadId))
    (fun x ↦ if h : x = 0 then isTrue (Or.inl h) else
      isFalse (fun hx ↦ hx.elim h (Set.notMem_empty x)))
    1 (by simp)
  rw [RMutexStateRA.allZeroFrags_eq_zeroPoolExcept_empty, h0, h1]
  congr 2
  exact congrArg (@RMutexStateRA.zeroPoolExcept _) (funext fun _ ↦ Subsingleton.elim _ _)

/-- Helper: `RMutexStateRA.allZeroFrags` splits out `fragElem t 0` for any thread `t`. -/
private theorem allZeroFrags_split_any (t : ThreadId) :
    ∃ rest : RMutexStateRA, RMutexStateRA.allZeroFrags = RMutexStateRA.fragElem t 0 * rest := by
  refine ⟨@RMutexStateRA.zeroPoolExcept (insert t ∅)
      (fun x ↦ if h : x = t then isTrue (Or.inl h) else
        isFalse (fun hx ↦ hx.elim h (Set.notMem_empty x))), ?_⟩
  rw [RMutexStateRA.allZeroFrags_eq_zeroPoolExcept_empty]
  exact @RMutexStateRA.split_zeroPool (∅ : Set ThreadId)
    (fun x ↦ isFalse (Set.notMem_empty x)) t (Set.notMem_empty t)

/-- Helper: concrete 3-location heap has trivial `rmutexHandle` and `rmutexState` components. -/
private theorem three_heap_ghost_one (a₀ b₀ : ℤ) :
    (Resource.singletonHeap 2 1 (.rmutex none) *
      (Resource.singletonHeap 1 1 (.int b₀) *
        (Resource.singletonHeap 0 1 (.int a₀) * 1))).rmutexHandle 0 = 1 ∧
    (Resource.singletonHeap 2 1 (.rmutex none) *
      (Resource.singletonHeap 1 1 (.int b₀) *
        (Resource.singletonHeap 0 1 (.int a₀) * 1))).rmutexState 0 = 1 := by
  constructor
  · rw [Resource.rmutexHandle_mul, Resource.rmutexHandle_mul, Resource.rmutexHandle_mul,
      Resource.rmutexHandle_one, (Resource.singletonHeap_ghost 2 1 (.rmutex none) 0).1,
      (Resource.singletonHeap_ghost 1 1 (.int b₀) 0).1,
      (Resource.singletonHeap_ghost 0 1 (.int a₀) 0).1, FracAgree.one_eq_empty,
      FracAgree.empty_mul, FracAgree.empty_mul, FracAgree.empty_mul]
  · rw [Resource.rmutexState_mul, Resource.rmutexState_mul, Resource.rmutexState_mul,
      Resource.rmutexState_one, (Resource.singletonHeap_ghost 2 1 (.rmutex none) 0).2.1,
      (Resource.singletonHeap_ghost 1 1 (.int b₀) 0).2.1,
      (Resource.singletonHeap_ghost 0 1 (.int a₀) 0).2.1, mul_one, mul_one, mul_one]

/-- Fast `CommMonoid` rearrangement helper avoiding `isDefEq` unfolding on concrete `Resource`s. -/
private theorem mul_rearr_lock_contradiction {M : Type*} [CommMonoid M]
    (r0_rm r_f0 s0 r_pl spl r1_rm r_f1 s1 r_pt r_au s_a r_rest : M) :
    r0_rm * (r_f0 * s0) * (r_pl * spl) * (r1_rm * (r_f1 * s1)) *
      (r_pt * (r_au * s_a) * r_rest) =
    r_au * (r_f0 * (r_f1 * r_pl)) *
      (r0_rm * s0 * spl * r1_rm * s1 * r_pt * s_a * r_rest) := by
  ac_rfl

/-- Concrete end-to-end two-thread concurrent adequacy theorem for Figure 1 (`class C`):
    starting from the concrete three-location physical heap `twoAccountHeap a₀ b₀`
    (`balance_a = a₀`, `balance_b = b₀`, `mut = .rmutex none`), let thread `0` run
    `transfer 2 0 1 x₁` and thread `1` concurrently run `transfer 2 0 1 x₂` (each acquiring `mut`,
    reentrantly calling `updateA` and `updateB`, and releasing `mut`). Then under ANY fine-grained
    interleaving `trace` of `threadPoolLTS 2`:
    1. Every reachable configuration `cfg` is memory-safe (`ThreadPoolNotStuck cfg`).
    2. Whenever both threads terminate, the final physical heap stores integers `a', b'` at
       `balance_a` (loc `0`) and `balance_b` (loc `1`) satisfying `a' + b' = a₀ + b₀`. -/
theorem concurrent_transfers_preserve_total_balance (a₀ b₀ x₁ x₂ : ℤ)
    {trace : List (Fin 2)} {cfg : ThreadPoolConfig 2}
    (hmtr : (threadPoolLTS 2).MTr
      ⟨fun i : Fin 2 ↦ i.val,
        fun i : Fin 2 ↦ if i = 0 then transfer 2 0 1 x₁ else transfer 2 0 1 x₂,
        twoAccountHeap a₀ b₀⟩ trace cfg) :
    ThreadPoolNotStuck cfg ∧
    (∀ v₀ v₁ : Val, cfg.cmds 0 = .ret v₀ → cfg.cmds 1 = .ret v₁ →
      ∃ a' b' : ℤ,
        cfg.heap 0 = some (.int a') ∧ cfg.heap 1 = some (.int b') ∧ a' + b' = a₀ + b₀) := by
  let S₀₁ : Set ThreadId := insert (1 : ThreadId) (insert (0 : ThreadId) ∅)
  let Inv := totalBalanceInv 0 1 (a₀ + b₀)
  let RInv := rmutexInv 2 0 Inv
  let q := PosRat.half 1
  let poolP : IProp := rmutexZeroPool 0 S₀₁
  let P0 : IProp :=
    IProp.sep (IProp.sep (isRMutex 2 0 q Inv) (holdsArg 0 0 0 (classInv 0 1) (0, 0))) poolP
  let P1 : IProp := IProp.sep (isRMutex 2 0 q Inv) (holdsArg 0 1 0 (classInv 0 1) (0, 0))
  let Q0 : Val → IProp := fun _ ↦
    IProp.sep
      (IProp.sep (isRMutex 2 0 q Inv) (holdsArg 0 0 0 (classInv 0 1) (0 + x₁, 0 + (-x₁)))) poolP
  let Q1 : Val → IProp := fun _ ↦
    IProp.sep (isRMutex 2 0 q Inv) (holdsArg 0 1 0 (classInv 0 1) (0 + x₂, 0 + (-x₂)))
  let P : Fin 2 → IProp := fun i ↦ if i = 0 then P0 else P1
  let Q : Fin 2 → Val → IProp := fun i ↦ if i = 0 then Q0 else Q1
  let r_h0 := Resource.singletonRMutexHandle 0 q 2
  let r_f0 := Resource.singletonRMutexState 0 (RMutexStateRA.fragElem 0 0)
  let r_f1 := Resource.singletonRMutexState 0 (RMutexStateRA.fragElem 1 0)
  let r_pl := Resource.singletonRMutexState 0 (RMutexStateRA.zeroPoolExcept S₀₁)
  let r₀ : Fin 2 → Resource := fun i ↦ if i = 0 then (r_h0 * r_f0) * r_pl else r_h0 * r_f1
  let r_pt0 := Resource.singletonHeap 0 1 (.int a₀)
  let r_pt1 := Resource.singletonHeap 1 1 (.int b₀)
  let r_pt2 := Resource.singletonHeap 2 1 (.rmutex none)
  let r_auth := Resource.singletonRMutexState 0 (RMutexStateRA.authElem none)
  let r_inv₀ := r_pt2 * (r_auth * (r_pt0 * r_pt1))
  -- 1. Hoare triples for both threads.
  have hhoare : ∀ i : Fin 2,
      Hoare i.val (P i) (if i = 0 then transfer 2 0 1 x₁ else transfer 2 0 1 x₂) (Q i) := by
    rintro ⟨i, hi⟩
    match i with
    | 0 =>
      simpa [P, Q, P0, Q0] using
        Hoare.frame (transfer_preserves_totalBalance_spec 0 2 0 1 0 q 0 (a₀ + b₀) 0 0 x₁) poolP
    | 1 =>
      simpa [P, Q, P1, Q1] using
        transfer_preserves_totalBalance_spec 1 2 0 1 0 q 0 (a₀ + b₀) 0 0 x₂
    | i + 2 => omega
  -- 2. World well-formedness and initial `ValidWorld`.
  have hwf₀ : ∀ n : ℕ, WorldWF (twoAccountWorld a₀ b₀ n) :=
    fun n ↦ worldWF_extend (worldWF_empty (n + 1)) 0 RInv
  have hvw₀ : ∀ n : ℕ, ValidWorld ({0} : Finset GName) (twoAccountWorld a₀ b₀ n) r_inv₀ := by
    intro n
    have hsat : RInv.holds n (worldTruncOne (worldEmpty (n + 1))) r_inv₀ := by
      refine (holds_rmutexInv 2 0 Inv n _ r_inv₀).mpr ((IProp.holds_or _ _ _ _ _).mpr (Or.inl ?_))
      refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_pt2, r_auth * (r_pt0 * r_pt1), rfl,
        (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩, ?_⟩
      refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_auth, r_pt0 * r_pt1, rfl,
        (holds_rmutexAuth _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩, ?_⟩
      refine (IProp.holds_ex _ _ _ _).mpr ⟨(a₀, b₀), ?_⟩
      refine (IProp.holds_sep _ _ _ _ _).mpr ⟨1, r_pt0 * r_pt1, (one_mul _).symm,
        (IProp.holds_pure _ _ _ _).mpr rfl, ?_⟩
      exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_pt0, r_pt1, rfl,
        (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩,
        (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩
    have halloc := ValidWorld.allocInv RInv (worldWF_empty (n + 1))
      (validWorld_empty (n + 1)) (Finset.notMem_empty 0) hsat
    simpa [twoAccountWorld, mul_one] using halloc.2.2.2
  -- 3. Preconditions hold at initial world and resources.
  have hinit : ∀ (i : Fin 2) (n : ℕ), (P i).holds (n + 1) (twoAccountWorld a₀ b₀ n) (r₀ i) := by
    rintro ⟨i, hi⟩ n
    have hknow : (IProp.knowInv 0 RInv).holds (n + 1) (twoAccountWorld a₀ b₀ n) 1 :=
      (IProp.holds_knowInv_succ 0 RInv n _ 1).mpr (worldExtend_self (worldEmpty (n + 1)) 0 RInv)
    have hrm_ok : (isRMutex 2 0 q Inv).holds (n + 1) (twoAccountWorld a₀ b₀ n) r_h0 :=
      (holds_isRMutex 2 0 q Inv _ _ _).mpr <|
        (IProp.holds_sep _ _ _ _ _).mpr ⟨1, r_h0, (one_mul r_h0).symm, hknow,
          IProp.holds_ownRes_self _ _ _⟩
    match i with
    | 0 =>
      change P0.holds (n + 1) (twoAccountWorld a₀ b₀ n) ((r_h0 * r_f0) * r_pl)
      refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_h0 * r_f0, r_pl, rfl, ?_,
        (holds_rmutexZeroPool _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩
      exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_h0, r_f0, rfl, hrm_ok,
        (holds_held _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩
    | 1 =>
      change P1.holds (n + 1) (twoAccountWorld a₀ b₀ n) (r_h0 * r_f1)
      exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_h0, r_f1, rfl, hrm_ok,
        (holds_held _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩
    | i + 2 => omega
  -- 4. Heap allocation validity and `HeapMatches` for the 3-cell physical heap.
  have ha0 := HeapMatches.alloc_singleton (ℓ := 0) (v := .int a₀) URA.valid_one
    (heapMatches_one (fun _ ↦ none)) rfl
  have ha1 := HeapMatches.alloc_singleton (ℓ := 1) (v := .int b₀) ha0.1 ha0.2 (by simp)
  have ha2 := HeapMatches.alloc_singleton (ℓ := 2) (v := .rmutex none) ha1.1 ha1.2 (by simp)
  have hprod : ∏ i : Fin 2, r₀ i = ((r_h0 * r_f0) * r_pl) * (r_h0 * r_f1) := by
    simp [Fin.prod_univ_two, r₀]
  have hv_all : URA.Valid ((∏ i : Fin 2, r₀ i) * r_inv₀) := by
    have hgh := three_heap_ghost_one a₀ b₀
    have hv_rm := Resource.valid_alloc_rmutex_fresh (γ := 0) (ℓ := 2) ha2.1 hgh.1 hgh.2
    rw [hprod]
    have hq : r_h0 * r_h0 = Resource.singletonRMutexHandle 0 1 2 := by
      rw [← Resource.singletonRMutexHandle_add, PosRat.half_add_half]
    have hst : r_auth * (r_f0 * (r_f1 * r_pl)) =
        Resource.singletonRMutexState 0
          (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags) := by
      rw [Resource.singletonRMutexState_mul, allZeroFrags_split_two,
        Resource.singletonRMutexState_mul, Resource.singletonRMutexState_mul]
    have heq : ((r_h0 * r_f0) * r_pl) * (r_h0 * r_f1) * r_inv₀ =
        Resource.singletonRMutexHandle 0 1 2 *
          Resource.singletonRMutexState 0
            (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags) *
          (r_pt2 * (r_pt1 * (r_pt0 * 1))) := by
      rw [← hq, ← hst]
      simp only [r_inv₀, mul_one]
      ac_rfl
    rwa [heq]
  have hm_all : HeapMatches ((∏ i : Fin 2, r₀ i) * r_inv₀) (twoAccountHeap a₀ b₀) := by
    refine HeapMatches.of_heap_eq ?_ ha2.2
    funext ℓ'
    rw [hprod]
    simp only [Resource.heap_mul, r_inv₀, r_h0, r_f0, r_f1, r_pl, r_auth,
      Resource.heap_singletonRMutexHandle, Resource.heap_singletonRMutexState,
      Resource.heap_one, FracAgree.empty_mul, FracAgree.mul_empty]
    ac_rfl
  have hf₀ : HeapFinite (twoAccountHeap a₀ b₀) :=
    ((heapFinite_empty.update 0 _).update 1 _).update 2 _
  -- 5. Invoke `concurrent_adequacy_with_world` and extract concrete heap total-balance invariant!
  rcases concurrent_adequacy_with_world (twoAccountWorld a₀ b₀) hhoare hwf₀ hvw₀ hinit
      hv_all hm_all hf₀ hmtr with ⟨hns, hterm⟩
  refine ⟨hns, fun v₀ v₁ hret0 hret1 ↦ ?_⟩
  let vs : Fin 2 → Val := fun i ↦ if i = 0 then v₀ else v₁
  have hret : ∀ i : Fin 2, cfg.cmds i = .ret (vs i) := by
    rintro ⟨i, hi⟩
    match i with
    | 0 => simpa [vs] using hret0
    | 1 => simpa [vs] using hret1
    | i + 2 => omega
  rcases hterm vs hret with ⟨act', w', r', r_inv', hwf', hvw', hv', hm', hQ'⟩
  have hQ0 : (Q0 v₀).holds 1 w' (r' 0) := by simpa [Q, vs] using hQ' 0
  have hQ1 : (Q1 v₁).holds 1 w' (r' 1) := by simpa [Q, vs] using hQ' 1
  rcases (IProp.holds_sep _ _ _ _ _).mp hQ0 with ⟨r0_mh, r0_pl, hr0_eq, h0_mh, h0_pl⟩
  rcases (IProp.holds_sep _ _ _ _ _).mp h0_mh with ⟨r0_rm, r0_ho, hr0_mh, h0_rm, h0_ho⟩
  rcases (IProp.holds_sep _ _ _ _ _).mp ((holds_isRMutex _ _ _ _ _ _ _).mp h0_rm) with
    ⟨r0_k, r0_ha, _, h0_k, _⟩
  rcases (holds_held _ _ _ _ _ _).mp h0_ho with ⟨s0, hs0⟩
  rcases (holds_rmutexZeroPool _ _ _ _ _).mp h0_pl with ⟨spl, hspl⟩
  rcases (IProp.holds_sep _ _ _ _ _).mp hQ1 with ⟨r1_rm, r1_ho, hr1_eq, _, h1_ho⟩
  rcases (holds_held _ _ _ _ _ _).mp h1_ho with ⟨s1, hs1⟩
  have hγw : w' 0 = some (predOfIProp RInv 0) :=
    (IProp.holds_knowInv_succ 0 RInv 0 w' r0_k).mp h0_k
  rcases ValidWorld.openInv hvw' hγw with ⟨r_γ, r_inv_rest, hinv_split, hinv_sat, _⟩
  rw [predHead_predOfIProp] at hinv_sat
  rcases (IProp.holds_or _ _ _ _ _).mp ((holds_rmutexInv _ _ _ _ _ _).mp hinv_sat) with
    hfree | hbusy
  · -- Unlocked: extract `balance_a ↦ a'`, `balance_b ↦ b'`, and `a' + b' = a₀ + b₀`!
    rcases (IProp.holds_sep _ _ _ _ _).mp hfree with ⟨r_pt, r_ap, rfl, _, hap⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hap with ⟨r_a, r_I, rfl, _, hI⟩
    rcases (IProp.holds_ex _ _ _ _).mp hI with ⟨⟨a', b'⟩, hab'⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hab' with ⟨r_R, r_ab, rfl, hR, hab⟩
    have hsum' : a' + b' = a₀ + b₀ := (IProp.holds_pure _ _ _ _).mp hR
    rcases (IProp.holds_sep _ _ _ _ _).mp hab with ⟨r_a', r_b', rfl, ha', hb'⟩
    rcases (IProp.holds_pointsTo _ _ _ _ _ _).mp ha' with ⟨sa', rfl⟩
    rcases (IProp.holds_pointsTo _ _ _ _ _ _).mp hb' with ⟨sb', rfl⟩
    have htot_a : (∏ i : Fin 2, r' i) * r_inv' =
        Resource.singletonHeap 0 1 (.int a') *
          ((∏ i : Fin 2, r' i) * (r_pt * (r_a * (r_R * (sa' *
            (Resource.singletonHeap 1 1 (.int b') * sb')))) * r_inv_rest)) := by
      rw [hinv_split]; ac_rfl
    have htot_b : (∏ i : Fin 2, r' i) * r_inv' =
        Resource.singletonHeap 1 1 (.int b') *
          ((∏ i : Fin 2, r' i) * (r_pt * (r_a * (r_R * ((Resource.singletonHeap 0 1 (.int a') *
            sa') * sb'))) * r_inv_rest)) := by
      rw [hinv_split]; ac_rfl
    refine ⟨a', b',
      HeapMatches.lookup_singleton (htot_a ▸ hv') (htot_a ▸ hm'),
      HeapMatches.lookup_singleton (htot_b ▸ hv') (htot_b ▸ hm'),
      hsum'⟩
  · -- Locked by `(t_own, k)`: impossible since threads `0`, `1`, and `S₀₁ᶜ` all hold count `0`!
    rcases (IProp.holds_ex _ _ _ _).mp hbusy with ⟨⟨t_own, k⟩, hpair⟩
    rcases (IProp.holds_sep _ _ _ _ _).mp hpair with ⟨r_pt, r_a, rfl, _, ha⟩
    rcases (holds_rmutexAuth _ _ _ _ _).mp ha with ⟨s_a, rfl⟩
    rcases allZeroFrags_split_any t_own with ⟨rest_frag, hsplit_any⟩
    have hv_prod : (∏ i : Fin 2, r' i) * r_inv' =
        Resource.singletonRMutexState 0 (RMutexStateRA.authElem (some (t_own, k))) *
          Resource.singletonRMutexState 0 (RMutexStateRA.fragElem t_own 0) *
          (Resource.singletonRMutexState 0 rest_frag *
            (r0_rm * s0 * spl * r1_rm * s1 * r_pt * s_a * r_inv_rest)) := by
      have hfin2 : ∏ i : Fin 2, r' i = r' 0 * r' 1 := Fin.prod_univ_two r'
      rw [hfin2, hr0_eq, hr0_mh, hs0, hspl, hr1_eq, hs1, hinv_split]
      have hcomb : r_f0 * (r_f1 * r_pl) =
          Resource.singletonRMutexState 0 (RMutexStateRA.fragElem t_own 0) *
            Resource.singletonRMutexState 0 rest_frag := by
        change Resource.singletonRMutexState 0 (RMutexStateRA.fragElem 0 0) *
            (Resource.singletonRMutexState 0 (RMutexStateRA.fragElem 1 0) *
              Resource.singletonRMutexState 0 (RMutexStateRA.zeroPoolExcept
                (insert (1 : ThreadId) (insert (0 : ThreadId) (∅ : Set ThreadId))))) = _
        rw [← Resource.singletonRMutexState_mul, ← Resource.singletonRMutexState_mul,
          ← allZeroFrags_split_two, hsplit_any, Resource.singletonRMutexState_mul]
      rw [mul_rearr_lock_contradiction r0_rm r_f0 s0 r_pl spl r1_rm r_f1 s1 r_pt _ s_a r_inv_rest,
        hcomb]
      simp only [mul_assoc]
    have hγ := Resource.valid_rmutexState (hv_prod ▸ hv') 0
    simp only [Resource.rmutexState_mul, Resource.rmutexState_singletonRMutexState,
      ↓reduceIte] at hγ
    have hsub : URA.Valid (RMutexStateRA.authElem (some (t_own, k)) *
        RMutexStateRA.fragElem t_own 0) := URA.valid_of_mul_left hγ
    exact False.elim (RMutexStateRA.owner_ne_of_frag_zero hsub rfl)

/-- Unconditional non-degenerate joint-hypothesis witness confirming that our recursive mutex
    predicates (`isRMutex`, `holds`, `holdsArg`), world/resource invariants (`WorldWF`,
    `ValidWorld`, `URA.Valid`, `HeapMatches`), and concrete states at both `n = 0` (unlocked, two
    distinct threads `0 ≠ 1`) and `n = 2` (reentrantly locked twice by thread `0`, while thread `1`
    holds count `0`) are jointly inhabited on distinct locations `0, 1, 2`. -/
theorem recursive_mutex_nonvacuity_witness :
    let Inv := totalBalanceInv 0 1 150
    let q := PosRat.half 1
    -- (1) Unlocked state (`n = 0`) with two distinct threads `0 ≠ 1` sharing `mut = 2`
    (∃ (w : World 3) (r0 r1 r_inv : Resource),
      WorldWF w ∧ ValidWorld ({0} : Finset GName) w r_inv ∧
      URA.Valid (r0 * r1 * r_inv) ∧ HeapMatches (r0 * r1 * r_inv) (twoAccountHeap 100 50) ∧
      (IProp.sep (isRMutex 2 0 q Inv) (holdsArg 0 0 0 (classInv 0 1) (100, 50))).holds 3 w r0 ∧
      (IProp.sep (isRMutex 2 0 q Inv) (holdsArg 0 1 0 (classInv 0 1) (100, 50))).holds 3 w r1) ∧
    -- (2) Reentrantly locked state (`n = 2 > 0`) held twice by thread `0`, with thread `1` at `0`
    (∃ (w : World 3) (r0 r1 r_inv : Resource),
      WorldWF w ∧ ValidWorld ({0} : Finset GName) w r_inv ∧
      URA.Valid (r0 * r1 * r_inv) ∧
      (IProp.sep (isRMutex 2 0 q Inv) (holdsArg 0 0 2 (classInv 0 1) (100, 50))).holds 3 w r0 ∧
      (IProp.sep (isRMutex 2 0 q Inv) (holdsArg 0 1 0 (classInv 0 1) (0, 0))).holds 3 w r1) := by
  let Inv := totalBalanceInv 0 1 150
  let RInv := rmutexInv 2 0 Inv
  let q := PosRat.half 1
  let w := twoAccountWorld 100 50 2
  have hwf : WorldWF w := worldWF_extend (worldWF_empty 3) 0 RInv
  have hknow : (IProp.knowInv 0 RInv).holds 3 w 1 :=
    (IProp.holds_knowInv_succ 0 RInv 2 w 1).mpr (worldExtend_self (worldEmpty 3) 0 RInv)
  let r_h := Resource.singletonRMutexHandle 0 q 2
  have hrm_ok : (isRMutex 2 0 q Inv).holds 3 w r_h :=
    (holds_isRMutex 2 0 q Inv 3 w r_h).mpr <|
      (IProp.holds_sep _ _ _ _ _).mpr ⟨1, r_h, (one_mul r_h).symm, hknow,
        IProp.holds_ownRes_self _ _ _⟩
  let r_pt0 := Resource.singletonHeap 0 1 (.int 100)
  let r_pt1 := Resource.singletonHeap 1 1 (.int 50)
  let r_pt2_free := Resource.singletonHeap 2 1 (.rmutex none)
  let r_pt2_held := Resource.singletonHeap 2 1 (.rmutex (some (0, 1)))
  let r_a_free := Resource.singletonRMutexState 0 (RMutexStateRA.authElem none)
  let r_a_held := Resource.singletonRMutexState 0 (RMutexStateRA.authElem (some (0, 1)))
  let r_f0_0 := Resource.singletonRMutexState 0 (RMutexStateRA.fragElem 0 0)
  let r_f0_2 := Resource.singletonRMutexState 0 (RMutexStateRA.fragElem 0 2)
  let r_f1_0 := Resource.singletonRMutexState 0 (RMutexStateRA.fragElem 1 0)
  let S₀₁ : Set ThreadId := insert (1 : ThreadId) (insert (0 : ThreadId) ∅)
  let r_pl := Resource.singletonRMutexState 0 (RMutexStateRA.zeroPoolExcept S₀₁)
  have ha0 := HeapMatches.alloc_singleton (ℓ := 0) (v := .int 100) URA.valid_one
    (heapMatches_one (fun _ ↦ none)) rfl
  have ha1 := HeapMatches.alloc_singleton (ℓ := 1) (v := .int 50) ha0.1 ha0.2 (by simp)
  have ha2 := HeapMatches.alloc_singleton (ℓ := 2) (v := .rmutex none) ha1.1 ha1.2 (by simp)
  have hgh := three_heap_ghost_one 100 50
  have hv_init := Resource.valid_alloc_rmutex_fresh (γ := 0) (ℓ := 2) ha2.1 hgh.1 hgh.2
  have hq : r_h * r_h = Resource.singletonRMutexHandle 0 1 2 := by
    rw [← Resource.singletonRMutexHandle_add, PosRat.half_add_half]
  constructor
  · -- Part (1): `n = 0` unlocked state
    let r0 := r_h * r_f0_0
    let r1 := r_h * r_f1_0
    let r_inv := r_pt2_free * (r_a_free * (r_pt0 * r_pt1))
    have hsat : RInv.holds 2 (worldTruncOne (worldEmpty 3)) r_inv := by
      refine (holds_rmutexInv 2 0 Inv 2 _ r_inv).mpr ((IProp.holds_or _ _ _ _ _).mpr (Or.inl ?_))
      refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_pt2_free, r_a_free * (r_pt0 * r_pt1), rfl,
        (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩, ?_⟩
      refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_a_free, r_pt0 * r_pt1, rfl,
        (holds_rmutexAuth _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩, ?_⟩
      refine (IProp.holds_ex _ _ _ _).mpr ⟨(100, 50), ?_⟩
      refine (IProp.holds_sep _ _ _ _ _).mpr ⟨1, r_pt0 * r_pt1, (one_mul _).symm,
        (IProp.holds_pure _ _ _ _).mpr rfl, ?_⟩
      exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_pt0, r_pt1, rfl,
        (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩,
        (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩
    have hvw : ValidWorld ({0} : Finset GName) w r_inv := by
      have halloc := ValidWorld.allocInv RInv (worldWF_empty 3) (validWorld_empty 3)
        (Finset.notMem_empty 0) hsat
      simpa [w, twoAccountWorld, mul_one] using halloc.2.2.2
    have hv_full : URA.Valid ((r0 * r1 * r_inv) * r_pl) := by
      have hst : r_a_free * (r_f0_0 * (r_f1_0 * r_pl)) =
          Resource.singletonRMutexState 0
            (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags) := by
        rw [Resource.singletonRMutexState_mul, allZeroFrags_split_two,
          Resource.singletonRMutexState_mul, Resource.singletonRMutexState_mul]
      have heq : (r0 * r1 * r_inv) * r_pl =
          Resource.singletonRMutexHandle 0 1 2 *
            Resource.singletonRMutexState 0
              (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags) *
            (r_pt2_free * (r_pt1 * (r_pt0 * 1))) := by
        rw [← hq, ← hst]
        simp only [r0, r1, r_inv, mul_one]
        ac_rfl
      rwa [heq]
    have hv01 : URA.Valid (r0 * r1 * r_inv) := URA.valid_of_mul_left hv_full
    have hm01 : HeapMatches (r0 * r1 * r_inv) (twoAccountHeap 100 50) := by
      refine HeapMatches.of_heap_eq ?_ ha2.2
      funext ℓ'
      simp only [Resource.heap_mul, r0, r1, r_inv, r_h, r_f0_0, r_f1_0, r_a_free,
        Resource.heap_singletonRMutexHandle, Resource.heap_singletonRMutexState,
        Resource.heap_one, FracAgree.empty_mul, FracAgree.mul_empty]
      ac_rfl
    refine ⟨w, r0, r1, r_inv, hwf, hvw, hv01, hm01, ?_, ?_⟩
    · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_h, r_f0_0, rfl, hrm_ok,
        (holds_held _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩
    · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_h, r_f1_0, rfl, hrm_ok,
        (holds_held _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩
  · -- Part (2): `n = 2` reentrantly locked state (via two FPUs: `0 → 1 → 2` + heap update!)
    let r0 := r_h * ((r_pt0 * r_pt1) * r_f0_2)
    let r1 := r_h * r_f1_0
    let r_inv := r_pt2_held * r_a_held
    have hsat : RInv.holds 2 (worldTruncOne (worldEmpty 3)) r_inv := by
      refine (holds_rmutexInv 2 0 Inv 2 _ r_inv).mpr ((IProp.holds_or _ _ _ _ _).mpr (Or.inr ?_))
      refine (IProp.holds_ex _ _ _ _).mpr ⟨(0, 1), ?_⟩
      exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_pt2_held, r_a_held, rfl,
        (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩,
        (holds_rmutexAuth _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩
    have hvw : ValidWorld ({0} : Finset GName) w r_inv := by
      have halloc := ValidWorld.allocInv RInv (worldWF_empty 3) (validWorld_empty 3)
        (Finset.notMem_empty 0) hsat
      simpa [w, twoAccountWorld, mul_one] using halloc.2.2.2
    have hfpu12 := (RMutexStateRA.fpu_acquire_zero 0).trans (RMutexStateRA.fpu_acquire_pos 0 0)
    have hv_step0 : URA.Valid (Resource.singletonRMutexState 0
        (RMutexStateRA.authElem none * RMutexStateRA.fragElem 0 0) *
        (Resource.singletonRMutexHandle 0 1 2 * r_f1_0 * r_pl * r_pt2_free * r_pt1 * r_pt0)) := by
      rw [Resource.singletonRMutexState_mul]
      have hst : r_a_free * (r_f0_0 * (r_f1_0 * r_pl)) =
          Resource.singletonRMutexState 0
            (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags) := by
        rw [Resource.singletonRMutexState_mul, allZeroFrags_split_two,
          Resource.singletonRMutexState_mul, Resource.singletonRMutexState_mul]
      have heq : Resource.singletonRMutexState 0 (RMutexStateRA.authElem none) *
          Resource.singletonRMutexState 0 (RMutexStateRA.fragElem 0 0) *
          (Resource.singletonRMutexHandle 0 1 2 * r_f1_0 * r_pl * r_pt2_free * r_pt1 * r_pt0) =
          Resource.singletonRMutexHandle 0 1 2 *
            Resource.singletonRMutexState 0
              (RMutexStateRA.authElem none * RMutexStateRA.allZeroFrags) *
            (r_pt2_free * (r_pt1 * (r_pt0 * 1))) := by
        rw [← hst]; simp only [r_a_free, r_f0_0, mul_one]; ac_rfl
      rwa [heq]
    have hv_step1 := (Resource.fpu_rmutexState 0 hfpu12).apply hv_step0
    have hv_step2 : URA.Valid (r_pt2_held *
        (Resource.singletonRMutexState 0
          (RMutexStateRA.authElem (some (0, 1)) * RMutexStateRA.fragElem 0 2) *
          Resource.singletonRMutexHandle 0 1 2 * r_f1_0 * r_pl * r_pt1 * r_pt0)) := by
      refine (Resource.fpu_heap 2 (.rmutex none) (.rmutex (some (0, 1)))).apply ?_
      have heq : r_pt2_free *
          (Resource.singletonRMutexState 0
            (RMutexStateRA.authElem (some (0, 1)) * RMutexStateRA.fragElem 0 2) *
            Resource.singletonRMutexHandle 0 1 2 * r_f1_0 * r_pl * r_pt1 * r_pt0) =
          Resource.singletonRMutexState 0
            (RMutexStateRA.authElem (some (0, 1)) * RMutexStateRA.fragElem 0 2) *
            (Resource.singletonRMutexHandle 0 1 2 * r_f1_0 * r_pl * r_pt2_free * r_pt1 *
              r_pt0) := by
        ac_rfl
      rwa [heq]
    rw [Resource.singletonRMutexState_mul] at hv_step2
    have hv01 : URA.Valid (r0 * r1 * r_inv) := by
      have heq : (r0 * r1 * r_inv) * r_pl =
          r_pt2_held * (r_a_held * r_f0_2 * Resource.singletonRMutexHandle 0 1 2 * r_f1_0 * r_pl *
            r_pt1 * r_pt0) := by
        rw [← hq]; simp only [r0, r1, r_inv]; ac_rfl
      exact URA.valid_of_mul_left (heq ▸ hv_step2)
    refine ⟨w, r0, r1, r_inv, hwf, hvw, hv01, ?_, ?_⟩
    · refine (IProp.holds_sep _ _ _ _ _).mpr ⟨r_h, (r_pt0 * r_pt1) * r_f0_2, rfl, hrm_ok, ?_⟩
      exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_pt0 * r_pt1, r_f0_2, rfl,
        (IProp.holds_sep _ _ _ _ _).mpr ⟨r_pt0, r_pt1, rfl,
          (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩,
          (IProp.holds_pointsTo _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩,
        (holds_held _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩
    · exact (IProp.holds_sep _ _ _ _ _).mpr ⟨r_h, r_f1_0, rfl, hrm_ok,
        (holds_held _ _ _ _ _ _).mpr ⟨1, (mul_one _).symm⟩⟩

end Papers.arxiv_2601_22557
